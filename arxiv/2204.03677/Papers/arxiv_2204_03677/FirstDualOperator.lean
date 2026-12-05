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
public import Papers.arxiv_2204_03677.FirstDualResidues
public import Papers.arxiv_2204_03677.FirstDualSingularity
public import Papers.arxiv_2204_03677.MacdonaldRuijsenaars
import all Papers.arxiv_2204_03677.MacdonaldRuijsenaars

/-!
# First Dual Difference Operator $\mathcal{D}_1$: Off-Axiomatics and Ring Preservation

This module completes, under standard Lean axioms, Theorem 4.2
(`thm: another operator for AG2 preserves the ring`) of Feigin and Vrabec: verifying the
off-axiomatics hyperplane conditions `SatisfiesOffAxiomatics` across the $G_2$ root orbits
(complementing hyperplane residue cancellation from `FirstDualResidues`), and proving global
analyticity `HasEntireApplication` and invariance of the quasi-invariant analytic ring
$\mathcal{R}^a_{AG_2}$ under `ag2FirstDualOp`.

## Main declarations

* `satisfiesOffAxiomatics_ag2FirstCoeff_ag2Beta_zero`,
  `satisfiesOffAxiomatics_ag2FirstCoeff_ag2Alpha_zero`,
  `satisfiesOffAxiomatics_ag2FirstCoeff`: verification of off-axiomatics conditions for all
  $\alpha \in R^r_+$.
* `hasEntireApplication_ag2FirstDualOp`,
  `applyEntire_ag2FirstDualOp_mem_ag2QuasiInvariantSubring`: global entire application and
  invariance of `ag2QuasiInvariantSubring ω m` under `ag2FirstDualOp ω m`.

## Source correspondence

In `AG2RationalBispectrality.tex` (`arXiv:2204.03677v1`),
Section 4 (, lines 792–869):

* Theorem 4.2 (, lines 825–869):
  `satisfiesOffAxiomatics_ag2FirstCoeff_ag2Beta_zero`,
  `satisfiesOffAxiomatics_ag2FirstCoeff_ag2Alpha_zero`,
  `satisfiesOffAxiomatics_ag2FirstCoeff`,
  `hasEntireApplication_ag2FirstDualOp`,
  `applyEntire_ag2FirstDualOp_mem_ag2QuasiInvariantSubring`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_03677

/-! ### 1. Shared Hyperplane Regularity and Restriction Helpers -/

section OffAxiomatics

private lemma eq_or_eq_neg_of_collinear_g2Roots {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    {γ α : Fin 2 → ℂ} (hγ : γ ∈ g2Roots ω) (hα : α ∈ g2PosRoots ω)
    (hcol : ∃ c : ℂ, γ = c • α) : γ = α ∨ γ = -α := by
  let cfg := ag2Config ω hω m hm
  have hα_red : α ∈ cfg.reducedPosRoots := by rwa [ag2Config_reducedPosRoots]
  have hpos_or_neg : γ ∈ g2PosRoots ω ∨ -γ ∈ g2PosRoots ω := by
    rcases mem_g2Roots.mp hγ with hL | hS
    · rcases mem_g2LongRoots.mp hL with ⟨i, rfl | rfl⟩
      · exact Or.inl (mem_g2PosRoots.mpr (Or.inl (mem_g2LongPosRoots.mpr ⟨i, rfl⟩)))
      · refine Or.inr ?_
        rw [neg_neg]
        exact mem_g2PosRoots.mpr (Or.inl (mem_g2LongPosRoots.mpr ⟨i, rfl⟩))
    · rcases mem_g2ShortRoots.mp hS with ⟨i, rfl | rfl⟩
      · exact Or.inl (mem_g2PosRoots.mpr (Or.inr (mem_g2ShortPosRoots.mpr ⟨i, rfl⟩)))
      · refine Or.inr ?_
        rw [neg_neg]
        exact mem_g2PosRoots.mpr (Or.inr (mem_g2ShortPosRoots.mpr ⟨i, rfl⟩))
  have hred_eq : ∀ {u : Fin 2 → ℂ}, u ∈ g2PosRoots ω → (∃ c : ℂ, u = c • α) → u = α := by
    intro u hu ⟨c, hc⟩
    have hu_red : u ∈ cfg.reducedPosRoots := by rwa [ag2Config_reducedPosRoots]
    by_contra hne
    rcases cfg.collinear_pos α (cfg.reducedPosRoots_subset_posRoots hα_red) u
        (cfg.reducedPosRoots_subset_posRoots hu_red) (Ne.symm hne) ⟨c, hc⟩ with h2 | h2
    · exact (cfg.mem_reducedPosRoots.mp hu_red).2 (by
        rw [h2, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
        exact cfg.posRoots_subset_roots (cfg.reducedPosRoots_subset_posRoots hα_red))
    · exact (cfg.mem_reducedPosRoots.mp hα_red).2 (by
        rw [h2, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
        exact cfg.posRoots_subset_roots (cfg.reducedPosRoots_subset_posRoots hu_red))
  rcases hpos_or_neg with hp | hn
  · exact Or.inl (hred_eq hp hcol)
  · rcases hcol with ⟨c, hc⟩
    exact Or.inr (neg_injective (by rw [neg_neg]; exact hred_eq hn ⟨-c, by rw [hc, neg_smul]⟩))

private lemma isRegularAtHyperplane_ratLinFactor_of_mem_g2Roots {ω : ℂ} (hω : ω ≠ 0) {m : ℕ}
    (hm : 1 ≤ m) {α γ : Fin 2 → ℂ} (hα : α ∈ g2PosRoots ω) (hγ : γ ∈ g2Roots ω)
    {a₀ num pole : ℂ} (hpos : γ = α → pole ≠ a₀) (hneg : γ = -α → pole ≠ -a₀) :
    IsRegularAtHyperplane α a₀ (ratLinFactor γ num pole) := by
  let hcfg := ag2Config ω hω m hm
  have hα0 : α ≠ 0 :=
    hcfg.ne_zero_of_mem_posRoots (hcfg.reducedPosRoots_subset_posRoots
      (by rwa [ag2Config_reducedPosRoots]))
  have hγ0 : γ ≠ 0 := by
    rcases mem_g2Roots.mp hγ with hL | hS
    · rcases mem_g2LongRoots.mp hL with ⟨i, rfl | rfl⟩
      · exact ne_zero_of_bilinPair_self_ne_zero (bilinPair_ag2Alpha_self_ne_zero hω i)
      · exact neg_ne_zero.mpr
          (ne_zero_of_bilinPair_self_ne_zero (bilinPair_ag2Alpha_self_ne_zero hω i))
    · rcases mem_g2ShortRoots.mp hS with ⟨i, rfl | rfl⟩
      · exact ne_zero_of_bilinPair_self_ne_zero (bilinPair_ag2Beta_self_ne_zero hω i)
      · exact neg_ne_zero.mpr
          (ne_zero_of_bilinPair_self_ne_zero (bilinPair_ag2Beta_self_ne_zero hω i))
  refine isRegularAtHyperplane_ratLinFactor_of_not_dvd hγ0 num pole fun hdvd ↦ ?_
  obtain ⟨c, _, hγc, hpole⟩ := (affineLinearForm_dvd_affineLinearForm_iff hα0 hγ0).mp hdvd
  rcases eq_or_eq_neg_of_collinear_g2Roots hω hm hγ hα ⟨c, hγc⟩ with rfl | rfl
  · have hc1 : c = 1 := by
      by_contra hc1
      have h0 : (c - 1) • γ = 0 := by rw [sub_smul, one_smul, ← hγc, sub_self]
      exact hγ0 ((smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hc1))
    exact hpos rfl (by rw [hpole, hc1, one_mul])
  · have hcn1 : c = -1 := by
      by_contra hcn1
      have h0 : (c + 1) • α = 0 := by
        rw [add_smul, one_smul, ← hγc]; simp
      exact hα0 ((smul_eq_zero.mp h0).resolve_left (fun h ↦ hcn1 (by linear_combination h)))
    exact hneg rfl (by rw [hpole, hcn1, neg_one_mul])

private lemma isRegularAtHyperplane_finset_prod {n : ℕ} {ι : Type*} (s : Finset ι)
    {α : Fin n → ℂ} (hα : α ≠ 0) {a₀ : ℂ} {f : ι → RatFuncn n}
    (hf : ∀ i ∈ s, IsRegularAtHyperplane α a₀ (f i)) :
    IsRegularAtHyperplane α a₀ (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRegularAtHyperplane_one hα a₀
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul hα
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma restrHyperplane_finset_prod_eq_zero_of_mem {n : ℕ} {ι : Type*} (s : Finset ι)
    {α : Fin n → ℂ} (hα : bilinPair α α ≠ 0) {a₀ : ℂ} {f : ι → RatFuncn n} {i₀ : ι}
    (hi₀ : i₀ ∈ s) (hf : ∀ i ∈ s, IsRegularAtHyperplane α a₀ (f i))
    (hz : restrHyperplane α a₀ (f i₀) = 0) :
    restrHyperplane α a₀ (∏ i ∈ s, f i) = 0 := by
  classical
  have hα0 : α ≠ 0 := ne_zero_of_bilinPair_self_ne_zero hα
  rw [← Finset.mul_prod_erase s f hi₀,
    restrHyperplane_mul hα a₀ (hf i₀ hi₀)
      (isRegularAtHyperplane_finset_prod _ hα0 fun i hi ↦ hf i (Finset.mem_of_mem_erase hi)),
    hz, zero_mul]

private lemma restrHyperplane_ratLinFactor_eq_zero {n : ℕ} {α : Fin n → ℂ}
    (hα : bilinPair α α ≠ 0) {a₀ num pole : ℂ} (hpole : pole ≠ a₀) (hsum : pole + num = a₀) :
    restrHyperplane α a₀ (ratLinFactor α num pole) = 0 := by
  have hα0 : α ≠ 0 := ne_zero_of_bilinPair_self_ne_zero hα
  rw [ratLinFactor_eq_div hα0, restrHyperplane_div_eq_zero_iff hα a₀ (fun hdvd ↦ by
    obtain ⟨c, _, hαc, hp⟩ := (affineLinearForm_dvd_affineLinearForm_iff hα0 hα0).mp hdvd
    have hc1 : c = 1 := by
      by_contra hc1
      have h0 : (c - 1) • α = 0 := by rw [sub_smul, one_smul, ← hαc, sub_self]
      exact hα0 ((smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hc1))
    exact hpole (by rw [hp, hc1, one_mul])), hsum]

private lemma restrHyperplane_ratLinFactor_neg_eq_zero {n : ℕ} {α : Fin n → ℂ}
    (hα : bilinPair α α ≠ 0) {a₀ num pole : ℂ} (hpole : pole ≠ -a₀) (hsum : pole + num = -a₀) :
    restrHyperplane α a₀ (ratLinFactor (-α) num pole) = 0 := by
  rw [← restrHyperplane_neg_hyperplane]
  exact restrHyperplane_ratLinFactor_eq_zero (by simpa using hα) hpole hsum

private lemma restrHyperplane_mul_three_eq_zero {n : ℕ} {α : Fin n → ℂ}
    (hα_ni : bilinPair α α ≠ 0) (a₀ : ℂ) {f₁ f₂ f₃ : RatFuncn n}
    (h₁ : IsRegularAtHyperplane α a₀ f₁) (h₂ : IsRegularAtHyperplane α a₀ f₂)
    (h₃ : IsRegularAtHyperplane α a₀ f₃)
    (hz : restrHyperplane α a₀ f₁ = 0 ∨ restrHyperplane α a₀ f₂ = 0 ∨
      restrHyperplane α a₀ f₃ = 0) :
    restrHyperplane α a₀ (f₁ * f₂ * f₃) = 0 := by
  have hα0 := ne_zero_of_bilinPair_self_ne_zero hα_ni
  rw [restrHyperplane_mul hα_ni a₀ (h₁.mul hα0 h₂) h₃, restrHyperplane_mul hα_ni a₀ h₁ h₂]
  rcases hz with h | h | h <;> simp [h]

private lemma isRegularAtHyperplane_const_three {α : Fin 2 → ℂ} (hα : α ≠ 0) (a₀ : ℂ) :
    IsRegularAtHyperplane α a₀ (algebraMap ℂ (RatFuncn 2) 3) := by
  rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)]
  exact isRegularAtHyperplane_algebraMap hα a₀ _

private lemma isRegularAtHyperplane_longFilter {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    {α : Fin 2 → ℂ} (hα : α ∈ g2PosRoots ω) (hα_ni : bilinPair α α ≠ 0)
    {t : ℕ} (ht : 1 ≤ t) (τ : Fin 2 → ℂ)
    [DecidablePred (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = 1)] :
    IsRegularAtHyperplane α ((t : ℂ) * bilinPair α α)
      (∏ γ ∈ (g2LongRoots ω).filter (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = 1),
        ratLinFactor γ ((m : ℂ) * bilinPair γ γ) 0) := by
  have hα0 : α ≠ 0 := ne_zero_of_bilinPair_self_ne_zero hα_ni
  have ha0 : (t : ℂ) * bilinPair α α ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hα_ni
  refine isRegularAtHyperplane_finset_prod _ hα0 fun γ hγ ↦ ?_
  exact isRegularAtHyperplane_ratLinFactor_of_mem_g2Roots hω hm hα
    (mem_g2Roots.mpr (Or.inl (Finset.mem_filter.mp hγ).1))
    (fun _ h0 ↦ ha0 h0.symm) (fun _ h0 ↦ (neg_ne_zero.mpr ha0) h0.symm)

private lemma root_mem_g2Roots_of_mem_g2PosRoots {ω : ℂ} {α : Fin 2 → ℂ}
    (hα : α ∈ g2PosRoots ω) : α ∈ g2Roots ω := by
  rw [mem_g2PosRoots] at hα
  rcases hα with hL | hS
  · obtain ⟨i, rfl⟩ := mem_g2LongPosRoots.mp hL
    exact mem_g2Roots.mpr (Or.inl (mem_g2LongRoots.mpr ⟨i, Or.inl rfl⟩))
  · obtain ⟨i, rfl⟩ := mem_g2ShortPosRoots.mp hS
    exact mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨i, Or.inl rfl⟩))

private lemma root_ne_neg_self {α : Fin 2 → ℂ} (hα_ni : bilinPair α α ≠ 0) : α ≠ -α :=
  fun h ↦ ne_zero_of_bilinPair_self_ne_zero hα_ni
    (smul_right_injective (Fin 2 → ℂ) (by norm_num : (2 : ℂ) ≠ 0) (by
      ext i; have hi := congrFun h i
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      linear_combination hi))

private lemma isRegularAtHyperplane_ratLinFactor_self {ω : ℂ} (hω : ω ≠ 0) {m : ℕ}
    (hm : 1 ≤ m) {α : Fin 2 → ℂ} (hα : α ∈ g2PosRoots ω) (hα_ni : bilinPair α α ≠ 0)
    {a₀ num pole : ℂ} (hp : pole ≠ a₀) :
    IsRegularAtHyperplane α a₀ (ratLinFactor α num pole) :=
  isRegularAtHyperplane_ratLinFactor_of_mem_g2Roots hω hm hα
    (root_mem_g2Roots_of_mem_g2PosRoots hα)
    (fun _ ↦ hp) (fun h ↦ (root_ne_neg_self hα_ni h).elim)

private lemma isRegularAtHyperplane_ratLinFactor_neg_self {ω : ℂ} (hω : ω ≠ 0) {m : ℕ}
    (hm : 1 ≤ m) {α : Fin 2 → ℂ} (hα : α ∈ g2PosRoots ω) (hα_ni : bilinPair α α ≠ 0)
    {a₀ num pole : ℂ} (hn : pole ≠ -a₀) :
    IsRegularAtHyperplane α a₀ (ratLinFactor (-α) num pole) := by
  have hαG := root_mem_g2Roots_of_mem_g2PosRoots hα
  have hnegG : -α ∈ g2Roots ω := by
    rcases mem_g2Roots.mp hαG with hL | hS
    · rcases mem_g2LongRoots.mp hL with ⟨i, rfl | rfl⟩
      · exact mem_g2Roots.mpr (Or.inl (mem_g2LongRoots.mpr ⟨i, Or.inr rfl⟩))
      · rw [neg_neg]; exact mem_g2Roots.mpr (Or.inl (mem_g2LongRoots.mpr ⟨i, Or.inl rfl⟩))
    · rcases mem_g2ShortRoots.mp hS with ⟨i, rfl | rfl⟩
      · exact mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨i, Or.inr rfl⟩))
      · rw [neg_neg]; exact mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨i, Or.inl rfl⟩))
  exact isRegularAtHyperplane_ratLinFactor_of_mem_g2Roots hω hm hα hnegG
    (fun h ↦ (root_ne_neg_self hα_ni h.symm).elim) (fun _ ↦ hn)

private lemma isRegularAtHyperplane_tailPair {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    {α u : Fin 2 → ℂ} (hα : α ∈ g2PosRoots ω) (hα_ni : bilinPair α α ≠ 0)
    (huG : u ∈ g2Roots ω) (hu_neg : u ≠ -α) {t : ℕ} (ht : 1 ≤ t) (num₁ num₂ : ℂ) :
    IsRegularAtHyperplane α ((t : ℂ) * bilinPair α α)
      (ratLinFactor u num₁ 0 * ratLinFactor u num₂ (-bilinPair u u)) := by
  have hα0 : α ≠ 0 := ne_zero_of_bilinPair_self_ne_zero hα_ni
  have ha0 : (t : ℂ) * bilinPair α α ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hα_ni
  refine (isRegularAtHyperplane_ratLinFactor_of_mem_g2Roots hω hm hα huG
    (fun _ h0 ↦ ha0 h0.symm) (fun hn ↦ (hu_neg hn).elim)).mul hα0
    (isRegularAtHyperplane_ratLinFactor_of_mem_g2Roots hω hm hα huG
      (fun he h0 ↦ by
        rw [he] at h0
        have : (-1 : ℂ) = (t : ℂ) := mul_right_cancel₀ hα_ni (by linear_combination h0)
        have ht1 : (-1 : ℤ) = (t : ℤ) := Int.cast_injective (by push_cast; exact this)
        omega)
      (fun hn ↦ (hu_neg hn).elim))

private lemma ag2Beta_zero_facts {ω : ℂ} (hω : ω ≠ 0) :
    ω ^ 2 ≠ 0 ∧ bilinPair (ag2Beta ω 0) (ag2Beta ω 0) ≠ 0 ∧
      ag2Beta ω 0 ≠ 0 ∧ ag2Beta ω 0 ∈ g2PosRoots ω := by
  have hsq : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  have hβ_ni := bilinPair_ag2Beta_self_ne_zero hω 0
  exact ⟨hsq, hβ_ni, ne_zero_of_bilinPair_self_ne_zero hβ_ni,
    mem_g2PosRoots.mpr (Or.inr (mem_g2ShortPosRoots.mpr ⟨0, rfl⟩))⟩

private lemma ag2Alpha_zero_facts {ω : ℂ} (hω : ω ≠ 0) :
    ω ^ 2 ≠ 0 ∧ bilinPair (ag2Alpha ω 0) (ag2Alpha ω 0) ≠ 0 ∧
      ag2Alpha ω 0 ≠ 0 ∧ ag2Alpha ω 0 ∈ g2PosRoots ω := by
  have hsq : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  have hα_ni := bilinPair_ag2Alpha_self_ne_zero hω 0
  exact ⟨hsq, hα_ni, ne_zero_of_bilinPair_self_ne_zero hα_ni,
    mem_g2PosRoots.mpr (Or.inl (mem_g2LongPosRoots.mpr ⟨0, rfl⟩))⟩

private lemma isRegularAtHyperplane_shortFilter_typeS_ag2Beta_zero {ω : ℂ} (hω : ω ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) {t : ℕ} (ht : 1 ≤ t) (τ : Fin 2 → ℂ)
    [DecidablePred (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = 1)]
    (hneg : -ag2Beta ω 0 ∉ (g2ShortRoots ω).filter
      (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = 1))
    (hpos : ag2Beta ω 0 ∈ (g2ShortRoots ω).filter
      (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = 1) → t ≠ 1) :
    ∀ γ ∈ (g2ShortRoots ω).filter (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = 1),
      IsRegularAtHyperplane (ag2Beta ω 0) ((t : ℂ) * ω ^ 2)
        (ratLinFactor γ ((3 * (m : ℂ) + 2) * bilinPair γ γ) 0 *
          ratLinFactor γ (-(3 * (m : ℂ)) * bilinPair γ γ) (-(2 : ℂ) * bilinPair γ γ) *
          ratLinFactor γ ((3 * (m : ℂ) - 1) * bilinPair γ γ) (bilinPair γ γ)) := by
  obtain ⟨hsq, _, hβ0, hβ_pos⟩ := ag2Beta_zero_facts hω
  intro γ hγ
  have hγG : γ ∈ g2Roots ω := mem_g2Roots.mpr (Or.inr (Finset.mem_filter.mp hγ).1)
  have hne_neg : γ ≠ -ag2Beta ω 0 := fun h ↦ hneg (h ▸ hγ)
  refine ((isRegularAtHyperplane_ratLinFactor_of_mem_g2Roots hω hm hβ_pos hγG
    (fun _ h0 ↦ Nat.cast_ne_zero.mpr (show t ≠ 0 by omega)
      (mul_right_cancel₀ hsq (by linear_combination -h0)))
    (fun hn ↦ (hne_neg hn).elim)).mul hβ0
    (isRegularAtHyperplane_ratLinFactor_of_mem_g2Roots hω hm hβ_pos hγG
      (fun h he ↦ by
        rw [h, bilinPair_ag2Beta_self] at he
        have : (-2 : ℤ) = (t : ℤ) := Int.cast_injective (α := ℂ) (by
          push_cast; exact mul_right_cancel₀ hsq he)
        omega)
      (fun hn ↦ (hne_neg hn).elim))).mul hβ0
    (isRegularAtHyperplane_ratLinFactor_of_mem_g2Roots hω hm hβ_pos hγG
      (fun h he ↦ by
        rw [h, bilinPair_ag2Beta_self] at he
        exact hpos (h ▸ hγ) (Nat.cast_injective (by
          simpa using (mul_right_cancel₀ hsq (by linear_combination he)).symm)))
      (fun hn ↦ (hne_neg hn).elim))

private lemma isRegularAtHyperplane_shortFilter_typeL_ag2Beta_zero {ω : ℂ} (hω : ω ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) {t : ℕ} (ht : 1 ≤ t) (τ : Fin 2 → ℂ)
    [DecidablePred (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = 3)]
    (hneg : -ag2Beta ω 0 ∉ (g2ShortRoots ω).filter
      (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = 3)) :
    ∀ γ ∈ (g2ShortRoots ω).filter (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = 3),
      IsRegularAtHyperplane (ag2Beta ω 0) ((t : ℂ) * ω ^ 2)
        (ratLinFactor γ ((3 * (m : ℂ) + 2) * bilinPair γ γ) 0 *
          ratLinFactor γ ((3 * (m : ℂ) + 1) * bilinPair γ γ) (-bilinPair γ γ) *
          ratLinFactor γ (3 * (m : ℂ) * bilinPair γ γ) (-(2 : ℂ) * bilinPair γ γ)) := by
  obtain ⟨hsq, _, hβ0, hβ_pos⟩ := ag2Beta_zero_facts hω
  intro γ hγ
  have hγG : γ ∈ g2Roots ω := mem_g2Roots.mpr (Or.inr (Finset.mem_filter.mp hγ).1)
  have hne_neg : γ ≠ -ag2Beta ω 0 := fun h ↦ hneg (h ▸ hγ)
  refine ((isRegularAtHyperplane_ratLinFactor_of_mem_g2Roots hω hm hβ_pos hγG
    (fun _ h0 ↦ Nat.cast_ne_zero.mpr (show t ≠ 0 by omega)
      (mul_right_cancel₀ hsq (by linear_combination -h0)))
    (fun hn ↦ (hne_neg hn).elim)).mul hβ0
    (isRegularAtHyperplane_ratLinFactor_of_mem_g2Roots hω hm hβ_pos hγG
      (fun h he ↦ by
        rw [h, bilinPair_ag2Beta_self] at he
        have : (-1 : ℤ) = (t : ℤ) := Int.cast_injective (α := ℂ) (by
          push_cast; exact mul_right_cancel₀ hsq (by linear_combination he))
        omega)
      (fun hn ↦ (hne_neg hn).elim))).mul hβ0
    (isRegularAtHyperplane_ratLinFactor_of_mem_g2Roots hω hm hβ_pos hγG
      (fun h he ↦ by
        rw [h, bilinPair_ag2Beta_self] at he
        have : (-2 : ℤ) = (t : ℤ) := Int.cast_injective (α := ℂ) (by
          push_cast; exact mul_right_cancel₀ hsq he)
        omega)
      (fun hn ↦ (hne_neg hn).elim))

private lemma isRegularAtHyperplane_ratLinFactor_short_at_ag2Alpha_zero {ω : ℂ} (hω : ω ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) (a₀ : ℂ) {γ : Fin 2 → ℂ} (hγ : γ ∈ g2ShortRoots ω)
    (num pole : ℂ) :
    IsRegularAtHyperplane (ag2Alpha ω 0) a₀ (ratLinFactor γ num pole) := by
  have hα_pos : ag2Alpha ω 0 ∈ g2PosRoots ω :=
    mem_g2PosRoots.mpr (Or.inl (mem_g2LongPosRoots.mpr ⟨0, rfl⟩))
  have hne_pos : γ ≠ ag2Alpha ω 0 := fun h ↦
    Finset.disjoint_left.mp (disjoint_g2LongRoots_g2ShortRoots hω)
      (mem_g2LongRoots.mpr ⟨0, Or.inl rfl⟩) (h ▸ hγ)
  have hne_neg : γ ≠ -ag2Alpha ω 0 := fun h ↦
    Finset.disjoint_left.mp (disjoint_g2LongRoots_g2ShortRoots hω)
      (mem_g2LongRoots.mpr ⟨0, Or.inr rfl⟩) (h ▸ hγ)
  exact isRegularAtHyperplane_ratLinFactor_of_mem_g2Roots hω hm hα_pos
    (mem_g2Roots.mpr (Or.inr hγ)) (fun hp ↦ (hne_pos hp).elim) (fun hn ↦ (hne_neg hn).elim)

private lemma restrHyperplane_ag2FirstCoeff_short_eq_zero {α : Fin 2 → ℂ}
    (hα_ni : bilinPair α α ≠ 0) {a₀ : ℂ} (C S_prod L_prod U_prod : RatFuncn 2)
    (hC : IsRegularAtHyperplane α a₀ C) (hS : IsRegularAtHyperplane α a₀ S_prod)
    (hL : IsRegularAtHyperplane α a₀ L_prod) (hU : IsRegularAtHyperplane α a₀ U_prod)
    (hzero : restrHyperplane α a₀ S_prod = 0 ∨ restrHyperplane α a₀ L_prod = 0 ∨
      restrHyperplane α a₀ U_prod = 0) :
    restrHyperplane α a₀ (C * S_prod * L_prod * U_prod) = 0 := by
  have hα0 : α ≠ 0 := ne_zero_of_bilinPair_self_ne_zero hα_ni
  rw [restrHyperplane_mul hα_ni a₀ ((hC.mul hα0 hS).mul hα0 hL) hU,
    restrHyperplane_mul hα_ni a₀ (hC.mul hα0 hS) hL,
    restrHyperplane_mul hα_ni a₀ hC hS]
  rcases hzero with hS0 | hL0 | hU0
  · rw [hS0, mul_zero, zero_mul, zero_mul]
  · rw [hL0, mul_zero, zero_mul]
  · rw [hU0, mul_zero]

private lemma restrHyperplane_ag2FirstCoeff_long_eq_zero {α : Fin 2 → ℂ}
    (hα_ni : bilinPair α α ≠ 0) {a₀ : ℂ} (S_prod L_prod U_prod : RatFuncn 2)
    (hS : IsRegularAtHyperplane α a₀ S_prod) (hL : IsRegularAtHyperplane α a₀ L_prod)
    (hU : IsRegularAtHyperplane α a₀ U_prod)
    (hzero : restrHyperplane α a₀ L_prod = 0 ∨ restrHyperplane α a₀ S_prod = 0 ∨
      restrHyperplane α a₀ U_prod = 0) :
    restrHyperplane α a₀ (S_prod * L_prod * U_prod) = 0 := by
  have hα0 : α ≠ 0 := ne_zero_of_bilinPair_self_ne_zero hα_ni
  rw [restrHyperplane_mul hα_ni a₀ (hS.mul hα0 hL) hU,
    restrHyperplane_mul hα_ni a₀ hS hL]
  rcases hzero with hL0 | hS0 | hU0
  · rw [hL0, mul_zero, zero_mul]
  · rw [hS0, zero_mul, zero_mul]
  · rw [hU0, mul_zero]

/-! ### 2. Hyperplane Vanishing on Off-Axiomatics Poles -/

private lemma restrHyperplane_ag2FirstCoeff_two_smul_ag2Beta_eq_zero {ω : ℂ} (hω : ω ≠ 0)
    (m : ℕ) (hm : 1 ≤ m) {j : Fin 3} (hj : j = 0 ∨ j = 1) {t : ℕ} (ht : 1 ≤ t)
    (ht_cond : (j = 0 ∧ (t = 3 * m - 1 ∨ t = 3 * m + 2)) ∨
      (j = 1 ∧ (t = 3 * m ∨ t = 3 * m + 2))) :
    restrHyperplane (ag2Beta ω 0) ((t : ℂ) * bilinPair (ag2Beta ω 0) (ag2Beta ω 0))
      (ag2FirstCoeff ω m ((2 : ℂ) • ag2Beta ω j)) = 0 := by
  classical
  obtain ⟨hsq, hβ_ni, hβ0, hβ_pos⟩ := ag2Beta_zero_facts hω
  let a₀ : ℂ := (t : ℂ) * ω ^ 2
  have ha₀ : (t : ℂ) * bilinPair (ag2Beta ω 0) (ag2Beta ω 0) = a₀ := by
    simp [a₀, bilinPair_ag2Beta_self]
  have hneg_mem : -ag2Beta ω 0 ∉ (g2ShortRoots ω).filter
      (fun γ ↦ bilinPair ((2 : ℂ) • ag2Beta ω j) (coroot ((2 : ℂ) • γ)) = 1) := by
    rw [Finset.mem_filter]; rintro ⟨_, hc⟩
    simp only [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_neg_left,
      bilinPair_neg_right, neg_neg, bilinPair_ag2Beta_self] at hc
    rcases hj with rfl | rfl
    · rw [bilinPair_ag2Beta_self] at hc; field_simp [hsq] at hc; norm_num at hc
    · rw [bilinPair_comm, bilinPair_ag2Beta_zero_one] at hc
      field_simp [hsq] at hc; norm_num at hc
  have hpos_neq : ag2Beta ω 0 ∈ (g2ShortRoots ω).filter
      (fun γ ↦ bilinPair ((2 : ℂ) • ag2Beta ω j) (coroot ((2 : ℂ) • γ)) = 1) → t ≠ 1 := by
    intro hγ
    rcases ht_cond with ⟨rfl, ht1 | ht2⟩ | ⟨rfl, ht1 | ht2⟩
    · exact absurd hγ (by
        rw [Finset.mem_filter]; rintro ⟨_, hc⟩
        rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Beta_self] at hc
        field_simp [hsq] at hc; norm_num at hc)
    · exact absurd hγ (by
        rw [Finset.mem_filter]; rintro ⟨_, hc⟩
        rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Beta_self] at hc
        field_simp [hsq] at hc; norm_num at hc)
    · omega
    · omega
  have hS_reg := isRegularAtHyperplane_shortFilter_typeS_ag2Beta_zero hω hm ht
    ((2 : ℂ) • ag2Beta ω j) hneg_mem hpos_neq
  have hL_reg : IsRegularAtHyperplane (ag2Beta ω 0) a₀
      (∏ γ ∈ (g2LongRoots ω).filter
        (fun γ ↦ bilinPair ((2 : ℂ) • ag2Beta ω j) (coroot ((2 : ℂ) • γ)) = 1),
        ratLinFactor γ ((m : ℂ) * bilinPair γ γ) 0) := by
    have h := isRegularAtHyperplane_longFilter hω hm hβ_pos hβ_ni ht ((2 : ℂ) • ag2Beta ω j)
    rwa [ha₀] at h
  have hneg_j : ag2Beta ω j ≠ -ag2Beta ω 0 := by
    rcases hj with rfl | rfl
    · intro h; have h0 := congrFun h 0
      simp only [ag2Beta_zero_zero, Pi.neg_apply] at h0
      exact hω (by linear_combination h0 / 2)
    · intro h; have h1 := congrFun h 1
      simp only [ag2Beta_one_one, Pi.neg_apply, ag2Beta_zero_one, neg_zero] at h1
      exact mul_ne_zero sqrt3C_ne_zero hω (by linear_combination 2 * h1)
  have hu_reg : IsRegularAtHyperplane (ag2Beta ω 0) a₀
      (ratLinFactor (ag2Beta ω j)
          ((3 * (m : ℂ) + 2) * bilinPair (ag2Beta ω j) (ag2Beta ω j)) 0 *
        ratLinFactor (ag2Beta ω j)
          (3 * (m : ℂ) * bilinPair (ag2Beta ω j) (ag2Beta ω j))
          (-bilinPair (ag2Beta ω j) (ag2Beta ω j))) := by
    have h := isRegularAtHyperplane_tailPair hω hm hβ_pos hβ_ni
      (mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨j, Or.inl rfl⟩))) hneg_j ht
      ((3 * (m : ℂ) + 2) * bilinPair (ag2Beta ω j) (ag2Beta ω j))
      (3 * (m : ℂ) * bilinPair (ag2Beta ω j) (ag2Beta ω j))
    rwa [ha₀] at h
  rw [ha₀, ag2FirstCoeff_two_smul_ag2Beta]
  refine restrHyperplane_ag2FirstCoeff_short_eq_zero hβ_ni _ _ _ _
    (isRegularAtHyperplane_const_three hβ0 a₀)
    (isRegularAtHyperplane_finset_prod _ hβ0 hS_reg) hL_reg hu_reg ?_
  have hr_self_0 := isRegularAtHyperplane_ratLinFactor_self hω hm hβ_pos hβ_ni
    (num := (3 * (m : ℂ) + 2) * bilinPair (ag2Beta ω 0) (ag2Beta ω 0)) (pole := 0) (a₀ := a₀)
    (fun h0 ↦ absurd h0.symm (mul_ne_zero (Nat.cast_ne_zero.mpr (show t ≠ 0 by omega)) hsq))
  have hr_self_neg1 := isRegularAtHyperplane_ratLinFactor_self hω hm hβ_pos hβ_ni
    (num := 3 * (m : ℂ) * bilinPair (ag2Beta ω 0) (ag2Beta ω 0))
    (pole := -bilinPair (ag2Beta ω 0) (ag2Beta ω 0)) (a₀ := a₀)
    (fun he ↦ by
      rw [bilinPair_ag2Beta_self] at he
      have : (-1 : ℤ) = (t : ℤ) := Int.cast_injective (α := ℂ) (by
        push_cast; exact mul_right_cancel₀ hsq (by linear_combination he))
      omega)
  have hr_self_neg2 := isRegularAtHyperplane_ratLinFactor_self hω hm hβ_pos hβ_ni
    (num := -(3 * (m : ℂ)) * bilinPair (ag2Beta ω 0) (ag2Beta ω 0))
    (pole := -(2 : ℂ) * bilinPair (ag2Beta ω 0) (ag2Beta ω 0)) (a₀ := a₀)
    (fun he ↦ by
      rw [bilinPair_ag2Beta_self] at he
      have : (-2 : ℤ) = (t : ℤ) := Int.cast_injective (α := ℂ) (by
        push_cast; exact mul_right_cancel₀ hsq he)
      omega)
  have hr_self_1 := isRegularAtHyperplane_ratLinFactor_self hω hm hβ_pos hβ_ni
    (num := (3 * (m : ℂ) - 1) * bilinPair (ag2Beta ω 0) (ag2Beta ω 0))
    (pole := bilinPair (ag2Beta ω 0) (ag2Beta ω 0)) (a₀ := a₀)
    (fun he ↦ by
      dsimp [a₀] at he
      rw [bilinPair_ag2Beta_self] at he
      have ht_eq : (1 : ℕ) = t := Nat.cast_injective (R := ℂ)
        (mul_right_cancel₀ hsq (by linear_combination he))
      rcases ht_cond with ⟨_, ht1 | ht2⟩ | ⟨_, ht1 | ht2⟩ <;> omega)
  rcases ht_cond with ⟨rfl, ht1 | ht2⟩ | ⟨rfl, ht1 | ht2⟩
  · right; right
    rw [restrHyperplane_mul hβ_ni a₀ hr_self_0 hr_self_neg1,
      restrHyperplane_ratLinFactor_eq_zero hβ_ni
        (pole := -bilinPair (ag2Beta ω 0) (ag2Beta ω 0))
        (num := 3 * (m : ℂ) * bilinPair (ag2Beta ω 0) (ag2Beta ω 0))
        (fun he ↦ by
          rw [bilinPair_ag2Beta_self] at he
          have : (-1 : ℤ) = (t : ℤ) := Int.cast_injective (α := ℂ) (by
            push_cast; exact mul_right_cancel₀ hsq (by linear_combination he))
          omega)
        (by
          have h3m : 1 ≤ 3 * m := by omega
          dsimp [a₀]; rw [bilinPair_ag2Beta_self, ht1]; push_cast [h3m]; ring),
      mul_zero]
  · right; right
    rw [restrHyperplane_mul hβ_ni a₀ hr_self_0 hr_self_neg1,
      restrHyperplane_ratLinFactor_eq_zero hβ_ni
        (pole := 0)
        (num := (3 * (m : ℂ) + 2) * bilinPair (ag2Beta ω 0) (ag2Beta ω 0))
        (fun h0 ↦ absurd h0.symm (mul_ne_zero (Nat.cast_ne_zero.mpr (show t ≠ 0 by omega)) hsq))
        (by rw [bilinPair_ag2Beta_self, ht2]; push_cast; ring),
      zero_mul]
  · left
    have hmem0 : ag2Beta ω 0 ∈ (g2ShortRoots ω).filter
        (fun γ ↦ bilinPair ((2 : ℂ) • ag2Beta ω 1) (coroot ((2 : ℂ) • γ)) = 1) := by
      rw [Finset.mem_filter]; refine ⟨mem_g2ShortRoots.mpr ⟨0, Or.inl rfl⟩, ?_⟩
      rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_comm,
        bilinPair_ag2Beta_zero_one, bilinPair_ag2Beta_self]
      field_simp [hsq]
    refine restrHyperplane_finset_prod_eq_zero_of_mem _ hβ_ni hmem0 hS_reg ?_
    refine restrHyperplane_mul_three_eq_zero hβ_ni a₀ hr_self_0 hr_self_neg2 hr_self_1
      (Or.inr (Or.inr ?_))
    exact restrHyperplane_ratLinFactor_eq_zero hβ_ni
      (fun he ↦ by
        rw [bilinPair_ag2Beta_self] at he
        exact Nat.cast_injective.ne (show 1 ≠ t by omega)
          (mul_right_cancel₀ hsq (by linear_combination he)))
      (by dsimp [a₀]; rw [bilinPair_ag2Beta_self, ht1]; push_cast; ring)
  · left
    have hmem0 : ag2Beta ω 0 ∈ (g2ShortRoots ω).filter
        (fun γ ↦ bilinPair ((2 : ℂ) • ag2Beta ω 1) (coroot ((2 : ℂ) • γ)) = 1) := by
      rw [Finset.mem_filter]; refine ⟨mem_g2ShortRoots.mpr ⟨0, Or.inl rfl⟩, ?_⟩
      rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_comm,
        bilinPair_ag2Beta_zero_one, bilinPair_ag2Beta_self]
      field_simp [hsq]
    refine restrHyperplane_finset_prod_eq_zero_of_mem _ hβ_ni hmem0 hS_reg ?_
    refine restrHyperplane_mul_three_eq_zero hβ_ni a₀ hr_self_0 hr_self_neg2 hr_self_1 (Or.inl ?_)
    exact restrHyperplane_ratLinFactor_eq_zero hβ_ni
      (fun h0 ↦ absurd h0.symm (mul_ne_zero (Nat.cast_ne_zero.mpr (show t ≠ 0 by omega)) hsq))
      (by dsimp [a₀]; rw [bilinPair_ag2Beta_self, ht2]; push_cast; ring)

private lemma restrHyperplane_ag2FirstCoeff_neg_two_smul_ag2Beta_one_eq_zero {ω : ℂ} (hω : ω ≠ 0)
    (m : ℕ) (hm : 1 ≤ m) :
    restrHyperplane (ag2Beta ω 0)
        (((3 * m + 2 : ℕ) : ℂ) * bilinPair (ag2Beta ω 0) (ag2Beta ω 0))
      (ag2FirstCoeff ω m (-((2 : ℂ) • ag2Beta ω 1))) = 0 := by
  classical
  obtain ⟨hsq, hβ_ni, hβ0, hβ_pos⟩ := ag2Beta_zero_facts hω
  let a₀ : ℂ := ((3 * m + 2 : ℕ) : ℂ) * ω ^ 2
  have ha₀ : ((3 * m + 2 : ℕ) : ℂ) * bilinPair (ag2Beta ω 0) (ag2Beta ω 0) = a₀ := by
    simp [a₀, bilinPair_ag2Beta_self]
  have hpos_mem : ag2Beta ω 0 ∉ (g2ShortRoots ω).filter
      (fun γ ↦ bilinPair (-((2 : ℂ) • ag2Beta ω 1)) (coroot ((2 : ℂ) • γ)) = 1) := by
    rw [Finset.mem_filter]; rintro ⟨_, hc⟩
    simp only [bilinPair_coroot_two_smul, bilinPair_neg_left, bilinPair_smul_left,
      bilinPair_comm (ag2Beta ω 1), bilinPair_ag2Beta_zero_one, bilinPair_ag2Beta_self] at hc
    field_simp [hsq] at hc; norm_num at hc
  have hS_reg : ∀ γ ∈ (g2ShortRoots ω).filter
      (fun γ ↦ bilinPair (-((2 : ℂ) • ag2Beta ω 1)) (coroot ((2 : ℂ) • γ)) = 1),
      IsRegularAtHyperplane (ag2Beta ω 0) a₀
        (ratLinFactor γ ((3 * (m : ℂ) + 2) * bilinPair γ γ) 0 *
          ratLinFactor γ (-(3 * (m : ℂ)) * bilinPair γ γ) (-(2 : ℂ) * bilinPair γ γ) *
          ratLinFactor γ ((3 * (m : ℂ) - 1) * bilinPair γ γ) (bilinPair γ γ)) := by
    intro γ hγ
    have hγG : γ ∈ g2Roots ω := mem_g2Roots.mpr (Or.inr (Finset.mem_filter.mp hγ).1)
    have hpos : γ ≠ ag2Beta ω 0 := fun h ↦ hpos_mem (h ▸ hγ)
    refine ((isRegularAtHyperplane_ratLinFactor_of_mem_g2Roots hω hm hβ_pos hγG
      (fun hp ↦ (hpos hp).elim)
      (fun _ h0 ↦ absurd (mul_right_cancel₀ hsq (by linear_combination h0))
        (Nat.cast_ne_zero.mpr (show 3 * m + 2 ≠ 0 by omega)))).mul hβ0
      (isRegularAtHyperplane_ratLinFactor_of_mem_g2Roots hω hm hβ_pos hγG
        (fun hp ↦ (hpos hp).elim)
        (fun hn he ↦ by
          dsimp [a₀] at he; push_cast at he
          rw [hn, bilinPair_neg_left, bilinPair_neg_right, neg_neg, bilinPair_ag2Beta_self] at he
          have : (2 : ℤ) = (3 * (m : ℤ) + 2) := Int.cast_injective (α := ℂ) (by
            push_cast; exact mul_right_cancel₀ hsq (by linear_combination -he))
          omega))).mul hβ0
      (isRegularAtHyperplane_ratLinFactor_of_mem_g2Roots hω hm hβ_pos hγG
        (fun hp ↦ (hpos hp).elim)
        (fun hn he ↦ by
          dsimp [a₀] at he; push_cast at he
          rw [hn, bilinPair_neg_left, bilinPair_neg_right, neg_neg, bilinPair_ag2Beta_self] at he
          have : (1 : ℤ) = -(3 * (m : ℤ) + 2) := Int.cast_injective (α := ℂ) (by
            push_cast; exact mul_right_cancel₀ hsq (by linear_combination he))
          omega))
  have hL_reg : IsRegularAtHyperplane (ag2Beta ω 0) a₀
      (∏ γ ∈ (g2LongRoots ω).filter
        (fun γ ↦ bilinPair (-((2 : ℂ) • ag2Beta ω 1)) (coroot ((2 : ℂ) • γ)) = 1),
        ratLinFactor γ ((m : ℂ) * bilinPair γ γ) 0) := by
    have h := isRegularAtHyperplane_longFilter hω hm hβ_pos hβ_ni (by omega : 1 ≤ 3 * m + 2)
      (-((2 : ℂ) • ag2Beta ω 1))
    rwa [ha₀] at h
  have hu_ne : -ag2Beta ω 1 ≠ -ag2Beta ω 0 := fun h ↦ ag2Beta_ne hω (by decide) (neg_injective h)
  have hu_reg : IsRegularAtHyperplane (ag2Beta ω 0) a₀
      (ratLinFactor (-ag2Beta ω 1)
          ((3 * (m : ℂ) + 2) * bilinPair (ag2Beta ω 1) (ag2Beta ω 1)) 0 *
        ratLinFactor (-ag2Beta ω 1)
          (3 * (m : ℂ) * bilinPair (ag2Beta ω 1) (ag2Beta ω 1))
          (-bilinPair (ag2Beta ω 1) (ag2Beta ω 1))) := by
    have h := isRegularAtHyperplane_tailPair hω hm hβ_pos hβ_ni
      (mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨1, Or.inr rfl⟩))) hu_ne
      (by omega : 1 ≤ 3 * m + 2) ((3 * (m : ℂ) + 2) * bilinPair (ag2Beta ω 1) (ag2Beta ω 1))
      (3 * (m : ℂ) * bilinPair (ag2Beta ω 1) (ag2Beta ω 1))
    rw [ha₀] at h
    simpa [bilinPair_ag2Beta_self] using h
  have hmem0 : -ag2Beta ω 0 ∈ (g2ShortRoots ω).filter
      (fun γ ↦ bilinPair (-((2 : ℂ) • ag2Beta ω 1)) (coroot ((2 : ℂ) • γ)) = 1) := by
    rw [Finset.mem_filter]; refine ⟨mem_g2ShortRoots.mpr ⟨0, Or.inr rfl⟩, ?_⟩
    simp only [bilinPair_coroot_two_smul, bilinPair_neg_left, bilinPair_neg_right, neg_neg,
      bilinPair_smul_left, bilinPair_comm (ag2Beta ω 1), bilinPair_ag2Beta_zero_one,
      bilinPair_ag2Beta_self]
    field_simp [hsq]
  rw [ha₀, ag2FirstCoeff_neg_two_smul_ag2Beta]
  refine restrHyperplane_ag2FirstCoeff_short_eq_zero hβ_ni _ _ _ _
    (isRegularAtHyperplane_const_three hβ0 a₀)
    (isRegularAtHyperplane_finset_prod _ hβ0 hS_reg) hL_reg hu_reg (Or.inl ?_)
  refine restrHyperplane_finset_prod_eq_zero_of_mem _ hβ_ni hmem0 hS_reg ?_
  have hr1 := isRegularAtHyperplane_ratLinFactor_neg_self hω hm hβ_pos hβ_ni
    (num := (3 * (m : ℂ) + 2) * bilinPair (-ag2Beta ω 0) (-ag2Beta ω 0)) (pole := 0) (a₀ := a₀)
    (fun h0 ↦ absurd h0.symm (neg_ne_zero.mpr
      (mul_ne_zero (Nat.cast_ne_zero.mpr (show 3 * m + 2 ≠ 0 by omega)) hsq)))
  have hr2 := isRegularAtHyperplane_ratLinFactor_neg_self hω hm hβ_pos hβ_ni
    (num := -(3 * (m : ℂ)) * bilinPair (-ag2Beta ω 0) (-ag2Beta ω 0))
    (pole := -(2 : ℂ) * bilinPair (-ag2Beta ω 0) (-ag2Beta ω 0)) (a₀ := a₀)
    (fun he ↦ by
      dsimp [a₀] at he; push_cast at he
      rw [bilinPair_neg_left, bilinPair_neg_right, neg_neg, bilinPair_ag2Beta_self] at he
      have : (2 : ℤ) = (3 * (m : ℤ) + 2) := Int.cast_injective (α := ℂ) (by
        push_cast; exact mul_right_cancel₀ hsq (by linear_combination -he))
      omega)
  have hr3 := isRegularAtHyperplane_ratLinFactor_neg_self hω hm hβ_pos hβ_ni
    (num := (3 * (m : ℂ) - 1) * bilinPair (-ag2Beta ω 0) (-ag2Beta ω 0))
    (pole := bilinPair (-ag2Beta ω 0) (-ag2Beta ω 0)) (a₀ := a₀)
    (fun he ↦ by
      dsimp [a₀] at he; push_cast at he
      rw [bilinPair_neg_left, bilinPair_neg_right, neg_neg, bilinPair_ag2Beta_self] at he
      have : (1 : ℤ) = -(3 * (m : ℤ) + 2) := Int.cast_injective (α := ℂ) (by
        push_cast; exact mul_right_cancel₀ hsq (by linear_combination he))
      omega)
  refine restrHyperplane_mul_three_eq_zero hβ_ni a₀ hr1 hr2 hr3 (Or.inr (Or.inl ?_))
  exact restrHyperplane_ratLinFactor_neg_eq_zero hβ_ni
    (fun he ↦ by
      dsimp [a₀] at he; push_cast at he
      rw [bilinPair_neg_left, bilinPair_neg_right, neg_neg, bilinPair_ag2Beta_self] at he
      have : (2 : ℤ) = (3 * (m : ℤ) + 2) := Int.cast_injective (α := ℂ) (by
        push_cast; exact mul_right_cancel₀ hsq (by linear_combination -he))
      omega)
    (by
      rw [bilinPair_neg_left, bilinPair_neg_right, neg_neg, bilinPair_ag2Beta_self]
      dsimp [a₀]; push_cast; ring)

private lemma restrHyperplane_ag2FirstCoeff_neg_two_smul_ag2Alpha_one_eq_zero {ω : ℂ} (hω : ω ≠ 0)
    (m : ℕ) (hm : 1 ≤ m) {t : ℕ} (ht : 1 ≤ t)
    (ht_cond : t = 3 * m - 2 ∨ t = 3 * m ∨ t = 3 * m + 2) :
    restrHyperplane (ag2Beta ω 0) ((t : ℂ) * bilinPair (ag2Beta ω 0) (ag2Beta ω 0))
      (ag2FirstCoeff ω m (-((2 : ℂ) • ag2Alpha ω 1))) = 0 := by
  classical
  obtain ⟨hsq, hβ_ni, hβ0, hβ_pos⟩ := ag2Beta_zero_facts hω
  let a₀ : ℂ := (t : ℂ) * ω ^ 2
  have ha₀ : (t : ℂ) * bilinPair (ag2Beta ω 0) (ag2Beta ω 0) = a₀ := by
    simp [a₀, bilinPair_ag2Beta_self]
  have hneg_mem : -ag2Beta ω 0 ∉ (g2ShortRoots ω).filter
      (fun γ ↦ bilinPair (-((2 : ℂ) • ag2Alpha ω 1)) (coroot ((2 : ℂ) • γ)) = 3) := by
    rw [Finset.mem_filter]; rintro ⟨_, hc⟩
    simp only [bilinPair_coroot_two_smul, bilinPair_neg_left, bilinPair_neg_right, neg_neg,
      bilinPair_smul_left, bilinPair_ag2Alpha_one_ag2Beta_zero, bilinPair_ag2Beta_self] at hc
    field_simp [hsq] at hc; norm_num at hc
  have hS_reg := isRegularAtHyperplane_shortFilter_typeL_ag2Beta_zero hω hm ht
    (-((2 : ℂ) • ag2Alpha ω 1)) hneg_mem
  have hL_reg : IsRegularAtHyperplane (ag2Beta ω 0) a₀
      (∏ γ ∈ (g2LongRoots ω).filter
        (fun γ ↦ bilinPair (-((2 : ℂ) • ag2Alpha ω 1)) (coroot ((2 : ℂ) • γ)) = 1),
        ratLinFactor γ ((m : ℂ) * bilinPair γ γ) 0) := by
    have h := isRegularAtHyperplane_longFilter hω hm hβ_pos hβ_ni ht (-((2 : ℂ) • ag2Alpha ω 1))
    rwa [ha₀] at h
  have hneq_neg : -ag2Alpha ω 1 ≠ -ag2Beta ω 0 := fun h ↦
    ag2Alpha_ne_ag2Beta hω 1 0 (neg_injective h)
  have hu_reg : IsRegularAtHyperplane (ag2Beta ω 0) a₀
      (ratLinFactor (-ag2Alpha ω 1)
          ((m : ℂ) * bilinPair (ag2Alpha ω 1) (ag2Alpha ω 1)) 0 *
        ratLinFactor (-ag2Alpha ω 1)
          ((m : ℂ) * bilinPair (ag2Alpha ω 1) (ag2Alpha ω 1))
          (-bilinPair (ag2Alpha ω 1) (ag2Alpha ω 1))) := by
    have h := isRegularAtHyperplane_tailPair hω hm hβ_pos hβ_ni
      (mem_g2Roots.mpr (Or.inl (mem_g2LongRoots.mpr ⟨1, Or.inr rfl⟩))) hneq_neg ht
      ((m : ℂ) * bilinPair (ag2Alpha ω 1) (ag2Alpha ω 1))
      ((m : ℂ) * bilinPair (ag2Alpha ω 1) (ag2Alpha ω 1))
    rw [ha₀, bilinPair_neg_left, bilinPair_neg_right, neg_neg] at h
    exact h
  have hmem0 : ag2Beta ω 0 ∈ (g2ShortRoots ω).filter
      (fun γ ↦ bilinPair (-((2 : ℂ) • ag2Alpha ω 1)) (coroot ((2 : ℂ) • γ)) = 3) := by
    rw [Finset.mem_filter]; refine ⟨mem_g2ShortRoots.mpr ⟨0, Or.inl rfl⟩, ?_⟩
    simp only [bilinPair_coroot_two_smul, bilinPair_neg_left, bilinPair_smul_left,
      bilinPair_ag2Alpha_one_ag2Beta_zero, bilinPair_ag2Beta_self]
    field_simp [hsq]
  rw [ha₀, ag2FirstCoeff_neg_two_smul_ag2Alpha hω]
  refine restrHyperplane_ag2FirstCoeff_long_eq_zero hβ_ni _ _ _
    (isRegularAtHyperplane_finset_prod _ hβ0 hS_reg) hL_reg hu_reg (Or.inr (Or.inl ?_))
  refine restrHyperplane_finset_prod_eq_zero_of_mem _ hβ_ni hmem0 hS_reg ?_
  have hr1 := isRegularAtHyperplane_ratLinFactor_self hω hm hβ_pos hβ_ni
    (num := (3 * (m : ℂ) + 2) * bilinPair (ag2Beta ω 0) (ag2Beta ω 0)) (pole := 0) (a₀ := a₀)
    (fun h0 ↦ absurd h0.symm (mul_ne_zero (Nat.cast_ne_zero.mpr (show t ≠ 0 by omega)) hsq))
  have hr2 := isRegularAtHyperplane_ratLinFactor_self hω hm hβ_pos hβ_ni
    (num := (3 * (m : ℂ) + 1) * bilinPair (ag2Beta ω 0) (ag2Beta ω 0))
    (pole := -bilinPair (ag2Beta ω 0) (ag2Beta ω 0)) (a₀ := a₀)
    (fun he ↦ by
      rw [bilinPair_ag2Beta_self] at he
      have : (-1 : ℤ) = (t : ℤ) := Int.cast_injective (α := ℂ) (by
        push_cast; exact mul_right_cancel₀ hsq (by linear_combination he))
      omega)
  have hr3 := isRegularAtHyperplane_ratLinFactor_self hω hm hβ_pos hβ_ni
    (num := 3 * (m : ℂ) * bilinPair (ag2Beta ω 0) (ag2Beta ω 0))
    (pole := -(2 : ℂ) * bilinPair (ag2Beta ω 0) (ag2Beta ω 0)) (a₀ := a₀)
    (fun he ↦ by
      rw [bilinPair_ag2Beta_self] at he
      have : (-2 : ℤ) = (t : ℤ) := Int.cast_injective (α := ℂ) (by
        push_cast; exact mul_right_cancel₀ hsq he)
      omega)
  refine restrHyperplane_mul_three_eq_zero hβ_ni a₀ hr1 hr2 hr3 ?_
  rcases ht_cond with ht1 | ht2 | ht3
  · right; right
    exact restrHyperplane_ratLinFactor_eq_zero hβ_ni
      (fun he ↦ by
        rw [bilinPair_ag2Beta_self] at he
        have : (-2 : ℤ) = (t : ℤ) := Int.cast_injective (α := ℂ) (by
          push_cast; exact mul_right_cancel₀ hsq he)
        omega)
      (by
        have hm2 : 2 ≤ 3 * m := by omega
        dsimp [a₀]; rw [bilinPair_ag2Beta_self, ht1]; push_cast [hm2]; ring)
  · right; left
    exact restrHyperplane_ratLinFactor_eq_zero hβ_ni
      (fun he ↦ by
        rw [bilinPair_ag2Beta_self] at he
        have : (-1 : ℤ) = (t : ℤ) := Int.cast_injective (α := ℂ) (by
          push_cast; exact mul_right_cancel₀ hsq (by linear_combination he))
        omega)
      (by dsimp [a₀]; rw [bilinPair_ag2Beta_self, ht2]; push_cast; ring)
  · left
    exact restrHyperplane_ratLinFactor_eq_zero hβ_ni
      (fun h0 ↦ absurd h0.symm (mul_ne_zero (Nat.cast_ne_zero.mpr (show t ≠ 0 by omega)) hsq))
      (by dsimp [a₀]; rw [bilinPair_ag2Beta_self, ht3]; push_cast; ring)

private lemma isRegularAtHyperplane_shortFilter_three_at_ag2Alpha_zero {ω : ℂ} (hω : ω ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) (a₀ : ℂ) (τ : Fin 2 → ℂ) (c : ℂ)
    [DecidablePred (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = c)]
    (n₁ p₁ n₂ p₂ n₃ p₃ : (Fin 2 → ℂ) → ℂ) :
    IsRegularAtHyperplane (ag2Alpha ω 0) a₀
      (∏ γ ∈ (g2ShortRoots ω).filter (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = c),
        ratLinFactor γ (n₁ γ) (p₁ γ) * ratLinFactor γ (n₂ γ) (p₂ γ) *
          ratLinFactor γ (n₃ γ) (p₃ γ)) := by
  obtain ⟨_, _, hα0, _⟩ := ag2Alpha_zero_facts hω
  refine isRegularAtHyperplane_finset_prod _ hα0 fun γ hγ ↦ ?_
  have hγS := (Finset.mem_filter.mp hγ).1
  exact ((isRegularAtHyperplane_ratLinFactor_short_at_ag2Alpha_zero hω hm a₀ hγS _ _).mul hα0
    (isRegularAtHyperplane_ratLinFactor_short_at_ag2Alpha_zero hω hm a₀ hγS _ _)).mul hα0
    (isRegularAtHyperplane_ratLinFactor_short_at_ag2Alpha_zero hω hm a₀ hγS _ _)

private lemma restrHyperplane_longFilter_mem_ag2Alpha_zero_eq_zero {ω : ℂ} (hω : ω ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) (τ : Fin 2 → ℂ)
    [DecidablePred (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = 1)]
    (hmem : ag2Alpha ω 0 ∈ (g2LongRoots ω).filter
      (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = 1)) :
    restrHyperplane (ag2Alpha ω 0) ((m : ℂ) * bilinPair (ag2Alpha ω 0) (ag2Alpha ω 0))
      (∏ γ ∈ (g2LongRoots ω).filter (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = 1),
        ratLinFactor γ ((m : ℂ) * bilinPair γ γ) 0) = 0 := by
  obtain ⟨_, hα_ni, _, hα_pos⟩ := ag2Alpha_zero_facts hω
  refine restrHyperplane_finset_prod_eq_zero_of_mem _ hα_ni hmem
    (fun γ hγ ↦ isRegularAtHyperplane_ratLinFactor_of_mem_g2Roots hω hm hα_pos
      (mem_g2Roots.mpr (Or.inl (Finset.mem_filter.mp hγ).1))
      (fun _ h0 ↦ (mul_ne_zero (Nat.cast_ne_zero.mpr (show m ≠ 0 by omega)) hα_ni) h0.symm)
      (fun _ h0 ↦ (neg_ne_zero.mpr
        (mul_ne_zero (Nat.cast_ne_zero.mpr (show m ≠ 0 by omega)) hα_ni)) h0.symm)) ?_
  exact restrHyperplane_ratLinFactor_eq_zero hα_ni
    (fun h0 ↦ (mul_ne_zero (Nat.cast_ne_zero.mpr (show m ≠ 0 by omega)) hα_ni) h0.symm)
    (by rw [zero_add])

private lemma restrHyperplane_ag2FirstCoeff_two_smul_ag2Alpha_zero_eq_zero {ω : ℂ} (hω : ω ≠ 0)
    (m : ℕ) (hm : 1 ≤ m) {t : ℕ} (ht : 1 ≤ t) (ht_cond : t = m ∨ t = m - 1) :
    restrHyperplane (ag2Alpha ω 0) ((t : ℂ) * bilinPair (ag2Alpha ω 0) (ag2Alpha ω 0))
      (ag2FirstCoeff ω m ((2 : ℂ) • ag2Alpha ω 0)) = 0 := by
  classical
  obtain ⟨_, hα_ni, _, hα_pos⟩ := ag2Alpha_zero_facts hω
  let a₀ : ℂ := (t : ℂ) * bilinPair (ag2Alpha ω 0) (ag2Alpha ω 0)
  have hS_reg := isRegularAtHyperplane_shortFilter_three_at_ag2Alpha_zero hω hm a₀
    ((2 : ℂ) • ag2Alpha ω 0) 3
    (fun γ ↦ (3 * (m : ℂ) + 2) * bilinPair γ γ) (fun _ ↦ 0)
    (fun γ ↦ (3 * (m : ℂ) + 1) * bilinPair γ γ) (fun γ ↦ -bilinPair γ γ)
    (fun γ ↦ 3 * (m : ℂ) * bilinPair γ γ) (fun γ ↦ -(2 : ℂ) * bilinPair γ γ)
  have hL_reg := isRegularAtHyperplane_longFilter hω hm hα_pos hα_ni ht ((2 : ℂ) • ag2Alpha ω 0)
  have hne_neg : ag2Alpha ω 0 ≠ -ag2Alpha ω 0 := fun h ↦ by
    have h1 := congrFun h 1
    simp only [ag2Alpha_zero_one, Pi.neg_apply] at h1
    exact mul_ne_zero hω sqrt3C_ne_zero (by linear_combination h1 / 2)
  have hu_reg := isRegularAtHyperplane_tailPair hω hm hα_pos hα_ni
    (mem_g2Roots.mpr (Or.inl (mem_g2LongRoots.mpr ⟨0, Or.inl rfl⟩))) hne_neg ht
    ((m : ℂ) * bilinPair (ag2Alpha ω 0) (ag2Alpha ω 0))
    ((m : ℂ) * bilinPair (ag2Alpha ω 0) (ag2Alpha ω 0))
  rw [ag2FirstCoeff_two_smul_ag2Alpha hω]
  refine restrHyperplane_ag2FirstCoeff_long_eq_zero hα_ni _ _ _ hS_reg hL_reg hu_reg
    (Or.inr (Or.inr ?_))
  have hr1 := isRegularAtHyperplane_ratLinFactor_self hω hm hα_pos hα_ni
    (a₀ := a₀) (num := (m : ℂ) * bilinPair (ag2Alpha ω 0) (ag2Alpha ω 0)) (pole := 0)
    (fun h0 ↦ absurd h0.symm (mul_ne_zero (Nat.cast_ne_zero.mpr (show t ≠ 0 by omega)) hα_ni))
  have hr2 := isRegularAtHyperplane_ratLinFactor_self hω hm hα_pos hα_ni
    (a₀ := a₀) (num := (m : ℂ) * bilinPair (ag2Alpha ω 0) (ag2Alpha ω 0))
    (pole := -bilinPair (ag2Alpha ω 0) (ag2Alpha ω 0))
    (fun he ↦ by
      have h' : (-1 : ℂ) = (t : ℂ) := mul_right_cancel₀ hα_ni (by linear_combination he)
      have h'' : (-1 : ℤ) = (t : ℤ) := Int.cast_injective (by push_cast; exact h')
      omega)
  change restrHyperplane (ag2Alpha ω 0) a₀ _ = 0
  rw [restrHyperplane_mul hα_ni a₀ hr1 hr2]
  rcases ht_cond with ht1 | ht2
  · rw [restrHyperplane_ratLinFactor_eq_zero hα_ni
      (pole := 0) (num := (m : ℂ) * bilinPair (ag2Alpha ω 0) (ag2Alpha ω 0))
      (fun h0 ↦ absurd h0.symm (mul_ne_zero (Nat.cast_ne_zero.mpr (show t ≠ 0 by omega)) hα_ni))
      (by rw [ht1, zero_add]), zero_mul]
  · rw [restrHyperplane_ratLinFactor_eq_zero hα_ni
      (pole := -bilinPair (ag2Alpha ω 0) (ag2Alpha ω 0))
      (num := (m : ℂ) * bilinPair (ag2Alpha ω 0) (ag2Alpha ω 0))
      (fun he ↦ by
        have h' : (-1 : ℂ) = (t : ℂ) := mul_right_cancel₀ hα_ni (by linear_combination he)
        have h'' : (-1 : ℤ) = (t : ℤ) := Int.cast_injective (by push_cast; exact h')
        omega)
      (by dsimp [a₀]; rw [ht2]; push_cast [hm]; ring), mul_zero]

private lemma restrHyperplane_ag2FirstCoeff_two_smul_ag2Beta_one_at_ag2Alpha_zero_eq_zero
    {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    restrHyperplane (ag2Alpha ω 0) ((m : ℂ) * bilinPair (ag2Alpha ω 0) (ag2Alpha ω 0))
      (ag2FirstCoeff ω m ((2 : ℂ) • ag2Beta ω 1)) = 0 := by
  classical
  obtain ⟨hsq, hα_ni, hα0, hα_pos⟩ := ag2Alpha_zero_facts hω
  let a₀ : ℂ := (m : ℂ) * bilinPair (ag2Alpha ω 0) (ag2Alpha ω 0)
  have hS_reg := isRegularAtHyperplane_shortFilter_three_at_ag2Alpha_zero hω hm a₀
    ((2 : ℂ) • ag2Beta ω 1) 1
    (fun γ ↦ (3 * (m : ℂ) + 2) * bilinPair γ γ) (fun _ ↦ 0)
    (fun γ ↦ -(3 * (m : ℂ)) * bilinPair γ γ) (fun γ ↦ -(2 : ℂ) * bilinPair γ γ)
    (fun γ ↦ (3 * (m : ℂ) - 1) * bilinPair γ γ) (fun γ ↦ bilinPair γ γ)
  have hL_reg := isRegularAtHyperplane_longFilter hω hm hα_pos hα_ni hm ((2 : ℂ) • ag2Beta ω 1)
  have hu_ne : ag2Beta ω 1 ≠ -ag2Alpha ω 0 := fun h ↦ by
    have hs := congrArg (fun v ↦ bilinPair v v) h
    rw [bilinPair_ag2Beta_self, bilinPair_neg_left, bilinPair_neg_right, neg_neg,
      bilinPair_ag2Alpha_self] at hs
    exact pow_ne_zero 2 hω (by linear_combination -hs / 2)
  have hu_reg := isRegularAtHyperplane_tailPair hω hm hα_pos hα_ni
    (mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨1, Or.inl rfl⟩))) hu_ne hm
    ((3 * (m : ℂ) + 2) * bilinPair (ag2Beta ω 1) (ag2Beta ω 1))
    (3 * (m : ℂ) * bilinPair (ag2Beta ω 1) (ag2Beta ω 1))
  have hmem0 : ag2Alpha ω 0 ∈ (g2LongRoots ω).filter
      (fun γ ↦ bilinPair ((2 : ℂ) • ag2Beta ω 1) (coroot ((2 : ℂ) • γ)) = 1) := by
    rw [Finset.mem_filter]; refine ⟨mem_g2LongRoots.mpr ⟨0, Or.inl rfl⟩, ?_⟩
    rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_comm,
      bilinPair_ag2Alpha_zero_ag2Beta_one, bilinPair_ag2Alpha_self]
    field_simp [hsq]
  rw [ag2FirstCoeff_two_smul_ag2Beta]
  refine restrHyperplane_ag2FirstCoeff_short_eq_zero hα_ni _ _ _ _
    (isRegularAtHyperplane_const_three hα0 a₀) hS_reg hL_reg hu_reg (Or.inr (Or.inl ?_))
  exact restrHyperplane_longFilter_mem_ag2Alpha_zero_eq_zero hω hm _ hmem0

private lemma restrHyperplane_ag2FirstCoeff_two_smul_ag2Alpha_one_at_ag2Alpha_zero_eq_zero
    {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    restrHyperplane (ag2Alpha ω 0) ((m : ℂ) * bilinPair (ag2Alpha ω 0) (ag2Alpha ω 0))
      (ag2FirstCoeff ω m ((2 : ℂ) • ag2Alpha ω 1)) = 0 := by
  classical
  obtain ⟨hsq, hα_ni, _, hα_pos⟩ := ag2Alpha_zero_facts hω
  let a₀ : ℂ := (m : ℂ) * bilinPair (ag2Alpha ω 0) (ag2Alpha ω 0)
  have hS_reg := isRegularAtHyperplane_shortFilter_three_at_ag2Alpha_zero hω hm a₀
    ((2 : ℂ) • ag2Alpha ω 1) 3
    (fun γ ↦ (3 * (m : ℂ) + 2) * bilinPair γ γ) (fun _ ↦ 0)
    (fun γ ↦ (3 * (m : ℂ) + 1) * bilinPair γ γ) (fun γ ↦ -bilinPair γ γ)
    (fun γ ↦ 3 * (m : ℂ) * bilinPair γ γ) (fun γ ↦ -(2 : ℂ) * bilinPair γ γ)
  have hL_reg := isRegularAtHyperplane_longFilter hω hm hα_pos hα_ni hm ((2 : ℂ) • ag2Alpha ω 1)
  have hu_ne : ag2Alpha ω 1 ≠ -ag2Alpha ω 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp only [ag2Alpha_one_zero, Pi.neg_apply, ag2Alpha_zero_zero, neg_zero] at h0
    exact hω (by linear_combination -(2 / 3 : ℂ) * h0)
  have hu_reg := isRegularAtHyperplane_tailPair hω hm hα_pos hα_ni
    (mem_g2Roots.mpr (Or.inl (mem_g2LongRoots.mpr ⟨1, Or.inl rfl⟩))) hu_ne hm
    ((m : ℂ) * bilinPair (ag2Alpha ω 1) (ag2Alpha ω 1))
    ((m : ℂ) * bilinPair (ag2Alpha ω 1) (ag2Alpha ω 1))
  have hmem0 : ag2Alpha ω 0 ∈ (g2LongRoots ω).filter
      (fun γ ↦ bilinPair ((2 : ℂ) • ag2Alpha ω 1) (coroot ((2 : ℂ) • γ)) = 1) := by
    rw [Finset.mem_filter]; refine ⟨mem_g2LongRoots.mpr ⟨0, Or.inl rfl⟩, ?_⟩
    rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_comm,
      bilinPair_ag2Alpha_zero_one, bilinPair_ag2Alpha_self]
    field_simp [hsq]
  rw [ag2FirstCoeff_two_smul_ag2Alpha hω]
  refine restrHyperplane_ag2FirstCoeff_long_eq_zero hα_ni _ _ _ hS_reg hL_reg hu_reg (Or.inl ?_)
  exact restrHyperplane_longFilter_mem_ag2Alpha_zero_eq_zero hω hm _ hmem0

/-! ### 3. Off-Axiomatics Verification and Theorem 4.2 (Ring Preservation) -/

private lemma memSignedShifts_of_int {A : Finset ℕ} {w : ℂ} {k : ℤ}
    (hw : w = (k : ℂ)) (hk : Int.natAbs k ∈ A) : MemSignedShifts A w := by
  refine ⟨Int.natAbs k, hk, ?_⟩
  rcases Int.natAbs_eq k with h | h
  · left; rw [hw, h]; simp
  · right; rw [hw, h]; simp

private lemma int_sub_nat_ne_zero_of_cast {t : ℕ} {k : ℤ}
    (h : (t : ℂ) - (k : ℂ) ≠ 0) : (t : ℤ) - k ≠ 0 :=
  fun hz ↦ h (by exact_mod_cast hz)

/-- Verification of the off-axiomatics hyperplane conditions (`SatisfiesOffAxiomatics`) for
`ag2FirstCoeff ω m` along $\alpha = \beta_1$. -/
theorem satisfiesOffAxiomatics_ag2FirstCoeff_ag2Beta_zero {ω : ℂ} (hω : ω ≠ 0) (m : ℕ)
    (hm : 1 ≤ m) :
    SatisfiesOffAxiomatics (twoG2Shifts ω) (ag2Config ω hω m hm).axiomShifts
      (ag2FirstCoeff ω m) (ag2Beta ω 0) := by
  have hsq : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  have hβ_ni := bilinPair_ag2Beta_self_ne_zero hω 0
  have hα_ni := bilinPair_ag2Alpha_self_ne_zero hω 0
  have hβ_red : ag2Beta ω 0 ∈ (ag2Config ω hω m hm).reducedPosRoots := by
    rw [ag2Config_reducedPosRoots]
    exact mem_g2PosRoots.mpr (Or.inr (mem_g2ShortPosRoots.mpr ⟨0, rfl⟩))
  have hα_pos : ag2Alpha ω 0 ∈ (ag2Config ω hω m hm).posRoots := by
    rw [ag2Config_posRoots]
    exact mem_ag2PosRoots.mpr (Or.inl (mem_g2PosRoots.mpr
      (Or.inl (mem_g2LongPosRoots.mpr ⟨0, rfl⟩))))
  let sα := orthoReflectEquiv (ag2Alpha ω 0) hα_ni
  have hsα_mem : sα ∈ weylGroup (ag2Config ω hω m hm) :=
    orthoReflectEquiv_mem_weylGroup_of_mem_posRoots hα_pos
  have hsα_fix : sα (ag2Beta ω 0) = ag2Beta ω 0 := by
    simp [sα, orthoReflect_ag2Alpha_zero_ag2Beta_zero]
  have hD₂ := satisfiesSingularityCond_ag2FirstCoeff hω m hm
  have hD₃ := satisfiesSymmetryCond_ag2FirstCoeff hω m hm
  have hS := isWeylInvariantShifts_twoG2Shifts hω m hm
  have htwo : ∀ u ∈ g2Roots ω, (2 : ℂ) • u ∈ twoG2Shifts ω := fun u hu ↦
    mem_twoG2Shifts.mpr ⟨u, hu, rfl⟩
  have off_of_abs {τ : Fin 2 → ℂ} (hτ : τ ∈ twoG2Shifts ω)
      (h : ∀ t ∈ (ag2Config ω hω m hm).axiomShifts (ag2Beta ω 0),
        ¬ MemSignedShifts ((ag2Config ω hω m hm).axiomShifts (ag2Beta ω 0))
          ((t : ℂ) + bilinPair τ (coroot ((2 : ℂ) • ag2Beta ω 0))) →
        (t : ℂ) + bilinPair τ (coroot ((2 : ℂ) • ag2Beta ω 0)) ≠ 0 →
        restrHyperplane (ag2Beta ω 0) ((t : ℂ) * bilinPair (ag2Beta ω 0) (ag2Beta ω 0))
          (ag2FirstCoeff ω m τ) = 0) :
      SatisfiesOffAxiomaticsAt (twoG2Shifts ω) (ag2Config ω hω m hm).axiomShifts
        (ag2FirstCoeff ω m) (ag2Beta ω 0) τ :=
    (satisfiesOffAxiomaticsAt_iff_of_singularityCond hD₂ hβ_red hτ).mpr fun t ht hns hne0 ↦
      Or.inl (h t ht hns hne0)
  have hβ1 : SatisfiesOffAxiomaticsAt (twoG2Shifts ω) (ag2Config ω hω m hm).axiomShifts
      (ag2FirstCoeff ω m) (ag2Beta ω 0) ((2 : ℂ) • ag2Beta ω 1) := by
    refine off_of_abs (htwo _ (mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨1, Or.inl rfl⟩))))
      fun t ht hns _ ↦ ?_
    rw [ag2Config_axiomShifts_ag2Beta] at ht hns
    have hcor : bilinPair ((2 : ℂ) • ag2Beta ω 1) (coroot ((2 : ℂ) • ag2Beta ω 0)) = 1 := by
      rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_comm,
        bilinPair_ag2Beta_zero_one, bilinPair_ag2Beta_self]; field_simp [hsq]
    rw [hcor] at hns
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at ht
    have ht_eq : t = 3 * m ∨ t = 3 * m + 2 := by
      by_contra hnot
      exact hns (memSignedShifts_of_int (k := (t : ℤ) + 1) (by push_cast; ring) (by
        simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega))
    exact restrHyperplane_ag2FirstCoeff_two_smul_ag2Beta_eq_zero hω m hm (Or.inr rfl)
      (by omega) (Or.inr ⟨rfl, ht_eq⟩)
  have hnegβ1 : SatisfiesOffAxiomaticsAt (twoG2Shifts ω) (ag2Config ω hω m hm).axiomShifts
      (ag2FirstCoeff ω m) (ag2Beta ω 0) (-((2 : ℂ) • ag2Beta ω 1)) := by
    refine off_of_abs (by
      simpa [smul_neg] using htwo _
        (mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨1, Or.inr rfl⟩))))
      fun t ht hns hne0 ↦ ?_
    rw [ag2Config_axiomShifts_ag2Beta] at ht hns
    have hcor : bilinPair (-((2 : ℂ) • ag2Beta ω 1)) (coroot ((2 : ℂ) • ag2Beta ω 0)) = -1 := by
      rw [bilinPair_coroot_two_smul, bilinPair_neg_left, bilinPair_smul_left,
        bilinPair_comm (ag2Beta ω 1), bilinPair_ag2Beta_zero_one, bilinPair_ag2Beta_self]
      field_simp [hsq]
    rw [hcor] at hns hne0
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at ht
    have ht_eq : t = 3 * m + 2 := by
      by_contra hnot
      have ht1 : (t : ℤ) - 1 ≠ 0 :=
        int_sub_nat_ne_zero_of_cast (k := 1) (by simpa [sub_eq_add_neg] using hne0)
      exact hns (memSignedShifts_of_int (k := (t : ℤ) - 1) (by push_cast; ring) (by
        simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega))
    rw [ht_eq]
    exact restrHyperplane_ag2FirstCoeff_neg_two_smul_ag2Beta_one_eq_zero hω m hm
  have hα1 : SatisfiesOffAxiomaticsAt (twoG2Shifts ω) (ag2Config ω hω m hm).axiomShifts
      (ag2FirstCoeff ω m) (ag2Beta ω 0) ((2 : ℂ) • ag2Alpha ω 1) := by
    refine off_of_abs (htwo _ (mem_g2Roots.mpr (Or.inl (mem_g2LongRoots.mpr ⟨1, Or.inl rfl⟩))))
      fun t ht hns hne0 ↦ ?_
    exfalso
    rw [ag2Config_axiomShifts_ag2Beta] at ht hns
    have hcor : bilinPair ((2 : ℂ) • ag2Alpha ω 1) (coroot ((2 : ℂ) • ag2Beta ω 0)) = -3 := by
      rw [bilinPair_coroot_two_smul, bilinPair_smul_left,
        bilinPair_ag2Alpha_one_ag2Beta_zero, bilinPair_ag2Beta_self]
      field_simp [hsq]
    rw [hcor] at hns hne0
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at ht
    have ht3 : (t : ℤ) - 3 ≠ 0 :=
      int_sub_nat_ne_zero_of_cast (k := 3) (by simpa [sub_eq_add_neg] using hne0)
    exact hns (memSignedShifts_of_int (k := (t : ℤ) - 3) (by push_cast; ring) (by
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega))
  have hnegα1 : SatisfiesOffAxiomaticsAt (twoG2Shifts ω) (ag2Config ω hω m hm).axiomShifts
      (ag2FirstCoeff ω m) (ag2Beta ω 0) (-((2 : ℂ) • ag2Alpha ω 1)) := by
    refine off_of_abs (by
      simpa [smul_neg] using htwo _
        (mem_g2Roots.mpr (Or.inl (mem_g2LongRoots.mpr ⟨1, Or.inr rfl⟩))))
      fun t ht hns _ ↦ ?_
    rw [ag2Config_axiomShifts_ag2Beta] at ht hns
    have hcor : bilinPair (-((2 : ℂ) • ag2Alpha ω 1)) (coroot ((2 : ℂ) • ag2Beta ω 0)) = 3 := by
      rw [bilinPair_coroot_two_smul, bilinPair_neg_left, bilinPair_smul_left,
        bilinPair_ag2Alpha_one_ag2Beta_zero, bilinPair_ag2Beta_self]
      field_simp [hsq]
    rw [hcor] at hns
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at ht
    have ht_eq : t = 3 * m - 2 ∨ t = 3 * m ∨ t = 3 * m + 2 := by
      by_contra hnot
      exact hns (memSignedShifts_of_int (k := (t : ℤ) + 3) (by push_cast; ring) (by
        simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega))
    exact restrHyperplane_ag2FirstCoeff_neg_two_smul_ag2Alpha_one_eq_zero hω m hm
      (by rcases ht with ⟨h1, _⟩ | rfl <;> omega) ht_eq
  intro τ hτ
  obtain ⟨u, hu, rfl⟩ := mem_twoG2Shifts.mp hτ
  rcases mem_g2Roots.mp hu with huL | huS
  · rcases mem_g2LongRoots.mp huL with ⟨i, hi_eq⟩
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl <;> rcases hi_eq with rfl | rfl
    · refine off_of_abs hτ fun t ht hns _ ↦ ?_
      exfalso
      have hcor : bilinPair ((2 : ℂ) • ag2Alpha ω 0) (coroot ((2 : ℂ) • ag2Beta ω 0)) = 0 := by
        simp [bilinPair_coroot_two_smul]
      rw [hcor, add_zero] at hns
      exact hns ⟨t, ht, Or.inl rfl⟩
    · refine off_of_abs hτ fun t ht hns _ ↦ ?_
      exfalso
      have hcor :
          bilinPair ((2 : ℂ) • (-ag2Alpha ω 0)) (coroot ((2 : ℂ) • ag2Beta ω 0)) = 0 := by
        simp [bilinPair_coroot_two_smul]
      rw [hcor, add_zero] at hns
      exact hns ⟨t, ht, Or.inl rfl⟩
    · exact hα1
    · simpa [smul_neg] using hnegα1
    · have hs : sα (-((2 : ℂ) • ag2Alpha ω 1)) = (2 : ℂ) • ag2Alpha ω 2 := by
        simp [sα, orthoReflect_ag2Alpha_zero_ag2Alpha_one hω]
      have hmem1 : -((2 : ℂ) • ag2Alpha ω 1) ∈ twoG2Shifts ω := by
        simpa [smul_neg] using htwo _
          (mem_g2Roots.mpr (Or.inl (mem_g2LongRoots.mpr ⟨1, Or.inr rfl⟩)))
      rw [← hs]
      exact (satisfiesOffAxiomaticsAt_weylGroup_iff_of_fix hS hD₃ hsα_mem hsα_fix hmem1).mpr hnegα1
    · have hs : sα ((2 : ℂ) • ag2Alpha ω 1) = (2 : ℂ) • (-ag2Alpha ω 2) := by
        simp [sα, orthoReflect_ag2Alpha_zero_ag2Alpha_one hω, smul_neg]
      have hmem1 : (2 : ℂ) • ag2Alpha ω 1 ∈ twoG2Shifts ω :=
        htwo _ (mem_g2Roots.mpr (Or.inl (mem_g2LongRoots.mpr ⟨1, Or.inl rfl⟩)))
      rw [← hs]
      exact (satisfiesOffAxiomaticsAt_weylGroup_iff_of_fix hS hD₃ hsα_mem hsα_fix hmem1).mpr hα1
  · rcases mem_g2ShortRoots.mp huS with ⟨i, hi_eq⟩
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl <;> rcases hi_eq with rfl | rfl
    · refine off_of_abs hτ fun t ht hns _ ↦ ?_
      rw [ag2Config_axiomShifts_ag2Beta] at ht hns
      have hcor : bilinPair ((2 : ℂ) • ag2Beta ω 0) (coroot ((2 : ℂ) • ag2Beta ω 0)) = 2 := by
        rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Beta_self]
        field_simp [hsq]
      rw [hcor] at hns
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at ht
      have ht_eq : t = 3 * m - 1 ∨ t = 3 * m + 2 := by
        by_contra hnot
        exact hns (memSignedShifts_of_int (k := (t : ℤ) + 2) (by push_cast; ring) (by
          simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega))
      exact restrHyperplane_ag2FirstCoeff_two_smul_ag2Beta_eq_zero hω m hm (Or.inl rfl)
        (by rcases ht with ⟨h1, _⟩ | rfl <;> omega) (Or.inl ⟨rfl, ht_eq⟩)
    · refine off_of_abs hτ fun t ht hns hne0 ↦ ?_
      exfalso
      rw [ag2Config_axiomShifts_ag2Beta] at ht hns
      have hcor :
          bilinPair ((2 : ℂ) • (-ag2Beta ω 0)) (coroot ((2 : ℂ) • ag2Beta ω 0)) = -2 := by
        rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_neg_left,
          bilinPair_ag2Beta_self]
        field_simp [hsq]
      rw [hcor] at hns hne0
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at ht
      have ht2 : (t : ℤ) - 2 ≠ 0 :=
        int_sub_nat_ne_zero_of_cast (k := 2) (by simpa [sub_eq_add_neg] using hne0)
      exact hns (memSignedShifts_of_int (k := (t : ℤ) - 2) (by push_cast; ring) (by
        simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega))
    · exact hβ1
    · simpa [smul_neg] using hnegβ1
    · have hs : sα (-((2 : ℂ) • ag2Beta ω 1)) = (2 : ℂ) • ag2Beta ω 2 := by
        simp [sα, orthoReflect_ag2Alpha_zero_ag2Beta_one hω]
      have hmem1 : -((2 : ℂ) • ag2Beta ω 1) ∈ twoG2Shifts ω := by
        simpa [smul_neg] using htwo _
          (mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨1, Or.inr rfl⟩)))
      rw [← hs]
      exact (satisfiesOffAxiomaticsAt_weylGroup_iff_of_fix hS hD₃ hsα_mem hsα_fix hmem1).mpr hnegβ1
    · have hs : sα ((2 : ℂ) • ag2Beta ω 1) = (2 : ℂ) • (-ag2Beta ω 2) := by
        simp [sα, orthoReflect_ag2Alpha_zero_ag2Beta_one hω, smul_neg]
      have hmem1 : (2 : ℂ) • ag2Beta ω 1 ∈ twoG2Shifts ω :=
        htwo _ (mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨1, Or.inl rfl⟩)))
      rw [← hs]
      exact (satisfiesOffAxiomaticsAt_weylGroup_iff_of_fix hS hD₃ hsα_mem hsα_fix hmem1).mpr hβ1

/-- Verification of the off-axiomatics hyperplane conditions (`SatisfiesOffAxiomatics`) for
`ag2FirstCoeff ω m` along $\alpha = \alpha_1$. -/
theorem satisfiesOffAxiomatics_ag2FirstCoeff_ag2Alpha_zero {ω : ℂ} (hω : ω ≠ 0) (m : ℕ)
    (hm : 1 ≤ m) :
    SatisfiesOffAxiomatics (twoG2Shifts ω) (ag2Config ω hω m hm).axiomShifts
      (ag2FirstCoeff ω m) (ag2Alpha ω 0) := by
  have hsq : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  have hβ_ni := bilinPair_ag2Beta_self_ne_zero hω 0
  have hα_red : ag2Alpha ω 0 ∈ (ag2Config ω hω m hm).reducedPosRoots := by
    rw [ag2Config_reducedPosRoots]
    exact mem_g2PosRoots.mpr (Or.inl (mem_g2LongPosRoots.mpr ⟨0, rfl⟩))
  have hβ_pos : ag2Beta ω 0 ∈ (ag2Config ω hω m hm).posRoots := by
    rw [ag2Config_posRoots]
    exact mem_ag2PosRoots.mpr (Or.inl (mem_g2PosRoots.mpr
      (Or.inr (mem_g2ShortPosRoots.mpr ⟨0, rfl⟩))))
  let sβ := orthoReflectEquiv (ag2Beta ω 0) hβ_ni
  have hsβ_mem : sβ ∈ weylGroup (ag2Config ω hω m hm) :=
    orthoReflectEquiv_mem_weylGroup_of_mem_posRoots hβ_pos
  have hsβ_fix : sβ (ag2Alpha ω 0) = ag2Alpha ω 0 := by
    simp [sβ, orthoReflect_ag2Beta_zero_ag2Alpha_zero]
  have hD₂ := satisfiesSingularityCond_ag2FirstCoeff hω m hm
  have hD₃ := satisfiesSymmetryCond_ag2FirstCoeff hω m hm
  have hS := isWeylInvariantShifts_twoG2Shifts hω m hm
  have htwo : ∀ u ∈ g2Roots ω, (2 : ℂ) • u ∈ twoG2Shifts ω := fun u hu ↦
    mem_twoG2Shifts.mpr ⟨u, hu, rfl⟩
  have off_of_abs {τ : Fin 2 → ℂ} (hτ : τ ∈ twoG2Shifts ω)
      (h : ∀ t ∈ (ag2Config ω hω m hm).axiomShifts (ag2Alpha ω 0),
        ¬ MemSignedShifts ((ag2Config ω hω m hm).axiomShifts (ag2Alpha ω 0))
          ((t : ℂ) + bilinPair τ (coroot ((2 : ℂ) • ag2Alpha ω 0))) →
        (t : ℂ) + bilinPair τ (coroot ((2 : ℂ) • ag2Alpha ω 0)) ≠ 0 →
        restrHyperplane (ag2Alpha ω 0) ((t : ℂ) * bilinPair (ag2Alpha ω 0) (ag2Alpha ω 0))
          (ag2FirstCoeff ω m τ) = 0) :
      SatisfiesOffAxiomaticsAt (twoG2Shifts ω) (ag2Config ω hω m hm).axiomShifts
        (ag2FirstCoeff ω m) (ag2Alpha ω 0) τ :=
    (satisfiesOffAxiomaticsAt_iff_of_singularityCond hD₂ hα_red hτ).mpr fun t ht hns hne0 ↦
      Or.inl (h t ht hns hne0)
  have hβ1 : SatisfiesOffAxiomaticsAt (twoG2Shifts ω) (ag2Config ω hω m hm).axiomShifts
      (ag2FirstCoeff ω m) (ag2Alpha ω 0) ((2 : ℂ) • ag2Beta ω 1) := by
    refine off_of_abs (htwo _ (mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨1, Or.inl rfl⟩))))
      fun t ht hns _ ↦ ?_
    rw [ag2Config_axiomShifts_ag2Alpha] at ht hns
    have hcor : bilinPair ((2 : ℂ) • ag2Beta ω 1) (coroot ((2 : ℂ) • ag2Alpha ω 0)) = 1 := by
      rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_comm,
        bilinPair_ag2Alpha_zero_ag2Beta_one, bilinPair_ag2Alpha_self]; field_simp [hsq]
    rw [hcor] at hns
    rw [Finset.mem_Icc] at ht
    have htm : t = m := by
      by_contra hnot
      exact hns (memSignedShifts_of_int (k := (t : ℤ) + 1) (by push_cast; ring) (by
        rw [Finset.mem_Icc]; omega))
    rw [htm]
    exact restrHyperplane_ag2FirstCoeff_two_smul_ag2Beta_one_at_ag2Alpha_zero_eq_zero hω m hm
  have hnegβ1 : SatisfiesOffAxiomaticsAt (twoG2Shifts ω) (ag2Config ω hω m hm).axiomShifts
      (ag2FirstCoeff ω m) (ag2Alpha ω 0) ((2 : ℂ) • (-ag2Beta ω 1)) := by
    refine off_of_abs (htwo _ (mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨1, Or.inr rfl⟩))))
      fun t ht hns hne0 ↦ ?_
    exfalso
    rw [ag2Config_axiomShifts_ag2Alpha] at ht hns
    have hcor :
        bilinPair ((2 : ℂ) • (-ag2Beta ω 1)) (coroot ((2 : ℂ) • ag2Alpha ω 0)) = -1 := by
      rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_neg_left,
        bilinPair_comm (ag2Beta ω 1), bilinPair_ag2Alpha_zero_ag2Beta_one,
        bilinPair_ag2Alpha_self]
      field_simp [hsq]
    rw [hcor] at hns hne0
    rw [Finset.mem_Icc] at ht
    have ht1 : (t : ℤ) - 1 ≠ 0 :=
      int_sub_nat_ne_zero_of_cast (k := 1) (by simpa [sub_eq_add_neg] using hne0)
    exact hns (memSignedShifts_of_int (k := (t : ℤ) - 1) (by push_cast; ring) (by
      rw [Finset.mem_Icc]; omega))
  have hα1 : SatisfiesOffAxiomaticsAt (twoG2Shifts ω) (ag2Config ω hω m hm).axiomShifts
      (ag2FirstCoeff ω m) (ag2Alpha ω 0) ((2 : ℂ) • ag2Alpha ω 1) := by
    refine off_of_abs (htwo _ (mem_g2Roots.mpr (Or.inl (mem_g2LongRoots.mpr ⟨1, Or.inl rfl⟩))))
      fun t ht hns _ ↦ ?_
    rw [ag2Config_axiomShifts_ag2Alpha] at ht hns
    have hcor : bilinPair ((2 : ℂ) • ag2Alpha ω 1) (coroot ((2 : ℂ) • ag2Alpha ω 0)) = 1 := by
      rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_comm,
        bilinPair_ag2Alpha_zero_one, bilinPair_ag2Alpha_self]
      field_simp [hsq]
    rw [hcor] at hns
    rw [Finset.mem_Icc] at ht
    have htm : t = m := by
      by_contra hnot
      exact hns (memSignedShifts_of_int (k := (t : ℤ) + 1) (by push_cast; ring) (by
        rw [Finset.mem_Icc]; omega))
    rw [htm]
    exact restrHyperplane_ag2FirstCoeff_two_smul_ag2Alpha_one_at_ag2Alpha_zero_eq_zero hω m hm
  have hnegα1 : SatisfiesOffAxiomaticsAt (twoG2Shifts ω) (ag2Config ω hω m hm).axiomShifts
      (ag2FirstCoeff ω m) (ag2Alpha ω 0) ((2 : ℂ) • (-ag2Alpha ω 1)) := by
    refine off_of_abs (htwo _ (mem_g2Roots.mpr (Or.inl (mem_g2LongRoots.mpr ⟨1, Or.inr rfl⟩))))
      fun t ht hns hne0 ↦ ?_
    exfalso
    rw [ag2Config_axiomShifts_ag2Alpha] at ht hns
    have hcor :
        bilinPair ((2 : ℂ) • (-ag2Alpha ω 1)) (coroot ((2 : ℂ) • ag2Alpha ω 0)) = -1 := by
      rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_neg_left,
        bilinPair_comm (ag2Alpha ω 1), bilinPair_ag2Alpha_zero_one, bilinPair_ag2Alpha_self]
      field_simp [hsq]
    rw [hcor] at hns hne0
    rw [Finset.mem_Icc] at ht
    have ht1 : (t : ℤ) - 1 ≠ 0 :=
      int_sub_nat_ne_zero_of_cast (k := 1) (by simpa [sub_eq_add_neg] using hne0)
    exact hns (memSignedShifts_of_int (k := (t : ℤ) - 1) (by push_cast; ring) (by
      rw [Finset.mem_Icc]; omega))
  intro τ hτ
  obtain ⟨u, hu, rfl⟩ := mem_twoG2Shifts.mp hτ
  rcases mem_g2Roots.mp hu with huL | huS
  · rcases mem_g2LongRoots.mp huL with ⟨i, hi_eq⟩
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl <;> rcases hi_eq with rfl | rfl
    · refine off_of_abs hτ fun t ht hns _ ↦ ?_
      rw [ag2Config_axiomShifts_ag2Alpha] at ht hns
      have hcor : bilinPair ((2 : ℂ) • ag2Alpha ω 0) (coroot ((2 : ℂ) • ag2Alpha ω 0)) = 2 := by
        rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_ag2Alpha_self]
        field_simp [hsq]
      rw [hcor] at hns
      rw [Finset.mem_Icc] at ht
      have ht_eq : t = m ∨ t = m - 1 := by
        by_contra hnot
        exact hns (memSignedShifts_of_int (k := (t : ℤ) + 2) (by push_cast; ring) (by
          rw [Finset.mem_Icc]; omega))
      exact restrHyperplane_ag2FirstCoeff_two_smul_ag2Alpha_zero_eq_zero hω m hm ht.1 ht_eq
    · refine off_of_abs hτ fun t ht hns hne0 ↦ ?_
      exfalso
      rw [ag2Config_axiomShifts_ag2Alpha] at ht hns
      have hcor :
          bilinPair ((2 : ℂ) • (-ag2Alpha ω 0)) (coroot ((2 : ℂ) • ag2Alpha ω 0)) = -2 := by
        rw [bilinPair_coroot_two_smul, bilinPair_smul_left, bilinPair_neg_left,
          bilinPair_ag2Alpha_self]
        field_simp [hsq]
      rw [hcor] at hns hne0
      rw [Finset.mem_Icc] at ht
      have ht2 : (t : ℤ) - 2 ≠ 0 :=
        int_sub_nat_ne_zero_of_cast (k := 2) (by simpa [sub_eq_add_neg] using hne0)
      exact hns (memSignedShifts_of_int (k := (t : ℤ) - 2) (by push_cast; ring) (by
        rw [Finset.mem_Icc]; omega))
    · exact hα1
    · exact hnegα1
    · have hs : sβ ((2 : ℂ) • ag2Alpha ω 1) = (2 : ℂ) • ag2Alpha ω 2 := by
        simp [sβ, orthoReflect_ag2Beta_zero_ag2Alpha_one hω]
      have hmem1 : (2 : ℂ) • ag2Alpha ω 1 ∈ twoG2Shifts ω :=
        htwo _ (mem_g2Roots.mpr (Or.inl (mem_g2LongRoots.mpr ⟨1, Or.inl rfl⟩)))
      rw [← hs]
      exact (satisfiesOffAxiomaticsAt_weylGroup_iff_of_fix hS hD₃ hsβ_mem hsβ_fix hmem1).mpr hα1
    · have hs : sβ ((2 : ℂ) • (-ag2Alpha ω 1)) = (2 : ℂ) • (-ag2Alpha ω 2) := by
        simp [sβ, orthoReflect_ag2Beta_zero_ag2Alpha_one hω]
      have hmem1 : (2 : ℂ) • (-ag2Alpha ω 1) ∈ twoG2Shifts ω :=
        htwo _ (mem_g2Roots.mpr (Or.inl (mem_g2LongRoots.mpr ⟨1, Or.inr rfl⟩)))
      rw [← hs]
      exact (satisfiesOffAxiomaticsAt_weylGroup_iff_of_fix hS hD₃ hsβ_mem hsβ_fix hmem1).mpr hnegα1
  · rcases mem_g2ShortRoots.mp huS with ⟨i, hi_eq⟩
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl <;> rcases hi_eq with rfl | rfl
    · refine off_of_abs hτ fun t ht hns _ ↦ ?_
      exfalso
      have hcor : bilinPair ((2 : ℂ) • ag2Beta ω 0) (coroot ((2 : ℂ) • ag2Alpha ω 0)) = 0 := by
        simp [bilinPair_coroot_two_smul]
      rw [hcor, add_zero] at hns
      exact hns ⟨t, ht, Or.inl rfl⟩
    · refine off_of_abs hτ fun t ht hns _ ↦ ?_
      exfalso
      have hcor :
          bilinPair ((2 : ℂ) • (-ag2Beta ω 0)) (coroot ((2 : ℂ) • ag2Alpha ω 0)) = 0 := by
        simp [bilinPair_coroot_two_smul]
      rw [hcor, add_zero] at hns
      exact hns ⟨t, ht, Or.inl rfl⟩
    · exact hβ1
    · exact hnegβ1
    · have hs : sβ ((2 : ℂ) • ag2Beta ω 1) = (2 : ℂ) • ag2Beta ω 2 := by
        simp [sβ, orthoReflect_ag2Beta_zero_ag2Beta_one hω]
      have hmem1 : (2 : ℂ) • ag2Beta ω 1 ∈ twoG2Shifts ω :=
        htwo _ (mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨1, Or.inl rfl⟩)))
      rw [← hs]
      exact (satisfiesOffAxiomaticsAt_weylGroup_iff_of_fix hS hD₃ hsβ_mem hsβ_fix hmem1).mpr hβ1
    · have hs : sβ ((2 : ℂ) • (-ag2Beta ω 1)) = (2 : ℂ) • (-ag2Beta ω 2) := by
        simp [sβ, orthoReflect_ag2Beta_zero_ag2Beta_one hω]
      have hmem1 : (2 : ℂ) • (-ag2Beta ω 1) ∈ twoG2Shifts ω :=
        htwo _ (mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨1, Or.inr rfl⟩)))
      rw [← hs]
      exact (satisfiesOffAxiomaticsAt_weylGroup_iff_of_fix hS hD₃ hsβ_mem hsβ_fix hmem1).mpr hnegβ1

/-- Global off-axiomatics verification for `ag2FirstCoeff ω m` across all
`α ∈ (ag2Config ω hω m hm).reducedPosRoots`. -/
theorem satisfiesOffAxiomatics_ag2FirstCoeff {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m)
    {α : Fin 2 → ℂ} (hα : α ∈ (ag2Config ω hω m hm).reducedPosRoots) :
    SatisfiesOffAxiomatics (twoG2Shifts ω) (ag2Config ω hω m hm).axiomShifts
      (ag2FirstCoeff ω m) α := by
  have hα_red : α ∈ (ag2Config ω hω m hm).reducedPosRoots := hα
  rw [ag2Config_reducedPosRoots, mem_g2PosRoots] at hα
  rcases hα with hL | hS
  · have hα0 : ag2Alpha ω 0 ∈ (ag2Config ω hω m hm).reducedPosRoots := by
      rw [ag2Config_reducedPosRoots]
      exact mem_g2PosRoots.mpr (Or.inl (mem_g2LongPosRoots.mpr ⟨0, rfl⟩))
    obtain ⟨j, rfl⟩ := mem_g2LongPosRoots.mp hL
    obtain ⟨w, hw, hw_eq⟩ := exists_weylGroup_ag2Alpha_zero hω m hm
      (mem_g2LongRoots.mpr ⟨j, Or.inl rfl⟩)
    rw [← hw_eq] at hα_red ⊢
    exact satisfiesOffAxiomatics_weylGroup (isWeylInvariantShifts_twoG2Shifts hω m hm)
      (isWeylInvariantAxiomatics_ag2Config hω m hm).2
      (satisfiesSymmetryCond_ag2FirstCoeff hω m hm) hα0
      (satisfiesOffAxiomatics_ag2FirstCoeff_ag2Alpha_zero hω m hm) hw hα_red
  · have hβ0 : ag2Beta ω 0 ∈ (ag2Config ω hω m hm).reducedPosRoots := by
      rw [ag2Config_reducedPosRoots]
      exact mem_g2PosRoots.mpr (Or.inr (mem_g2ShortPosRoots.mpr ⟨0, rfl⟩))
    obtain ⟨j, rfl⟩ := mem_g2ShortPosRoots.mp hS
    obtain ⟨w, hw, hw_eq⟩ := exists_weylGroup_ag2Beta_zero hω m hm
      (mem_g2ShortRoots.mpr ⟨j, Or.inl rfl⟩)
    rw [← hw_eq] at hα_red ⊢
    exact satisfiesOffAxiomatics_weylGroup (isWeylInvariantShifts_twoG2Shifts hω m hm)
      (isWeylInvariantAxiomatics_ag2Config hω m hm).2
      (satisfiesSymmetryCond_ag2FirstCoeff hω m hm) hβ0
      (satisfiesOffAxiomatics_ag2FirstCoeff_ag2Beta_zero hω m hm) hw hα_red

/-- Theorem 4.2 (analyticity): for any `p ∈ ag2QuasiInvariantSubring ω m`, `(ag2FirstDualOp ω m) p`
extends to an entire function on `ℂ²` (`ω ≠ 0`, `1 ≤ m`). -/
theorem hasEntireApplication_ag2FirstDualOp {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m)
    {p : (Fin 2 → ℂ) → ℂ} (hp : p ∈ ag2QuasiInvariantSubring ω m) :
    HasEntireApplication (ag2FirstDualOp ω m) p := by
  rw [ag2FirstDualOp_def]
  rw [ag2QuasiInvariantSubring_eq ω hω m hm] at hp
  exact hasEntireApplication_diffOp_of_residueCond
    (isWeylInvariantShifts_twoG2Shifts hω m hm).1
    (satisfiesSingularityCond_ag2FirstCoeff hω m hm)
    (satisfiesSymmetryCond_ag2FirstCoeff hω m hm)
    (fun β hβ c _ ↦ satisfiesResidueCondAt_ag2FirstCoeff hω m hm hβ c) hp

/-- Theorem 4.2 (`thm: another operator for AG2 preserves the ring`): the difference operator
`ag2FirstDualOp ω m` preserves `ag2QuasiInvariantSubring ω m` (`ω ≠ 0`, `1 ≤ m`). -/
theorem applyEntire_ag2FirstDualOp_mem_ag2QuasiInvariantSubring {ω : ℂ} (hω : ω ≠ 0) (m : ℕ)
    (hm : 1 ≤ m) {p : (Fin 2 → ℂ) → ℂ} (hp : p ∈ ag2QuasiInvariantSubring ω m) :
    applyEntire (ag2FirstDualOp ω m) p ∈ ag2QuasiInvariantSubring ω m := by
  rw [ag2FirstDualOp_def]
  rw [ag2QuasiInvariantSubring_eq ω hω m hm] at hp ⊢
  exact (applyEntire_diffOp_mem_quasiInvariantAnalyticSubring
    (isWeylInvariantShifts_twoG2Shifts hω m hm)
    (satisfiesSingularityCond_ag2FirstCoeff hω m hm)
    (satisfiesSymmetryCond_ag2FirstCoeff hω m hm)
    (fun β hβ c _ ↦ satisfiesResidueCondAt_ag2FirstCoeff hω m hm hβ c)
    (fun α hα ↦ satisfiesOffAxiomatics_ag2FirstCoeff hω m hm hα) hp).2

end OffAxiomatics

end Papers.arxiv_2204_03677
