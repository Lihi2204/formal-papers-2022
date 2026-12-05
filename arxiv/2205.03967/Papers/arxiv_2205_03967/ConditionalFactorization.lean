module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Flint, Nick Golding, Peter Vesk, Yan
   Wang, Aihua Xia, "The saturated pairwise interaction Gibbs point process as a joint species
   distribution model", arXiv:2205.03967 (v1), https://arxiv.org/abs/2205.03967, DOI:
   https://doi.org/10.1111/rssc.12596. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03967.ModelAndInference

/-!
# Finite-Configuration Conditional Density Factorizations (`arXiv:2205.03967v1`, Supp. §2)

Formalizes the finite-configuration Papangelou conditional intensity identities and Gibbs density
factorizations underlying Propositions 1 and 2 of the supplementary material
(`supplementary_material.tex` §2, lines 94–195).

## Main declarations

- `Papers.«arxiv-2205.03967».papangelouIntensity_eq_exp_otherSpecies_unmarked`,
  `papangelouIntensity_eq_exp_otherSpecies_marked`: explicit intensity $\pi((x, i_0, m),
  \omega_{-i_0})$ in the unsaturated limit $N = \infty$ (`⊤ : ℕ∞`) without intra-species
  interactions ($\alpha_{i_0, i_0} = \gamma_{i_0, i_0} = 0$).
- `Papers.«arxiv-2205.03967».papangelouIntensity_union_sameSpecies_eq_unmarked`,
  `papangelouIntensity_union_sameSpecies_eq_marked`,
  `modelDensity_conditional_singleSpecies_unmarked`,
  `modelDensity_conditional_singleSpecies_marked`: exact single-species Poisson density
  factorization $j(\omega_0 \cup \omega_{-i_0}) = j(\omega_{-i_0}) \prod_{z \in \omega_0}
  \pi(z, \omega_{-i_0})$ (`prop:ConditionalIntensity`, Supplementary §2).
- `Papers.«arxiv-2205.03967».papangelouIntensity_indep_of_zero_interaction`,
  `condWeightRest`, `condWeightBranch`, `modelLogWeight_conditional_twoSpecies_add_eq`,
  `modelDensity_conditional_twoSpecies_factor`: exact two-species conditional log-weight and density
  factorization for all saturation parameters `N : ℕ∞` when $\alpha_{i_0, i_1} = \gamma_{i_0, i_1}
  = 0$ (`prop:ConditionalIntensityTwoSpecies`, Supplementary §2).

## Source correspondence

- `supplementary_material.tex`:
  - §2, `\label{prop:ConditionalIntensity}` (lines 100–159): single-species conditional
    factorization.
  - §2, `\label{prop:ConditionalIntensityTwoSpecies}` (lines 161–194): two-species conditional
    factorization.
-/

public section

namespace Papers.arxiv_2205_03967

open Finset Real

/-! ### Finite-configuration Proposition 1 (`prop:ConditionalIntensity`) -/

private theorem mem_speciesSubconfig_other {p : ℕ} {ω₀ ωm : Finset (Individual p)}
    {i₀ : Fin p} (hω₀ : ∀ w ∈ ω₀, indSpecies w = i₀)
    (hωm : ∀ w ∈ ωm, indSpecies w ≠ i₀) :
    speciesSubconfig (ω₀ ∪ ωm) i₀ = ω₀ ∧
      ∀ i₂ : Fin p, i₂ ≠ i₀ → speciesSubconfig (ω₀ ∪ ωm) i₂ = speciesSubconfig ωm i₂ := by
  classical
  refine ⟨?_, fun i₂ hi₂ ↦ ?_⟩
  · ext w
    simp only [mem_speciesSubconfig, mem_union]
    exact ⟨fun ⟨hw, hsp⟩ ↦ hw.elim id fun hm ↦ False.elim (hωm w hm hsp),
      fun hw ↦ ⟨Or.inl hw, hω₀ w hw⟩⟩
  · ext w
    simp only [mem_speciesSubconfig, mem_union]
    exact ⟨fun ⟨hw, hsp⟩ ↦ hw.elim (fun h0 ↦ False.elim (hi₂ (hsp.symm.trans (hω₀ w h0))))
      (fun hm ↦ ⟨hm, hsp⟩), fun ⟨hm, hsp⟩ ↦ ⟨Or.inr hm, hsp⟩⟩

private theorem speciesSubconfig_eq_empty_of_ne {p : ℕ} {ωm : Finset (Individual p)} {i₀ : Fin p}
    (hωm : ∀ w ∈ ωm, indSpecies w ≠ i₀) :
    speciesSubconfig ωm i₀ = ∅ := by
  ext w
  simp only [mem_speciesSubconfig, notMem_empty, iff_false, not_and]
  exact fun hw hsp ↦ hωm w hw hsp

private theorem unmarked_otherSpecies_sum_eq {p : ℕ} (f : Fin p → Fin p → ℝ → ℝ)
    (M : Fin p → Fin p → ℝ) {i₀ : Fin p}
    (hf_symm : ∀ i₁ i₂ r, f i₁ i₂ r = f i₂ i₁ r)
    (hf_nonneg : ∀ i₁ i₂ r, 0 ≤ r → 0 ≤ f i₁ i₂ r)
    {z : Individual p} (hz : indSpecies z = i₀)
    {ω₀ ωm : Finset (Individual p)} (hz₀ : z ∉ ω₀)
    (hω₀ : ∀ w ∈ ω₀, indSpecies w = i₀) (hωm : ∀ w ∈ ωm, indSpecies w ≠ i₀)
    (h0 : ω₀ = ∅ ∨ M i₀ i₀ = 0) :
    (∑ i₂ : Fin p, M i₀ i₂ * unmarkedU f ⊤ i₂ z (speciesSubconfig (ω₀ ∪ ωm) i₂)) +
      (∑ w ∈ ω₀ ∪ ωm, M i₀ (indSpecies w) *
        (unmarkedU f ⊤ i₀ w (speciesSubconfig (insert z ((ω₀ ∪ ωm).erase w)) i₀) -
          unmarkedU f ⊤ i₀ w (speciesSubconfig ((ω₀ ∪ ωm).erase w) i₀))) =
      2 * ∑ w ∈ ωm, M i₀ (indSpecies w) * f i₀ (indSpecies w) ‖indLoc z - indLoc w‖ := by
  classical
  have hdisj : Disjoint ω₀ ωm := disjoint_left.mpr fun w hw₀ hwm ↦ hωm w hwm (hω₀ w hw₀)
  obtain ⟨hsp0, hsp_ne⟩ := mem_speciesSubconfig_other hω₀ hωm
  have hs1 :
      (∑ i₂ : Fin p, M i₀ i₂ * unmarkedU f ⊤ i₂ z (speciesSubconfig (ω₀ ∪ ωm) i₂)) =
        ∑ w ∈ ωm, M i₀ (indSpecies w) * f i₀ (indSpecies w) ‖indLoc z - indLoc w‖ := by
    have hkill : ∀ i₂ : Fin p,
        M i₀ i₂ * unmarkedU f ⊤ i₂ z (speciesSubconfig (ω₀ ∪ ωm) i₂) =
          M i₀ i₂ * unmarkedU f ⊤ i₂ z (speciesSubconfig ωm i₂) := by
      intro i₂
      by_cases hi₂ : i₂ = i₀
      · subst hi₂
        rcases h0 with rfl | hM0
        · rw [empty_union]
        · simp [hM0]
      · rw [hsp_ne i₂ hi₂]
    calc (∑ i₂ : Fin p, M i₀ i₂ * unmarkedU f ⊤ i₂ z (speciesSubconfig (ω₀ ∪ ωm) i₂))
        = ∑ i₂ : Fin p, M i₀ i₂ * unmarkedU f ⊤ i₂ z (speciesSubconfig ωm i₂) :=
          sum_congr rfl fun i₂ _ ↦ hkill i₂
      _ = ∑ i₂ : Fin p, ∑ w ∈ speciesSubconfig ωm i₂,
            M i₀ (indSpecies w) * f i₀ (indSpecies w) ‖indLoc z - indLoc w‖ := by
          refine sum_congr rfl fun i₂ _ ↦ ?_
          rw [unmarkedU_top_eq_sum _ _ _ _ fun w _ ↦ hf_nonneg _ _ _ (norm_nonneg _), hz,
            mul_sum]
          refine sum_congr rfl fun w hw ↦ ?_
          rw [(mem_speciesSubconfig.mp hw).2]
      _ = _ := sum_speciesSubconfig ωm _
  have hs2 :
      (∑ w ∈ ω₀ ∪ ωm, M i₀ (indSpecies w) *
        (unmarkedU f ⊤ i₀ w (speciesSubconfig (insert z ((ω₀ ∪ ωm).erase w)) i₀) -
          unmarkedU f ⊤ i₀ w (speciesSubconfig ((ω₀ ∪ ωm).erase w) i₀))) =
        ∑ w ∈ ωm, M i₀ (indSpecies w) * f i₀ (indSpecies w) ‖indLoc z - indLoc w‖ := by
    rw [sum_union hdisj]
    have hkill0 :
        (∑ w ∈ ω₀, M i₀ (indSpecies w) *
          (unmarkedU f ⊤ i₀ w (speciesSubconfig (insert z ((ω₀ ∪ ωm).erase w)) i₀) -
            unmarkedU f ⊤ i₀ w (speciesSubconfig ((ω₀ ∪ ωm).erase w) i₀))) = 0 := by
      rcases h0 with rfl | hM0
      · simp
      · exact sum_eq_zero fun w hw ↦ by rw [hω₀ w hw, hM0, zero_mul]
    rw [hkill0, zero_add]
    refine sum_congr rfl fun w hw ↦ ?_
    have hne : w ∉ ω₀ := fun h ↦ hωm w hw (hω₀ w h)
    have hsp_er : speciesSubconfig ((ω₀ ∪ ωm).erase w) i₀ = ω₀ := by
      rw [speciesSubconfig_erase, hsp0, erase_eq_of_notMem hne]
    have hsp_ins : speciesSubconfig (insert z ((ω₀ ∪ ωm).erase w)) i₀ = insert z ω₀ := by
      rw [speciesSubconfig_insert_of_eq _ _ hz, hsp_er]
    rw [hsp_ins, hsp_er,
      unmarkedU_top_eq_sum _ _ _ _ fun y _ ↦ hf_nonneg _ _ _ (norm_nonneg _),
      unmarkedU_top_eq_sum _ _ _ _ fun y _ ↦ hf_nonneg _ _ _ (norm_nonneg _),
      sum_insert hz₀, add_sub_cancel_right, hf_symm (indSpecies w) i₀,
      norm_sub_rev (indLoc w) (indLoc z)]
  rw [hs1, hs2, two_mul]

private theorem marked_otherSpecies_sum_eq {p : ℕ} (f : Fin p → Fin p → ℝ → ℝ)
    (M : Fin p → Fin p → ℝ) {i₀ : Fin p}
    (hf_symm : ∀ i₁ i₂ r, f i₁ i₂ r = f i₂ i₁ r)
    (hf_nonneg : ∀ i₁ i₂ r, 0 ≤ r → 0 ≤ f i₁ i₂ r)
    {z : Individual p} (hz : indSpecies z = i₀) (hzm : 0 < indMark z)
    {ω₀ ωm : Finset (Individual p)} (hz₀ : z ∉ ω₀)
    (hω₀ : ∀ w ∈ ω₀, indSpecies w = i₀) (hω₀m : ∀ w ∈ ω₀, 0 < indMark w)
    (hωm : ∀ w ∈ ωm, indSpecies w ≠ i₀) (hωmm : ∀ w ∈ ωm, 0 < indMark w)
    (h0 : ω₀ = ∅ ∨ M i₀ i₀ = 0) :
    (∑ i₂ : Fin p, M i₀ i₂ * markedU f ⊤ i₂ z (speciesSubconfig (ω₀ ∪ ωm) i₂)) +
      (∑ w ∈ ω₀ ∪ ωm, M i₀ (indSpecies w) *
        (markedU f ⊤ i₀ w (speciesSubconfig (insert z ((ω₀ ∪ ωm).erase w)) i₀) -
          markedU f ⊤ i₀ w (speciesSubconfig ((ω₀ ∪ ωm).erase w) i₀))) =
      2 * ∑ w ∈ ωm, M i₀ (indSpecies w) *
        f i₀ (indSpecies w) (2 * ‖indLoc z - indLoc w‖ / (indMark z + indMark w)) := by
  classical
  have hdisj : Disjoint ω₀ ωm := disjoint_left.mpr fun w hw₀ hwm ↦ hωm w hwm (hω₀ w hw₀)
  obtain ⟨hsp0, hsp_ne⟩ := mem_speciesSubconfig_other hω₀ hωm
  have harg : ∀ w ∈ ωm, 0 ≤ 2 * ‖indLoc z - indLoc w‖ / (indMark z + indMark w) := fun w hw ↦
    div_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (add_pos hzm (hωmm w hw)).le
  have harg' : ∀ w ∈ ωm, ∀ y ∈ insert z ω₀,
      0 ≤ 2 * ‖indLoc w - indLoc y‖ / (indMark w + indMark y) := by
    intro w hw y hy
    have hym : 0 < indMark y := (mem_insert.mp hy).elim (fun h ↦ h ▸ hzm) (hω₀m y)
    exact div_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (add_pos (hωmm w hw) hym).le
  have hs1 :
      (∑ i₂ : Fin p, M i₀ i₂ * markedU f ⊤ i₂ z (speciesSubconfig (ω₀ ∪ ωm) i₂)) =
        ∑ w ∈ ωm, M i₀ (indSpecies w) *
          f i₀ (indSpecies w) (2 * ‖indLoc z - indLoc w‖ / (indMark z + indMark w)) := by
    have hkill : ∀ i₂ : Fin p,
        M i₀ i₂ * markedU f ⊤ i₂ z (speciesSubconfig (ω₀ ∪ ωm) i₂) =
          M i₀ i₂ * markedU f ⊤ i₂ z (speciesSubconfig ωm i₂) := by
      intro i₂
      by_cases hi₂ : i₂ = i₀
      · subst hi₂
        rcases h0 with rfl | hM0
        · rw [empty_union]
        · simp [hM0]
      · rw [hsp_ne i₂ hi₂]
    calc (∑ i₂ : Fin p, M i₀ i₂ * markedU f ⊤ i₂ z (speciesSubconfig (ω₀ ∪ ωm) i₂))
        = ∑ i₂ : Fin p, M i₀ i₂ * markedU f ⊤ i₂ z (speciesSubconfig ωm i₂) :=
          sum_congr rfl fun i₂ _ ↦ hkill i₂
      _ = ∑ i₂ : Fin p, ∑ w ∈ speciesSubconfig ωm i₂,
            M i₀ (indSpecies w) *
              f i₀ (indSpecies w) (2 * ‖indLoc z - indLoc w‖ / (indMark z + indMark w)) := by
          refine sum_congr rfl fun i₂ _ ↦ ?_
          rw [markedU_top_eq_sum _ _ _ _ fun w hw ↦
              hf_nonneg _ _ _ (harg w (speciesSubconfig_subset _ _ hw)),
            hz, mul_sum]
          refine sum_congr rfl fun w hw ↦ ?_
          rw [(mem_speciesSubconfig.mp hw).2]
      _ = _ := sum_speciesSubconfig ωm _
  have hs2 :
      (∑ w ∈ ω₀ ∪ ωm, M i₀ (indSpecies w) *
        (markedU f ⊤ i₀ w (speciesSubconfig (insert z ((ω₀ ∪ ωm).erase w)) i₀) -
          markedU f ⊤ i₀ w (speciesSubconfig ((ω₀ ∪ ωm).erase w) i₀))) =
        ∑ w ∈ ωm, M i₀ (indSpecies w) *
          f i₀ (indSpecies w) (2 * ‖indLoc z - indLoc w‖ / (indMark z + indMark w)) := by
    rw [sum_union hdisj]
    have hkill0 :
        (∑ w ∈ ω₀, M i₀ (indSpecies w) *
          (markedU f ⊤ i₀ w (speciesSubconfig (insert z ((ω₀ ∪ ωm).erase w)) i₀) -
            markedU f ⊤ i₀ w (speciesSubconfig ((ω₀ ∪ ωm).erase w) i₀))) = 0 := by
      rcases h0 with rfl | hM0
      · simp
      · exact sum_eq_zero fun w hw ↦ by rw [hω₀ w hw, hM0, zero_mul]
    rw [hkill0, zero_add]
    refine sum_congr rfl fun w hw ↦ ?_
    have hne : w ∉ ω₀ := fun h ↦ hωm w hw (hω₀ w h)
    have hsp_er : speciesSubconfig ((ω₀ ∪ ωm).erase w) i₀ = ω₀ := by
      rw [speciesSubconfig_erase, hsp0, erase_eq_of_notMem hne]
    have hsp_ins : speciesSubconfig (insert z ((ω₀ ∪ ωm).erase w)) i₀ = insert z ω₀ := by
      rw [speciesSubconfig_insert_of_eq _ _ hz, hsp_er]
    rw [hsp_ins, hsp_er,
      markedU_top_eq_sum _ _ _ _ fun y hy ↦ hf_nonneg _ _ _ (harg' w hw y hy),
      markedU_top_eq_sum _ _ _ _ fun y hy ↦
        hf_nonneg _ _ _ (harg' w hw y (mem_insert_of_mem hy)),
      sum_insert hz₀, add_sub_cancel_right, hf_symm (indSpecies w) i₀,
      norm_sub_rev (indLoc w) (indLoc z), add_comm (indMark w) (indMark z)]
  rw [hs1, hs2, two_mul]

/-- Explicit Papangelou conditional intensity $\pi(z, \omega_{-i_0})$ for a species-$i_0$
individual $z$ given a configuration $\omega_{-i_0}$ containing no species-$i_0$ individuals, in
the unmarked $N = \infty$ (`⊤ : ℕ∞`) regime with symmetric interaction matrices
(`supplementary_material.tex` §2, lines 153–158). -/
theorem papangelouIntensity_eq_exp_otherSpecies_unmarked {p K : ℕ} (β₀ : Fin p → ℝ)
    (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ) (φ ψ : Fin p → Fin p → ℝ → ℝ)
    {α γ : Fin p → Fin p → ℝ} (hα : IsSymmetricMatrix α) (hγ : IsSymmetricMatrix γ)
    {i₀ : Fin p} (hφ_symm : ∀ i₁ i₂ r, φ i₁ i₂ r = φ i₂ i₁ r)
    (hψ_symm : ∀ i₁ i₂ r, ψ i₁ i₂ r = ψ i₂ i₁ r)
    (hφ_nonneg : ∀ i₁ i₂ r, 0 ≤ r → 0 ≤ φ i₁ i₂ r)
    (hψ_nonneg : ∀ i₁ i₂ r, 0 ≤ r → 0 ≤ ψ i₁ i₂ r) {C : ℝ} (hC : C ≠ 0)
    {z : Individual p} (hz : indSpecies z = i₀) {ωm : Finset (Individual p)}
    (hω : ∀ w ∈ ωm, indSpecies w ≠ i₀) :
    papangelouIntensity β₀ X β (unmarkedU φ ⊤) (unmarkedV ψ ⊤) α γ C z ωm =
      Real.exp (covariateLogIntensity β₀ X β (indLoc z) i₀ +
        2 * ∑ w ∈ ωm,
          (α i₀ (indSpecies w) * φ i₀ (indSpecies w) ‖indLoc z - indLoc w‖ +
            γ i₀ (indSpecies w) * ψ i₀ (indSpecies w) ‖indLoc z - indLoc w‖)) := by
  classical
  have hz_not : z ∉ ωm := fun h ↦ hω z h hz
  rw [papangelouIntensity_explicit β₀ X β (unmarkedU φ ⊤) (unmarkedV ψ ⊤) hα hγ hC hz_not, hz]
  have hu := unmarked_otherSpecies_sum_eq φ α hφ_symm hφ_nonneg hz (notMem_empty z)
    (fun _ h ↦ False.elim (notMem_empty _ h)) hω (Or.inl rfl)
  have hv := unmarked_otherSpecies_sum_eq ψ γ hψ_symm hψ_nonneg hz (notMem_empty z)
    (fun _ h ↦ False.elim (notMem_empty _ h)) hω (Or.inl rfl)
  change Real.exp _ = _
  rw [empty_union] at hu hv
  have hv' :
      (∑ i₂ : Fin p, γ i₀ i₂ * unmarkedV ψ ⊤ i₂ z (speciesSubconfig ωm i₂)) +
        (∑ w ∈ ωm, γ i₀ (indSpecies w) *
          (unmarkedV ψ ⊤ i₀ w (speciesSubconfig (insert z (ωm.erase w)) i₀) -
            unmarkedV ψ ⊤ i₀ w (speciesSubconfig (ωm.erase w) i₀))) =
        2 * ∑ w ∈ ωm, γ i₀ (indSpecies w) * ψ i₀ (indSpecies w) ‖indLoc z - indLoc w‖ := by
    simpa only [unmarkedV_def, ← unmarkedU_def] using hv
  congr 1
  rw [covariateLogIntensity_def, sum_add_distrib]
  linarith [hu, hv']

/-- Marked counterpart of `papangelouIntensity_eq_exp_otherSpecies_unmarked`
(`supplementary_material.tex` §2, lines 139, 153–158). -/
theorem papangelouIntensity_eq_exp_otherSpecies_marked {p K : ℕ} (β₀ : Fin p → ℝ)
    (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ) (φ ψ : Fin p → Fin p → ℝ → ℝ)
    {α γ : Fin p → Fin p → ℝ} (hα : IsSymmetricMatrix α) (hγ : IsSymmetricMatrix γ)
    {i₀ : Fin p} (hφ_symm : ∀ i₁ i₂ r, φ i₁ i₂ r = φ i₂ i₁ r)
    (hψ_symm : ∀ i₁ i₂ r, ψ i₁ i₂ r = ψ i₂ i₁ r)
    (hφ_nonneg : ∀ i₁ i₂ r, 0 ≤ r → 0 ≤ φ i₁ i₂ r)
    (hψ_nonneg : ∀ i₁ i₂ r, 0 ≤ r → 0 ≤ ψ i₁ i₂ r) {C : ℝ} (hC : C ≠ 0)
    {z : Individual p} (hz : indSpecies z = i₀) (hzm : 0 < indMark z)
    {ωm : Finset (Individual p)} (hω : ∀ w ∈ ωm, indSpecies w ≠ i₀)
    (hωm : ∀ w ∈ ωm, 0 < indMark w) :
    papangelouIntensity β₀ X β (markedU φ ⊤) (markedV ψ ⊤) α γ C z ωm =
      Real.exp (covariateLogIntensity β₀ X β (indLoc z) i₀ +
        2 * ∑ w ∈ ωm,
          (α i₀ (indSpecies w) *
              φ i₀ (indSpecies w) (2 * ‖indLoc z - indLoc w‖ / (indMark z + indMark w)) +
            γ i₀ (indSpecies w) *
              ψ i₀ (indSpecies w) (2 * ‖indLoc z - indLoc w‖ / (indMark z + indMark w)))) := by
  classical
  have hz_not : z ∉ ωm := fun h ↦ hω z h hz
  rw [papangelouIntensity_explicit β₀ X β (markedU φ ⊤) (markedV ψ ⊤) hα hγ hC hz_not, hz]
  have hu := marked_otherSpecies_sum_eq φ α hφ_symm hφ_nonneg hz hzm (notMem_empty z)
    (fun _ h ↦ False.elim (notMem_empty _ h)) (fun _ h ↦ False.elim (notMem_empty _ h))
    hω hωm (Or.inl rfl)
  have hv := marked_otherSpecies_sum_eq ψ γ hψ_symm hψ_nonneg hz hzm (notMem_empty z)
    (fun _ h ↦ False.elim (notMem_empty _ h)) (fun _ h ↦ False.elim (notMem_empty _ h))
    hω hωm (Or.inl rfl)
  change Real.exp _ = _
  rw [empty_union] at hu hv
  have hv' :
      (∑ i₂ : Fin p, γ i₀ i₂ * markedV ψ ⊤ i₂ z (speciesSubconfig ωm i₂)) +
        (∑ w ∈ ωm, γ i₀ (indSpecies w) *
          (markedV ψ ⊤ i₀ w (speciesSubconfig (insert z (ωm.erase w)) i₀) -
            markedV ψ ⊤ i₀ w (speciesSubconfig (ωm.erase w) i₀))) =
        2 * ∑ w ∈ ωm, γ i₀ (indSpecies w) *
          ψ i₀ (indSpecies w) (2 * ‖indLoc z - indLoc w‖ / (indMark z + indMark w)) := by
    simpa only [markedV_def, ← markedU_def] using hv
  congr 1
  rw [covariateLogIntensity_def, sum_add_distrib]
  linarith [hu, hv']

/-- When $N = \infty$ and $\alpha_{i_0, i_0} = \gamma_{i_0, i_0} = 0$, the Papangelou conditional
intensity of a species-$i_0$ point $z \notin \omega_0$ given $\omega_0 \cup \omega_{-i_0}$
depends only on $\omega_{-i_0}$ (unmarked case; `supplementary_material.tex` §2, lines 142–158;
`main.tex` §6.3, line 1125). -/
theorem papangelouIntensity_union_sameSpecies_eq_unmarked {p K : ℕ} (β₀ : Fin p → ℝ)
    (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ) (φ ψ : Fin p → Fin p → ℝ → ℝ)
    {α γ : Fin p → Fin p → ℝ} (hα : IsSymmetricMatrix α) (hγ : IsSymmetricMatrix γ)
    {i₀ : Fin p} (hα₀ : α i₀ i₀ = 0) (hγ₀ : γ i₀ i₀ = 0)
    (hφ_symm : ∀ i₁ i₂ r, φ i₁ i₂ r = φ i₂ i₁ r)
    (hψ_symm : ∀ i₁ i₂ r, ψ i₁ i₂ r = ψ i₂ i₁ r)
    (hφ_nonneg : ∀ i₁ i₂ r, 0 ≤ r → 0 ≤ φ i₁ i₂ r)
    (hψ_nonneg : ∀ i₁ i₂ r, 0 ≤ r → 0 ≤ ψ i₁ i₂ r) {C : ℝ} (hC : C ≠ 0)
    {z : Individual p} (hzsp : indSpecies z = i₀) {ω₀ ωm : Finset (Individual p)}
    (hz₀ : z ∉ ω₀) (hω₀ : ∀ w ∈ ω₀, indSpecies w = i₀) (hωm : ∀ w ∈ ωm, indSpecies w ≠ i₀) :
    papangelouIntensity β₀ X β (unmarkedU φ ⊤) (unmarkedV ψ ⊤) α γ C z (ω₀ ∪ ωm) =
      papangelouIntensity β₀ X β (unmarkedU φ ⊤) (unmarkedV ψ ⊤) α γ C z ωm := by
  classical
  have hz_not : z ∉ ω₀ ∪ ωm := by
    rw [mem_union, not_or]
    exact ⟨hz₀, fun h ↦ hωm z h hzsp⟩
  rw [papangelouIntensity_explicit β₀ X β (unmarkedU φ ⊤) (unmarkedV ψ ⊤) hα hγ hC hz_not,
    papangelouIntensity_eq_exp_otherSpecies_unmarked β₀ X β φ ψ hα hγ hφ_symm hψ_symm hφ_nonneg
      hψ_nonneg hC hzsp hωm, hzsp]
  have hu := unmarked_otherSpecies_sum_eq φ α hφ_symm hφ_nonneg hzsp hz₀ hω₀ hωm (Or.inr hα₀)
  have hv := unmarked_otherSpecies_sum_eq ψ γ hψ_symm hψ_nonneg hzsp hz₀ hω₀ hωm (Or.inr hγ₀)
  have hv' :
      (∑ i₂ : Fin p, γ i₀ i₂ * unmarkedV ψ ⊤ i₂ z (speciesSubconfig (ω₀ ∪ ωm) i₂)) +
        (∑ w ∈ ω₀ ∪ ωm, γ i₀ (indSpecies w) *
          (unmarkedV ψ ⊤ i₀ w (speciesSubconfig (insert z ((ω₀ ∪ ωm).erase w)) i₀) -
            unmarkedV ψ ⊤ i₀ w (speciesSubconfig ((ω₀ ∪ ωm).erase w) i₀))) =
        2 * ∑ w ∈ ωm, γ i₀ (indSpecies w) * ψ i₀ (indSpecies w) ‖indLoc z - indLoc w‖ := by
    simpa only [unmarkedV_def, ← unmarkedU_def] using hv
  congr 1
  rw [covariateLogIntensity_def, sum_add_distrib]
  linarith [hu, hv']

/-- Marked counterpart of `papangelouIntensity_union_sameSpecies_eq_unmarked`
(`supplementary_material.tex` §2, lines 139, 142–158). -/
theorem papangelouIntensity_union_sameSpecies_eq_marked {p K : ℕ} (β₀ : Fin p → ℝ)
    (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ) (φ ψ : Fin p → Fin p → ℝ → ℝ)
    {α γ : Fin p → Fin p → ℝ} (hα : IsSymmetricMatrix α) (hγ : IsSymmetricMatrix γ)
    {i₀ : Fin p} (hα₀ : α i₀ i₀ = 0) (hγ₀ : γ i₀ i₀ = 0)
    (hφ_symm : ∀ i₁ i₂ r, φ i₁ i₂ r = φ i₂ i₁ r)
    (hψ_symm : ∀ i₁ i₂ r, ψ i₁ i₂ r = ψ i₂ i₁ r)
    (hφ_nonneg : ∀ i₁ i₂ r, 0 ≤ r → 0 ≤ φ i₁ i₂ r)
    (hψ_nonneg : ∀ i₁ i₂ r, 0 ≤ r → 0 ≤ ψ i₁ i₂ r) {C : ℝ} (hC : C ≠ 0)
    {z : Individual p} (hzsp : indSpecies z = i₀) (hzm : 0 < indMark z)
    {ω₀ ωm : Finset (Individual p)} (hz₀ : z ∉ ω₀) (hω₀ : ∀ w ∈ ω₀, indSpecies w = i₀)
    (hω₀m : ∀ w ∈ ω₀, 0 < indMark w) (hωm : ∀ w ∈ ωm, indSpecies w ≠ i₀)
    (hωmm : ∀ w ∈ ωm, 0 < indMark w) :
    papangelouIntensity β₀ X β (markedU φ ⊤) (markedV ψ ⊤) α γ C z (ω₀ ∪ ωm) =
      papangelouIntensity β₀ X β (markedU φ ⊤) (markedV ψ ⊤) α γ C z ωm := by
  classical
  have hz_not : z ∉ ω₀ ∪ ωm := by
    rw [mem_union, not_or]
    exact ⟨hz₀, fun h ↦ hωm z h hzsp⟩
  rw [papangelouIntensity_explicit β₀ X β (markedU φ ⊤) (markedV ψ ⊤) hα hγ hC hz_not,
    papangelouIntensity_eq_exp_otherSpecies_marked β₀ X β φ ψ hα hγ hφ_symm hψ_symm hφ_nonneg
      hψ_nonneg hC hzsp hzm hωm hωmm, hzsp]
  have hu := marked_otherSpecies_sum_eq φ α hφ_symm hφ_nonneg hzsp hzm hz₀ hω₀ hω₀m hωm hωmm
    (Or.inr hα₀)
  have hv := marked_otherSpecies_sum_eq ψ γ hψ_symm hψ_nonneg hzsp hzm hz₀ hω₀ hω₀m hωm hωmm
    (Or.inr hγ₀)
  have hv' :
      (∑ i₂ : Fin p, γ i₀ i₂ * markedV ψ ⊤ i₂ z (speciesSubconfig (ω₀ ∪ ωm) i₂)) +
        (∑ w ∈ ω₀ ∪ ωm, γ i₀ (indSpecies w) *
          (markedV ψ ⊤ i₀ w (speciesSubconfig (insert z ((ω₀ ∪ ωm).erase w)) i₀) -
            markedV ψ ⊤ i₀ w (speciesSubconfig ((ω₀ ∪ ωm).erase w) i₀))) =
        2 * ∑ w ∈ ωm, γ i₀ (indSpecies w) *
          ψ i₀ (indSpecies w) (2 * ‖indLoc z - indLoc w‖ / (indMark z + indMark w)) := by
    simpa only [markedV_def, ← markedU_def] using hv
  congr 1
  rw [covariateLogIntensity_def, sum_add_distrib]
  linarith [hu, hv']

/-- Conditional density factorization (`supplementary_material.tex` §2, Proposition 1
`\label{prop:ConditionalIntensity}`, unmarked case): when $N = \infty$ and $\alpha_{i_0, i_0} =
\gamma_{i_0, i_0} = 0$, the joint density $j(\omega_0 \cup \omega_{-i_0})$ factors as
$j(\omega_{-i_0}) \prod_{z \in \omega_0} \pi(z, \omega_{-i_0})$. -/
theorem modelDensity_conditional_singleSpecies_unmarked {p K : ℕ} (β₀ : Fin p → ℝ)
    (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ) (φ ψ : Fin p → Fin p → ℝ → ℝ)
    {α γ : Fin p → Fin p → ℝ} (hα : IsSymmetricMatrix α) (hγ : IsSymmetricMatrix γ)
    {i₀ : Fin p} (hα₀ : α i₀ i₀ = 0) (hγ₀ : γ i₀ i₀ = 0)
    (hφ_symm : ∀ i₁ i₂ r, φ i₁ i₂ r = φ i₂ i₁ r)
    (hψ_symm : ∀ i₁ i₂ r, ψ i₁ i₂ r = ψ i₂ i₁ r)
    (hφ_nonneg : ∀ i₁ i₂ r, 0 ≤ r → 0 ≤ φ i₁ i₂ r)
    (hψ_nonneg : ∀ i₁ i₂ r, 0 ≤ r → 0 ≤ ψ i₁ i₂ r) {C : ℝ} (hC : C ≠ 0)
    (ω₀ : Finset (Individual p)) {ωm : Finset (Individual p)}
    (hω₀ : ∀ w ∈ ω₀, indSpecies w = i₀) (hωm : ∀ w ∈ ωm, indSpecies w ≠ i₀) :
    modelDensity β₀ X β (unmarkedU φ ⊤) (unmarkedV ψ ⊤) α γ C (ω₀ ∪ ωm) =
      modelDensity β₀ X β (unmarkedU φ ⊤) (unmarkedV ψ ⊤) α γ C ωm *
        ∏ z ∈ ω₀, papangelouIntensity β₀ X β (unmarkedU φ ⊤) (unmarkedV ψ ⊤) α γ C z ωm := by
  classical
  induction ω₀ using Finset.induction with
  | empty => simp
  | insert z s hz ih =>
    have hs : ∀ w ∈ s, indSpecies w = i₀ := fun w hw ↦ hω₀ w (mem_insert_of_mem hw)
    have hzsp : indSpecies z = i₀ := hω₀ z (mem_insert_self z s)
    rw [insert_union, prod_insert hz, ← mul_assoc,
      mul_comm _ (papangelouIntensity _ _ _ _ _ _ _ _ z _),
      mul_assoc, ← ih hs, mul_comm (papangelouIntensity _ _ _ _ _ _ _ _ z _)]
    have hne : modelDensity β₀ X β (unmarkedU φ ⊤) (unmarkedV ψ ⊤) α γ C (s ∪ ωm) ≠ 0 :=
      modelDensity_ne_zero β₀ X β _ _ α γ hC _
    rw [← papangelouIntensity_union_sameSpecies_eq_unmarked β₀ X β φ ψ hα hγ hα₀ hγ₀
        hφ_symm hψ_symm hφ_nonneg hψ_nonneg hC hzsp hz hs hωm,
      papangelouIntensity_def, mul_div_cancel₀ _ hne]

/-- Marked counterpart of `modelDensity_conditional_singleSpecies_unmarked`
(`supplementary_material.tex` §2, Proposition 1 `\label{prop:ConditionalIntensity}`). -/
theorem modelDensity_conditional_singleSpecies_marked {p K : ℕ} (β₀ : Fin p → ℝ)
    (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ) (φ ψ : Fin p → Fin p → ℝ → ℝ)
    {α γ : Fin p → Fin p → ℝ} (hα : IsSymmetricMatrix α) (hγ : IsSymmetricMatrix γ)
    {i₀ : Fin p} (hα₀ : α i₀ i₀ = 0) (hγ₀ : γ i₀ i₀ = 0)
    (hφ_symm : ∀ i₁ i₂ r, φ i₁ i₂ r = φ i₂ i₁ r)
    (hψ_symm : ∀ i₁ i₂ r, ψ i₁ i₂ r = ψ i₂ i₁ r)
    (hφ_nonneg : ∀ i₁ i₂ r, 0 ≤ r → 0 ≤ φ i₁ i₂ r)
    (hψ_nonneg : ∀ i₁ i₂ r, 0 ≤ r → 0 ≤ ψ i₁ i₂ r) {C : ℝ} (hC : C ≠ 0)
    (ω₀ : Finset (Individual p)) {ωm : Finset (Individual p)}
    (hω₀ : ∀ w ∈ ω₀, indSpecies w = i₀) (hω₀m : ∀ w ∈ ω₀, 0 < indMark w)
    (hωm : ∀ w ∈ ωm, indSpecies w ≠ i₀) (hωmm : ∀ w ∈ ωm, 0 < indMark w) :
    modelDensity β₀ X β (markedU φ ⊤) (markedV ψ ⊤) α γ C (ω₀ ∪ ωm) =
      modelDensity β₀ X β (markedU φ ⊤) (markedV ψ ⊤) α γ C ωm *
        ∏ z ∈ ω₀, papangelouIntensity β₀ X β (markedU φ ⊤) (markedV ψ ⊤) α γ C z ωm := by
  classical
  induction ω₀ using Finset.induction with
  | empty => simp
  | insert z s hz ih =>
    have hs : ∀ w ∈ s, indSpecies w = i₀ := fun w hw ↦ hω₀ w (mem_insert_of_mem hw)
    have hsm : ∀ w ∈ s, 0 < indMark w := fun w hw ↦ hω₀m w (mem_insert_of_mem hw)
    have hzsp : indSpecies z = i₀ := hω₀ z (mem_insert_self z s)
    have hzm : 0 < indMark z := hω₀m z (mem_insert_self z s)
    rw [insert_union, prod_insert hz, ← mul_assoc,
      mul_comm _ (papangelouIntensity _ _ _ _ _ _ _ _ z _),
      mul_assoc, ← ih hs hsm, mul_comm (papangelouIntensity _ _ _ _ _ _ _ _ z _)]
    have hne : modelDensity β₀ X β (markedU φ ⊤) (markedV ψ ⊤) α γ C (s ∪ ωm) ≠ 0 :=
      modelDensity_ne_zero β₀ X β _ _ α γ hC _
    rw [← papangelouIntensity_union_sameSpecies_eq_marked β₀ X β φ ψ hα hγ hα₀ hγ₀
        hφ_symm hψ_symm hφ_nonneg hψ_nonneg hC hzsp hzm hz hs hsm hωm hωmm,
      papangelouIntensity_def, mul_div_cancel₀ _ hne]

/-! ### Finite-configuration Proposition 2 (`prop:ConditionalIntensityTwoSpecies`) -/

/-- For arbitrary interaction functionals `u, v` and saturation `N : ℕ∞`, when $\alpha_{i_0, i_1} =
\gamma_{i_0, i_1} = 0$ with $i_0 \ne i_1$, the Papangelou intensity at a species-$i_0$ point $z_0$
does not depend on individuals of species $i_1$ in $\omega$. -/
theorem papangelouIntensity_indep_of_zero_interaction {p K : ℕ} (β₀ : Fin p → ℝ)
    (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ)
    (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    {α γ : Fin p → Fin p → ℝ} (hα : IsSymmetricMatrix α) (hγ : IsSymmetricMatrix γ)
    {i₀ i₁ : Fin p} (hi : i₀ ≠ i₁) (hα₀₁ : α i₀ i₁ = 0) (hγ₀₁ : γ i₀ i₁ = 0)
    {C : ℝ} (hC : C ≠ 0) {z₀ : Individual p} (hzsp : indSpecies z₀ = i₀)
    {ω : Finset (Individual p)} (hz₀ : z₀ ∉ ω) :
    papangelouIntensity β₀ X β u v α γ C z₀ ω =
      by
        classical
        exact papangelouIntensity β₀ X β u v α γ C z₀
          (ω.filter (fun w ↦ indSpecies w ≠ i₁)) := by
  classical
  let ω' := ω.filter (fun w ↦ indSpecies w ≠ i₁)
  have hz₀' : z₀ ∉ ω' := fun h ↦ hz₀ (filter_subset _ _ h)
  rw [papangelouIntensity_explicit β₀ X β u v hα hγ hC hz₀,
    papangelouIntensity_explicit β₀ X β u v hα hγ hC hz₀', hzsp]
  have hsp : ∀ i₂ : Fin p, i₂ ≠ i₁ → speciesSubconfig ω i₂ = speciesSubconfig ω' i₂ := by
    intro i₂ hi₂
    ext w
    simp only [ω', mem_speciesSubconfig, mem_filter]
    exact ⟨fun ⟨hw, hsp⟩ ↦ ⟨⟨hw, hsp ▸ hi₂⟩, hsp⟩, fun ⟨⟨hw, _⟩, hsp⟩ ↦ ⟨hw, hsp⟩⟩
  have hsp_i₀ : ∀ w ∈ ω, indSpecies w ≠ i₁ →
      speciesSubconfig (ω.erase w) i₀ = speciesSubconfig (ω'.erase w) i₀ ∧
      speciesSubconfig (insert z₀ (ω.erase w)) i₀ =
        speciesSubconfig (insert z₀ (ω'.erase w)) i₀ := by
    intro w _ _
    have h1 : speciesSubconfig (ω.erase w) i₀ = speciesSubconfig (ω'.erase w) i₀ := by
      ext y
      simp only [ω', mem_speciesSubconfig, mem_erase, mem_filter]
      exact ⟨fun ⟨⟨hyw, hy⟩, hsp⟩ ↦ ⟨⟨hyw, hy, hsp ▸ hi⟩, hsp⟩,
        fun ⟨⟨hyw, hy, _⟩, hsp⟩ ↦ ⟨⟨hyw, hy⟩, hsp⟩⟩
    exact ⟨h1, by rw [speciesSubconfig_insert_of_eq _ _ hzsp,
      speciesSubconfig_insert_of_eq _ _ hzsp, h1]⟩
  have hterm (M : Fin p → Fin p → ℝ) (hM₀₁ : M i₀ i₁ = 0)
      (w : Fin p → Individual p → Finset (Individual p) → ℝ) :
      (∑ i₂ : Fin p, M i₀ i₂ * w i₂ z₀ (speciesSubconfig ω i₂)) =
        (∑ i₂ : Fin p, M i₀ i₂ * w i₂ z₀ (speciesSubconfig ω' i₂)) ∧
      (∑ z ∈ ω, M i₀ (indSpecies z) *
        (w i₀ z (speciesSubconfig (insert z₀ (ω.erase z)) i₀) -
          w i₀ z (speciesSubconfig (ω.erase z) i₀))) =
        ∑ z ∈ ω', M i₀ (indSpecies z) *
          (w i₀ z (speciesSubconfig (insert z₀ (ω'.erase z)) i₀) -
            w i₀ z (speciesSubconfig (ω'.erase z) i₀)) := by
    refine ⟨sum_congr rfl fun i₂ _ ↦ ?_, ?_⟩
    · by_cases hi₂ : i₂ = i₁
      · subst hi₂; simp [hM₀₁]
      · rw [hsp i₂ hi₂]
    · rw [← sum_filter_add_sum_filter_not ω (fun z ↦ indSpecies z ≠ i₁)]
      have hkill :
          (∑ z ∈ ω.filter (fun z ↦ ¬ indSpecies z ≠ i₁), M i₀ (indSpecies z) *
            (w i₀ z (speciesSubconfig (insert z₀ (ω.erase z)) i₀) -
              w i₀ z (speciesSubconfig (ω.erase z) i₀))) = 0 :=
        sum_eq_zero fun z hz ↦ by
          rw [of_not_not (mem_filter.mp hz).2, hM₀₁, zero_mul]
      rw [hkill, add_zero]
      refine sum_congr rfl fun z hz ↦ ?_
      obtain ⟨h1, h2⟩ := hsp_i₀ z (mem_filter.mp hz).1 (mem_filter.mp hz).2
      rw [h1, h2]
  obtain ⟨hu1, hu2⟩ := hterm α hα₀₁ u
  obtain ⟨hv1, hv2⟩ := hterm γ hγ₀₁ v
  rw [hu1, hu2, hv1, hv2]

/-- Background log-weight $F(\xi_{-\{i_0, i_1\}})$ depending only on individuals of species outside
$\{i_0, i_1\}$ (`supplementary_material.tex` §2, Proposition 2, lines 181, 188–193). -/
noncomputable def condWeightRest {p K : ℕ} (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ)
    (β : Fin p → Fin K → ℝ) (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    (α γ : Fin p → Fin p → ℝ) (i₀ i₁ : Fin p) (ω_rest : Finset (Individual p)) : ℝ := by
  classical
  exact (∑ z ∈ ω_rest, covariateLogIntensity β₀ X β (indLoc z) (indSpecies z)) +
    (∑ i₂ : Fin p, if i₂ = i₀ ∨ i₂ = i₁ then 0 else
      ∑ z ∈ ω_rest, α (indSpecies z) i₂ * u i₂ z (speciesSubconfig (ω_rest.erase z) i₂)) +
    (∑ i₂ : Fin p, if i₂ = i₀ ∨ i₂ = i₁ then 0 else
      ∑ z ∈ ω_rest, γ (indSpecies z) i₂ * v i₂ z (speciesSubconfig (ω_rest.erase z) i₂))

/-- Species-$j$ conditional log-weight branch $F_j(\omega_j, \xi_{-\{i_0, i_1\}})$ collecting all
terms involving points of $\omega_j$ (`supplementary_material.tex` §2, Proposition 2,
lines 179–193). -/
noncomputable def condWeightBranch {p K : ℕ} (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ)
    (β : Fin p → Fin K → ℝ) (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    (α γ : Fin p → Fin p → ℝ) (j : Fin p)
    (ωj ω_rest : Finset (Individual p)) : ℝ := by
  classical
  exact (∑ z ∈ ωj, covariateLogIntensity β₀ X β (indLoc z) (indSpecies z)) +
    (∑ i₂ : Fin p, ∑ z ∈ ωj,
      α j i₂ * u i₂ z (speciesSubconfig ((ωj ∪ ω_rest).erase z) i₂)) +
    (∑ z ∈ ω_rest, α (indSpecies z) j * u j z ωj) +
    (∑ i₂ : Fin p, ∑ z ∈ ωj,
      γ j i₂ * v i₂ z (speciesSubconfig ((ωj ∪ ω_rest).erase z) i₂)) +
    (∑ z ∈ ω_rest, γ (indSpecies z) j * v j z ωj)

theorem condWeightRest_def {p K : ℕ} [DecidableEq (Individual p)] (β₀ : Fin p → ℝ)
    (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ)
    (u v : Fin p → Individual p → Finset (Individual p) → ℝ) (α γ : Fin p → Fin p → ℝ)
    (i₀ i₁ : Fin p) (ω_rest : Finset (Individual p)) :
    condWeightRest β₀ X β u v α γ i₀ i₁ ω_rest =
      (∑ z ∈ ω_rest, covariateLogIntensity β₀ X β (indLoc z) (indSpecies z)) +
      (∑ i₂ : Fin p, if i₂ = i₀ ∨ i₂ = i₁ then 0 else
        ∑ z ∈ ω_rest, α (indSpecies z) i₂ * u i₂ z (speciesSubconfig (ω_rest.erase z) i₂)) +
      (∑ i₂ : Fin p, if i₂ = i₀ ∨ i₂ = i₁ then 0 else
        ∑ z ∈ ω_rest, γ (indSpecies z) i₂ * v i₂ z (speciesSubconfig (ω_rest.erase z) i₂)) := by
  unfold condWeightRest
  convert rfl

theorem condWeightBranch_def {p K : ℕ} [DecidableEq (Individual p)] (β₀ : Fin p → ℝ)
    (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ)
    (u v : Fin p → Individual p → Finset (Individual p) → ℝ) (α γ : Fin p → Fin p → ℝ)
    (j : Fin p) (ωj ω_rest : Finset (Individual p)) :
    condWeightBranch β₀ X β u v α γ j ωj ω_rest =
      (∑ z ∈ ωj, covariateLogIntensity β₀ X β (indLoc z) (indSpecies z)) +
      (∑ i₂ : Fin p, ∑ z ∈ ωj,
        α j i₂ * u i₂ z (speciesSubconfig ((ωj ∪ ω_rest).erase z) i₂)) +
      (∑ z ∈ ω_rest, α (indSpecies z) j * u j z ωj) +
      (∑ i₂ : Fin p, ∑ z ∈ ωj,
        γ j i₂ * v i₂ z (speciesSubconfig ((ωj ∪ ω_rest).erase z) i₂)) +
      (∑ z ∈ ω_rest, γ (indSpecies z) j * v j z ωj) := by
  unfold condWeightBranch
  convert rfl

/-- Additive conditional log-weight decomposition for Proposition 2 of the supplementary material
(`prop:ConditionalIntensityTwoSpecies`, valid for all `u, v` and all `N : ℕ∞`). -/
theorem modelLogWeight_conditional_twoSpecies_add_eq {p K : ℕ} (β₀ : Fin p → ℝ)
    (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ)
    (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    {α γ : Fin p → Fin p → ℝ} (hα : IsSymmetricMatrix α) (hγ : IsSymmetricMatrix γ)
    {i₀ i₁ : Fin p} (hi : i₀ ≠ i₁) (hα₀₁ : α i₀ i₁ = 0) (hγ₀₁ : γ i₀ i₁ = 0)
    {ω₁ ω₂ ω_rest : Finset (Individual p)}
    (hω₁ : ∀ z ∈ ω₁, indSpecies z = i₀) (hω₂ : ∀ z ∈ ω₂, indSpecies z = i₁)
    (hrest : ∀ z ∈ ω_rest, indSpecies z ≠ i₀ ∧ indSpecies z ≠ i₁) :
    modelLogWeight β₀ X β u v α γ (ω₁ ∪ ω₂ ∪ ω_rest) =
      condWeightRest β₀ X β u v α γ i₀ i₁ ω_rest +
        condWeightBranch β₀ X β u v α γ i₀ ω₁ ω_rest +
        condWeightBranch β₀ X β u v α γ i₁ ω₂ ω_rest := by
  classical
  let ω := ω₁ ∪ ω₂ ∪ ω_rest
  have hd12 : Disjoint ω₁ ω₂ :=
    disjoint_left.mpr fun z h1 h2 ↦ hi ((hω₁ z h1).symm.trans (hω₂ z h2))
  have hd1r : Disjoint ω₁ ω_rest := disjoint_left.mpr fun z h1 hr ↦ (hrest z hr).1 (hω₁ z h1)
  have hd2r : Disjoint ω₂ ω_rest := disjoint_left.mpr fun z h2 hr ↦ (hrest z hr).2 (hω₂ z h2)
  have hd12r : Disjoint (ω₁ ∪ ω₂) ω_rest := disjoint_union_left.mpr ⟨hd1r, hd2r⟩
  have hcov : (∑ z ∈ ω, covariateLogIntensity β₀ X β (indLoc z) (indSpecies z)) =
      (∑ z ∈ ω_rest, covariateLogIntensity β₀ X β (indLoc z) (indSpecies z)) +
        (∑ z ∈ ω₁, covariateLogIntensity β₀ X β (indLoc z) (indSpecies z)) +
        (∑ z ∈ ω₂, covariateLogIntensity β₀ X β (indLoc z) (indSpecies z)) := by
    dsimp only [ω]
    rw [sum_union hd12r, sum_union hd12]
    ring
  have her1 : ∀ z ∈ ω₁, ∀ i₂ : Fin p, i₂ ≠ i₁ →
      speciesSubconfig (ω.erase z) i₂ = speciesSubconfig ((ω₁ ∪ ω_rest).erase z) i₂ := by
    intro z _ i₂ hi₂
    ext y
    simp only [ω, mem_speciesSubconfig, mem_erase, mem_union]
    exact ⟨fun ⟨⟨hyz, hy⟩, hsp⟩ ↦ by
        rcases hy with (hy1 | hy2) | hyr
        · exact ⟨⟨hyz, Or.inl hy1⟩, hsp⟩
        · exact False.elim (hi₂ (hsp.symm.trans (hω₂ y hy2)))
        · exact ⟨⟨hyz, Or.inr hyr⟩, hsp⟩,
      fun ⟨⟨hyz, hy⟩, hsp⟩ ↦ ⟨⟨hyz, hy.elim (Or.inl ∘ Or.inl) Or.inr⟩, hsp⟩⟩
  have her2 : ∀ z ∈ ω₂, ∀ i₂ : Fin p, i₂ ≠ i₀ →
      speciesSubconfig (ω.erase z) i₂ = speciesSubconfig ((ω₂ ∪ ω_rest).erase z) i₂ := by
    intro z _ i₂ hi₂
    ext y
    simp only [ω, mem_speciesSubconfig, mem_erase, mem_union]
    exact ⟨fun ⟨⟨hyz, hy⟩, hsp⟩ ↦ by
        rcases hy with (hy1 | hy2) | hyr
        · exact False.elim (hi₂ (hsp.symm.trans (hω₁ y hy1)))
        · exact ⟨⟨hyz, Or.inl hy2⟩, hsp⟩
        · exact ⟨⟨hyz, Or.inr hyr⟩, hsp⟩,
      fun ⟨⟨hyz, hy⟩, hsp⟩ ↦ ⟨⟨hyz, hy.elim (Or.inl ∘ Or.inr) Or.inr⟩, hsp⟩⟩
  have herr : ∀ z ∈ ω_rest, ∀ i₂ : Fin p,
      speciesSubconfig (ω.erase z) i₂ =
        if i₂ = i₀ then ω₁
        else if i₂ = i₁ then ω₂
        else speciesSubconfig (ω_rest.erase z) i₂ := by
    intro z hz i₂
    have hzr := hrest z hz
    split_ifs with h0 h1
    · subst h0
      ext y
      simp only [ω, mem_speciesSubconfig, mem_erase, mem_union]
      exact ⟨fun ⟨⟨_, hy⟩, hsp⟩ ↦ by
          rcases hy with (hy1 | hy2) | hyr
          · exact hy1
          · exact False.elim (hi ((hω₂ y hy2).symm.trans hsp).symm)
          · exact False.elim ((hrest y hyr).1 hsp),
        fun hy1 ↦ ⟨⟨fun heq ↦ hzr.1 (heq ▸ hω₁ y hy1), Or.inl (Or.inl hy1)⟩, hω₁ y hy1⟩⟩
    · subst h1
      ext y
      simp only [ω, mem_speciesSubconfig, mem_erase, mem_union]
      exact ⟨fun ⟨⟨_, hy⟩, hsp⟩ ↦ by
          rcases hy with (hy1 | hy2) | hyr
          · exact False.elim (hi ((hω₁ y hy1).symm.trans hsp))
          · exact hy2
          · exact False.elim ((hrest y hyr).2 hsp),
        fun hy2 ↦ ⟨⟨fun heq ↦ hzr.2 (heq ▸ hω₂ y hy2), Or.inl (Or.inr hy2)⟩, hω₂ y hy2⟩⟩
    · ext y
      simp only [ω, mem_speciesSubconfig, mem_erase, mem_union]
      exact ⟨fun ⟨⟨hyz, hy⟩, hsp⟩ ↦ by
          rcases hy with (hy1 | hy2) | hyr
          · exact False.elim (h0 (hsp.symm.trans (hω₁ y hy1)))
          · exact False.elim (h1 (hsp.symm.trans (hω₂ y hy2)))
          · exact ⟨⟨hyz, hyr⟩, hsp⟩,
        fun ⟨⟨hyz, hyr⟩, hsp⟩ ↦ ⟨⟨hyz, Or.inr hyr⟩, hsp⟩⟩
  have hsplit (M : Fin p → Fin p → ℝ) (hM : IsSymmetricMatrix M) (hM01 : M i₀ i₁ = 0)
      (w : Fin p → Individual p → Finset (Individual p) → ℝ) :
      (∑ i₂ : Fin p, ∑ z ∈ ω, M (indSpecies z) i₂ * w i₂ z (speciesSubconfig (ω.erase z) i₂)) =
        (∑ i₂ : Fin p, if i₂ = i₀ ∨ i₂ = i₁ then 0 else
          ∑ z ∈ ω_rest, M (indSpecies z) i₂ * w i₂ z (speciesSubconfig (ω_rest.erase z) i₂)) +
        ((∑ i₂ : Fin p, ∑ z ∈ ω₁,
            M i₀ i₂ * w i₂ z (speciesSubconfig ((ω₁ ∪ ω_rest).erase z) i₂)) +
          ∑ z ∈ ω_rest, M (indSpecies z) i₀ * w i₀ z ω₁) +
        ((∑ i₂ : Fin p, ∑ z ∈ ω₂,
            M i₁ i₂ * w i₂ z (speciesSubconfig ((ω₂ ∪ ω_rest).erase z) i₂)) +
          ∑ z ∈ ω_rest, M (indSpecies z) i₁ * w i₁ z ω₂) := by
    have hM10 : M i₁ i₀ = 0 := ((isSymmetricMatrix_iff M).mp hM i₀ i₁).symm.trans hM01
    have h1 :
        (∑ i₂ : Fin p, ∑ z ∈ ω₁, M (indSpecies z) i₂ * w i₂ z (speciesSubconfig (ω.erase z) i₂)) =
          ∑ i₂ : Fin p, ∑ z ∈ ω₁,
            M i₀ i₂ * w i₂ z (speciesSubconfig ((ω₁ ∪ ω_rest).erase z) i₂) := by
      refine sum_congr rfl fun i₂ _ ↦ sum_congr rfl fun z hz ↦ ?_
      rw [hω₁ z hz]
      by_cases hi₂ : i₂ = i₁
      · subst hi₂; simp [hM01]
      · rw [her1 z hz i₂ hi₂]
    have h2 :
        (∑ i₂ : Fin p, ∑ z ∈ ω₂, M (indSpecies z) i₂ * w i₂ z (speciesSubconfig (ω.erase z) i₂)) =
          ∑ i₂ : Fin p, ∑ z ∈ ω₂,
            M i₁ i₂ * w i₂ z (speciesSubconfig ((ω₂ ∪ ω_rest).erase z) i₂) := by
      refine sum_congr rfl fun i₂ _ ↦ sum_congr rfl fun z hz ↦ ?_
      rw [hω₂ z hz]
      by_cases hi₂ : i₂ = i₀
      · subst hi₂; simp [hM10]
      · rw [her2 z hz i₂ hi₂]
    have hr :
        (∑ i₂ : Fin p, ∑ z ∈ ω_rest,
            M (indSpecies z) i₂ * w i₂ z (speciesSubconfig (ω.erase z) i₂)) =
          (∑ i₂ : Fin p, if i₂ = i₀ ∨ i₂ = i₁ then 0 else
            ∑ z ∈ ω_rest, M (indSpecies z) i₂ * w i₂ z (speciesSubconfig (ω_rest.erase z) i₂)) +
          (∑ z ∈ ω_rest, M (indSpecies z) i₀ * w i₀ z ω₁) +
          (∑ z ∈ ω_rest, M (indSpecies z) i₁ * w i₁ z ω₂) := by
      have hterm : ∀ i₂ : Fin p,
          (∑ z ∈ ω_rest, M (indSpecies z) i₂ * w i₂ z (speciesSubconfig (ω.erase z) i₂)) =
            (if i₂ = i₀ ∨ i₂ = i₁ then 0 else
              ∑ z ∈ ω_rest, M (indSpecies z) i₂ * w i₂ z (speciesSubconfig (ω_rest.erase z) i₂)) +
            (if i₂ = i₀ then ∑ z ∈ ω_rest, M (indSpecies z) i₀ * w i₀ z ω₁ else 0) +
            (if i₂ = i₁ then ∑ z ∈ ω_rest, M (indSpecies z) i₁ * w i₁ z ω₂ else 0) := by
        intro i₂
        by_cases h0 : i₂ = i₀
        · subst h0
          simp only [true_or, ↓reduceIte, zero_add, hi, add_zero]
          refine sum_congr rfl fun z hz ↦ ?_
          simp [herr z hz]
        · by_cases h1' : i₂ = i₁
          · subst h1'
            simp only [or_true, ↓reduceIte, h0, add_zero, zero_add]
            refine sum_congr rfl fun z hz ↦ ?_
            simp [herr z hz, h0]
          · simp only [h0, h1', or_self, ↓reduceIte, add_zero]
            refine sum_congr rfl fun z hz ↦ ?_
            simp [herr z hz, h0, h1']
      simp_rw [hterm]
      simp [sum_add_distrib]
    have hsplit_z :
        (∑ i₂ : Fin p, ∑ z ∈ ω, M (indSpecies z) i₂ * w i₂ z (speciesSubconfig (ω.erase z) i₂)) =
          (∑ i₂ : Fin p, ∑ z ∈ ω₁,
              M (indSpecies z) i₂ * w i₂ z (speciesSubconfig (ω.erase z) i₂)) +
            (∑ i₂ : Fin p, ∑ z ∈ ω₂,
              M (indSpecies z) i₂ * w i₂ z (speciesSubconfig (ω.erase z) i₂)) +
            (∑ i₂ : Fin p, ∑ z ∈ ω_rest,
              M (indSpecies z) i₂ * w i₂ z (speciesSubconfig (ω.erase z) i₂)) := by
      dsimp only [ω]
      simp_rw [sum_union hd12r, sum_union hd12, sum_add_distrib]
    rw [hsplit_z, h1, h2, hr]
    ring
  rw [modelLogWeight_def, condWeightRest_def, condWeightBranch_def, condWeightBranch_def, hcov,
    hsplit α hα hα₀₁ u, hsplit γ hγ hγ₀₁ v]
  ring

/-- Conditional density factorization (`supplementary_material.tex` §2, Proposition 2
`\label{prop:ConditionalIntensityTwoSpecies}`, valid for all `u, v`, all `N : ℕ∞`, and all `C`). -/
theorem modelDensity_conditional_twoSpecies_factor {p K : ℕ} (β₀ : Fin p → ℝ)
    (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ)
    (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    {α γ : Fin p → Fin p → ℝ} (hα : IsSymmetricMatrix α) (hγ : IsSymmetricMatrix γ)
    {i₀ i₁ : Fin p} (hi : i₀ ≠ i₁) (hα₀₁ : α i₀ i₁ = 0) (hγ₀₁ : γ i₀ i₁ = 0) (C : ℝ)
    {ω₁ ω₂ ω_rest : Finset (Individual p)}
    (hω₁ : ∀ z ∈ ω₁, indSpecies z = i₀) (hω₂ : ∀ z ∈ ω₂, indSpecies z = i₁)
    (hrest : ∀ z ∈ ω_rest, indSpecies z ≠ i₀ ∧ indSpecies z ≠ i₁) :
    modelDensity β₀ X β u v α γ C (ω₁ ∪ ω₂ ∪ ω_rest) =
      (C * Real.exp (condWeightRest β₀ X β u v α γ i₀ i₁ ω_rest)) *
        Real.exp (condWeightBranch β₀ X β u v α γ i₀ ω₁ ω_rest) *
        Real.exp (condWeightBranch β₀ X β u v α γ i₁ ω₂ ω_rest) := by
  rw [modelDensity_def, modelLogWeight_conditional_twoSpecies_add_eq β₀ X β u v hα hγ hi hα₀₁ hγ₀₁
    hω₁ hω₂ hrest, Real.exp_add, Real.exp_add]
  ring

end Papers.arxiv_2205_03967
