module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingming Zhu, Jiawen Zhang,
   "Characterisations for uniform amenability", arXiv:2208.04755,
   https://arxiv.org/abs/2208.04755. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2208_04755.Preliminaries
public import Papers.arxiv_2208_04755.GeneralCase
public import Papers.arxiv_2208_04755.AssociatedOperators

/-!
# Amenable Case and Coarse Disjoint Unions of Finite Groups

This module formalizes Theorem 3.8 and Corollary 3.9 of Jingming Zhu and Jiawen Zhang,
*"Characterisations for uniform amenability"*, `arXiv:2208.04755` (CC0 1.0):

- **Equivalence in the amenable case** (`thm:main result amenability`): for a family
  $\{(G_i, S_i)\}_{i \in I}$ of finitely generated amenable groups, equivalence between the
  uniform $\ell^1$-bounded Hulanicki–Reiter condition (`HasUniformL1HulanickiReiter`), the
  uniform associated-operator norm condition (`HasUniformAssociatedOpHulanickiReiter`), the
  uniform support-cardinality condition (`HasUniformSupportCardHulanickiReiter`), uniform
  amenability (`IsUniformlyAmenableFamily`), and uniform Property A
  (`HasUniformPropertyA (fun i ↦ WithWordDist (S i))`) under a uniform bound on generating-set
  cardinalities.
- **Coarse disjoint unions of finite groups** (`cor:main result amenability`): word-metric
  amenability of finite generated groups (`isWordMetricAmenable_of_finite`), equivalence between
  Yu's Property A on a coarse disjoint union $X$ of finite generated groups with uniformly
  bounded generating-set cardinalities and uniform Property A of the family
  (`IsCoarseDisjointUnion.hasPropertyA_iff_hasUniformPropertyA_of_finite`), and the full five-way
  equivalence `coarseDisjointUnion_finite_groups_tfae`.

## Main declarations

- `hasUniformL1HulanickiReiter_iff_hasUniformAssociatedOpHulanickiReiter`,
  `HasUniformAssociatedOpHulanickiReiter.hasUniformSupportCardHulanickiReiter`,
  `isUniformlyAmenableFamily_iff_hasUniformPropertyA`,
  `uniformAmenability_amenable_tfae`,
  `exists_nondegenerate_amenable_tfae_witness`.
- `isWordMetricAmenable_of_finite`,
  `IsCoarseDisjointUnion.hasPropertyA_iff_hasUniformPropertyA_of_finite`,
  `coarseDisjointUnion_finite_groups_tfae`,
  `exists_nondegenerate_coarseDisjointUnion_witness`.

## Source correspondence

Corresponds to `characterisations_for_uniform_amenability_rev.tex`
(`arXiv:2208.04755`, lines 533–559):
-  —
  `hasUniformL1HulanickiReiter_iff_hasUniformAssociatedOpHulanickiReiter`,
  `HasUniformAssociatedOpHulanickiReiter.hasUniformSupportCardHulanickiReiter`,
  `isUniformlyAmenableFamily_iff_hasUniformPropertyA`,
  `uniformAmenability_amenable_tfae`.
-  —
  `isWordMetricAmenable_of_finite`,
  `IsCoarseDisjointUnion.hasPropertyA_iff_hasUniformPropertyA_of_finite`,
  `coarseDisjointUnion_finite_groups_tfae`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal symmDiff

namespace Papers.arxiv_2208_04755

open Group

/-! ### 1. Equivalence of uniform amenability characterisations in the amenable case -/

section MainTheoremAmenable

/-- For any indexed family of generated amenable groups $\{(G_i, S_i)\}_{i \in I}$, the uniform
$\ell^1$-bounded Hulanicki–Reiter condition is equivalent to the uniform associated-operator
norm condition. -/
theorem hasUniformL1HulanickiReiter_iff_hasUniformAssociatedOpHulanickiReiter
    {I : Type*} {G : I → Type*} [∀ i, Group (G i)] {S : ∀ i, Set (G i)}
    [∀ i, Fact (Subgroup.closure (S i) = ⊤)]
    (hAmen : ∀ i, IsWordMetricAmenable (S i)) :
    HasUniformL1HulanickiReiter S ↔ HasUniformAssociatedOpHulanickiReiter S := by
  rw [hasUniformL1HulanickiReiter_iff, hasUniformAssociatedOpHulanickiReiter_iff]
  have hnorm_sq : ∀ (i : I) (f : lp (fun _ : G i ↦ ℂ) 2),
      f ∈ lpUnitNonneg (G i) 2 → ∀ h₁ : Memℓp (f : G i → ℂ) 1,
        ‖associatedOp (toLp (f : G i → ℂ) h₁)‖ = ‖toLp (f : G i → ℂ) h₁‖ ^ 2 :=
    fun i f hf_unit h₁ ↦
      norm_associatedOp_eq_sq_of_isWordMetricAmenable (hAmen i) (toLp (f : G i → ℂ) h₁)
        fun x ↦ ⟨re_mem_Icc_of_mem_lpUnitNonneg (by simp) hf_unit x,
          im_eq_zero_of_mem_lpUnitNonneg hf_unit x⟩
  constructor
  · intro h ε hε
    obtain ⟨M, hM, f, hf⟩ := h ε hε
    refine ⟨M ^ 2, by positivity, f, fun i ↦ ?_⟩
    obtain ⟨hf_unit, hf_var, h₁, h₁_le⟩ := hf i
    refine ⟨hf_unit, hf_var, h₁, ?_⟩
    rw [hnorm_sq i (f i) hf_unit h₁]
    exact pow_le_pow_left₀ (norm_nonneg _) h₁_le 2
  · intro h ε hε
    obtain ⟨M', hM', f, hf⟩ := h ε hε
    refine ⟨Real.sqrt M', Real.sqrt_pos.mpr hM', f, fun i ↦ ?_⟩
    obtain ⟨hf_unit, hf_var, h₁, hop_le⟩ := hf i
    refine ⟨hf_unit, hf_var, h₁, ?_⟩
    have hsq : ‖toLp (f i : G i → ℂ) h₁‖ ^ 2 ≤ (Real.sqrt M') ^ 2 := by
      rw [← hnorm_sq i (f i) hf_unit h₁, Real.sq_sqrt hM'.le]
      exact hop_le
    nlinarith [norm_nonneg (toLp (f i : G i → ℂ) h₁), Real.sqrt_nonneg M']

/-- For any indexed family of generated amenable groups $\{(G_i, S_i)\}_{i \in I}$, the uniform
associated-operator norm condition implies the uniform support-cardinality Hulanicki–Reiter
condition. -/
theorem HasUniformAssociatedOpHulanickiReiter.hasUniformSupportCardHulanickiReiter
    {I : Type*} {G : I → Type*} [∀ i, Group (G i)] {S : ∀ i, Set (G i)}
    [∀ i, Fact (Subgroup.closure (S i) = ⊤)]
    (hAmen : ∀ i, IsWordMetricAmenable (S i))
    (h : HasUniformAssociatedOpHulanickiReiter S) :
    HasUniformSupportCardHulanickiReiter S :=
  ((hasUniformL1HulanickiReiter_iff_hasUniformAssociatedOpHulanickiReiter hAmen).mpr
    h).hasUniformSupportCardHulanickiReiter

/-- For any indexed family of finitely generated amenable groups $\{(G_i, S_i)\}_{i \in I}$,
uniform amenability is equivalent to uniform Property A in the induced word metrics. -/
theorem isUniformlyAmenableFamily_iff_hasUniformPropertyA
    {I : Type*} {G : I → Type*} [∀ i, Group (G i)] {S : ∀ i, Set (G i)}
    [∀ i, Fact (Subgroup.closure (S i) = ⊤)]
    (hS : ∀ i, (S i).Finite) (hAmen : ∀ i, IsWordMetricAmenable (S i)) :
    IsUniformlyAmenableFamily S ↔ HasUniformPropertyA (fun i ↦ WithWordDist (S i)) := by
  rw [isUniformlyAmenableFamily_iff_lpUnitNonneg,
    hasUniformPropertyA_withWordDist_iff_one_variation]
  constructor
  · intro h ε hε
    obtain ⟨D, hD, f, hf⟩ := h ε hε
    have hex : ∀ i : I, ∃ ξi : WithWordDist (S i) → lp (fun _ : WithWordDist (S i) ↦ ℂ) 2,
        (∀ x, ξi x ∈ lpUnitNonneg (WithWordDist (S i)) 2) ∧
        HasVariation ε 1 ξi ∧
        ∀ x, Function.support (ξi x : WithWordDist (S i) → ℂ) ⊆ Metric.closedBall x D := fun i ↦
      (exists_ball_hulanickiReiter_iff_higsonRoe (hS i) (hAmen i) hε hD).mp
        ⟨f i, hf i⟩
    choose ξ hξ using hex
    exact ⟨D, hD, ξ, hξ⟩
  · intro h ε hε
    obtain ⟨D, hD, ξ, hξ⟩ := h ε hε
    have hex : ∀ i : I, ∃ fi : lp (fun _ : G i ↦ ℂ) 2,
        fi ∈ lpUnitNonneg (G i) 2 ∧
        (∀ s ∈ S i, ‖fi - rightTranslateLp 2 s fi‖ ≤ ε) ∧
        Function.support (fi : G i → ℂ) ⊆ {γ : G i | wordDist (S i) 1 γ ≤ D} := fun i ↦
      (exists_ball_hulanickiReiter_iff_higsonRoe (hS i) (hAmen i) hε hD).mpr
        ⟨ξ i, hξ i⟩
    choose f hf using hex
    exact ⟨D, hD, f, hf⟩

/-- For any indexed family of finitely generated amenable groups $\{(G_i, S_i)\}_{i \in I}$ with
uniformly bounded generating-set cardinalities $\sharp S_i \le L$, all five uniform amenability
and uniform Property A conditions are equivalent. -/
theorem uniformAmenability_amenable_tfae
    {I : Type*} {G : I → Type*} [∀ i, Group (G i)] {S : ∀ i, Set (G i)}
    [∀ i, Fact (Subgroup.closure (S i) = ⊤)]
    (hS : ∀ i, (S i).Finite) (hAmen : ∀ i, IsWordMetricAmenable (S i))
    (hL : ∃ L : ℝ, 0 < L ∧ ∀ i : I, ((S i).ncard : ℝ) ≤ L) :
    [HasUniformL1HulanickiReiter S,
      HasUniformAssociatedOpHulanickiReiter S,
      HasUniformSupportCardHulanickiReiter S,
      IsUniformlyAmenableFamily S,
      HasUniformPropertyA (fun i ↦ WithWordDist (S i))].TFAE := by
  have h12 := hasUniformL1HulanickiReiter_iff_hasUniformAssociatedOpHulanickiReiter hAmen
  have h134 := uniformAmenability_general_tfae hS hL
  have h45 := isUniformlyAmenableFamily_iff_hasUniformPropertyA hS hAmen
  have h14 : HasUniformL1HulanickiReiter S ↔ IsUniformlyAmenableFamily S :=
    h134.out 1 3
  have h34 : HasUniformSupportCardHulanickiReiter S ↔ IsUniformlyAmenableFamily S :=
    h134.out 2 3
  refine List.tfae_of_forall (b := IsUniformlyAmenableFamily S) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact h14
  · exact h12.symm.trans h14
  · exact h34
  · exact Iff.rfl
  · exact h45.symm

end MainTheoremAmenable

/-! ### 2. Finite groups and coarse disjoint unions (`cor:main result amenability`) -/

section CoarseDisjointUnionAmenable

/-- Every finite generated group $(G, S)$ is word-metric amenable (witnessed by $F = G$). -/
theorem isWordMetricAmenable_of_finite {G : Type*} [Group G] [Finite G]
    (S : Set G) [Fact (Subgroup.closure S = ⊤)] :
    IsWordMetricAmenable S := by
  have : Finite (WithWordDist S) :=
    Finite.of_injective WithWordDist.toGroup fun _ _ h ↦ WithWordDist.ext h
  rw [isWordMetricAmenable_iff]
  intro R _ ε hε
  refine ⟨Set.univ, Set.finite_univ, ⟨.ofGroup 1, Set.mem_univ _⟩, ?_, ?_⟩
  · have hemp : rBoundary R (Set.univ : Set (WithWordDist S)) = ∅ := by
      ext x; simp [mem_rBoundary_iff]
    rw [hemp]
    exact Set.finite_empty
  · have hemp : rBoundary R (Set.univ : Set (WithWordDist S)) = ∅ := by
      ext x; simp [mem_rBoundary_iff]
    simp [hemp, hε.le]

private lemma sq_sqrt_sub_sqrt_le_abs_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (√a - √b) ^ 2 ≤ |a - b| := by
  have haux : ∀ {x y : ℝ}, 0 ≤ y → y ≤ x → (√x - √y) ^ 2 ≤ x - y := fun {x y} hy hyx ↦ by
    have hsub : 0 ≤ √x - √y := sub_nonneg.mpr (Real.sqrt_le_sqrt hyx)
    calc
      (√x - √y) ^ 2 ≤ (√x - √y) * (√x + √y) := by
        rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg y]) hsub
      _ = (√x) ^ 2 - (√y) ^ 2 := by ring
      _ = x - y := by rw [Real.sq_sqrt (hy.trans hyx), Real.sq_sqrt hy]
  rcases le_total b a with hba | hab
  · exact (haux hb hba).trans_eq (abs_of_nonneg (sub_nonneg.mpr hba)).symm
  · rw [show (√a - √b) ^ 2 = (√b - √a) ^ 2 by ring, abs_sub_comm]
    exact (haux ha hab).trans_eq (abs_of_nonneg (sub_nonneg.mpr hab)).symm

private lemma sum_abs_unif_sub_inter_le {α : Type*} [DecidableEq α] {U P I : Finset α}
    (hIP : I ⊆ P) (hPU : P ⊆ U) (hI_ne : I.Nonempty) :
    ∑ p ∈ U, |(if p ∈ P then (P.card : ℝ)⁻¹ else 0) - (if p ∈ I then (I.card : ℝ)⁻¹ else 0)| ≤
      2 * (((P \ I).card : ℝ) / (I.card : ℝ)) := by
  have hI_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI_ne.card_pos
  have hP_pos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr (hI_ne.mono hIP).card_pos
  have hIP_le : (I.card : ℝ) ≤ (P.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hIP)
  have hinv_le : (P.card : ℝ)⁻¹ ≤ (I.card : ℝ)⁻¹ := inv_anti₀ hI_pos hIP_le
  have hsplitP : P = I ∪ (P \ I) := (Finset.union_sdiff_of_subset hIP).symm
  have hdisj : Disjoint I (P \ I) := Finset.disjoint_sdiff
  have hcard_add : (I.card : ℝ) + ((P \ I).card : ℝ) = (P.card : ℝ) := by
    have h1 := Finset.card_union_of_disjoint hdisj
    rw [← hsplitP] at h1; exact_mod_cast h1.symm
  have hsum_U : ∑ p ∈ U, |(if p ∈ P then (P.card : ℝ)⁻¹ else 0) -
        (if p ∈ I then (I.card : ℝ)⁻¹ else 0)| =
      ∑ p ∈ P, |(if p ∈ P then (P.card : ℝ)⁻¹ else 0) - (if p ∈ I then (I.card : ℝ)⁻¹ else 0)| :=
    (Finset.sum_subset hPU fun p _ hpP ↦ by
      have hpI : p ∉ I := fun h ↦ hpP (hIP h)
      simp [hpP, hpI]).symm
  have hsplit_sum : ∑ p ∈ P, |(if p ∈ P then (P.card : ℝ)⁻¹ else 0) -
        (if p ∈ I then (I.card : ℝ)⁻¹ else 0)| =
      (∑ p ∈ I, |(if p ∈ P then (P.card : ℝ)⁻¹ else 0) -
        (if p ∈ I then (I.card : ℝ)⁻¹ else 0)|) +
      ∑ p ∈ P \ I, |(if p ∈ P then (P.card : ℝ)⁻¹ else 0) -
        (if p ∈ I then (I.card : ℝ)⁻¹ else 0)| := by
    conv_lhs => arg 1; rw [hsplitP]
    exact Finset.sum_union hdisj
  rw [hsum_U, hsplit_sum]
  have h_on_I : ∑ p ∈ I, |(if p ∈ P then (P.card : ℝ)⁻¹ else 0) -
        (if p ∈ I then (I.card : ℝ)⁻¹ else 0)| =
      (I.card : ℝ) * ((I.card : ℝ)⁻¹ - (P.card : ℝ)⁻¹) := by
    have hsumI : ∑ p ∈ I, |(if p ∈ P then (P.card : ℝ)⁻¹ else 0) -
          (if p ∈ I then (I.card : ℝ)⁻¹ else 0)| =
        ∑ _p ∈ I, ((I.card : ℝ)⁻¹ - (P.card : ℝ)⁻¹) :=
      Finset.sum_congr rfl fun p hp ↦ by
        have hpP : p ∈ P := hIP hp
        simp only [hp, hpP, ↓reduceIte]
        exact (abs_sub_comm _ _).trans (abs_of_nonneg (sub_nonneg.mpr hinv_le))
    rw [hsumI, Finset.sum_const, nsmul_eq_mul]
  have h_on_diff : ∑ p ∈ P \ I, |(if p ∈ P then (P.card : ℝ)⁻¹ else 0) -
      (if p ∈ I then (I.card : ℝ)⁻¹ else 0)| = ((P \ I).card : ℝ) * (P.card : ℝ)⁻¹ := by
    have hsumDiff : ∑ p ∈ P \ I, |(if p ∈ P then (P.card : ℝ)⁻¹ else 0) -
          (if p ∈ I then (I.card : ℝ)⁻¹ else 0)| =
        ∑ _p ∈ P \ I, (P.card : ℝ)⁻¹ :=
      Finset.sum_congr rfl fun p hp ↦ by
        have hpP : p ∈ P := (Finset.mem_sdiff.mp hp).1
        have hpI : p ∉ I := (Finset.mem_sdiff.mp hp).2
        simp [hpP, hpI, abs_of_nonneg (inv_nonneg.mpr hP_pos.le)]
    rw [hsumDiff, Finset.sum_const, nsmul_eq_mul]
  rw [h_on_I, h_on_diff, show (I.card : ℝ) * ((I.card : ℝ)⁻¹ - (P.card : ℝ)⁻¹) +
    ((P \ I).card : ℝ) * (P.card : ℝ)⁻¹ = 2 * (((P \ I).card : ℝ) / (P.card : ℝ)) by
      rw [mul_sub, mul_inv_cancel₀ hI_pos.ne', div_eq_mul_inv, ← mul_inv_cancel₀ hP_pos.ne',
        ← hcard_add]
      ring]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hI_pos hIP_le) (by positivity)

private lemma exists_higsonRoe_of_propertyA_sets {Y : Type*} [PseudoMetricSpace Y]
    {ε R D : ℝ} (hε : 0 < ε) (A : Y → Set (Y × ℕ))
    (hAfin_ne : ∀ y : Y, (A y).Finite ∧ (A y).Nonempty)
    (hAvar : ∀ y₁ y₂ : Y, dist y₁ y₂ ≤ R →
      (A y₁ ∩ A y₂).Nonempty ∧
        ((symmDiff (A y₁) (A y₂)).ncard : ℝ) / ((A y₁ ∩ A y₂).ncard : ℝ) ≤ ε ^ 2 / 2)
    (hAsupp : ∀ y : Y, A y ⊆ Metric.closedBall y D ×ˢ (Set.univ : Set ℕ)) :
    ∃ ξ : Y → lp (fun _ : Y ↦ ℂ) 2,
      (∀ y : Y, ξ y ∈ lpUnitNonneg Y 2) ∧
      HasVariation ε R ξ ∧
      ∀ y : Y, Function.support (ξ y : Y → ℂ) ⊆ Metric.closedBall y D := by
  classical
  have h2pos : 0 < (2 : ℝ≥0∞).toReal := by simp
  let FA : Y → Finset (Y × ℕ) := fun y ↦ (hAfin_ne y).1.toFinset
  have hFA_pos : ∀ y : Y, (0 : ℝ) < ((FA y).card : ℝ) := fun y ↦
    Nat.cast_pos.mpr ((hAfin_ne y).1.toFinset_nonempty.mpr (hAfin_ne y).2).card_pos
  let η : Y → Y → ℝ := fun y z ↦
    (((FA y).filter (fun p ↦ p.1 = z)).card : ℝ) / ((FA y).card : ℝ)
  have hη_nonneg : ∀ y z : Y, 0 ≤ η y z := fun y _ ↦
    div_nonneg (Nat.cast_nonneg _) (hFA_pos y).le
  have hη_zero : ∀ y z : Y, z ∉ (FA y).image Prod.fst → η y z = 0 := fun y z hz ↦ by
    have hempty : (FA y).filter (fun p ↦ p.1 = z) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun p hp heq ↦
        hz (heq ▸ Finset.mem_image_of_mem Prod.fst hp)
    simp [η, hempty]
  have hψ_mem : ∀ y : Y, Memℓp (fun z ↦ √(η y z)) 2 := fun y ↦ by
    rw [memℓp_gen_iff h2pos]
    exact summable_of_ne_finset_zero (s := (FA y).image Prod.fst) fun z hz ↦ by
      simp [hη_zero y z hz]
  have hξ_unit : ∀ y : Y, ofRealFun 2 (fun z ↦ √(η y z)) (hψ_mem y) ∈ lpUnitNonneg Y 2 :=
    fun y ↦ by
      rw [ofRealFun_mem_lpUnitNonneg_iff]
      refine ⟨?_, fun _ ↦ Real.sqrt_nonneg _⟩
      have hsq : ‖toLp (fun z ↦ √(η y z)) (hψ_mem y)‖ ^ (2 : ℝ≥0∞).toReal = 1 := by
        rw [lp.norm_rpow_eq_tsum h2pos,
          tsum_eq_sum (s := (FA y).image Prod.fst) fun z hz ↦ by simp [hη_zero y z hz]]
        have hterm : ∑ z ∈ (FA y).image Prod.fst,
            ‖(toLp (fun z ↦ √(η y z)) (hψ_mem y) : Y → ℝ) z‖ ^ (2 : ℝ≥0∞).toReal =
            ∑ z ∈ (FA y).image Prod.fst, η y z :=
          Finset.sum_congr rfl fun z _ ↦ by
            rw [toLp_apply, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs,
              Real.sq_sqrt (hη_nonneg y z)]
        rw [hterm]
        dsimp [η]
        rw [← Finset.sum_div]
        have hcast : (∑ z ∈ (FA y).image Prod.fst,
            (((FA y).filter (fun p ↦ p.1 = z)).card : ℝ)) = ((FA y).card : ℝ) := by
          exact_mod_cast (Finset.card_eq_sum_card_image Prod.fst (FA y)).symm
        rw [hcast, div_self (hFA_pos y).ne']
      rw [ENNReal.toReal_ofNat, Real.rpow_two] at hsq
      exact (sq_eq_one_iff.mp hsq).resolve_right
        (by linarith [lp.norm_nonneg' (toLp (fun z ↦ √(η y z)) (hψ_mem y))])
  refine ⟨fun y ↦ ofRealFun 2 (fun z ↦ √(η y z)) (hψ_mem y), hξ_unit,
    hasVariation_iff.mpr fun y₁ y₂ hxy ↦ ?_, fun y z hz ↦ ?_⟩
  · obtain ⟨hinter_ne, hratio⟩ := hAvar y₁ y₂ hxy
    let P := FA y₁; let Q := FA y₂; let I := P ∩ Q
    have hI_coe : (I : Set (Y × ℕ)) = A y₁ ∩ A y₂ := by simp [I, P, Q, FA]
    have hsymm_coe : ((P ∆ Q : Finset (Y × ℕ)) : Set (Y × ℕ)) = symmDiff (A y₁) (A y₂) := by
      rw [Finset.coe_symmDiff]; simp [P, Q, FA]
    have hI_ne : I.Nonempty := Finset.coe_nonempty.mp (hI_coe ▸ hinter_ne)
    have hratio_fin : ((P ∆ Q).card : ℝ) / (I.card : ℝ) ≤ ε ^ 2 / 2 := by
      rwa [← Set.ncard_coe_finset (P ∆ Q), ← Set.ncard_coe_finset I, hsymm_coe, hI_coe]
    rw [dist_eq_norm]
    refine lp.norm_le_of_tsum_le h2pos hε.le ?_
    rw [ENNReal.toReal_ofNat, Real.rpow_two]
    let U := P ∪ Q; let Z := U.image Prod.fst
    rw [tsum_eq_sum (s := Z) fun z hz ↦ by
      have hzx : z ∉ P.image Prod.fst := fun h ↦ by
        rcases Finset.mem_image.mp h with ⟨p, hp, rfl⟩
        exact hz (Finset.mem_image_of_mem _ (Finset.mem_union_left Q hp))
      have hzy : z ∉ Q.image Prod.fst := fun h ↦ by
        rcases Finset.mem_image.mp h with ⟨p, hp, rfl⟩
        exact hz (Finset.mem_image_of_mem _ (Finset.mem_union_right P hp))
      simp [hη_zero y₁ z hzx, hη_zero y₂ z hzy]]
    let μP : Y × ℕ → ℝ := fun p ↦ if p ∈ P then (P.card : ℝ)⁻¹ else 0
    let μQ : Y × ℕ → ℝ := fun p ↦ if p ∈ Q then (Q.card : ℝ)⁻¹ else 0
    let μI : Y × ℕ → ℝ := fun p ↦ if p ∈ I then (I.card : ℝ)⁻¹ else 0
    have hηP_fib : ∀ z : Y, η y₁ z = ∑ p ∈ U.filter (fun p ↦ p.1 = z), μP p := fun z ↦ by
      have hsub : P.filter (fun p ↦ p.1 = z) ⊆ U.filter (fun p ↦ p.1 = z) :=
        Finset.filter_subset_filter _ Finset.subset_union_left
      have hsumP : ∑ p ∈ P.filter (fun p ↦ p.1 = z), μP p =
          ∑ _p ∈ P.filter (fun p ↦ p.1 = z), (P.card : ℝ)⁻¹ :=
        Finset.sum_congr rfl fun p hp ↦ by
          have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
          simp only [μP, hpP, ↓reduceIte]
      rw [← Finset.sum_subset hsub fun p hpU hpP ↦ by
        have hnotP : p ∉ P := fun h ↦ hpP (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp hpU).2⟩)
        simp only [μP, hnotP, ↓reduceIte], hsumP, Finset.sum_const, nsmul_eq_mul]
      exact div_eq_mul_inv _ _
    have hηQ_fib : ∀ z : Y, η y₂ z = ∑ p ∈ U.filter (fun p ↦ p.1 = z), μQ p := fun z ↦ by
      have hsub : Q.filter (fun p ↦ p.1 = z) ⊆ U.filter (fun p ↦ p.1 = z) :=
        Finset.filter_subset_filter _ Finset.subset_union_right
      have hsumQ : ∑ p ∈ Q.filter (fun p ↦ p.1 = z), μQ p =
          ∑ _p ∈ Q.filter (fun p ↦ p.1 = z), (Q.card : ℝ)⁻¹ :=
        Finset.sum_congr rfl fun p hp ↦ by
          have hpQ : p ∈ Q := (Finset.mem_filter.mp hp).1
          simp only [μQ, hpQ, ↓reduceIte]
      rw [← Finset.sum_subset hsub fun p hpU hpQ ↦ by
        have hnotQ : p ∉ Q := fun h ↦ hpQ (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp hpU).2⟩)
        simp only [μQ, hnotQ, ↓reduceIte], hsumQ, Finset.sum_const, nsmul_eq_mul]
      exact div_eq_mul_inv _ _
    have hP_diff : P \ I = P \ Q := by ext p; simp [I]
    have hQ_diff : Q \ I = Q \ P := by ext p; simp [I, and_comm]
    have hsymm_add : ((P \ Q).card : ℝ) + ((Q \ P).card : ℝ) = ((P ∆ Q).card : ℝ) := by
      rw [Finset.symmDiff_def]
      exact_mod_cast (Finset.card_union_of_disjoint disjoint_sdiff_sdiff).symm
    calc
      ∑ z ∈ Z, ‖((ofRealFun 2 (fun z ↦ √(η y₁ z)) (hψ_mem y₁) -
          ofRealFun 2 (fun z ↦ √(η y₂ z)) (hψ_mem y₂) : lp (fun _ : Y ↦ ℂ) 2) : Y → ℂ) z‖ ^
            (2 : ℝ)
          ≤ ∑ z ∈ Z, |η y₁ z - η y₂ z| := Finset.sum_le_sum fun z _ ↦ by
            simp only [lp.coeFn_sub, Pi.sub_apply, ofRealFun_apply, ← Complex.ofReal_sub,
              Complex.norm_real, Real.norm_eq_abs, Real.rpow_two, sq_abs]
            exact sq_sqrt_sub_sqrt_le_abs_sub (hη_nonneg y₁ z) (hη_nonneg y₂ z)
      _ ≤ ∑ z ∈ Z, ∑ p ∈ U.filter (fun p ↦ p.1 = z), |μP p - μQ p| :=
        Finset.sum_le_sum fun z _ ↦ by
          rw [hηP_fib z, hηQ_fib z, ← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ p ∈ U, |μP p - μQ p| :=
        Finset.sum_fiberwise_of_maps_to (fun p hp ↦ Finset.mem_image_of_mem Prod.fst hp) _
      _ ≤ (∑ p ∈ U, |μP p - μI p|) + ∑ p ∈ U, |μQ p - μI p| := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun p _ ↦ by
          simpa [abs_sub_comm (μI p) (μQ p)] using abs_sub_le (μP p) (μI p) (μQ p)
      _ ≤ 2 * (((P \ I).card : ℝ) / (I.card : ℝ)) + 2 * (((Q \ I).card : ℝ) / (I.card : ℝ)) :=
        add_le_add
          (sum_abs_unif_sub_inter_le Finset.inter_subset_left Finset.subset_union_left hI_ne)
          (sum_abs_unif_sub_inter_le Finset.inter_subset_right Finset.subset_union_right hI_ne)
      _ = 2 * (((P ∆ Q).card : ℝ) / (I.card : ℝ)) := by
        rw [hP_diff, hQ_diff, ← mul_add, ← add_div, hsymm_add]
      _ ≤ ε ^ 2 := by linarith
  · rw [support_ofRealFun, Function.mem_support] at hz
    by_contra hnotB
    have hnot_img : z ∉ (FA y).image Prod.fst := fun himg ↦ by
      rcases Finset.mem_image.mp himg with ⟨p, hp, rfl⟩
      exact hnotB (hAsupp y ((hAfin_ne y).1.mem_toFinset.mp hp)).1
    exact hz (by simp [hη_zero y z hnot_img])

private noncomputable def finCode {G : Type*} (hFin : Finite G) (S : Set G)
    (y : WithWordDist S) : ℕ :=
  have : Finite (WithWordDist S) :=
    Finite.of_injective WithWordDist.toGroup fun _ _ h ↦ WithWordDist.ext h
  (Finite.equivFin (WithWordDist S) y).val

private lemma finCode_injective {G : Type*} (hFin : Finite G) (S : Set G) :
    Function.Injective (finCode hFin S) := by
  intro y₁ y₂ h
  dsimp only [finCode] at h
  have : Finite (WithWordDist S) :=
    Finite.of_injective WithWordDist.toGroup fun _ _ h' ↦ WithWordDist.ext h'
  exact (Finite.equivFin (WithWordDist S)).injective (Fin.ext h)

private noncomputable def cduPairEncode {G : ℕ → Type*} [∀ n, Group (G n)]
    (hFin : ∀ n, Finite (G n)) {S : ∀ n, Set (G n)} {X : Type*}
    (e : (Σ n : ℕ, WithWordDist (S n)) ≃ X) (n : ℕ) (pk : X × ℕ) :
    WithWordDist (S n) × ℕ :=
  match e.symm pk.1 with
  | ⟨m, y⟩ =>
    if h : m = n then
      (h ▸ y, Nat.pair n (Nat.pair 0 pk.2))
    else
      (.ofGroup 1, Nat.pair m (Nat.pair (finCode (hFin m) (S m) y) pk.2))

private lemma cduPairEncode_of_eq {G : ℕ → Type*} [∀ n, Group (G n)]
    (hFin : ∀ n, Finite (G n)) {S : ∀ n, Set (G n)} {X : Type*}
    (e : (Σ n : ℕ, WithWordDist (S n)) ≃ X) {n : ℕ} {z : X} {y : WithWordDist (S n)}
    (h : e.symm z = ⟨n, y⟩) (k : ℕ) :
    cduPairEncode hFin e n (z, k) = (y, Nat.pair n (Nat.pair 0 k)) := by
  dsimp only [cduPairEncode]
  rw [h]
  simp

private lemma cduPairEncode_of_ne {G : ℕ → Type*} [∀ n, Group (G n)]
    (hFin : ∀ n, Finite (G n)) {S : ∀ n, Set (G n)} {X : Type*}
    (e : (Σ n : ℕ, WithWordDist (S n)) ≃ X) {n m : ℕ} (hmn : m ≠ n) {z : X}
    {y : WithWordDist (S m)} (h : e.symm z = ⟨m, y⟩) (k : ℕ) :
    cduPairEncode hFin e n (z, k) =
      (.ofGroup 1, Nat.pair m (Nat.pair (finCode (hFin m) (S m) y) k)) := by
  dsimp only [cduPairEncode]
  rw [h]
  simp [hmn]

private lemma cduPairEncode_injective {G : ℕ → Type*} [∀ n, Group (G n)]
    (hFin : ∀ n, Finite (G n)) {S : ∀ n, Set (G n)} {X : Type*}
    (e : (Σ n : ℕ, WithWordDist (S n)) ≃ X) (n : ℕ) :
    Function.Injective (cduPairEncode hFin e n) := by
  rintro ⟨z₁, k₁⟩ ⟨z₂, k₂⟩ heq
  rcases hp₁ : e.symm z₁ with ⟨m₁, y₁⟩
  rcases hp₂ : e.symm z₂ with ⟨m₂, y₂⟩
  by_cases h₁ : m₁ = n <;> by_cases h₂ : m₂ = n
  · rcases h₁ with rfl; rcases h₂ with rfl
    rw [cduPairEncode_of_eq hFin e hp₁, cduPairEncode_of_eq hFin e hp₂] at heq
    simp only [Prod.mk.injEq, Nat.pair_eq_pair] at heq
    rcases heq with ⟨rfl, _, _, rfl⟩
    exact Prod.ext (e.symm.injective (hp₁.trans hp₂.symm)) rfl
  · rcases h₁ with rfl
    rw [cduPairEncode_of_eq hFin e hp₁, cduPairEncode_of_ne hFin e h₂ hp₂] at heq
    simp only [Prod.mk.injEq, Nat.pair_eq_pair] at heq
    exact False.elim (h₂ heq.2.1.symm)
  · rcases h₂ with rfl
    rw [cduPairEncode_of_ne hFin e h₁ hp₁, cduPairEncode_of_eq hFin e hp₂] at heq
    simp only [Prod.mk.injEq, Nat.pair_eq_pair] at heq
    exact False.elim (h₁ heq.2.1)
  · rw [cduPairEncode_of_ne hFin e h₁ hp₁, cduPairEncode_of_ne hFin e h₂ hp₂] at heq
    simp only [Prod.mk.injEq, Nat.pair_eq_pair] at heq
    rcases heq with ⟨_, rfl, hcode, rfl⟩
    have hy : y₁ = y₂ := finCode_injective (hFin m₁) (S m₁) hcode
    subst hy
    exact Prod.ext (e.symm.injective (hp₁.trans hp₂.symm)) rfl

private lemma cduPairEncode_image_subset_closedBall {G : ℕ → Type*} [∀ n, Group (G n)]
    (hFin : ∀ n, Finite (G n)) {S : ∀ n, Set (G n)}
    [∀ n, Fact (Subgroup.closure (S n) = ⊤)] {X : Type*} [MetricSpace X]
    {e : (Σ n : ℕ, WithWordDist (S n)) ≃ X}
    (hX : IsCoarseDisjointUnion (fun n ↦ WithWordDist (S n)) e)
    {D : ℝ} {B : Set (X × ℕ)} {n : ℕ} {x : WithWordDist (S n)}
    (hB : B ⊆ Metric.closedBall (e ⟨n, x⟩) D ×ˢ (Set.univ : Set ℕ)) :
    (cduPairEncode hFin e n) '' B ⊆ Metric.closedBall x D ×ˢ (Set.univ : Set ℕ) := by
  obtain ⟨he_same, he_ne⟩ := isCoarseDisjointUnion_iff.mp hX
  rintro _ ⟨⟨z, k⟩, hzk, rfl⟩
  refine ⟨?_, trivial⟩
  have hz : dist (e ⟨n, x⟩) z ≤ D := by
    rw [dist_comm]
    exact (hB hzk).1
  rcases hp : e.symm z with ⟨m, y⟩
  have hzp : e ⟨m, y⟩ = z := hp ▸ e.apply_symm_apply z
  by_cases h : m = n
  · rcases h with rfl
    rw [cduPairEncode_of_eq hFin e hp, Metric.mem_closedBall, dist_comm, ← he_same m x y, hzp]
    exact hz
  · rw [cduPairEncode_of_ne hFin e h hp, Metric.mem_closedBall]
    have hsep := he_ne (Ne.symm h) x y
    rw [hzp] at hsep
    have hdiam_le : Metric.diam (Set.univ : Set (WithWordDist (S n))) ≤ D := by
      linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m,
        Metric.diam_nonneg (s := (Set.univ : Set (WithWordDist (S m))))]
    have : Finite (G n) := hFin n
    have : Finite (WithWordDist (S n)) :=
      Finite.of_injective WithWordDist.toGroup fun _ _ h' ↦ WithWordDist.ext h'
    rw [dist_comm]
    exact (Metric.dist_le_diam_of_mem Set.finite_univ.isBounded
      (Set.mem_univ x) (Set.mem_univ (.ofGroup 1))).trans hdiam_le

private noncomputable def pushLp2 {α β : Type*} (ι : α → β) (hι : Function.Injective ι)
    (v : lp (fun _ : α ↦ ℂ) 2) : lp (fun _ : β ↦ ℂ) 2 :=
  have h2pos : 0 < (2 : ℝ≥0∞).toReal := by simp
  have hmem : Memℓp (Function.extend ι (v : α → ℂ) (0 : β → ℂ)) 2 :=
    (memℓp_gen_iff h2pos).mpr <|
      (hι.summable_iff
        (f := fun b : β ↦ ‖Function.extend ι (v : α → ℂ) (0 : β → ℂ) b‖ ^ (2 : ℝ≥0∞).toReal)
        fun b hb ↦ by simp [Function.extend_apply' (v : α → ℂ) (0 : β → ℂ) b hb]).mp <| by
        have hcomp : ((fun b : β ↦
              ‖Function.extend ι (v : α → ℂ) (0 : β → ℂ) b‖ ^ (2 : ℝ≥0∞).toReal) ∘ ι) =
              fun a : α ↦ ‖(v : α → ℂ) a‖ ^ (2 : ℝ≥0∞).toReal := by
          ext a; simp [hι.extend_apply]
        rw [hcomp]
        exact (lp.hasSum_norm h2pos v).summable
  toLp (Function.extend ι (v : α → ℂ) (0 : β → ℂ)) hmem

private lemma pushLp2_apply_of_mem_range {α β : Type*} (ι : α → β) (hι : Function.Injective ι)
    (v : lp (fun _ : α ↦ ℂ) 2) (a : α) :
    (pushLp2 ι hι v : β → ℂ) (ι a) = v a :=
  hι.extend_apply (v : α → ℂ) (0 : β → ℂ) a

private lemma pushLp2_apply_of_notMem_range {α β : Type*} (ι : α → β) (hι : Function.Injective ι)
    (v : lp (fun _ : α ↦ ℂ) 2) {b : β} (hb : b ∉ Set.range ι) :
    (pushLp2 ι hι v : β → ℂ) b = 0 :=
  Function.extend_apply' (v : α → ℂ) (0 : β → ℂ) b hb

private lemma norm_pushLp2 {α β : Type*} (ι : α → β) (hι : Function.Injective ι)
    (v : lp (fun _ : α ↦ ℂ) 2) : ‖pushLp2 ι hι v‖ = ‖v‖ := by
  have h2pos : 0 < (2 : ℝ≥0∞).toReal := by simp
  have hsq : ‖pushLp2 ι hι v‖ ^ (2 : ℝ≥0∞).toReal = ‖v‖ ^ (2 : ℝ≥0∞).toReal := by
    rw [lp.norm_rpow_eq_tsum h2pos, lp.norm_rpow_eq_tsum h2pos]
    have hsupp : Function.support
        (fun b : β ↦ ‖(pushLp2 ι hι v : β → ℂ) b‖ ^ (2 : ℝ≥0∞).toReal) ⊆ Set.range ι := by
      intro b hb
      rw [Function.mem_support] at hb
      by_contra hnot
      exact hb (by simp [pushLp2_apply_of_notMem_range ι hι v hnot])
    rw [← hι.tsum_eq
      (f := fun b : β ↦ ‖(pushLp2 ι hι v : β → ℂ) b‖ ^ (2 : ℝ≥0∞).toReal) hsupp]
    exact tsum_congr fun a ↦ by rw [pushLp2_apply_of_mem_range]
  rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.rpow_two] at hsq
  nlinarith [norm_nonneg (pushLp2 ι hι v), norm_nonneg v]

private lemma pushLp2_sub {α β : Type*} (ι : α → β) (hι : Function.Injective ι)
    (u v : lp (fun _ : α ↦ ℂ) 2) :
    pushLp2 ι hι (u - v) = pushLp2 ι hι u - pushLp2 ι hι v := by
  ext b
  by_cases hb : b ∈ Set.range ι
  · rcases hb with ⟨a, rfl⟩
    simp [pushLp2_apply_of_mem_range]
  · simp [pushLp2_apply_of_notMem_range ι hι _ hb]

private lemma mem_lpUnitNonneg_pushLp2 {α β : Type*} (ι : α → β) (hι : Function.Injective ι)
    {v : lp (fun _ : α ↦ ℂ) 2} (hv : v ∈ lpUnitNonneg α 2) :
    pushLp2 ι hι v ∈ lpUnitNonneg β 2 := by
  rw [mem_lpUnitNonneg_iff]
  refine ⟨(norm_pushLp2 ι hι v).trans (norm_eq_one_of_mem_lpUnitNonneg hv), fun b ↦ ?_⟩
  by_cases hb : b ∈ Set.range ι
  · rcases hb with ⟨a, rfl⟩
    rw [pushLp2_apply_of_mem_range]
    exact ⟨re_nonneg_of_mem_lpUnitNonneg hv a, im_eq_zero_of_mem_lpUnitNonneg hv a⟩
  · rw [pushLp2_apply_of_notMem_range ι hι v hb]
    simp

private lemma support_pushLp2 {α β : Type*} (ι : α → β) (hι : Function.Injective ι)
    (v : lp (fun _ : α ↦ ℂ) 2) :
    Function.support (pushLp2 ι hι v : β → ℂ) = ι '' Function.support (v : α → ℂ) := by
  ext b
  simp only [Function.mem_support, Set.mem_image]
  constructor
  · intro hb
    by_cases hrange : b ∈ Set.range ι
    · rcases hrange with ⟨a, rfl⟩
      rw [pushLp2_apply_of_mem_range] at hb
      exact ⟨a, hb, rfl⟩
    · exact absurd (pushLp2_apply_of_notMem_range ι hι v hrange) hb
  · rintro ⟨a, ha, rfl⟩
    rwa [pushLp2_apply_of_mem_range]

private lemma single_mem_lpUnitNonneg {X : Type*} [DecidableEq X] (z₀ : X) :
    lp.single 2 z₀ (1 : ℂ) ∈ lpUnitNonneg X 2 := by
  rw [mem_lpUnitNonneg_iff]
  refine ⟨by simp [lp.norm_single], fun z ↦ ?_⟩
  simp only [lp.coeFn_single, Pi.single_apply]
  split_ifs <;> simp

/-- For a sequence of finite generated groups $\{(G_n, S_n)\}_{n \in \mathbb{N}}$ with uniformly
bounded generating-set cardinalities, a coarse disjoint union $X$ has Yu's Property A if and only
if the family $\{(G_n, S_n)\}_{n \in \mathbb{N}}$ has uniform Property A in the word metrics. -/
theorem IsCoarseDisjointUnion.hasPropertyA_iff_hasUniformPropertyA_of_finite
    {G : ℕ → Type*} [∀ n, Group (G n)] (hFin : ∀ n, Finite (G n))
    {S : ∀ n, Set (G n)} [∀ n, Fact (Subgroup.closure (S n) = ⊤)]
    (hS : ∀ n, (S n).Finite) (hL : ∃ L : ℝ, 0 < L ∧ ∀ n : ℕ, ((S n).ncard : ℝ) ≤ L)
    {X : Type*} [MetricSpace X] {e : (Σ n : ℕ, WithWordDist (S n)) ≃ X}
    (hX : IsCoarseDisjointUnion (fun n ↦ WithWordDist (S n)) e) :
    HasPropertyA X ↔ HasUniformPropertyA (fun n ↦ WithWordDist (S n)) := by
  classical
  have _ := hS
  have hFinW : ∀ n, Finite (WithWordDist (S n)) := fun n ↦
    have : Finite (G n) := hFin n
    Finite.of_injective WithWordDist.toGroup fun _ _ h ↦ WithWordDist.ext h
  obtain ⟨he_same, he_ne⟩ := isCoarseDisjointUnion_iff.mp hX
  constructor
  · intro hPA
    rw [hasUniformPropertyA_iff]
    intro ε hε R hR
    obtain ⟨A, D, hD, hAfin_ne, hAvar, hAsupp⟩ :=
      hasPropertyA_iff.mp hPA (ε ^ 2 / 2) (by positivity) R hR
    have hex : ∀ n : ℕ, ∃ ξn : WithWordDist (S n) → lp (fun _ : WithWordDist (S n) ↦ ℂ) 2,
        (∀ x : WithWordDist (S n), ξn x ∈ lpUnitNonneg (WithWordDist (S n)) 2) ∧
        HasVariation ε R ξn ∧
        ∀ x : WithWordDist (S n),
          Function.support (ξn x : WithWordDist (S n) → ℂ) ⊆ Metric.closedBall x D := fun n ↦ by
      let φ : X × ℕ → WithWordDist (S n) × ℕ := cduPairEncode hFin e n
      have hφ_inj : Function.Injective φ := cduPairEncode_injective hFin e n
      let An : WithWordDist (S n) → Set (WithWordDist (S n) × ℕ) :=
        fun x ↦ φ '' A (e ⟨n, x⟩)
      refine exists_higsonRoe_of_propertyA_sets hε An ?_ ?_ ?_
      · intro x
        exact ⟨(hAfin_ne (e ⟨n, x⟩)).1.image φ, (hAfin_ne (e ⟨n, x⟩)).2.image φ⟩
      · intro x y hxy
        have hdist_e : dist (e ⟨n, x⟩) (e ⟨n, y⟩) ≤ R := by rwa [he_same]
        obtain ⟨hinter_ne, hratio⟩ := hAvar (e ⟨n, x⟩) (e ⟨n, y⟩) hdist_e
        have himg_inter : An x ∩ An y = φ '' (A (e ⟨n, x⟩) ∩ A (e ⟨n, y⟩)) :=
          (Set.image_inter hφ_inj).symm
        have himg_symm : symmDiff (An x) (An y) = φ '' symmDiff (A (e ⟨n, x⟩)) (A (e ⟨n, y⟩)) := by
          rw [Set.symmDiff_def, Set.symmDiff_def, Set.image_union,
            Set.image_sdiff hφ_inj, Set.image_sdiff hφ_inj]
        refine ⟨himg_inter ▸ hinter_ne.image φ, ?_⟩
        rw [himg_symm, himg_inter, Set.ncard_image_of_injective _ hφ_inj,
          Set.ncard_image_of_injective _ hφ_inj]
        exact hratio
      · intro x
        exact cduPairEncode_image_subset_closedBall hFin hX (hAsupp (e ⟨n, x⟩))
    choose ξ hξ using hex
    exact ⟨D, hD, ξ, hξ⟩
  · intro hUPA
    obtain ⟨L, _, hL_le⟩ := hL
    have hBG : @CoarseSpace.IsUniformlyLocallyFinite X (CoarseSpace.ofPseudoMetricSpace X) :=
      have : ∀ n, Finite (G n) := hFin
      hX.hasBoundedGeometry_iff_bdd_ncard.mpr ⟨⌊L⌋₊, fun n ↦ Nat.le_floor (hL_le n)⟩
    rw [hasPropertyA_iff_exists_higsonRoe hBG]
    intro ε hε R hR
    obtain ⟨D₀, hD₀, ξ, hξ⟩ := hasUniformPropertyA_iff.mp hUPA ε hε R hR
    let N₀ : ℕ := ⌊R⌋₊
    let z₀ : X := e ⟨0, .ofGroup 1⟩
    let ι : ∀ n : ℕ, WithWordDist (S n) → X := fun n y ↦ e ⟨n, y⟩
    have hι_inj : ∀ n : ℕ, Function.Injective (ι n) := fun n _ _ h ↦
      eq_of_heq (Sigma.ext_iff.mp (e.injective h)).2
    have hfin_prefix : Finite (Σ k : Fin (N₀ + 1), WithWordDist (S k)) := by
      have : ∀ k : Fin (N₀ + 1), Finite (WithWordDist (S k)) := fun k ↦ hFinW k
      infer_instance
    let _ : Fintype (Σ k : Fin (N₀ + 1), WithWordDist (S k)) := Fintype.ofFinite _
    let D₁ : ℝ := Finset.univ.sup' Finset.univ_nonempty
      (fun q : Σ k : Fin (N₀ + 1), WithWordDist (S k) ↦ dist (e ⟨q.1, q.2⟩) z₀)
    have hD₁_nonneg : 0 ≤ D₁ := by
      have h0 : (0 : ℝ) ≤ dist (e ⟨(0 : Fin (N₀ + 1)), .ofGroup 1⟩) z₀ := dist_nonneg
      exact h0.trans (Finset.le_sup'
        (fun q : Σ k : Fin (N₀ + 1), WithWordDist (S k) ↦ dist (e ⟨q.1, q.2⟩) z₀)
        (Finset.mem_univ ⟨0, .ofGroup 1⟩))
    let D : ℝ := max D₀ (D₁ + 1)
    have hD_pos : 0 < D := lt_of_lt_of_le hD₀ (le_max_left _ _)
    let Ξ : X → lp (fun _ : X ↦ ℂ) 2 := fun z ↦
      let p := e.symm z
      if p.1 ≤ N₀ then lp.single 2 z₀ (1 : ℂ)
      else pushLp2 (ι p.1) (hι_inj p.1) (ξ p.1 p.2)
    refine ⟨Ξ, D, hD_pos, fun z ↦ ?_, hasVariation_iff.mpr fun z w hzw ↦ ?_, fun z y hy ↦ ?_⟩
    · dsimp only [Ξ]
      split_ifs
      · exact single_mem_lpUnitNonneg z₀
      · exact mem_lpUnitNonneg_pushLp2 _ _ ((hξ _).1 _)
    · dsimp only [Ξ]
      rcases hp : e.symm z with ⟨n, x⟩
      rcases hq : e.symm w with ⟨m, y'⟩
      have hzp : e ⟨n, x⟩ = z := hp ▸ e.apply_symm_apply z
      have hwq : e ⟨m, y'⟩ = w := hq ▸ e.apply_symm_apply w
      by_cases hnm : n = m
      · rcases hnm with rfl
        by_cases hpN : n ≤ N₀
        · simp only [hpN, ↓reduceIte, dist_self]
          exact hε.le
        · simp only [hpN, ↓reduceIte]
          have hdist_xy : dist x y' ≤ R := by
            rw [← he_same n x y', hzp, hwq]
            exact hzw
          rw [dist_eq_norm, ← pushLp2_sub, norm_pushLp2, ← dist_eq_norm]
          exact hasVariation_iff.mp (hξ n).2.1 x y' hdist_xy
      · have hsep := he_ne hnm x y'
        rw [hzp, hwq] at hsep
        have hp_le : (n : ℝ) ≤ R := by
          linarith [Nat.cast_nonneg (α := ℝ) m,
            Metric.diam_nonneg (s := (Set.univ : Set (WithWordDist (S n)))),
            Metric.diam_nonneg (s := (Set.univ : Set (WithWordDist (S m))))]
        have hq_le : (m : ℝ) ≤ R := by
          linarith [Nat.cast_nonneg (α := ℝ) n,
            Metric.diam_nonneg (s := (Set.univ : Set (WithWordDist (S n)))),
            Metric.diam_nonneg (s := (Set.univ : Set (WithWordDist (S m))))]
        have hpN : n ≤ N₀ := Nat.le_floor hp_le
        have hqN : m ≤ N₀ := Nat.le_floor hq_le
        simp only [hpN, hqN, ↓reduceIte, dist_self]
        exact hε.le
    · dsimp only [Ξ] at hy
      rcases hp : e.symm z with ⟨n, x⟩
      rw [hp] at hy
      have hzp : e ⟨n, x⟩ = z := hp ▸ e.apply_symm_apply z
      by_cases hpN : n ≤ N₀
      · simp only [hpN, ↓reduceIte, Function.mem_support, lp.coeFn_single, Pi.single_apply, ne_eq,
          ite_eq_right_iff, one_ne_zero, imp_false, Classical.not_not] at hy
        subst hy
        rw [Metric.mem_closedBall, dist_comm, ← hzp]
        have hle_D₁ : dist (e ⟨(⟨n, Nat.lt_succ_of_le hpN⟩ : Fin (N₀ + 1)), x⟩) z₀ ≤ D₁ :=
          Finset.le_sup'
            (fun q : Σ k : Fin (N₀ + 1), WithWordDist (S k) ↦ dist (e ⟨q.1, q.2⟩) z₀)
            (Finset.mem_univ ⟨⟨n, Nat.lt_succ_of_le hpN⟩, x⟩)
        exact hle_D₁.trans ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _))
      · simp only [hpN, ↓reduceIte, support_pushLp2, Set.mem_image] at hy
        rcases hy with ⟨w, hw, rfl⟩
        have hw_ball : dist w x ≤ D₀ := (hξ n).2.2 x hw
        rw [Metric.mem_closedBall, ← hzp]
        change dist (e ⟨n, w⟩) (e ⟨n, x⟩) ≤ D
        rw [he_same]
        exact hw_ball.trans (le_max_left _ _)

/-- For a sequence of finite generated groups $\{(G_n, S_n)\}_{n \in \mathbb{N}}$ with uniformly
bounded generating-set cardinalities $\sharp S_n \le L$ and coarse disjoint union $X$, the
uniform $\ell^1$-bounded Hulanicki–Reiter condition, the uniform associated-operator norm
condition, the uniform support-cardinality condition, uniform amenability of the sequence, and
Yu's Property A for $X$ are all equivalent. -/
theorem coarseDisjointUnion_finite_groups_tfae
    {G : ℕ → Type*} [∀ n, Group (G n)] (hFin : ∀ n, Finite (G n))
    {S : ∀ n, Set (G n)} [∀ n, Fact (Subgroup.closure (S n) = ⊤)]
    (hS : ∀ n, (S n).Finite) (hL : ∃ L : ℝ, 0 < L ∧ ∀ n : ℕ, ((S n).ncard : ℝ) ≤ L)
    {X : Type*} [MetricSpace X] {e : (Σ n : ℕ, WithWordDist (S n)) ≃ X}
    (hX : IsCoarseDisjointUnion (fun n ↦ WithWordDist (S n)) e) :
    [HasUniformL1HulanickiReiter S,
      HasUniformAssociatedOpHulanickiReiter S,
      HasUniformSupportCardHulanickiReiter S,
      IsUniformlyAmenableFamily S,
      HasPropertyA X].TFAE := by
  have hAmen : ∀ n, IsWordMetricAmenable (S n) := fun n ↦
    have : Finite (G n) := hFin n
    isWordMetricAmenable_of_finite (S n)
  have h5 := uniformAmenability_amenable_tfae hS hAmen hL
  have hPA := hX.hasPropertyA_iff_hasUniformPropertyA_of_finite hFin hS hL
  have h45 : IsUniformlyAmenableFamily S ↔ HasUniformPropertyA (fun n ↦ WithWordDist (S n)) :=
    h5.out 4 5
  refine List.tfae_of_forall (b := IsUniformlyAmenableFamily S) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact h5.out 1 4
  · exact h5.out 2 4
  · exact h5.out 3 4
  · exact Iff.rfl
  · exact hPA.trans h45.symm

private lemma cyclic_pow_ofAdd_one (n : ℕ) : ∀ k : ℕ,
    (Multiplicative.ofAdd (1 : ZMod (n + 2))) ^ k =
      Multiplicative.ofAdd ((k : ℕ) : ZMod (n + 2))
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, cyclic_pow_ofAdd_one n k, ← ofAdd_add, Nat.cast_add, Nat.cast_one]

private lemma cyclic_closure_singleton_one (n : ℕ) :
    Subgroup.closure
      ({Multiplicative.ofAdd (1 : ZMod (n + 2))} : Set (Multiplicative (ZMod (n + 2)))) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hmem : Multiplicative.ofAdd (1 : ZMod (n + 2)) ∈
      Subgroup.closure ({Multiplicative.ofAdd (1 : ZMod (n + 2))} :
        Set (Multiplicative (ZMod (n + 2)))) :=
    Subgroup.subset_closure rfl
  have hpow := Subgroup.pow_mem _ hmem (Multiplicative.toAdd g).val
  have heq : (Multiplicative.ofAdd (1 : ZMod (n + 2))) ^ (Multiplicative.toAdd g).val = g := by
    rw [cyclic_pow_ofAdd_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
  rwa [heq] at hpow

private lemma cyclic_nontrivial (n : ℕ) : Nontrivial (Multiplicative (ZMod (n + 2))) := by
  refine ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, fun h ↦ ?_⟩⟩
  have hval := congrArg (ZMod.val ∘ Multiplicative.toAdd) h
  simp only [Function.comp_apply, toAdd_ofAdd, ZMod.val_zero] at hval
  rw [← Nat.cast_one, ZMod.val_natCast_of_lt (by omega)] at hval
  omega

private lemma cyclic_hasUniformSupportCardHulanickiReiter :
    HasUniformSupportCardHulanickiReiter
      (fun n : ℕ ↦
        ({Multiplicative.ofAdd (1 : ZMod (n + 2))} : Set (Multiplicative (ZMod (n + 2))))) := by
  classical
  rw [hasUniformSupportCardHulanickiReiter_iff]
  intro ε hε
  let K : ℕ := ⌈2 / ε ^ 2⌉₊ + 1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hK_bound : 2 * (K : ℝ)⁻¹ ≤ ε ^ 2 := by
    have h1 : 2 / ε ^ 2 ≤ (K : ℝ) := by
      dsimp [K]
      push_cast
      linarith [Nat.le_ceil (2 / ε ^ 2)]
    rw [← div_eq_mul_inv, div_le_iff₀ hK_pos]
    exact (div_le_iff₀' (sq_pos_of_pos hε)).mp h1
  have h2pos : 0 < (2 : ℝ≥0∞).toReal := by simp
  have hex : ∀ n : ℕ, ∃ fn : lp (fun _ : Multiplicative (ZMod (n + 2)) ↦ ℂ) 2,
      fn ∈ lpUnitNonneg (Multiplicative (ZMod (n + 2))) 2 ∧
      (∀ s ∈ ({Multiplicative.ofAdd (1 : ZMod (n + 2))} :
          Set (Multiplicative (ZMod (n + 2)))),
        ‖fn - rightTranslateLp 2 s fn‖ ≤ ε) ∧
      (Function.support (fn : Multiplicative (ZMod (n + 2)) → ℂ)).Finite ∧
      ((Function.support (fn : Multiplicative (ZMod (n + 2)) → ℂ)).ncard : ℝ) ≤ (K : ℝ) := by
    intro n
    let Gn := Multiplicative (ZMod (n + 2))
    let M : ℕ := min K (n + 2)
    have hM_pos_nat : 0 < M := lt_min (Nat.succ_pos _) (by omega)
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos_nat
    have hM_le_K : M ≤ K := min_le_left K (n + 2)
    have hM_le_n : M ≤ n + 2 := min_le_right K (n + 2)
    let ι : Fin M ↪ Gn :=
      { toFun := fun j ↦ Multiplicative.ofAdd ((j.val : ℕ) : ZMod (n + 2))
        inj' := fun j₁ j₂ h ↦ by
          have h1 : ((j₁.val : ℕ) : ZMod (n + 2)) = ((j₂.val : ℕ) : ZMod (n + 2)) :=
            Multiplicative.ofAdd.injective h
          have h2 := congrArg ZMod.val h1
          rw [ZMod.val_natCast_of_lt (j₁.isLt.trans_le hM_le_n),
            ZMod.val_natCast_of_lt (j₂.isLt.trans_le hM_le_n)] at h2
          exact Fin.ext h2 }
    let A : Finset Gn := Finset.univ.map ι
    have hA_card : A.card = M := by simp [A]
    have hmemA : ∀ g : Gn, g ∈ A ↔
        ∃ j : ℕ, j < M ∧ g = Multiplicative.ofAdd (j : ZMod (n + 2)) :=
      fun g ↦ by
        simp only [A, Finset.mem_map, Finset.mem_univ, true_and, ι]
        exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.val, j.isLt, hj.symm⟩,
          fun ⟨j, hj, hgj⟩ ↦ ⟨⟨j, hj⟩, hgj.symm⟩⟩
    let c : ℝ := (√(M : ℝ))⁻¹
    have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hM_pos)
    have hc_sq : c ^ 2 = (M : ℝ)⁻¹ := by
      dsimp [c]; rw [inv_pow, Real.sq_sqrt hM_pos.le]
    let φ : Gn → ℝ := fun g ↦ if g ∈ A then c else 0
    have hφ_mem : Memℓp φ 2 :=
      (memℓp_gen_iff h2pos).mpr
        (summable_of_ne_finset_zero (s := A) fun g hg ↦ by simp [φ, hg])
    let fn : lp (fun _ : Gn ↦ ℂ) 2 := ofRealFun 2 φ hφ_mem
    refine ⟨fn, ?_, ?_, ?_, ?_⟩
    · rw [ofRealFun_mem_lpUnitNonneg_iff]
      refine ⟨?_, fun g ↦ by dsimp [φ]; split_ifs <;> [exact hc_pos.le; exact le_rfl]⟩
      have hsq : ‖toLp φ hφ_mem‖ ^ (2 : ℝ≥0∞).toReal = 1 := by
        rw [lp.norm_rpow_eq_tsum h2pos,
          tsum_eq_sum (s := A) fun g hg ↦ by simp [φ, hg]]
        have hsumA : ∑ g ∈ A, ‖(toLp φ hφ_mem : Gn → ℝ) g‖ ^ (2 : ℝ≥0∞).toReal =
            ∑ _g ∈ A, (M : ℝ)⁻¹ :=
          Finset.sum_congr rfl fun g hg ↦ by
            rw [toLp_apply, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
            simp [φ, hg, hc_sq]
        rw [hsumA, Finset.sum_const, nsmul_eq_mul, hA_card, mul_inv_cancel₀ hM_pos.ne']
      rw [ENNReal.toReal_ofNat, Real.rpow_two] at hsq
      exact (sq_eq_one_iff.mp hsq).resolve_right
        (by linarith [lp.norm_nonneg' (toLp φ hφ_mem)])
    · intro s hs
      rw [Set.mem_singleton_iff] at hs
      subst hs
      refine lp.norm_le_of_tsum_le h2pos hε.le ?_
      have hterm : ∀ g : Gn,
          ‖(fn - rightTranslateLp 2 (Multiplicative.ofAdd (1 : ZMod (n + 2))) fn) g‖ ^
            (2 : ℝ≥0∞).toReal =
          (φ g - φ (g * Multiplicative.ofAdd (1 : ZMod (n + 2)))) ^ 2 := fun g ↦ by
        simp only [fn, lp.coeFn_sub, Pi.sub_apply, ofRealFun_apply, rightTranslateLp_apply,
          ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ENNReal.toReal_ofNat,
          Real.rpow_two, sq_abs]
      rw [tsum_congr hterm, ENNReal.toReal_ofNat, Real.rpow_two]
      set s₀ : Gn := Multiplicative.ofAdd (1 : ZMod (n + 2))
      rcases le_total (n + 2) K with hnK | hKn
      · have hM_eq : M = n + 2 := min_eq_right hnK
        have hallA : ∀ g : Gn, g ∈ A := fun g ↦ by
          rw [hmemA]
          refine ⟨(Multiplicative.toAdd g).val, hM_eq.symm ▸ ZMod.val_lt _, ?_⟩
          rw [ZMod.natCast_zmod_val, ofAdd_toAdd]
        have hzero : (fun g : Gn ↦ (φ g - φ (g * s₀)) ^ 2) = fun _ ↦ 0 := by
          ext g
          simp [φ, hallA g, hallA (g * s₀)]
        rw [hzero, tsum_zero]
        exact sq_nonneg ε
      · have hM_eq : M = K := min_eq_left hKn
        let g₁ : Gn := Multiplicative.ofAdd ((K - 1 : ℕ) : ZMod (n + 2))
        let g₂ : Gn := s₀⁻¹
        let E : Finset Gn := {g₁, g₂}
        have hout : ∀ g : Gn, g ∉ E → (φ g - φ (g * s₀)) ^ 2 = 0 := fun g hgE ↦ by
          simp only [E, Finset.mem_insert, Finset.mem_singleton, not_or] at hgE
          rcases hgE with ⟨hg1, hg2⟩
          have hiff : g ∈ A ↔ g * s₀ ∈ A := by
            rw [hmemA, hmemA, hM_eq]
            constructor
            · rintro ⟨j, hjK, rfl⟩
              have hj_ne : j ≠ K - 1 := fun h ↦ hg1 (by subst h; rfl)
              have hj1 : j + 1 < K := by omega
              refine ⟨j + 1, hj1, ?_⟩
              dsimp [s₀]
              rw [← ofAdd_add, Nat.cast_add, Nat.cast_one]
            · rintro ⟨m, hmK, hm_eq⟩
              have hm_ne : m ≠ 0 := fun h ↦ by
                subst h
                simp only [Nat.cast_zero, ofAdd_zero] at hm_eq
                exact hg2 (eq_inv_of_mul_eq_one_left hm_eq)
              have hm1 : m - 1 < K := by omega
              refine ⟨m - 1, hm1, ?_⟩
              have hm_succ : (m : ZMod (n + 2)) = ((m - 1 : ℕ) : ZMod (n + 2)) + 1 := by
                have hnat : m = (m - 1) + 1 := by omega
                conv_lhs => rw [hnat, Nat.cast_add, Nat.cast_one]
              rw [hm_succ, ofAdd_add] at hm_eq
              exact mul_right_cancel hm_eq
          by_cases hgA : g ∈ A
          · have hgsA : g * s₀ ∈ A := hiff.mp hgA
            simp [φ, hgA, hgsA]
          · have hgsA : g * s₀ ∉ A := fun h ↦ hgA (hiff.mpr h)
            simp [φ, hgA, hgsA]
        rw [tsum_eq_sum (s := E) hout]
        have hpt : ∀ g ∈ E, (φ g - φ (g * s₀)) ^ 2 ≤ (K : ℝ)⁻¹ := fun g _ ↦ by
          have hc_eq : c ^ 2 = (K : ℝ)⁻¹ := by rw [hc_sq, hM_eq]
          have hnn : (0 : ℝ) ≤ (K : ℝ)⁻¹ := inv_nonneg.mpr hK_pos.le
          by_cases h1 : g ∈ A <;> by_cases h2 : g * s₀ ∈ A <;>
            simp [φ, h1, h2, hc_eq, hnn]
        calc
          ∑ g ∈ E, (φ g - φ (g * s₀)) ^ 2
              ≤ ∑ _g ∈ E, (K : ℝ)⁻¹ := Finset.sum_le_sum hpt
          _ = (E.card : ℝ) * (K : ℝ)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 * (K : ℝ)⁻¹ := by
              refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hK_pos.le)
              have hcard_le : E.card ≤ 2 := (Finset.card_insert_le g₁ {g₂}).trans (by simp)
              exact_mod_cast hcard_le
          _ ≤ ε ^ 2 := hK_bound
    · have hsupp : Function.support (fn : Gn → ℂ) = (A : Set Gn) := by
        ext g
        rw [Function.mem_support, Finset.mem_coe]
        by_cases hgA : g ∈ A <;> simp [fn, φ, hgA, hc_pos.ne']
      rw [hsupp]
      exact A.finite_toSet
    · have hsupp : Function.support (fn : Gn → ℂ) = (A : Set Gn) := by
        ext g
        rw [Function.mem_support, Finset.mem_coe]
        by_cases hgA : g ∈ A <;> simp [fn, φ, hgA, hc_pos.ne']
      rw [hsupp, Set.ncard_coe_finset, hA_card]
      exact_mod_cast hM_le_K
  choose f hf using hex
  exact ⟨(K : ℝ), hK_pos, f, hf⟩

/-- Concrete non-degenerate joint-hypothesis witness for `coarseDisjointUnion_finite_groups_tfae`:
the sequence $G_n = \mathbb{Z} / (n + 2)\mathbb{Z}$ with singleton generator
$S_n = \{1 \bmod (n + 2)\}$ consists of finite nontrivial generated groups with uniformly bounded
generating-set cardinalities whose coarse disjoint union has Yu's Property A. -/
theorem exists_nondegenerate_coarseDisjointUnion_witness :
    ∃ (G : ℕ → Type) (_ : ∀ n, Group (G n)) (S : ∀ n, Set (G n))
      (_ : ∀ n, Fact (Subgroup.closure (S n) = ⊤))
      (_ : ∀ n, Finite (WithWordDist (S n))),
      (∀ n, Finite (G n) ∧ Nontrivial (G n)) ∧
      ((∀ n, (S n).Finite) ∧ ∃ L : ℝ, 0 < L ∧ ∀ n : ℕ, ((S n).ncard : ℝ) ≤ L) ∧
      HasPropertyA (CoarseDisjointUnion (fun n ↦ WithWordDist (S n))) := by
  let G : ℕ → Type := fun n ↦ Multiplicative (ZMod (n + 2))
  let S : ∀ n, Set (G n) := fun n ↦ {Multiplicative.ofAdd (1 : ZMod (n + 2))}
  have hGen : ∀ n, Fact (Subgroup.closure (S n) = ⊤) :=
    fun n ↦ ⟨cyclic_closure_singleton_one n⟩
  have hFin : ∀ n, Finite (G n) := fun _ ↦ inferInstance
  have hFinW : ∀ n, Finite (WithWordDist (S n)) := fun n ↦
    Finite.of_injective WithWordDist.toGroup fun _ _ h ↦ WithWordDist.ext h
  have hS : ∀ n, (S n).Finite := fun n ↦ Set.finite_singleton _
  have hL : ∃ L : ℝ, 0 < L ∧ ∀ n : ℕ, ((S n).ncard : ℝ) ≤ L :=
    ⟨1, zero_lt_one, fun n ↦ by simp [S]⟩
  have hX := isCoarseDisjointUnion_coarseDisjointUnion (fun n ↦ WithWordDist (S n))
  have htfae := coarseDisjointUnion_finite_groups_tfae hFin hS hL hX
  have hPA : HasPropertyA (CoarseDisjointUnion (fun n ↦ WithWordDist (S n))) :=
    (htfae.out 3 5).mp cyclic_hasUniformSupportCardHulanickiReiter
  exact ⟨G, inferInstance, S, hGen, hFinW,
    fun n ↦ ⟨hFin n, cyclic_nontrivial n⟩, ⟨hS, hL⟩, hPA⟩

/-- Concrete non-degenerate joint-hypothesis witness for `uniformAmenability_amenable_tfae`:
for `I = ℕ`, $G_n = \mathbb{Z} / (n + 2)\mathbb{Z}$, and $S_n = \{1 \bmod (n + 2)\}$, every
group is finite, nontrivial, generated by $S_n$, and word-metric amenable, and all five
equivalent conditions of `uniformAmenability_amenable_tfae` hold simultaneously. -/
theorem exists_nondegenerate_amenable_tfae_witness :
    ∃ (I : Type) (_ : Infinite I) (G : I → Type) (_ : ∀ i, Group (G i))
      (S : ∀ i, Set (G i)) (_ : ∀ i, Fact (Subgroup.closure (S i) = ⊤)),
      (∀ i, Finite (G i) ∧ Nontrivial (G i)) ∧
      (∀ i, (S i).Finite) ∧
      (∀ i, IsWordMetricAmenable (S i)) ∧
      (∃ L : ℝ, 0 < L ∧ ∀ i : I, ((S i).ncard : ℝ) ≤ L) ∧
      HasUniformL1HulanickiReiter S ∧
      HasUniformAssociatedOpHulanickiReiter S ∧
      HasUniformSupportCardHulanickiReiter S ∧
      IsUniformlyAmenableFamily S ∧
      HasUniformPropertyA (fun i ↦ WithWordDist (S i)) := by
  let G : ℕ → Type := fun n ↦ Multiplicative (ZMod (n + 2))
  let S : ∀ n, Set (G n) := fun n ↦ {Multiplicative.ofAdd (1 : ZMod (n + 2))}
  have hGen : ∀ n, Fact (Subgroup.closure (S n) = ⊤) :=
    fun n ↦ ⟨cyclic_closure_singleton_one n⟩
  have hFin : ∀ n, Finite (G n) := fun _ ↦ inferInstance
  have hS : ∀ n, (S n).Finite := fun _ ↦ Set.finite_singleton _
  have hAmen : ∀ n, IsWordMetricAmenable (S n) := fun n ↦
    have : Finite (G n) := hFin n
    isWordMetricAmenable_of_finite (S n)
  have hL : ∃ L : ℝ, 0 < L ∧ ∀ n : ℕ, ((S n).ncard : ℝ) ≤ L :=
    ⟨1, zero_lt_one, fun n ↦ by simp [S]⟩
  have htfae := uniformAmenability_amenable_tfae hS hAmen hL
  have h3 : HasUniformSupportCardHulanickiReiter S := cyclic_hasUniformSupportCardHulanickiReiter
  have h1 : HasUniformL1HulanickiReiter S := (htfae.out 3 1).mp h3
  have h2 : HasUniformAssociatedOpHulanickiReiter S := (htfae.out 3 2).mp h3
  have h4 : IsUniformlyAmenableFamily S := (htfae.out 3 4).mp h3
  have h5 : HasUniformPropertyA (fun n ↦ WithWordDist (S n)) := (htfae.out 3 5).mp h3
  exact ⟨ℕ, inferInstance, G, inferInstance, S, hGen,
    fun n ↦ ⟨hFin n, cyclic_nontrivial n⟩, hS, hAmen, hL, h1, h2, h3, h4, h5⟩

end CoarseDisjointUnionAmenable

end Papers.arxiv_2208_04755

end
