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

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2208_04755.Defs
public import TauCeti.GroupTheory.Amenable.Foelner

import TauCeti.GroupTheory.Amenable.DiscreteFoelner

/-!
# Associated Kernels, Associated Operators, and Amenable Norm Identities

This module formalizes the analytic equivalences and operator-norm characterizations under
amenability from Section 3 of Jingming Zhu and Jiawen Zhang, *"Characterisations for uniform
amenability"*, `arXiv:2208.04755` (CC0 1.0):

- **Dense finitely supported subspace of $\ell^2(G)$**: `finsuppToLp2` and
  `denseRange_finsuppToLp2`.
- **Word-metric Følner bridge and ball-supported Hulanicki–Reiter / Higson–Roe equivalence**:
  `IsWordMetricAmenable.hasFoelnerSets`, `isWordMetricAmenable_iff_hasFoelnerSets`,
  `exists_ball_hulanickiReiter_iff_higsonRoe_of_hasFoelnerSets`, and
  `exists_ball_hulanickiReiter_iff_higsonRoe` preserving both the variation tolerance
  $\varepsilon$ and the support radius $D$ via left-invariant means.
- **Associated kernels, right convolution, and associated operators**: `associatedKernel`
  ($K_f(x, y) = \langle x \star f, y \star f \rangle_{\ell^2(G)}$), `kernelFormalMul`,
  `lpOneToLpTwo`, right convolution `rightConvOp` with Young's inequality
  `norm_rightConvOp_le`, and the bounded operator `associatedOp` ($T_f = R_f^* R_f$)
  agreeing uniquely with formal matrix multiplication by $K_f$ on $G \to_0 \mathbb{C}$.
- **Operator norm identity on amenable groups and uniform family predicate**:
  `norm_associatedOp_eq_sq_of_hasFoelnerSets` and
  `norm_associatedOp_eq_sq_of_isWordMetricAmenable` proving $\|T_f\| = \|f\|_1^2$ for
  $[0, 1]$-valued $f \in \ell^1(G)$, together with
  `HasUniformAssociatedOpHulanickiReiter`.

## Main declarations

- `finsuppToLp2`, `denseRange_finsuppToLp2`.
- `IsWordMetricAmenable.hasFoelnerSets`, `isWordMetricAmenable_iff_hasFoelnerSets`.
- `exists_ball_hulanickiReiter_iff_higsonRoe_of_hasFoelnerSets`,
  `exists_ball_hulanickiReiter_iff_higsonRoe`.
- `associatedKernel`, `kernelFormalMul`, `lpOneToLpTwo`, `rightConvOp`,
  `norm_rightConvOp_le`.
- `associatedOp`, `associatedOp_finsupp_apply`, `inner_associatedOp_self`,
  `isSelfAdjoint_associatedOp`, `norm_associatedOp_eq_norm_rightConvOp_sq`,
  `norm_associatedOp_le`, `existsUnique_associatedOp`.
- `norm_associatedOp_eq_sq_of_hasFoelnerSets`,
  `norm_associatedOp_eq_sq_of_isWordMetricAmenable`.
- `HasUniformAssociatedOpHulanickiReiter`.

## Source correspondence

Corresponds to `characterisations_for_uniform_amenability_rev.tex`
(`arXiv:2208.04755`, lines 439–545):
-  — `IsWordMetricAmenable.hasFoelnerSets`,
  `isWordMetricAmenable_iff_hasFoelnerSets`.
-  —
  `exists_ball_hulanickiReiter_iff_higsonRoe_of_hasFoelnerSets`,
  `exists_ball_hulanickiReiter_iff_higsonRoe`.
-  — `associatedKernel`, `kernelFormalMul`.
-  — `rightConvOp`, `norm_rightConvOp_le`,
  `associatedOp_finsupp_apply`, `inner_associatedOp_self`,
  `norm_associatedOp_le`, `existsUnique_associatedOp`,
  `norm_associatedOp_eq_sq_of_hasFoelnerSets`,
  `norm_associatedOp_eq_sq_of_isWordMetricAmenable`.
-  — `associatedOp`.
- Condition (2) of  —
  `HasUniformAssociatedOpHulanickiReiter`.

## Formalization Notes

None.
-/

public section

open scoped Finset ENNReal Pointwise symmDiff BoundedContinuousFunction Topology InnerProduct

namespace Papers.arxiv_2208_04755

open Group

/-! ### 0. Canonical embedding of finitely supported functions into $\ell^2(G, \mathbb{C})$ -/

section ToLp2
variable {G : Type*}

/-- Canonical linear embedding of finitely supported functions $G \to_0 \mathbb{C}$ into
$\ell^2(G, \mathbb{C})$. -/
@[expose] noncomputable def finsuppToLp2 : (G →₀ ℂ) →ₗ[ℂ] lp (fun _ : G ↦ ℂ) 2 where
  toFun h := ⟨(h : G → ℂ), (memℓp_zero
    (h.support.finite_toSet.subset fun _ hi ↦ Finsupp.mem_support_iff.mpr hi)).of_exponent_ge
    bot_le⟩
  map_add' f g := by ext x; exact Finsupp.add_apply f g x
  map_smul' c f := by ext x; exact Finsupp.smul_apply c f x

lemma finsuppToLp2_def (h : G →₀ ℂ) :
    finsuppToLp2 h = ⟨(h : G → ℂ), (memℓp_zero
      (h.support.finite_toSet.subset fun _ hi ↦ Finsupp.mem_support_iff.mpr hi)).of_exponent_ge
      bot_le⟩ := rfl

lemma coeFn_finsuppToLp2 (h : G →₀ ℂ) : (finsuppToLp2 h : G → ℂ) = h := rfl

@[simp, grind =] lemma finsuppToLp2_apply (h : G →₀ ℂ) (x : G) :
    (finsuppToLp2 h : G → ℂ) x = h x := rfl

lemma finsuppToLp2_eq_sum_single [DecidableEq G] (h : G →₀ ℂ) :
    finsuppToLp2 h = ∑ γ ∈ h.support, h γ • lp.single 2 γ (1 : ℂ) := by
  ext x
  simp only [finsuppToLp2_apply, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
    lp.coeFn_single, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  by_cases hx : x ∈ h.support
  · simp [hx]
  · simp only [hx, ↓reduceIte]; exact Finsupp.notMem_support_iff.mp hx

/-- Finitely supported functions $G \to_0 \mathbb{C}$ embed with dense range into
$\ell^2(G, \mathbb{C})$. -/
theorem denseRange_finsuppToLp2 :
    DenseRange (finsuppToLp2 : (G →₀ ℂ) → lp (fun _ : G ↦ ℂ) 2) := by
  classical
  rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]; intro α
  refine mem_closure_of_tendsto (lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ⊤) α)
    (Filter.Eventually.of_forall fun s ↦ ⟨∑ i ∈ s, Finsupp.single i (α i), ?_⟩)
  ext x
  simp only [map_sum, finsuppToLp2_apply, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_single,
    Pi.single_apply, Finsupp.single_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hix : i = x
  · subst hix; simp
  · have hxi : x ≠ i := Ne.symm hix
    simp [hix, hxi]

end ToLp2

/-! ### 1. Word-metric Følner bridge and ball-supported Hulanicki–Reiter / Higson–Roe equivalence -/

section WordMetricAmenableBridge

/-- Word-metric Følner amenability of a generated group $(G, S)$ implies `TauCeti.HasFoelnerSets G`
for the counting measure on $G$. -/
theorem IsWordMetricAmenable.hasFoelnerSets {G : Type*} [Group G] {S : Set G}
    [Fact (Subgroup.closure S = ⊤)] (hAmen : IsWordMetricAmenable S) :
    TauCeti.HasFoelnerSets G := by
  classical
  rw [TauCeti.hasFoelnerSets_iff]
  intro K ε hε
  let R : ℝ := (K.sup (wordLength S) : ℕ) + 1
  have hR : 0 < R := by positivity
  obtain ⟨F, hF_fin, hF_ne, hB_fin, hB_le⟩ :=
    isWordMetricAmenable_iff.mp hAmen R hR (ε / 3) (by positivity)
  have hinj_to : Function.Injective (fun x : WithWordDist S ↦ x.toGroup⁻¹) :=
    fun _ _ h ↦ WithWordDist.ext (inv_injective h)
  let E : Finset G := hF_fin.toFinset.image (fun x ↦ x.toGroup⁻¹)
  have hE_ne : E.Nonempty := (hF_fin.toFinset_nonempty.mpr hF_ne).image _
  have hE_mem : ∀ w : G, w ∈ E ↔ WithWordDist.ofGroup (A := S) w⁻¹ ∈ F := fun w ↦ by
    simp only [E, Finset.mem_image, Set.Finite.mem_toFinset]
    refine ⟨fun ⟨x, hxF, hxw⟩ ↦ ?_, fun hw ↦ ⟨.ofGroup w⁻¹, hw, inv_inv w⟩⟩
    have hx : x = .ofGroup w⁻¹ := WithWordDist.ext (inv_injective (hxw.trans (inv_inv w).symm))
    exact hx ▸ hxF
  have hE_card : (#E : ℝ) = (F.ncard : ℝ) := by
    rw [Finset.card_image_of_injective _ hinj_to, Set.ncard_eq_toFinset_card F hF_fin]
  refine ⟨E, hE_ne, fun g hg ↦ ?_⟩
  have hgR : (wordLength S g : ℝ) ≤ R := by
    have hsup : wordLength S g ≤ K.sup (wordLength S) := Finset.le_sup (f := wordLength S) hg
    have hcast : (wordLength S g : ℝ) ≤ (K.sup (wordLength S) : ℕ) := by exact_mod_cast hsup
    dsimp [R]; linarith
  let B : Finset (WithWordDist S) := hB_fin.toFinset
  have hB_card : (#B : ℝ) = ((rBoundary R F).ncard : ℝ) :=
    (congrArg Nat.cast (Set.ncard_eq_toFinset_card _ hB_fin)).symm
  let f₁ : G → WithWordDist S := fun w ↦ .ofGroup w⁻¹
  have hf₁_inj : Function.Injective f₁ :=
    fun _ _ h ↦ inv_injective (congrArg WithWordDist.toGroup h)
  have hi₁ : (g • E \ E).image f₁ ⊆ B := fun x hx ↦ by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hw_smul, hw_notE⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨u, huE, rfl⟩ := Finset.mem_smul_finset.mp hw_smul
    rw [hB_fin.mem_toFinset, mem_rBoundary_iff]
    refine ⟨mt (hE_mem _).mpr hw_notE, ?_⟩
    rw [← mem_rNeighborhood_iff]
    refine mem_rNeighborhood_of_mem_of_dist_le ((hE_mem u).mp huE) ?_
    simpa [f₁, smul_eq_mul, dist_withWordDist, wordDist_def] using hgR
  let f₂ : G → WithWordDist S := fun w ↦ .ofGroup (w⁻¹ * g)
  have hf₂_inj : Function.Injective f₂ :=
    fun _ _ h ↦ inv_injective (mul_right_cancel (congrArg WithWordDist.toGroup h))
  have hi₂ : (E \ g • E).image f₂ ⊆ B := fun x hx ↦ by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hwE, hw_notSmul⟩ := Finset.mem_sdiff.mp hw
    have hgw_notE : g⁻¹ * w ∉ E := fun hmem ↦
      hw_notSmul (Finset.mem_smul_finset.mpr ⟨g⁻¹ * w, hmem, by simp⟩)
    rw [hB_fin.mem_toFinset, mem_rBoundary_iff]
    refine ⟨fun hmem ↦ hgw_notE ((hE_mem (g⁻¹ * w)).mpr (by simpa [f₂, mul_inv_rev] using hmem)),
      ?_⟩
    rw [← mem_rNeighborhood_iff]
    refine mem_rNeighborhood_of_mem_of_dist_le ((hE_mem w).mp hwE) ?_
    simpa [f₂, dist_withWordDist, wordDist_def, mul_assoc] using hgR
  have hcard₁ : #(g • E \ E) ≤ #B := by
    rw [← Finset.card_image_of_injective _ hf₁_inj]
    exact Finset.card_le_card hi₁
  have hcard₂ : #(E \ g • E) ≤ #B := by
    rw [← Finset.card_image_of_injective _ hf₂_inj]
    exact Finset.card_le_card hi₂
  have hsymm : #((g • E) ∆ E) ≤ 2 * #B := by
    rw [symmDiff_def]
    exact (Finset.card_union_le _ _).trans (by omega)
  have hE_pos : (0 : ℝ) < (#E : ℝ) := by exact_mod_cast hE_ne.card_pos
  have hB_bound : (#B : ℝ) ≤ (ε / 3) * (#E : ℝ) := by
    rw [hB_card, hE_card]
    have hF_pos : (0 : ℝ) < (F.ncard : ℝ) := by rwa [← hE_card]
    exact (div_le_iff₀ hF_pos).mp hB_le
  have hsymm_real : (#((g • E) ∆ E) : ℝ) ≤ 2 * (#B : ℝ) := by exact_mod_cast hsymm
  nlinarith

/-- For a finitely generated group $(G, S)$, word-metric Følner amenability is equivalent to
`TauCeti.HasFoelnerSets G`. -/
theorem isWordMetricAmenable_iff_hasFoelnerSets {G : Type*} [Group G] {S : Set G}
    [hgen : Fact (Subgroup.closure S = ⊤)] (hS : S.Finite) :
    IsWordMetricAmenable S ↔ TauCeti.HasFoelnerSets G := by
  refine ⟨IsWordMetricAmenable.hasFoelnerSets, fun hAmen ↦ isWordMetricAmenable_iff.mpr ?_⟩
  classical
  intro R hR ε hε
  have hball_fin : {g : G | wordLength S g ≤ ⌊R⌋₊}.Finite :=
    finite_setOf_wordLength_le hgen.out hS ⌊R⌋₊
  let K : Finset G := hball_fin.toFinset
  obtain ⟨E, hE_ne, hEK⟩ :=
    TauCeti.hasFoelnerSets_iff.mp hAmen K (ε / ((#K : ℝ) + 1)) (by positivity)
  let embF : G → WithWordDist S := fun w ↦ .ofGroup w⁻¹
  have hembF_inj : Function.Injective embF :=
    fun _ _ h ↦ inv_injective (congrArg WithWordDist.toGroup h)
  let Ffin : Finset (WithWordDist S) := E.image embF
  let F : Set (WithWordDist S) := (Ffin : Set (WithWordDist S))
  have hF_fin : F.Finite := Ffin.finite_toSet
  have hF_ne : F.Nonempty := Finset.coe_nonempty.mpr (hE_ne.image _)
  have hF_card : (F.ncard : ℝ) = (#E : ℝ) := by
    rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ hembF_inj]
  let U : Finset (WithWordDist S) := (K.biUnion fun g ↦ (g • E) ∆ E).image embF
  have hsub : rBoundary R F ⊆ (U : Set (WithWordDist S)) := fun x hx ↦ by
    obtain ⟨hx_notF, a, haF, hxa⟩ :=
      (mem_rBoundary_iff_exists_dist_le_of_finite hF_fin hR.le).mp hx
    obtain ⟨u, huE, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp haF)
    have hdist : wordLength S (x.toGroup⁻¹ * u⁻¹) ≤ ⌊R⌋₊ := by
      refine (Nat.le_floor_iff hR.le).mpr ?_
      simpa [embF, dist_withWordDist, wordDist_def] using hxa
    let g : G := x.toGroup⁻¹ * u⁻¹
    have hgK : g ∈ K := hball_fin.mem_toFinset.mpr hdist
    have hgu_mem : g * u ∈ g • E := Finset.mem_smul_finset.mpr ⟨u, huE, rfl⟩
    have hgu_eq : g * u = x.toGroup⁻¹ := by simp [g]
    have hgu_notE : g * u ∉ E := fun hmem ↦ hx_notF <| Finset.mem_coe.mpr <|
      Finset.mem_image.mpr ⟨g * u, hmem, by ext; simp [embF, hgu_eq]⟩
    have hgu_symm : g * u ∈ (g • E) ∆ E :=
      Finset.mem_symmDiff.mpr (Or.inl ⟨hgu_mem, hgu_notE⟩)
    exact Finset.mem_coe.mpr <| Finset.mem_image.mpr
      ⟨g * u, Finset.mem_biUnion.mpr ⟨g, hgK, hgu_symm⟩, by ext; simp [embF, hgu_eq]⟩
  have hB_fin : (rBoundary R F).Finite := U.finite_toSet.subset hsub
  refine ⟨F, hF_fin, hF_ne, hB_fin, ?_⟩
  have hncard_le : ((rBoundary R F).ncard : ℝ) ≤ (#U : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hsub U.finite_toSet
  have hU_le : (#U : ℝ) ≤ ∑ g ∈ K, (#((g • E) ∆ E) : ℝ) := by
    rw [Finset.card_image_of_injective _ hembF_inj]
    exact_mod_cast Finset.card_biUnion_le
  have hsum_le :
      ∑ g ∈ K, (#((g • E) ∆ E) : ℝ) ≤ (#K : ℝ) * ((ε / ((#K : ℝ) + 1)) * (#E : ℝ)) := by
    calc
      ∑ g ∈ K, (#((g • E) ∆ E) : ℝ)
          ≤ ∑ _g ∈ K, (ε / ((#K : ℝ) + 1)) * (#E : ℝ) :=
        Finset.sum_le_sum fun g hg ↦ (hEK g hg).le
      _ = (#K : ℝ) * ((ε / ((#K : ℝ) + 1)) * (#E : ℝ)) := by simp
  have hE_pos : (0 : ℝ) < (#E : ℝ) := by exact_mod_cast hE_ne.card_pos
  rw [hF_card, div_le_iff₀ hE_pos]
  calc
    ((rBoundary R F).ncard : ℝ)
        ≤ (#K : ℝ) * ((ε / ((#K : ℝ) + 1)) * (#E : ℝ)) :=
      (hncard_le.trans hU_le).trans hsum_le
    _ = ((#K : ℝ) / ((#K : ℝ) + 1)) * (ε * (#E : ℝ)) := by ring
    _ ≤ 1 * (ε * (#E : ℝ)) := by
      gcongr
      rw [div_le_one (by positivity)]
      linarith
    _ = ε * (#E : ℝ) := one_mul _

end WordMetricAmenableBridge

section HulanickiReiterHigsonRoe

private lemma mean_mul_le_sqrt_mul_sqrt {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (m : TauCeti.Mean G) (X Y : TauCeti.UCB G) :
    m (X * Y) ≤ Real.sqrt (m (X ^ 2)) * Real.sqrt (m (Y ^ 2)) := by
  have hX0 : 0 ≤ m (X ^ 2) := map_nonneg m (TauCeti.UCB.le_def.mpr fun _ ↦ sq_nonneg _)
  have hY0 : 0 ≤ m (Y ^ 2) := map_nonneg m (TauCeti.UCB.le_def.mpr fun _ ↦ sq_nonneg _)
  set u := Real.sqrt (m (X ^ 2))
  set v := Real.sqrt (m (Y ^ 2))
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hu_sq : u ^ 2 = m (X ^ 2) := Real.sq_sqrt hX0
  have hv_sq : v ^ 2 = m (Y ^ 2) := Real.sq_sqrt hY0
  have hquad : ∀ a b : ℝ, 2 * a * b * m (X * Y) ≤ a ^ 2 * u ^ 2 + b ^ 2 * v ^ 2 := fun a b ↦ by
    have hpos : 0 ≤ (a • X - b • Y) ^ 2 := TauCeti.UCB.le_def.mpr fun _ ↦ sq_nonneg _
    have hexp : (a • X - b • Y) ^ 2 =
        (a ^ 2) • (X ^ 2) - (2 * a * b) • (X * Y) + (b ^ 2) • (Y ^ 2) := by
      simp only [Algebra.smul_def, map_mul, map_pow, map_ofNat]
      ring
    have hm := map_nonneg m hpos
    rw [hexp, map_add, map_sub, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, ← hu_sq, ← hv_sq] at hm
    linarith
  by_cases hu : u = 0
  · rw [hu, zero_mul]
    by_contra! hlt
    have hspec := hquad ((v ^ 2 + 1) / m (X * Y)) 1
    have hcancel : ((v ^ 2 + 1) / m (X * Y)) * m (X * Y) = v ^ 2 + 1 :=
      div_mul_cancel₀ _ hlt.ne'
    rw [hu] at hspec
    nlinarith [sq_nonneg v]
  · by_cases hv : v = 0
    · rw [hv, mul_zero]
      by_contra! hlt
      have hspec := hquad 1 ((u ^ 2 + 1) / m (X * Y))
      have hcancel : ((u ^ 2 + 1) / m (X * Y)) * m (X * Y) = u ^ 2 + 1 :=
        div_mul_cancel₀ _ hlt.ne'
      rw [hv] at hspec
      nlinarith [sq_nonneg u]
    · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
      have hv_pos : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hv)
      have hspec := hquad v u
      have huv_pos : 0 < u * v := mul_pos hu_pos hv_pos
      nlinarith

private lemma exists_higsonRoe_of_ball_hulanickiReiter {G : Type*} [Group G] {S : Set G}
    [hgen : Fact (Subgroup.closure S = ⊤)] {ε D : ℝ} (hε : 0 < ε)
    {f : lp (fun _ : G ↦ ℂ) 2} (hf_unit : f ∈ lpUnitNonneg G 2)
    (hf_var : ∀ s ∈ S, ‖f - rightTranslateLp 2 s f‖ ≤ ε)
    (hf_supp : Function.support (f : G → ℂ) ⊆ {γ : G | wordDist S 1 γ ≤ D}) :
    ∃ ξ : WithWordDist S → lp (fun _ : WithWordDist S ↦ ℂ) 2,
      (∀ x, ξ x ∈ lpUnitNonneg (WithWordDist S) 2) ∧
      HasVariation ε 1 ξ ∧
      ∀ x, Function.support (ξ x : WithWordDist S → ℂ) ⊆ Metric.closedBall x D := by
  let e : WithWordDist S → (G ≃ WithWordDist S) := fun x ↦
    { toFun := fun u ↦ .ofGroup (x.toGroup * u⁻¹), invFun := fun h ↦ h.toGroup⁻¹ * x.toGroup,
      left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by ext; simp }
  refine ⟨fun x ↦ congrEquiv 2 (e x) f,
    fun x ↦ (mem_lpUnitNonneg_congrEquiv_iff (e x)).mpr hf_unit,
    hasVariation_iff.mpr fun x y hxy ↦ ?_, fun x h hh ↦ ?_⟩
  · rw [dist_withWordDist, wordDist_def] at hxy
    have hlen : wordLength S (x.toGroup⁻¹ * y.toGroup) ≤ 1 := by exact_mod_cast hxy
    let g : G := x.toGroup⁻¹ * y.toGroup
    have hg_mem : g ∈ symmUnit S := by
      simpa only [pow_one] using
        mem_symmUnit_pow_of_wordLength_le (hgen.out ▸ Subgroup.mem_top g) hlen
    have hpull : (congrEquiv 2 (e y)).symm (congrEquiv 2 (e x) f) =
        rightTranslateLp 2 g⁻¹ f := by
      ext u; simp only [congrEquiv_symm_apply, congrEquiv_apply, rightTranslateLp_apply]
      exact congrArg f (by simp [e, g, mul_assoc])
    rw [dist_eq_norm, ← (congrEquiv 2 (e y)).symm.norm_map, map_sub,
      LinearIsometryEquiv.symm_apply_apply, hpull, norm_sub_rev, norm_sub_rightTranslateLp_inv]
    rcases mem_symmUnit_iff.mp hg_mem with hgS | hginvS | hg1
    · exact hf_var g hgS
    · rw [← norm_sub_rightTranslateLp_inv]; exact hf_var g⁻¹ hginvS
    · rw [hg1]; simp [hε.le]
  · rw [Function.mem_support, congrEquiv_apply] at hh
    rw [Metric.mem_closedBall, dist_withWordDist, wordDist_def]
    simpa [e, wordDist_def] using hf_supp (Function.mem_support.mpr hh)

private lemma exists_ball_hulanickiReiter_of_higsonRoe {G : Type*} [Group G] {S : Set G}
    [hgen : Fact (Subgroup.closure S = ⊤)] (hS : S.Finite) (hAmen : TauCeti.HasFoelnerSets G)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D)
    {ξ : WithWordDist S → lp (fun _ : WithWordDist S ↦ ℂ) 2}
    (hξ_unit : ∀ x, ξ x ∈ lpUnitNonneg (WithWordDist S) 2)
    (hξ_var : HasVariation ε 1 ξ)
    (hξ_supp : ∀ x, Function.support (ξ x : WithWordDist S → ℂ) ⊆ Metric.closedBall x D) :
    ∃ f : lp (fun _ : G ↦ ℂ) 2,
      f ∈ lpUnitNonneg G 2 ∧
      (∀ s ∈ S, ‖f - rightTranslateLp 2 s f‖ ≤ ε) ∧
      Function.support (f : G → ℂ) ⊆ {γ : G | wordDist S 1 γ ≤ D} := by
  classical
  have h2pos : 0 < (2 : ℝ≥0∞).toReal := by simp
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : TauCeti.Amenable G := TauCeti.amenable_iff_hasFoelnerSets.mpr hAmen
  obtain ⟨m, hm⟩ := TauCeti.Amenable.exists_isLeftInvariant (G := G)
  let rawA : G → G → ℝ := fun u z ↦ ((ξ (.ofGroup z⁻¹)) (.ofGroup (z⁻¹ * u⁻¹))).re
  have hraw_norm : ∀ u z : G, ‖rawA u z‖ ≤ 1 := fun u z ↦ by
    have hIcc := re_mem_Icc_of_mem_lpUnitNonneg (by simp) (hξ_unit (.ofGroup z⁻¹))
      (.ofGroup (z⁻¹ * u⁻¹))
    rw [Real.norm_of_nonneg hIcc.1]; exact hIcc.2
  let A : G → TauCeti.UCB G := fun u ↦ (TauCeti.UCB.discreteAlgEquiv G).symm
    (BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (rawA u) 1 (hraw_norm u))
  have hA_apply : ∀ u z : G, (A u : G →ᵇ ℝ) z = rawA u z := fun u z ↦ by simp [A]
  let B : Set G := {γ : G | wordDist S 1 γ ≤ D}
  have hB_eq : B = {γ : G | wordLength S γ ≤ ⌊D⌋₊} := by
    ext γ; simp [B, wordDist_def, Nat.le_floor_iff hD.le]
  have hB_fin : B.Finite := hB_eq ▸ finite_setOf_wordLength_le hgen.out hS ⌊D⌋₊
  let F : Finset G := hB_fin.toFinset
  have hA_zero : ∀ {u : G}, u ∉ B → A u = 0 := fun {u} hu ↦ by
    ext z; rw [hA_apply]
    have hnot : WithWordDist.ofGroup (A := S) (z⁻¹ * u⁻¹) ∉
        Metric.closedBall (WithWordDist.ofGroup (A := S) z⁻¹) D := by
      rw [Metric.mem_closedBall, dist_withWordDist, wordDist_def]
      simpa [B, wordDist_def, mul_assoc] using hu
    have h0 : (ξ (.ofGroup z⁻¹) : WithWordDist S → ℂ) (.ofGroup (z⁻¹ * u⁻¹)) = 0 :=
      Function.notMem_support.mp fun hmem ↦ hnot (hξ_supp (.ofGroup z⁻¹) hmem)
    change ((ξ (.ofGroup z⁻¹) : WithWordDist S → ℂ) (.ofGroup (z⁻¹ * u⁻¹))).re = 0
    simp [h0]
  let f_real : G → ℝ := fun u ↦ Real.sqrt (m ((A u) ^ 2))
  have hf_zero : ∀ {u : G}, u ∉ B → f_real u = 0 := fun {u} hu ↦ by simp [f_real, hA_zero hu]
  have hf_supp_sub : Function.support f_real ⊆ B := fun u hu ↦ by
    by_contra hnotB; exact hu (hf_zero hnotB)
  have hf_mem : Memℓp f_real 2 :=
    (memℓp_zero (hB_fin.subset hf_supp_sub)).of_exponent_ge bot_le
  have hf_sq : ∀ u : G, (f_real u) ^ 2 = m ((A u) ^ 2) := fun u ↦
    Real.sq_sqrt (map_nonneg m (TauCeti.UCB.le_def.mpr fun _ ↦ sq_nonneg _))
  let ez : G → (G ≃ WithWordDist S) := fun z ↦
    { toFun := fun u ↦ .ofGroup (z⁻¹ * u⁻¹), invFun := fun y ↦ y.toGroup⁻¹ * z⁻¹,
      left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by ext; simp }
  have hpow_apply : ∀ (X : TauCeti.UCB G) (w : G),
      ((X ^ 2 : TauCeti.UCB G) : G →ᵇ ℝ) w = ((X : G →ᵇ ℝ) w) ^ 2 := fun X w ↦ by
    rw [sq, MulMemClass.coe_mul, mul_apply, sq]
  have hsum_A_sq : ∑ u ∈ F, (A u) ^ 2 = 1 := TauCeti.UCB.ext fun z ↦ by
    rw [← TauCeti.UCB.discreteAlgEquiv_apply, map_sum, FunLike.coe_sum, Finset.sum_apply,
      OneMemClass.coe_one, FunLike.coe_one, Pi.one_apply]
    have hcongr : ∑ u ∈ F, (TauCeti.UCB.discreteAlgEquiv G ((A u) ^ 2)) z =
        ∑ u ∈ F, (rawA u z) ^ 2 := Finset.sum_congr rfl fun u _ ↦ by
      rw [TauCeti.UCB.discreteAlgEquiv_apply, hpow_apply, hA_apply]
    rw [hcongr, ← tsum_re_sq_of_mem_lpUnitNonneg (hξ_unit (.ofGroup z⁻¹)),
      ← (ez z).tsum_eq (fun y : WithWordDist S ↦ (((ξ (.ofGroup z⁻¹)) y).re) ^ 2)]
    refine (tsum_eq_sum fun u huF ↦ ?_).symm
    have hz0 : rawA u z = 0 := by
      simpa [hA_apply] using congrArg (fun g : TauCeti.UCB G ↦ (g : G →ᵇ ℝ) z)
        (hA_zero (hB_fin.mem_toFinset.not.mp huF))
    simp [hz0]
  have hsum_f_sq : ∑ u ∈ F, (f_real u) ^ 2 = 1 := by
    simp_rw [hf_sq, ← map_sum, hsum_A_sq, TauCeti.Mean.map_one]
  refine ⟨ofRealFun 2 f_real hf_mem, ofRealFun_mem_lpUnitNonneg_iff.mpr ⟨?_,
    fun _ ↦ Real.sqrt_nonneg _⟩, fun s hs ↦ lp.norm_le_of_tsum_le h2pos hε.le ?_,
    (support_ofRealFun 2 f_real hf_mem).symm ▸ hf_supp_sub⟩
  · have hnorm_sq : ‖toLp f_real hf_mem‖ ^ (2 : ℝ≥0∞).toReal = 1 := by
      rw [lp.norm_rpow_eq_tsum h2pos]
      have hterm : (fun u : G ↦ ‖(toLp f_real hf_mem : G → ℝ) u‖ ^ (2 : ℝ≥0∞).toReal) =
          fun u : G ↦ (f_real u) ^ 2 := by
        ext u; rw [toLp_apply, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
      rw [hterm, tsum_eq_sum (s := F) fun u huF ↦ by
        simp [hf_zero (hB_fin.mem_toFinset.not.mp huF)], hsum_f_sq]
    rw [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm_sq
    exact (sq_eq_one_iff.mp hnorm_sq).resolve_right
      (by linarith [norm_nonneg (toLp f_real hf_mem)])
  · have hterm : (fun u : G ↦
        ‖(ofRealFun 2 f_real hf_mem -
            rightTranslateLp 2 s (ofRealFun 2 f_real hf_mem)) u‖ ^ (2 : ℝ≥0∞).toReal) =
        fun u : G ↦ (f_real u - f_real (u * s)) ^ 2 := by
      ext u; simp [rightTranslateLp_apply, ← Complex.ofReal_sub, sq_abs]
    rw [hterm, ENNReal.toReal_ofNat, Real.rpow_two]
    let Fs : Finset G := F ∪ F.image (· * s⁻¹)
    have h_out_Fs : ∀ {u : G}, u ∉ Fs → u ∉ B ∧ u * s ∉ B := fun {u} huFs ↦ by
      simp only [Fs, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at huFs
      exact ⟨fun huB ↦ huFs.1 (hB_fin.mem_toFinset.mpr huB),
        fun husB ↦ huFs.2 (u * s) (hB_fin.mem_toFinset.mpr husB) (by simp)⟩
    rw [tsum_eq_sum (s := Fs) fun u huFs ↦ by
      obtain ⟨huB, husB⟩ := h_out_Fs huFs; simp [hf_zero huB, hf_zero husB]]
    let Bs : G → TauCeti.UCB G := fun u ↦ TauCeti.UCB.leftTranslation s (A (u * s))
    have hBs_apply : ∀ u z : G, (Bs u : G →ᵇ ℝ) z = ((ξ (.ofGroup (z⁻¹ * s))) (ez z u)).re :=
      fun u z ↦ by
        rw [TauCeti.UCB.leftTranslation_apply, hA_apply]; dsimp [rawA, ez]
        have h1 : WithWordDist.ofGroup (A := S) (s⁻¹ * z)⁻¹ = .ofGroup (z⁻¹ * s) := by ext; simp
        have h2 : WithWordDist.ofGroup (A := S) ((s⁻¹ * z)⁻¹ * (u * s)⁻¹) =
            .ofGroup (z⁻¹ * u⁻¹) := by ext; simp [mul_assoc]
        rw [h1, h2]
    have hBs_sq : ∀ u : G, (Bs u) ^ 2 = TauCeti.UCB.leftTranslation s ((A (u * s)) ^ 2) :=
      fun u ↦ TauCeti.UCB.ext fun z ↦ by
        rw [hpow_apply, TauCeti.UCB.leftTranslation_apply, TauCeti.UCB.leftTranslation_apply,
          hpow_apply]
    have hpointwise : ∀ u : G, (f_real u - f_real (u * s)) ^ 2 ≤ m ((A u - Bs u) ^ 2) := fun u ↦ by
      have hexp : (A u - Bs u) ^ 2 = (A u) ^ 2 - (2 : ℝ) • (A u * Bs u) + (Bs u) ^ 2 := by
        simp only [Algebra.smul_def, map_ofNat]; ring
      have hcs := mean_mul_le_sqrt_mul_sqrt m (A u) (Bs u)
      rw [hBs_sq, hm.apply_leftTranslation] at hcs
      rw [hexp, map_add, map_sub, map_smul, smul_eq_mul, ← hf_sq, hBs_sq, hm.apply_leftTranslation,
        ← hf_sq]
      linarith
    refine (Finset.sum_le_sum fun u _ ↦ hpointwise u).trans
      ((map_sum m _ _).symm.trans_le (m.apply_le_of_forall_le fun z ↦ ?_))
    rw [← TauCeti.UCB.discreteAlgEquiv_apply, map_sum, FunLike.coe_sum, Finset.sum_apply]
    have hcoe : ∑ u ∈ Fs, (TauCeti.UCB.discreteAlgEquiv G ((A u - Bs u) ^ 2)) z =
        ∑ u ∈ Fs, ((A u : G →ᵇ ℝ) z - (Bs u : G →ᵇ ℝ) z) ^ 2 :=
      Finset.sum_congr rfl fun u _ ↦ by
        rw [TauCeti.UCB.discreteAlgEquiv_apply, hpow_apply, AddSubgroupClass.coe_sub, sub_apply]
    rw [hcoe]
    let x₁ : WithWordDist S := .ofGroup z⁻¹
    let x₂ : WithWordDist S := .ofGroup (z⁻¹ * s)
    have hdist_x : dist x₁ x₂ ≤ 1 := by
      simp only [x₁, x₂, dist_withWordDist, wordDist_def, inv_inv, mul_inv_cancel_left]
      exact_mod_cast wordLength_le_one_of_mem hs
    have hnorm_sq_le : ‖ξ x₁ - ξ x₂‖ ^ 2 ≤ ε ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        (by simpa [dist_eq_norm] using hasVariation_iff.mp hξ_var x₁ x₂ hdist_x) 2
    have hterm_z : ∀ u : G, ((A u : G →ᵇ ℝ) z - (Bs u : G →ᵇ ℝ) z) ^ 2 =
        ‖(ξ x₁ - ξ x₂) (ez z u)‖ ^ (2 : ℝ≥0∞).toReal := fun u ↦ by
      rw [hA_apply, hBs_apply]
      have h1 := apply_eq_ofReal_re_of_mem_lpUnitNonneg (hξ_unit x₁) (ez z u)
      have h2 := apply_eq_ofReal_re_of_mem_lpUnitNonneg (hξ_unit x₂) (ez z u)
      have hsub : (ξ x₁ - ξ x₂) (ez z u) =
          ((((ξ x₁) (ez z u)).re - ((ξ x₂) (ez z u)).re : ℝ) : ℂ) :=
        (congrArg₂ Sub.sub h1 h2).trans (Complex.ofReal_sub _ _).symm
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two, sq_abs]
      rfl
    have htsum_eq : ∑ u ∈ Fs, ((A u : G →ᵇ ℝ) z - (Bs u : G →ᵇ ℝ) z) ^ 2 = ‖ξ x₁ - ξ x₂‖ ^ 2 := by
      have hsum_eq : ∑ u ∈ Fs, ((A u : G →ᵇ ℝ) z - (Bs u : G →ᵇ ℝ) z) ^ 2 =
          ∑' u : G, ((A u : G →ᵇ ℝ) z - (Bs u : G →ᵇ ℝ) z) ^ 2 :=
        (tsum_eq_sum fun u huFs ↦ by
          obtain ⟨huB, husB⟩ := h_out_Fs huFs; simp [Bs, hA_zero huB, hA_zero husB]).symm
      rw [hsum_eq]
      simp_rw [hterm_z]
      rw [(ez z).tsum_eq (fun y : WithWordDist S ↦ ‖(ξ x₁ - ξ x₂) y‖ ^ (2 : ℝ≥0∞).toReal),
        ← lp.norm_rpow_eq_tsum h2pos, ENNReal.toReal_ofNat, Real.rpow_two]
    exact htsum_eq.trans_le hnorm_sq_le

/-- Equivalence between the ball-supported $\ell^2$-Hulanicki–Reiter condition and the
$(1, D)$-controlled $\ell^2$-Higson–Roe condition on a finitely generated group $(G, S)$ satisfying
`TauCeti.HasFoelnerSets G`, preserving both the variation bound $\varepsilon > 0$ and the support
radius $D > 0$. -/
theorem exists_ball_hulanickiReiter_iff_higsonRoe_of_hasFoelnerSets {G : Type*} [Group G]
    {S : Set G} [Fact (Subgroup.closure S = ⊤)] (hS : S.Finite) (hAmen : TauCeti.HasFoelnerSets G)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    (∃ f : lp (fun _ : G ↦ ℂ) 2,
      f ∈ lpUnitNonneg G 2 ∧
      (∀ s ∈ S, ‖f - rightTranslateLp 2 s f‖ ≤ ε) ∧
      Function.support (f : G → ℂ) ⊆ {γ : G | wordDist S 1 γ ≤ D}) ↔
    (∃ ξ : WithWordDist S → lp (fun _ : WithWordDist S ↦ ℂ) 2,
      (∀ x, ξ x ∈ lpUnitNonneg (WithWordDist S) 2) ∧
      HasVariation ε 1 ξ ∧
      ∀ x, Function.support (ξ x : WithWordDist S → ℂ) ⊆ Metric.closedBall x D) :=
  ⟨fun ⟨_, hf_u, hf_v, hf_s⟩ ↦ exists_higsonRoe_of_ball_hulanickiReiter hε hf_u hf_v hf_s,
    fun ⟨_, hξ_u, hξ_v, hξ_s⟩ ↦
      exists_ball_hulanickiReiter_of_higsonRoe hS hAmen hε hD hξ_u hξ_v hξ_s⟩

/-- Equivalence between the ball-supported $\ell^2$-Hulanicki–Reiter condition and the
$(1, D)$-controlled $\ell^2$-Higson–Roe condition on a finitely generated amenable group $(G, S)$
(with `IsWordMetricAmenable S`), preserving both the variation bound $\varepsilon > 0$ and the
support radius $D > 0$. -/
theorem exists_ball_hulanickiReiter_iff_higsonRoe {G : Type*} [Group G] {S : Set G}
    [Fact (Subgroup.closure S = ⊤)] (hS : S.Finite) (hAmen : IsWordMetricAmenable S)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    (∃ f : lp (fun _ : G ↦ ℂ) 2,
      f ∈ lpUnitNonneg G 2 ∧
      (∀ s ∈ S, ‖f - rightTranslateLp 2 s f‖ ≤ ε) ∧
      Function.support (f : G → ℂ) ⊆ {γ : G | wordDist S 1 γ ≤ D}) ↔
    (∃ ξ : WithWordDist S → lp (fun _ : WithWordDist S ↦ ℂ) 2,
      (∀ x, ξ x ∈ lpUnitNonneg (WithWordDist S) 2) ∧
      HasVariation ε 1 ξ ∧
      ∀ x, Function.support (ξ x : WithWordDist S → ℂ) ⊆ Metric.closedBall x D) :=
  exists_ball_hulanickiReiter_iff_higsonRoe_of_hasFoelnerSets hS hAmen.hasFoelnerSets hε hD

end HulanickiReiterHigsonRoe

/-! ### 2. Associated kernels, right convolution, and associated operators -/

section FormalMulAndInclusion
variable {G : Type*}

/-- Formal matrix multiplication of a complex $G \times G$ kernel $K$ against a finitely supported
function $h : G \to_0 \mathbb{C}$, given by $(T_K h)(\gamma) = \sum_{\gamma'} K(\gamma, \gamma')
h(\gamma')$. -/
@[expose] noncomputable def kernelFormalMul (K : G → G → ℂ) (h : G →₀ ℂ) (γ : G) : ℂ :=
  h.sum fun γ' c ↦ K γ γ' * c

lemma kernelFormalMul_def (K : G → G → ℂ) (h : G →₀ ℂ) :
    kernelFormalMul K h = fun γ ↦ h.sum fun γ' c ↦ K γ γ' * c := rfl

@[simp, grind =] lemma kernelFormalMul_apply (K : G → G → ℂ) (h : G →₀ ℂ) (γ : G) :
    kernelFormalMul K h γ = h.sum fun γ' c ↦ K γ γ' * c := rfl

/-- Canonical linear inclusion $\ell^1(G, \mathbb{C}) \to \ell^2(G, \mathbb{C})$. -/
@[expose] noncomputable def lpOneToLpTwo : lp (fun _ : G ↦ ℂ) 1 →ₗ[ℂ] lp (fun _ : G ↦ ℂ) 2 :=
  lp.linearMapOfLE ℂ (fun _ : G ↦ ℂ) (by norm_num : (1 : ℝ≥0∞) ≤ 2)

lemma lpOneToLpTwo_def :
    lpOneToLpTwo (G := G) =
      lp.linearMapOfLE ℂ (fun _ : G ↦ ℂ) (by norm_num : (1 : ℝ≥0∞) ≤ 2) := (rfl)

lemma coeFn_lpOneToLpTwo (f : lp (fun _ : G ↦ ℂ) 1) :
    (lpOneToLpTwo f : G → ℂ) = f := (rfl)

@[simp, grind =] lemma lpOneToLpTwo_apply (f : lp (fun _ : G ↦ ℂ) 1) (x : G) :
    (lpOneToLpTwo f : G → ℂ) x = f x := (rfl)

private lemma hasSum_norm_lp_one (f : lp (fun _ : G ↦ ℂ) 1) :
    HasSum (fun u : G ↦ ‖(f : G → ℂ) u‖) ‖f‖ := by
  simpa using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) f

end FormalMulAndInclusion

section AssociatedOperators
variable {G : Type*} [Group G]

/-- The associated kernel $K_f : G \times G \to \mathbb{C}$ of a vector $f \in \ell^2(G,
\mathbb{C})$, defined by $K_f(x, y) = \langle x \star f, y \star f \rangle_{\ell^2(G)}$. -/
@[expose] noncomputable def associatedKernel (f : lp (fun _ : G ↦ ℂ) 2) (x y : G) : ℂ :=
  inner ℂ (leftTranslateLp 2 x f) (leftTranslateLp 2 y f)

lemma associatedKernel_def (f : lp (fun _ : G ↦ ℂ) 2) :
    associatedKernel f = fun x y ↦ inner ℂ (leftTranslateLp 2 x f) (leftTranslateLp 2 y f) := rfl

@[simp, grind =] lemma associatedKernel_apply (f : lp (fun _ : G ↦ ℂ) 2) (x y : G) :
    associatedKernel f x y = inner ℂ (leftTranslateLp 2 x f) (leftTranslateLp 2 y f) := rfl

lemma associatedKernel_conj_symm (f : lp (fun _ : G ↦ ℂ) 2) (x y : G) :
    starRingEnd ℂ (associatedKernel f y x) = associatedKernel f x y :=
  inner_conj_symm (leftTranslateLp 2 x f) (leftTranslateLp 2 y f)

private lemma summable_rightConvTerm (f : lp (fun _ : G ↦ ℂ) 1) (α : lp (fun _ : G ↦ ℂ) 2) :
    Summable (fun u : G ↦ (f : G → ℂ) u • rightTranslateLp 2 u⁻¹ α) := by
  refine Summable.of_norm ?_
  have hnorm : (fun u : G ↦ ‖(f : G → ℂ) u • rightTranslateLp 2 u⁻¹ α‖) =
      fun u : G ↦ ‖(f : G → ℂ) u‖ * ‖α‖ := by
    ext u; rw [norm_smul, LinearIsometryEquiv.norm_map]
  rw [hnorm]
  exact (hasSum_norm_lp_one f).summable.mul_right ‖α‖

private lemma norm_tsum_rightConvTerm_le (f : lp (fun _ : G ↦ ℂ) 1) (α : lp (fun _ : G ↦ ℂ) 2) :
    ‖∑' u : G, (f : G → ℂ) u • rightTranslateLp 2 u⁻¹ α‖ ≤ ‖f‖ * ‖α‖ := by
  have hsum_norm : HasSum (fun u : G ↦ ‖(f : G → ℂ) u • rightTranslateLp 2 u⁻¹ α‖)
      (‖f‖ * ‖α‖) := by
    refine ((hasSum_norm_lp_one f).mul_right ‖α‖).congr_fun fun u ↦ ?_
    rw [norm_smul, LinearIsometryEquiv.norm_map]
  exact (norm_tsum_le_tsum_norm hsum_norm.summable).trans_eq hsum_norm.tsum_eq

/-- Right convolution $\alpha \mapsto \alpha * f$ on $\ell^2(G, \mathbb{C})$ by an integrable
kernel $f \in \ell^1(G, \mathbb{C})$, bundled as a bounded linear operator. -/
noncomputable def rightConvOp (f : lp (fun _ : G ↦ ℂ) 1) :
    lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun α ↦ ∑' u : G, (f : G → ℂ) u • rightTranslateLp 2 u⁻¹ α
      map_add' := fun α β ↦ by
        simp_rw [map_add, smul_add]
        exact (summable_rightConvTerm f α).tsum_add (summable_rightConvTerm f β)
      map_smul' := fun c α ↦ by
        simp only [RingHom.id_apply, map_smul, smul_comm ((f : G → ℂ) _) c]
        exact (summable_rightConvTerm f α).tsum_const_smul c }
    ‖f‖
    (norm_tsum_rightConvTerm_le f)

/-- Young's inequality $\|\alpha * f\|_2 \le \|\alpha\|_2 \|f\|_1$ in operator-norm form
$\|R_f\| \le \|f\|_1$. -/
theorem norm_rightConvOp_le (f : lp (fun _ : G ↦ ℂ) 1) : ‖rightConvOp f‖ ≤ ‖f‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg f) _

/-- Pointwise evaluation of `rightConvOp`: $(R_f \alpha)(z) = \sum_{x \in G} \alpha(x)
f(x^{-1} z)$. -/
@[simp, grind =] theorem rightConvOp_apply (f : lp (fun _ : G ↦ ℂ) 1)
    (α : lp (fun _ : G ↦ ℂ) 2) (z : G) :
    (rightConvOp f α : G → ℂ) z = ∑' x : G, (α : G → ℂ) x * (f : G → ℂ) (x⁻¹ * z) := by
  have heval : (rightConvOp f α : G → ℂ) z =
      lp.evalCLM ℂ (fun _ : G ↦ ℂ) 2 z (∑' u : G, (f : G → ℂ) u • rightTranslateLp 2 u⁻¹ α) :=
    rfl
  rw [heval, (lp.evalCLM ℂ (fun _ : G ↦ ℂ) 2 z).map_tsum (summable_rightConvTerm f α)]
  have hterm : (fun u : G ↦ lp.evalCLM ℂ (fun _ : G ↦ ℂ) 2 z
      ((f : G → ℂ) u • rightTranslateLp 2 u⁻¹ α)) =
      fun u : G ↦ (f : G → ℂ) u * (α : G → ℂ) (z * u⁻¹) := by
    ext u
    change ((f : G → ℂ) u • rightTranslateLp 2 u⁻¹ α : G → ℂ) z = _
    simp [rightTranslateLp_apply]
  rw [hterm]
  let ez : G ≃ G := (Equiv.inv G).trans (Equiv.mulRight z)
  rw [← ez.tsum_eq]
  refine tsum_congr fun x ↦ ?_
  simp [ez, mul_comm]

lemma rightConvOp_single_one [DecidableEq G] (f : lp (fun _ : G ↦ ℂ) 1) (γ : G) :
    rightConvOp f (lp.single 2 γ (1 : ℂ)) = leftTranslateLp 2 γ (lpOneToLpTwo f) := by
  ext z
  rw [rightConvOp_apply, leftTranslateLp_apply, lpOneToLpTwo_apply,
    tsum_eq_single γ fun x hx ↦ by rw [lp.coeFn_single, Pi.single_eq_of_ne hx, zero_mul]]
  simp

/-- The associated bounded linear operator $T_f = R_f^* R_f$ on $\ell^2(G, \mathbb{C})$ attached to
$f \in \ell^1(G, \mathbb{C})$. -/
noncomputable def associatedOp (f : lp (fun _ : G ↦ ℂ) 1) :
    lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2 :=
  (ContinuousLinearMap.adjoint (rightConvOp f)).comp (rightConvOp f)

lemma associatedOp_def (f : lp (fun _ : G ↦ ℂ) 1) :
    associatedOp f = (ContinuousLinearMap.adjoint (rightConvOp f)).comp (rightConvOp f) :=
  (rfl)

/-- On finitely supported functions $h : G \to_0 \mathbb{C}$, `associatedOp f` agrees
pointwise with formal matrix multiplication by `associatedKernel (lpOneToLpTwo f)`. -/
@[simp, grind =] theorem associatedOp_finsupp_apply (f : lp (fun _ : G ↦ ℂ) 1)
    (h : G →₀ ℂ) (γ : G) :
    (associatedOp f (finsuppToLp2 h) : G → ℂ) γ =
      kernelFormalMul (associatedKernel (lpOneToLpTwo f)) h γ := by
  classical
  have hlhs : (associatedOp f (finsuppToLp2 h) : G → ℂ) γ =
      inner ℂ (lp.single 2 γ (1 : ℂ)) (associatedOp f (finsuppToLp2 h)) := by
    rw [lp.inner_single_left]
    simp
  rw [hlhs, associatedOp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, rightConvOp_single_one,
    finsuppToLp2_eq_sum_single, map_sum, inner_sum]
  simp only [map_smul, rightConvOp_single_one, inner_smul_right, kernelFormalMul_apply,
    Finsupp.sum, associatedKernel_apply]
  exact Finset.sum_congr rfl fun γ' _ ↦ mul_comm _ _

/-- Quadratic-form identity $\langle T_f \alpha, \alpha \rangle_{\ell^2(G)} = \|R_f \alpha\|_2^2$
for `associatedOp`. -/
theorem inner_associatedOp_self (f : lp (fun _ : G ↦ ℂ) 1) (α : lp (fun _ : G ↦ ℂ) 2) :
    inner ℂ (associatedOp f α) α = ((‖rightConvOp f α‖ ^ 2 : ℝ) : ℂ) := by
  rw [associatedOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    inner_self_eq_norm_sq_to_K]
  norm_cast

/-- Every associated operator $T_f = R_f^* R_f$ is self-adjoint on $\ell^2(G, \mathbb{C})$. -/
theorem isSelfAdjoint_associatedOp (f : lp (fun _ : G ↦ ℂ) 1) :
    IsSelfAdjoint (associatedOp f) := by
  rw [associatedOp_def, ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]

/-- $C^*$-norm identity $\|T_f\| = \|R_f\|^2$ for `associatedOp`. -/
theorem norm_associatedOp_eq_norm_rightConvOp_sq (f : lp (fun _ : G ↦ ℂ) 1) :
    ‖associatedOp f‖ = ‖rightConvOp f‖ ^ 2 := by
  rw [associatedOp_def, ContinuousLinearMap.norm_adjoint_comp_self, sq]

/-- Upper operator-norm bound $\|T_f\| \le \|f\|_1^2$ for every $f \in \ell^1(G, \mathbb{C})$. -/
theorem norm_associatedOp_le (f : lp (fun _ : G ↦ ℂ) 1) : ‖associatedOp f‖ ≤ ‖f‖ ^ 2 := by
  rw [norm_associatedOp_eq_norm_rightConvOp_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_rightConvOp_le f) 2

/-- `associatedOp f` is the unique bounded linear operator on $\ell^2(G, \mathbb{C})$ whose
restriction to $G \to_0 \mathbb{C}$ agrees with formal multiplication by
`associatedKernel (lpOneToLpTwo f)`. -/
theorem existsUnique_associatedOp (f : lp (fun _ : G ↦ ℂ) 1) :
    ∃! T : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2,
      ∀ (h : G →₀ ℂ) (γ : G),
        (T (finsuppToLp2 h) : G → ℂ) γ =
          kernelFormalMul (associatedKernel (lpOneToLpTwo f)) h γ := by
  refine ⟨associatedOp f, associatedOp_finsupp_apply f, fun T hT ↦ ?_⟩
  have hcomp : (T : lp (fun _ : G ↦ ℂ) 2 → lp (fun _ : G ↦ ℂ) 2) ∘ finsuppToLp2 =
      (associatedOp f : lp (fun _ : G ↦ ℂ) 2 → lp (fun _ : G ↦ ℂ) 2) ∘ finsuppToLp2 := by
    ext h γ
    simp [hT h γ]
  exact DFunLike.coe_injective
    (denseRange_finsuppToLp2.equalizer T.continuous (associatedOp f).continuous hcomp)

end AssociatedOperators

/-! ### 3. Exact operator-norm identity on amenable groups -/

section AmenableNormIdentity

private lemma foelner_lower_bound_associatedOp {G : Type*} [Group G]
    (hAmen : TauCeti.HasFoelnerSets G) (f : lp (fun _ : G ↦ ℂ) 1)
    (hf_re_nonneg : ∀ x : G, 0 ≤ (f x).re)
    (hf_eq_ofReal : ∀ x : G, (f : G → ℂ) x = ((f x).re : ℂ))
    (hhasSum_re : HasSum (fun x : G ↦ (f x).re) ‖f‖)
    {δ : ℝ} (hδ0 : 0 < δ) :
    (1 - δ) * (max (‖f‖ - δ) 0) ^ 2 ≤ ‖associatedOp f‖ := by
  classical
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_nhds.mp hhasSum_re δ hδ0).exists
  let M : Finset G := insert 1 M₀
  have hM_ne : M.Nonempty := Finset.insert_nonempty 1 M₀
  have hM_max : max (‖f‖ - δ) 0 ≤ ∑ y ∈ M, (f y).re := by
    have hdist : |∑ y ∈ M₀, (f y).re - ‖f‖| < δ := by simpa [Real.dist_eq] using hM₀
    have hle₀ : ‖f‖ - δ ≤ ∑ y ∈ M₀, (f y).re := by linarith [(abs_lt.mp hdist).1]
    exact max_le (hle₀.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert 1 M₀)
      fun y _ _ ↦ hf_re_nonneg y)) (Finset.sum_nonneg fun y _ ↦ hf_re_nonneg y)
  have hM_pos : (0 : ℝ) < (#M : ℝ) := by exact_mod_cast hM_ne.card_pos
  obtain ⟨E, hE_ne, hEK⟩ :=
    TauCeti.hasFoelnerSets_iff.mp hAmen (M.image Inv.inv) (δ / (#M : ℝ)) (div_pos hδ0 hM_pos)
  let Egood : Finset G := E.filter fun w ↦ ∀ y ∈ M, y * w ∈ E
  have hdiff_sub : E \ Egood ⊆ M.biUnion fun y ↦ E \ (y⁻¹ • E) := fun w hw ↦ by
    obtain ⟨hwE, hw_not⟩ := Finset.mem_sdiff.mp hw
    simp only [Egood, Finset.mem_filter, hwE, true_and, not_forall] at hw_not
    obtain ⟨y, hyM, hyw_notE⟩ := hw_not
    refine Finset.mem_biUnion.mpr ⟨y, hyM, Finset.mem_sdiff.mpr ⟨hwE, fun hsmul ↦ ?_⟩⟩
    obtain ⟨e, heE, he_eq⟩ := Finset.mem_smul_finset.mp hsmul
    rw [smul_eq_mul] at he_eq
    exact hyw_notE (by rwa [show y * w = e by rw [← he_eq, mul_inv_cancel_left]])
  have hdiff_card : (#(E \ Egood) : ℝ) ≤ δ * (#E : ℝ) := by
    have h1 : (#(E \ Egood) : ℝ) ≤ ∑ y ∈ M, (#(E \ (y⁻¹ • E)) : ℝ) := by
      exact_mod_cast (Finset.card_le_card hdiff_sub).trans Finset.card_biUnion_le
    calc
      (#(E \ Egood) : ℝ) ≤ ∑ y ∈ M, (#(E \ (y⁻¹ • E)) : ℝ) := h1
      _ ≤ ∑ y ∈ M, (#(((y⁻¹ • E) ∆ E)) : ℝ) := Finset.sum_le_sum fun y _ ↦ by
          exact_mod_cast Finset.card_le_card
            fun w hw ↦ Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp hw))
      _ ≤ ∑ _y ∈ M, (δ / (#M : ℝ)) * (#E : ℝ) :=
        Finset.sum_le_sum fun y hyM ↦ (hEK y⁻¹ (Finset.mem_image_of_mem _ hyM)).le
      _ = δ * (#E : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hM_pos.ne']
  have hEgood_card : (1 - δ) * (#E : ℝ) ≤ (#Egood : ℝ) := by
    have hsub_E : Egood ⊆ E := Finset.filter_subset _ E
    have hpart_real : (#(E \ Egood) : ℝ) + (#Egood : ℝ) = (#E : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub_E
    linarith
  let embInv : G ↪ G := ⟨Inv.inv, inv_injective⟩
  let A : Finset G := E.map embInv
  let Agood : Finset G := Egood.map embInv
  have hA_card : (#A : ℝ) = (#E : ℝ) := by simp [A]
  have hA_pos : (0 : ℝ) < (#A : ℝ) := by rw [hA_card]; exact_mod_cast hE_ne.card_pos
  let β : lp (fun _ : G ↦ ℂ) 2 := ∑ u ∈ A, lp.single 2 u (1 : ℂ)
  have hβ_norm_sq : ‖β‖ ^ 2 = (#A : ℝ) := by
    simpa [β, ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.norm_sum_single (by simp : 0 < (2 : ℝ≥0∞).toReal) (fun _ : G ↦ (1 : ℂ)) A
  have hconv_apply : ∀ z : G,
      (rightConvOp f β) z = ((∑ u ∈ A, (f (u⁻¹ * z)).re : ℝ) : ℂ) := fun z ↦ by
    have hsum : rightConvOp f β = ∑ u ∈ A, leftTranslateLp 2 u (lpOneToLpTwo f) := by
      simp only [β, map_sum, rightConvOp_single_one]
    rw [hsum, lp.coeFn_sum, Finset.sum_apply, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by
      rw [leftTranslateLp_apply, lpOneToLpTwo_apply]; exact hf_eq_ofReal _
  have hz_bound : ∀ z ∈ Agood, (max (‖f‖ - δ) 0) ^ 2 ≤ ‖(rightConvOp f β) z‖ ^ 2 := fun z hz ↦ by
    obtain ⟨w, hwEgood, rfl⟩ := Finset.mem_map.mp hz
    have hw_prop : ∀ y ∈ M, y * w ∈ E := (Finset.mem_filter.mp hwEgood).2
    let embZ : G ↪ G := ⟨fun y ↦ w⁻¹ * y⁻¹, fun _ _ h ↦ inv_injective (mul_left_cancel h)⟩
    have hsub_A : M.map embZ ⊆ A := fun u hu ↦ by
      obtain ⟨y, hyM, rfl⟩ := Finset.mem_map.mp hu
      exact Finset.mem_map.mpr ⟨y * w, hw_prop y hyM, by
        change (y * w)⁻¹ = w⁻¹ * y⁻¹; exact mul_inv_rev y w⟩
    have hsum_ge : max (‖f‖ - δ) 0 ≤ ∑ u ∈ A, (f (u⁻¹ * w⁻¹)).re := hM_max.trans <| by
      rw [show ∑ y ∈ M, (f y).re = ∑ u ∈ M.map embZ, (f (u⁻¹ * w⁻¹)).re by
        rw [Finset.sum_map]; refine Finset.sum_congr rfl fun y _ ↦ ?_
        change (f y).re = (f ((w⁻¹ * y⁻¹)⁻¹ * w⁻¹)).re; simp]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_A fun u _ _ ↦ hf_re_nonneg _
    have hnorm_eq : ‖(rightConvOp f β) w⁻¹‖ = ∑ u ∈ A, (f (u⁻¹ * w⁻¹)).re := by
      rw [hconv_apply, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun u _ ↦ hf_re_nonneg _)]
    change (max (‖f‖ - δ) 0) ^ 2 ≤ ‖(rightConvOp f β) w⁻¹‖ ^ 2
    rw [hnorm_eq]; exact pow_le_pow_left₀ (le_max_right _ _) hsum_ge 2
  have hchain : (1 - δ) * (#A : ℝ) * (max (‖f‖ - δ) 0) ^ 2 ≤ ‖associatedOp f‖ * (#A : ℝ) := calc
    (1 - δ) * (#A : ℝ) * (max (‖f‖ - δ) 0) ^ 2
        ≤ (#Agood : ℝ) * (max (‖f‖ - δ) 0) ^ 2 := by
          rw [hA_card, show (#Agood : ℝ) = (#Egood : ℝ) by simp [Agood]]
          exact mul_le_mul_of_nonneg_right hEgood_card (sq_nonneg _)
    _ = ∑ _z ∈ Agood, (max (‖f‖ - δ) 0) ^ 2 := by simp
    _ ≤ ∑ z ∈ Agood, ‖(rightConvOp f β) z‖ ^ 2 := Finset.sum_le_sum hz_bound
    _ ≤ ‖rightConvOp f β‖ ^ 2 := by
          simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
            lp.sum_rpow_le_norm_rpow (by simp : 0 < (2 : ℝ≥0∞).toReal) (rightConvOp f β) Agood
    _ ≤ (‖rightConvOp f‖ * ‖β‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((rightConvOp f).le_opNorm β) 2
    _ = ‖associatedOp f‖ * (#A : ℝ) := by
          rw [mul_pow, ← norm_associatedOp_eq_norm_rightConvOp_sq, hβ_norm_sq]
  exact le_of_mul_le_mul_right (by simpa [mul_assoc, mul_comm, mul_left_comm] using hchain) hA_pos

/-- For any group $G$ satisfying `TauCeti.HasFoelnerSets G` and any $[0, 1]$-valued integrable
function $f \in \ell^1(G, \mathbb{C})$, the operator norm of `associatedOp f` equals
$\|f\|_1^2$. -/
theorem norm_associatedOp_eq_sq_of_hasFoelnerSets {G : Type*} [Group G]
    (hAmen : TauCeti.HasFoelnerSets G) (f : lp (fun _ : G ↦ ℂ) 1)
    (hf : ∀ x : G, (f x).re ∈ Set.Icc (0 : ℝ) 1 ∧ (f x).im = 0) :
    ‖associatedOp f‖ = ‖f‖ ^ 2 := by
  refine le_antisymm (norm_associatedOp_le f) ?_
  have hf_re_nonneg : ∀ x : G, 0 ≤ (f x).re := fun x ↦ (hf x).1.1
  have hf_eq_ofReal : ∀ x : G, (f : G → ℂ) x = ((f x).re : ℂ) := fun x ↦ by
    have h := (Complex.re_add_im (f x)).symm
    rwa [(hf x).2, Complex.ofReal_zero, zero_mul, add_zero] at h
  have hf_norm_apply : ∀ x : G, ‖(f : G → ℂ) x‖ = (f x).re := fun x ↦ by
    nth_rw 1 [hf_eq_ofReal x]
    rw [Complex.norm_real, Real.norm_of_nonneg (hf_re_nonneg x)]
  have hhasSum_re : HasSum (fun x : G ↦ (f x).re) ‖f‖ :=
    (hasSum_norm_lp_one f).congr_fun fun x ↦ (hf_norm_apply x).symm
  let δseq : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1))
  have hδ_tendsto : Filter.Tendsto δseq Filter.atTop (𝓝 0) := by
    rw [show (0 : ℝ) = (1 / 2 : ℝ) * 0 by ring]
    exact tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
  have hfn_tendsto : Filter.Tendsto
      (fun n : ℕ ↦ (1 - δseq n) * (max (‖f‖ - δseq n) 0) ^ 2)
      Filter.atTop (𝓝 (‖f‖ ^ 2)) := by
    have hcont : Continuous (fun t : ℝ ↦ (1 - t) * (max (‖f‖ - t) 0) ^ 2) := by fun_prop
    simpa [Function.comp_def, max_eq_left (norm_nonneg f)] using
      (hcont.tendsto 0).comp hδ_tendsto
  exact le_of_tendsto hfn_tendsto (Filter.Eventually.of_forall fun n ↦
    foelner_lower_bound_associatedOp hAmen f hf_re_nonneg hf_eq_ofReal hhasSum_re
      (by dsimp [δseq]; positivity))

/-- Word-metric Følner corollary: for any generated group $(G, S)$ satisfying
`IsWordMetricAmenable S` and any $[0, 1]$-valued $f \in \ell^1(G, \mathbb{C})$, the operator
norm of `associatedOp f` equals $\|f\|_1^2$. -/
theorem norm_associatedOp_eq_sq_of_isWordMetricAmenable {G : Type*} [Group G] {S : Set G}
    [Fact (Subgroup.closure S = ⊤)] (hAmen : IsWordMetricAmenable S)
    (f : lp (fun _ : G ↦ ℂ) 1)
    (hf : ∀ x : G, (f x).re ∈ Set.Icc (0 : ℝ) 1 ∧ (f x).im = 0) :
    ‖associatedOp f‖ = ‖f‖ ^ 2 :=
  norm_associatedOp_eq_sq_of_hasFoelnerSets hAmen.hasFoelnerSets f hf

end AmenableNormIdentity

/-! ### 4. Uniform associated-operator Hulanicki–Reiter family predicate -/

section FamilyPredicate

/-- Uniform associated-operator Hulanicki–Reiter condition for an indexed family of generated
groups $\{(G_i, S_i)\}_{i \in I}$: for every $\varepsilon > 0$, there exist $M' > 0$ and vectors
$f_i \in \ell^2(G_i)_{1,+} \cap \ell^1(G_i)$ satisfying $\|f_i - s \cdot f_i\|_2 \le \varepsilon$
for all $s \in S_i$ and $\|T_{f_i}\| \le M'$. -/
def HasUniformAssociatedOpHulanickiReiter {I : Type*} {G : I → Type*} [∀ i, Group (G i)]
    (S : ∀ i, Set (G i)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M' : ℝ, 0 < M' ∧
    ∃ f : ∀ i, lp (fun _ : G i ↦ ℂ) 2, ∀ i : I,
      f i ∈ lpUnitNonneg (G i) 2 ∧
      (∀ s ∈ S i, ‖f i - rightTranslateLp 2 s (f i)‖ ≤ ε) ∧
      ∃ h₁ : Memℓp (f i : G i → ℂ) 1,
        ‖associatedOp (toLp (f i : G i → ℂ) h₁)‖ ≤ M'

lemma hasUniformAssociatedOpHulanickiReiter_def {I : Type*} {G : I → Type*} [∀ i, Group (G i)]
    (S : ∀ i, Set (G i)) :
    HasUniformAssociatedOpHulanickiReiter S =
      (∀ ε : ℝ, 0 < ε → ∃ M' : ℝ, 0 < M' ∧
        ∃ f : ∀ i, lp (fun _ : G i ↦ ℂ) 2, ∀ i : I,
          f i ∈ lpUnitNonneg (G i) 2 ∧
          (∀ s ∈ S i, ‖f i - rightTranslateLp 2 s (f i)‖ ≤ ε) ∧
          ∃ h₁ : Memℓp (f i : G i → ℂ) 1,
            ‖associatedOp (toLp (f i : G i → ℂ) h₁)‖ ≤ M') := (rfl)

lemma hasUniformAssociatedOpHulanickiReiter_iff {I : Type*} {G : I → Type*} [∀ i, Group (G i)]
    {S : ∀ i, Set (G i)} :
    HasUniformAssociatedOpHulanickiReiter S ↔
      ∀ ε : ℝ, 0 < ε → ∃ M' : ℝ, 0 < M' ∧
        ∃ f : ∀ i, lp (fun _ : G i ↦ ℂ) 2, ∀ i : I,
          f i ∈ lpUnitNonneg (G i) 2 ∧
          (∀ s ∈ S i, ‖f i - rightTranslateLp 2 s (f i)‖ ≤ ε) ∧
          ∃ h₁ : Memℓp (f i : G i → ℂ) 1,
            ‖associatedOp (toLp (f i : G i → ℂ) h₁)‖ ≤ M' := Iff.rfl

end FamilyPredicate

end Papers.arxiv_2208_04755

end
