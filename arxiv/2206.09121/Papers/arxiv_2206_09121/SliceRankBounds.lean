module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Polishchuk, Chen Wang, "Linear
   subspaces in cubic hypersurfaces", arXiv:2206.09121, https://arxiv.org/abs/2206.09121, DOI:
   https://doi.org/10.1007/s11856-024-2675-0. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Field.Rat
public import Papers.arxiv_2206_09121.LinearIdeals

/-!
# Slice Rank Reductions and Quadratic Upper Bound for `L_f` (Section 3.1 and Theorem A)

This module formalizes Section 3.1 of `arXiv:2206.09121v1` together with Theorem A from Section 1,
establishing the variable-dependence criterion, the irredundant-intersection sum bound
(`[KP, Lemma 3.6]`, proved here over arbitrary fields), the quotient reduction modulo a subspace
of linear forms, and the universal upper bound
`dim_K L_f ≤ r^2 + (r + 1)^2 / 4 + r` for homogeneous cubics `f` of slice rank `r`.

## Main declarations

* `Papers.arxiv_2206_09121.linearSubspaceSpan_le_of_mem_linearSubalgebra`: containment `L_f ≤ V`
  whenever `f ∈ S(V)`.
* `Papers.arxiv_2206_09121.finrank_linearSubspaceSpan_le_of_dependsOnAtMost`: bound
  `dim_K L_f ≤ m` when `DependsOnAtMost m f`.
* `Papers.arxiv_2206_09121.dependsOnAtMost_of_mem_iInf_linearIdeal`: variable-dependence bound
  `dim_K W + dim_K I_2` for cubics in an intersection of linear ideals with trivial intersection.
* `Papers.arxiv_2206_09121.finrank_iSup_le_of_irredundant_iInf_eq_bot`: irredundant sum bound
  `dim_K (∑_i P_i) ≤ (r + 1)^2 / 4 + r`.
* `Papers.arxiv_2206_09121.reducedPoly`: quotient cubic in `S / (Q₀) ≃ K[x_1, ..., x_m]`.
* `Papers.arxiv_2206_09121.theorem_a` and `Papers.arxiv_2206_09121.theorem_a_nat`: universal
  upper bound `dim_K L_f ≤ r^2 + (r + 1)^2 / 4 + r` in `ℚ` and `ℕ`.

## Source correspondence

* Section 1, Theorem A (`main.tex:209`, proof `main.tex:389-413`): `theorem_a`, `theorem_a_nat`,
  and `maxCubicLinearSubspaceDim_le_bound`.
* Section 3.1 (`main.tex:367-385`, `\label{qu-cubic-dec-lem}` and unlabelled remark):
  `linearSubspaceSpan_le_of_mem_linearSubalgebra`,
  `finrank_linearSubspaceSpan_le_of_dependsOnAtMost`, and
  `dependsOnAtMost_of_mem_iInf_linearIdeal`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2206_09121

noncomputable section

/-! ### Basic Properties and Coordinate Invariance of `sliceRank`, `𝒫_f`, and `L_f` -/

private lemma finrank_map_eq_of_injective {K V₁ V₂ : Type*} [DivisionRing K]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    {T : V₁ →ₗ[K] V₂} (hT : Function.Injective T) (P : Submodule K V₁) :
    Module.finrank K ↥(P.map T) = Module.finrank K P := by
  let f : P →ₗ[K] ↥(P.map T) :=
    { toFun := fun x ↦ ⟨T x.1, ⟨x.1, x.2, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (map_add T x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul T c x.1) }
  have hInj : Function.Injective f := fun x y hxy ↦
    Subtype.ext (hT (congrArg Subtype.val hxy))
  have hSurj : Function.Surjective f := fun ⟨_, z, hz, rfl⟩ ↦ ⟨⟨z, hz⟩, rfl⟩
  exact (LinearEquiv.ofBijective f ⟨hInj, hSurj⟩).symm.finrank_eq

lemma sliceRank_le_of_mem_linearIdeal {σ K : Type*} [Field K]
    {f : MvPolynomial σ K} {P : Submodule K ↥(LinearForms σ K)} (hf : f ∈ linearIdeal P) :
    sliceRank f ≤ Module.finrank K P := by
  rw [sliceRank_def]
  exact Nat.sInf_le ⟨P, rfl, hf⟩

lemma mem_linearIdeal_top_of_isHomogeneous {σ K : Type*} [CommRing K]
    {f : MvPolynomial σ K} {d : ℕ} (hf : f.IsHomogeneous d) (hd : 1 ≤ d) :
    f ∈ linearIdeal (⊤ : Submodule K ↥(LinearForms σ K)) := by
  refine linearIdeal_mono (le_top : coordSubspace K Set.univ ≤ ⊤) ?_
  rw [mem_linearIdeal_coordSubspace_iff]
  intro m hm
  have hcm : f.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have hdeg : ∑ i ∈ m.support, m i = d := by
    have h1 := hf hcm
    simpa [Finsupp.weight_apply, Finsupp.sum] using h1
  have hne : m.support.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hdeg
    omega
  obtain ⟨i, hi⟩ := hne
  exact ⟨i, trivial, Finsupp.mem_support_iff.mp hi⟩

/-- For any homogeneous polynomial `f` of positive degree `d ≥ 1`, the set `𝒫_f` of minimal
linear subspaces containing `f` in their generated ideal is nonempty. -/
lemma exists_mem_minimalLinearSubspaces {σ K : Type*} [Field K]
    {f : MvPolynomial σ K} {d : ℕ} (hf : f.IsHomogeneous d) (hd : 1 ≤ d) :
    ∃ P : Submodule K ↥(LinearForms σ K), P ∈ minimalLinearSubspaces f := by
  have htop : f ∈ linearIdeal (⊤ : Submodule K ↥(LinearForms σ K)) :=
    mem_linearIdeal_top_of_isHomogeneous hf hd
  have hne :
      ({r : ℕ | ∃ P : Submodule K ↥(LinearForms σ K),
        Module.finrank K P = r ∧ f ∈ linearIdeal P}).Nonempty :=
    ⟨Module.finrank K ↥(⊤ : Submodule K ↥(LinearForms σ K)), ⊤, rfl, htop⟩
  obtain ⟨P, hP_dim, hP_mem⟩ := Nat.sInf_mem hne
  rw [← sliceRank_def] at hP_dim
  exact ⟨P, mem_minimalLinearSubspaces.mpr ⟨hP_dim, hP_mem⟩⟩

@[simp]
lemma sliceRank_zero {σ K : Type*} [Field K] :
    sliceRank (0 : MvPolynomial σ K) = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  have h := sliceRank_le_of_mem_linearIdeal
    (f := (0 : MvPolynomial σ K)) (P := (⊥ : Submodule K ↥(LinearForms σ K))) (zero_mem _)
  rwa [finrank_bot] at h

lemma sliceRank_eq_zero_iff_of_isHomogeneous {σ K : Type*} [Field K] [Finite σ]
    {f : MvPolynomial σ K} {d : ℕ} (hf : f.IsHomogeneous d) (hd : 1 ≤ d) :
    sliceRank f = 0 ↔ f = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hf0 ↦ hf0 ▸ sliceRank_zero⟩
  obtain ⟨P, hP⟩ := exists_mem_minimalLinearSubspaces hf hd
  rcases mem_minimalLinearSubspaces.mp hP with ⟨hdim, hfP⟩
  rw [h0] at hdim
  have hP_bot : P = ⊥ := Submodule.finrank_eq_zero.mp hdim
  rw [hP_bot, linearIdeal_bot, Ideal.mem_bot] at hfP
  exact hfP

lemma minimalLinearSubspaces_zero {σ K : Type*} [Field K] [Finite σ] :
    minimalLinearSubspaces (0 : MvPolynomial σ K) = {⊥} := by
  ext P
  simp only [mem_minimalLinearSubspaces, sliceRank_zero, zero_mem, and_true, Set.mem_singleton_iff]
  exact Submodule.finrank_eq_zero

@[simp]
lemma linearSubspaceSpan_zero {σ K : Type*} [Field K] [Finite σ] :
    linearSubspaceSpan (0 : MvPolynomial σ K) = ⊥ := by
  rw [linearSubspaceSpan_def, minimalLinearSubspaces_zero]
  simp

lemma eq_of_le_of_mem_minimalLinearSubspaces {σ K : Type*} [Field K] [Finite σ]
    {f : MvPolynomial σ K} {P Q : Submodule K ↥(LinearForms σ K)}
    (hP : P ∈ minimalLinearSubspaces f) (hQP : Q ≤ P) (hfQ : f ∈ linearIdeal Q) :
    Q = P := by
  rcases mem_minimalLinearSubspaces.mp hP with ⟨hdimP, _⟩
  have hle₁ : sliceRank f ≤ Module.finrank K Q := sliceRank_le_of_mem_linearIdeal hfQ
  have hle₂ : Module.finrank K Q ≤ Module.finrank K P := Submodule.finrank_mono hQP
  exact Submodule.eq_of_le_of_finrank_eq hQP (by omega)

lemma sliceRank_liftLinearEquiv {σ τ K : Type*} [Field K] [Finite σ] [Finite τ]
    (e : ↥(LinearForms τ K) ≃ₗ[K] ↥(LinearForms σ K)) (f : MvPolynomial τ K) :
    sliceRank (liftLinearEquiv e f) = sliceRank f := by
  rw [sliceRank_def, sliceRank_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨P, rfl, hfP⟩
    let Q := P.comap e.toLinearMap
    have hmap : Q.map e.toLinearMap = P := Submodule.map_comap_eq_of_surjective e.surjective P
    refine ⟨Q, ?_, ?_⟩
    · rw [← hmap, finrank_map_eq_of_injective e.injective Q]
    · rwa [← mem_linearIdeal_map_liftLinearEquiv_iff e, hmap]
  · rintro ⟨Q, rfl, hfQ⟩
    refine ⟨Q.map e.toLinearMap, finrank_map_eq_of_injective e.injective Q, ?_⟩
    rwa [mem_linearIdeal_map_liftLinearEquiv_iff]

lemma mem_minimalLinearSubspaces_liftLinearEquiv_iff {σ τ K : Type*} [Field K]
    [Finite σ] [Finite τ] (e : ↥(LinearForms τ K) ≃ₗ[K] ↥(LinearForms σ K))
    (f : MvPolynomial τ K) (Q : Submodule K ↥(LinearForms τ K)) :
    Q.map e.toLinearMap ∈ minimalLinearSubspaces (liftLinearEquiv e f) ↔
      Q ∈ minimalLinearSubspaces f := by
  simp only [mem_minimalLinearSubspaces, sliceRank_liftLinearEquiv,
    finrank_map_eq_of_injective e.injective Q, mem_linearIdeal_map_liftLinearEquiv_iff]

lemma linearSubspaceSpan_liftLinearEquiv {σ τ K : Type*} [Field K] [Finite σ] [Finite τ]
    (e : ↥(LinearForms τ K) ≃ₗ[K] ↥(LinearForms σ K)) (f : MvPolynomial τ K) :
    linearSubspaceSpan (liftLinearEquiv e f) = (linearSubspaceSpan f).map e.toLinearMap := by
  rw [linearSubspaceSpan_def, linearSubspaceSpan_def]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun P hP ↦ ?_
    let Q := P.comap e.toLinearMap
    have hmap : Q.map e.toLinearMap = P := Submodule.map_comap_eq_of_surjective e.surjective P
    have hQ : Q ∈ minimalLinearSubspaces f := by
      rw [← mem_minimalLinearSubspaces_liftLinearEquiv_iff e, hmap]
      exact hP
    rw [← hmap]
    exact Submodule.map_mono (le_iSup₂ (f := fun R _ ↦ R) Q hQ)
  · rw [Submodule.map_le_iff_le_comap]
    refine iSup₂_le fun Q hQ ↦ ?_
    rw [← Submodule.map_le_iff_le_comap]
    exact le_iSup₂ (f := fun P _ ↦ P) (Q.map e.toLinearMap)
      ((mem_minimalLinearSubspaces_liftLinearEquiv_iff e f Q).mpr hQ)

lemma finrank_linearSubspaceSpan_liftLinearEquiv {σ τ K : Type*} [Field K] [Finite σ] [Finite τ]
    (e : ↥(LinearForms τ K) ≃ₗ[K] ↥(LinearForms σ K)) (f : MvPolynomial τ K) :
    Module.finrank K (linearSubspaceSpan (liftLinearEquiv e f)) =
      Module.finrank K (linearSubspaceSpan f) := by
  rw [linearSubspaceSpan_liftLinearEquiv, finrank_map_eq_of_injective e.injective]

/-! ### Section 3.1: Variable Dependence and Containment `L_f ≤ V` -/

lemma dependsOnAtMost_mono {σ K : Type*} [Field K] {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    {f : MvPolynomial σ K} (hf : DependsOnAtMost m₁ f) :
    DependsOnAtMost m₂ f := by
  rcases dependsOnAtMost_iff.mp hf with ⟨V, hV, hfV⟩
  exact dependsOnAtMost_iff.mpr ⟨V, hV.trans hm, hfV⟩

lemma le_of_mem_minimalLinearSubspaces_of_mem_linearSubalgebra {σ K : Type*} [Field K] [Finite σ]
    {f : MvPolynomial σ K} {P V : Submodule K ↥(LinearForms σ K)}
    (hP : P ∈ minimalLinearSubspaces f) (hfV : f ∈ linearSubalgebra V) :
    P ≤ V := by
  have hfPV : f ∈ linearIdeal (P ⊓ V) :=
    mem_linearIdeal_inf_of_mem_linearSubalgebra (mem_minimalLinearSubspaces.mp hP).2 hfV
  have hEq : P ⊓ V = P := eq_of_le_of_mem_minimalLinearSubspaces hP inf_le_left hfPV
  exact inf_eq_left.mp hEq

/-- If `f ∈ S(V)` for a subspace `V` of homogeneous linear forms, then every `P ∈ 𝒫_f` is
contained in `V`, hence `L_f ≤ V`. -/
theorem linearSubspaceSpan_le_of_mem_linearSubalgebra {σ K : Type*} [Field K] [Finite σ]
    {f : MvPolynomial σ K} {V : Submodule K ↥(LinearForms σ K)}
    (hfV : f ∈ linearSubalgebra V) :
    linearSubspaceSpan f ≤ V := by
  rw [linearSubspaceSpan_def]
  exact iSup₂_le fun P hP ↦ le_of_mem_minimalLinearSubspaces_of_mem_linearSubalgebra hP hfV

/-- If `f` depends on at most `m` variables, then `dim_K L_f ≤ m`. -/
theorem finrank_linearSubspaceSpan_le_of_dependsOnAtMost {σ K : Type*} [Field K] [Finite σ]
    {m : ℕ} {f : MvPolynomial σ K} (hf : DependsOnAtMost m f) :
    Module.finrank K (linearSubspaceSpan f) ≤ m := by
  rcases dependsOnAtMost_iff.mp hf with ⟨V, hV_dim, hfV⟩
  exact (Submodule.finrank_mono (linearSubspaceSpan_le_of_mem_linearSubalgebra hfV)).trans hV_dim

/-- If `f` is a homogeneous cubic in `I = ⨅ i, (P_i)` where `⨅ i, P_i = ⊥` (`[Nonempty ι]`), and
`W = ⨆ i, P_i`, then `f` depends on at most `dim_K W + dim_K I_2` variables. -/
theorem dependsOnAtMost_of_mem_iInf_linearIdeal {ι σ K : Type*} [Field K] [Finite σ] [Nonempty ι]
    (P : ι → Submodule K ↥(LinearForms σ K)) (hP_inf : ⨅ i, P i = ⊥)
    {f : MvPolynomial σ K} (hf3 : f.IsHomogeneous 3)
    (hfI : f ∈ ⨅ i, linearIdeal (P i)) :
    DependsOnAtMost
      (Module.finrank K ↥(⨆ i, P i) +
        Module.finrank K (homogeneousPart (⨅ i, linearIdeal (P i)) 2)) f := by
  let W : Submodule K ↥(LinearForms σ K) := ⨆ i, P i
  let I : Ideal (MvPolynomial σ K) := ⨅ i, linearIdeal (P i)
  let N : ℕ := Module.finrank K (homogeneousPart I 2)
  let bQ := Module.finBasis K (homogeneousPart I 2)
  obtain ⟨f₀, hf₀_W, _, hf_sub⟩ := exists_cubic_decomp_of_mem_iInf_linearIdeal P hP_inf hfI hf3
  have hex_lin : ∃ ℓ : Fin N → ↥(LinearForms σ K),
      f - f₀ = ∑ j : Fin N, (ℓ j : MvPolynomial σ K) * (bQ j : MvPolynomial σ K) := by
    refine Submodule.mul_induction_on hf_sub ?_ ?_
    · intro u hu v hv
      change v ∈ homogeneousPart I 2 at hv
      let vSub : ↥(homogeneousPart I 2) := ⟨v, hv⟩
      refine ⟨fun j ↦ (bQ.repr vSub j) • ⟨u, hu⟩, ?_⟩
      have hv_eq : v = ∑ j : Fin N, (bQ.repr vSub j) • (bQ j : MvPolynomial σ K) := by
        have h1 := congrArg Subtype.val (bQ.sum_repr vSub).symm
        rwa [Submodule.coe_sum] at h1
      calc
        u * v = u * ∑ j : Fin N, (bQ.repr vSub j) • (bQ j : MvPolynomial σ K) := by rw [hv_eq]
        _ = ∑ j : Fin N, (((bQ.repr vSub j) • (⟨u, hu⟩ : ↥(LinearForms σ K)) :
              ↥(LinearForms σ K)) : MvPolynomial σ K) * (bQ j : MvPolynomial σ K) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [SetLike.val_smul, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
          ring
    · rintro g₁ g₂ ⟨ℓ₁, h₁⟩ ⟨ℓ₂, h₂⟩
      refine ⟨fun j ↦ ℓ₁ j + ℓ₂ j, ?_⟩
      rw [h₁, h₂, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Submodule.coe_add, add_mul]
  obtain ⟨ℓ, hℓ_eq⟩ := hex_lin
  let V : Submodule K ↥(LinearForms σ K) := W ⊔ Submodule.span K (Set.range ℓ)
  refine dependsOnAtMost_iff.mpr ⟨V, ?_, ?_⟩
  · classical
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span K (Set.range ℓ))
    have hspan_le : Module.finrank K ↥(Submodule.span K (Set.range ℓ)) ≤ N := by
      calc
        Module.finrank K ↥(Submodule.span K (Set.range ℓ)) ≤ (Set.range ℓ).toFinset.card :=
          finrank_span_le_card _
        _ ≤ Fintype.card (Fin N) := by rw [Set.toFinset_range]; exact Finset.card_image_le
        _ = N := Fintype.card_fin N
    dsimp only [V, W, N, I] at *
    omega
  · have hf_eq : f = f₀ + (f - f₀) := by abel
    rw [hf_eq, hℓ_eq]
    refine add_mem (linearSubalgebra_mono le_sup_left hf₀_W) (sum_mem fun j _ ↦ ?_)
    refine mul_mem ?_ ?_
    · exact mem_linearSubalgebra_of_mem (Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩))
    · exact linearSubalgebra_mono le_sup_left
        (homogeneousPart_two_le_linearSubalgebra_of_iInf_eq_bot P hP_inf (bQ j).2)

/-! ### Irredundant Intersection Sum Bound (`[KP, Lemma 3.6]`) -/

private lemma finrank_iSup_fin_le_sum {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] :
    ∀ (m : ℕ) (G : Fin m → Submodule K V),
      Module.finrank K ↥(⨆ j : Fin m, G j) ≤ ∑ j : Fin m, Module.finrank K (G j)
  | 0, G => by simp
  | m + 1, G => by
    have hsup_eq :
        (⨆ j : Fin (m + 1), G j) = (⨆ j : Fin m, G j.castSucc) ⊔ G (Fin.last m) := by
      refine le_antisymm (iSup_le fun j ↦ ?_)
        (sup_le (iSup_le fun j ↦ le_iSup G j.castSucc) (le_iSup G (Fin.last m)))
      exact Fin.lastCases (le_sup_right)
        (fun i ↦ le_sup_of_le_left (le_iSup (fun j : Fin m ↦ G j.castSucc) i)) j
    rw [hsup_eq, Fin.sum_univ_castSucc]
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq
      (⨆ j : Fin m, G j.castSucc) (G (Fin.last m))
    have hih := finrank_iSup_fin_le_sum m (fun j ↦ G j.castSucc)
    omega

private lemma card_ne_fin {s : ℕ} (i : Fin s) :
    Fintype.card {k : Fin s // k ≠ i} = s - 1 := by
  let e : {k : Fin s // k ≠ i} ≃ ↥((Finset.univ : Finset (Fin s)).erase i) :=
    { toFun := fun k ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ k.1⟩⟩
      invFun := fun k ↦ ⟨k.1, (Finset.mem_erase.mp k.2).1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]

/-- Irredundant-intersection sum bound: if `P_1, ..., P_s` are subspaces of a
finite-dimensional `K`-vector space with `dim_K P_i ≤ r`, `⨅_i P_i = ⊥`, and omitting any single
`P_i` leaves a nonzero intersection, then `dim_K (⨆_i P_i) ≤ (r + 1)^2 / 4 + r`. -/
theorem finrank_iSup_le_of_irredundant_iInf_eq_bot {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {s r : ℕ}
    (P : Fin s → Submodule K V)
    (hr : ∀ i, Module.finrank K (P i) ≤ r)
    (hInf : ⨅ i, P i = ⊥)
    (hirred : ∀ i : Fin s, (⨅ j : {j : Fin s // j ≠ i}, P j.1) ≠ ⊥) :
    Module.finrank K ↥(⨆ i, P i) ≤ (r + 1) ^ 2 / 4 + r := by
  by_cases hr0 : r = 0
  · subst hr0
    have hbot : (⨆ i, P i) = ⊥ :=
      iSup_eq_bot.mpr fun i ↦ Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (hr i))
    rw [hbot, finrank_bot]
    exact Nat.zero_le _
  · by_cases hs0 : s = 0
    · subst hs0; rw [iSup_of_empty, finrank_bot]; exact Nat.zero_le _
    · by_cases hs1 : s = 1
      · subst hs1
        have hEq : (⨆ i : Fin 1, P i) = P 0 :=
          le_antisymm (iSup_le fun i ↦ by fin_cases i; exact le_rfl) (le_iSup P 0)
        rw [hEq]
        exact (hr 0).trans (Nat.le_add_left r _)
      · have hs2 : 2 ≤ s := by omega
        have hex : ∀ i : Fin s, ∃ v ∈ (⨅ j : {j : Fin s // j ≠ i}, P j.1), v ≠ 0 := by
          intro i
          by_contra hall
          push Not at hall
          exact hirred i (eq_bot_iff.mpr fun x hx ↦ by rw [Submodule.mem_bot]; exact hall x hx)
        let v : Fin s → V := fun i ↦ Classical.choose (hex i)
        have hv_mem : ∀ i : Fin s, v i ∈ ⨅ j : {j : Fin s // j ≠ i}, P j.1 :=
          fun i ↦ (Classical.choose_spec (hex i)).1
        have hv_ne : ∀ i : Fin s, v i ≠ 0 := fun i ↦ (Classical.choose_spec (hex i)).2
        have hv_in : ∀ {i k : Fin s}, k ≠ i → v k ∈ P i :=
          fun {i k} hki ↦ (Submodule.mem_iInf _).mp (hv_mem k) ⟨i, hki.symm⟩
        have hv_not : ∀ i : Fin s, v i ∉ P i := by
          intro i hvi
          have hall : v i ∈ ⨅ j : Fin s, P j := (Submodule.mem_iInf _).mpr fun j ↦ by
            by_cases hji : j = i
            · exact hji ▸ hvi
            · exact hv_in (Ne.symm hji)
          rw [hInf, Submodule.mem_bot] at hall
          exact hv_ne i hall
        have hv_indep : LinearIndependent K v := by
          rw [Fintype.linearIndependent_iff]
          intro c hc i
          by_contra hci
          have herase : (∑ k ∈ Finset.univ.erase i, c k • v k) ∈ P i :=
            Submodule.sum_mem _ fun k hk ↦
              Submodule.smul_mem _ _ (hv_in (Finset.mem_erase.mp hk).1)
          have hsplit := Finset.add_sum_erase Finset.univ (fun k ↦ c k • v k) (Finset.mem_univ i)
          rw [hc] at hsplit
          have hci_mem : c i • v i ∈ P i := by
            have hneg : c i • v i = -(∑ k ∈ Finset.univ.erase i, c k • v k) :=
              eq_neg_of_add_eq_zero_left hsplit
            rw [hneg]
            exact neg_mem herase
          have hvi : v i ∈ P i := by
            simpa [inv_smul_smul₀ hci] using Submodule.smul_mem (P i) (c i)⁻¹ hci_mem
          exact hv_not i hvi
        let i₀ : Fin s := ⟨0, by omega⟩
        have hs_le : s ≤ r + 1 := by
          let w₀ : {k : Fin s // k ≠ i₀} → P i₀ := fun k ↦ ⟨v k.1, hv_in k.2⟩
          have hw₀ : LinearIndependent K w₀ :=
            LinearIndependent.of_comp (P i₀).subtype
              (hv_indep.comp Subtype.val Subtype.val_injective)
          have hcard := hw₀.fintype_card_le_finrank
          rw [card_ne_fin i₀] at hcard
          have hi₀ := hr i₀
          omega
        let E : Submodule K V := Submodule.span K (Set.range v)
        let E_sub : Fin s → Submodule K V := fun i ↦
          Submodule.span K (Set.range (v ∘ (Subtype.val : {k : Fin s // k ≠ i} → Fin s)))
        have hE_le : ∀ i : Fin s, E_sub i ≤ P i := fun i ↦
          Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hv_in k.2)
        have hex_F : ∀ i : Fin s, ∃ F : Submodule K V, E_sub i ⊔ F = P i ∧ E_sub i ⊓ F = ⊥ := by
          intro i
          obtain ⟨F', hF'⟩ := Submodule.exists_isCompl ((E_sub i).comap (P i).subtype)
          refine ⟨F'.map (P i).subtype, ?_, ?_⟩
          · refine le_antisymm (sup_le (hE_le i) (Submodule.map_subtype_le (P i) F')) fun x hx ↦ ?_
            have htop : (⟨x, hx⟩ : P i) ∈ ((E_sub i).comap (P i).subtype) ⊔ F' :=
              hF'.sup_eq_top.symm ▸ trivial
            rcases Submodule.mem_sup.mp htop with ⟨u, hu, w, hw, huw⟩
            have hx_eq : x = (u : V) + (w : V) := by simpa using (congrArg Subtype.val huw).symm
            rw [hx_eq]; exact Submodule.add_mem_sup hu ⟨w, hw, rfl⟩
          · rw [eq_bot_iff]; rintro x ⟨hxE, ⟨w, hw, rfl⟩⟩
            have hw0 : w ∈ (⊥ : Submodule K ↥(P i)) := hF'.inf_eq_bot ▸ ⟨hxE, hw⟩
            rw [Submodule.mem_bot] at hw0; simp [hw0]
        let F : Fin s → Submodule K V := fun i ↦ Classical.choose (hex_F i)
        have hF_dim : ∀ i : Fin s, Module.finrank K (F i) ≤ r + 1 - s := by
          intro i
          obtain ⟨hsup_i, hinf_i⟩ := Classical.choose_spec (hex_F i)
          have hdim_Ei : Module.finrank K (E_sub i) = s - 1 := by
            dsimp only [E_sub]
            rw [finrank_span_eq_card (hv_indep.comp Subtype.val Subtype.val_injective),
              card_ne_fin i]
          have hsum_i := Submodule.finrank_sup_add_finrank_inf_eq (E_sub i) (F i)
          rw [hsup_i, hinf_i, finrank_bot, add_zero, hdim_Ei] at hsum_i
          have hri := hr i
          omega
        have hW_le : (⨆ i : Fin s, P i) ≤ E ⊔ ⨆ i : Fin s, F i := by
          refine iSup_le fun i ↦ ?_
          rw [← (Classical.choose_spec (hex_F i)).1]
          exact sup_le
            ((Submodule.span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨k.1, rfl⟩)).trans le_sup_left)
            ((le_iSup F i).trans le_sup_right)
        have hdim_EF : Module.finrank K ↥(E ⊔ ⨆ i : Fin s, F i) ≤ s * (r + 2 - s) := by
          have hdim_E : Module.finrank K E = s := by
            rw [finrank_span_eq_card hv_indep, Fintype.card_fin]
          have hdim_Fs : Module.finrank K ↥(⨆ i : Fin s, F i) ≤ s * (r + 1 - s) := by
            calc
              Module.finrank K ↥(⨆ i : Fin s, F i) ≤ ∑ i : Fin s, Module.finrank K (F i) :=
                finrank_iSup_fin_le_sum s F
              _ ≤ ∑ _ : Fin s, (r + 1 - s) := Finset.sum_le_sum fun i _ ↦ hF_dim i
              _ = s * (r + 1 - s) := by simp
          have hsup := Submodule.finrank_sup_add_finrank_inf_eq E (⨆ i : Fin s, F i)
          have hmul_eq : s + s * (r + 1 - s) = s * (r + 2 - s) := by
            have h1 : r + 2 - s = (r + 1 - s) + 1 := by omega
            rw [h1, mul_add, mul_one, add_comm]
          omega
        have hquad4 : 4 * (s * (r + 2 - s)) ≤ (r + 1) ^ 2 + 4 * r := by
          by_cases hr1 : r = 1
          · subst hr1
            have hs_eq : s = 2 := by omega
            subst hs_eq; norm_num
          · have hr2 : 2 ≤ r := by omega
            have hs_r2 : s ≤ r + 2 := by omega
            zify [hs_r2]
            have hsq : 0 ≤ (2 * (s : ℤ) - ((r : ℤ) + 2)) ^ 2 := sq_nonneg _
            nlinarith
        have hquad_div : s * (r + 2 - s) ≤ (r + 1) ^ 2 / 4 + r := by
          have hdiv := Nat.div_le_div_right (c := 4) hquad4
          omega
        exact (Submodule.finrank_mono hW_le).trans (hdim_EF.trans hquad_div)

private lemma exists_irredundant_subset_of_iInf_eq_bot {ι K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [DecidableEq ι]
    (P : ι → Submodule K V) :
    ∀ {n : ℕ} (S₀ : Finset ι), S₀.card = n → (⨅ s ∈ S₀, P s) = ⊥ →
      ∃ S ⊆ S₀, (⨅ s ∈ S, P s) = ⊥ ∧ ∀ i ∈ S, (⨅ j ∈ S.erase i, P j) ≠ ⊥
  | 0, S₀, hcard, hInf => by
    rw [Finset.card_eq_zero.mp hcard] at hInf ⊢
    exact ⟨∅, Finset.Subset.refl _, hInf, fun _ hi ↦ (Finset.notMem_empty _ hi).elim⟩
  | n + 1, S₀, hcard, hInf => by
    by_cases hirred : ∀ i ∈ S₀, (⨅ j ∈ S₀.erase i, P j) ≠ ⊥
    · exact ⟨S₀, Finset.Subset.refl _, hInf, hirred⟩
    · push Not at hirred
      obtain ⟨i₀, hi₀, herase_bot⟩ := hirred
      have hcard' : (S₀.erase i₀).card = n := by
        rw [Finset.card_erase_of_mem hi₀, hcard]; rfl
      obtain ⟨S, hSS, hS_bot, hS_irred⟩ :=
        exists_irredundant_subset_of_iInf_eq_bot P (S₀.erase i₀) hcard' herase_bot
      exact ⟨S, hSS.trans (Finset.erase_subset i₀ S₀), hS_bot, hS_irred⟩

private lemma finrank_linearSubspaceSpan_le_of_iInf_eq_bot {σ K : Type*} [Field K] [Finite σ]
    {f : MvPolynomial σ K} (hf3 : f.IsHomogeneous 3)
    (hInf : (⨅ P ∈ minimalLinearSubspaces f, P) = ⊥) :
    Module.finrank K (linearSubspaceSpan f) ≤
      sliceRank f ^ 2 + (sliceRank f + 1) ^ 2 / 4 + sliceRank f := by
  classical
  let r := sliceRank f
  obtain ⟨P₀, hP₀⟩ := exists_mem_minimalLinearSubspaces hf3 (by omega)
  let ι := ↥(minimalLinearSubspaces f)
  have : Nonempty ι := ⟨⟨P₀, hP₀⟩⟩
  let Pfam : ι → Submodule K ↥(LinearForms σ K) := Subtype.val
  have hInf_ι : (⨅ s : ι, Pfam s) = ⊥ := by
    ext x
    simp only [Submodule.mem_iInf, Pfam]
    rw [← hInf]
    simp only [Submodule.mem_iInf]
    exact ⟨fun h P hP ↦ h ⟨P, hP⟩, fun h ⟨P, hP⟩ ↦ h P hP⟩
  obtain ⟨S₀, _, hS₀_bot⟩ := exists_finset_iInf_eq_bot Pfam hInf_ι
  obtain ⟨S, _, hS_bot, hS_irred⟩ :=
    exists_irredundant_subset_of_iInf_eq_bot Pfam S₀ rfl hS₀_bot
  by_cases hSne : S.Nonempty
  · let s := Fintype.card ↥S
    let eS : Fin s ≃ ↥S := (Fintype.equivFin ↥S).symm
    have : Nonempty (Fin s) := ⟨eS.symm ⟨hSne.choose, hSne.choose_spec⟩⟩
    let Q : Fin s → Submodule K ↥(LinearForms σ K) := fun a ↦ (eS a).1.1
    have hQ_dim : ∀ a : Fin s, Module.finrank K (Q a) ≤ r := fun a ↦
      le_of_eq (mem_minimalLinearSubspaces.mp (eS a).1.2).1
    have hQ_inf : (⨅ a : Fin s, Q a) = ⊥ := by
      have h1 : (⨅ a : Fin s, Q a) = ⨅ x : ↥S, Pfam x.1 :=
        eS.iInf_comp (g := fun x : ↥S ↦ Pfam x.1)
      rw [h1]
      simpa [iInf_subtype'] using hS_bot
    have hQ_irred : ∀ a : Fin s, (⨅ b : {b : Fin s // b ≠ a}, Q b.1) ≠ ⊥ := by
      intro a
      have hEq :
          (⨅ b : {b : Fin s // b ≠ a}, Q b.1) = ⨅ y ∈ S.erase (eS a).1, Pfam y := by
        ext x
        simp only [Submodule.mem_iInf, Finset.mem_erase, Q, Pfam]
        constructor
        · intro h y ⟨hy_ne, hyS⟩
          have hb_ne : eS.symm ⟨y, hyS⟩ ≠ a := fun hEq' ↦
            hy_ne (congrArg Subtype.val (eS.apply_symm_apply ⟨y, hyS⟩ |>.symm.trans
              (congrArg eS hEq')))
          simpa using h ⟨eS.symm ⟨y, hyS⟩, hb_ne⟩
        · intro h ⟨b, hb_ne⟩
          exact h (eS b).1 ⟨fun hEq' ↦ hb_ne (eS.injective (Subtype.ext hEq')), (eS b).2⟩
      rw [hEq]
      exact hS_irred (eS a).1 (eS a).2
    have hf_QI : f ∈ ⨅ a : Fin s, linearIdeal (Q a) :=
      Ideal.mem_iInf.mpr fun a ↦ (mem_minimalLinearSubspaces.mp (eS a).1.2).2
    have hdep := dependsOnAtMost_of_mem_iInf_linearIdeal Q hQ_inf hf3 hf_QI
    have hW_le := finrank_iSup_le_of_irredundant_iInf_eq_bot Q hQ_dim hQ_inf hQ_irred
    have hI2_le := finrank_homogeneousPart_two_iInf_le Q r hQ_dim hQ_inf
    have hLf := finrank_linearSubspaceSpan_le_of_dependsOnAtMost hdep
    dsimp only [r] at *
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    subst hSne
    have htop_bot : (⊤ : Submodule K ↥(LinearForms σ K)) = ⊥ := by simpa using hS_bot
    have hLf_bot : linearSubspaceSpan f = ⊥ :=
      eq_bot_iff.mpr (le_top.trans (eq_bot_iff.mp htop_bot))
    rw [hLf_bot, finrank_bot]
    exact Nat.zero_le _

/-! ### Quotient Reduction Modulo a Subspace `Q₀` of Linear Forms -/

/-- Canonical linear equivalence `LinearForms (Fin (finrank C)) K ≃ₗ[K] C` for any subspace `C` of
homogeneous linear forms. -/
def quotientSubspaceEquiv {σ K : Type*} [Field K] [Finite σ]
    (C : Submodule K ↥(LinearForms σ K)) :
    ↥(LinearForms (Fin (Module.finrank K C)) K) ≃ₗ[K] C :=
  (coordLinearEquiv (Fin (Module.finrank K C)) K).symm.trans (Module.finBasis K C).equivFun.symm

/-- Inclusion `LinearForms (Fin (finrank C)) K →ₗ[K] LinearForms σ K` onto the complement `C`. -/
def quotientIncl {σ K : Type*} [Field K] [Finite σ]
    (C : Submodule K ↥(LinearForms σ K)) :
    ↥(LinearForms (Fin (Module.finrank K C)) K) →ₗ[K] ↥(LinearForms σ K) :=
  C.subtype.comp (quotientSubspaceEquiv C).toLinearMap

/-- Projection `LinearForms σ K →ₗ[K] LinearForms (Fin (finrank C)) K` along `Q₀` onto `C`. -/
def quotientProj {σ K : Type*} [Field K] [Finite σ]
    (Q₀ C : Submodule K ↥(LinearForms σ K)) (hQC : IsCompl Q₀ C) :
    ↥(LinearForms σ K) →ₗ[K] ↥(LinearForms (Fin (Module.finrank K C)) K) :=
  (quotientSubspaceEquiv C).symm.toLinearMap.comp
    ((C.projection Q₀ hQC.symm).codRestrict C fun x ↦ C.projection_apply_mem hQC.symm x)

/-- The reduced polynomial `f̄ ∈ K[x_1, ..., x_{finrank C}]` representing `f mod (Q₀)` via the
splitting `LinearForms σ K = Q₀ ⊕ C`. -/
def reducedPoly {σ K : Type*} [Field K] [Finite σ]
    (Q₀ C : Submodule K ↥(LinearForms σ K)) (hQC : IsCompl Q₀ C)
    (f : MvPolynomial σ K) :
    MvPolynomial (Fin (Module.finrank K C)) K :=
  liftLinearMap (quotientProj Q₀ C hQC) f

lemma quotientIncl_injective {σ K : Type*} [Field K] [Finite σ]
    (C : Submodule K ↥(LinearForms σ K)) :
    Function.Injective (quotientIncl C) :=
  C.injective_subtype.comp (quotientSubspaceEquiv C).injective

lemma quotientIncl_mem {σ K : Type*} [Field K] [Finite σ]
    (C : Submodule K ↥(LinearForms σ K))
    (y : ↥(LinearForms (Fin (Module.finrank K C)) K)) :
    quotientIncl C y ∈ C :=
  (quotientSubspaceEquiv C y).2

@[simp]
lemma quotientProj_quotientIncl {σ K : Type*} [Field K] [Finite σ]
    (Q₀ C : Submodule K ↥(LinearForms σ K)) (hQC : IsCompl Q₀ C)
    (y : ↥(LinearForms (Fin (Module.finrank K C)) K)) :
    quotientProj Q₀ C hQC (quotientIncl C y) = y := by
  dsimp only [quotientProj, quotientIncl, LinearMap.comp_apply, Submodule.subtype_apply,
    LinearEquiv.coe_coe]
  have hproj :
      (C.projection Q₀ hQC.symm).codRestrict C (fun x ↦ C.projection_apply_mem hQC.symm x)
        (quotientSubspaceEquiv C y : ↥(LinearForms σ K)) = quotientSubspaceEquiv C y := by
    ext1
    exact C.projection_apply_of_mem_left hQC.symm (quotientSubspaceEquiv C y).2
  rw [hproj, LinearEquiv.symm_apply_apply]

lemma quotientIncl_quotientProj {σ K : Type*} [Field K] [Finite σ]
    (Q₀ C : Submodule K ↥(LinearForms σ K)) (hQC : IsCompl Q₀ C)
    (x : ↥(LinearForms σ K)) :
    quotientIncl C (quotientProj Q₀ C hQC x) = C.projection Q₀ hQC.symm x := by
  dsimp only [quotientProj, quotientIncl, LinearMap.comp_apply, Submodule.subtype_apply,
    LinearEquiv.coe_coe]
  rw [LinearEquiv.apply_symm_apply]
  rfl

lemma sub_quotientIncl_quotientProj_mem {σ K : Type*} [Field K] [Finite σ]
    (Q₀ C : Submodule K ↥(LinearForms σ K)) (hQC : IsCompl Q₀ C)
    (x : ↥(LinearForms σ K)) :
    x - quotientIncl C (quotientProj Q₀ C hQC x) ∈ Q₀ := by
  rw [quotientIncl_quotientProj]
  have htop : x ∈ Q₀ ⊔ C := hQC.sup_eq_top.symm ▸ trivial
  rcases Submodule.mem_sup.mp htop with ⟨q, hq, c, hc, rfl⟩
  rw [map_add, C.projection_apply_of_mem_right hQC.symm hq,
    C.projection_apply_of_mem_left hQC.symm hc, zero_add, add_sub_cancel_right]
  exact hq

lemma isHomogeneous_reducedPoly {σ K : Type*} [Field K] [Finite σ]
    (Q₀ C : Submodule K ↥(LinearForms σ K)) (hQC : IsCompl Q₀ C)
    {f : MvPolynomial σ K} {d : ℕ} (hf : f.IsHomogeneous d) :
    (reducedPoly Q₀ C hQC f).IsHomogeneous d :=
  isHomogeneous_liftLinearMap (quotientProj Q₀ C hQC) hf

private lemma sub_liftLinearMap_quotientIncl_reducedPoly_mem {σ K : Type*} [Field K] [Finite σ]
    (Q₀ C : Submodule K ↥(LinearForms σ K)) (hQC : IsCompl Q₀ C)
    (f : MvPolynomial σ K) :
    f - liftLinearMap (quotientIncl C) (reducedPoly Q₀ C hQC f) ∈ linearIdeal Q₀ := by
  have hcomp :
      (liftLinearMap (quotientIncl C)).comp (liftLinearMap (quotientProj Q₀ C hQC)) =
        liftLinearMap ((quotientIncl C).comp (quotientProj Q₀ C hQC)) := by
    apply MvPolynomial.algHom_ext
    intro idx
    change liftLinearMap (quotientIncl C)
        (liftLinearMap (quotientProj Q₀ C hQC) (MvPolynomial.X idx)) =
      liftLinearMap ((quotientIncl C).comp (quotientProj Q₀ C hQC)) (MvPolynomial.X idx)
    rw [liftLinearMap_X, liftLinearMap_X, liftLinearMap_coe_linearForm, LinearMap.comp_apply]
  have heq :
      liftLinearMap (quotientIncl C) (liftLinearMap (quotientProj Q₀ C hQC) f) =
        liftLinearMap ((quotientIncl C).comp (quotientProj Q₀ C hQC)) f :=
    DFunLike.congr_fun hcomp f
  rw [reducedPoly, heq]
  exact sub_liftLinearMap_mem_linearIdeal
    (T := (quotientIncl C).comp (quotientProj Q₀ C hQC))
    (fun ℓ ↦ by rw [LinearMap.comp_apply]; exact sub_quotientIncl_quotientProj_mem Q₀ C hQC ℓ) f

private lemma sup_map_quotientIncl_quotientProj_eq {σ K : Type*} [Field K] [Finite σ]
    (Q₀ C : Submodule K ↥(LinearForms σ K)) (hQC : IsCompl Q₀ C)
    {P : Submodule K ↥(LinearForms σ K)} (hQP : Q₀ ≤ P) :
    Q₀ ⊔ (P.map (quotientProj Q₀ C hQC)).map (quotientIncl C) = P := by
  refine le_antisymm (sup_le hQP ?_) fun x hxP ↦ ?_
  · rintro _ ⟨_, ⟨x, hxP, rfl⟩, rfl⟩
    have hmem : x - quotientIncl C (quotientProj Q₀ C hQC x) ∈ P :=
      hQP (sub_quotientIncl_quotientProj_mem Q₀ C hQC x)
    simpa using sub_mem hxP hmem
  · have hq : x - quotientIncl C (quotientProj Q₀ C hQC x) ∈ Q₀ :=
      sub_quotientIncl_quotientProj_mem Q₀ C hQC x
    have hc : quotientIncl C (quotientProj Q₀ C hQC x) ∈
        (P.map (quotientProj Q₀ C hQC)).map (quotientIncl C) :=
      ⟨quotientProj Q₀ C hQC x, ⟨x, hxP, rfl⟩, rfl⟩
    rw [show x = (x - quotientIncl C (quotientProj Q₀ C hQC x)) +
      quotientIncl C (quotientProj Q₀ C hQC x) by abel]
    exact Submodule.add_mem_sup hq hc

private lemma inf_map_quotientIncl_eq_bot {σ K : Type*} [Field K] [Finite σ]
    (Q₀ C : Submodule K ↥(LinearForms σ K)) (hQC : IsCompl Q₀ C)
    (P' : Submodule K ↥(LinearForms (Fin (Module.finrank K C)) K)) :
    Q₀ ⊓ P'.map (quotientIncl C) = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨hxQ, ⟨y, _, rfl⟩⟩
  exact hQC.inf_eq_bot ▸ ⟨hxQ, quotientIncl_mem C y⟩

/-- Whenever some minimal subspace `P₀ ∈ 𝒫_f` contains `Q₀`, the reduced polynomial modulo `Q₀`
has slice rank `sliceRank f - finrank Q₀`. -/
theorem sliceRank_reducedPoly {σ K : Type*} [Field K] [Finite σ]
    (Q₀ C : Submodule K ↥(LinearForms σ K)) (hQC : IsCompl Q₀ C)
    {f : MvPolynomial σ K} {P₀ : Submodule K ↥(LinearForms σ K)}
    (hP₀ : P₀ ∈ minimalLinearSubspaces f) (hQP₀ : Q₀ ≤ P₀) :
    sliceRank (reducedPoly Q₀ C hQC f) = sliceRank f - Module.finrank K Q₀ := by
  rcases mem_minimalLinearSubspaces.mp hP₀ with ⟨hdimP₀, hfP₀⟩
  have hQ_le : Module.finrank K Q₀ ≤ sliceRank f :=
    hdimP₀ ▸ Submodule.finrank_mono hQP₀
  refine le_antisymm ?_ ?_
  · let P₀' := P₀.map (quotientProj Q₀ C hQC)
    have hf_red : reducedPoly Q₀ C hQC f ∈ linearIdeal P₀' := by
      have himg := Ideal.mem_map_of_mem (liftLinearMap (quotientProj Q₀ C hQC)).toRingHom hfP₀
      rwa [map_liftLinearMap_linearIdeal] at himg
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq Q₀ (P₀'.map (quotientIncl C))
    rw [sup_map_quotientIncl_quotientProj_eq Q₀ C hQC hQP₀,
      inf_map_quotientIncl_eq_bot Q₀ C hQC P₀', finrank_bot, add_zero,
      finrank_map_eq_of_injective (quotientIncl_injective C) P₀', hdimP₀] at hsum
    have hle := sliceRank_le_of_mem_linearIdeal hf_red
    omega
  · have hne :
        ({r' : ℕ | ∃ P' : Submodule K ↥(LinearForms (Fin (Module.finrank K C)) K),
          Module.finrank K P' = r' ∧ reducedPoly Q₀ C hQC f ∈ linearIdeal P'}).Nonempty := by
      refine ⟨Module.finrank K ↥(P₀.map (quotientProj Q₀ C hQC)), P₀.map (quotientProj Q₀ C hQC),
        rfl, ?_⟩
      have himg := Ideal.mem_map_of_mem (liftLinearMap (quotientProj Q₀ C hQC)).toRingHom hfP₀
      rwa [map_liftLinearMap_linearIdeal] at himg
    obtain ⟨P', hdimP', hfP'⟩ := Nat.sInf_mem hne
    let P := Q₀ ⊔ P'.map (quotientIncl C)
    have hfP : f ∈ linearIdeal P := by
      have hsub := sub_liftLinearMap_quotientIncl_reducedPoly_mem Q₀ C hQC f
      have hlift : liftLinearMap (quotientIncl C) (reducedPoly Q₀ C hQC f) ∈
          linearIdeal (P'.map (quotientIncl C)) := by
        have himg := Ideal.mem_map_of_mem (liftLinearMap (quotientIncl C)).toRingHom hfP'
        rwa [map_liftLinearMap_linearIdeal] at himg
      have hadd := add_mem (linearIdeal_mono le_sup_left hsub)
        (linearIdeal_mono le_sup_right hlift)
      rwa [sub_add_cancel] at hadd
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq Q₀ (P'.map (quotientIncl C))
    rw [inf_map_quotientIncl_eq_bot Q₀ C hQC P', finrank_bot, add_zero,
      finrank_map_eq_of_injective (quotientIncl_injective C) P'] at hsum
    have hle_P : sliceRank f ≤ Module.finrank K P := sliceRank_le_of_mem_linearIdeal hfP
    have hsInf_eq : sliceRank (reducedPoly Q₀ C hQC f) = Module.finrank K P' := by
      rw [sliceRank_def]; exact hdimP'.symm
    dsimp only [P] at hle_P
    omega

lemma map_quotientProj_mem_minimalLinearSubspaces {σ K : Type*} [Field K] [Finite σ]
    (Q₀ C : Submodule K ↥(LinearForms σ K)) (hQC : IsCompl Q₀ C)
    {f : MvPolynomial σ K} {P : Submodule K ↥(LinearForms σ K)}
    (hP : P ∈ minimalLinearSubspaces f) (hQP : Q₀ ≤ P) :
    P.map (quotientProj Q₀ C hQC) ∈ minimalLinearSubspaces (reducedPoly Q₀ C hQC f) := by
  rcases mem_minimalLinearSubspaces.mp hP with ⟨hdimP, hfP⟩
  refine mem_minimalLinearSubspaces.mpr ⟨?_, ?_⟩
  · rw [sliceRank_reducedPoly Q₀ C hQC hP hQP]
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq Q₀
      ((P.map (quotientProj Q₀ C hQC)).map (quotientIncl C))
    rw [sup_map_quotientIncl_quotientProj_eq Q₀ C hQC hQP,
      inf_map_quotientIncl_eq_bot Q₀ C hQC _, finrank_bot, add_zero,
      finrank_map_eq_of_injective (quotientIncl_injective C), hdimP] at hsum
    omega
  · have himg := Ideal.mem_map_of_mem (liftLinearMap (quotientProj Q₀ C hQC)).toRingHom hfP
    rwa [map_liftLinearMap_linearIdeal] at himg

lemma le_sup_map_quotientIncl_linearSubspaceSpan {σ K : Type*} [Field K] [Finite σ]
    (Q₀ C : Submodule K ↥(LinearForms σ K)) (hQC : IsCompl Q₀ C)
    {f : MvPolynomial σ K} {P : Submodule K ↥(LinearForms σ K)}
    (hP : P ∈ minimalLinearSubspaces f) (hQP : Q₀ ≤ P) :
    P ≤ Q₀ ⊔ (linearSubspaceSpan (reducedPoly Q₀ C hQC f)).map (quotientIncl C) := by
  rw [← sup_map_quotientIncl_quotientProj_eq Q₀ C hQC hQP]
  refine sup_le_sup_left (Submodule.map_mono ?_) Q₀
  rw [linearSubspaceSpan_def]
  exact le_iSup₂ (f := fun P' _ ↦ P') (P.map (quotientProj Q₀ C hQC))
    (map_quotientProj_mem_minimalLinearSubspaces Q₀ C hQC hP hQP)

lemma finrank_map_quotientIncl {σ K : Type*} [Field K] [Finite σ]
    (C : Submodule K ↥(LinearForms σ K))
    (M : Submodule K ↥(LinearForms (Fin (Module.finrank K C)) K)) :
    Module.finrank K ↥(M.map (quotientIncl C)) = Module.finrank K M :=
  finrank_map_eq_of_injective (quotientIncl_injective C) M

/-! ### Theorem A: Universal Quadratic Upper Bound on `dim_K L_f` and `c(r)` -/

/-- Universal natural-number upper bound: for any homogeneous cubic polynomial `f` of slice rank
`r`, `dim_K L_f ≤ r^2 + (r + 1)^2 / 4 + r`. -/
theorem theorem_a_nat {σ K : Type*} [Field K] [Finite σ]
    {f : MvPolynomial σ K} (hf3 : f.IsHomogeneous 3) :
    Module.finrank K (linearSubspaceSpan f) ≤
      sliceRank f ^ 2 + (sliceRank f + 1) ^ 2 / 4 + sliceRank f := by
  obtain ⟨P₀, hP₀⟩ := exists_mem_minimalLinearSubspaces hf3 (by omega)
  let Q₀ : Submodule K ↥(LinearForms σ K) := ⨅ P ∈ minimalLinearSubspaces f, P
  have hQP₀ : Q₀ ≤ P₀ := iInf₂_le P₀ hP₀
  have hq_le_r : Module.finrank K Q₀ ≤ sliceRank f :=
    (mem_minimalLinearSubspaces.mp hP₀).1 ▸ Submodule.finrank_mono hQP₀
  obtain ⟨C, hQC⟩ := Submodule.exists_isCompl Q₀
  let f_red := reducedPoly Q₀ C hQC f
  have hf_red3 : f_red.IsHomogeneous 3 := isHomogeneous_reducedPoly Q₀ C hQC hf3
  have hr_red : sliceRank f_red = sliceRank f - Module.finrank K Q₀ :=
    sliceRank_reducedPoly Q₀ C hQC hP₀ hQP₀
  have hLf_sub : linearSubspaceSpan f ≤ Q₀ ⊔ (linearSubspaceSpan f_red).map (quotientIncl C) := by
    rw [linearSubspaceSpan_def]
    exact iSup₂_le fun P hP ↦
      le_sup_map_quotientIncl_linearSubspaceSpan Q₀ C hQC hP (iInf₂_le P hP)
  have hLf_le_sum :
      Module.finrank K (linearSubspaceSpan f) ≤
        Module.finrank K Q₀ + Module.finrank K (linearSubspaceSpan f_red) := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq Q₀
      ((linearSubspaceSpan f_red).map (quotientIncl C))
    rw [finrank_map_quotientIncl] at hsup
    have hmono := Submodule.finrank_mono hLf_sub
    omega
  by_cases hr'0 : sliceRank f_red = 0
  · have hf_red0 : f_red = 0 :=
      (sliceRank_eq_zero_iff_of_isHomogeneous hf_red3 (by omega)).mp hr'0
    rw [hf_red0, linearSubspaceSpan_zero, finrank_bot, add_zero] at hLf_le_sum
    exact (hLf_le_sum.trans hq_le_r).trans (hle_r_bound (r := sliceRank f))
  · have hInf_red : (⨅ P' ∈ minimalLinearSubspaces f_red, P') = ⊥ := by
      rw [eq_bot_iff]
      intro y hy
      rw [Submodule.mem_bot]
      have hι_mem : quotientIncl C y ∈ Q₀ := by
        refine (Submodule.mem_iInf _).mpr fun P ↦ (Submodule.mem_iInf _).mpr fun hP ↦ ?_
        have hyP : y ∈ P.map (quotientProj Q₀ C hQC) :=
          (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hy _)
            (map_quotientProj_mem_minimalLinearSubspaces Q₀ C hQC hP (iInf₂_le P hP))
        have hmap_mem :
            quotientIncl C y ∈ (P.map (quotientProj Q₀ C hQC)).map (quotientIncl C) :=
          ⟨y, hyP, rfl⟩
        rw [← sup_map_quotientIncl_quotientProj_eq Q₀ C hQC (iInf₂_le P hP)]
        exact Submodule.mem_sup_right hmap_mem
      have h0 : quotientIncl C y ∈ (⊥ : Submodule K ↥(LinearForms σ K)) :=
        hQC.inf_eq_bot ▸ ⟨hι_mem, quotientIncl_mem C y⟩
      rw [Submodule.mem_bot] at h0
      exact quotientIncl_injective C (by simpa using h0)
    have hred_le := finrank_linearSubspaceSpan_le_of_iInf_eq_bot hf_red3 hInf_red
    have hr'_le : sliceRank f_red ≤ sliceRank f := by omega
    have hsq_le : sliceRank f_red ^ 2 ≤ sliceRank f ^ 2 := Nat.pow_le_pow_left hr'_le 2
    have hdiv_le : (sliceRank f_red + 1) ^ 2 / 4 ≤ (sliceRank f + 1) ^ 2 / 4 :=
      Nat.div_le_div_right (Nat.pow_le_pow_left (Nat.add_le_add_right hr'_le 1) 2)
    omega
where
  hle_r_bound {r : ℕ} : r ≤ r ^ 2 + (r + 1) ^ 2 / 4 + r := Nat.le_add_left r _

/-- For any homogeneous cubic polynomial `f` of slice rank `r` over a field `K`,
`dim_K L_f ≤ r^2 + (r + 1)^2 / 4 + r`. -/
theorem theorem_a {σ K : Type*} [Field K] [Finite σ]
    {f : MvPolynomial σ K} (hf3 : f.IsHomogeneous 3) (r : ℕ) (hr : sliceRank f = r) :
    (Module.finrank K (linearSubspaceSpan f) : ℚ) ≤
      (r : ℚ) ^ 2 + ((r : ℚ) + 1) ^ 2 / 4 + (r : ℚ) := by
  subst hr
  have hnat := theorem_a_nat hf3
  have hcast : (Module.finrank K (linearSubspaceSpan f) : ℚ) ≤
      ((sliceRank f ^ 2 + (sliceRank f + 1) ^ 2 / 4 + sliceRank f : ℕ) : ℚ) := by
    exact_mod_cast hnat
  have hdiv : (((sliceRank f + 1) ^ 2 / 4 : ℕ) : ℚ) ≤ ((sliceRank f : ℚ) + 1) ^ 2 / 4 := by
    have hmul : 4 * ((sliceRank f + 1) ^ 2 / 4) ≤ (sliceRank f + 1) ^ 2 :=
      Nat.mul_div_le _ 4
    have hmul_q : (4 : ℚ) * (((sliceRank f + 1) ^ 2 / 4 : ℕ) : ℚ) ≤
        ((sliceRank f : ℚ) + 1) ^ 2 := by
      exact_mod_cast hmul
    linarith
  push_cast at hcast
  linarith

lemma cubicLinearSubspaceDims_bddAbove (K : Type*) [Field K] (r : ℕ) :
    BddAbove (cubicLinearSubspaceDims K r) := by
  refine ⟨r ^ 2 + (r + 1) ^ 2 / 4 + r, ?_⟩
  intro d hd
  rcases mem_cubicLinearSubspaceDims.mp hd with ⟨n, f, hf3, rfl, rfl⟩
  exact theorem_a_nat hf3

/-- Universal upper bound on `c(r)`: for every field `K` and `r : ℕ`,
`maxCubicLinearSubspaceDim K r ≤ r^2 + (r + 1)^2 / 4 + r`. -/
theorem maxCubicLinearSubspaceDim_le_bound (K : Type*) [Field K] (r : ℕ) :
    maxCubicLinearSubspaceDim K r ≤ r ^ 2 + (r + 1) ^ 2 / 4 + r := by
  rw [maxCubicLinearSubspaceDim_def]
  by_cases hne : (cubicLinearSubspaceDims K r).Nonempty
  · refine csSup_le hne fun d hd ↦ ?_
    rcases mem_cubicLinearSubspaceDims.mp hd with ⟨n, f, hf3, rfl, rfl⟩
    exact theorem_a_nat hf3
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le _

lemma finrank_linearSubspaceSpan_le_three_of_sliceRank_one {σ K : Type*} [Field K] [Finite σ]
    {f : MvPolynomial σ K} (hf3 : f.IsHomogeneous 3) (hr : sliceRank f = 1) :
    Module.finrank K (linearSubspaceSpan f) ≤ 3 := by
  have h := theorem_a_nat hf3
  rw [hr] at h
  omega

end

end Papers.arxiv_2206_09121
