module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Wenhua Qian, Dandan Xiao, Tanghong Tao, Wenming Wu, and Xin Yi, "Joint spectrum shrinking maps
on projections", arXiv:2212.12895 (arXiv:2212.12895v1), https://arxiv.org/abs/2212.12895.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2212_12895.SemilinearChar

/-!
# Maps Preserving the Joint Spectrum of `n` Rank-One Projections

Characterization of surjective maps `ϕ : GrassmannProj H 1 → GrassmannProj H 1` on the Grassmann
space of rank-one orthogonal projections of a finite-dimensional complex Hilbert space `H`
(`3 ≤ Module.finrank ℂ H`) that preserve the joint spectrum of every `n`-tuple of rank-one
projections (`n = Module.finrank ℂ H`):

* For `m < Module.finrank ℂ H`, the joint spectrum of any `m` rank-one projections is `Set.univ`,
  so every map on `GrassmannProj H 1` preserves `m`-tuple rank-one joint spectra.
* For `n = Module.finrank ℂ H`, the joint spectrum of `n` rank-one projections `P₁, …, Pₙ` is
  `Set.univ` when `P₁ ∨ ⋯ ∨ Pₙ ≠ 1` and `{c : Fin n → ℂ | ∏ i, c i = 0}` when
  `P₁ ∨ ⋯ ∨ Pₙ = 1`.
* Any surjective map `ϕ : GrassmannProj H 1 → GrassmannProj H 1` preserving `n`-tuple rank-one joint
  spectra preserves spanning `k`-tuples (`r(ϕ(P₁) ∨ ⋯ ∨ ϕ(Pₖ)) = k ↔ r(P₁ ∨ ⋯ ∨ Pₖ) = k`), is
  bijective, preserves the rank of every finite join of rank-one projections, preserves and
  reflects order `P ≤ Q₁ ∨ ⋯ ∨ Qₖ`, and extends uniquely to a bijection
  `extendRankOneMap ϕ : StarProj H → StarProj H` preserving pairwise joint spectra.
* Consequently, `ϕ` preserves the joint spectrum of any `n` rank-one projections if and only if
  `ϕ = inducedRankOneProjMap α β f` for an orthonormal basis `α`, a basis `β`, and a ring
  automorphism `f : ℂ ≃+* ℂ`.

## Main declarations

* `Papers.arxiv_2212_12895.jointSpectrum_rankOne_eq_univ_of_lt_finrank`,
  `Papers.arxiv_2212_12895.isJointSpectrumPreservingRankOne_of_lt_finrank`
* `Papers.arxiv_2212_12895.jointSpectrum_rankOne_finrank_of_projISupS_ne_one`,
  `Papers.arxiv_2212_12895.jointSpectrum_rankOne_finrank_of_projISupS_eq_one`,
  `Papers.arxiv_2212_12895.projISupS_eq_one_iff_of_isJointSpectrumPreservingRankOne`
* `Papers.arxiv_2212_12895.projRank_projISupS_map_eq_iff_of_isJointSpectrumPreservingRankOne`,
  `Papers.arxiv_2212_12895.bijective_of_isJointSpectrumPreservingRankOne`,
  `Papers.arxiv_2212_12895.rankOnePreservingEquiv`
* `Papers.arxiv_2212_12895.projRank_projISupS_map_eq_of_isJointSpectrumPreservingRankOne`,
  `Papers.arxiv_2212_12895.le_projISupS_map_iff_of_isJointSpectrumPreservingRankOne`,
  `Papers.arxiv_2212_12895.projISupS_map_eq_iff_of_isJointSpectrumPreservingRankOne`
* `Papers.arxiv_2212_12895.extendRankOneMap`,
  `Papers.arxiv_2212_12895.extendRankOneMap_bijective`,
  `Papers.arxiv_2212_12895.isJointSpectrumPreserving_two_extendRankOneMap`
* `Papers.arxiv_2212_12895.tfae_rankOne_of_surjective_finrank_ge_three`,
  `Papers.arxiv_2212_12895.tfae_inducedRankOneProjMap_of_surjective_finrank_ge_three`

## Source correspondence

* `jointSpectrum_rankOne_eq_univ_of_lt_finrank`,
  `isJointSpectrumPreservingRankOne_of_lt_finrank`: opening paragraph of Section 4 in
  `main.tex` (`arXiv:2212.12895v1`, lines 599–601).
* `jointSpectrum_rankOne_finrank_of_projISupS_ne_one`,
  `jointSpectrum_rankOne_finrank_of_projISupS_eq_one`: `\label{lem 4.1}`.
* `projRank_projISupS_map_eq_iff_of_isJointSpectrumPreservingRankOne`,
  `bijective_of_isJointSpectrumPreservingRankOne`: `\label{lem 4.2}`.
* `projRank_projISupS_map_eq_of_isJointSpectrumPreservingRankOne`: `\label{lem 4.3}`.
* `le_projISupS_map_iff_of_isJointSpectrumPreservingRankOne`,
  `projISupS_map_eq_iff_of_isJointSpectrumPreservingRankOne`: `\label{lem 4.4}`.
* `extendRankOneMap`, `extendRankOneMap_bijective`,
  `isJointSpectrumPreserving_two_extendRankOneMap`,
  `tfae_rankOne_of_surjective_finrank_ge_three`,
  `tfae_inducedRankOneProjMap_of_surjective_finrank_ge_three`: `\label{main thm 2}` (lines
  710–727 of `main.tex`).
-/

public section

open scoped InnerProductSpace ComplexOrder

namespace Papers.arxiv_2212_12895

/-! ### Part 1: Rank bounds on finite suprema and tuples of length `< finrank ℂ H` -/

section SubmoduleFinrankHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

private lemma finrank_iSup_fin_le_sum :
    ∀ (m : ℕ) (U : Fin m → Submodule ℂ H),
      Module.finrank ℂ (⨆ i : Fin m, U i : Submodule ℂ H) ≤ ∑ i : Fin m, Module.finrank ℂ (U i)
  | 0, _ => by simp
  | m + 1, U => by
    have hsup : (⨆ i : Fin (m + 1), U i) = (⨆ i : Fin m, U i.castSucc) ⊔ U (Fin.last m) := by
      refine le_antisymm (iSup_le fun i ↦ Fin.lastCases le_sup_right
        (fun j ↦ le_trans (le_iSup (fun k : Fin m ↦ U k.castSucc) j) le_sup_left) i) ?_
      exact sup_le (iSup_le fun j ↦ le_iSup U j.castSucc) (le_iSup U (Fin.last m))
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq
      (⨆ i : Fin m, U i.castSucc) (U (Fin.last m))
    have ih := finrank_iSup_fin_le_sum m (fun i : Fin m ↦ U i.castSucc)
    rw [hsup, Fin.sum_univ_castSucc]; omega

private lemma finrank_iSup_finset_le_sum {ι : Type*}
    (s : Finset ι) (U : ι → Submodule ℂ H) :
    Module.finrank ℂ (⨆ i ∈ s, U i : Submodule ℂ H) ≤ ∑ i ∈ s, Module.finrank ℂ (U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.iSup_insert, Finset.sum_insert hat]
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq (U a) (⨆ i ∈ t, U i)
    omega

omit [FiniteDimensional ℂ H] in
private lemma exists_linearIndependent_subfinset {ι : Type*}
    (v : ι → H) (s : Finset ι) :
    ∃ t : Finset ι, t ⊆ s ∧ LinearIndependent ℂ (fun i : t ↦ v i.1) ∧
      Submodule.span ℂ (v '' (t : Set ι)) = Submodule.span ℂ (v '' (s : Set ι)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨∅, Finset.empty_subset _, ?_, rfl⟩
    rw [linearIndependent_iff]; intro l _; ext x; exact False.elim (Finset.notMem_empty x.1 x.2)
  | insert a t hat ih =>
    obtain ⟨u, hus, hli, hspan⟩ := ih
    by_cases hmem : v a ∈ Submodule.span ℂ (v '' (u : Set ι))
    · refine ⟨u, hus.trans (Finset.subset_insert a t), hli, ?_⟩
      rw [Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert, ← hspan,
        sup_of_le_right ((Submodule.span_singleton_le_iff_mem _ _).mpr hmem)]
    · have ha_not_u : a ∉ u := fun hau ↦ hmem (Submodule.subset_span ⟨a, hau, rfl⟩)
      let e : Option u ≃ (insert a u : Finset ι) :=
        { toFun := fun o ↦ match o with
            | none => ⟨a, Finset.mem_insert_self a u⟩
            | some x => ⟨x.1, Finset.mem_insert_of_mem x.2⟩
          invFun := fun y ↦ if hy : y.1 = a then none
            else some ⟨y.1, (Finset.mem_insert.mp y.2).resolve_left hy⟩
          left_inv := fun o ↦ by
            cases o with
            | none => simp
            | some x =>
              have hxa : x.1 ≠ a := fun h ↦ ha_not_u (h ▸ x.2)
              simp [hxa]
          right_inv := fun y ↦ by
            by_cases hy : y.1 = a
            · simp only [hy, ↓reduceDIte]
              ext
              exact hy.symm
            · simp only [hy, ↓reduceDIte, Subtype.coe_eta] }
      have hli_opt : LinearIndependent ℂ (Option.elim' (v a) (fun i : u ↦ v i.1)) :=
        linearIndependent_option.mpr ⟨hli, by
          have hr : Set.range (fun i : u ↦ v i.1) = v '' (u : Set ι) := by
            ext x; simp
          change Option.elim' (v a) (fun i : u ↦ v i.1) none ∉
            Submodule.span ℂ (Set.range (fun i : u ↦ v i.1))
          rwa [hr]⟩
      have hcomp : (fun y : (insert a u : Finset ι) ↦ v y.1) ∘ e =
          Option.elim' (v a) (fun i : u ↦ v i.1) := by
        ext o; cases o <;> rfl
      refine ⟨insert a u, Finset.insert_subset_insert a hus, ?_, ?_⟩
      · exact (linearIndependent_equiv e).mp (hcomp ▸ hli_opt)
      · rw [Finset.coe_insert, Finset.coe_insert, Set.image_insert_eq, Set.image_insert_eq,
          Submodule.span_insert, Submodule.span_insert, hspan]

end SubmoduleFinrankHelpers

section RankOneTupleBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]

private lemma projRank_projISupS_rankOne_le {m : ℕ} (P : Fin m → GrassmannProj H 1) :
    (projISupS (fun i ↦ (P i).1)).1.projRank ≤ m := by
  have hle := finrank_iSup_fin_le_sum m (fun i : Fin m ↦ (P i).1.1.projRange)
  have hsum : ∑ i : Fin m, Module.finrank ℂ (P i).1.1.projRange = m := by
    simp only [← ContinuousLinearMap.projRank_def, (P _).2, Finset.sum_const, Finset.card_fin,
      smul_eq_mul, mul_one]
  rw [ContinuousLinearMap.projRank_def, val_projISupS, ContinuousLinearMap.projRange_projISup]
  exact hle.trans_eq hsum

private lemma projISupS_rankOne_ne_one_of_lt_finrank {m : ℕ} (hm : m < Module.finrank ℂ H)
    (P : Fin m → GrassmannProj H 1) :
    projISupS (fun i ↦ (P i).1) ≠ 1 := by
  intro h1
  have hr := projRank_projISupS_rankOne_le P
  rw [h1, val_one_starProj, ContinuousLinearMap.projRank_one] at hr
  omega

/-- For any `m < Module.finrank ℂ H`, the joint spectrum of any `m` rank-one orthogonal projections
is the entire space `Fin m → ℂ`. -/
theorem jointSpectrum_rankOne_eq_univ_of_lt_finrank {m : ℕ} (hm : m < Module.finrank ℂ H)
    (P : Fin m → GrassmannProj H 1) :
    Algebra.jointSpectrum ℂ (fun i ↦ (P i).1.1) = Set.univ :=
  IsStarProjection.jointSpectrum_fin_of_projISup_ne_one (fun i ↦ (P i).1.2)
    (fun h ↦ projISupS_rankOne_ne_one_of_lt_finrank hm P (starProj_ext h))

/-- For any `m < Module.finrank ℂ H`, every map `ϕ : GrassmannProj H 1 → GrassmannProj H 1`
preserves the joint spectrum of any `m`-tuple of rank-one projections. -/
theorem isJointSpectrumPreservingRankOne_of_lt_finrank {m : ℕ} (hm : m < Module.finrank ℂ H)
    (ϕ : GrassmannProj H 1 → GrassmannProj H 1) :
    IsJointSpectrumPreservingRankOne m ϕ := fun P ↦
  (jointSpectrum_rankOne_eq_univ_of_lt_finrank hm (fun i ↦ ϕ (P i))).trans
    (jointSpectrum_rankOne_eq_univ_of_lt_finrank hm P).symm

/-! ### Part 2: Joint spectrum of `n = finrank ℂ H` rank-one projections -/

/-- If `n = Module.finrank ℂ H` and `P₁ ∨ ⋯ ∨ Pₙ ≠ 1` for `P₁, …, Pₙ ∈ GrassmannProj H 1`, then
`σ(P₁, …, Pₙ) = Set.univ`. -/
theorem jointSpectrum_rankOne_finrank_of_projISupS_ne_one
    {P : Fin (Module.finrank ℂ H) → GrassmannProj H 1}
    (hne : projISupS (fun i ↦ (P i).1) ≠ 1) :
    Algebra.jointSpectrum ℂ (fun i ↦ (P i).1.1) = Set.univ :=
  IsStarProjection.jointSpectrum_fin_of_projISup_ne_one (fun i ↦ (P i).1.2)
    (fun h ↦ hne (starProj_ext h))

/-- If `n = Module.finrank ℂ H` and `P₁ ∨ ⋯ ∨ Pₙ = 1` for `P₁, …, Pₙ ∈ GrassmannProj H 1`, then
`σ(P₁, …, Pₙ) = {c : Fin n → ℂ | ∏ i, c i = 0}`. -/
theorem jointSpectrum_rankOne_finrank_of_projISupS_eq_one
    {P : Fin (Module.finrank ℂ H) → GrassmannProj H 1}
    (heq : projISupS (fun i ↦ (P i).1) = 1) :
    Algebra.jointSpectrum ℂ (fun i ↦ (P i).1.1) =
      {c : Fin (Module.finrank ℂ H) → ℂ | ∏ i, c i = 0} := by
  let n := Module.finrank ℂ H
  have hv_ex : ∀ i : Fin n, ∃ v : H, v ≠ 0 ∧ (P i).1.1 = ContinuousLinearMap.spanSingletonProj v :=
    fun i ↦ (P i).1.2.projRank_eq_one_iff.mp (P i).2
  choose v hv0 hvP using hv_ex
  have hv_range : ∀ i : Fin n, (P i).1.1.projRange = ℂ ∙ v i := fun i ↦ by
    rw [hvP i, ContinuousLinearMap.projRange_spanSingletonProj]
  have hspan_top : Submodule.span ℂ (Set.range v) = ⊤ := by
    have hr := congrArg (fun Q : StarProj H ↦ Q.1.projRange) heq
    rw [val_projISupS, ContinuousLinearMap.projRange_projISup, val_one_starProj,
      ContinuousLinearMap.projRange_one] at hr
    simpa only [hv_range, ← Submodule.span_range_eq_iSup] using hr
  have hv_li : LinearIndependent ℂ v := by
    obtain ⟨t, _, hli_t, hspan_t⟩ := exists_linearIndependent_subfinset v Finset.univ
    have hspan_t_top : Submodule.span ℂ (v '' (t : Set (Fin n))) = ⊤ := by
      rw [hspan_t, Finset.coe_univ, Set.image_univ]; exact hspan_top
    have ht_card : t.card = n := by
      have hd := congrArg (fun M : Submodule ℂ H ↦ Module.finrank ℂ M) hspan_t_top
      have hr : Set.range (fun i : t ↦ v i.1) = v '' (t : Set (Fin n)) := by ext x; simp
      rw [← hr, finrank_span_eq_card hli_t, Fintype.card_coe, finrank_top] at hd
      exact hd
    have ht_univ : t = Finset.univ := Finset.eq_univ_of_card t (by simp [ht_card, n])
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hi_t : i ∈ t := ht_univ ▸ Finset.mem_univ i
    have hg_t : ∑ x : t, g x.1 • v x.1 = 0 := by
      rw [Finset.sum_coe_sort t (fun r ↦ g r • v r), ht_univ]
      exact hg
    exact Fintype.linearIndependent_iff.mp hli_t (fun x : t ↦ g x.1) hg_t ⟨i, hi_t⟩
  ext c
  rw [Algebra.mem_jointSpectrum_iff, Set.mem_ofPred_eq, ContinuousLinearMap.isUnit_iff_ker_eq_bot]
  constructor
  · intro hker_ne
    by_contra hprod
    have hc_ne : ∀ i : Fin n, c i ≠ 0 := fun i hi ↦
      hprod (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    have hker_bot : LinearMap.ker (∑ i : Fin n, c i • (P i).1.1).toLinearMap = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sum_apply] at hx
      have ha_ex : ∀ i : Fin n, ∃ a : ℂ, (P i).1.1 x = a • v i := fun i ↦ by
        have hmem : (P i).1.1 x ∈ (P i).1.1.projRange := ⟨x, rfl⟩
        rw [hv_range i, Submodule.mem_span_singleton] at hmem
        obtain ⟨a, ha⟩ := hmem
        exact ⟨a, ha.symm⟩
      choose a ha using ha_ex
      have hsum_v : ∑ i : Fin n, (c i * a i) • v i = 0 := by
        simpa only [smul_apply, ha, smul_smul] using hx
      have hca0 : ∀ i : Fin n, c i * a i = 0 := Fintype.linearIndependent_iff.mp hv_li _ hsum_v
      have hPx0 : ∀ i : Fin n, (P i).1.1 x = 0 := fun i ↦ by
        rw [ha i, (mul_eq_zero.mp (hca0 i)).resolve_left (hc_ne i), zero_smul]
      have hx_orth : x ∈ (⨆ i : Fin n, (P i).1.1.projRange)ᗮ := by
        rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
        exact fun i ↦ ((P i).1.2.apply_eq_zero_iff x).mp (hPx0 i)
      have hsup_top : (⨆ i : Fin n, (P i).1.1.projRange) = ⊤ := by
        have hr := congrArg (fun Q : StarProj H ↦ Q.1.projRange) heq
        rwa [val_projISupS, ContinuousLinearMap.projRange_projISup, val_one_starProj,
          ContinuousLinearMap.projRange_one] at hr
      rw [hsup_top, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hx_orth
      exact hx_orth
    exact hker_ne hker_bot
  · intro hprod hker_bot
    obtain ⟨i₀, _, hci₀⟩ := Finset.prod_eq_zero_iff.mp hprod
    set U' : Submodule ℂ H := ⨆ j ∈ Finset.univ.erase i₀, (P j).1.1.projRange
    have hU'_dim : Module.finrank ℂ U' < n := by
      have hle := finrank_iSup_finset_le_sum (Finset.univ.erase i₀) (fun j ↦ (P j).1.1.projRange)
      have hsum : ∑ j ∈ Finset.univ.erase i₀, Module.finrank ℂ (P j).1.1.projRange = n - 1 := by
        simp only [← ContinuousLinearMap.projRank_def, (P _).2, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin, smul_eq_mul, mul_one]
        rfl
      have hle' : Module.finrank ℂ U' ≤ n - 1 := hle.trans_eq hsum
      have hn_pos : 0 < n := Fin.pos i₀
      omega
    have hU'_ne_top : U' ≠ ⊤ := fun htop ↦ by
      have hd := congrArg (fun M : Submodule ℂ H ↦ Module.finrank ℂ M) htop
      rw [finrank_top] at hd; omega
    have horth_ne_bot : U'ᗮ ≠ ⊥ := fun hbot ↦
      hU'_ne_top (Submodule.orthogonal_eq_bot_iff.mp hbot)
    obtain ⟨x, hx_orth, hx_ne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne_bot
    have hx_ker : x ∈ LinearMap.ker (∑ j : Fin n, c j • (P j).1.1).toLinearMap := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sum_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [smul_apply]
      by_cases hj : j = i₀
      · rw [hj, hci₀, zero_smul]
      · have hj_mem : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
        have hx_j : x ∈ ((P j).1.1.projRange)ᗮ := by
          have hle : (P j).1.1.projRange ≤ U' :=
            le_biSup (fun r ↦ (P r).1.1.projRange) hj_mem
          exact Submodule.orthogonal_le hle hx_orth
        rw [((P j).1.2.apply_eq_zero_iff x).mpr hx_j, smul_zero]
    rw [hker_bot, Submodule.mem_bot] at hx_ker
    exact hx_ne0 hx_ker

/-- If `ϕ : GrassmannProj H 1 → GrassmannProj H 1` shrinks the joint spectrum of `n`-tuples
(`n = Module.finrank ℂ H`), then `P₁ ∨ ⋯ ∨ Pₙ = 1` implies `ϕ(P₁) ∨ ⋯ ∨ ϕ(Pₙ) = 1`. -/
theorem projISupS_map_eq_one_of_isJointSpectrumShrinkingRankOne
    {ϕ : GrassmannProj H 1 → GrassmannProj H 1}
    (hϕ : IsJointSpectrumShrinkingRankOne (Module.finrank ℂ H) ϕ)
    {P : Fin (Module.finrank ℂ H) → GrassmannProj H 1}
    (heq : projISupS (fun i ↦ (P i).1) = 1) :
    projISupS (fun i ↦ (ϕ (P i)).1) = 1 :=
  starProj_ext <| IsStarProjection.projISup_eq_one_of_jointSpectrum_subset
    (fun i ↦ (P i).1.2) (fun i ↦ (ϕ (P i)).1.2) (hϕ P) (congrArg Subtype.val heq)

/-- If `ϕ : GrassmannProj H 1 → GrassmannProj H 1` preserves the joint spectrum of `n`-tuples
(`n = Module.finrank ℂ H`), then `ϕ(P₁) ∨ ⋯ ∨ ϕ(Pₙ) = 1 ↔ P₁ ∨ ⋯ ∨ Pₙ = 1`. -/
theorem projISupS_eq_one_iff_of_isJointSpectrumPreservingRankOne
    {ϕ : GrassmannProj H 1 → GrassmannProj H 1}
    (hϕ : IsJointSpectrumPreservingRankOne (Module.finrank ℂ H) ϕ)
    (P : Fin (Module.finrank ℂ H) → GrassmannProj H 1) :
    projISupS (fun i ↦ (ϕ (P i)).1) = 1 ↔ projISupS (fun i ↦ (P i).1) = 1 :=
  ⟨fun h ↦ starProj_ext <| IsStarProjection.projISup_eq_one_of_jointSpectrum_subset
      (fun i ↦ (ϕ (P i)).1.2) (fun i ↦ (P i).1.2) (hϕ P).symm.subset (congrArg Subtype.val h),
    projISupS_map_eq_one_of_isJointSpectrumShrinkingRankOne hϕ.isJointSpectrumShrinkingRankOne⟩

/-! ### Part 3: Spanning `k`-tuples, bijectivity, rank invariance, and order
(`\label{lem 4.2}`–`\label{lem 4.4}`) -/

private lemma exists_compl_rankOne_of_projRank_eq {k : ℕ} (hk : k ≤ Module.finrank ℂ H)
    (P : Fin k → GrassmannProj H 1)
    (hrank : (projISupS (fun i ↦ (P i).1)).1.projRank = k) :
    ∃ Q : Fin (Module.finrank ℂ H - k) → GrassmannProj H 1,
      projISupS (Sum.elim (fun i ↦ (P i).1) (fun j ↦ (Q j).1)) = 1 := by
  set U : Submodule ℂ H := (projISupS (fun i ↦ (P i).1)).1.projRange
  have hU_dim : Module.finrank ℂ U = k := by rwa [← ContinuousLinearMap.projRank_def]
  have hU_orth_dim : Module.finrank ℂ Uᗮ = Module.finrank ℂ H - k := by
    have h := U.finrank_add_finrank_orthogonal; omega
  let b := stdOrthonormalBasis ℂ Uᗮ
  let e : Fin (Module.finrank ℂ H - k) ≃ Fin (Module.finrank ℂ Uᗮ) := finCongr hU_orth_dim.symm
  have hb_ne : ∀ j : Fin (Module.finrank ℂ H - k), (b (e j) : H) ≠ 0 := fun j h0 ↦ by
    have hn : ‖b (e j)‖ = 1 := b.orthonormal.1 (e j)
    have h0' : b (e j) = 0 := Subtype.ext h0
    rw [h0', norm_zero] at hn; norm_num at hn
  let Q : Fin (Module.finrank ℂ H - k) → GrassmannProj H 1 :=
    fun j ↦ rankOneGrassmannProj (b (e j) : H) (hb_ne j)
  refine ⟨Q, ?_⟩
  rw [starProj_ext_projRange, val_projISupS, ContinuousLinearMap.projRange_projISup,
    val_one_starProj, ContinuousLinearMap.projRange_one, iSup_sum,
    ← ContinuousLinearMap.projRange_projISup, ← val_projISupS,
    ← U.sup_orthogonal_of_hasOrthogonalProjection]
  congr 1
  refine le_antisymm (iSup_le fun j ↦ ?_) ?_
  · rw [Sum.elim_inr, val_rankOneGrassmannProj, val_rankOneStarProj,
      ContinuousLinearMap.projRange_spanSingletonProj, Submodule.span_singleton_le_iff_mem]
    exact (b (e j)).2
  · intro x hx
    have hrepr : (⟨x, hx⟩ : Uᗮ) = ∑ r, ⟪b r, (⟨x, hx⟩ : Uᗮ)⟫_ℂ • b r :=
      (b.sum_repr' ⟨x, hx⟩).symm
    have hx_sum : x = ∑ j : Fin (Module.finrank ℂ H - k),
        ⟪b (e j), (⟨x, hx⟩ : Uᗮ)⟫_ℂ • (b (e j) : H) := by
      have hv := congrArg (Uᗮ.subtype : Uᗮ →ₗ[ℂ] H) hrepr
      simp only [Submodule.coe_subtype, map_sum, Submodule.coe_smul_of_tower] at hv
      conv_lhs => rw [hv]
      exact (Fintype.sum_equiv e (fun j ↦ ⟪b (e j), (⟨x, hx⟩ : Uᗮ)⟫_ℂ • (b (e j) : H))
        (fun r ↦ ⟪b r, (⟨x, hx⟩ : Uᗮ)⟫_ℂ • (b r : H)) (fun _ ↦ rfl)).symm
    rw [hx_sum]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.mem_iSup_of_mem j ?_
    rw [Sum.elim_inr, val_rankOneGrassmannProj, val_rankOneStarProj,
      ContinuousLinearMap.projRange_spanSingletonProj]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

private lemma projRank_left_eq_of_projISupS_sum_elim_eq_one {k : ℕ}
    (hk : k ≤ Module.finrank ℂ H) (P : Fin k → GrassmannProj H 1)
    (Q : Fin (Module.finrank ℂ H - k) → GrassmannProj H 1)
    (heq : projISupS (Sum.elim (fun i ↦ (P i).1) (fun j ↦ (Q j).1)) = 1) :
    (projISupS (fun i ↦ (P i).1)).1.projRank = k := by
  have hleP := projRank_projISupS_rankOne_le P
  have hleQ := projRank_projISupS_rankOne_le Q
  have hsup : (projISupS (fun i ↦ (P i).1)).1.projRange ⊔
      (projISupS (fun j ↦ (Q j).1)).1.projRange = ⊤ := by
    have hr := congrArg (fun R : StarProj H ↦ R.1.projRange) heq
    rwa [val_projISupS, ContinuousLinearMap.projRange_projISup, iSup_sum,
      ← ContinuousLinearMap.projRange_projISup, ← val_projISupS,
      ← ContinuousLinearMap.projRange_projISup, ← val_projISupS,
      val_one_starProj, ContinuousLinearMap.projRange_one] at hr
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq
    (projISupS (fun i ↦ (P i).1)).1.projRange (projISupS (fun j ↦ (Q j).1)).1.projRange
  rw [hsup, finrank_top, ← ContinuousLinearMap.projRank_def,
    ← ContinuousLinearMap.projRank_def] at hmod
  omega

/-- Forward direction of `\label{lem 4.2}` under `n`-tuple rank-one joint-spectrum shrinking:
if `r(P₁ ∨ ⋯ ∨ Pₖ) = k`, then `r(ϕ(P₁) ∨ ⋯ ∨ ϕ(Pₖ)) = k`. -/
theorem projRank_projISupS_map_eq_of_isJointSpectrumShrinkingRankOne
    {ϕ : GrassmannProj H 1 → GrassmannProj H 1}
    (hϕ : IsJointSpectrumShrinkingRankOne (Module.finrank ℂ H) ϕ)
    {k : ℕ} (hk : k ≤ Module.finrank ℂ H) (P : Fin k → GrassmannProj H 1)
    (hrank : (projISupS (fun i ↦ (P i).1)).1.projRank = k) :
    (projISupS (fun i ↦ (ϕ (P i)).1)).1.projRank = k := by
  obtain ⟨Q, hPQ⟩ := exists_compl_rankOne_of_projRank_eq hk P hrank
  let e : Fin k ⊕ Fin (Module.finrank ℂ H - k) ≃ Fin (Module.finrank ℂ H) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let R : Fin (Module.finrank ℂ H) → GrassmannProj H 1 := fun r ↦ Sum.elim P Q (e.symm r)
  have hR_sup : projISupS (fun r ↦ (R r).1) = 1 := by
    rw [starProj_ext_projRange, val_projISupS, ContinuousLinearMap.projRange_projISup,
      Equiv.iSup_comp (g := fun x ↦ (Sum.elim P Q x).1.1.projRange) e.symm]
    have hr := congrArg (fun Z : StarProj H ↦ Z.1.projRange) hPQ
    rwa [val_projISupS, ContinuousLinearMap.projRange_projISup,
      show (fun x ↦ (Sum.elim (fun i ↦ (P i).1) (fun j ↦ (Q j).1) x).1.projRange) =
        (fun x ↦ (Sum.elim P Q x).1.1.projRange) from funext fun x ↦ by cases x <;> rfl] at hr
  have hφR_sup := projISupS_map_eq_one_of_isJointSpectrumShrinkingRankOne hϕ hR_sup
  have hφPQ : projISupS (Sum.elim (fun i ↦ (ϕ (P i)).1) (fun j ↦ (ϕ (Q j)).1)) = 1 := by
    rw [starProj_ext_projRange, val_projISupS, ContinuousLinearMap.projRange_projISup]
    have hr := congrArg (fun Z : StarProj H ↦ Z.1.projRange) hφR_sup
    rw [val_projISupS, ContinuousLinearMap.projRange_projISup] at hr
    have hfun : (fun x ↦ (Sum.elim (fun i ↦ (ϕ (P i)).1) (fun j ↦ (ϕ (Q j)).1) x).1.projRange) =
        (fun x ↦ (Sum.elim (fun i ↦ ϕ (P i)) (fun j ↦ ϕ (Q j)) x).1.1.projRange) := by
      ext x; cases x <;> rfl
    rw [hfun, ← Equiv.iSup_comp
      (g := fun x ↦ (Sum.elim (fun i ↦ ϕ (P i)) (fun j ↦ ϕ (Q j)) x).1.1.projRange) e.symm]
    refine (iSup_congr fun r ↦ ?_).symm.trans hr
    dsimp only [R]
    cases e.symm r <;> rfl
  exact projRank_left_eq_of_projISupS_sum_elim_eq_one hk (fun i ↦ ϕ (P i)) (fun j ↦ ϕ (Q j)) hφPQ

/-- If `2 ≤ Module.finrank ℂ H`, any surjective map `ϕ : GrassmannProj H 1 → GrassmannProj H 1`
shrinking `n`-tuple rank-one joint spectra (`n = Module.finrank ℂ H`) is bijective. -/
theorem bijective_of_isJointSpectrumShrinkingRankOne
    {ϕ : GrassmannProj H 1 → GrassmannProj H 1} (hsurj : Function.Surjective ϕ)
    (hϕ : IsJointSpectrumShrinkingRankOne (Module.finrank ℂ H) ϕ) :
    Function.Bijective ϕ := by
  refine ⟨fun P Q hEq ↦ ?_, hsurj⟩
  by_contra hne
  have hP_ne_Q : P.1 ≠ Q.1 := fun h ↦ hne (Subtype.ext h)
  have hjoin2 : (projISupS (fun i : Fin 2 ↦ (![P, Q] i).1)).1.projRank = 2 := by
    have hsup : projISupS (fun i : Fin 2 ↦ (![P, Q] i).1) = projJoinS P.1 Q.1 := by
      rw [starProj_ext_projRange, val_projISupS, ContinuousLinearMap.projRange_projISup,
        val_projJoinS, ContinuousLinearMap.projRange_projJoin]
      refine le_antisymm (iSup_le fun i ↦ by fin_cases i <;> simp) ?_
      exact sup_le (le_iSup (fun i : Fin 2 ↦ (![P, Q] i).1.1.projRange) 0)
        (le_iSup (fun i : Fin 2 ↦ (![P, Q] i).1.1.projRange) 1)
    have hmeet0 : (projMeetS P.1 Q.1).1.projRank = 0 := by
      by_contra hpos
      have hge1 : 1 ≤ (projMeetS P.1 Q.1).1.projRank := Nat.pos_of_ne_zero hpos
      have hle1 : (projMeetS P.1 Q.1).1.projRank ≤ P.1.1.projRank :=
        Submodule.finrank_mono (starProj_le_iff_projRange_le.mp (projMeetS_le_left P.1 Q.1))
      rw [P.2] at hle1
      have hmP := eq_of_le_of_projRank_eq (projMeetS_le_left P.1 Q.1)
        (by omega : _ = P.1.1.projRank)
      have hmQ := eq_of_le_of_projRank_eq (projMeetS_le_right P.1 Q.1)
        (by omega : _ = Q.1.1.projRank)
      exact hP_ne_Q (hmP.symm.trans hmQ)
    have hmod := projRank_projJoinS_add_projRank_projMeetS P.1 Q.1
    rw [← hsup, P.2, Q.2, hmeet0] at hmod; omega
  have h2_le : 2 ≤ Module.finrank ℂ H := by
    have hle := ContinuousLinearMap.projRank_le_finrank
      (projISupS (fun i : Fin 2 ↦ (![P, Q] i).1)).1
    omega
  have himg2 := projRank_projISupS_map_eq_of_isJointSpectrumShrinkingRankOne hϕ h2_le ![P, Q] hjoin2
  have himg_le1 : (projISupS (fun i : Fin 2 ↦ (ϕ (![P, Q] i)).1)).1.projRank ≤ 1 := by
    have hsup1 : projISupS (fun i : Fin 2 ↦ (ϕ (![P, Q] i)).1) = (ϕ P).1 := by
      rw [starProj_ext_projRange, val_projISupS, ContinuousLinearMap.projRange_projISup]
      refine le_antisymm (iSup_le fun i ↦ by fin_cases i <;> simp [hEq]) ?_
      exact le_iSup (fun i : Fin 2 ↦ (ϕ (![P, Q] i)).1.1.projRange) 0
    rw [hsup1, (ϕ P).2]
  omega

/-- Any surjective map `ϕ : GrassmannProj H 1 → GrassmannProj H 1` preserving `n`-tuple rank-one
joint spectra (`n = Module.finrank ℂ H`) is bijective. -/
theorem bijective_of_isJointSpectrumPreservingRankOne
    {ϕ : GrassmannProj H 1 → GrassmannProj H 1} (hsurj : Function.Surjective ϕ)
    (hϕ : IsJointSpectrumPreservingRankOne (Module.finrank ℂ H) ϕ) :
    Function.Bijective ϕ :=
  bijective_of_isJointSpectrumShrinkingRankOne hsurj hϕ.isJointSpectrumShrinkingRankOne

/-- Bundled equivalence `GrassmannProj H 1 ≃ GrassmannProj H 1` for a surjective `n`-tuple
rank-one joint-spectrum preserving map. -/
@[expose] noncomputable def rankOnePreservingEquiv
    {ϕ : GrassmannProj H 1 → GrassmannProj H 1} (hsurj : Function.Surjective ϕ)
    (hϕ : IsJointSpectrumPreservingRankOne (Module.finrank ℂ H) ϕ) :
    GrassmannProj H 1 ≃ GrassmannProj H 1 :=
  Equiv.ofBijective ϕ (bijective_of_isJointSpectrumPreservingRankOne hsurj hϕ)

/-- For any `k ≤ Module.finrank ℂ H` and `P : Fin k → GrassmannProj H 1`, a surjective `n`-tuple
rank-one joint-spectrum preserving map `ϕ` satisfies
`r(ϕ(P₁) ∨ ⋯ ∨ ϕ(Pₖ)) = k ↔ r(P₁ ∨ ⋯ ∨ Pₖ) = k`. -/
theorem projRank_projISupS_map_eq_iff_of_isJointSpectrumPreservingRankOne
    {ϕ : GrassmannProj H 1 → GrassmannProj H 1} (hsurj : Function.Surjective ϕ)
    (hϕ : IsJointSpectrumPreservingRankOne (Module.finrank ℂ H) ϕ)
    {k : ℕ} (hk : k ≤ Module.finrank ℂ H) (P : Fin k → GrassmannProj H 1) :
    (projISupS (fun i ↦ (ϕ (P i)).1)).1.projRank = k ↔
      (projISupS (fun i ↦ (P i).1)).1.projRank = k := by
  let e := rankOnePreservingEquiv hsurj hϕ
  have hϕ_symm : IsJointSpectrumPreservingRankOne (Module.finrank ℂ H) e.symm :=
    hϕ.symm_of_equiv e
  refine ⟨fun h ↦ ?_,
    projRank_projISupS_map_eq_of_isJointSpectrumShrinkingRankOne
      hϕ.isJointSpectrumShrinkingRankOne hk P⟩
  have hback := projRank_projISupS_map_eq_of_isJointSpectrumShrinkingRankOne
    hϕ_symm.isJointSpectrumShrinkingRankOne hk (fun i ↦ ϕ (P i)) h
  have hid : (fun i ↦ (e.symm (ϕ (P i))).1) = (fun i ↦ (P i).1) :=
    funext fun i ↦ congrArg Subtype.val (e.symm_apply_apply (P i))
  change (projISupS (fun i ↦ (e.symm (ϕ (P i))).1)).1.projRank = k at hback
  rwa [hid] at hback

/-- Lower rank bound under `n`-tuple rank-one joint-spectrum shrinking: for any `m : ℕ` and
`P : Fin m → GrassmannProj H 1`, `r(P₁ ∨ ⋯ ∨ Pₘ) ≤ r(ϕ(P₁) ∨ ⋯ ∨ ϕ(Pₘ))`. -/
theorem projRank_le_projRank_projISupS_map_of_isJointSpectrumShrinkingRankOne
    {ϕ : GrassmannProj H 1 → GrassmannProj H 1}
    (hϕ : IsJointSpectrumShrinkingRankOne (Module.finrank ℂ H) ϕ)
    {m : ℕ} (P : Fin m → GrassmannProj H 1) :
    (projISupS (fun i ↦ (P i).1)).1.projRank ≤
      (projISupS (fun i ↦ (ϕ (P i)).1)).1.projRank := by
  set s := (projISupS (fun i ↦ (P i).1)).1.projRank
  have hs_le : s ≤ Module.finrank ℂ H := ContinuousLinearMap.projRank_le_finrank _
  have hv_ex : ∀ i : Fin m, ∃ v : H, v ≠ 0 ∧ (P i).1.1 = ContinuousLinearMap.spanSingletonProj v :=
    fun i ↦ (P i).1.2.projRank_eq_one_iff.mp (P i).2
  choose v _ hvP using hv_ex
  have hv_range : ∀ i : Fin m, (P i).1.1.projRange = ℂ ∙ v i := fun i ↦ by
    rw [hvP i, ContinuousLinearMap.projRange_spanSingletonProj]
  obtain ⟨t, _, hli, hspan⟩ := exists_linearIndependent_subfinset v Finset.univ
  have hspan_eq : Submodule.span ℂ (v '' (t : Set (Fin m))) =
      (projISupS (fun i ↦ (P i).1)).1.projRange := by
    rw [hspan, val_projISupS, ContinuousLinearMap.projRange_projISup, Finset.coe_univ,
      Set.image_univ]
    simp only [hv_range, ← Submodule.span_range_eq_iSup]
  have ht_card : t.card = s := by
    have hd : Module.finrank ℂ (Submodule.span ℂ (v '' (t : Set (Fin m)))) = s := by
      rw [hspan_eq, ← ContinuousLinearMap.projRank_def]
    have hr : Set.range (fun i : t ↦ v i.1) = v '' (t : Set (Fin m)) := by ext x; simp
    rw [← hr, finrank_span_eq_card hli, Fintype.card_coe] at hd
    exact hd
  have hcard_t : Fintype.card t = s := by rw [Fintype.card_coe]; exact ht_card
  let ec : Fin s ≃ t := (finCongr hcard_t.symm).trans (Fintype.equivFin t).symm
  let idx : Fin s → Fin m := fun j ↦ (ec j).1
  have hidx_li : LinearIndependent ℂ (fun j : Fin s ↦ v (idx j)) :=
    (linearIndependent_equiv ec).mpr hli
  have hidx_rank : (projISupS (fun j : Fin s ↦ (P (idx j)).1)).1.projRank = s := by
    rw [ContinuousLinearMap.projRank_def, val_projISupS, ContinuousLinearMap.projRange_projISup]
    have hr : (⨆ i : Fin s, (P (idx i)).1.1.projRange) =
        Submodule.span ℂ (Set.range (fun j : Fin s ↦ v (idx j))) := by
      rw [Submodule.span_range_eq_iSup]
      exact iSup_congr fun j ↦ hv_range (idx j)
    rw [hr, finrank_span_eq_card hidx_li, Fintype.card_fin]
  have himg_rank := projRank_projISupS_map_eq_of_isJointSpectrumShrinkingRankOne hϕ hs_le
    (fun j : Fin s ↦ P (idx j)) hidx_rank
  have hle_sup : projISupS (fun j : Fin s ↦ (ϕ (P (idx j))).1) ≤
      projISupS (fun i : Fin m ↦ (ϕ (P i)).1) :=
    projISupS_le_iff.mpr fun j ↦ le_projISupS (fun i ↦ (ϕ (P i)).1) (idx j)
  rw [← himg_rank]
  exact Submodule.finrank_mono (starProj_le_iff_projRange_le.mp hle_sup)

/-- Rank invariance on finite joins of rank-one projections: for any
surjective `n`-tuple rank-one joint-spectrum preserving map `ϕ` (`n = Module.finrank ℂ H`),
`r(ϕ(P₁) ∨ ⋯ ∨ ϕ(Pₘ)) = r(P₁ ∨ ⋯ ∨ Pₘ)`. -/
theorem projRank_projISupS_map_eq_of_isJointSpectrumPreservingRankOne
    {ϕ : GrassmannProj H 1 → GrassmannProj H 1} (hsurj : Function.Surjective ϕ)
    (hϕ : IsJointSpectrumPreservingRankOne (Module.finrank ℂ H) ϕ)
    {m : ℕ} (P : Fin m → GrassmannProj H 1) :
    (projISupS (fun i ↦ (ϕ (P i)).1)).1.projRank =
      (projISupS (fun i ↦ (P i).1)).1.projRank := by
  let e := rankOnePreservingEquiv hsurj hϕ
  have hϕ_symm : IsJointSpectrumPreservingRankOne (Module.finrank ℂ H) e.symm :=
    hϕ.symm_of_equiv e
  refine le_antisymm ?_
    (projRank_le_projRank_projISupS_map_of_isJointSpectrumShrinkingRankOne
      hϕ.isJointSpectrumShrinkingRankOne P)
  have hback := projRank_le_projRank_projISupS_map_of_isJointSpectrumShrinkingRankOne
    hϕ_symm.isJointSpectrumShrinkingRankOne (fun i ↦ ϕ (P i))
  have hid : (fun i ↦ (e.symm (ϕ (P i))).1) = (fun i ↦ (P i).1) :=
    funext fun i ↦ congrArg Subtype.val (e.symm_apply_apply (P i))
  change (projISupS (fun i ↦ (ϕ (P i)).1)).1.projRank ≤
    (projISupS (fun i ↦ (e.symm (ϕ (P i))).1)).1.projRank at hback
  rwa [hid] at hback

private def prependTuple {α : Type*} {k : ℕ} (x : α) (f : Fin k → α) : Fin (k + 1) → α :=
  fun j ↦ if hj : j.1 = 0 then x else f ⟨j.1 - 1, by omega⟩

private lemma projISupS_prependTuple_eq_iff_le {k : ℕ} (P : StarProj H) (Q : Fin k → StarProj H) :
    projISupS (prependTuple P Q) = projISupS Q ↔ P ≤ projISupS Q := by
  refine ⟨fun h ↦ ?_, fun hle ↦ le_antisymm ?_ ?_⟩
  · have h0 : prependTuple P Q ⟨0, Nat.zero_lt_succ k⟩ = P := dite_eq_left rfl
    rw [← h, ← h0]
    exact le_projISupS (prependTuple P Q) ⟨0, Nat.zero_lt_succ k⟩
  · rw [projISupS_le_iff]
    intro j
    dsimp only [prependTuple]
    split_ifs
    · exact hle
    · exact le_projISupS Q _
  · rw [projISupS_le_iff]
    intro i
    have hi : prependTuple P Q i.succ = Q i := by
      dsimp only [prependTuple]
      rw [dite_eq_right (by simp)]
      rfl
    rw [← hi]
    exact le_projISupS (prependTuple P Q) i.succ

/-- Order preservation and reflection on finite joins of rank-one projections:
for any surjective `n`-tuple rank-one joint-spectrum preserving map `ϕ` (`n = Module.finrank ℂ H`),
`ϕ(P) ≤ ϕ(Q₁) ∨ ⋯ ∨ ϕ(Qₖ) ↔ P ≤ Q₁ ∨ ⋯ ∨ Qₖ`. -/
theorem le_projISupS_map_iff_of_isJointSpectrumPreservingRankOne
    {ϕ : GrassmannProj H 1 → GrassmannProj H 1} (hsurj : Function.Surjective ϕ)
    (hϕ : IsJointSpectrumPreservingRankOne (Module.finrank ℂ H) ϕ)
    {k : ℕ} (P : GrassmannProj H 1) (Q : Fin k → GrassmannProj H 1) :
    (ϕ P).1 ≤ projISupS (fun i ↦ (ϕ (Q i)).1) ↔ P.1 ≤ projISupS (fun i ↦ (Q i).1) := by
  let PQ : Fin (k + 1) → GrassmannProj H 1 := prependTuple P Q
  have hcons_map : (fun j : Fin (k + 1) ↦ (ϕ (PQ j)).1) =
      prependTuple (ϕ P).1 (fun i ↦ (ϕ (Q i)).1) := by
    ext j; dsimp only [PQ, prependTuple]; split_ifs <;> rfl
  have hcons_src : (fun j : Fin (k + 1) ↦ (PQ j).1) =
      prependTuple P.1 (fun i ↦ (Q i).1) := by
    ext j; dsimp only [PQ, prependTuple]; split_ifs <;> rfl
  have hr1 := projRank_projISupS_map_eq_of_isJointSpectrumPreservingRankOne hsurj hϕ PQ
  have hr2 := projRank_projISupS_map_eq_of_isJointSpectrumPreservingRankOne hsurj hϕ Q
  rw [hcons_map, hcons_src] at hr1
  rw [← projISupS_prependTuple_eq_iff_le, ← projISupS_prependTuple_eq_iff_le]
  constructor
  · intro hEq
    have hrank : (projISupS (prependTuple P.1 (fun i ↦ (Q i).1))).1.projRank =
        (projISupS (fun i ↦ (Q i).1)).1.projRank := by
      rw [← hr1, ← hr2, hEq]
    have hle : projISupS (fun i ↦ (Q i).1) ≤ projISupS (prependTuple P.1 (fun i ↦ (Q i).1)) := by
      rw [projISupS_le_iff]
      intro i
      have hi : prependTuple P.1 (fun r ↦ (Q r).1) i.succ = (Q i).1 := by
        dsimp only [prependTuple]; rw [dite_eq_right (by simp)]; rfl
      rw [← hi]
      exact le_projISupS (prependTuple P.1 (fun r ↦ (Q r).1)) i.succ
    exact (eq_of_le_of_projRank_eq hle hrank.symm).symm
  · intro hEq
    have hrank : (projISupS (prependTuple (ϕ P).1 (fun i ↦ (ϕ (Q i)).1))).1.projRank =
        (projISupS (fun i ↦ (ϕ (Q i)).1)).1.projRank := by
      rw [hr1, hr2, hEq]
    have hle : projISupS (fun i ↦ (ϕ (Q i)).1) ≤
        projISupS (prependTuple (ϕ P).1 (fun i ↦ (ϕ (Q i)).1)) := by
      rw [projISupS_le_iff]
      intro i
      have hi : prependTuple (ϕ P).1 (fun r ↦ (ϕ (Q r)).1) i.succ = (ϕ (Q i)).1 := by
        dsimp only [prependTuple]; rw [dite_eq_right (by simp)]; rfl
      rw [← hi]
      exact le_projISupS (prependTuple (ϕ P).1 (fun r ↦ (ϕ (Q r)).1)) i.succ
    exact (eq_of_le_of_projRank_eq hle hrank.symm).symm

/-- Equality preservation and reflection for finite joins of rank-one projections:
`ϕ(E₁) ∨ ⋯ ∨ ϕ(Eₗ) = ϕ(F₁) ∨ ⋯ ∨ ϕ(Fₘ) ↔ E₁ ∨ ⋯ ∨ Eₗ = F₁ ∨ ⋯ ∨ Fₘ`. -/
theorem projISupS_map_eq_iff_of_isJointSpectrumPreservingRankOne
    {ϕ : GrassmannProj H 1 → GrassmannProj H 1} (hsurj : Function.Surjective ϕ)
    (hϕ : IsJointSpectrumPreservingRankOne (Module.finrank ℂ H) ϕ)
    {l m : ℕ} (E : Fin l → GrassmannProj H 1) (F : Fin m → GrassmannProj H 1) :
    projISupS (fun i ↦ (ϕ (E i)).1) = projISupS (fun j ↦ (ϕ (F j)).1) ↔
      projISupS (fun i ↦ (E i).1) = projISupS (fun j ↦ (F j).1) := by
  constructor
  · intro hEq
    refine le_antisymm (projISupS_le_iff.mpr fun i ↦ ?_) (projISupS_le_iff.mpr fun j ↦ ?_)
    · rw [← le_projISupS_map_iff_of_isJointSpectrumPreservingRankOne hsurj hϕ, ← hEq]
      exact le_projISupS (fun r ↦ (ϕ (E r)).1) i
    · rw [← le_projISupS_map_iff_of_isJointSpectrumPreservingRankOne hsurj hϕ, hEq]
      exact le_projISupS (fun r ↦ (ϕ (F r)).1) j
  · intro hEq
    refine le_antisymm (projISupS_le_iff.mpr fun i ↦ ?_) (projISupS_le_iff.mpr fun j ↦ ?_)
    · rw [le_projISupS_map_iff_of_isJointSpectrumPreservingRankOne hsurj hϕ, ← hEq]
      exact le_projISupS (fun r ↦ (E r).1) i
    · rw [le_projISupS_map_iff_of_isJointSpectrumPreservingRankOne hsurj hϕ, hEq]
      exact le_projISupS (fun r ↦ (F r).1) j

/-! ### Part 4: Extension to `StarProj H` and Theorem 1.3 -/

private lemma exists_rankOne_iSup_decomp (P : StarProj H) :
    ∃ (k : ℕ) (R : Fin k → GrassmannProj H 1), P = projISupS (fun i ↦ (R i).1) := by
  obtain ⟨Qraw, hQproj, hQrank, hQorth, hPsum⟩ := P.2.exists_sum_rankOneProj
  refine ⟨P.1.projRank, fun i ↦ ⟨⟨Qraw i, hQproj i⟩, hQrank i⟩, starProj_ext ?_⟩
  exact hPsum.trans (IsStarProjection.projISup_eq_sum_of_pairwise_mul_eq_zero hQproj hQorth).symm

/-- Extension of a map `ϕ : GrassmannProj H 1 → GrassmannProj H 1` to all orthogonal projections
`StarProj H`, sending `P = R₁ ∨ ⋯ ∨ Rₖ` to `ϕ(R₁) ∨ ⋯ ∨ ϕ(Rₖ)`. -/
noncomputable def extendRankOneMap (ϕ : GrassmannProj H 1 → GrassmannProj H 1)
    (P : StarProj H) : StarProj H :=
  let h := exists_rankOne_iSup_decomp P
  let R := Classical.choose (Classical.choose_spec h)
  projISupS (fun i ↦ (ϕ (R i)).1)

section ExtendRankOneProps

/-- For any finite rank-one family `Q : Fin m → GrassmannProj H 1`,
`extendRankOneMap ϕ (⨆ i, Q i) = ⨆ i, ϕ(Q i)`. -/
theorem extendRankOneMap_projISupS {ϕ : GrassmannProj H 1 → GrassmannProj H 1}
    (hsurj : Function.Surjective ϕ)
    (hϕ : IsJointSpectrumPreservingRankOne (Module.finrank ℂ H) ϕ)
    {m : ℕ} (Q : Fin m → GrassmannProj H 1) :
    extendRankOneMap ϕ (projISupS (fun i ↦ (Q i).1)) = projISupS (fun i ↦ (ϕ (Q i)).1) := by
  dsimp only [extendRankOneMap]
  let h := exists_rankOne_iSup_decomp (projISupS (fun i ↦ (Q i).1))
  have hspec := Classical.choose_spec (Classical.choose_spec h)
  exact (projISupS_map_eq_iff_of_isJointSpectrumPreservingRankOne hsurj hϕ _ Q).mpr hspec.symm

/-- `extendRankOneMap ϕ` restricts on `GrassmannProj H 1` to `ϕ`. -/
theorem extendRankOneMap_rankOne {ϕ : GrassmannProj H 1 → GrassmannProj H 1}
    (hsurj : Function.Surjective ϕ)
    (hϕ : IsJointSpectrumPreservingRankOne (Module.finrank ℂ H) ϕ)
    (P : GrassmannProj H 1) :
    extendRankOneMap ϕ P.1 = (ϕ P).1 := by
  have hP : P.1 = projISupS (fun _ : Fin 1 ↦ P.1) := by
    rw [starProj_ext_projRange]; simp
  have himg : projISupS (fun _ : Fin 1 ↦ (ϕ P).1) = (ϕ P).1 := by
    rw [starProj_ext_projRange]; simp
  rw [hP, extendRankOneMap_projISupS hsurj hϕ (fun _ : Fin 1 ↦ P), himg]

/-- `extendRankOneMap ϕ 0 = 0`. -/
theorem extendRankOneMap_zero {ϕ : GrassmannProj H 1 → GrassmannProj H 1}
    (hsurj : Function.Surjective ϕ)
    (hϕ : IsJointSpectrumPreservingRankOne (Module.finrank ℂ H) ϕ) :
    extendRankOneMap ϕ 0 = 0 := by
  have h0 : (0 : StarProj H) = projISupS (fun i : Fin 0 ↦ (Fin.elim0 i : GrassmannProj H 1).1) := by
    rw [starProj_ext_projRange]; simp
  rw [h0, extendRankOneMap_projISupS hsurj hϕ (fun i : Fin 0 ↦ Fin.elim0 i)]
  rw [starProj_ext_projRange]; simp

/-- `extendRankOneMap ϕ 1 = 1`. -/
theorem extendRankOneMap_one {ϕ : GrassmannProj H 1 → GrassmannProj H 1}
    (hsurj : Function.Surjective ϕ)
    (hϕ : IsJointSpectrumPreservingRankOne (Module.finrank ℂ H) ϕ) :
    extendRankOneMap ϕ 1 = 1 := by
  obtain ⟨k, R, h1⟩ := exists_rankOne_iSup_decomp (1 : StarProj H)
  rw [h1, extendRankOneMap_projISupS hsurj hϕ R]
  have hr := projRank_projISupS_map_eq_of_isJointSpectrumPreservingRankOne hsurj hϕ R
  rw [← h1, val_one_starProj, ContinuousLinearMap.projRank_one] at hr
  have h1_eq : projISupS (fun i ↦ (ϕ (R i)).1) = 1 :=
    (projRank_eq_finrank_iff_starProj _).mp hr
  exact h1_eq.trans h1

/-- `extendRankOneMap ϕ` preserves projection rank. -/
theorem projRank_extendRankOneMap {ϕ : GrassmannProj H 1 → GrassmannProj H 1}
    (hsurj : Function.Surjective ϕ)
    (hϕ : IsJointSpectrumPreservingRankOne (Module.finrank ℂ H) ϕ)
    (P : StarProj H) :
    (extendRankOneMap ϕ P).1.projRank = P.1.projRank := by
  obtain ⟨k, R, hP⟩ := exists_rankOne_iSup_decomp P
  rw [hP, extendRankOneMap_projISupS hsurj hϕ R]
  exact projRank_projISupS_map_eq_of_isJointSpectrumPreservingRankOne hsurj hϕ R

/-- `extendRankOneMap ϕ` preserves binary joins `P ∨ Q`. -/
theorem extendRankOneMap_projJoinS {ϕ : GrassmannProj H 1 → GrassmannProj H 1}
    (hsurj : Function.Surjective ϕ)
    (hϕ : IsJointSpectrumPreservingRankOne (Module.finrank ℂ H) ϕ)
    (P Q : StarProj H) :
    extendRankOneMap ϕ (projJoinS P Q) =
      projJoinS (extendRankOneMap ϕ P) (extendRankOneMap ϕ Q) := by
  obtain ⟨k, R, hP⟩ := exists_rankOne_iSup_decomp P
  obtain ⟨l, S, hQ⟩ := exists_rankOne_iSup_decomp Q
  let e : Fin k ⊕ Fin l ≃ Fin (k + l) := finSumFinEquiv
  let T : Fin (k + l) → GrassmannProj H 1 := fun r ↦ Sum.elim R S (e.symm r)
  have hPQ : projJoinS P Q = projISupS (fun r ↦ (T r).1) := by
    rw [hP, hQ, starProj_ext_projRange, val_projJoinS, ContinuousLinearMap.projRange_projJoin,
      val_projISupS, ContinuousLinearMap.projRange_projISup, val_projISupS,
      ContinuousLinearMap.projRange_projISup, val_projISupS, ContinuousLinearMap.projRange_projISup,
      Equiv.iSup_comp (g := fun x ↦ (Sum.elim R S x).1.1.projRange) e.symm, iSup_sum]
    rfl
  rw [hPQ, extendRankOneMap_projISupS hsurj hϕ T, hP, hQ,
    extendRankOneMap_projISupS hsurj hϕ R, extendRankOneMap_projISupS hsurj hϕ S]
  rw [starProj_ext_projRange, val_projJoinS, ContinuousLinearMap.projRange_projJoin,
    val_projISupS, ContinuousLinearMap.projRange_projISup, val_projISupS,
    ContinuousLinearMap.projRange_projISup, val_projISupS, ContinuousLinearMap.projRange_projISup]
  have hfun : (fun i ↦ (ϕ (T i)).1.1.projRange) =
      (fun i ↦ (Sum.elim (fun a ↦ ϕ (R a)) (fun b ↦ ϕ (S b)) (e.symm i)).1.1.projRange) := by
    ext i; dsimp only [T]; rcases e.symm i with a | b <;> rfl
  rw [hfun, Equiv.iSup_comp
    (g := fun x ↦ (Sum.elim (fun a ↦ ϕ (R a)) (fun b ↦ ϕ (S b)) x).1.1.projRange) e.symm,
    iSup_sum]
  rfl

/-- `extendRankOneMap ϕ` is bijective on `StarProj H`. -/
theorem extendRankOneMap_bijective {ϕ : GrassmannProj H 1 → GrassmannProj H 1}
    (hsurj : Function.Surjective ϕ)
    (hϕ : IsJointSpectrumPreservingRankOne (Module.finrank ℂ H) ϕ) :
    Function.Bijective (extendRankOneMap ϕ) := by
  let e := rankOnePreservingEquiv hsurj hϕ
  refine ⟨fun P Q hEq ↦ ?_, fun R ↦ ?_⟩
  · obtain ⟨k, A, hP⟩ := exists_rankOne_iSup_decomp P
    obtain ⟨l, B, hQ⟩ := exists_rankOne_iSup_decomp Q
    rw [hP, hQ, extendRankOneMap_projISupS hsurj hϕ A,
      extendRankOneMap_projISupS hsurj hϕ B] at hEq
    rw [hP, hQ]
    exact (projISupS_map_eq_iff_of_isJointSpectrumPreservingRankOne hsurj hϕ A B).mp hEq
  · obtain ⟨k, B, hR⟩ := exists_rankOne_iSup_decomp R
    refine ⟨projISupS (fun i ↦ (e.symm (B i)).1), ?_⟩
    rw [extendRankOneMap_projISupS hsurj hϕ (fun i ↦ e.symm (B i)), hR]
    exact congrArg (fun f : Fin k → StarProj H ↦ projISupS f)
      (funext fun i ↦ congrArg Subtype.val (e.apply_symm_apply (B i)))

/-- `extendRankOneMap ϕ` preserves the joint spectrum of any pair of orthogonal projections on
`H`. -/
theorem isJointSpectrumPreserving_two_extendRankOneMap {ϕ : GrassmannProj H 1 → GrassmannProj H 1}
    (hsurj : Function.Surjective ϕ)
    (hϕ : IsJointSpectrumPreservingRankOne (Module.finrank ℂ H) ϕ) :
    IsJointSpectrumPreserving 2 (extendRankOneMap ϕ) := by
  rw [isJointSpectrumPreserving_two_iff]
  intro P Q
  by_cases hnt : Nontrivial H
  · let Ψ := extendRankOneMap ϕ
    have hinj := (extendRankOneMap_bijective hsurj hϕ).1
    have h1_iff : ∀ R : StarProj H, (Ψ R).1 = 1 ↔ R.1 = 1 := fun R ↦ by
      rw [← val_one_starProj, ← starProj_ext_iff, ← starProj_ext_iff]
      have hΨ1 : Ψ 1 = 1 := extendRankOneMap_one hsurj hϕ
      exact ⟨fun h ↦ hinj (h.trans hΨ1.symm), fun h ↦ by rw [h, hΨ1]⟩
    refine (Ψ P).2.jointSpectrum_pair_eq_of_iff (Ψ Q).2 P.2 Q.2 (h1_iff P) (h1_iff Q)
      (by
        change (projJoinS (Ψ P) (Ψ Q)).1 = 1 ↔ (projJoinS P Q).1 = 1
        rw [← extendRankOneMap_projJoinS hsurj hϕ P Q]
        exact h1_iff (projJoinS P Q))
      (fun hjoin ↦ ?_)
    have hj_val : (projJoinS (Ψ P) (Ψ Q)).1 = 1 := hjoin
    have hjoin' : projJoinS (Ψ P) (Ψ Q) = 1 := starProj_ext hj_val
    have hjoinS : projJoinS P Q = 1 := by
      rw [← extendRankOneMap_projJoinS hsurj hϕ P Q] at hj_val
      exact starProj_ext ((h1_iff (projJoinS P Q)).mp hj_val)
    have hm1 := projRank_projJoinS_add_projRank_projMeetS (Ψ P) (Ψ Q)
    have hm2 := projRank_projJoinS_add_projRank_projMeetS P Q
    rw [hjoin', val_one_starProj, ContinuousLinearMap.projRank_one,
      projRank_extendRankOneMap hsurj hϕ P, projRank_extendRankOneMap hsurj hϕ Q] at hm1
    rw [hjoinS, val_one_starProj, ContinuousLinearMap.projRank_one] at hm2
    change (projMeetS (Ψ P) (Ψ Q)).1 = 0 ↔ (projMeetS P Q).1 = 0
    rw [← val_zero_starProj, ← starProj_ext_iff, ← starProj_ext_iff,
      ← projRank_eq_zero_iff_starProj, ← projRank_eq_zero_iff_starProj]
    omega
  · have hsub : Subsingleton H := not_nontrivial_iff_subsingleton.mp hnt
    have hu : ∀ T : H →L[ℂ] H, IsUnit T :=
      fun T ↦ ⟨⟨T, T, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, rfl⟩
    ext c; simp only [Algebra.mem_jointSpectrum_iff]
    exact not_congr ⟨fun _ ↦ hu _, fun _ ↦ hu _⟩

end ExtendRankOneProps

/-! ### Part 5: Theorem 1.3 -/

/-- Main characterization of surjective `n`-tuple rank-one joint-spectrum preserving maps on
`GrassmannProj H 1` (`3 ≤ n = Module.finrank ℂ H`): `ϕ` preserves the
joint spectrum of any `n` rank-one projections if and only if there exist an orthonormal basis `α`,
a basis `β`, and a ring automorphism `f : ℂ ≃+* ℂ` such that
`(ϕ P)(H) = {semilinearBasisEquiv α β f (P ξ) | ξ ∈ H}` for all `P : GrassmannProj H 1`. -/
theorem tfae_rankOne_of_surjective_finrank_ge_three (hn : 3 ≤ Module.finrank ℂ H)
    {ϕ : GrassmannProj H 1 → GrassmannProj H 1} (hsurj : Function.Surjective ϕ) :
    [ IsJointSpectrumPreservingRankOne (Module.finrank ℂ H) ϕ,
      ∃ (α : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H)
        (β : Module.Basis (Fin (Module.finrank ℂ H)) ℂ H) (f : ℂ ≃+* ℂ),
        ∀ P : GrassmannProj H 1,
          ((ϕ P).1.1.projRange : Set H) =
            {y : H | ∃ ξ : H, semilinearBasisEquiv α β f (P.1.1 ξ) = y} ].TFAE := by
  tfae_have 1 → 2 := by
    intro h
    obtain ⟨α, β, f, hΨ⟩ := exists_semilinear_basis_data_of_isJointSpectrumPreserving_two hn
      (extendRankOneMap_bijective hsurj h).2
      (isJointSpectrumPreserving_two_extendRankOneMap hsurj h)
    refine ⟨α, β, f, fun P ↦ ?_⟩
    have hP : (ϕ P).1 = inducedProjMap α β f P.1 :=
      (extendRankOneMap_rankOne hsurj h P).symm.trans (hΨ P.1)
    exact (eq_inducedProjMap_iff α β f P.1 (ϕ P).1).mp hP
  tfae_have 2 → 1 := by
    rintro ⟨α, β, f, hrange⟩
    have hϕ_eq : ∀ P : GrassmannProj H 1, (ϕ P).1 = inducedProjMap α β f P.1 :=
      fun P ↦ (eq_inducedProjMap_iff α β f P.1 (ϕ P).1).mpr (hrange P)
    intro P
    have hsup_iff : projISupS (fun i ↦ (ϕ (P i)).1) = 1 ↔ projISupS (fun i ↦ (P i).1) = 1 := by
      simp only [hϕ_eq, ← inducedProjMap_projISupS]
      exact ⟨fun h ↦ (inducedProjMap_bijective α β f).1 (h.trans (inducedProjMap_one α β f).symm),
        fun h ↦ by rw [h, inducedProjMap_one]⟩
    by_cases hsup : projISupS (fun i ↦ (P i).1) = 1
    · rw [jointSpectrum_rankOne_finrank_of_projISupS_eq_one (hsup_iff.mpr hsup),
        jointSpectrum_rankOne_finrank_of_projISupS_eq_one hsup]
    · have hsup' : projISupS (fun i ↦ (ϕ (P i)).1) ≠ 1 := fun h ↦ hsup (hsup_iff.mp h)
      rw [jointSpectrum_rankOne_finrank_of_projISupS_ne_one hsup',
        jointSpectrum_rankOne_finrank_of_projISupS_ne_one hsup]
  tfae_finish

/-- Operator-level `TFAE` characterization of surjective `n`-tuple rank-one joint-spectrum
preserving maps via `inducedRankOneProjMap α β f` when `3 ≤ Module.finrank ℂ H`. -/
theorem tfae_inducedRankOneProjMap_of_surjective_finrank_ge_three (hn : 3 ≤ Module.finrank ℂ H)
    {ϕ : GrassmannProj H 1 → GrassmannProj H 1} (hsurj : Function.Surjective ϕ) :
    [ IsJointSpectrumPreservingRankOne (Module.finrank ℂ H) ϕ,
      ∃ (α : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H)
        (β : Module.Basis (Fin (Module.finrank ℂ H)) ℂ H) (f : ℂ ≃+* ℂ),
        ∀ P : GrassmannProj H 1, ϕ P = inducedRankOneProjMap α β f P ].TFAE := by
  tfae_have 1 → 2 := by
    intro h
    have hiff := (tfae_rankOne_of_surjective_finrank_ge_three hn hsurj).out 1 2
    obtain ⟨α, β, f, hrange⟩ := hiff.mp h
    exact ⟨α, β, f, fun P ↦ grassmannProj_ext
      (congrArg Subtype.val ((eq_inducedProjMap_iff α β f P.1 (ϕ P).1).mpr (hrange P)))⟩
  tfae_have 2 → 1 := by
    rintro ⟨α, β, f, hϕ_eq⟩
    have hiff := (tfae_rankOne_of_surjective_finrank_ge_three hn hsurj).out 2 1
    exact hiff.mp ⟨α, β, f, fun P ↦ (eq_inducedProjMap_iff α β f P.1 (ϕ P).1).mp
      (congrArg Subtype.val (hϕ_eq P))⟩
  tfae_finish

end RankOneTupleBounds

end Papers.arxiv_2212_12895
