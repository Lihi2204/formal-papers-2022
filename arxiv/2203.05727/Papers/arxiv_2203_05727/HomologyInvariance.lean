module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamal K. Dey, Michał Lipiński, Marian
   Mrozek, Ryan Slechta, "Tracking Dynamical Features via Continuation and Persistence",
   arXiv:2203.05727, https://arxiv.org/abs/2203.05727v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05727.PushForward

/-!
# Acyclicity and Conley Index Invariance Under Index-Pair Inclusions

This module formalizes Lemma 23 and Theorem 24 of Dey, Lipiński, Mrozek, and Slechta
(`arXiv:2203.05727`, Section 5.2):

- **Acyclicity of invariant-free convex $\mathcal{V}$-compatible sets**: if $D \subseteq K$ is
  face-convex, $\mathcal{V}$-compatible, and satisfies $\mathrm{Inv}_{\mathcal{V}}(D) = \emptyset$
  on a finite simplicial complex $K$, then $H_k(\mathrm{cl}_K(D), \mathrm{mo}_K(D); \mathbb{F}) = 0$
  for all $k \ge 0$ (`subsingleton_relativeHomology_of_invPart_empty`).
- **Lemma 23 (`\label{lem:semi-equal_isomorphism}`, citing `[LKMW2020, Lemma 5.10]`)**: if
  $(P', E') \subseteq (P, E)$ are index pairs for the same isolated invariant set $S$ under
  $\mathcal{V}$ with $P' = P$ or $E' = E$, then the inclusion $(P', E') \hookrightarrow (P, E)$
  induces an $\mathbb{F}$-linear isomorphism
  $H_k(P', E'; \mathbb{F}) \xrightarrow{\cong} H_k(P, E; \mathbb{F})$ in every degree $k \ge 0$
  (`isIso_relativeHomologyMap_of_semiEqual`).
- **Theorem 24**: for any inclusion
  $(P', E') \subseteq (P, E)$ between index pairs for the same isolated invariant set $S$ under
  $\mathcal{V}$, the inclusion induces an $\mathbb{F}$-linear isomorphism
  $H_k(P', E'; \mathbb{F}) \xrightarrow{\cong} H_k(P, E; \mathbb{F})$ in every degree $k \ge 0$
  (`isIso_relativeHomologyMap_of_indexPair_subset`).

## Source correspondence

- `5general.tex` (Section 5.2): Lemma 23 and Theorem 24.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace Papers.arxiv_2203_05727

section HomologyInvariance

variable {ι : Type*} [LinearOrder ι] (K : AbstractSimplicialComplex ι) (𝔽 : Type*) [Field 𝔽]

private lemma not_isCritical_of_subset_invPart_empty
    {𝒱 : MultivectorField K} {D V : Set (Finset ι)}
    (hV : V ∈ 𝒱.parts) (hVD : V ⊆ D) (hemp : invPart K 𝔽 𝒱 D = ∅) :
    ¬ IsCritical K 𝔽 (𝒱.convex_of_mem hV) := by
  intro hcrit
  obtain ⟨σ, hσV⟩ := 𝒱.nonempty_of_mem hV
  have hσK : σ ∈ K.faces := (𝒱.convex_of_mem hV).1 hσV
  have hsol : IsSolution K 𝒱 K.faces (fun _ : ℤ ↦ σ) :=
    ⟨fun _ ↦ hσK, fun _ ↦ mem_mvMap_self K 𝒱 hσK⟩
  have hess : IsEssentialSolution K 𝔽 𝒱 (fun _ : ℤ ↦ σ) := by
    refine ⟨hsol, fun i _ hnc ↦ ?_⟩
    exfalso
    apply hnc
    convert hcrit using 2
    exact multivectorOf_eq_of_mem 𝒱 hV hσV
  have hmem : σ ∈ invPart K 𝔽 𝒱 D :=
    ⟨hVD hσV, fun _ ↦ σ, fun _ ↦ hVD hσV, hess, 0, rfl⟩
  rw [hemp] at hmem
  exact hmem

private lemma exists_source_multivector_of_invPart_empty
    {𝒱 : MultivectorField K} {D : Set (Finset ι)}
    (hDfin : D.Finite) (hDne : D.Nonempty)
    (hcomp : IsVCompatible K 𝒱 D) (hemp : invPart K 𝔽 𝒱 D = ∅) :
    ∃ V ∈ 𝒱.parts, V ⊆ D ∧ ∀ ⦃σ : Finset ι⦄, σ ∈ D \ V → ∀ ⦃τ : Finset ι⦄,
      τ ∈ mvMap K 𝒱 σ → τ ∉ V := by
  classical
  let backReach (σ : Finset ι) : Set (Finset ι) :=
    {τ ∈ D | ∃ (n : ℕ) (ρ : ℤ → Finset ι), IsPath K 𝒱 D n ρ ∧ ρ 0 = τ ∧ ρ n = σ}
  have hback_sub : ∀ σ : Finset ι, backReach σ ⊆ D := fun _ _ h ↦ h.1
  have hback_fin : ∀ σ : Finset ι, (backReach σ).Finite := fun σ ↦ hDfin.subset (hback_sub σ)
  have hback_mono : ∀ {α β : Finset ι}, α ∈ D → β ∈ D → β ∈ mvMap K 𝒱 α →
      backReach α ⊆ backReach β := by
    intro α β _ hβD hstep γ ⟨hγD, n, ρ, hρ, h0, hn⟩
    refine ⟨hγD, n + 1, fun i ↦ if i ≤ (n : ℤ) then ρ i else β, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro i hi0 hin1
      dsimp only
      by_cases hin : i ≤ (n : ℤ)
      · rw [ite_eq_left_iff.mpr fun h ↦ by lia]; exact hρ.1 i hi0 hin
      · rw [ite_eq_right_iff.mpr fun h ↦ by lia]; exact hβD
    · intro i hi0 hin1
      dsimp only
      by_cases hi1 : i + 1 ≤ (n : ℤ)
      · rw [ite_eq_left_iff.mpr fun h ↦ by lia, ite_eq_left_iff.mpr fun h ↦ by lia]
        exact hρ.2 i hi0 (by lia)
      · have hi_eq : i = (n : ℤ) := by lia
        subst hi_eq
        have h1 : (if (n : ℤ) + 1 ≤ (n : ℤ) then ρ ((n : ℤ) + 1) else β) = β :=
          ite_eq_right_iff.mpr fun h ↦ by lia
        have h2 : (if (n : ℤ) ≤ (n : ℤ) then ρ (n : ℤ) else β) = ρ (n : ℤ) :=
          ite_eq_left le_rfl
        rw [h1, h2, hn]
        exact hstep
    · simp [h0]
    · simp
  obtain ⟨σ₀, hσ₀D, hmin⟩ :=
    Set.Finite.exists_minimalFor (fun σ ↦ (backReach σ).ncard) D hDfin hDne
  have hσ₀K : σ₀ ∈ K.faces := hcomp.1 hσ₀D
  let V := multivectorOf 𝒱 σ₀
  refine ⟨V, multivectorOf_mem_parts 𝒱 hσ₀K, hcomp.2 hσ₀D, ?_⟩
  intro σ ⟨hσD, hσ_not_V⟩ τ hτσ τ_in_V
  have hτD : τ ∈ D := hcomp.2 hσ₀D τ_in_V
  have hτ_to_σ₀ : σ₀ ∈ mvMap K 𝒱 τ :=
    Or.inr (multivectorOf_symm 𝒱 hσ₀K τ_in_V)
  have hsub1 : backReach σ ⊆ backReach τ := hback_mono hσD hτD hτσ
  have hsub2 : backReach τ ⊆ backReach σ₀ := hback_mono hτD hσ₀D hτ_to_σ₀
  have hcard_le : (backReach σ).ncard ≤ (backReach σ₀).ncard :=
    Set.ncard_le_ncard (hsub1.trans hsub2) (hback_fin σ₀)
  have hcard_eq : (backReach σ).ncard = (backReach σ₀).ncard :=
    le_antisymm hcard_le (hmin hσD hcard_le)
  have hreach_eq : backReach σ = backReach σ₀ :=
    Set.eq_of_subset_of_ncard_le (hsub1.trans hsub2) (by omega) (hback_fin σ₀)
  have hσ₀_self : σ₀ ∈ backReach σ₀ :=
    ⟨hσ₀D, 0, fun _ ↦ σ₀, ⟨fun _ _ _ ↦ hσ₀D, fun i hi0 hi0' ↦ by lia⟩, rfl, rfl⟩
  rw [← hreach_eq] at hσ₀_self
  obtain ⟨_, n, ρ, hρ, h0, hn⟩ := hσ₀_self
  let L : ℕ := n + 2
  let γ : ℤ → Finset ι := fun j ↦
    if j ≤ (n : ℤ) then ρ j
    else if j = (n : ℤ) + 1 then τ
    else σ₀
  have hγD : ∀ j : ℤ, 0 ≤ j → j ≤ (L : ℤ) → γ j ∈ D := by
    intro j hj0 hjL
    dsimp [γ, L] at hjL ⊢
    split_ifs
    · exact hρ.1 j hj0 (by lia)
    · exact hτD
    · exact hσ₀D
  have hγ_step : ∀ j : ℤ, 0 ≤ j → j < (L : ℤ) → γ (j + 1) ∈ mvMap K 𝒱 (γ j) := by
    intro j hj0 hjL
    dsimp [L] at hjL
    by_cases hjn : j + 1 ≤ (n : ℤ)
    · dsimp [γ]
      rw [ite_eq_left_iff.mpr fun h ↦ by lia, ite_eq_left_iff.mpr fun h ↦ by lia]
      exact hρ.2 j hj0 (by lia)
    · by_cases hjn' : j = (n : ℤ)
      · subst hjn'
        have h1 : γ ((n : ℤ) + 1) = τ := by
          dsimp [γ]; rw [ite_eq_right_iff.mpr fun h ↦ by lia, ite_eq_left rfl]
        have h0' : γ n = ρ n := by simp [γ]
        rw [h1, h0', hn]
        exact hτσ
      · have hj_eq : j = (n : ℤ) + 1 := by lia
        have h1 : γ (j + 1) = σ₀ := by
          dsimp [γ]; rw [ite_eq_right_iff.mpr fun h ↦ by lia, ite_eq_right_iff.mpr fun h ↦ by lia]
        have h0' : γ j = τ := by
          dsimp [γ]; rw [ite_eq_right_iff.mpr fun h ↦ by lia, ite_eq_left hj_eq]
        rw [h1, h0']
        exact hτ_to_σ₀
  have hγ0 : γ 0 = σ₀ := by simp [γ, h0]
  have hγL : γ L = σ₀ := by
    dsimp [γ, L]; rw [ite_eq_right_iff.mpr fun h ↦ by lia, ite_eq_right_iff.mpr fun h ↦ by lia]
  have hγn : γ n = σ := by simp [γ, hn]
  let per : ℤ → Finset ι := fun t ↦ γ (t % (L : ℤ))
  have hL_pos : (0 : ℤ) < (L : ℤ) := by dsimp [L]; lia
  have hperD : ∀ t : ℤ, per t ∈ D := fun t ↦
    hγD (t % (L : ℤ)) (Int.emod_nonneg t (by lia)) (le_of_lt (Int.emod_lt_of_pos t hL_pos))
  have hper_sol : IsSolution K 𝒱 K.faces per := by
    refine ⟨fun t ↦ hcomp.1 (hperD t), fun t ↦ ?_⟩
    dsimp [per]
    have hmod_nn : 0 ≤ t % (L : ℤ) := Int.emod_nonneg t (by lia)
    have hmod_lt : t % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos t hL_pos
    by_cases hlast : t % (L : ℤ) + 1 < (L : ℤ)
    · have hmod1 : (t + 1) % (L : ℤ) = t % (L : ℤ) + 1 := by
        rw [← Int.emod_add_emod, Int.emod_eq_of_lt (by lia) hlast]
      rw [hmod1]
      exact hγ_step (t % (L : ℤ)) hmod_nn (by lia)
    · have heqL : t % (L : ℤ) + 1 = (L : ℤ) := by lia
      have hmod1 : (t + 1) % (L : ℤ) = 0 := by
        rw [← Int.emod_add_emod, heqL, Int.emod_self]
      have hstep := hγ_step (t % (L : ℤ)) hmod_nn hmod_lt
      rw [heqL, hγL, ← hγ0, ← hmod1] at hstep
      exact hstep
  have hper_ess : IsEssentialSolution K 𝔽 𝒱 per := by
    refine ⟨hper_sol, fun t _ _ ↦ ?_⟩
    by_cases htV : multivectorOf 𝒱 (per t) = V
    · let q : ℤ := t / (L : ℤ)
      have hdiv : (L : ℤ) * q + t % (L : ℤ) = t := Int.mul_ediv_add_emod t (L : ℤ)
      have hrem_nn : 0 ≤ t % (L : ℤ) := Int.emod_nonneg t (by lia)
      have hrem_lt : t % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos t hL_pos
      have hn_lt_L : (n : ℤ) < (L : ℤ) := by dsimp [L]; lia
      let t_neg : ℤ := (L : ℤ) * (q - 1) + (n : ℤ)
      let t_pos : ℤ := (L : ℤ) * (q + 1) + (n : ℤ)
      have hmod_neg : t_neg % (L : ℤ) = (n : ℤ) := by
        dsimp [t_neg]
        rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by lia) hn_lt_L]
      have hmod_pos : t_pos % (L : ℤ) = (n : ℤ) := by
        dsimp [t_pos]
        rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by lia) hn_lt_L]
      refine ⟨⟨t_neg, by dsimp [t_neg]; lia, ?_⟩, ⟨t_pos, by dsimp [t_pos]; lia, ?_⟩⟩
      · rw [htV]
        intro heq
        apply hσ_not_V
        have hmem := mem_multivectorOf 𝒱 (hper_sol.1 t_neg)
        rw [heq] at hmem
        dsimp [per] at hmem
        rwa [hmod_neg, hγn] at hmem
      · rw [htV]
        intro heq
        apply hσ_not_V
        have hmem := mem_multivectorOf 𝒱 (hper_sol.1 t_pos)
        rw [← heq] at hmem
        dsimp [per] at hmem
        rwa [hmod_pos, hγn] at hmem
    · let q : ℤ := t / (L : ℤ)
      have hdiv : (L : ℤ) * q + t % (L : ℤ) = t := Int.mul_ediv_add_emod t (L : ℤ)
      have hrem_nn : 0 ≤ t % (L : ℤ) := Int.emod_nonneg t (by lia)
      have hrem_lt : t % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos t hL_pos
      let t_neg : ℤ := (L : ℤ) * (q - 1)
      let t_pos : ℤ := (L : ℤ) * (q + 1)
      have hmod_neg : t_neg % (L : ℤ) = 0 := Int.mul_emod_right _ _
      have hmod_pos : t_pos % (L : ℤ) = 0 := Int.mul_emod_right _ _
      refine ⟨⟨t_neg, by dsimp [t_neg]; lia, ?_⟩, ⟨t_pos, by dsimp [t_pos]; lia, ?_⟩⟩
      · intro heq
        apply htV
        rw [← heq]
        simp [per, hmod_neg, hγ0, V]
      · intro heq
        apply htV
        rw [heq]
        simp [per, hmod_pos, hγ0, V]
  have hσ₀_inv : σ₀ ∈ invPart K 𝔽 𝒱 D := by
    refine ⟨hσ₀D, per, hperD, hper_ess, 0, ?_⟩
    simp [per, hγ0]
  rw [hemp] at hσ₀_inv
  exact hσ₀_inv

private theorem subsingleton_relativeHomology_of_invPart_empty [Finite K.faces]
    {𝒱 : MultivectorField K} {D : Set (Finset ι)}
    (hconv : IsConvex K D) (hcomp : IsVCompatible K 𝒱 D)
    (hemp : invPart K 𝔽 𝒱 D = ∅) (k : ℕ) :
    Subsingleton (RelativeHomology K (closure K D) (mouth K D) 𝔽
      (isClosedSet_closure K D) hconv.isClosedSet_mouth k) := by
  have hDfin : D.Finite := (Set.toFinite K.faces).subset hconv.1
  suffices hgen : ∀ (m : ℕ) (D : Set (Finset ι)) (hconv : IsConvex K D)
      (_ : IsVCompatible K 𝒱 D) (_ : invPart K 𝔽 𝒱 D = ∅),
      D.ncard = m → ∀ k : ℕ, Subsingleton (RelativeHomology K (closure K D) (mouth K D) 𝔽
        (isClosedSet_closure K D) hconv.isClosedSet_mouth k) from
    hgen D.ncard D hconv hcomp hemp rfl k
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro D hconv hcomp hemp hcard k
    have hDfin' : D.Finite := (Set.toFinite K.faces).subset hconv.1
    by_cases hDne : D.Nonempty
    · obtain ⟨V, hV, hVD, hsrc⟩ :=
        exists_source_multivector_of_invPart_empty K 𝔽 hDfin' hDne hcomp hemp
      let D' := D \ V
      have hV_conv : IsConvex K V := 𝒱.convex_of_mem hV
      have hV_comp : IsVCompatible K 𝒱 V :=
        ⟨hV_conv.1, fun σ hσ ↦ (multivectorOf_eq_of_mem 𝒱 hV hσ).le⟩
      have hD'_conv : IsConvex K D' := by
        refine ⟨Set.sdiff_subset.trans hconv.1, fun σ τ ρ hσ hτ hρK hσρ hρτ ↦ ?_⟩
        refine ⟨hconv.2 hσ.1 hτ.1 hρK hσρ hρτ, fun hρV ↦ ?_⟩
        exact hsrc hτ (Or.inl ⟨hρK, τ, Set.mem_singleton τ, hρτ⟩) hρV
      have hD'_comp : IsVCompatible K 𝒱 D' := IsVCompatible.sdiff K hcomp hV_comp
      have hD'_emp : invPart K 𝔽 𝒱 D' = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro σ hσ
        have hsub := invPart_mono K 𝔽 𝒱 (Set.sdiff_subset (s := D) (t := V)) hσ
        rw [hemp] at hsub
        exact hsub
      have hD'_lt : D'.ncard < m := by
        rw [← hcard]
        obtain ⟨x, hxV⟩ := 𝒱.nonempty_of_mem hV
        exact Set.ncard_lt_ncard
          ⟨Set.sdiff_subset, fun hsub ↦ (hsub (hVD hxV)).2 hxV⟩ hDfin'
      have hIH : ∀ j : ℕ, Subsingleton (RelativeHomology K (closure K D') (mouth K D') 𝔽
          (isClosedSet_closure K D') hD'_conv.isClosedSet_mouth j) :=
        fun j ↦ ih D'.ncard hD'_lt D' hD'_conv hD'_comp hD'_emp rfl j
      have hV_acyc : ∀ j : ℕ, Subsingleton (RelativeHomology K (closure K V) (mouth K V) 𝔽
          (isClosedSet_closure K V) hV_conv.isClosedSet_mouth j) := by
        intro j
        have hnc := not_isCritical_of_subset_invPart_empty K 𝔽 hV hVD hemp
        rw [isCritical_def] at hnc
        push Not at hnc
        exact hnc j
      have hclD'_disj_V : Disjoint (closure K D') V := by
        rw [Set.disjoint_left]
        intro x ⟨hxK, τ, hτD', hxτ⟩ hxV
        exact hsrc hτD' (Or.inl ⟨hxK, τ, Set.mem_singleton τ, hxτ⟩) hxV
      have hD'_union_V : D' ∪ V = D := Set.sdiff_union_of_subset hVD
      have hcl_union : closure K D' ∪ closure K V = closure K D := by
        rw [← closure_union, hD'_union_V]
      have hinter1 : closure K D' ∩ mouth K D = mouth K D' := by
        ext x
        simp only [Set.mem_inter_iff, mem_mouth_iff, ← hD'_union_V, Set.mem_union]
        refine ⟨fun ⟨h1, _, hnot⟩ ↦ ⟨h1, fun hxD' ↦ hnot (Or.inl hxD')⟩,
          fun ⟨h1, hnotD'⟩ ↦ ⟨h1, ?_, ?_⟩⟩
        · rw [hD'_union_V]
          exact closure_mono K Set.sdiff_subset h1
        · rintro (hxD' | hxV)
          · exact hnotD' hxD'
          · exact Set.disjoint_left.mp hclD'_disj_V h1 hxV
      let M := closure K D' ∪ mouth K D
      have hM_closed : IsClosedSet K M :=
        (isClosedSet_closure K D').union hconv.isClosedSet_mouth
      have hM_sub : M ⊆ closure K D :=
        Set.union_subset (closure_mono K Set.sdiff_subset) (mouth_subset_closure K D)
      have hmo_sub_M : mouth K D ⊆ M := Set.subset_union_right
      have hunion2 : closure K V ∪ M = closure K D := by
        apply Set.Subset.antisymm (Set.union_subset (closure_mono K hVD) hM_sub)
        rw [← hcl_union]
        intro x hx
        rcases hx with hxD' | hxV
        · exact Or.inr (Or.inl hxD')
        · exact Or.inl hxV
      have hinter2 : closure K V ∩ M = mouth K V := by
        ext x
        simp only [Set.mem_inter_iff, mem_mouth_iff, M, Set.mem_union]
        constructor
        · rintro ⟨hxclV, hxclD' | hxmoD⟩
          · refine ⟨hxclV, fun hxV ↦ Set.disjoint_left.mp hclD'_disj_V hxclD' hxV⟩
          · refine ⟨hxclV, fun hxV ↦ hxmoD.2 (hVD hxV)⟩
        · rintro ⟨hxclV, hxnotV⟩
          refine ⟨hxclV, ?_⟩
          by_cases hxD' : x ∈ D'
          · exact Or.inl (subset_closure K hD'_conv.1 hxD')
          · right
            refine ⟨closure_mono K hVD hxclV, ?_⟩
            rw [← hD'_union_V]
            rintro (h1 | h2)
            · exact hxD' h1
            · exact hxnotV h2
      have hbij1 := isIso_relativeHomologyMap_excision K 𝔽
        (isClosedSet_closure K D') hconv.isClosedSet_mouth k
      have hbij1' : Function.Bijective (relativeHomologyMap K 𝔽
          (isClosedSet_closure K D') hD'_conv.isClosedSet_mouth hM_closed hconv.isClosedSet_mouth
          Set.subset_union_left (fun x hx ↦ by
            have h1 : x ∈ closure K D' ∩ mouth K D := by rw [hinter1]; exact hx
            exact h1.2) k) := by
        have h1 : ∀ (B₁ : Set (Finset ι)) (hB₁ : IsClosedSet K B₁) (hsub : B₁ ⊆ mouth K D),
            B₁ = closure K D' ∩ mouth K D →
            Function.Bijective (relativeHomologyMap K 𝔽
              (isClosedSet_closure K D') hB₁ hM_closed hconv.isClosedSet_mouth
              Set.subset_union_left hsub k) := by
          rintro B₁ hB₁ hsub rfl
          exact hbij1
        exact h1 (mouth K D') hD'_conv.isClosedSet_mouth _ hinter1.symm
      have hsub_M_mo : Subsingleton (RelativeHomology K M (mouth K D) 𝔽
          hM_closed hconv.isClosedSet_mouth k) := by
        refine ⟨fun a b ↦ ?_⟩
        obtain ⟨a', rfl⟩ := hbij1'.2 a
        obtain ⟨b', rfl⟩ := hbij1'.2 b
        have : a' = b' := by
          have := hIH k
          exact Subsingleton.elim a' b'
        rw [this]
      have hbij2 : ∀ j : ℕ, Function.Bijective (relativeHomologyMap K 𝔽
          (isClosedSet_closure K V) (hV_conv.isClosedSet_mouth)
          (isClosedSet_closure K D) hM_closed
          (closure_mono K hVD) (fun x hx ↦ by
            have h1 : x ∈ closure K V ∩ M := by rw [hinter2]; exact hx
            exact h1.2) j) := by
        intro j
        have h := isIso_relativeHomologyMap_excision K 𝔽 (isClosedSet_closure K V) hM_closed j
        have h2 : ∀ (A₂ B₁ : Set (Finset ι)) (hA₂ : IsClosedSet K A₂) (hB₁ : IsClosedSet K B₁)
            (hsubA : closure K V ⊆ A₂) (hsubB : B₁ ⊆ M),
            A₂ = closure K V ∪ M → B₁ = closure K V ∩ M →
            Function.Bijective (relativeHomologyMap K 𝔽
              (isClosedSet_closure K V) hB₁ hA₂ hM_closed hsubA hsubB j) := by
          rintro A₂ B₁ hA₂ hB₁ hsubA hsubB rfl rfl
          exact h
        exact h2 (closure K D) (mouth K V) (isClosedSet_closure K D) hV_conv.isClosedSet_mouth
          _ _ hunion2.symm hinter2.symm
      have hsub_D_M : ∀ j : ℕ, Subsingleton (RelativeHomology K (closure K D) M 𝔽
          (isClosedSet_closure K D) hM_closed j) := by
        intro j
        refine ⟨fun a b ↦ ?_⟩
        obtain ⟨a', rfl⟩ := (hbij2 j).2 a
        obtain ⟨b', rfl⟩ := (hbij2 j).2 b
        have : a' = b' := by
          have := hV_acyc j
          exact Subsingleton.elim a' b'
        rw [this]
      have hbij_right := isIso_relativeHomologyMap_of_right_acyclic K 𝔽
        hM_closed (isClosedSet_closure K D) hconv.isClosedSet_mouth hM_sub hmo_sub_M hsub_D_M k
      refine ⟨fun a b ↦ ?_⟩
      obtain ⟨a', rfl⟩ := hbij_right.2 a
      obtain ⟨b', rfl⟩ := hbij_right.2 b
      have : a' = b' := by
        have := hsub_M_mo
        exact Subsingleton.elim a' b'
      rw [this]
    · rw [Set.not_nonempty_iff_eq_empty] at hDne
      subst hDne
      refine ⟨fun a b ↦ ?_⟩
      have hsub_chain : ∀ n : ℕ, Subsingleton
          ((relativeChainComplex K (closure K ∅) (mouth K ∅) 𝔽
            (isClosedSet_closure K ∅) hconv.isClosedSet_mouth).X n) := by
        intro n
        refine ⟨fun x y ↦ Finsupp.ext fun c ↦ ?_⟩
        exfalso
        obtain ⟨_, _, hτ, _⟩ := c.2.1
        exact hτ
      let C := relativeChainComplex K (closure K ∅) (mouth K ∅) 𝔽
        (isClosedSet_closure K ∅) hconv.isClosedSet_mouth
      have hsub_cyc : Subsingleton (C.cycles k) :=
        Function.Injective.subsingleton
          ((ModuleCat.mono_iff_injective (C.iCycles k)).mp inferInstance)
      exact (Function.Surjective.subsingleton
        ((ModuleCat.epi_iff_surjective (C.homologyπ k)).mp inferInstance)).elim a b

/-- **Lemma 23 (`\label{lem:semi-equal_isomorphism}`, citing `[LKMW2020, Lemma 5.10]`)**:
let $(P', E') \subseteq (P, E)$ be index pairs for the same isolated invariant set $S$ under
$\mathcal{V}$ on a finite simplicial complex $K$, such that either $P' = P$ or $E' = E$. Then the
inclusion $(P', E') \hookrightarrow (P, E)$ induces an $\mathbb{F}$-linear isomorphism
$H_k(P', E'; \mathbb{F}) \xrightarrow{\cong} H_k(P, E; \mathbb{F})$ in every degree $k \ge 0$. -/
theorem isIso_relativeHomologyMap_of_semiEqual [Finite K.faces]
    {𝒱 : MultivectorField K} {S P' E' P E : Set (Finset ι)}
    (hPE' : IsIndexPair K 𝔽 𝒱 S P' E') (hPE : IsIndexPair K 𝔽 𝒱 S P E)
    (hPP' : P' ⊆ P) (hEE' : E' ⊆ E) (hsemi : P' = P ∨ E' = E) (k : ℕ) :
    Function.Bijective
      (relativeHomologyMap K 𝔽 hPE'.closed_P hPE'.closed_E hPE.closed_P hPE.closed_E
        hPP' hEE' k) := by
  rcases hsemi with rfl | rfl
  · suffices hacyc : ∀ m : ℕ, Subsingleton
        (RelativeHomology K E E' 𝔽 hPE.closed_E hPE'.closed_E m) by
      exact isIso_relativeHomologyMap_of_left_acyclic K 𝔽
        hPE.closed_P hPE'.closed_E hPE.closed_E hPE.subset hEE' hacyc k
    intro m
    let D := E \ E'
    have hD_conv : IsConvex K D :=
      ⟨Set.sdiff_subset.trans hPE.closed_E.subset_faces,
        fun σ τ ρ hσ hτ hρ hσρ hρτ ↦
          ⟨hPE.closed_E.mem_of_subset hτ.1 hρ hρτ,
           fun hρE' ↦ hσ.2 (hPE'.closed_E.mem_of_subset hρE'
             (hPE.closed_E.subset_faces hσ.1) hσρ)⟩⟩
    have hD_comp : IsVCompatible K 𝒱 D := by
      refine ⟨Set.sdiff_subset.trans hPE.closed_E.subset_faces, fun σ hσ τ hτ ↦ ?_⟩
      have hτP : τ ∈ P' :=
        hPE'.forward_sdiff (Set.mem_biUnion (x := σ) ⟨hPE.subset hσ.1, hσ.2⟩ (Or.inr hτ))
      have hτE : τ ∈ E :=
        hPE.exit_trap ⟨Set.mem_biUnion (x := σ) hσ.1 (Or.inr hτ), hτP⟩
      refine ⟨hτE, fun hτE' ↦ hσ.2 ?_⟩
      have hsymm : σ ∈ multivectorOf 𝒱 τ :=
        multivectorOf_symm 𝒱 (hPE.closed_E.subset_faces hσ.1) hτ
      exact hPE'.exit_trap ⟨Set.mem_biUnion (x := τ) hτE' (Or.inr hsymm), hPE.subset hσ.1⟩
    have hD_emp : invPart K 𝔽 𝒱 D = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro σ hσ
      have hD_sub : D ⊆ P' \ E' := fun x hx ↦ ⟨hPE.subset hx.1, hx.2⟩
      have hσS : σ ∈ S := by
        rw [← hPE'.invPart_sdiff_eq]
        exact invPart_mono K 𝔽 𝒱 hD_sub hσ
      have hσPE : σ ∈ P' \ E := by
        rw [← hPE.invPart_sdiff_eq] at hσS
        exact invPart_subset K 𝔽 𝒱 (P' \ E) hσS
      exact hσPE.2 hσ.1.1
    have hsubD := subsingleton_relativeHomology_of_invPart_empty K 𝔽 hD_conv hD_comp hD_emp m
    have hcl_union : closure K D ∪ E' = E := by
      apply Set.Subset.antisymm
        (Set.union_subset (closure_mono K Set.sdiff_subset |>.trans (le_of_eq hPE.closed_E)) hEE')
      intro x hxE
      by_cases hxE' : x ∈ E'
      · exact Or.inr hxE'
      · exact Or.inl
          (subset_closure K
            (Set.sdiff_subset.trans hPE.closed_E.subset_faces) ⟨hxE, hxE'⟩)
    have hcl_inter : closure K D ∩ E' = mouth K D := by
      ext x
      simp only [Set.mem_inter_iff, mem_mouth_iff, D, Set.mem_sdiff]
      refine ⟨fun ⟨h1, hxE'⟩ ↦ ⟨h1, fun h ↦ h.2 hxE'⟩, fun ⟨h1, hnot⟩ ↦ ⟨h1, ?_⟩⟩
      by_contra hnotE'
      exact hnot ⟨(closure_mono K Set.sdiff_subset |>.trans (le_of_eq hPE.closed_E)) h1, hnotE'⟩
    have hbij := isIso_relativeHomologyMap_excision K 𝔽 (isClosedSet_closure K D) hPE'.closed_E m
    refine ⟨fun a b ↦ ?_⟩
    have hbij' : Function.Bijective (relativeHomologyMap K 𝔽
        (isClosedSet_closure K D) hD_conv.isClosedSet_mouth hPE.closed_E hPE'.closed_E
        (closure_mono K Set.sdiff_subset |>.trans (le_of_eq hPE.closed_E))
        (fun x hx ↦ by
          have h1 : x ∈ closure K D ∩ E' := by rw [hcl_inter]; exact hx
          exact h1.2) m) := by
      have h1 : ∀ (A₂ B₁ : Set (Finset ι)) (hA₂ : IsClosedSet K A₂) (hB₁ : IsClosedSet K B₁)
          (hsubA : closure K D ⊆ A₂) (hsubB : B₁ ⊆ E'),
          A₂ = closure K D ∪ E' → B₁ = closure K D ∩ E' →
          Function.Bijective (relativeHomologyMap K 𝔽
            (isClosedSet_closure K D) hB₁ hA₂ hPE'.closed_E hsubA hsubB m) := by
        rintro A₂ B₁ hA₂ hB₁ hsubA hsubB rfl rfl
        exact hbij
      exact h1 E (mouth K D) hPE.closed_E hD_conv.isClosedSet_mouth _ _
        hcl_union.symm hcl_inter.symm
    obtain ⟨a', rfl⟩ := hbij'.2 a
    obtain ⟨b', rfl⟩ := hbij'.2 b
    rw [Subsingleton.elim a' b']
  · suffices hacyc : ∀ m : ℕ, Subsingleton
        (RelativeHomology K P P' 𝔽 hPE.closed_P hPE'.closed_P m) by
      exact isIso_relativeHomologyMap_of_right_acyclic K 𝔽
        hPE'.closed_P hPE.closed_P hPE.closed_E hPP' hPE'.subset hacyc k
    intro m
    let D := P \ P'
    have hD_conv : IsConvex K D :=
      ⟨Set.sdiff_subset.trans hPE.closed_P.subset_faces,
        fun σ τ ρ hσ hτ hρ hσρ hρτ ↦
          ⟨hPE.closed_P.mem_of_subset hτ.1 hρ hρτ,
           fun hρP' ↦ hσ.2 (hPE'.closed_P.mem_of_subset hρP'
             (hPE.closed_P.subset_faces hσ.1) hσρ)⟩⟩
    have hD_comp : IsVCompatible K 𝒱 D := by
      refine ⟨Set.sdiff_subset.trans hPE.closed_P.subset_faces, fun σ hσ τ hτ ↦ ?_⟩
      have hσ_not_E : σ ∉ E' := fun hσE ↦ hσ.2 (hPE'.subset hσE)
      have hτP : τ ∈ P :=
        hPE.forward_sdiff (Set.mem_biUnion (x := σ) ⟨hσ.1, hσ_not_E⟩ (Or.inr hτ))
      refine ⟨hτP, fun hτP' ↦ hσ.2 ?_⟩
      have hsymm : σ ∈ multivectorOf 𝒱 τ :=
        multivectorOf_symm 𝒱 (hPE.closed_P.subset_faces hσ.1) hτ
      by_cases hτE : τ ∈ E'
      · exact hPE'.subset (hPE.exit_trap ⟨Set.mem_biUnion (x := τ) hτE (Or.inr hsymm), hσ.1⟩)
      · exact hPE'.forward_sdiff (Set.mem_biUnion (x := τ) ⟨hτP', hτE⟩ (Or.inr hsymm))
    have hD_emp : invPart K 𝔽 𝒱 D = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro σ hσ
      have hD_sub : D ⊆ P \ E' := fun x hx ↦ ⟨hx.1, fun hxE ↦ hx.2 (hPE'.subset hxE)⟩
      have hσS : σ ∈ S := by
        rw [← hPE.invPart_sdiff_eq]
        exact invPart_mono K 𝔽 𝒱 hD_sub hσ
      have hσPE' : σ ∈ P' \ E' := by
        rw [← hPE'.invPart_sdiff_eq] at hσS
        exact invPart_subset K 𝔽 𝒱 (P' \ E') hσS
      exact hσ.1.2 hσPE'.1
    have hsubD := subsingleton_relativeHomology_of_invPart_empty K 𝔽 hD_conv hD_comp hD_emp m
    have hcl_union : closure K D ∪ P' = P := by
      apply Set.Subset.antisymm
        (Set.union_subset (closure_mono K Set.sdiff_subset |>.trans (le_of_eq hPE.closed_P)) hPP')
      intro x hxP
      by_cases hxP' : x ∈ P'
      · exact Or.inr hxP'
      · exact Or.inl
          (subset_closure K (Set.sdiff_subset.trans hPE.closed_P.subset_faces) ⟨hxP, hxP'⟩)
    have hcl_inter : closure K D ∩ P' = mouth K D := by
      ext x
      simp only [Set.mem_inter_iff, mem_mouth_iff, D, Set.mem_sdiff]
      refine ⟨fun ⟨h1, hxP'⟩ ↦ ⟨h1, fun h ↦ h.2 hxP'⟩, fun ⟨h1, hnot⟩ ↦ ⟨h1, ?_⟩⟩
      by_contra hnotP'
      exact hnot ⟨(closure_mono K Set.sdiff_subset |>.trans (le_of_eq hPE.closed_P)) h1, hnotP'⟩
    have hbij := isIso_relativeHomologyMap_excision K 𝔽 (isClosedSet_closure K D) hPE'.closed_P m
    refine ⟨fun a b ↦ ?_⟩
    have hbij' : Function.Bijective (relativeHomologyMap K 𝔽
        (isClosedSet_closure K D) hD_conv.isClosedSet_mouth hPE.closed_P hPE'.closed_P
        (closure_mono K Set.sdiff_subset |>.trans (le_of_eq hPE.closed_P))
        (fun x hx ↦ by
          have h1 : x ∈ closure K D ∩ P' := by rw [hcl_inter]; exact hx
          exact h1.2) m) := by
      have h1 : ∀ (A₂ B₁ : Set (Finset ι)) (hA₂ : IsClosedSet K A₂) (hB₁ : IsClosedSet K B₁)
          (hsubA : closure K D ⊆ A₂) (hsubB : B₁ ⊆ P'),
          A₂ = closure K D ∪ P' → B₁ = closure K D ∩ P' →
          Function.Bijective (relativeHomologyMap K 𝔽
            (isClosedSet_closure K D) hB₁ hA₂ hPE'.closed_P hsubA hsubB m) := by
        rintro A₂ B₁ hA₂ hB₁ hsubA hsubB rfl rfl
        exact hbij
      exact h1 P (mouth K D) hPE.closed_P hD_conv.isClosedSet_mouth _ _
        hcl_union.symm hcl_inter.symm
    obtain ⟨a', rfl⟩ := hbij'.2 a
    obtain ⟨b', rfl⟩ := hbij'.2 b
    rw [Subsingleton.elim a' b']

/-- **Theorem 24**: if $(P', E') \subseteq (P, E)$
are two index pairs for the same isolated invariant set $S$ under $\mathcal{V}$ on a finite
simplicial complex $K$, then the inclusion $(P', E') \hookrightarrow (P, E)$ induces an
$\mathbb{F}$-linear isomorphism $H_k(P', E'; \mathbb{F}) \xrightarrow{\cong}
H_k(P, E; \mathbb{F})$ in every degree $k \ge 0$. -/
theorem isIso_relativeHomologyMap_of_indexPair_subset [Finite K.faces]
    {𝒱 : MultivectorField K} {S P' E' P E : Set (Finset ι)}
    (hPE' : IsIndexPair K 𝔽 𝒱 S P' E') (hPE : IsIndexPair K 𝔽 𝒱 S P E)
    (hPP' : P' ⊆ P) (hEE' : E' ⊆ E) (k : ℕ) :
    Function.Bijective
      (relativeHomologyMap K 𝔽 hPE'.closed_P hPE'.closed_E hPE.closed_P hPE.closed_E
        hPP' hEE' k) := by
  have h1 : IsIndexPair K 𝔽 𝒱 S P' (E ∩ P') :=
    { isolated := hPE.isolated
      closed_P := hPE'.closed_P
      closed_E := hPE.closed_E.inter hPE'.closed_P
      subset := Set.inter_subset_right
      forward_sdiff := by
        have hsub : P' \ (E ∩ P') ⊆ P' \ E' :=
          fun x ⟨hxP', hxnot⟩ ↦ ⟨hxP', fun hxE' ↦ hxnot ⟨hEE' hxE', hxP'⟩⟩
        exact (mvMapSet_mono K 𝒱 hsub).trans hPE'.forward_sdiff
      exit_trap := by
        rintro x ⟨hx, hxP'⟩
        have hxE := hPE.exit_trap ⟨mvMapSet_mono K 𝒱 Set.inter_subset_left hx, hPP' hxP'⟩
        exact ⟨hxE, hxP'⟩
      invPart_sdiff_eq := by
        apply Set.Subset.antisymm
        · have hsub : P' \ (E ∩ P') ⊆ P' \ E' :=
            fun x ⟨hxP', hxnot⟩ ↦ ⟨hxP', fun hxE' ↦ hxnot ⟨hEE' hxE', hxP'⟩⟩
          rw [← hPE'.invPart_sdiff_eq]
          exact invPart_mono K 𝔽 𝒱 hsub
        · have hsub : S ⊆ P' \ (E ∩ P') := by
            have hS1 : S ⊆ P' \ E' := hPE'.invPart_sdiff_eq ▸ invPart_subset K 𝔽 𝒱 (P' \ E')
            have hS2 : S ⊆ P \ E := hPE.invPart_sdiff_eq ▸ invPart_subset K 𝔽 𝒱 (P \ E)
            exact fun x hx ↦ ⟨(hS1 hx).1, fun hEP' ↦ (hS2 hx).2 hEP'.1⟩
          calc S = invPart K 𝔽 𝒱 S := hPE.isolated.isInvariantSet.2.symm
            _ ⊆ invPart K 𝔽 𝒱 (P' \ (E ∩ P')) := invPart_mono K 𝔽 𝒱 hsub }
  have h2 : IsIndexPair K 𝔽 𝒱 S (P' ∪ E) E :=
    { isolated := hPE.isolated
      closed_P := hPE'.closed_P.union hPE.closed_E
      closed_E := hPE.closed_E
      subset := Set.subset_union_right
      forward_sdiff := by
        have hsub : (P' ∪ E) \ E ⊆ P' \ E' :=
          fun x ⟨hx, hxnotE⟩ ↦ ⟨Or.resolve_right hx hxnotE, fun hxE' ↦ hxnotE (hEE' hxE')⟩
        exact ((mvMapSet_mono K 𝒱 hsub).trans hPE'.forward_sdiff).trans Set.subset_union_left
      exit_trap := by
        rintro x ⟨hx, hxPE⟩
        exact hPE.exit_trap ⟨hx, (Set.union_subset hPP' hPE.subset) hxPE⟩
      invPart_sdiff_eq := by
        apply Set.Subset.antisymm
        · have hsub : (P' ∪ E) \ E ⊆ P' \ E' :=
            fun x ⟨hx, hxnotE⟩ ↦ ⟨Or.resolve_right hx hxnotE, fun hxE' ↦ hxnotE (hEE' hxE')⟩
          rw [← hPE'.invPart_sdiff_eq]
          exact invPart_mono K 𝔽 𝒱 hsub
        · have hsub : S ⊆ (P' ∪ E) \ E := by
            have hS1 : S ⊆ P' \ E' := hPE'.invPart_sdiff_eq ▸ invPart_subset K 𝔽 𝒱 (P' \ E')
            have hS2 : S ⊆ P \ E := hPE.invPart_sdiff_eq ▸ invPart_subset K 𝔽 𝒱 (P \ E)
            exact fun x hx ↦ ⟨Or.inl (hS1 hx).1, (hS2 hx).2⟩
          calc S = invPart K 𝔽 𝒱 S := hPE.isolated.isInvariantSet.2.symm
            _ ⊆ invPart K 𝔽 𝒱 ((P' ∪ E) \ E) := invPart_mono K 𝔽 𝒱 hsub }
  have hf := isIso_relativeHomologyMap_of_semiEqual K 𝔽 hPE' h1
    (Set.Subset.refl P') (Set.subset_inter hEE' hPE'.subset) (Or.inl rfl) k
  have hg : Function.Bijective (relativeHomologyMap K 𝔽
      h1.closed_P h1.closed_E h2.closed_P h2.closed_E
      Set.subset_union_left Set.inter_subset_left k) := by
    have hexc := isIso_relativeHomologyMap_excision K 𝔽 hPE'.closed_P hPE.closed_E k
    have h1' : ∀ (B₁ : Set (Finset ι)) (hB₁ : IsClosedSet K B₁) (hsub : B₁ ⊆ E),
        B₁ = P' ∩ E →
        Function.Bijective (relativeHomologyMap K 𝔽
          hPE'.closed_P hB₁ h2.closed_P hPE.closed_E Set.subset_union_left hsub k) := by
      rintro B₁ hB₁ hsub rfl
      exact hexc
    exact h1' (E ∩ P') h1.closed_E Set.inter_subset_left (Set.inter_comm E P')
  have hh := isIso_relativeHomologyMap_of_semiEqual K 𝔽 h2 hPE
    (Set.union_subset hPP' hPE.subset) (Set.Subset.refl E) (Or.inr rfl) k
  have hcomp : relativeHomologyMap K 𝔽 hPE'.closed_P hPE'.closed_E hPE.closed_P hPE.closed_E
      hPP' hEE' k =
      (relativeHomologyMap K 𝔽 h2.closed_P h2.closed_E hPE.closed_P hPE.closed_E
        (Set.union_subset hPP' hPE.subset) (Set.Subset.refl E) k) ∘ₗ
      ((relativeHomologyMap K 𝔽 h1.closed_P h1.closed_E h2.closed_P h2.closed_E
        Set.subset_union_left Set.inter_subset_left k) ∘ₗ
      (relativeHomologyMap K 𝔽 hPE'.closed_P hPE'.closed_E h1.closed_P h1.closed_E
        (Set.Subset.refl P') (Set.subset_inter hEE' hPE'.subset) k)) := by
    rw [relativeHomologyMap_comp, relativeHomologyMap_comp]
  rw [hcomp]
  exact hh.comp (hg.comp hf)

end HomologyInvariance

end Papers.arxiv_2203_05727
