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

public import Papers.arxiv_2206_09121.TestPolynomials
public import Papers.arxiv_2206_09121.ThreeSubspaces

/-!
# Structural Cubic Lemmas and Statement Analysis of Section 4.1

This module formalizes Section 4.1 (`main.tex:479-514`) of `arXiv:2206.09121v1` together with
reusable coordinate quadratic monomial counting for intersections of coordinate linear ideals.

## Main declarations

* `Papers.arxiv_2206_09121.validCoordPairs` and
  `Papers.arxiv_2206_09121.finrank_homogeneousPart_two_iInf_inl_coordSubspace_le`: combinatorial
  upper bound on the quadratic part of an intersection of coordinate linear ideals.
* `Papers.arxiv_2206_09121.deg3_trivial_intersect_estimate`: if `3 ≤ sliceRank f` and
  `P₁, P₂, P₃ ∈ 𝒫_f` have pairwise trivial intersections, then `f` depends on at most
  `r * (r + 3) / 2` variables (`r = sliceRank f`).
* `Papers.arxiv_2206_09121.deg3_trivial_intersect_estimate_general`: all-rank bound
  `DependsOnAtMost (max (3 * r) (r * (r + 3) / 2)) f`.
* `Papers.arxiv_2206_09121.counterexample_deg3_trivial_intersect_rank_one`: explicit `r = 1`
  cubic `f = X_0 X_1 X_2` with three pairwise disjoint minimal subspaces and
  `¬ DependsOnAtMost (1 * (1 + 3) / 2) f`.
* `Papers.arxiv_2206_09121.le_iSup_of_homogeneousPart_two_le_linearIdeal`: if `I_2 ⊆ (P)` for
  `P ∈ 𝒫_f`, then `P ≤ ∑_i P_i`.
* `Papers.arxiv_2206_09121.two_le_finrank_iInf_or_finrank_iSup_le_four`: dichotomy for families
  of `3`-dimensional subspaces with `2`-dimensional pairwise intersections.

## Source correspondence

* Section 4.1 (`main.tex:481-489`):
  `deg3_trivial_intersect_estimate`, `deg3_trivial_intersect_estimate_general`, and
  `counterexample_deg3_trivial_intersect_rank_one`.
* Section 4.1 (`main.tex:491-504`):
  `le_iSup_of_homogeneousPart_two_le_linearIdeal`.
* Section 4.1 (`main.tex:506-513`):
  `two_le_finrank_iInf_or_finrank_iSup_le_four`.

## Formalization Notes

In `\label{deg3-trivial-intersect-estimate}` (`main.tex:481-489`, inside Section 4 "Cubics of
rank `3`"), the displayed inequality `3r - k + k.choose 2 ≤ r(r + 3) / 2` holds for all `r ≥ 3`
(`0 ≤ k ≤ r`), whereas for `r ∈ {1, 2}` at `k = 0` one has `3r > r(r + 3) / 2` (for example,
`f = X_0 X_1 X_2` has `r = 1`, three pairwise disjoint minimal lines `⟨X_i⟩`, and
`dim L_f = 3 > 2`). Both the `3 ≤ sliceRank f` theorem (`deg3_trivial_intersect_estimate`), the
all-`r` bound `max (3 * r) (r * (r + 3) / 2)` (`deg3_trivial_intersect_estimate_general`), and the
`r = 1` counterexample (`counterexample_deg3_trivial_intersect_rank_one`) are formalized here; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2206_09121

/-- The finite set of ordered coordinate pairs `(a, b)` (`a ≤ b`) in `Fin N × Fin N` meeting every
coordinate set `S j` (`j : Fin t`). -/
abbrev validCoordPairs {N t : ℕ} (S : Fin t → Finset (Fin N)) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun ab ↦ ab.1 ≤ ab.2 ∧ ∀ j : Fin t, ab.1 ∈ S j ∨ ab.2 ∈ S j

noncomputable section

/-! ### Basis Extension Helpers and Coordinate Quadratic Monomial Counting -/

lemma linearIndependent_snoc_of_notMem_span {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] {k : ℕ} {w : Fin k → V} (hw : LinearIndependent K w)
    {v : V} (hv : v ∉ Submodule.span K (Set.range w)) :
    LinearIndependent K (Fin.snoc w v) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : (∑ i : Fin (k + 1), c i • Fin.snoc w v i) =
      (∑ j : Fin k, c j.castSucc • w j) + c (Fin.last k) • v := by
    rw [Fin.sum_univ_castSucc]
    simp [Fin.snoc_castSucc, Fin.snoc_last]
  rw [hsum] at hc
  have hlast : c (Fin.last k) = 0 := by
    by_contra hne
    have hv_eq : v = -(c (Fin.last k))⁻¹ • ∑ j : Fin k, c j.castSucc • w j := by
      have h1 : c (Fin.last k) • v = -(∑ j : Fin k, c j.castSucc • w j) :=
        eq_neg_of_add_eq_zero_right hc
      have h2 := congrArg ((c (Fin.last k))⁻¹ • ·) h1
      simpa [inv_smul_smul₀ hne, smul_neg, neg_smul] using h2
    refine hv ?_
    rw [hv_eq]
    exact Submodule.smul_mem (Submodule.span K (Set.range w)) _
      (Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j)))
  rw [hlast, zero_smul, add_zero] at hc
  have hj0 := Fintype.linearIndependent_iff.mp hw (fun j ↦ c j.castSucc) hc
  intro i
  exact Fin.lastCases hlast hj0 i

lemma exists_mem_notMem_of_not_le {K V : Type*} [Semiring K] [AddCommGroup V] [Module K V]
    {P W : Submodule K V} (h : ¬ P ≤ W) :
    ∃ x ∈ P, x ∉ W := by
  by_contra hall
  push Not at hall
  exact h fun x hx ↦ hall x hx

lemma exists_ne_zero_of_ne_bot {K V : Type*} [Semiring K] [AddCommGroup V] [Module K V]
    {P : Submodule K V} (h : P ≠ ⊥) :
    ∃ x ∈ P, x ≠ 0 := by
  by_contra hall
  push Not at hall
  exact h (eq_bot_iff.mpr fun x hx ↦ by rw [Submodule.mem_bot]; exact hall x hx)

lemma eq_span_singleton_of_finrank_one {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] {L : Submodule K V} (hL : Module.finrank K L = 1)
    {x : V} (hxL : x ∈ L) (hx0 : x ≠ 0) :
    Submodule.span K ({x} : Set V) = L := by
  have : FiniteDimensional K L := Module.finite_of_finrank_pos (by omega)
  have hsub : Submodule.span K ({x} : Set V) ≤ L :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxL)
  have hdim : Module.finrank K ↥(Submodule.span K ({x} : Set V)) = 1 :=
    finrank_span_singleton hx0
  exact Submodule.eq_of_le_of_finrank_eq hsub (hdim.trans hL.symm)

lemma linearIndependent_fin_of_span_eq_of_finrank_eq {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {k : ℕ}
    {w : Fin k → V} {W : Submodule K V}
    (hspan : Submodule.span K (Set.range w) = W) (hdim : Module.finrank K W = k) :
    LinearIndependent K w := by
  have hwW : ∀ i : Fin k, w i ∈ W := fun i ↦ hspan ▸ Submodule.subset_span ⟨i, rfl⟩
  let L : (Fin k → K) →ₗ[K] W :=
    { toFun := fun c ↦ ⟨∑ i : Fin k, c i • w i,
        Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hwW i)⟩
      map_add' := fun c₁ c₂ ↦ Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
      map_smul' := fun a c ↦ Subtype.ext (by simp [mul_smul, Finset.smul_sum]) }
  have hSurj : Function.Surjective L := by
    rintro ⟨y, hyW⟩
    rw [← hspan, Submodule.mem_span_range_iff_exists_fun] at hyW
    rcases hyW with ⟨c, hc⟩
    exact ⟨c, Subtype.ext hc⟩
  have hrank : Module.finrank K (Fin k → K) = Module.finrank K W := by
    rw [Module.finrank_pi, Fintype.card_fin, hdim]
  let e₀ : (Fin k → K) ≃ₗ[K] W := LinearEquiv.ofFinrankEq _ _ hrank
  have hInjEndo : Function.Injective (e₀.symm.toLinearMap.comp L) :=
    LinearMap.injective_iff_surjective.mpr (e₀.symm.surjective.comp hSurj)
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hLc : L c = 0 := Subtype.ext hc
  have h0 : c = 0 := hInjEndo (by simp [LinearMap.comp_apply, hLc])
  exact fun i ↦ congrFun h0 i

private lemma eq_single_add_single_le_of_degree_two {N : ℕ} {d : Fin N →₀ ℕ}
    (hd : d.degree = 2) :
    ∃ a b : Fin N, a ≤ b ∧ d = Finsupp.single a 1 + Finsupp.single b 1 := by
  classical
  have hsum : ∑ x ∈ d.support, d x = 2 := by simpa [Finsupp.degree_apply] using hd
  have hne : d.support.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hsum
  obtain ⟨x, hx⟩ := hne
  have hdx_pos : 0 < d x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
  have hdx_le : d x ≤ ∑ z ∈ d.support, d z :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hx
  by_cases hdx2 : d x = 2
  · refine ⟨x, x, le_rfl, Finsupp.ext fun z ↦ ?_⟩
    by_cases hzx : z = x
    · subst hzx; simp [hdx2]
    · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hzx, add_zero]
      by_contra hdz
      have hz : z ∈ d.support := Finsupp.mem_support_iff.mpr hdz
      have hdz_pos : 0 < d z := Nat.pos_of_ne_zero hdz
      have hpair : d x + d z ≤ ∑ w ∈ d.support, d w := by
        calc
          d x + d z = ∑ w ∈ ({x, z} : Finset (Fin N)), d w :=
            (Finset.sum_pair (Ne.symm hzx)).symm
          _ ≤ ∑ w ∈ d.support, d w :=
            Finset.sum_le_sum_of_subset fun w hw ↦ by
              rcases Finset.mem_insert.mp hw with rfl | hw'
              · exact hx
              · rw [Finset.mem_singleton.mp hw']; exact hz
      omega
  · have hdx1 : d x = 1 := by omega
    have herase_sum : ∑ z ∈ d.support.erase x, d z = 1 := by
      have h1 := Finset.add_sum_erase d.support d hx
      omega
    have herase_ne : (d.support.erase x).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      simp [hemp] at herase_sum
    obtain ⟨y, hy⟩ := herase_ne
    have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
    have hy_supp : y ∈ d.support := (Finset.mem_erase.mp hy).2
    have hdy_pos : 0 < d y := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hy_supp)
    have hdy_le : d y ≤ ∑ z ∈ d.support.erase x, d z :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hy
    have hdy1 : d y = 1 := by omega
    have hd_eq : d = Finsupp.single x 1 + Finsupp.single y 1 := by
      ext z
      by_cases hzx : z = x
      · subst hzx
        rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hyx.symm,
          add_zero, hdx1]
      · by_cases hzy : z = y
        · subst hzy
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hyx, Finsupp.single_eq_same,
            zero_add, hdy1]
        · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hzx, Finsupp.single_eq_of_ne hzy,
            add_zero]
          by_contra hdz
          have hz_er : z ∈ d.support.erase x :=
            Finset.mem_erase.mpr ⟨hzx, Finsupp.mem_support_iff.mpr hdz⟩
          have hdz_pos : 0 < d z := Nat.pos_of_ne_zero hdz
          have hpair : d y + d z ≤ ∑ w ∈ d.support.erase x, d w := by
            calc
              d y + d z = ∑ w ∈ ({y, z} : Finset (Fin N)), d w :=
                (Finset.sum_pair (Ne.symm hzy)).symm
              _ ≤ ∑ w ∈ d.support.erase x, d w :=
                Finset.sum_le_sum_of_subset fun w hw ↦ by
                  rcases Finset.mem_insert.mp hw with rfl | hw'
                  · exact hy
                  · rw [Finset.mem_singleton.mp hw']; exact hz_er
          omega
    rcases le_total x y with hle | hle
    · exact ⟨x, y, hle, hd_eq⟩
    · exact ⟨y, x, hle, hd_eq.trans (add_comm _ _)⟩

/-- Monomial-span containment for the quadratic homogeneous component of an intersection of
coordinate linear ideals in `Fin N ⊕ Fin m` whose coordinate sets have empty common intersection
in `Fin N`. -/
lemma homogeneousPart_two_iInf_inl_coordSubspace_le_span {K : Type*} [Field K]
    {N m t : ℕ} [NeZero t] (S : Fin t → Finset (Fin N))
    (hempty : ∀ a : Fin N, ∃ j : Fin t, a ∉ S j) :
    homogeneousPart
      (⨅ j : Fin t, linearIdeal (coordSubspace K ((Sum.inl '' (S j : Set (Fin N))) :
        Set (Fin N ⊕ Fin m)))) 2 ≤
      Submodule.span K
        (Set.range fun p : ↥(validCoordPairs S) ↦
          (MvPolynomial.monomial
            (Finsupp.single (Sum.inl p.1.1) 1 + Finsupp.single (Sum.inl p.1.2) 1) 1 :
              MvPolynomial (Fin N ⊕ Fin m) K)) := by
  classical
  let P : Fin t → Submodule K ↥(LinearForms (Fin N ⊕ Fin m) K) := fun j ↦
    coordSubspace K (Sum.inl '' (S j : Set (Fin N)))
  have hP_inf : (⨅ j : Fin t, P j) = ⊥ := by
    rw [eq_bot_iff]
    intro ℓ hℓ
    rw [Submodule.mem_bot]
    ext1
    rw [linearForm_eq_sum_X ℓ, Fintype.sum_sum_type]
    have hcoeff_zero : ∀ idx : Fin N ⊕ Fin m, ℓ.1.coeff (Finsupp.single idx 1) = 0 := by
      intro idx
      cases idx with
      | inl a =>
        obtain ⟨j, haj⟩ := hempty a
        have hℓj : ℓ ∈ P j := (Submodule.mem_iInf P).mp hℓ j
        clear hℓ
        dsimp only [P] at hℓj
        rw [coordSubspace_def] at hℓj
        induction hℓj using Submodule.span_induction with
        | mem x hx =>
          rcases hx with ⟨_, ⟨a', ha', rfl⟩, rfl⟩
          have hne : a' ≠ a := fun hEq ↦ haj (hEq ▸ ha')
          simp [MvPolynomial.coeff_X, single_one_eq_iff, hne]
        | zero => rfl
        | add x y _ _ hx hy =>
          have hadd : (x.1 + y.1).coeff (Finsupp.single (Sum.inl a) 1) =
              x.1.coeff (Finsupp.single (Sum.inl a) 1) +
                y.1.coeff (Finsupp.single (Sum.inl a) 1) := rfl
          change (x.1 + y.1).coeff _ = 0; rw [hadd, hx, hy, add_zero]
        | smul c x _ hx =>
          change (c • x.1).coeff _ = 0; rw [MvPolynomial.coeff_smul, hx, smul_zero]
      | inr b =>
        have hℓ0 : ℓ ∈ P 0 := (Submodule.mem_iInf P).mp hℓ 0
        clear hℓ
        dsimp only [P] at hℓ0
        rw [coordSubspace_def] at hℓ0
        induction hℓ0 using Submodule.span_induction with
        | mem x hx =>
          rcases hx with ⟨_, ⟨a', _, rfl⟩, rfl⟩
          simp [MvPolynomial.coeff_X, single_one_eq_iff]
        | zero => rfl
        | add x y _ _ hx hy =>
          have hadd : (x.1 + y.1).coeff (Finsupp.single (Sum.inr b) 1) =
              x.1.coeff (Finsupp.single (Sum.inr b) 1) +
                y.1.coeff (Finsupp.single (Sum.inr b) 1) := rfl
          change (x.1 + y.1).coeff _ = 0; rw [hadd, hx, hy, add_zero]
        | smul c x _ hx =>
          change (c • x.1).coeff _ = 0; rw [MvPolynomial.coeff_smul, hx, smul_zero]
    rw [Finset.sum_eq_zero fun a _ ↦ by simp [hcoeff_zero (Sum.inl a)],
      Finset.sum_eq_zero fun b _ ↦ by simp [hcoeff_zero (Sum.inr b)], add_zero]
    rfl
  intro q hq
  have hq_subW :
      q ∈ linearSubalgebra (coordSubspace K (Set.range (Sum.inl : Fin N → Fin N ⊕ Fin m))) := by
    refine linearSubalgebra_mono (iSup_le fun j ↦ ?_)
      (homogeneousPart_two_le_linearSubalgebra_of_iInf_eq_bot P hP_inf hq)
    dsimp only [P]
    rw [coordSubspace_def, coordSubspace_def]
    refine Submodule.span_mono (Set.image_mono ?_)
    rintro _ ⟨a, _, rfl⟩; exact ⟨a, rfl⟩
  have hkill_inr : killCoord (Set.range (Sum.inr : Fin m → Fin N ⊕ Fin m)) q = q := by
    clear hq
    rw [linearSubalgebra_def] at hq_subW
    induction hq_subW using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨ℓ, hℓ, rfl⟩
      rw [coordSubspace_def] at hℓ
      induction hℓ using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨_, ⟨a, rfl⟩, rfl⟩
        have hnot : (Sum.inl a : Fin N ⊕ Fin m) ∉ Set.range Sum.inr := by simp
        simp [killCoord_X, hnot]
      | zero => simp
      | add y₁ y₂ _ _ hy₁ hy₂ => rw [Submodule.coe_add, map_add, hy₁, hy₂]
      | smul c y _ hy => rw [SetLike.val_smul, map_smul, hy]
    | algebraMap c => rw [AlgHom.commutes]
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  rcases mem_homogeneousPart.mp hq with ⟨hqI, hq2⟩
  rw [← q.support_sum_monomial_coeff]
  refine Submodule.sum_mem _ fun d hd ↦ ?_
  have hcd : q.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  have hd_inr : ∀ b : Fin m, d (Sum.inr b) = 0 := by
    intro b
    by_contra hdb
    have hk : (killCoord (Set.range Sum.inr) q).coeff d = 0 := by
      rw [coeff_killCoord]
      split_ifs with hall
      · exact (hdb (hall (Sum.inr b) ⟨b, rfl⟩)).elim
      · rfl
    rw [hkill_inr] at hk
    exact hcd hk
  let dL : Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm fun a ↦ d (Sum.inl a)
  have hd_eq_emb : d = dL.embDomain ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext idx
    cases idx with
    | inl a =>
      dsimp [dL]
      rw [Finsupp.embDomain_apply (f := ⟨Sum.inl, Sum.inl_injective⟩)]
      simp
    | inr b =>
      have hnot : (Sum.inr b : Fin N ⊕ Fin m) ∉
          Set.range (⟨Sum.inl, Sum.inl_injective⟩ : Fin N ↪ Fin N ⊕ Fin m) := by
        rintro ⟨_, ⟨⟩⟩
      rw [hd_inr b, Finsupp.embDomain_of_notMem_range]
      exact hnot
  have hdL_deg : dL.degree = 2 := by
    have hd_deg : d.degree = 2 := by rw [Finsupp.degree_eq_weight_one]; exact hq2 hcd
    rw [hd_eq_emb] at hd_deg
    simpa [Finsupp.degree_apply, Finsupp.support_embDomain,
      Finsupp.embDomain_apply (f := ⟨Sum.inl, Sum.inl_injective⟩)] using hd_deg
  obtain ⟨a, b, hab, hdL_ab⟩ := eq_single_add_single_le_of_degree_two hdL_deg
  have hd_ab : d = Finsupp.single (Sum.inl a) 1 + Finsupp.single (Sum.inl b) 1 := by
    rw [hd_eq_emb, hdL_ab, Finsupp.embDomain_add, Finsupp.embDomain_single,
      Finsupp.embDomain_single]
    rfl
  have hvalid : (a, b) ∈ validCoordPairs S := by
    rw [validCoordPairs, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hab, fun j ↦ ?_⟩
    have hqj := Ideal.mem_iInf.mp hqI j
    obtain ⟨idx, ⟨c, hcS, rfl⟩, hdc⟩ := (mem_linearIdeal_coordSubspace_iff _ q).mp hqj d hd
    rw [hd_ab, Finsupp.add_apply] at hdc
    by_cases hca : Sum.inl c = (Sum.inl a : Fin N ⊕ Fin m)
    · cases hca; exact Or.inl hcS
    · by_cases hcb : Sum.inl c = (Sum.inl b : Fin N ⊕ Fin m)
      · cases hcb; exact Or.inr hcS
      · rw [Finsupp.single_eq_of_ne hca, Finsupp.single_eq_of_ne hcb] at hdc
        omega
  have hmon : MvPolynomial.monomial d (q.coeff d) =
      q.coeff d • MvPolynomial.monomial
        (Finsupp.single (Sum.inl a) 1 + Finsupp.single (Sum.inl b) 1) 1 := by
    rw [hd_ab, MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul_monomial, mul_one]
  rw [hmon]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(a, b), hvalid⟩, rfl⟩)

lemma finrank_homogeneousPart_two_iInf_inl_coordSubspace_le {K : Type*} [Field K]
    {N m t : ℕ} [NeZero t] (S : Fin t → Finset (Fin N))
    (hempty : ∀ a : Fin N, ∃ j : Fin t, a ∉ S j) :
    Module.finrank K
      (homogeneousPart
        (⨅ j : Fin t, linearIdeal (coordSubspace K ((Sum.inl '' (S j : Set (Fin N))) :
          Set (Fin N ⊕ Fin m)))) 2) ≤
      (validCoordPairs S).card := by
  classical
  let gPair : ↥(validCoordPairs S) → MvPolynomial (Fin N ⊕ Fin m) K := fun p ↦
    MvPolynomial.monomial (Finsupp.single (Sum.inl p.1.1) 1 + Finsupp.single (Sum.inl p.1.2) 1) 1
  let M : Submodule K (MvPolynomial (Fin N ⊕ Fin m) K) := Submodule.span K (Set.range gPair)
  have : Module.Finite K M := Module.Finite.span_of_finite K (Set.finite_range gPair)
  have hle := homogeneousPart_two_iInf_inl_coordSubspace_le_span (K := K) (m := m) S hempty
  calc
    Module.finrank K (homogeneousPart _ 2) ≤ Module.finrank K M := Submodule.finrank_mono hle
    _ ≤ (Set.range gPair).toFinset.card := finrank_span_le_card _
    _ ≤ Fintype.card ↥(validCoordPairs S) := by rw [Set.toFinset_range]; exact Finset.card_image_le
    _ = (validCoordPairs S).card := Fintype.card_coe _

lemma homogeneousPart_two_iInf_inl_coordSubspace_le_linearIdeal {K : Type*} [Field K]
    {N m t : ℕ} [NeZero t] (S : Fin t → Finset (Fin N)) (T : Finset (Fin N))
    (hempty : ∀ a : Fin N, ∃ j : Fin t, a ∉ S j)
    (hcov : ∀ ab ∈ validCoordPairs S, ab.1 ∈ T ∨ ab.2 ∈ T) :
    homogeneousPart
      (⨅ j : Fin t, linearIdeal (coordSubspace K ((Sum.inl '' (S j : Set (Fin N))) :
        Set (Fin N ⊕ Fin m)))) 2 ≤
      (linearIdeal (coordSubspace K ((Sum.inl '' (T : Set (Fin N))) :
        Set (Fin N ⊕ Fin m)))).restrictScalars K := by
  refine (homogeneousPart_two_iInf_inl_coordSubspace_le_span (K := K) (m := m) S hempty).trans ?_
  rw [Submodule.span_le]
  rintro _ ⟨p, rfl⟩
  have hmul :
      (MvPolynomial.monomial
        (Finsupp.single (Sum.inl p.1.1) 1 + Finsupp.single (Sum.inl p.1.2) 1) 1 :
          MvPolynomial (Fin N ⊕ Fin m) K) =
        MvPolynomial.X (Sum.inl p.1.1) * MvPolynomial.X (Sum.inl p.1.2) := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  dsimp only
  change _ ∈ linearIdeal (coordSubspace K ((Sum.inl '' (T : Set (Fin N))) : Set (Fin N ⊕ Fin m)))
  rw [hmul]
  rcases hcov p.1 p.2 with h1 | h2
  · exact Ideal.mul_mem_right _ _ (X_mem_linearIdeal_coordSubspace ⟨p.1.1, h1, rfl⟩)
  · exact Ideal.mul_mem_left _ _ (X_mem_linearIdeal_coordSubspace ⟨p.1.2, h2, rfl⟩)

/-! ### Section 4.1: Pairwise-Disjoint Three-Subspace Estimate and `r = 1` Analysis -/

private lemma dependsOnAtMost_of_three_pairwise_disjoint {σ K : Type*} [Field K] [Finite σ]
    {f : MvPolynomial σ K} (hf3 : f.IsHomogeneous 3)
    {P₁ P₂ P₃ : Submodule K ↥(LinearForms σ K)}
    (h₁ : P₁ ∈ minimalLinearSubspaces f) (h₂ : P₂ ∈ minimalLinearSubspaces f)
    (h₃ : P₃ ∈ minimalLinearSubspaces f)
    (h12 : P₁ ⊓ P₂ = ⊥) (h13 : P₁ ⊓ P₃ = ⊥) (h23 : P₂ ⊓ P₃ = ⊥) :
    DependsOnAtMost
      ((3 * sliceRank f - Module.finrank K ↥(P₃ ⊓ (P₁ ⊔ P₂))) +
        (Module.finrank K ↥(P₃ ⊓ (P₁ ⊔ P₂))).choose 2) f := by
  let r := sliceRank f
  let k := Module.finrank K ↥(P₃ ⊓ (P₁ ⊔ P₂))
  let fam : Fin 3 → Submodule K ↥(LinearForms σ K) := ![P₁, P₂, P₃]
  have hfam_inf : (⨅ i : Fin 3, fam i) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hx12 : x ∈ P₁ ⊓ P₂ := ⟨(Submodule.mem_iInf fam).mp hx 0, (Submodule.mem_iInf fam).mp hx 1⟩
    exact h12 ▸ hx12
  have hfI : f ∈ ⨅ i : Fin 3, linearIdeal (fam i) := by
    rw [Ideal.mem_iInf]
    intro i
    fin_cases i
    · exact (mem_minimalLinearSubspaces.mp h₁).2
    · exact (mem_minimalLinearSubspaces.mp h₂).2
    · exact (mem_minimalLinearSubspaces.mp h₃).2
  have hdep := dependsOnAtMost_of_mem_iInf_linearIdeal fam hfam_inf hf3 hfI
  have hW_eq : (⨆ i : Fin 3, fam i) = (P₁ ⊔ P₂) ⊔ P₃ := by
    refine le_antisymm (iSup_le fun i ↦ ?_)
      (sup_le (sup_le (le_iSup fam 0) (le_iSup fam 1)) (le_iSup fam 2))
    fin_cases i
    · exact le_sup_of_le_left le_sup_left
    · exact le_sup_of_le_left le_sup_right
    · exact le_sup_right
  have hI_eq : (⨅ i : Fin 3, linearIdeal (fam i)) =
      linearIdeal P₁ ⊓ linearIdeal P₂ ⊓ linearIdeal P₃ := by
    ext g
    simp only [Ideal.mem_iInf, Ideal.mem_inf]
    exact ⟨fun h ↦ ⟨⟨h 0, h 1⟩, h 2⟩, fun ⟨⟨h0, h1⟩, h2⟩ i ↦ by fin_cases i <;> assumption⟩
  have hdim_W : Module.finrank K ↥((P₁ ⊔ P₂) ⊔ P₃) = 3 * r - k := by
    have hsum12 := Submodule.finrank_sup_add_finrank_inf_eq P₁ P₂
    rw [h12, finrank_bot, add_zero, (mem_minimalLinearSubspaces.mp h₁).1,
      (mem_minimalLinearSubspaces.mp h₂).1] at hsum12
    have hsum123 := Submodule.finrank_sup_add_finrank_inf_eq (P₁ ⊔ P₂) P₃
    rw [inf_comm, (mem_minimalLinearSubspaces.mp h₃).1] at hsum123
    dsimp only [r, k] at *
    omega
  have hdim_I2 := finrank_homogeneousPart_two_inf_three_pairwise_disjoint P₁ P₂ P₃ h12 h13 h23
  rw [hW_eq, hdim_W, hI_eq, hdim_I2] at hdep
  exact hdep

/-- All-rank form of the pairwise-disjoint three-subspace variable-dependence bound: if
`P₁, P₂, P₃ ∈ 𝒫_f` have pairwise trivial intersections and `r = sliceRank f`, then `f` depends on
at most `max (3 * r) (r * (r + 3) / 2)` variables. -/
theorem deg3_trivial_intersect_estimate_general {σ K : Type*} [Field K] [Finite σ]
    {f : MvPolynomial σ K} (hf3 : f.IsHomogeneous 3)
    {P₁ P₂ P₃ : Submodule K ↥(LinearForms σ K)}
    (h₁ : P₁ ∈ minimalLinearSubspaces f) (h₂ : P₂ ∈ minimalLinearSubspaces f)
    (h₃ : P₃ ∈ minimalLinearSubspaces f)
    (h12 : P₁ ⊓ P₂ = ⊥) (h13 : P₁ ⊓ P₃ = ⊥) (h23 : P₂ ⊓ P₃ = ⊥) :
    DependsOnAtMost (max (3 * sliceRank f) (sliceRank f * (sliceRank f + 3) / 2)) f := by
  let r := sliceRank f
  let k := Module.finrank K ↥(P₃ ⊓ (P₁ ⊔ P₂))
  have hk_le : k ≤ r := by
    dsimp [k, r]
    rw [← (mem_minimalLinearSubspaces.mp h₃).1]
    exact Submodule.finrank_mono inf_le_left
  refine dependsOnAtMost_mono ?_
    (dependsOnAtMost_of_three_pairwise_disjoint hf3 h₁ h₂ h₃ h12 h13 h23)
  change (3 * r - k) + k.choose 2 ≤ max (3 * r) (r * (r + 3) / 2)
  by_cases hr3 : 3 ≤ r
  · refine le_trans ?_ (le_max_right _ _)
    have hmul2 : 2 * ((3 * r - k) + k.choose 2) ≤ r * (r + 3) := by
      have hch : 2 * k.choose 2 = k * (k - 1) := by
        rw [Nat.choose_two_right, mul_comm]
        exact Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_pred_self k))
      have h6 : 6 * r ≤ r * (r + 3) := by nlinarith
      by_cases hk0 : k = 0
      · rw [hk0]; simp; omega
      · by_cases hk1 : k = 1
        · rw [hk1]; simp; omega
        · by_cases hk2 : k = 2
          · rw [hk2]; simp; omega
          · have hk3 : 3 ≤ k := by omega
            have h3rk : k ≤ 3 * r := by omega
            have hk_1 : 1 ≤ k := by omega
            rw [mul_add, hch]
            zify [h3rk, hk_1]
            have hdiff : ((r : ℤ) - k) * ((r : ℤ) + k - 3) ≥ 0 :=
              mul_nonneg (by omega) (by omega)
            nlinarith
    omega
  · refine le_trans ?_ (le_max_left _ _)
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with hk | hk | hk <;> rw [hk] <;> simp; omega

/-- If `3 ≤ sliceRank f` and `P₁, P₂, P₃ ∈ 𝒫_f` have pairwise trivial intersections, then `f`
depends on at most `r * (r + 3) / 2` variables, where `r = sliceRank f`. -/
theorem deg3_trivial_intersect_estimate {σ K : Type*} [Field K] [Finite σ]
    {f : MvPolynomial σ K} (hf3 : f.IsHomogeneous 3) (hr3 : 3 ≤ sliceRank f)
    {P₁ P₂ P₃ : Submodule K ↥(LinearForms σ K)}
    (h₁ : P₁ ∈ minimalLinearSubspaces f) (h₂ : P₂ ∈ minimalLinearSubspaces f)
    (h₃ : P₃ ∈ minimalLinearSubspaces f)
    (h12 : P₁ ⊓ P₂ = ⊥) (h13 : P₁ ⊓ P₃ = ⊥) (h23 : P₂ ⊓ P₃ = ⊥) :
    DependsOnAtMost (sliceRank f * (sliceRank f + 3) / 2) f := by
  have hgen := deg3_trivial_intersect_estimate_general hf3 h₁ h₂ h₃ h12 h13 h23
  have hmax : max (3 * sliceRank f) (sliceRank f * (sliceRank f + 3) / 2) =
      sliceRank f * (sliceRank f + 3) / 2 := by
    refine max_eq_right ?_
    have h6 : 6 * sliceRank f ≤ sliceRank f * (sliceRank f + 3) := by nlinarith
    omega
  rwa [hmax] at hgen

/-- Explicit rank-`1` counterexample showing that the hypothesis `3 ≤ sliceRank f` in
`deg3_trivial_intersect_estimate` cannot be dropped: `f = X_0 X_1 X_2 ∈ K[X_0, X_1, X_2]` is
homogeneous of degree `3`, has `sliceRank f = 1`, admits three pairwise disjoint minimal subspaces
`⟨X_0⟩, ⟨X_1⟩, ⟨X_2⟩ ∈ 𝒫_f`, and does not depend on at most `1 * (1 + 3) / 2 = 2` variables. -/
theorem counterexample_deg3_trivial_intersect_rank_one (K : Type*) [Field K] :
    ∃ (f : MvPolynomial (Fin 3) K) (P₁ P₂ P₃ : Submodule K ↥(LinearForms (Fin 3) K)),
      f.IsHomogeneous 3 ∧ sliceRank f = 1 ∧
      P₁ ∈ minimalLinearSubspaces f ∧ P₂ ∈ minimalLinearSubspaces f ∧
      P₃ ∈ minimalLinearSubspaces f ∧
      P₁ ⊓ P₂ = ⊥ ∧ P₁ ⊓ P₃ = ⊥ ∧ P₂ ⊓ P₃ = ⊥ ∧
      ¬ DependsOnAtMost (sliceRank f * (sliceRank f + 3) / 2) f := by
  let f : MvPolynomial (Fin 3) K :=
    MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2
  let P : Fin 3 → Submodule K ↥(LinearForms (Fin 3) K) := fun i ↦
    coordSubspace K (({i} : Finset (Fin 3)) : Set (Fin 3))
  have hf3 : f.IsHomogeneous 3 :=
    ((MvPolynomial.isHomogeneous_X K 0).mul (MvPolynomial.isHomogeneous_X K 1)).mul
      (MvPolynomial.isHomogeneous_X K 2)
  have hf_ne : f ≠ 0 := by
    intro h0
    let d₀ : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1
    have hc1 : f.coeff d₀ = 1 := by
      dsimp [f]
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul, one_mul, MvPolynomial.coeff_monomial]
      simp [d₀]
    have hc0 : f.coeff d₀ = 0 := by rw [h0]; rfl
    exact one_ne_zero (hc1.symm.trans hc0)
  have hf_mem : ∀ i : Fin 3, f ∈ linearIdeal (P i) := by
    intro i
    have hXi : (MvPolynomial.X i : MvPolynomial (Fin 3) K) ∈ linearIdeal (P i) :=
      X_mem_linearIdeal_coordSubspace (by simp)
    fin_cases i
    · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hXi)
    · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hXi)
    · exact Ideal.mul_mem_left _ _ hXi
  have hP_dim : ∀ i : Fin 3, Module.finrank K (P i) = 1 := fun i ↦ by
    simpa [P] using finrank_coordSubspace (K := K) ({i} : Finset (Fin 3))
  have hrk : sliceRank f = 1 := by
    have hle : sliceRank f ≤ 1 := hP_dim 0 ▸ sliceRank_le_of_mem_linearIdeal (hf_mem 0)
    have hne0 : sliceRank f ≠ 0 := fun h0 ↦
      hf_ne ((sliceRank_eq_zero_iff_of_isHomogeneous hf3 (by omega)).mp h0)
    omega
  have hP_min : ∀ i : Fin 3, P i ∈ minimalLinearSubspaces f := fun i ↦
    mem_minimalLinearSubspaces.mpr ⟨(hP_dim i).trans hrk.symm, hf_mem i⟩
  have hdisj : ∀ {i j : Fin 3}, i ≠ j → P i ⊓ P j = ⊥ := by
    intro i j hij
    rw [eq_bot_iff]
    rintro x ⟨hxi, hxj⟩
    rw [Submodule.mem_bot]
    have hspan_i : P i = Submodule.span K ({varLinearForm K i} : Set _) := by
      simp [P, coordSubspace_def]
    have hspan_j : P j = Submodule.span K ({varLinearForm K j} : Set _) := by
      simp [P, coordSubspace_def]
    change x ∈ P i at hxi
    change x ∈ P j at hxj
    rw [hspan_i, Submodule.mem_span_singleton] at hxi
    rw [hspan_j, Submodule.mem_span_singleton] at hxj
    rcases hxi with ⟨a, rfl⟩
    rcases hxj with ⟨b, hb⟩
    have hc := congrArg (fun ℓ : ↥(LinearForms (Fin 3) K) ↦ ℓ.1.coeff (Finsupp.single i 1)) hb
    simp [SetLike.val_smul, MvPolynomial.coeff_X, single_one_eq_iff, hij.symm] at hc
    simp [hc]
  have hLf_top : linearSubspaceSpan f = ⊤ := by
    rw [eq_top_iff]
    intro ℓ _
    have htop : ℓ ∈ Submodule.span K (Set.range (linearFormsBasis (Fin 3) K)) := by
      rw [(linearFormsBasis (Fin 3) K).span_eq]; trivial
    refine Submodule.span_le.mpr ?_ htop
    rintro _ ⟨i, rfl⟩
    rw [linearFormsBasis_apply, SetLike.mem_coe, linearSubspaceSpan_def]
    refine Submodule.mem_iSup_of_mem (P i) (Submodule.mem_iSup_of_mem (hP_min i) ?_)
    exact varLinearForm_mem_coordSubspace (by simp)
  refine ⟨f, P 0, P 1, P 2, hf3, hrk, hP_min 0, hP_min 1, hP_min 2,
    hdisj (by decide), hdisj (by decide), hdisj (by decide), ?_⟩
  intro hdep
  have hle := finrank_linearSubspaceSpan_le_of_dependsOnAtMost hdep
  rw [hLf_top, finrank_top, finrank_linearForms, Fintype.card_fin, hrk] at hle
  omega

/-! ### Section 4.1: Quadratic Generator Containment and Subspace Dichotomy -/

/-- If `f` is a homogeneous cubic in `I = ⨅ i, (P_i)` with `⨅ i, P_i = ⊥` (`[Nonempty ι]`), and
`I_2 ⊆ (P)` for some `P ∈ 𝒫_f`, then `P ≤ ⨆ i, P_i`. -/
theorem le_iSup_of_homogeneousPart_two_le_linearIdeal {ι σ K : Type*} [Field K] [Finite σ]
    [Nonempty ι] (P_fam : ι → Submodule K ↥(LinearForms σ K)) (hInf : ⨅ i, P_fam i = ⊥)
    {f : MvPolynomial σ K} (hf3 : f.IsHomogeneous 3) (hfI : f ∈ ⨅ i, linearIdeal (P_fam i))
    {P : Submodule K ↥(LinearForms σ K)} (hP : P ∈ minimalLinearSubspaces f)
    (hI2 : homogeneousPart (⨅ i, linearIdeal (P_fam i)) 2 ≤ (linearIdeal P).restrictScalars K) :
    P ≤ ⨆ i, P_fam i := by
  let W : Submodule K ↥(LinearForms σ K) := ⨆ i, P_fam i
  obtain ⟨f₀, hf₀_W, _, hf_sub⟩ :=
    exists_cubic_decomp_of_mem_iInf_linearIdeal P_fam hInf hfI hf3
  have hsub_PW : f - f₀ ∈ linearIdeal (P ⊓ W) := by
    refine Submodule.mul_induction_on hf_sub ?_ ?_
    · intro u _ v hv
      have hvP : v ∈ linearIdeal P := hI2 hv
      have hvW : v ∈ linearSubalgebra W :=
        homogeneousPart_two_le_linearSubalgebra_of_iInf_eq_bot P_fam hInf hv
      exact Ideal.mul_mem_left _ _ (mem_linearIdeal_inf_of_mem_linearSubalgebra hvP hvW)
    · intro a b ha hb; exact add_mem ha hb
  have hfP : f ∈ linearIdeal P := (mem_minimalLinearSubspaces.mp hP).2
  have hf₀_P : f₀ ∈ linearIdeal P := by
    have hEq : f₀ = f - (f - f₀) := by abel
    rw [hEq]
    exact sub_mem hfP (linearIdeal_mono inf_le_left hsub_PW)
  have hf₀_PW : f₀ ∈ linearIdeal (P ⊓ W) :=
    mem_linearIdeal_inf_of_mem_linearSubalgebra hf₀_P hf₀_W
  have hf_PW : f ∈ linearIdeal (P ⊓ W) := by
    rw [show f = f₀ + (f - f₀) by abel]
    exact add_mem hf₀_PW hsub_PW
  have hEq := eq_of_le_of_mem_minimalLinearSubspaces hP inf_le_left hf_PW
  exact inf_eq_left.mp hEq

/-- General hyperplane-intersection dichotomy for `r`-dimensional subspaces (`r ≥ 1`): if `(P_i)`
is a nonempty family of `r`-dimensional subspaces such that every distinct pair intersects in
dimension at least `r - 1`, then either `dim_K (⨅_i P_i) ≥ r - 1` or `dim_K (⨆_i P_i) ≤ r + 1`. -/
lemma sub_one_le_finrank_iInf_or_finrank_iSup_le_add_one {ι K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nonempty ι]
    (P : ι → Submodule K V) {r : ℕ} (hr1 : 1 ≤ r)
    (hdim : ∀ i, Module.finrank K (P i) = r)
    (hpairs : ∀ i j, i ≠ j → r - 1 ≤ Module.finrank K ↥(P i ⊓ P j)) :
    r - 1 ≤ Module.finrank K ↥(⨅ i, P i) ∨ Module.finrank K ↥(⨆ i, P i) ≤ r + 1 := by
  have hpairs_all : ∀ i j, r - 1 ≤ Module.finrank K ↥(P i ⊓ P j) := by
    intro i j
    by_cases hij : i = j
    · subst hij; rw [inf_idem, hdim i]; omega
    · exact hpairs i j hij
  by_cases hall_eq : ∀ i j, P i = P j
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    left
    have hEq : (⨅ i, P i) = P i₀ :=
      le_antisymm (iInf_le P i₀) (le_iInf fun i ↦ (hall_eq i₀ i).le)
    rw [hEq, hdim i₀]
    omega
  · push Not at hall_eq
    obtain ⟨i₁, i₂, hne12⟩ := hall_eq
    let L : Submodule K V := P i₁ ⊓ P i₂
    let U : Submodule K V := P i₁ ⊔ P i₂
    have hL_lt : L < P i₁ := lt_of_le_of_ne inf_le_left fun hEq ↦
      hne12 (Submodule.eq_of_le_of_finrank_eq (inf_eq_left.mp hEq)
        ((hdim i₁).trans (hdim i₂).symm))
    have hL_dim : Module.finrank K L = r - 1 := by
      have hlt := Submodule.finrank_lt_finrank_of_lt hL_lt
      have hge := hpairs_all i₁ i₂
      rw [hdim i₁] at hlt
      dsimp only [L] at *
      omega
    have hU_dim : Module.finrank K U = r + 1 := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq (P i₁) (P i₂)
      rw [hdim i₁, hdim i₂, show Module.finrank K ↥(P i₁ ⊓ P i₂) = r - 1 from hL_dim] at hsum
      dsimp only [U] at *
      omega
    by_cases hall_L : ∀ i, L ≤ P i
    · left
      rw [← hL_dim]
      exact Submodule.finrank_mono (le_iInf hall_L)
    · by_cases hall_U : ∀ j, P j ≤ U
      · right
        rw [← hU_dim]
        exact Submodule.finrank_mono (iSup_le hall_U)
      · push Not at hall_L hall_U
        obtain ⟨i, hiL⟩ := hall_L
        obtain ⟨j, hjU⟩ := hall_U
        have hiU : P i ≤ U := by
          have hne_int : P i ⊓ P i₁ ≠ P i ⊓ P i₂ := by
            intro hEq
            have hle_L : P i ⊓ P i₁ ≤ L :=
              le_inf inf_le_right (hEq ▸ inf_le_right)
            have hEq_L : P i ⊓ P i₁ = L :=
              Submodule.eq_of_le_of_finrank_eq hle_L (by
                have h1 := hpairs_all i i₁
                have h2 := Submodule.finrank_mono hle_L
                omega)
            exact hiL (hEq_L ▸ inf_le_left)
          have hlt_sup : P i ⊓ P i₁ < (P i ⊓ P i₁) ⊔ (P i ⊓ P i₂) :=
            lt_of_le_of_ne le_sup_left fun hEq ↦ by
              have hle21 : P i ⊓ P i₂ ≤ P i ⊓ P i₁ := by
                calc
                  P i ⊓ P i₂ ≤ (P i ⊓ P i₁) ⊔ (P i ⊓ P i₂) := le_sup_right
                  _ = P i ⊓ P i₁ := hEq.symm
              refine hne_int (Submodule.eq_of_le_of_finrank_eq hle21 ?_).symm
              have h1 := hpairs_all i i₁
              have h2 := hpairs_all i i₂
              have hle2 := Submodule.finrank_mono hle21
              have hlt1 : P i ⊓ P i₁ < P i := lt_of_le_of_ne inf_le_left fun htop ↦
                hne_int (by
                  have hPi_eq1 : P i = P i₁ := Submodule.eq_of_le_of_finrank_eq
                    (inf_eq_left.mp htop) ((hdim i).trans (hdim i₁).symm)
                  exact (hiL (hPi_eq1 ▸ inf_le_left)).elim)
              have hlt1_dim := Submodule.finrank_lt_finrank_of_lt hlt1
              rw [hdim i] at hlt1_dim
              omega
          have hsup_le_Pi : (P i ⊓ P i₁) ⊔ (P i ⊓ P i₂) ≤ P i :=
            sup_le inf_le_left inf_le_left
          have hPi_eq : (P i ⊓ P i₁) ⊔ (P i ⊓ P i₂) = P i := by
            refine Submodule.eq_of_le_of_finrank_eq hsup_le_Pi ?_
            have h1 := hpairs_all i i₁
            have hlt_dim := Submodule.finrank_lt_finrank_of_lt hlt_sup
            have hle_dim := Submodule.finrank_mono hsup_le_Pi
            rw [hdim i] at hle_dim ⊢
            omega
          rw [← hPi_eq]
          exact sup_le (inf_le_right.trans le_sup_left) (inf_le_right.trans le_sup_right)
        have hjU_eq_L : P j ⊓ U = L := by
          have hlt_j : P j ⊓ U < P j :=
            lt_of_le_of_ne inf_le_left fun hEq ↦ hjU (inf_eq_left.mp hEq)
          have hlt_j_dim := Submodule.finrank_lt_finrank_of_lt hlt_j
          rw [hdim j] at hlt_j_dim
          have h1_le : P j ⊓ P i₁ ≤ P j ⊓ U := inf_le_inf_left (P j) le_sup_left
          have h2_le : P j ⊓ P i₂ ≤ P j ⊓ U := inf_le_inf_left (P j) le_sup_right
          have h1_eq : P j ⊓ P i₁ = P j ⊓ U :=
            Submodule.eq_of_le_of_finrank_eq h1_le (by
              have := hpairs_all j i₁; have := Submodule.finrank_mono h1_le; omega)
          have h2_eq : P j ⊓ P i₂ = P j ⊓ U :=
            Submodule.eq_of_le_of_finrank_eq h2_le (by
              have := hpairs_all j i₂; have := Submodule.finrank_mono h2_le; omega)
          have hle_L : P j ⊓ U ≤ L :=
            le_inf (h1_eq ▸ inf_le_right) (h2_eq ▸ inf_le_right)
          exact Submodule.eq_of_le_of_finrank_eq hle_L (by
            have := hpairs_all j i₁; have := Submodule.finrank_mono h1_le; omega)
        have hij_le_L : P i ⊓ P j ≤ L := by
          intro x ⟨hxi, hxj⟩
          have hxjU : x ∈ P j ⊓ U := ⟨hxj, hiU hxi⟩
          rw [hjU_eq_L] at hxjU
          exact hxjU
        have hij_eq_L : P i ⊓ P j = L :=
          Submodule.eq_of_le_of_finrank_eq hij_le_L (by
            have := hpairs_all i j; have := Submodule.finrank_mono hij_le_L; omega)
        exact (hiL (hij_eq_L ▸ inf_le_left)).elim

/-- If `(P_i)_{i ∈ I}` is a nonempty collection of `3`-dimensional subspaces any two distinct
members of which intersect in a `2`-dimensional subspace, then either `dim_K (⨅_i P_i) ≥ 2` or
`dim_K (⨆_i P_i) ≤ 4`. -/
theorem two_le_finrank_iInf_or_finrank_iSup_le_four {ι K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nonempty ι]
    (P : ι → Submodule K V)
    (hdim : ∀ i, Module.finrank K (P i) = 3)
    (hpairs : ∀ i j, i ≠ j → Module.finrank K ↥(P i ⊓ P j) = 2) :
    2 ≤ Module.finrank K ↥(⨅ i, P i) ∨ Module.finrank K ↥(⨆ i, P i) ≤ 4 :=
  sub_one_le_finrank_iInf_or_finrank_iSup_le_add_one P (by omega) hdim
    fun i j hij ↦ le_of_eq (hpairs i j hij).symm

end

end Papers.arxiv_2206_09121
