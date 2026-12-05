module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanzhong Li, Lvzhou Li, "Optimal exact
   quantum algorithm for the promised element distinctness problem", arXiv:2211.05443,
   https://arxiv.org/abs/2211.05443, DOI: https://doi.org/10.1016/j.tcs.2024.114551. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partial-Bijection Filtration and Transposition Laplacian Bounds on `S_N`

This module develops the elementary Hilbert-space filtration on `ℝ^{S_N}` underlying our
self-contained proof of Rosmanis's `Ω(N^(2/3))` negative-weight adversary lower bound (`ADV±`) for
Promised Element Distinctness with alphabet size `M = N` (Section 3.4, Lemma 3 `thm:lower` of
`arXiv:2211.05443`).

## Main definitions

* `Papers.arxiv_2211_05443.PBijection`: partial bijections `M ⊆ Fin N × Fin N` of size `k`.
* `Papers.arxiv_2211_05443.filtSubspace`: the `k`-junta / partial-bijection filtration subspace
  `V_k ⊆ EuclideanSpace ℝ (Equiv.Perm (Fin N))`.
* `Papers.arxiv_2211_05443.filtAvg`: the averaged orthogonal projection
  `M_K = (1 / K) ∑_{j < K} P_{≤ j}` on `ℝ^{S_N}`.
* `Papers.arxiv_2211_05443.coordDiag`, `Papers.arxiv_2211_05443.rightPerm`: coordinate-value
  diagonal projectors `D_{i, u}` and right-permutation isometries on `ℝ^{S_N}`.

## Main results

* `Papers.arxiv_2211_05443.filtAvg_coordDiff_norm_le`: `‖M_K ∘ Δ_i^Y‖ ≤ 4 / K`.
* `Papers.arxiv_2211_05443.sum_swap_diff_norm_sq_le_on_filtSubspace`: spectral transposition
  Laplacian bound `∑_{i < j} ‖f - R_{(i j)} f‖² ≤ 4 k (N - 1) ‖f‖²` for every `f ∈ V_k`.
* `Papers.arxiv_2211_05443.filtAvg_rightPerm`: `S_N`-equivariance of `M_K`.
-/

public section

namespace Papers.arxiv_2211_05443

open Finset
open scoped RealInnerProductSpace

/-- Real Hilbert space on the symmetric group `S_N`. -/
abbrev PermSpace (N : ℕ) := EuclideanSpace ℝ (Equiv.Perm (Fin N))

/-- Partial bijections on `Fin N` of size `k`: subsets `M ⊆ Fin N × Fin N` of cardinality `k`
whose first and second projections both have cardinality `k`. -/
@[expose] def PBijection (N k : ℕ) :=
  { M : Finset (Fin N × Fin N) //
      M.card = k ∧ (M.image Prod.fst).card = k ∧ (M.image Prod.snd).card = k }

instance (N k : ℕ) : Fintype (PBijection N k) :=
  inferInstanceAs (Fintype { M : Finset (Fin N × Fin N) //
    M.card = k ∧ (M.image Prod.fst).card = k ∧ (M.image Prod.snd).card = k })

instance (N k : ℕ) : DecidableEq (PBijection N k) :=
  inferInstanceAs (DecidableEq { M : Finset (Fin N × Fin N) //
    M.card = k ∧ (M.image Prod.fst).card = k ∧ (M.image Prod.snd).card = k })

/-- A permutation `y ∈ S_N` matches a partial bijection `M` if `y p.1 = p.2` for all `p ∈ M`. -/
@[expose] def permMatches {N k : ℕ} (M : PBijection N k) (y : Equiv.Perm (Fin N)) : Prop :=
  ∀ p ∈ M.val, y p.1 = p.2

instance {N k : ℕ} (M : PBijection N k) : DecidablePred (permMatches M) :=
  fun y ↦ inferInstanceAs (Decidable (∀ p ∈ M.val, y p.1 = p.2))

/-- The constant-1 vector `1_Y ∈ ℝ^{S_N}`. -/
noncomputable def constOnePerm (N : ℕ) : PermSpace N :=
  WithLp.toLp 2 fun _ ↦ (1 : ℝ)

theorem constOnePerm_apply (N : ℕ) (y : Equiv.Perm (Fin N)) : (constOnePerm N).ofLp y = 1 := by
  simp [constOnePerm]

theorem norm_sq_constOnePerm (N : ℕ) : ‖constOnePerm N‖ ^ 2 = (Nat.factorial N : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [constOnePerm_apply, Fintype.card_perm]

/-- Restriction map `Q_k : ℝ^{S_N} → ℝ^{𝒫_k}` summing over permutations matching `M`. -/
noncomputable def pBijProjMap (N k : ℕ) :
    PermSpace N →ₗ[ℝ] EuclideanSpace ℝ (PBijection N k) where
  toFun f := WithLp.toLp 2 fun M ↦ ∑ y : Equiv.Perm (Fin N) with permMatches M y, f.ofLp y
  map_add' f g := by ext M; simp [sum_add_distrib]
  map_smul' c f := by ext M; simp [mul_sum]

/-- Lifting map `Q_k^* : ℝ^{𝒫_k} → ℝ^{S_N}` summing over partial bijections matched by `y`. -/
noncomputable def pBijLiftMap (N k : ℕ) :
    EuclideanSpace ℝ (PBijection N k) →ₗ[ℝ] PermSpace N where
  toFun u := WithLp.toLp 2 fun y ↦ ∑ M : PBijection N k with permMatches M y, u.ofLp M
  map_add' u v := by ext y; simp [sum_add_distrib]
  map_smul' c u := by ext y; simp [mul_sum]

theorem inner_pBijProjMap_eq (N k : ℕ) (f : PermSpace N)
    (u : EuclideanSpace ℝ (PBijection N k)) :
    ⟪pBijProjMap N k f, u⟫ = ⟪f, pBijLiftMap N k u⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [pBijProjMap, pBijLiftMap, LinearMap.coe_mk, AddHom.coe_mk, RCLike.inner_apply,
    conj_trivial, sum_filter, mul_sum, sum_mul, ite_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_comm]

/-- The `k`-th partial-bijection filtration subspace `V_k = range (Q_k^*) ⊆ ℝ^{S_N}`. -/
noncomputable def filtSubspace (N k : ℕ) : Submodule ℝ (PermSpace N) :=
  LinearMap.range (pBijLiftMap N k)

/-- Indicator vector `1_{match M} ∈ V_k` for a single partial bijection `M`. -/
private noncomputable def matchInd {N k : ℕ} (M : PBijection N k) : PermSpace N :=
  WithLp.toLp 2 fun y ↦ if permMatches M y then (1 : ℝ) else 0

private theorem matchInd_mem_filtSubspace {N k : ℕ} (M : PBijection N k) :
    matchInd M ∈ filtSubspace N k := by
  refine ⟨WithLp.toLp 2 fun M' : PBijection N k ↦ if M' = M then (1 : ℝ) else 0, ?_⟩
  ext y
  change (∑ M' : PBijection N k with permMatches M' y, if M' = M then (1 : ℝ) else 0) =
    if permMatches M y then 1 else 0
  rw [sum_filter]
  have hterm : ∀ M' : PBijection N k,
      (if permMatches M' y then if M' = M then (1 : ℝ) else 0 else 0) =
        if M' = M then (if permMatches M y then (1 : ℝ) else 0) else 0 := by
    intro M'
    by_cases h : M' = M
    · subst h; simp
    · simp [h]
  simp_rw [hterm]
  simp

private theorem pBijLiftMap_eq_sum_matchInd {N k : ℕ} (u : EuclideanSpace ℝ (PBijection N k)) :
    pBijLiftMap N k u = ∑ M : PBijection N k, u.ofLp M • matchInd M := by
  ext y
  change (∑ M : PBijection N k with permMatches M y, u.ofLp M) =
    (∑ M : PBijection N k, u.ofLp M • matchInd M).ofLp y
  rw [sum_filter, WithLp.ofLp_sum, Finset.sum_apply]
  refine sum_congr rfl fun M _ ↦ ?_
  simp only [PiLp.smul_apply, smul_eq_mul, matchInd, mul_ite, mul_one, mul_zero]

theorem constOnePerm_mem_filtSubspace_zero (N : ℕ) : constOnePerm N ∈ filtSubspace N 0 := by
  let M0 : PBijection N 0 := ⟨∅, by simp⟩
  have heq : constOnePerm N = matchInd M0 := by
    ext y; simp [constOnePerm, matchInd, permMatches, M0]
  rw [heq]
  exact matchInd_mem_filtSubspace M0

private theorem pBij_fst_inj {N k : ℕ} (M : PBijection N k) :
    Set.InjOn Prod.fst (M.val : Set (Fin N × Fin N)) :=
  Finset.card_image_iff.mp (M.property.2.1.trans M.property.1.symm)

private theorem insert_mem_pBijection {N k : ℕ} (M : PBijection N k) {i u : Fin N}
    (hi : i ∉ M.val.image Prod.fst) (hu : u ∉ M.val.image Prod.snd) :
    (insert (i, u) M.val).card = k + 1 ∧
      ((insert (i, u) M.val).image Prod.fst).card = k + 1 ∧
      ((insert (i, u) M.val).image Prod.snd).card = k + 1 := by
  have hnot : (i, u) ∉ M.val := fun h ↦ hi (mem_image.mpr ⟨(i, u), h, rfl⟩)
  refine ⟨?_, ?_, ?_⟩
  · rw [card_insert_of_notMem hnot, M.property.1]
  · rw [image_insert, card_insert_of_notMem hi, M.property.2.1]
  · rw [image_insert, card_insert_of_notMem hu, M.property.2.2]

theorem filtSubspace_le_succ {N k : ℕ} (hk : k < N) :
    filtSubspace N k ≤ filtSubspace N (k + 1) := by
  rintro f ⟨u, rfl⟩
  rw [pBijLiftMap_eq_sum_matchInd]
  refine Submodule.sum_mem _ fun M _ ↦ Submodule.smul_mem _ _ ?_
  have hNk : (N - k : ℝ) ≠ 0 := by
    have : (k : ℝ) < N := Nat.cast_lt.mpr hk
    linarith
  let extSet : Finset (PBijection N (k + 1)) := univ.filter fun M' ↦ M.val ⊆ M'.val
  have hsum : ∑ M' ∈ extSet, matchInd M' = ((N - k : ℝ)) • matchInd M := by
    ext y
    rw [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    simp only [matchInd]
    by_cases hy : permMatches M y
    · simp only [hy, ↓reduceIte, mul_one]
      have hcard_eq : (extSet.filter fun M' ↦ permMatches M' y).card = N - k := by
        let dom : Finset (Fin N) := M.val.image Prod.fst
        have hcompl_card : domᶜ.card = N - k := by
          rw [card_compl, Fintype.card_fin, M.property.2.1]
        rw [← hcompl_card]
        symm
        have hy_not_snd : ∀ i ∈ domᶜ, y i ∉ M.val.image Prod.snd := by
          intro i hi hmem
          obtain ⟨p, hp, hpeq⟩ := mem_image.mp hmem
          have h1 : y p.1 = y i := (hy p hp).trans hpeq
          have hpi : p.1 = i := y.injective h1
          exact (mem_compl.mp hi) (mem_image.mpr ⟨p, hp, hpi⟩)
        refine Finset.card_bij
          (fun i hi ↦ (⟨insert (i, y i) M.val,
            insert_mem_pBijection M (mem_compl.mp hi) (hy_not_snd i hi)⟩ : PBijection N (k + 1)))
          ?_ ?_ ?_
        · intro i hi
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, subset_insert _ _⟩, fun p hp ↦ ?_⟩
          rcases mem_insert.mp hp with rfl | hpM
          · rfl
          · exact hy p hpM
        · intro i₁ hi₁ i₂ hi₂ heq
          have hval : insert (i₁, y i₁) M.val = insert (i₂, y i₂) M.val := congrArg Subtype.val heq
          have hmem : (i₁, y i₁) ∈ insert (i₂, y i₂) M.val := by
            rw [← hval]; exact mem_insert_self _ _
          rcases mem_insert.mp hmem with h | h
          · exact congrArg Prod.fst h
          · exact ((mem_compl.mp hi₁) (mem_image.mpr ⟨(i₁, y i₁), h, rfl⟩)).elim
        · intro M' hM'
          have hsub : M.val ⊆ M'.val := (mem_filter.mp (mem_filter.mp hM').1).2
          have hy' : permMatches M' y := (mem_filter.mp hM').2
          have hne : M.val ≠ M'.val := fun h ↦ by
            have := congrArg Finset.card h; rw [M.property.1, M'.property.1] at this; omega
          obtain ⟨p, hpM', hpM⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
            ⟨hsub, hne⟩)
          have hp_not_dom : p.1 ∉ dom := by
            intro hdom
            obtain ⟨q, hqM, hq1⟩ := mem_image.mp hdom
            have hqp : q = p := pBij_fst_inj M' (hsub hqM) hpM' hq1
            exact hpM (hqp ▸ hqM)
          refine ⟨p.1, mem_compl.mpr hp_not_dom, Subtype.ext ?_⟩
          change insert (p.1, y p.1) M.val = M'.val
          have hp_eq : (p.1, y p.1) = p := Prod.ext rfl (hy' p hpM')
          rw [hp_eq]
          refine eq_of_subset_of_card_le (insert_subset hpM' hsub) ?_
          rw [card_insert_of_notMem hpM, M.property.1, M'.property.1]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, hcard_eq, Nat.cast_sub hk.le]
    · simp only [hy, ↓reduceIte, mul_zero]
      refine sum_eq_zero fun M' hM' ↦ ?_
      have hsub : M.val ⊆ M'.val := (mem_filter.mp hM').2
      have hnot : ¬ permMatches M' y := fun h' ↦ hy fun p hp ↦ h' p (hsub hp)
      simp [hnot]
  have hmem : ∑ M' ∈ extSet, matchInd M' ∈ filtSubspace N (k + 1) :=
    Submodule.sum_mem _ fun M' _ ↦ matchInd_mem_filtSubspace M'
  rw [hsum] at hmem
  have hinv := Submodule.smul_mem _ (N - k : ℝ)⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ hNk, one_smul] at hinv

theorem filtSubspace_mono {N j k : ℕ} (hjk : j ≤ k) (hk : k ≤ N) :
    filtSubspace N j ≤ filtSubspace N k := by
  induction hjk with
  | refl => exact le_rfl
  | @step m _ ih => exact (ih (by omega)).trans (filtSubspace_le_succ (by omega))

/-! ### Coordinate-Value Diagonal Projectors `D_{i, u}` and `D_{i, u}(V_k) ⊆ V_{k+1}` -/

/-- Diagonal coordinate projector `(D_{i, u} f)(y) = 1_{y i = u} f(y)` on `ℝ^{S_N}`. -/
noncomputable def coordDiag {N : ℕ} (i u : Fin N) : PermSpace N →ₗ[ℝ] PermSpace N where
  toFun f := WithLp.toLp 2 fun y ↦ if y i = u then f.ofLp y else 0
  map_add' f g := by
    ext y
    simp only [WithLp.ofLp_add, Pi.add_apply]
    by_cases h : y i = u <;> simp [h]
  map_smul' c f := by
    ext y
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    by_cases h : y i = u <;> simp [h]

theorem coordDiag_apply {N : ℕ} (i u : Fin N) (f : PermSpace N) (y : Equiv.Perm (Fin N)) :
    (coordDiag i u f).ofLp y = if y i = u then f.ofLp y else 0 := by
  simp [coordDiag]

theorem coordDiag_isSymmetric {N : ℕ} (i u : Fin N) : (coordDiag i u).IsSymmetric := by
  intro f g
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine sum_congr rfl fun y _ ↦ ?_
  simp only [coordDiag_apply, RCLike.inner_apply, conj_trivial]
  by_cases h : y i = u <;> simp [h]

theorem sum_coordDiag {N : ℕ} (i : Fin N) (f : PermSpace N) :
    ∑ u : Fin N, coordDiag i u f = f := by
  ext y
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [coordDiag_apply, sum_ite_eq, mem_univ, ↓reduceIte]

theorem norm_coordDiag_le {N : ℕ} (i u : Fin N) (f : PermSpace N) :
    ‖coordDiag i u f‖ ≤ ‖f‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine sum_le_sum fun y _ ↦ ?_
  rw [coordDiag_apply]
  by_cases h : y i = u
  · simp [h]
  · simp only [h, ↓reduceIte, norm_zero, zero_pow two_ne_zero]; positivity

theorem sum_norm_sq_coordDiag {N : ℕ} (i : Fin N) (f : PermSpace N) :
    ∑ u : Fin N, ‖coordDiag i u f‖ ^ 2 = ‖f‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun y _ ↦ ?_
  have hterm : ∀ u : Fin N, ‖(coordDiag i u f).ofLp y‖ ^ 2 =
      if y i = u then ‖f.ofLp y‖ ^ 2 else 0 := by
    intro u; rw [coordDiag_apply]; by_cases h : y i = u <;> simp [h]
  simp_rw [hterm]
  simp

/-- Core filtration shift: multiplying a vector in `V_k` by `1_{y i = u}` lands in `V_{k+1}`. -/
theorem coordDiag_maps_filtSubspace {N k : ℕ} (hk : k < N) (i u : Fin N)
    {f : PermSpace N} (hf : f ∈ filtSubspace N k) :
    coordDiag i u f ∈ filtSubspace N (k + 1) := by
  obtain ⟨v, rfl⟩ := hf
  rw [pBijLiftMap_eq_sum_matchInd, map_sum]
  refine Submodule.sum_mem _ fun M _ ↦ ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  by_cases hiu : (i, u) ∈ M.val
  · have heq : coordDiag i u (matchInd M) = matchInd M := by
      ext y
      simp only [coordDiag_apply, matchInd]
      by_cases hy : permMatches M y
      · simp [hy, hy (i, u) hiu]
      · simp [hy]
    rw [heq]
    exact filtSubspace_le_succ hk (matchInd_mem_filtSubspace M)
  · by_cases hi : i ∈ M.val.image Prod.fst
    · have hzero : coordDiag i u (matchInd M) = 0 := by
        ext y
        simp only [coordDiag_apply, matchInd, PiLp.zero_apply]
        by_cases hyu : y i = u
        · by_cases hy : permMatches M y
          · obtain ⟨p, hp, hp1⟩ := mem_image.mp hi
            have hp2 : p.2 = u := by have := hy p hp; rw [hp1, hyu] at this; exact this.symm
            have hpeq : p = (i, u) := Prod.ext hp1 hp2
            exact (hiu (hpeq ▸ hp)).elim
          · simp [hyu, hy]
        · simp [hyu]
      rw [hzero]; exact Submodule.zero_mem _
    · by_cases hu : u ∈ M.val.image Prod.snd
      · have hzero : coordDiag i u (matchInd M) = 0 := by
          ext y
          simp only [coordDiag_apply, matchInd, PiLp.zero_apply]
          by_cases hyu : y i = u
          · by_cases hy : permMatches M y
            · obtain ⟨p, hp, hp2⟩ := mem_image.mp hu
              have hp1 : p.1 = i := y.injective ((hy p hp).trans (hp2.trans hyu.symm))
              have hpeq : p = (i, u) := Prod.ext hp1 hp2
              exact (hiu (hpeq ▸ hp)).elim
            · simp [hyu, hy]
          · simp [hyu]
        rw [hzero]; exact Submodule.zero_mem _
      · let M' : PBijection N (k + 1) := ⟨insert (i, u) M.val, insert_mem_pBijection M hi hu⟩
        have heq : coordDiag i u (matchInd M) = matchInd M' := by
          ext y
          simp only [coordDiag_apply, matchInd]
          have hiff : permMatches M' y ↔ y i = u ∧ permMatches M y := by
            constructor
            · intro h
              exact ⟨h (i, u) (mem_insert_self _ _), fun p hp ↦ h p (mem_insert_of_mem hp)⟩
            · rintro ⟨hyu, hy⟩ p hp
              rcases mem_insert.mp hp with rfl | hpM
              · exact hyu
              · exact hy p hpM
          by_cases hyu : y i = u <;> by_cases hy : permMatches M y <;> simp [hiff, hyu, hy]
        rw [heq]
        exact matchInd_mem_filtSubspace M'

/-! ### Averaged Filtration Projection `M_K` and `‖M_K ∘ Δ_i^Y‖ ≤ 4 / K` -/

/-- Orthogonal projection `P_{≤ j}` onto `V_j = filtSubspace N j`. -/
noncomputable def filtProj (N j : ℕ) : PermSpace N →L[ℝ] PermSpace N :=
  (filtSubspace N j).starProjection

private theorem filtProj_inner_eq (N j : ℕ) (f g : PermSpace N) :
    ⟪filtProj N j f, g⟫ = ⟪f, filtProj N j g⟫ :=
  (filtSubspace N j).starProjection_isSymmetric f g

private theorem filtProj_norm_apply_le (N j : ℕ) (f : PermSpace N) :
    ‖filtProj N j f‖ ≤ ‖f‖ :=
  (ContinuousLinearMap.le_opNorm _ f).trans
    (mul_le_of_le_one_left (norm_nonneg f) (filtSubspace N j).starProjection_norm_le)

/-- Averaged projection operator `M_K = (1 / K) ∑_{j < K} P_{≤ j}` on `ℝ^{S_N}`. -/
noncomputable def filtAvg (N K : ℕ) : PermSpace N →L[ℝ] PermSpace N :=
  ((K : ℝ)⁻¹) • ∑ j : Fin K, filtProj N j.val

private theorem filtAvg_apply (N K : ℕ) (f : PermSpace N) :
    filtAvg N K f = ((K : ℝ)⁻¹) • ∑ j : Fin K, filtProj N j.val f := by
  simp [filtAvg]

theorem filtAvg_isSymmetric (N K : ℕ) : (filtAvg N K).toLinearMap.IsSymmetric := by
  intro f g
  change ⟪filtAvg N K f, g⟫ = ⟪f, filtAvg N K g⟫
  rw [filtAvg_apply, filtAvg_apply, inner_smul_left, inner_smul_right, sum_inner, inner_sum]
  simp only [RCLike.conj_to_real]
  congr 1
  exact sum_congr rfl fun j _ ↦ filtProj_inner_eq N j.val f g

theorem filtAvg_norm_le_one {N K : ℕ} (hK : 1 ≤ K) (f : PermSpace N) :
    ‖filtAvg N K f‖ ≤ ‖f‖ := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  rw [filtAvg_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hKpos)]
  calc (K : ℝ)⁻¹ * ‖∑ j : Fin K, filtProj N j.val f‖
      ≤ (K : ℝ)⁻¹ * ∑ j : Fin K, ‖filtProj N j.val f‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_pos.mpr hKpos).le
    _ ≤ (K : ℝ)⁻¹ * ∑ _j : Fin K, ‖f‖ :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦ filtProj_norm_apply_le N j.val f)
          (inv_pos.mpr hKpos).le
    _ = (K : ℝ)⁻¹ * ((K : ℝ) * ‖f‖) := by simp
    _ = ‖f‖ := inv_mul_cancel_left₀ hKpos.ne' ‖f‖

theorem filtAvg_mem_filtSubspace {N K : ℕ} (hK1 : 1 ≤ K) (hKN : K ≤ N) (f : PermSpace N) :
    filtAvg N K f ∈ filtSubspace N (K - 1) := by
  rw [filtAvg_apply]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦ ?_)
  exact filtSubspace_mono (by omega : j.val ≤ K - 1) (by omega)
    (Submodule.starProjection_apply_mem _ f)

theorem filtAvg_constOnePerm {N K : ℕ} (hK1 : 1 ≤ K) (hKN : K ≤ N) :
    filtAvg N K (constOnePerm N) = constOnePerm N := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  rw [filtAvg_apply]
  have hterm : ∀ j : Fin K, filtProj N j.val (constOnePerm N) = constOnePerm N := fun j ↦
    Submodule.starProjection_eq_self_iff.mpr
      (filtSubspace_mono (Nat.zero_le j.val) (by omega) (constOnePerm_mem_filtSubspace_zero N))
  simp_rw [hterm, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hKpos.ne', one_smul]

/-- Key Hilbert-space operator-norm bound: `‖M_K ∘ Δ_i^Y‖ ≤ 4 / K` for `1 ≤ K ≤ N`. -/
theorem filtAvg_coordDiff_norm_le {N K : ℕ} (hK1 : 1 ≤ K) (hKN : K ≤ N) (i : Fin N)
    (f : PermSpace N) :
    ‖filtAvg N K f - ∑ u : Fin N, coordDiag i u (filtAvg N K (coordDiag i u f))‖ ≤
      (4 / (K : ℝ)) * ‖f‖ := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  let T (j : ℕ) : PermSpace N →ₗ[ℝ] PermSpace N :=
    (filtProj N j).toLinearMap -
      ∑ u : Fin N, (coordDiag i u).comp ((filtProj N j).toLinearMap.comp (coordDiag i u))
  have hT_apply : ∀ j g, T j g = filtProj N j g -
      ∑ u : Fin N, coordDiag i u (filtProj N j (coordDiag i u g)) := fun j g ↦ by
    simp [T]
  have hT_symm : ∀ j, (T j).IsSymmetric := by
    intro j g h
    rw [hT_apply, hT_apply, inner_sub_left, inner_sub_right, sum_inner, inner_sum]
    congr 1
    · exact filtProj_inner_eq N j g h
    · refine sum_congr rfl fun u _ ↦ ?_
      rw [coordDiag_isSymmetric, filtProj_inner_eq N j, coordDiag_isSymmetric]
  have hT_norm : ∀ j (g : PermSpace N), ‖T j g‖ ≤ 2 * ‖g‖ := by
    intro j g
    have h1 : ‖filtProj N j g‖ ≤ ‖g‖ := filtProj_norm_apply_le N j g
    have h2_sq : ‖∑ u : Fin N, coordDiag i u (filtProj N j (coordDiag i u g))‖ ^ 2 ≤ ‖g‖ ^ 2 := by
      have horth : ‖∑ u : Fin N, coordDiag i u (filtProj N j (coordDiag i u g))‖ ^ 2 =
          ∑ u : Fin N, ‖coordDiag i u (filtProj N j (coordDiag i u g))‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp_rw [EuclideanSpace.norm_sq_eq]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun y _ ↦ ?_
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        simp only [coordDiag_apply, sum_ite_eq, mem_univ, ↓reduceIte]
        have hterm : ∀ u : Fin N,
            ‖if y i = u then (filtProj N j (coordDiag i u g)).ofLp y else 0‖ ^ 2 =
              if y i = u then ‖(filtProj N j (coordDiag i u g)).ofLp y‖ ^ 2 else 0 := by
          intro u; by_cases h : y i = u <;> simp [h]
        simp_rw [hterm]
        simp
      rw [horth, ← sum_norm_sq_coordDiag i g]
      refine sum_le_sum fun u _ ↦ ?_
      have hle : ‖coordDiag i u (filtProj N j (coordDiag i u g))‖ ≤ ‖coordDiag i u g‖ :=
        (norm_coordDiag_le i u _).trans (filtProj_norm_apply_le N j _)
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle
    have h2 : ‖∑ u : Fin N, coordDiag i u (filtProj N j (coordDiag i u g))‖ ≤ ‖g‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2_sq
    rw [hT_apply]
    calc ‖filtProj N j g - ∑ u : Fin N, coordDiag i u (filtProj N j (coordDiag i u g))‖
        ≤ ‖filtProj N j g‖ + ‖∑ u : Fin N, coordDiag i u (filtProj N j (coordDiag i u g))‖ :=
          norm_sub_le _ _
      _ ≤ ‖g‖ + ‖g‖ := add_le_add h1 h2
      _ = 2 * ‖g‖ := by ring
  have hT_zero_lo : ∀ {j : ℕ}, 1 ≤ j → j ≤ N → ∀ g ∈ filtSubspace N (j - 1), T j g = 0 := by
    intro j hj1 hjN g hg
    have hg_j : g ∈ filtSubspace N j := filtSubspace_mono (by omega) hjN hg
    have hp1 : filtProj N j g = g := Submodule.starProjection_eq_self_iff.mpr hg_j
    have hp2 : ∀ u : Fin N, filtProj N j (coordDiag i u g) = coordDiag i u g := fun u ↦ by
      have hmem := coordDiag_maps_filtSubspace (by omega : j - 1 < N) i u hg
      have hidx : j - 1 + 1 = j := by omega
      rw [hidx] at hmem
      exact Submodule.starProjection_eq_self_iff.mpr hmem
    rw [hT_apply, hp1]
    simp_rw [hp2]
    have hidem : ∀ u : Fin N, coordDiag i u (coordDiag i u g) = coordDiag i u g := fun u ↦ by
      ext y; simp only [coordDiag_apply]; by_cases h : y i = u <;> simp [h]
    simp_rw [hidem, sum_coordDiag, sub_self]
  have hT_zero_hi : ∀ {j : ℕ}, j < N → ∀ g ∈ (filtSubspace N (j + 1))ᗮ, T j g = 0 := by
    intro j hjN g hg
    have hg_j : g ∈ (filtSubspace N j)ᗮ := fun w hw ↦ hg w (filtSubspace_le_succ hjN hw)
    have hp1 : filtProj N j g = 0 := (filtSubspace N j).starProjection_apply_eq_zero_iff.mpr hg_j
    have hp2 : ∀ u : Fin N, filtProj N j (coordDiag i u g) = 0 := fun u ↦ by
      refine (filtSubspace N j).starProjection_apply_eq_zero_iff.mpr fun w hw ↦ ?_
      rw [← coordDiag_isSymmetric]
      exact hg _ (coordDiag_maps_filtSubspace hjN i u hw)
    rw [hT_apply, hp1]
    simp [hp2]
  let E (j : ℕ) : PermSpace N →L[ℝ] PermSpace N :=
    if j = 0 then filtProj N 1 else filtProj N (j + 1) - filtProj N (j - 1)
  have hT_comp_E : ∀ j : Fin K, T j.val (E j.val f) = T j.val f := by
    intro j
    have hjN : j.val < N := by omega
    by_cases hj0 : j.val = 0
    · have hE0 : E j.val f = filtProj N 1 f := by simp [E, hj0]
      rw [hE0]
      have hsub : f - filtProj N 1 f ∈ (filtSubspace N 1)ᗮ := fun w hw ↦ by
        rw [real_inner_comm]
        exact Submodule.starProjection_inner_eq_zero f w hw
      have hz := hT_zero_hi hjN (f - filtProj N 1 f) (by rwa [hj0])
      rw [map_sub, sub_eq_zero] at hz
      exact hz.symm
    · have hEj : E j.val f = filtProj N (j.val + 1) f - filtProj N (j.val - 1) f := by
        simp [E, hj0]
      rw [hEj]
      have hsub : f - filtProj N (j.val + 1) f ∈ (filtSubspace N (j.val + 1))ᗮ := fun w hw ↦ by
        rw [real_inner_comm]
        exact Submodule.starProjection_inner_eq_zero f w hw
      have hz1 := hT_zero_hi hjN (f - filtProj N (j.val + 1) f) hsub
      rw [map_sub, sub_eq_zero] at hz1
      have hz2 := hT_zero_lo (by omega : 1 ≤ j.val) (by omega)
        (filtProj N (j.val - 1) f) (Submodule.starProjection_apply_mem _ f)
      rw [map_sub, hz2, sub_zero, hz1]
  have hT_mem_range : ∀ j : Fin K,
      T j.val f ∈ filtSubspace N (j.val + 1) ∧
        (j.val ≠ 0 → T j.val f ∈ (filtSubspace N (j.val - 1))ᗮ) := by
    intro j
    have hjN : j.val < N := by omega
    constructor
    · have horth : T j.val f ∈ ((filtSubspace N (j.val + 1))ᗮ)ᗮ := fun w hw ↦ by
        rw [real_inner_comm, hT_symm j.val, hT_zero_hi hjN w hw, inner_zero_right]
      rwa [Submodule.orthogonal_orthogonal] at horth
    · intro hj0 w hw
      rw [real_inner_comm, hT_symm j.val, hT_zero_lo (by omega) (by omega) w hw, inner_zero_right]
  have hE_mem_range : ∀ j : Fin K,
      E j.val f ∈ filtSubspace N (j.val + 1) ∧
        (j.val ≠ 0 → E j.val f ∈ (filtSubspace N (j.val - 1))ᗮ) := by
    intro j
    have hjN : j.val < N := by omega
    by_cases hj0 : j.val = 0
    · have hE0 : E j.val f = filtProj N 1 f := by simp [E, hj0]
      rw [hE0]
      exact ⟨by rw [hj0]; exact Submodule.starProjection_apply_mem _ f, fun h ↦ (h hj0).elim⟩
    · have hEj : E j.val f = filtProj N (j.val + 1) f - filtProj N (j.val - 1) f := by
        simp [E, hj0]
      rw [hEj]
      constructor
      · refine Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ f) ?_
        exact filtSubspace_mono (by omega) (by omega) (Submodule.starProjection_apply_mem _ f)
      · intro _ w hw
        have hw1 : w ∈ filtSubspace N (j.val + 1) := filtSubspace_mono (by omega) (by omega) hw
        have h1 : ⟪w, filtProj N (j.val + 1) f⟫ = ⟪w, f⟫ := by
          rw [← filtProj_inner_eq N (j.val + 1)]
          dsimp only [filtProj]
          rw [Submodule.starProjection_eq_self_iff.mpr hw1]
        have h2 : ⟪w, filtProj N (j.val - 1) f⟫ = ⟪w, f⟫ := by
          rw [← filtProj_inner_eq N (j.val - 1)]
          dsimp only [filtProj]
          rw [Submodule.starProjection_eq_self_iff.mpr hw]
        rw [inner_sub_right, h1, h2, sub_self]
  have hpair_orth : ∀ (S : Finset (Fin K))
      (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → a.val + 2 ≤ b.val ∨ b.val + 2 ≤ a.val),
      ‖∑ j ∈ S, T j.val f‖ ≤ 2 * ‖f‖ := by
    intro S hsep
    have hT_orth : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ⟪T a.val f, T b.val f⟫ = 0 := by
      intro a ha b hb hab
      rcases hsep a ha b hb hab with hlt | hlt
      · have h1 : T a.val f ∈ filtSubspace N (b.val - 1) :=
          filtSubspace_mono (by omega) (by omega) (hT_mem_range a).1
        exact (hT_mem_range b).2 (by omega) _ h1
      · have h1 : T b.val f ∈ filtSubspace N (a.val - 1) :=
          filtSubspace_mono (by omega) (by omega) (hT_mem_range b).1
        rw [real_inner_comm]
        exact (hT_mem_range a).2 (by omega) _ h1
    have hE_orth : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ⟪E a.val f, E b.val f⟫ = 0 := by
      intro a ha b hb hab
      rcases hsep a ha b hb hab with hlt | hlt
      · have h1 : E a.val f ∈ filtSubspace N (b.val - 1) :=
          filtSubspace_mono (by omega) (by omega) (hE_mem_range a).1
        exact (hE_mem_range b).2 (by omega) _ h1
      · have h1 : E b.val f ∈ filtSubspace N (a.val - 1) :=
          filtSubspace_mono (by omega) (by omega) (hE_mem_range b).1
        rw [real_inner_comm]
        exact (hE_mem_range a).2 (by omega) _ h1
    have hsum_norm_sq : ∀ (g : Fin K → PermSpace N),
        (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ⟪g a, g b⟫ = 0) →
        ‖∑ j ∈ S, g j‖ ^ 2 = ∑ j ∈ S, ‖g j‖ ^ 2 := by
      intro g hg
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine sum_congr rfl fun a ha ↦ ?_
      rw [inner_sum, ← Finset.add_sum_erase _ _ ha, real_inner_self_eq_norm_sq]
      have hz : ∑ b ∈ S.erase a, ⟪g a, g b⟫ = 0 :=
        sum_eq_zero fun b hb ↦ hg a ha b (mem_of_mem_erase hb) (ne_of_mem_erase hb).symm
      rw [hz, add_zero]
    have hE_proj : ∀ j : Fin K, ⟪f, E j.val f⟫ = ‖E j.val f‖ ^ 2 := by
      intro j
      have hsymm : ∀ w, ⟪w, E j.val f⟫ = ⟪E j.val w, f⟫ := fun w ↦ by
        by_cases hj0 : j.val = 0
        · simp only [E, hj0, ↓reduceIte]; exact (filtProj_inner_eq N 1 w f).symm
        · have hEw : ∀ x, E j.val x = filtProj N (j.val + 1) x - filtProj N (j.val - 1) x :=
            fun x ↦ by simp [E, hj0]
          rw [hEw f, hEw w, inner_sub_right, inner_sub_left,
            filtProj_inner_eq N (j.val + 1), filtProj_inner_eq N (j.val - 1)]
      have hidem : E j.val (E j.val f) = E j.val f := by
        by_cases hj0 : j.val = 0
        · simp only [E, hj0, ↓reduceIte]
          exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ f)
        · have h1 : filtProj N (j.val + 1) (E j.val f) = E j.val f :=
            Submodule.starProjection_eq_self_iff.mpr (hE_mem_range j).1
          have h2 : filtProj N (j.val - 1) (E j.val f) = 0 :=
            (filtSubspace N (j.val - 1)).starProjection_apply_eq_zero_iff.mpr
              ((hE_mem_range j).2 hj0)
          have hEj : E j.val (E j.val f) =
              filtProj N (j.val + 1) (E j.val f) - filtProj N (j.val - 1) (E j.val f) := by
            simp [E, hj0]
          rw [hEj, h1, h2, sub_zero]
      calc ⟪f, E j.val f⟫ = ⟪E j.val f, f⟫ := hsymm f
        _ = ⟪E j.val (E j.val f), f⟫ := by rw [hidem]
        _ = ⟪E j.val f, E j.val f⟫ := (hsymm (E j.val f)).symm
        _ = ‖E j.val f‖ ^ 2 := real_inner_self_eq_norm_sq _
    have hE_sum_le : ∑ j ∈ S, ‖E j.val f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      let w : PermSpace N := ∑ j ∈ S, E j.val f
      have hw_sq : ‖w‖ ^ 2 = ∑ j ∈ S, ‖E j.val f‖ ^ 2 := hsum_norm_sq (fun j ↦ E j.val f) hE_orth
      have hfw : ⟪f, w⟫ = ‖w‖ ^ 2 := by
        dsimp only [w]; rw [inner_sum, hw_sq]; exact sum_congr rfl fun j _ ↦ hE_proj j
      have hdiff : 0 ≤ ‖f - w‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real, hfw] at hdiff
      linarith [hw_sq]
    have hsq : ‖∑ j ∈ S, T j.val f‖ ^ 2 ≤ (2 * ‖f‖) ^ 2 := by
      rw [hsum_norm_sq (fun j ↦ T j.val f) hT_orth]
      calc ∑ j ∈ S, ‖T j.val f‖ ^ 2
          = ∑ j ∈ S, ‖T j.val (E j.val f)‖ ^ 2 :=
            sum_congr rfl fun j _ ↦ by rw [hT_comp_E j]
        _ ≤ ∑ j ∈ S, (2 * ‖E j.val f‖) ^ 2 :=
            sum_le_sum fun j _ ↦ (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hT_norm j.val _)
        _ = 4 * ∑ j ∈ S, ‖E j.val f‖ ^ 2 := by
            rw [mul_sum]; refine sum_congr rfl fun j _ ↦ by ring
        _ ≤ 4 * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_left hE_sum_le (by norm_num)
        _ = (2 * ‖f‖) ^ 2 := by ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  let Se : Finset (Fin K) := univ.filter fun j ↦ j.val % 2 = 0
  let So : Finset (Fin K) := univ.filter fun j ↦ j.val % 2 ≠ 0
  have hsplit : ∑ j : Fin K, T j.val f = (∑ j ∈ Se, T j.val f) + ∑ j ∈ So, T j.val f :=
    (sum_filter_add_sum_filter_not univ (fun j : Fin K ↦ j.val % 2 = 0) _).symm
  have heven := hpair_orth Se fun a ha b hb hab ↦ by
    have ha2 : a.val % 2 = 0 := (mem_filter.mp ha).2
    have hb2 : b.val % 2 = 0 := (mem_filter.mp hb).2
    have hne : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
    omega
  have hodd := hpair_orth So fun a ha b hb hab ↦ by
    have ha2 : a.val % 2 ≠ 0 := (mem_filter.mp ha).2
    have hb2 : b.val % 2 ≠ 0 := (mem_filter.mp hb).2
    have hne : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
    omega
  have hrew : filtAvg N K f - ∑ u : Fin N, coordDiag i u (filtAvg N K (coordDiag i u f)) =
      (K : ℝ)⁻¹ • ∑ j : Fin K, T j.val f := by
    rw [filtAvg_apply]
    have h2 : ∑ u : Fin N, coordDiag i u (filtAvg N K (coordDiag i u f)) =
        (K : ℝ)⁻¹ • ∑ j : Fin K,
          ∑ u : Fin N, coordDiag i u (filtProj N j.val (coordDiag i u f)) := by
      simp_rw [filtAvg_apply, map_smul, map_sum, ← smul_sum]
      congr 1
      rw [Finset.sum_comm]
    rw [h2, ← smul_sub, ← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun j _ ↦ (hT_apply j.val f).symm
  rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hKpos), hsplit]
  calc (K : ℝ)⁻¹ * ‖(∑ j ∈ Se, T j.val f) + ∑ j ∈ So, T j.val f‖
      ≤ (K : ℝ)⁻¹ * (‖∑ j ∈ Se, T j.val f‖ + ‖∑ j ∈ So, T j.val f‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_pos.mpr hKpos).le
    _ ≤ (K : ℝ)⁻¹ * (2 * ‖f‖ + 2 * ‖f‖) :=
        mul_le_mul_of_nonneg_left (add_le_add heven hodd) (inv_pos.mpr hKpos).le
    _ = (4 / (K : ℝ)) * ‖f‖ := by ring

/-! ### Right-Permutation Isometries and `S_N`-Equivariance of `M_K` -/

/-- Right-permutation linear isometry `(rightPerm σ f)(y) = f(y * σ)` on `ℝ^{S_N}`. -/
noncomputable def rightPerm {N : ℕ} (σ : Equiv.Perm (Fin N)) : PermSpace N ≃ₗᵢ[ℝ] PermSpace N where
  toFun f := WithLp.toLp 2 fun y ↦ f.ofLp (y * σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := WithLp.toLp 2 fun y ↦ f.ofLp (y * σ⁻¹)
  left_inv f := by ext y; simp [mul_assoc]
  right_inv f := by ext y; simp [mul_assoc]
  norm_map' f := by
    have hsq : ‖(WithLp.toLp 2 fun y ↦ f.ofLp (y * σ) : PermSpace N)‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ (fun _ ↦ rfl)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem rightPerm_apply {N : ℕ} (σ : Equiv.Perm (Fin N)) (f : PermSpace N)
    (y : Equiv.Perm (Fin N)) : (rightPerm σ f).ofLp y = f.ofLp (y * σ) := by
  simp only [rightPerm, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk]
  rfl

/-- Action of a coordinate permutation `σ` on a partial bijection `M`: `(a, b) ↦ (σ a, b)`. -/
private def pBijPerm {N k : ℕ} (σ : Equiv.Perm (Fin N)) (M : PBijection N k) : PBijection N k :=
  ⟨M.val.image fun p ↦ (σ p.1, p.2), by
    have hinj : Function.Injective (fun p : Fin N × Fin N ↦ (σ p.1, p.2)) := by
      intro p q h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact Prod.ext (σ.injective h1) h2
    refine ⟨?_, ?_, ?_⟩
    · rw [card_image_of_injective _ hinj, M.property.1]
    · have him : (M.val.image fun p ↦ (σ p.1, p.2)).image Prod.fst =
          (M.val.image Prod.fst).image (fun a ↦ σ a) := by
        rw [Finset.image_image, Finset.image_image]
        rfl
      rw [him, card_image_of_injective _ σ.injective, M.property.2.1]
    · have him : (M.val.image fun p ↦ (σ p.1, p.2)).image Prod.snd = M.val.image Prod.snd := by
        ext b; simp
      rw [him, M.property.2.2]⟩

private theorem permMatches_pBijPerm_iff {N k : ℕ} (σ : Equiv.Perm (Fin N))
    (M : PBijection N k) (y : Equiv.Perm (Fin N)) :
    permMatches (pBijPerm σ M) y ↔ permMatches M (y * σ) := by
  constructor
  · intro h p hp
    have := h (σ p.1, p.2) (mem_image.mpr ⟨p, hp, rfl⟩)
    simpa [Equiv.Perm.mul_apply] using this
  · intro h q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    have := h p hp
    simpa [Equiv.Perm.mul_apply] using this

private def pBijPermEquiv {N k : ℕ} (σ : Equiv.Perm (Fin N)) :
    PBijection N k ≃ PBijection N k where
  toFun := pBijPerm σ
  invFun := pBijPerm σ⁻¹
  left_inv M := Subtype.ext <| by ext ⟨a, b⟩; simp [pBijPerm]
  right_inv M := Subtype.ext <| by ext ⟨a, b⟩; simp [pBijPerm]

private theorem pBijPermEquiv_apply {N k : ℕ} (σ : Equiv.Perm (Fin N)) (M : PBijection N k) :
    pBijPermEquiv σ M = pBijPerm σ M := rfl

theorem rightPerm_mem_filtSubspace_iff {N k : ℕ} (σ : Equiv.Perm (Fin N)) (f : PermSpace N) :
    rightPerm σ f ∈ filtSubspace N k ↔ f ∈ filtSubspace N k := by
  have hfwd : ∀ (τ : Equiv.Perm (Fin N)) (g : PermSpace N),
      g ∈ filtSubspace N k → rightPerm τ g ∈ filtSubspace N k := by
    rintro τ _ ⟨u, rfl⟩
    refine ⟨WithLp.toLp 2 fun M ↦ u.ofLp (pBijPerm τ⁻¹ M), ?_⟩
    ext y
    change (∑ M : PBijection N k with permMatches M y, u.ofLp (pBijPerm τ⁻¹ M)) =
      ∑ M : PBijection N k with permMatches M (y * τ), u.ofLp M
    rw [sum_filter, sum_filter]
    refine Fintype.sum_equiv (pBijPermEquiv τ⁻¹) _ _ fun M ↦ ?_
    rw [pBijPermEquiv_apply]
    have hiff : permMatches (pBijPerm τ⁻¹ M) (y * τ) ↔ permMatches M y := by
      have h := permMatches_pBijPerm_iff τ⁻¹ M (y * τ)
      simpa [mul_assoc] using h
    simp [hiff]
  refine ⟨fun h ↦ ?_, hfwd σ f⟩
  have hback := hfwd σ⁻¹ (rightPerm σ f) h
  have hcomp : rightPerm σ⁻¹ (rightPerm σ f) = f := by
    ext y; simp [rightPerm_apply, mul_assoc]
  rwa [hcomp] at hback

theorem filtAvg_rightPerm {N K : ℕ} (σ : Equiv.Perm (Fin N)) (f : PermSpace N) :
    filtAvg N K (rightPerm σ f) = rightPerm σ (filtAvg N K f) := by
  have hproj : ∀ j : ℕ, filtProj N j (rightPerm σ f) = rightPerm σ (filtProj N j f) := fun j ↦ by
    have hmem : rightPerm σ (filtProj N j f) ∈ filtSubspace N j :=
      (rightPerm_mem_filtSubspace_iff σ _).mpr (Submodule.starProjection_apply_mem _ f)
    have hdiff_mem : filtProj N j (rightPerm σ f) - rightPerm σ (filtProj N j f) ∈
        filtSubspace N j :=
      Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ _) hmem
    have horth1 : ∀ w ∈ filtSubspace N j,
        ⟪rightPerm σ f - filtProj N j (rightPerm σ f), w⟫ = 0 := fun w hw ↦
      Submodule.starProjection_inner_eq_zero (rightPerm σ f) w hw
    have horth2 : ∀ w ∈ filtSubspace N j,
        ⟪rightPerm σ f - rightPerm σ (filtProj N j f), w⟫ = 0 := fun w hw ↦ by
      have hw' : rightPerm σ⁻¹ w ∈ filtSubspace N j :=
        (rightPerm_mem_filtSubspace_iff σ⁻¹ w).mpr hw
      have hrec : rightPerm σ (rightPerm σ⁻¹ w) = w := by
        ext y; simp [rightPerm_apply, mul_assoc]
      calc ⟪rightPerm σ f - rightPerm σ (filtProj N j f), w⟫
          = ⟪rightPerm σ (f - filtProj N j f), rightPerm σ (rightPerm σ⁻¹ w)⟫ := by
            rw [map_sub, hrec]
        _ = ⟪f - filtProj N j f, rightPerm σ⁻¹ w⟫ := (rightPerm σ).inner_map_map _ _
        _ = 0 := Submodule.starProjection_inner_eq_zero f _ hw'
    let d : PermSpace N := filtProj N j (rightPerm σ f) - rightPerm σ (filtProj N j f)
    have hzero : ⟪d, d⟫ = 0 := by
      have hsub : d = (rightPerm σ f - rightPerm σ (filtProj N j f)) -
          (rightPerm σ f - filtProj N j (rightPerm σ f)) := by dsimp only [d]; abel
      calc ⟪d, d⟫ = ⟪(rightPerm σ f - rightPerm σ (filtProj N j f)) -
              (rightPerm σ f - filtProj N j (rightPerm σ f)), d⟫ := by rw [← hsub]
        _ = ⟪rightPerm σ f - rightPerm σ (filtProj N j f), d⟫ -
              ⟪rightPerm σ f - filtProj N j (rightPerm σ f), d⟫ := inner_sub_left _ _ _
        _ = 0 := by rw [horth2 d hdiff_mem, horth1 d hdiff_mem, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
  simp_rw [filtAvg_apply, map_smul, map_sum, hproj]

/-! ### Transposition Laplacian Spectral Bound on `filtSubspace N k` -/

/-- Transposition Laplacian `L f = ∑_{i < j} (f - R_{(i j)} f)` on `ℝ^{S_N}`. -/
private noncomputable def lapY (N : ℕ) : PermSpace N →ₗ[ℝ] PermSpace N where
  toFun f := ∑ p : Fin N × Fin N with p.1 < p.2, (f - rightPerm (Equiv.swap p.1 p.2) f)
  map_add' f g := by
    simp only [map_add]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p _ ↦ by abel
  map_smul' c f := by
    simp only [map_smul, ← smul_sub, ← smul_sum, RingHom.id_apply]

/-- Induced transposition Laplacian on `ℝ^{𝒫_k}`. -/
private noncomputable def lapP (N k : ℕ) :
    EuclideanSpace ℝ (PBijection N k) →ₗ[ℝ] EuclideanSpace ℝ (PBijection N k) where
  toFun u := WithLp.toLp 2 fun M ↦
    ∑ p : Fin N × Fin N with p.1 < p.2, (u.ofLp M - u.ofLp (pBijPerm (Equiv.swap p.1 p.2) M))
  map_add' u v := by
    ext M; simp [sub_add_sub_comm, sum_add_distrib]
  map_smul' c u := by
    ext M; simp [← mul_sub, ← mul_sum]

private theorem rightPerm_swap_isSymmetric {N : ℕ} (i j : Fin N) :
    (rightPerm (Equiv.swap i j)).toLinearMap.IsSymmetric := by
  intro f g
  change ⟪rightPerm (Equiv.swap i j) f, g⟫ = ⟪f, rightPerm (Equiv.swap i j) g⟫
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine (Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j)) _ _ fun y ↦ ?_).symm
  simp only [rightPerm_apply, Equiv.coe_mulRight, mul_assoc, Equiv.swap_mul_self, mul_one,
    RCLike.inner_apply, conj_trivial]

private theorem lapY_isSymmetric (N : ℕ) : (lapY N).IsSymmetric := by
  intro f g
  simp only [lapY, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_sum, inner_sub_left,
    inner_sub_right]
  refine sum_congr rfl fun p _ ↦ ?_
  congr 1
  exact rightPerm_swap_isSymmetric p.1 p.2 f g

private theorem two_mul_inner_lapY (N : ℕ) (f : PermSpace N) :
    2 * ⟪f, lapY N f⟫ =
      ∑ p : Fin N × Fin N with p.1 < p.2, ‖f - rightPerm (Equiv.swap p.1 p.2) f‖ ^ 2 := by
  simp only [lapY, LinearMap.coe_mk, AddHom.coe_mk, inner_sum, inner_sub_right, mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [norm_sub_sq_real, LinearIsometryEquiv.norm_map, real_inner_self_eq_norm_sq,
    real_inner_comm (rightPerm (Equiv.swap p.1 p.2) f) f]
  ring

private theorem pBijProjMap_lapY (N k : ℕ) (f : PermSpace N) :
    pBijProjMap N k (lapY N f) = lapP N k (pBijProjMap N k f) := by
  ext M
  change (∑ y : Equiv.Perm (Fin N) with permMatches M y,
      (∑ p : Fin N × Fin N with p.1 < p.2, (f - rightPerm (Equiv.swap p.1 p.2) f)).ofLp y) =
    ∑ p : Fin N × Fin N with p.1 < p.2,
      ((∑ y with permMatches M y, f.ofLp y) -
        ∑ y with permMatches (pBijPerm (Equiv.swap p.1 p.2) M) y, f.ofLp y)
  simp_rw [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_sub, Pi.sub_apply, rightPerm_apply]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [sum_sub_distrib]
  congr 1
  rw [sum_filter, sum_filter]
  refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap p.1 p.2)) _ _ fun y ↦ ?_
  have hiff : permMatches (pBijPerm (Equiv.swap p.1 p.2) M) (y * Equiv.swap p.1 p.2) ↔
      permMatches M y := by
    rw [permMatches_pBijPerm_iff, mul_assoc, Equiv.swap_mul_self, mul_one]
  simp [Equiv.coe_mulRight, hiff]

private theorem lapY_pBijLiftMap (N k : ℕ) (u : EuclideanSpace ℝ (PBijection N k)) :
    lapY N (pBijLiftMap N k u) = pBijLiftMap N k (lapP N k u) := by
  ext y
  change (∑ p : Fin N × Fin N with p.1 < p.2,
      (pBijLiftMap N k u - rightPerm (Equiv.swap p.1 p.2) (pBijLiftMap N k u))).ofLp y =
    ∑ M : PBijection N k with permMatches M y,
      ∑ p : Fin N × Fin N with p.1 < p.2, (u.ofLp M - u.ofLp (pBijPerm (Equiv.swap p.1 p.2) M))
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_comm]
  refine sum_congr rfl fun p _ ↦ ?_
  simp only [WithLp.ofLp_sub, Pi.sub_apply, rightPerm_apply]
  change (∑ M with permMatches M y, u.ofLp M) -
      (∑ M with permMatches M (y * Equiv.swap p.1 p.2), u.ofLp M) =
    ∑ M with permMatches M y, (u.ofLp M - u.ofLp (pBijPerm (Equiv.swap p.1 p.2) M))
  rw [sum_sub_distrib]
  congr 1
  rw [sum_filter, sum_filter]
  refine (Fintype.sum_equiv (pBijPermEquiv (Equiv.swap p.1 p.2)) _ _ fun M ↦ ?_).symm
  rw [pBijPermEquiv_apply]
  have hiff : permMatches (pBijPerm (Equiv.swap p.1 p.2) M) (y * Equiv.swap p.1 p.2) ↔
      permMatches M y := by
    rw [permMatches_pBijPerm_iff, mul_assoc, Equiv.swap_mul_self, mul_one]
  simp [hiff]

/-- Upper bound `⟨u, lapP u⟩ ≤ 2 k (N - 1) ‖u‖²` on `ℝ^{𝒫_k}`. -/
private theorem inner_lapP_le {N k : ℕ} (hN : 1 ≤ N) (u : EuclideanSpace ℝ (PBijection N k)) :
    ⟪u, lapP N k u⟫ ≤ 2 * (k : ℝ) * ((N : ℝ) - 1) * ‖u‖ ^ 2 := by
  have h2 : 2 * ⟪u, lapP N k u⟫ =
      ∑ p : Fin N × Fin N with p.1 < p.2,
        ∑ M : PBijection N k, (u.ofLp M - u.ofLp (pBijPerm (Equiv.swap p.1 p.2) M)) ^ 2 := by
    rw [PiLp.inner_apply, mul_sum]
    simp only [lapP, LinearMap.coe_mk, AddHom.coe_mk, RCLike.inner_apply, conj_trivial]
    have hcomm : ∑ M : PBijection N k,
        2 * ((∑ p : Fin N × Fin N with p.1 < p.2,
          (u.ofLp M - u.ofLp (pBijPerm (Equiv.swap p.1 p.2) M))) * u.ofLp M) =
        ∑ p : Fin N × Fin N with p.1 < p.2,
          2 * ∑ M : PBijection N k,
            u.ofLp M * (u.ofLp M - u.ofLp (pBijPerm (Equiv.swap p.1 p.2) M)) := by
      simp_rw [sum_mul, mul_sum]
      rw [Finset.sum_comm]
      exact sum_congr rfl fun p _ ↦ sum_congr rfl fun M _ ↦ by ring
    rw [hcomm]
    refine sum_congr rfl fun p _ ↦ ?_
    have hinv : ∀ M : PBijection N k,
        pBijPerm (Equiv.swap p.1 p.2) (pBijPerm (Equiv.swap p.1 p.2) M) = M := fun M ↦
      Subtype.ext <| by ext ⟨a, b⟩; simp [pBijPerm]
    have hswap : ∑ M : PBijection N k,
        u.ofLp M * (u.ofLp M - u.ofLp (pBijPerm (Equiv.swap p.1 p.2) M)) =
        ∑ M : PBijection N k,
          u.ofLp (pBijPerm (Equiv.swap p.1 p.2) M) *
            (u.ofLp (pBijPerm (Equiv.swap p.1 p.2) M) - u.ofLp M) :=
      (Fintype.sum_equiv (pBijPermEquiv (Equiv.swap p.1 p.2)) _ _ fun M ↦ by
        rw [pBijPermEquiv_apply, hinv M]).symm
    have hsum2 : 2 * ∑ M : PBijection N k,
        u.ofLp M * (u.ofLp M - u.ofLp (pBijPerm (Equiv.swap p.1 p.2) M)) =
        (∑ M : PBijection N k, u.ofLp M * (u.ofLp M - u.ofLp (pBijPerm (Equiv.swap p.1 p.2) M))) +
        (∑ M : PBijection N k,
          u.ofLp (pBijPerm (Equiv.swap p.1 p.2) M) *
            (u.ofLp (pBijPerm (Equiv.swap p.1 p.2) M) - u.ofLp M)) := by
      rw [← hswap]; ring
    rw [hsum2, ← sum_add_distrib]
    refine sum_congr rfl fun M _ ↦ by ring
  have hfix : ∀ (p : Fin N × Fin N) (M : PBijection N k),
      p.1 ∉ M.val.image Prod.fst → p.2 ∉ M.val.image Prod.fst →
        pBijPerm (Equiv.swap p.1 p.2) M = M := by
    intro p M h1 h2
    refine Subtype.ext ?_
    ext ⟨a, b⟩
    simp only [pBijPerm, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a', b'⟩, hmem, ha, rfl⟩
      have ha1 : a' ≠ p.1 := fun h ↦ h1 (mem_image.mpr ⟨(a', b'), hmem, h⟩)
      have ha2 : a' ≠ p.2 := fun h ↦ h2 (mem_image.mpr ⟨(a', b'), hmem, h⟩)
      have hsw : Equiv.swap p.1 p.2 a' = a' := Equiv.swap_apply_of_ne_of_ne ha1 ha2
      rw [hsw] at ha
      subst ha; exact hmem
    · intro hmem
      have ha1 : a ≠ p.1 := fun h ↦ h1 (mem_image.mpr ⟨(a, b), hmem, h⟩)
      have ha2 : a ≠ p.2 := fun h ↦ h2 (mem_image.mpr ⟨(a, b), hmem, h⟩)
      exact ⟨(a, b), hmem, Equiv.swap_apply_of_ne_of_ne ha1 ha2, rfl⟩
  have hdeg : ∀ M : PBijection N k,
      ((univ : Finset (Fin N × Fin N)).filter
        fun p ↦ p.1 < p.2 ∧ (p.1 ∈ M.val.image Prod.fst ∨ p.2 ∈ M.val.image Prod.fst)).card ≤
        k * (N - 1) := by
    intro M
    let dom := M.val.image Prod.fst
    let S : Finset (Fin N × Fin N) := (dom ×ˢ univ).filter fun q ↦ q.1 ≠ q.2
    let φ : Fin N × Fin N → Fin N × Fin N := fun q ↦ if q.1 < q.2 then q else (q.2, q.1)
    have hsub : (univ.filter fun p : Fin N × Fin N ↦
        p.1 < p.2 ∧ (p.1 ∈ dom ∨ p.2 ∈ dom)) ⊆ S.image φ := by
      intro p hp
      obtain ⟨hlt, hor⟩ := (mem_filter.mp hp).2
      rw [mem_image]
      rcases hor with h1 | h2
      · refine ⟨p, mem_filter.mpr ⟨mem_product.mpr ⟨h1, mem_univ _⟩, hlt.ne⟩, ?_⟩
        simp [φ, hlt]
      · refine ⟨(p.2, p.1), mem_filter.mpr ⟨mem_product.mpr ⟨h2, mem_univ _⟩, hlt.ne'⟩, ?_⟩
        simp [φ, not_lt.mpr hlt.le]
    have hScard : S.card = k * (N - 1) := by
      let emb (a : Fin N) : Fin N ↪ Fin N × Fin N :=
        ⟨fun b ↦ (a, b), fun b₁ b₂ h ↦ congrArg Prod.snd h⟩
      have h1 : S = dom.biUnion fun a ↦ (univ.erase a).map (emb a) := by
        ext ⟨a, b⟩
        simp only [S, emb, mem_filter, mem_product, mem_univ, and_true, mem_biUnion, mem_map,
          mem_erase]
        constructor
        · rintro ⟨ha, hne⟩
          exact ⟨a, ha, b, hne.symm, rfl⟩
        · rintro ⟨a', ha', b', hne, hpair⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
          exact ⟨ha', hne.symm⟩
      rw [h1, card_biUnion]
      · simp [card_erase_of_mem, Fintype.card_fin, dom, M.property.2.1]
      · intro a₁ _ a₂ _ hne
        change Disjoint ((univ.erase a₁).map (emb a₁)) ((univ.erase a₂).map (emb a₂))
        rw [disjoint_left]
        intro ⟨x, y⟩ hx₁ hx₂
        simp only [emb, mem_map, mem_erase, mem_univ, and_true] at hx₁ hx₂
        obtain ⟨b₁, _, h1eq⟩ := hx₁
        obtain ⟨b₂, _, h2eq⟩ := hx₂
        obtain ⟨rfl, _⟩ := Prod.mk.inj h1eq
        obtain ⟨hxa, _⟩ := Prod.mk.inj h2eq
        exact hne hxa.symm
    exact ((card_le_card hsub).trans card_image_le).trans hScard.le
  have h2_le : 2 * ⟪u, lapP N k u⟫ ≤ 4 * (k : ℝ) * ((N : ℝ) - 1) * ‖u‖ ^ 2 := by
    rw [h2]
    let moves (p : Fin N × Fin N) (M : PBijection N k) : Prop :=
      p.1 ∈ M.val.image Prod.fst ∨ p.2 ∈ M.val.image Prod.fst
    have hterm_le : ∀ p : Fin N × Fin N,
        ∑ M : PBijection N k, (u.ofLp M - u.ofLp (pBijPerm (Equiv.swap p.1 p.2) M)) ^ 2 ≤
          4 * ∑ M : PBijection N k, if moves p M then u.ofLp M ^ 2 else 0 := by
      intro p
      have hpoint : ∀ M : PBijection N k,
          (u.ofLp M - u.ofLp (pBijPerm (Equiv.swap p.1 p.2) M)) ^ 2 ≤
            2 * (if moves p M then u.ofLp M ^ 2 else 0) +
            2 * (if moves p (pBijPerm (Equiv.swap p.1 p.2) M)
              then u.ofLp (pBijPerm (Equiv.swap p.1 p.2) M) ^ 2 else 0) := by
        intro M
        by_cases hm : moves p M
        · have hm' : moves p (pBijPerm (Equiv.swap p.1 p.2) M) := by
            rcases hm with h1 | h2
            · obtain ⟨q, hq, hq1⟩ := mem_image.mp h1
              refine Or.inr (mem_image.mpr ⟨(Equiv.swap p.1 p.2 q.1, q.2),
                mem_image.mpr ⟨q, hq, rfl⟩, ?_⟩)
              simp [hq1]
            · obtain ⟨q, hq, hq2⟩ := mem_image.mp h2
              refine Or.inl (mem_image.mpr ⟨(Equiv.swap p.1 p.2 q.1, q.2),
                mem_image.mpr ⟨q, hq, rfl⟩, ?_⟩)
              simp [hq2]
          simp only [hm, hm', ↓reduceIte]
          nlinarith [sq_nonneg (u.ofLp M + u.ofLp (pBijPerm (Equiv.swap p.1 p.2) M))]
        · dsimp only [moves] at hm
          push Not at hm
          rw [hfix p M hm.1 hm.2, sub_self, zero_pow two_ne_zero]
          positivity
      calc ∑ M : PBijection N k, (u.ofLp M - u.ofLp (pBijPerm (Equiv.swap p.1 p.2) M)) ^ 2
          ≤ ∑ M : PBijection N k,
              (2 * (if moves p M then u.ofLp M ^ 2 else 0) +
               2 * (if moves p (pBijPerm (Equiv.swap p.1 p.2) M)
                 then u.ofLp (pBijPerm (Equiv.swap p.1 p.2) M) ^ 2 else 0)) :=
            sum_le_sum fun M _ ↦ hpoint M
        _ = 2 * (∑ M, if moves p M then u.ofLp M ^ 2 else 0) +
            2 * (∑ M, if moves p (pBijPerm (Equiv.swap p.1 p.2) M)
              then u.ofLp (pBijPerm (Equiv.swap p.1 p.2) M) ^ 2 else 0) := by
            rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        _ = 4 * ∑ M, if moves p M then u.ofLp M ^ 2 else 0 := by
            have hbi := Fintype.sum_equiv (pBijPermEquiv (Equiv.swap p.1 p.2))
              (fun M ↦ if moves p (pBijPerm (Equiv.swap p.1 p.2) M)
                then u.ofLp (pBijPerm (Equiv.swap p.1 p.2) M) ^ 2 else 0)
              (fun M ↦ if moves p M then u.ofLp M ^ 2 else 0)
              (fun M ↦ by rw [pBijPermEquiv_apply])
            rw [hbi]; ring
    calc ∑ p : Fin N × Fin N with p.1 < p.2,
            ∑ M : PBijection N k, (u.ofLp M - u.ofLp (pBijPerm (Equiv.swap p.1 p.2) M)) ^ 2
        ≤ ∑ p : Fin N × Fin N with p.1 < p.2,
            4 * ∑ M : PBijection N k, if moves p M then u.ofLp M ^ 2 else 0 :=
          sum_le_sum fun p _ ↦ hterm_le p
      _ = 4 * ∑ M : PBijection N k,
            ∑ p : Fin N × Fin N with p.1 < p.2, if moves p M then u.ofLp M ^ 2 else 0 := by
          rw [← mul_sum, Finset.sum_comm]
      _ = 4 * ∑ M : PBijection N k,
            (((univ : Finset (Fin N × Fin N)).filter
              fun p ↦ p.1 < p.2 ∧ moves p M).card : ℝ) * u.ofLp M ^ 2 := by
          congr 1
          refine sum_congr rfl fun M _ ↦ ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul, filter_filter]
      _ ≤ 4 * ∑ M : PBijection N k, ((k * (N - 1) : ℕ) : ℝ) * u.ofLp M ^ 2 := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun M _ ↦ ?_) (by norm_num)
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hdeg M)) (sq_nonneg _)
      _ = 4 * (k : ℝ) * ((N : ℝ) - 1) * ‖u‖ ^ 2 := by
          rw [← mul_sum, EuclideanSpace.norm_sq_eq]
          simp only [Real.norm_eq_abs, sq_abs, Nat.cast_mul, Nat.cast_sub hN, Nat.cast_one]
          ring
  linarith

/-- **Spectral Transposition Laplacian Bound on `V_k`**: For `1 ≤ N` and every
`f ∈ filtSubspace N k`, `∑_{i < j} ‖f - R_{(i j)} f‖² ≤ 4 k (N - 1) ‖f‖²`. -/
theorem sum_swap_diff_norm_sq_le_on_filtSubspace {N k : ℕ} (hN : 1 ≤ N)
    {f : PermSpace N} (hf : f ∈ filtSubspace N k) :
    ∑ p : Fin N × Fin N with p.1 < p.2, ‖f - rightPerm (Equiv.swap p.1 p.2) f‖ ^ 2 ≤
      4 * (k : ℝ) * ((N : ℝ) - 1) * ‖f‖ ^ 2 := by
  rw [← two_mul_inner_lapY]
  have hinv : ∀ v ∈ filtSubspace N k, lapY N v ∈ filtSubspace N k := by
    rintro _ ⟨u, rfl⟩
    exact ⟨lapP N k u, (lapY_pBijLiftMap N k u).symm⟩
  let lapV : filtSubspace N k →ₗ[ℝ] filtSubspace N k := (lapY N).restrict hinv
  have hsymmV : lapV.IsSymmetric := fun v w ↦ lapY_isSymmetric N v.val w.val
  let n : ℕ := Module.finrank ℝ (filtSubspace N k)
  let b := hsymmV.eigenvectorBasis (rfl : Module.finrank ℝ (filtSubspace N k) = n)
  have heig_le : ∀ r : Fin n, hsymmV.eigenvalues rfl r ≤ 2 * (k : ℝ) * ((N : ℝ) - 1) := by
    intro r
    let v : filtSubspace N k := b r
    have hv_ne : v.val ≠ 0 := by
      have hnorm : ‖v‖ = 1 := b.orthonormal.1 r
      intro h0
      have : v = 0 := Subtype.ext h0
      rw [this, norm_zero] at hnorm
      norm_num at hnorm
    have hQv_ne : pBijProjMap N k v.val ≠ 0 := by
      intro hQ0
      obtain ⟨u, hu⟩ := v.property
      have hzero : ⟪v.val, v.val⟫ = 0 := by
        calc ⟪v.val, v.val⟫
            = ⟪v.val, pBijLiftMap N k u⟫ := by rw [hu]
          _ = ⟪pBijProjMap N k v.val, u⟫ := (inner_pBijProjMap_eq N k v.val u).symm
          _ = 0 := by rw [hQ0, inner_zero_left]
      exact hv_ne (inner_self_eq_zero.mp hzero)
    have hQv_pos : 0 < ‖pBijProjMap N k v.val‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hQv_ne)
    have heig_v : lapY N v.val = (hsymmV.eigenvalues rfl r) • v.val := by
      have h := hsymmV.apply_eigenvectorBasis rfl r
      exact congrArg Subtype.val h
    have hQ_eig : lapP N k (pBijProjMap N k v.val) =
        (hsymmV.eigenvalues rfl r) • (pBijProjMap N k v.val) := by
      rw [← pBijProjMap_lapY, heig_v, map_smul]
    have hbound := inner_lapP_le hN (pBijProjMap N k v.val)
    rw [hQ_eig, inner_smul_right, real_inner_self_eq_norm_sq] at hbound
    exact le_of_mul_le_mul_right hbound hQv_pos
  let fv : filtSubspace N k := ⟨f, hf⟩
  have hinner_eq : ⟪f, lapY N f⟫ =
      ∑ r : Fin n, hsymmV.eigenvalues rfl r * (b.repr fv r) ^ 2 := by
    have h1 : ⟪f, lapY N f⟫ = ⟪fv, lapV fv⟫ := rfl
    rw [h1, ← b.repr.inner_map_map, PiLp.inner_apply]
    refine sum_congr rfl fun r _ ↦ ?_
    have happ := hsymmV.eigenvectorBasis_apply_self_apply rfl fv r
    change ⟪(b.repr fv).ofLp r, (b.repr (lapV fv)).ofLp r⟫ = _
    dsimp only [b] at happ ⊢
    rw [happ]
    simp only [RCLike.inner_apply, conj_trivial, RCLike.ofReal_real_eq_id, id_eq]
    ring
  have hnorm_eq : ‖f‖ ^ 2 = ∑ r : Fin n, (b.repr fv r) ^ 2 := by
    have h1 : ‖f‖ ^ 2 = ‖fv‖ ^ 2 := rfl
    rw [h1, ← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    rfl
  have hle : ⟪f, lapY N f⟫ ≤ 2 * (k : ℝ) * ((N : ℝ) - 1) * ‖f‖ ^ 2 := by
    rw [hinner_eq, hnorm_eq, mul_sum]
    exact sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right (heig_le r) (sq_nonneg _)
  linarith

end Papers.arxiv_2211_05443
