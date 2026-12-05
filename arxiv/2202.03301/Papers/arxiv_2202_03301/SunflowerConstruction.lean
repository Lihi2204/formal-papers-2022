module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Chen, Weijun Fang, Yueqi Chen, Shu-Tao
   Xia, Fang-Wei Fu, Xiangyu Chen, "Some Results on the Improved Bound and Construction of
   Optimal $(r,\delta)$ LRCs", arXiv:2202.03301 (v1), https://arxiv.org/abs/2202.03301. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_03301.GeneralUpperBounds
public import Papers.arxiv_2202_03301.SubspaceCharacterization
public import Mathlib.Algebra.IsPrimePow

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Sunflower Construction and Projective-Plane Bounds for Optimal `(r = 2, δ)` LRCs

Formalizes Section III.B, Section III.C Theorem 3, the
Corollary 1(ii) tightness $n_{\max}(4, 8, 2, 3) = 20$, and Section III.C Lemma 5 and Theorem 4
of `arXiv:2202.03301v1`:

## Main declarations

* `Papers.arxiv_2202_03301.theorem2_prime_necessity`,
  `Papers.arxiv_2202_03301.theorem2_prime_sufficiency`,
  `Papers.arxiv_2202_03301.theorem2_prime_iff`: projective-plane `PG(2, q)` restatement of
  Theorem 2.
* `Papers.arxiv_2202_03301.theorem3_sunflower_construction`,
  `Papers.arxiv_2202_03301.theorem3_sunflower_construction_isPrimePow`,
  `Papers.arxiv_2202_03301.theorem3_isAchievable`,
  `Papers.arxiv_2202_03301.theorem3_isAchievable_of_field`,
  `Papers.arxiv_2202_03301.corollary1_part2_max_4_8_2_3`: $(r=2, \delta)$ sunflower construction
  of length $(\delta + 1)(q + 1)$ and tightness $n_{\max}(4, 8, 2, 3) = 20$.
* `Papers.arxiv_2202_03301.exists_disjoint_private_points`,
  `Papers.arxiv_2202_03301.lemma5_non_sunflower_bound`,
  `Papers.arxiv_2202_03301.lemma5_non_sunflower_bound_floor`: private-point extraction and
  non-sunflower bound.
* `Papers.arxiv_2202_03301.theorem4_upper_bound`,
  `Papers.arxiv_2202_03301.theorem4_upper_bound_floor`,
  `Papers.arxiv_2202_03301.theorem4_maxOptimalDisjointLRCLength_le`,
  `Papers.arxiv_2202_03301.theorem4_maxOptimalDisjointLRCLength_le_floor`: combined upper bound
  on code length.

## Source correspondence

* `main.tex`:
  * Lines 424–426: `theorem2_prime_necessity`, `theorem2_prime_sufficiency`,
    `theorem2_prime_iff`.
  * Lines 433–435: `theorem3_sunflower_construction`,
    `theorem3_sunflower_construction_isPrimePow`, `theorem3_isAchievable`,
    `theorem3_isAchievable_of_field`.
  * Lines 325, 333, 437: `corollary1_part2_max_4_8_2_3`.
  * Lines 444–465: `exists_disjoint_private_points`,
    `lemma5_non_sunflower_bound`, `lemma5_non_sunflower_bound_floor`.
  * Lines 468–473: `theorem4_upper_bound`, `theorem4_upper_bound_floor`,
    `theorem4_maxOptimalDisjointLRCLength_le`, `theorem4_maxOptimalDisjointLRCLength_le_floor`.

## Formalization Notes

In `main.tex` lines 424–426, Theorem 2', like Theorem 2, omits
the hypothesis `3 * (δ + 1) ≤ n` (`3 ≤ ℓ`); sufficiency fails for `ℓ = 1` and `ℓ = 2` (see
`README.md#formalization-notes`). Here `theorem2_prime_necessity` holds unconditionally for all
`n`, while `theorem2_prime_sufficiency` and `theorem2_prime_iff` require `3 ≤ ℓ` /
`3 * (δ + 1) ≤ n`.
-/

public section

namespace Papers.arxiv_2202_03301

open scoped LinearAlgebra.Projectivization

private lemma finite_proj2 (F : Type*) [Field F] [Finite F] : Finite (ℙ F (Fin 3 → F)) :=
  Nat.finite_of_card_ne_zero
    (by rw [FiniteFieldIncidence.natCard_projectivization_fin_three]; positivity)

private lemma reindex_ne_bot {F ι κ : Type*} [Field F] {C : TauCeti.LinearCode F ι}
    (hC : C ≠ ⊥) (e : κ ≃ ι) : TauCeti.reindex C e ≠ ⊥ := fun hbot ↦ hC <| by
  have hre := congrArg (fun D ↦ TauCeti.reindex D e.symm) hbot
  rwa [TauCeti.reindex_reindex, Equiv.symm_trans_self, TauCeti.reindex_refl,
    TauCeti.reindex_bot] at hre

/-! ### 1. Projective-Plane Characterization (`PG(2, q)`) -/

section Theorem2Prime

/-- Projective-plane necessity: every `q`-ary optimal `(n, k, 2δ + 2; 2, δ)` LRC with disjoint
MDS local repair groups (`2 ≤ δ`) yields `ℓ = n / (δ + 1)` distinct projective lines in `PG(2, q)`,
each having at most `q - δ` intersection points with the remaining lines. -/
theorem theorem2_prime_necessity {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq F]
    {C : TauCeti.LinearCode F ι} {δ : ℕ} (hδ : 2 ≤ δ) (hC : C ≠ ⊥)
    (hdisj : HasDisjointMdsRepairGroups C 2 δ)
    (hd : (C : Set (ι → F)).hammingMinDist = 2 * δ + 2)
    (hopt : 2 * δ + 2 = TauCeti.localityBound (Fintype.card ι) (Module.finrank F C) 2 δ) :
    ∃ L : Fin (Fintype.card ι / (δ + 1)) → ℙ F (Fin 3 → F),
      Function.Injective L ∧ ∀ i, lineInterCount L i ≤ Fintype.card F - δ := by
  obtain ⟨V, hV_inj, hV_inter⟩ := theorem2_necessity hδ hC hdisj hd hopt
  let L : Fin (Fintype.card ι / (δ + 1)) → ℙ F (Fin 3 → F) :=
    fun i ↦ (lineEquivTwoSubspace F).symm (V i)
  refine ⟨L, (lineEquivTwoSubspace F).symm.injective.comp hV_inj, fun i ↦ ?_⟩
  rw [lineInterCount_eq_subspaceInterCount]
  have hV_eq : (fun j ↦ lineEquivTwoSubspace F (L j)) = V :=
    funext fun j ↦ (lineEquivTwoSubspace F).apply_symm_apply (V j)
  rw [hV_eq]
  exact hV_inter i

/-- Projective-plane sufficiency: for `3 ≤ ℓ`, `2 ≤ δ`, and `δ + 1 ≤ q`, any `ℓ` distinct
projective lines in `PG(2, q)` with at most `q - δ` intersection points per line yield a `q`-ary
optimal `(ℓ(δ + 1), 2ℓ - 3, 2δ + 2; 2, δ)` LRC with disjoint MDS repair groups. -/
theorem theorem2_prime_sufficiency {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ℓ δ : ℕ} (hℓ : 3 ≤ ℓ) (hδ : 2 ≤ δ) (hq : δ + 1 ≤ Fintype.card F)
    (L : Fin ℓ → ℙ F (Fin 3 → F)) (hinj : Function.Injective L)
    (hinter : ∀ i, lineInterCount L i ≤ Fintype.card F - δ) :
    ∃ C : TauCeti.LinearCode F (Fin (ℓ * (δ + 1))),
      C ≠ ⊥ ∧ Module.finrank F C = 2 * ℓ - 3 ∧ HasDisjointMdsRepairGroups C 2 δ ∧
      (C : Set (Fin (ℓ * (δ + 1)) → F)).hammingMinDist = 2 * δ + 2 ∧
      2 * δ + 2 = TauCeti.localityBound (ℓ * (δ + 1)) (Module.finrank F C) 2 δ := by
  let V : Fin ℓ → {V : Submodule F (Fin 3 → F) // Module.finrank F V = 2} :=
    fun i ↦ lineEquivTwoSubspace F (L i)
  have hV_inj : Function.Injective V := (lineEquivTwoSubspace F).injective.comp hinj
  have hV_inter : ∀ i, subspaceInterCount V i ≤ Fintype.card F - δ := fun i ↦ by
    rw [← lineInterCount_eq_subspaceInterCount]
    exact hinter i
  exact theorem2_sufficiency hℓ hδ hq V hV_inj hV_inter

/-- Projective-plane characterization: for `2 ≤ δ`, `δ + 1 ≤ q`, `(δ + 1) ∣ n`, and
`3 * (δ + 1) ≤ n`, there exists a `q`-ary optimal `(n, k, 2δ + 2; 2, δ)` LRC with disjoint MDS
repair groups if and only if there exist `ℓ = n / (δ + 1)` distinct projective lines in
`PG(2, q)`, each having at most `q - δ` intersection points with the others. -/
theorem theorem2_prime_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n δ : ℕ}
    (hδ : 2 ≤ δ) (hq : δ + 1 ≤ Fintype.card F) (hdvd : (δ + 1) ∣ n)
    (hn : 3 * (δ + 1) ≤ n) :
    (∃ C : TauCeti.LinearCode F (Fin n),
      C ≠ ⊥ ∧ HasDisjointMdsRepairGroups C 2 δ ∧
      (C : Set (Fin n → F)).hammingMinDist = 2 * δ + 2 ∧
      2 * δ + 2 = TauCeti.localityBound n (Module.finrank F C) 2 δ) ↔
    ∃ L : Fin (n / (δ + 1)) → ℙ F (Fin 3 → F),
      Function.Injective L ∧ ∀ i, lineInterCount L i ≤ Fintype.card F - δ := by
  rw [theorem2_iff hδ hq hdvd hn]
  constructor
  · rintro ⟨V, hV_inj, hV_inter⟩
    let L : Fin (n / (δ + 1)) → ℙ F (Fin 3 → F) :=
      fun i ↦ (lineEquivTwoSubspace F).symm (V i)
    refine ⟨L, (lineEquivTwoSubspace F).symm.injective.comp hV_inj, fun i ↦ ?_⟩
    rw [lineInterCount_eq_subspaceInterCount]
    have hV_eq : (fun j ↦ lineEquivTwoSubspace F (L j)) = V :=
      funext fun j ↦ (lineEquivTwoSubspace F).apply_symm_apply (V j)
    rw [hV_eq]
    exact hV_inter i
  · rintro ⟨L, hL_inj, hL_inter⟩
    refine ⟨fun i ↦ lineEquivTwoSubspace F (L i),
      (lineEquivTwoSubspace F).injective.comp hL_inj, fun i ↦ ?_⟩
    rw [← lineInterCount_eq_subspaceInterCount]
    exact hL_inter i

end Theorem2Prime

/-! ### 2. Sunflower Construction and Tightness at `(q = 4, d = 8, r = 2, δ = 3)` -/

section SunflowerConstruction

/-- Sunflower construction over a finite field `F` of cardinality `q`: for `2 ≤ δ` and
`δ + 1 ≤ q`, all `q + 1` projective lines passing through a common point in `PG(2, q)` satisfy
`lineInterCount L i ≤ 1 ≤ q - δ` and yield a `q`-ary optimal
`((δ + 1)(q + 1), 2q - 1, 2δ + 2; 2, δ)` LRC with disjoint MDS repair groups. -/
theorem theorem3_sunflower_construction {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {δ : ℕ} (hδ : 2 ≤ δ) (hq : δ + 1 ≤ Fintype.card F) :
    ∃ C : TauCeti.LinearCode F (Fin ((δ + 1) * (Fintype.card F + 1))),
      C ≠ ⊥ ∧ Module.finrank F C = 2 * Fintype.card F - 1 ∧
      HasDisjointMdsRepairGroups C 2 δ ∧
      (C : Set (Fin ((δ + 1) * (Fintype.card F + 1)) → F)).hammingMinDist = 2 * δ + 2 ∧
      2 * δ + 2 = TauCeti.localityBound ((δ + 1) * (Fintype.card F + 1))
        (Module.finrank F C) 2 δ := by
  classical
  have _ : Finite (ℙ F (Fin 3 → F)) := finite_proj2 F
  let _ := Configuration.ofField.projectivePlane F
  let p₀ : ℙ F (Fin 3 → F) := Projectivization.mk F ![1, 0, 0] (by simp)
  let Sfin := (Set.toFinite {l : ℙ F (Fin 3 → F) | p₀ ∈ l}).toFinset
  have hS_card : Sfin.card = Fintype.card F + 1 := by
    rw [← Set.ncard_coe_finset Sfin, Set.Finite.coe_toFinset]
    exact ncard_lines_through_point_pg2 p₀
  let L : Fin (Fintype.card F + 1) → ℙ F (Fin 3 → F) :=
    fun i ↦ (Sfin.equivFin.symm (Fin.cast hS_card.symm i)).1
  have hL_inj : Function.Injective L := fun i j hij ↦ by
    have h1 := Sfin.equivFin.symm.injective (Subtype.ext hij)
    exact Fin.ext (by simpa using congrArg Fin.val h1)
  have hL_mem : ∀ i, p₀ ∈ L i := fun i ↦
    (Set.toFinite {l : ℙ F (Fin 3 → F) | p₀ ∈ l}).mem_toFinset.mp
      (Sfin.equivFin.symm (Fin.cast hS_card.symm i)).2
  have hinter : ∀ i, lineInterCount L i ≤ Fintype.card F - δ := fun i ↦ by
    rw [lineInterCount_def]
    have hsub : {p : ℙ F (Fin 3 → F) | p ∈ L i ∧ ∃ j, j ≠ i ∧ p ∈ L j} ⊆ ({p₀} : Set _) := by
      rintro p ⟨hpLi, j, hji, hpLj⟩
      have heq := Configuration.Nondegenerate.eq_or_eq hpLi (hL_mem i) hpLj (hL_mem j)
      exact Set.mem_singleton_iff.mpr (heq.resolve_right fun hL ↦ hji.symm (hL_inj hL))
    have hle1 : ({p : ℙ F (Fin 3 → F) | p ∈ L i ∧ ∃ j, j ≠ i ∧ p ∈ L j}).ncard ≤ 1 := by
      simpa using Set.ncard_le_ncard hsub (Set.finite_singleton p₀)
    omega
  obtain ⟨C₀, hC₀, hC₀_dim, hC₀_disj, hC₀_d, hC₀_opt⟩ :=
    theorem2_prime_sufficiency (by omega : 3 ≤ Fintype.card F + 1) hδ hq L hL_inj hinter
  let e : Fin ((δ + 1) * (Fintype.card F + 1)) ≃ Fin ((Fintype.card F + 1) * (δ + 1)) :=
    finCongr (mul_comm _ _)
  let C : TauCeti.LinearCode F (Fin ((δ + 1) * (Fintype.card F + 1))) := TauCeti.reindex C₀ e
  refine ⟨C, reindex_ne_bot hC₀ e, ?_, (hasDisjointMdsRepairGroups_reindex_iff e).mpr hC₀_disj,
    (TauCeti.hammingMinDist_reindex C₀ e).trans hC₀_d, ?_⟩
  · rw [TauCeti.finrank_reindex, hC₀_dim]; omega
  · rw [TauCeti.finrank_reindex, mul_comm (δ + 1)]; exact hC₀_opt

/-- Sunflower construction for any prime power `q` with `2 ≤ δ` and `δ + 1 ≤ q`, via
`GaloisField p m`. -/
theorem theorem3_sunflower_construction_isPrimePow {q δ : ℕ}
    (hq : IsPrimePow q) (hδ : 2 ≤ δ) (hqδ : δ + 1 ≤ q) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
      (C : TauCeti.LinearCode F (Fin ((δ + 1) * (q + 1)))),
      Fintype.card F = q ∧ C ≠ ⊥ ∧ Module.finrank F C = 2 * q - 1 ∧
      HasDisjointMdsRepairGroups C 2 δ ∧
      (C : Set (Fin ((δ + 1) * (q + 1)) → F)).hammingMinDist = 2 * δ + 2 ∧
      2 * δ + 2 = TauCeti.localityBound ((δ + 1) * (q + 1)) (Module.finrank F C) 2 δ := by
  classical
  obtain ⟨p, m, hp, hm, hpm⟩ := (isPrimePow_nat_iff q).mp hq
  have _ : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p m
  have _ : Fintype F := Fintype.ofFinite F
  have _ : DecidableEq F := Classical.decEq F
  have hFq : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p m hm.ne', hpm]
  obtain ⟨C₀, hC₀, hdim, hdisj, hd, hopt⟩ :=
    theorem3_sunflower_construction (F := F) hδ (hFq.symm ▸ hqδ)
  let e : Fin ((δ + 1) * (q + 1)) ≃ Fin ((δ + 1) * (Fintype.card F + 1)) :=
    finCongr (by rw [hFq])
  let C := TauCeti.reindex C₀ e
  refine ⟨F, inferInstance, inferInstance, inferInstance, C, hFq, reindex_ne_bot hC₀ e, ?_,
    (hasDisjointMdsRepairGroups_reindex_iff e).mpr hdisj,
    (TauCeti.hammingMinDist_reindex C₀ e).trans hd, ?_⟩
  · rw [TauCeti.finrank_reindex, hdim, hFq]
  · rw [TauCeti.finrank_reindex, ← hFq]; exact hopt

/-- Achievable-length form of the sunflower construction for any prime power `q ≥ δ + 1` and
`2 ≤ δ`. -/
theorem theorem3_isAchievable {q δ : ℕ} (hq : IsPrimePow q) (hδ : 2 ≤ δ)
    (hqδ : δ + 1 ≤ q) :
    IsAchievableOptimalDisjointLRCLength q ((δ + 1) * (q + 1)) (2 * δ + 2) 2 δ := by
  obtain ⟨F, _, _, _, C, hFq, hC, -, hdisj, hd, hopt⟩ :=
    theorem3_sunflower_construction_isPrimePow hq hδ hqδ
  exact isAchievableOptimalDisjointLRCLength_iff.mpr
    ⟨F, inferInstance, inferInstance, inferInstance, C, hFq, hC, hdisj, hd, hopt⟩

/-- Achievable-length form of the sunflower construction from an explicit finite field `F`. -/
theorem theorem3_isAchievable_of_field {F : Type} [Field F] [Fintype F] {q δ : ℕ}
    (hq : Fintype.card F = q) (hδ : 2 ≤ δ) (hqδ : δ + 1 ≤ q) :
    IsAchievableOptimalDisjointLRCLength q ((δ + 1) * (q + 1)) (2 * δ + 2) 2 δ := by
  classical
  obtain ⟨C₀, hC₀, -, hdisj, hd, hopt⟩ :=
    theorem3_sunflower_construction (F := F) hδ (hq.symm ▸ hqδ)
  let e : Fin ((δ + 1) * (q + 1)) ≃ Fin ((δ + 1) * (Fintype.card F + 1)) :=
    finCongr (by rw [hq])
  let C := TauCeti.reindex C₀ e
  refine isAchievableOptimalDisjointLRCLength_iff.mpr
    ⟨F, inferInstance, inferInstance, inferInstance, C, hq, reindex_ne_bot hC₀ e,
      (hasDisjointMdsRepairGroups_reindex_iff e).mpr hdisj,
      (TauCeti.hammingMinDist_reindex C₀ e).trans hd, ?_⟩
  rw [TauCeti.finrank_reindex, ← hq]
  exact hopt

/-- Exact maximum length at `q = 4, d = 8, r = 2, δ = 3`:
`maxOptimalDisjointLRCLength 4 8 2 3 = 20`, matching the upper bound
`(3 + 1) * ⌊(4^2 + 4 + 1) / (3 + 1)⌋ = 4 * 5 = 20` and the sunflower construction over
`GaloisField 2 2`. -/
theorem corollary1_part2_max_4_8_2_3 : maxOptimalDisjointLRCLength 4 8 2 3 = 20 := by
  have hupper : ∀ n, IsAchievableOptimalDisjointLRCLength 4 n 8 2 3 → n ≤ 20 := by
    intro n hn
    rw [isAchievableOptimalDisjointLRCLength_iff] at hn
    rcases hn with ⟨F, _, _, _, C, hFq, hC, hdisj, hd, hopt⟩
    have hle := corollary1_part2_upper (δ := 3) (by omega) hC hdisj
      (hd.trans (by simpa using hopt)) hd
    rw [Fintype.card_fin, hFq] at hle
    norm_num at hle
    exact hle
  have hpp4 : IsPrimePow 4 :=
    (isPrimePow_nat_iff 4).mpr ⟨2, 2, Nat.prime_two, by omega, by norm_num⟩
  have hach : IsAchievableOptimalDisjointLRCLength 4 20 8 2 3 := by
    simpa using theorem3_isAchievable hpp4 (δ := 3) (by omega) (by omega)
  exact le_antisymm (maxOptimalDisjointLRCLength_le_of_forall_le hupper)
    (le_maxOptimalDisjointLRCLength_of_isAchievable hach ⟨20, hupper⟩)

end SunflowerConstruction

/-! ### 3. Non-Sunflower Bound and Combined Upper Bound -/

section NonSunflowerAndTheorem4

/-- Given `ℓ` lines in `PG(2, q)` satisfying `lineInterCount L i ≤ q - δ` with `δ + 1 ≤ q`,
each line `L i` contains a subset `S i` of `δ + 1` points lying on no other line `L j` (`j ≠ i`);
in particular the sets `S i` are pairwise disjoint. -/
theorem exists_disjoint_private_points {F : Type*} [Field F] [Fintype F] {ℓ δ : ℕ}
    (hq : δ + 1 ≤ Fintype.card F) (L : Fin ℓ → ℙ F (Fin 3 → F))
    (hinter : ∀ i, lineInterCount L i ≤ Fintype.card F - δ) :
    ∃ S : Fin ℓ → Finset (ℙ F (Fin 3 → F)),
      (∀ i, (S i).card = δ + 1) ∧
      (∀ i, ∀ p ∈ S i, p ∈ L i) ∧
      (∀ i j, ∀ p ∈ S i, j ≠ i → p ∉ L j) ∧
      (∀ i j, i ≠ j → Disjoint (S i) (S j)) := by
  classical
  have _ : Finite (ℙ F (Fin 3 → F)) := finite_proj2 F
  have hex : ∀ i : Fin ℓ, ∃ T : Finset (ℙ F (Fin 3 → F)),
      T.card = δ + 1 ∧ (∀ p ∈ T, p ∈ L i) ∧ (∀ j, j ≠ i → ∀ p ∈ T, p ∉ L j) := by
    intro i
    let P_i : Set (ℙ F (Fin 3 → F)) := {p | p ∈ L i}
    let U_i : Set (ℙ F (Fin 3 → F)) := {p | p ∈ L i ∧ ∃ j : Fin ℓ, j ≠ i ∧ p ∈ L j}
    have hU_sub : U_i ⊆ P_i := fun _ hp ↦ hp.1
    have hP_card : P_i.ncard = Fintype.card F + 1 := ncard_points_on_line_pg2 (L i)
    have hU_card : U_i.ncard ≤ Fintype.card F - δ := by
      simpa [U_i, lineInterCount_def] using hinter i
    have hdiff_ge : δ + 1 ≤ (P_i \ U_i).ncard := by
      have hadd := Set.ncard_sdiff_add_ncard_of_subset hU_sub (Set.toFinite P_i)
      omega
    let D_i : Finset (ℙ F (Fin 3 → F)) := (Set.toFinite (P_i \ U_i)).toFinset
    have hD_card : δ + 1 ≤ D_i.card := by
      rwa [← Set.ncard_coe_finset D_i, Set.Finite.coe_toFinset]
    obtain ⟨T, hTD, hTcard⟩ := Finset.exists_subset_card_eq hD_card
    refine ⟨T, hTcard, fun p hp ↦ ?_, fun j hji p hp hpj ↦ ?_⟩
    · exact ((Set.toFinite (P_i \ U_i)).mem_toFinset.mp (hTD hp)).1
    · have hm := (Set.toFinite (P_i \ U_i)).mem_toFinset.mp (hTD hp)
      exact hm.2 ⟨hm.1, j, hji, hpj⟩
  choose S hScard hSmem hSnot using hex
  refine ⟨S, hScard, hSmem, fun i j p hp hji ↦ hSnot i j hji p hp, fun i j hij ↦ ?_⟩
  exact Finset.disjoint_left.mpr fun p hpi hpj ↦ hSnot i j hij.symm p hpi (hSmem j p hpj)

/-- Non-sunflower bound (`ℕ` division): if `ℓ` distinct projective lines in `PG(2, q)` satisfy
`lineInterCount L i ≤ q - δ` (with `δ + 1 ≤ q`) and do not all pass through a common point, then
`ℓ ≤ (q ^ 2 + q + 1) / (δ + 2)`. -/
theorem lemma5_non_sunflower_bound {F : Type*} [Field F] [Fintype F] {ℓ δ : ℕ}
    (hq : δ + 1 ≤ Fintype.card F) {L : Fin ℓ → ℙ F (Fin 3 → F)}
    (hinj : Function.Injective L) (hinter : ∀ i, lineInterCount L i ≤ Fintype.card F - δ)
    (hnonsun : ¬ IsSunflower L) :
    ℓ ≤ (Fintype.card F ^ 2 + Fintype.card F + 1) / (δ + 2) := by
  classical
  have _ : Finite (ℙ F (Fin 3 → F)) := finite_proj2 F
  cases nonempty_fintype (ℙ F (Fin 3 → F))
  let _ := Configuration.ofField.projectivePlane F
  obtain ⟨S, hScard, hSmem, hSnot, hSdisj⟩ := exists_disjoint_private_points hq L hinter
  let P' : Finset (ℙ F (Fin 3 → F)) :=
    Finset.univ \ (Finset.univ : Finset (Fin ℓ)).biUnion S
  have hbi_card : ((Finset.univ : Finset (Fin ℓ)).biUnion S).card = ℓ * (δ + 1) := by
    rw [Finset.card_biUnion (fun i _ j _ hij ↦ hSdisj i j hij)]
    simp [hScard]
  have hP'_add : P'.card + ℓ * (δ + 1) = Fintype.card F ^ 2 + Fintype.card F + 1 := by
    have hs := Finset.card_sdiff_add_card_eq_card
      (Finset.subset_univ ((Finset.univ : Finset (Fin ℓ)).biUnion S))
    change P'.card + ((Finset.univ : Finset (Fin ℓ)).biUnion S).card =
      (Finset.univ : Finset (ℙ F (Fin 3 → F))).card at hs
    rw [hbi_card, Finset.card_univ, ← Nat.card_eq_fintype_card,
      FiniteFieldIncidence.natCard_projectivization_fin_three, Nat.card_eq_fintype_card] at hs
    exact hs
  have hLHS : ∑ i : Fin ℓ, (P'.filter fun p ↦ p ∈ L i).card = ℓ * (Fintype.card F - δ) := by
    have hrow : ∀ i : Fin ℓ, (P'.filter fun p ↦ p ∈ L i).card = Fintype.card F - δ := by
      intro i
      let Li_fin : Finset (ℙ F (Fin 3 → F)) := Finset.univ.filter fun p ↦ p ∈ L i
      have hLi_card : Li_fin.card = Fintype.card F + 1 := by
        rw [← Set.ncard_coe_finset Li_fin]
        simpa [Li_fin] using ncard_points_on_line_pg2 (L i)
      have hfilt_eq : P'.filter (fun p ↦ p ∈ L i) = Li_fin \ S i := by
        ext p
        simp only [Finset.mem_filter, P', Finset.mem_sdiff, Finset.mem_univ, Finset.mem_biUnion,
          true_and, not_exists, Li_fin]
        constructor
        · rintro ⟨hpS, hpLi⟩
          exact ⟨hpLi, hpS i⟩
        · rintro ⟨hpLi, hnpSi⟩
          refine ⟨fun j hpSj ↦ ?_, hpLi⟩
          by_cases hji : j = i
          · exact hnpSi (hji ▸ hpSj)
          · exact hSnot j i p hpSj (Ne.symm hji) hpLi
      have hSi_sub : S i ⊆ Li_fin := fun p hp ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSmem i p hp⟩
      have hadd := Finset.card_sdiff_add_card_eq_card hSi_sub
      rw [hfilt_eq]
      rw [hScard i, hLi_card] at hadd
      omega
    simp [hrow]
  have hRHS_eq : ∑ i : Fin ℓ, (P'.filter fun p ↦ p ∈ L i).card =
      ∑ p ∈ P', (Finset.univ.filter fun i : Fin ℓ ↦ p ∈ L i).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hcol : ∀ p ∈ P', (Finset.univ.filter fun i : Fin ℓ ↦ p ∈ L i).card ≤
      Fintype.card F - δ := by
    intro p _
    have hnk : ∃ k : Fin ℓ, p ∉ L k := by
      by_contra hall
      push Not at hall
      exact hnonsun (isSunflower_iff.mpr ⟨p, hall⟩)
    obtain ⟨k, hpk⟩ := hnk
    let Ip : Finset (Fin ℓ) := Finset.univ.filter fun i ↦ p ∈ L i
    let Uk : Finset (ℙ F (Fin 3 → F)) :=
      Finset.univ.filter fun q ↦ q ∈ L k ∧ ∃ j : Fin ℓ, j ≠ k ∧ q ∈ L j
    have hUk_card : Uk.card = lineInterCount L k := by
      rw [← Set.ncard_coe_finset Uk, lineInterCount_def]
      congr 1
      ext q
      simp [Uk]
    let g : Fin ℓ → ℙ F (Fin 3 → F) := fun i ↦
      if h : L k ≠ L i then
        Configuration.HasPoints.mkPoint (P := ℙ F (Fin 3 → F)) (L := ℙ F (Fin 3 → F)) h
      else p
    have hg_eq : ∀ {i} (hne : L k ≠ L i), g i =
        Configuration.HasPoints.mkPoint (P := ℙ F (Fin 3 → F)) (L := ℙ F (Fin 3 → F)) hne := by
      intro i hne
      dsimp only [g]
      split_ifs
      rfl
    have hg_maps : ∀ i ∈ Ip, g i ∈ Uk := by
      intro i hi
      have hpi : p ∈ L i := (Finset.mem_filter.mp hi).2
      have hik : i ≠ k := fun h ↦ hpk (h ▸ hpi)
      have hne : L k ≠ L i := fun h ↦ hik (hinj h.symm)
      rw [Finset.mem_filter, hg_eq hne]
      have hax := Configuration.HasPoints.mkPoint_ax
        (P := ℙ F (Fin 3 → F)) (L := ℙ F (Fin 3 → F)) hne
      exact ⟨Finset.mem_univ _, hax.1, i, hik, hax.2⟩
    have hg_inj : Set.InjOn g (Ip : Set (Fin ℓ)) := by
      intro i₁ hi₁ i₂ hi₂ hge
      have hpi₁ : p ∈ L i₁ := (Finset.mem_filter.mp hi₁).2
      have hpi₂ : p ∈ L i₂ := (Finset.mem_filter.mp hi₂).2
      have hne₁ : L k ≠ L i₁ := fun h ↦ hpk (h ▸ hpi₁)
      have hne₂ : L k ≠ L i₂ := fun h ↦ hpk (h ▸ hpi₂)
      rw [hg_eq hne₁, hg_eq hne₂] at hge
      let q := Configuration.HasPoints.mkPoint
        (P := ℙ F (Fin 3 → F)) (L := ℙ F (Fin 3 → F)) hne₁
      have hax₁ := Configuration.HasPoints.mkPoint_ax
        (P := ℙ F (Fin 3 → F)) (L := ℙ F (Fin 3 → F)) hne₁
      have hax₂ := Configuration.HasPoints.mkPoint_ax
        (P := ℙ F (Fin 3 → F)) (L := ℙ F (Fin 3 → F)) hne₂
      have hqk : q ∈ L k := hax₁.1
      have hqi₁ : q ∈ L i₁ := hax₁.2
      have hqi₂ : q ∈ L i₂ := by
        dsimp only [q]
        rw [hge]
        exact hax₂.2
      have hpq : p ≠ q := fun h ↦ hpk (h ▸ hqk)
      have heq := Configuration.Nondegenerate.eq_or_eq hpi₁ hqi₁ hpi₂ hqi₂
      exact hinj (heq.resolve_left hpq)
    have hle := Finset.card_le_card_of_injOn g hg_maps hg_inj
    exact hle.trans (hUk_card ▸ hinter k)
  have hmul_le : ℓ * (Fintype.card F - δ) ≤ P'.card * (Fintype.card F - δ) := by
    calc ℓ * (Fintype.card F - δ)
        = ∑ p ∈ P', (Finset.univ.filter fun i : Fin ℓ ↦ p ∈ L i).card :=
          hLHS.symm.trans hRHS_eq
      _ ≤ ∑ _ ∈ P', (Fintype.card F - δ) := Finset.sum_le_sum hcol
      _ = P'.card * (Fintype.card F - δ) := by simp
  have hℓ_le_P' : ℓ ≤ P'.card := Nat.le_of_mul_le_mul_right hmul_le (by omega)
  have hℓ_mul : ℓ * (δ + 2) ≤ Fintype.card F ^ 2 + Fintype.card F + 1 := by
    have h1 : ℓ * (δ + 2) = ℓ + ℓ * (δ + 1) := by ring
    omega
  exact (Nat.le_div_iff_mul_le (by omega : 0 < δ + 2)).mpr hℓ_mul

/-- Non-sunflower bound (`Nat.floor` over `ℝ`): under the hypotheses of
`lemma5_non_sunflower_bound`, `ℓ ≤ ⌊(q ^ 2 + q + 1) / (δ + 2)⌋`. -/
theorem lemma5_non_sunflower_bound_floor {F : Type*} [Field F] [Fintype F] {ℓ δ : ℕ}
    (hq : δ + 1 ≤ Fintype.card F) {L : Fin ℓ → ℙ F (Fin 3 → F)}
    (hinj : Function.Injective L) (hinter : ∀ i, lineInterCount L i ≤ Fintype.card F - δ)
    (hnonsun : ¬ IsSunflower L) :
    ℓ ≤ Nat.floor (((Fintype.card F : ℝ) ^ 2 + (Fintype.card F : ℝ) + 1) / ((δ : ℝ) + 2)) := by
  rw [show Nat.floor (((Fintype.card F : ℝ) ^ 2 + (Fintype.card F : ℝ) + 1) / ((δ : ℝ) + 2)) =
      (Fintype.card F ^ 2 + Fintype.card F + 1) / (δ + 2) by
    rw [← Nat.floor_div_eq_div (K := ℝ)]; push_cast; rfl]
  exact lemma5_non_sunflower_bound hq hinj hinter hnonsun

/-- Combined upper bound (`ℕ` division): for `2 ≤ δ` and `δ + 1 ≤ q`, any `q`-ary optimal
`(n, k, 2δ + 2; 2, δ)` LRC with disjoint MDS local repair groups satisfies
`n ≤ max ((δ + 1) * (q + 1)) ((δ + 1) * ((q ^ 2 + q + 1) / (δ + 2)))`. -/
theorem theorem4_upper_bound {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] {C : TauCeti.LinearCode F ι} {δ : ℕ} (hδ : 2 ≤ δ)
    (hq : δ + 1 ≤ Fintype.card F) (hC : C ≠ ⊥)
    (hdisj : HasDisjointMdsRepairGroups C 2 δ)
    (hd : (C : Set (ι → F)).hammingMinDist = 2 * δ + 2)
    (hopt : 2 * δ + 2 = TauCeti.localityBound (Fintype.card ι) (Module.finrank F C) 2 δ) :
    Fintype.card ι ≤
      max ((δ + 1) * (Fintype.card F + 1))
        ((δ + 1) * ((Fintype.card F ^ 2 + Fintype.card F + 1) / (δ + 2))) := by
  classical
  have _ : Finite (ℙ F (Fin 3 → F)) := finite_proj2 F
  have hdvd : (δ + 1) ∣ Fintype.card ι := by
    simpa [show 2 + δ - 1 = δ + 1 by omega] using hdisj.dvd_card
  have hn_eq : (δ + 1) * (Fintype.card ι / (δ + 1)) = Fintype.card ι :=
    Nat.mul_div_cancel' hdvd
  obtain ⟨L, hL_inj, hinter⟩ := theorem2_prime_necessity hδ hC hdisj hd hopt
  by_cases hsun : IsSunflower L
  · rw [isSunflower_iff] at hsun
    obtain ⟨p, hp⟩ := hsun
    have hsub : Set.range L ⊆ {l : ℙ F (Fin 3 → F) | p ∈ l} := by
      rintro _ ⟨i, rfl⟩
      exact hp i
    have hℓ_le : Fintype.card ι / (δ + 1) ≤ Fintype.card F + 1 := by
      have hcard := Set.ncard_le_ncard hsub (Set.toFinite {l : ℙ F (Fin 3 → F) | p ∈ l})
      rw [Set.ncard_range_of_injective hL_inj, Nat.card_eq_fintype_card, Fintype.card_fin,
        ncard_lines_through_point_pg2 p] at hcard
      exact hcard
    exact le_trans (hn_eq ▸ Nat.mul_le_mul_left (δ + 1) hℓ_le) (le_max_left _ _)
  · have hℓ_le := lemma5_non_sunflower_bound hq hL_inj hinter hsun
    exact le_trans (hn_eq ▸ Nat.mul_le_mul_left (δ + 1) hℓ_le) (le_max_right _ _)

/-- Combined upper bound (`Nat.floor` over `ℝ`) for `r = 2`, `d = 2δ + 2`. -/
theorem theorem4_upper_bound_floor {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] {C : TauCeti.LinearCode F ι} {δ : ℕ} (hδ : 2 ≤ δ)
    (hq : δ + 1 ≤ Fintype.card F) (hC : C ≠ ⊥)
    (hdisj : HasDisjointMdsRepairGroups C 2 δ)
    (hd : (C : Set (ι → F)).hammingMinDist = 2 * δ + 2)
    (hopt : 2 * δ + 2 = TauCeti.localityBound (Fintype.card ι) (Module.finrank F C) 2 δ) :
    Fintype.card ι ≤
      max ((δ + 1) * (Fintype.card F + 1))
        ((δ + 1) * Nat.floor (((Fintype.card F : ℝ) ^ 2 + (Fintype.card F : ℝ) + 1) /
          ((δ : ℝ) + 2))) := by
  rw [show Nat.floor (((Fintype.card F : ℝ) ^ 2 + (Fintype.card F : ℝ) + 1) / ((δ : ℝ) + 2)) =
      (Fintype.card F ^ 2 + Fintype.card F + 1) / (δ + 2) by
    rw [← Nat.floor_div_eq_div (K := ℝ)]; push_cast; rfl]
  exact theorem4_upper_bound hδ hq hC hdisj hd hopt

/-- Maximum-length form (`ℕ` division) of `theorem4_upper_bound`: for `2 ≤ δ` and `δ + 1 ≤ q`,
the maximum achievable optimal disjoint LRC length at `d = 2δ + 2, r = 2` is at most
`max ((δ + 1) * (q + 1)) ((δ + 1) * ((q ^ 2 + q + 1) / (δ + 2)))`. -/
theorem theorem4_maxOptimalDisjointLRCLength_le {q δ : ℕ} (hδ : 2 ≤ δ) (hq : δ + 1 ≤ q) :
    maxOptimalDisjointLRCLength q (2 * δ + 2) 2 δ ≤
      max ((δ + 1) * (q + 1)) ((δ + 1) * ((q ^ 2 + q + 1) / (δ + 2))) := by
  refine maxOptimalDisjointLRCLength_le_of_forall_le fun n hn ↦ ?_
  rw [isAchievableOptimalDisjointLRCLength_iff] at hn
  rcases hn with ⟨F, _, _, _, C, hFq, hC, hdisj, hd, hopt⟩
  simpa [hFq] using theorem4_upper_bound hδ (hFq.symm ▸ hq) hC hdisj hd
    (by simpa using hopt)

/-- Maximum-length form (`Nat.floor` over `ℝ`) of `theorem4_upper_bound_floor`. -/
theorem theorem4_maxOptimalDisjointLRCLength_le_floor {q δ : ℕ} (hδ : 2 ≤ δ) (hq : δ + 1 ≤ q) :
    maxOptimalDisjointLRCLength q (2 * δ + 2) 2 δ ≤
      max ((δ + 1) * (q + 1))
        ((δ + 1) * Nat.floor (((q : ℝ) ^ 2 + (q : ℝ) + 1) / ((δ : ℝ) + 2))) := by
  rw [show Nat.floor (((q : ℝ) ^ 2 + (q : ℝ) + 1) / ((δ : ℝ) + 2)) =
      (q ^ 2 + q + 1) / (δ + 2) by
    rw [← Nat.floor_div_eq_div (K := ℝ)]; push_cast; rfl]
  exact theorem4_maxOptimalDisjointLRCLength_le hδ hq

end NonSunflowerAndTheorem4

end Papers.arxiv_2202_03301
