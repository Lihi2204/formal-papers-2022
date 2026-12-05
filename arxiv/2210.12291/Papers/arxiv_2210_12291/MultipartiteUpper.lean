module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Araujo, Kareem Benaissa, Richard Bi,
   Sean English, Shengan Wu, Pai Zheng, "Rainbow Connection for Complete Multipartite Graphs",
   arXiv:2210.12291, https://arxiv.org/abs/2210.12291, DOI:
   https://doi.org/10.2140/involve.2025.18.755. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12291.UpperBound

/-!
# Multipartite Three-Coloring Upper Bounds for Section 2

This module formalizes Lemmas 2.3 and 2.4 (including the Case 1 path configuration illustrated in
Figure 3, ) from Section 2 of Igor Araujo, Kareem Benaissa,
Richard Bi, Sean English, Shengan Wu, and Pai Zheng, *Rainbow Connection for Complete Multipartite
Graphs* (`arXiv:2210.12291`), proving that the $3$-edge-coloring $c_{t, K}$
(`multipartiteConstructionColoring`) is rainbow $k$-connected whenever $t \ge 3$ and every part has
size at least $\lceil 2k / (t - 1) \rceil$:

1. **Odd multipartite upper bound (Lemma 2.3)**: for odd $t \ge 3$ and part sizes
   $a_i \ge \lceil 2k / (t - 1) \rceil$, `multipartiteConstructionColoring a` is rainbow
   $k$-connected, hence $\mathrm{rc}_k(K_{a_1, \dots, a_t}) \le 3$
   (`isRainbowKConnectedColoring_multipartiteConstructionColoring_of_odd`,
   `rainbowKConnectionNumber_completeMultipartiteGraph_le_three_of_odd`,
   `rainbowKConnectionNumber_completeMultipartiteGraph_le_three_of_odd_of_mono`).
2. **Even multipartite upper bound (Lemma 2.4 and Figure 3)**: for even $t \ge 4$ and part sizes
   $a_i \ge \lceil 2k / (t - 1) \rceil$, `multipartiteConstructionColoring a` is rainbow
   $k$-connected, hence $\mathrm{rc}_k(K_{a_1, \dots, a_t}) \le 3$
   (`isRainbowKConnectedColoring_multipartiteConstructionColoring_of_even`,
   `rainbowKConnectionNumber_completeMultipartiteGraph_le_three_of_even`,
   `rainbowKConnectionNumber_completeMultipartiteGraph_le_three_of_even_of_mono`).
3. **Combined $t \ge 3$ upper bound**: unifies the odd and even regimes to establish
   $\mathrm{rc}_k(K_{a_1, \dots, a_t}) \le 3$ for all $t \ge 3$ with
   $a_i \ge \lceil 2k / (t - 1) \rceil$
   (`isRainbowKConnectedColoring_multipartiteConstructionColoring`,
   `rainbowKConnectionNumber_completeMultipartiteGraph_le_three`,
   `rainbowKConnectionNumber_completeMultipartiteGraph_le_three_of_mono`).

## Main declarations

- `Papers.arxiv_2210_12291.isRainbowKConnectedColoring_multipartiteConstructionColoring_of_odd`,
  `Papers.arxiv_2210_12291.rainbowKConnectionNumber_completeMultipartiteGraph_le_three_of_odd`
- `rainbowKConnectionNumber_completeMultipartiteGraph_le_three_of_odd_of_mono`
- `Papers.arxiv_2210_12291.isRainbowKConnectedColoring_multipartiteConstructionColoring_of_even`,
  `Papers.arxiv_2210_12291.rainbowKConnectionNumber_completeMultipartiteGraph_le_three_of_even`
- `rainbowKConnectionNumber_completeMultipartiteGraph_le_three_of_even_of_mono`
- `Papers.arxiv_2210_12291.isRainbowKConnectedColoring_multipartiteConstructionColoring`,
  `Papers.arxiv_2210_12291.rainbowKConnectionNumber_completeMultipartiteGraph_le_three`,
  `Papers.arxiv_2210_12291.rainbowKConnectionNumber_completeMultipartiteGraph_le_three_of_mono`

## Source correspondence

Corresponds to `main.tex` lines 331–483:
- Lemma 2.3 (lines 333–378):
  `isRainbowKConnectedColoring_multipartiteConstructionColoring_of_odd`,
  `rainbowKConnectionNumber_completeMultipartiteGraph_le_three_of_odd`,
  `rainbowKConnectionNumber_completeMultipartiteGraph_le_three_of_odd_of_mono`.
- Lemma 2.4 and Figure 3 (, lines 380–482):
  `isRainbowKConnectedColoring_multipartiteConstructionColoring_of_even`,
  `rainbowKConnectionNumber_completeMultipartiteGraph_le_three_of_even`,
  `rainbowKConnectionNumber_completeMultipartiteGraph_le_three_of_even_of_mono`.
- Combined $t \ge 3$ upper bound (lines 331–483):
  `isRainbowKConnectedColoring_multipartiteConstructionColoring`,
  `rainbowKConnectionNumber_completeMultipartiteGraph_le_three`,
  `rainbowKConnectionNumber_completeMultipartiteGraph_le_three_of_mono`.

## Formalization Notes

None.

## Implementation notes

In the odd-`t` proof (line 345 of `main.tex`), the reduction to $u \in A_1$ when at least one
endpoint lies in $A \cup B$ treats $A$ and $B$ symmetrically, whereas $c_{t, K}$ assigns color $1$
to $A$–$X$ edges and color $3$ to $B$–$X$ edges when $t$ is odd; we prove the $u, v \in B$ and
$u \in B, v \in X$ cases explicitly (for $u \in B_{i_0}$ and $v \in X$, the two-step paths
$(u, a_{i, j}, v)$ across all $i, j$ are rainbow of colors $(2, 1)$ or $(3, 1)$).
-/

public section

namespace Papers.arxiv_2210_12291

open SimpleGraph Function

/-! ### Internal Vertex and Rainbow Walk Helpers -/

section WalkHelpers

private def PathWithInternal {V α : Type*} {G : SimpleGraph V} (c : G.EdgeLabeling α)
    {u v : V} (P : G.Walk u v) (S : Set V) : Prop :=
  (∃ w ∈ P.support, w ∈ S) ∧ (∀ w ∈ S, w ≠ u ∧ w ≠ v) ∧
    (∀ w ∈ P.support, w = u ∨ w = v ∨ w ∈ S) ∧ P.IsPath ∧ P.IsRainbow c

private lemma exists_fin_witness_of_pathWithInternal {V α ι : Type*} [Fintype ι]
    {G : SimpleGraph V} {c : G.EdgeLabeling α} {u v : V} {k : ℕ} (hk : k ≤ Fintype.card ι)
    {P : ι → G.Walk u v} {S : ι → Set V}
    (hcand : ∀ i, PathWithInternal c (P i) (S i))
    (hdisj : ∀ i₁ i₂ w, w ∈ S i₁ → w ∈ S i₂ → i₁ = i₂) :
    ∃ Q : Fin k → G.Walk u v, Injective Q ∧ (∀ i, (Q i).IsPath) ∧
      (∀ i, (Q i).IsRainbow c) ∧ Pairwise fun i j ↦ (Q i).InternallyDisjoint (Q j) :=
  exists_fin_witness_of_fintype hk
    (fun i ↦ (hcand i).1) (fun i ↦ (hcand i).2.1) (fun i ↦ (hcand i).2.2.1)
    (fun _ _ hne ↦ Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ hne (hdisj _ _ w hw₁ hw₂))
    (fun i ↦ (hcand i).2.2.2.1) (fun i ↦ (hcand i).2.2.2.2)

private def partAVertex {t s : ℕ} {a : Fin t → ℕ} (ha : ∀ p, s ≤ a p)
    (i : Fin (t / 2)) (j : Fin s) : Σ p : Fin t, Fin (a p) :=
  ⟨⟨i.val, by omega⟩, ⟨j.val, lt_of_lt_of_le j.isLt (ha ⟨i.val, by omega⟩)⟩⟩

private def partBVertex {t s : ℕ} {a : Fin t → ℕ} (ha : ∀ p, s ≤ a p)
    (i : Fin (t / 2)) (j : Fin s) : Σ p : Fin t, Fin (a p) :=
  ⟨⟨t / 2 + i.val, by omega⟩,
    ⟨j.val, lt_of_lt_of_le j.isLt (ha ⟨t / 2 + i.val, by omega⟩)⟩⟩

private def partXVertex {t s : ℕ} (ht_odd : Odd t) {a : Fin t → ℕ} (ha : ∀ p, s ≤ a p)
    (j : Fin s) : Σ p : Fin t, Fin (a p) :=
  ⟨⟨2 * (t / 2), by obtain ⟨m, rfl⟩ := ht_odd; omega⟩,
    ⟨j.val, lt_of_lt_of_le j.isLt (ha ⟨2 * (t / 2), by obtain ⟨m, rfl⟩ := ht_odd; omega⟩)⟩⟩

@[simp]
private lemma partAVertex_fst_val {t s : ℕ} {a : Fin t → ℕ} (ha : ∀ p, s ≤ a p)
    (i : Fin (t / 2)) (j : Fin s) : (partAVertex ha i j).1.val = i.val := rfl

@[simp]
private lemma partBVertex_fst_val {t s : ℕ} {a : Fin t → ℕ} (ha : ∀ p, s ≤ a p)
    (i : Fin (t / 2)) (j : Fin s) : (partBVertex ha i j).1.val = t / 2 + i.val := rfl

@[simp]
private lemma partXVertex_fst_val {t s : ℕ} (ht_odd : Odd t) {a : Fin t → ℕ} (ha : ∀ p, s ≤ a p)
    (j : Fin s) : (partXVertex ht_odd ha j).1.val = 2 * (t / 2) := rfl

@[simp]
private lemma partAVertex_eq_iff {t s : ℕ} {a : Fin t → ℕ} (ha : ∀ p, s ≤ a p)
    {i₁ i₂ : Fin (t / 2)} {j₁ j₂ : Fin s} :
    partAVertex ha i₁ j₁ = partAVertex ha i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ :=
  ⟨fun h ↦ ⟨Fin.ext (congrArg (fun v ↦ v.1.val) h), Fin.ext (congrArg (fun v ↦ v.2.val) h)⟩,
    fun ⟨hi, hj⟩ ↦ by subst hi hj; rfl⟩

@[simp]
private lemma partBVertex_eq_iff {t s : ℕ} {a : Fin t → ℕ} (ha : ∀ p, s ≤ a p)
    {i₁ i₂ : Fin (t / 2)} {j₁ j₂ : Fin s} :
    partBVertex ha i₁ j₁ = partBVertex ha i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ :=
  ⟨fun h ↦ ⟨Fin.ext (by
      have hv : t / 2 + i₁.val = t / 2 + i₂.val := congrArg (fun v ↦ v.1.val) h; omega),
      Fin.ext (congrArg (fun v ↦ v.2.val) h)⟩,
    fun ⟨hi, hj⟩ ↦ by subst hi hj; rfl⟩

@[simp]
private lemma partXVertex_eq_iff {t s : ℕ} (ht_odd : Odd t) {a : Fin t → ℕ} (ha : ∀ p, s ≤ a p)
    {j₁ j₂ : Fin s} :
    partXVertex ht_odd ha j₁ = partXVertex ht_odd ha j₂ ↔ j₁ = j₂ :=
  ⟨fun h ↦ Fin.ext (congrArg (fun v ↦ v.2.val) h), fun hj ↦ by subst hj; rfl⟩

@[simp]
private lemma partAVertex_ne_partBVertex {t s : ℕ} {a : Fin t → ℕ} (ha : ∀ p, s ≤ a p)
    (i₁ i₂ : Fin (t / 2)) (j₁ j₂ : Fin s) :
    partAVertex ha i₁ j₁ ≠ partBVertex ha i₂ j₂ := fun h ↦ by
  have hv : i₁.val = t / 2 + i₂.val := congrArg (fun v ↦ v.1.val) h; omega

@[simp]
private lemma partBVertex_ne_partAVertex {t s : ℕ} {a : Fin t → ℕ} (ha : ∀ p, s ≤ a p)
    (i₁ i₂ : Fin (t / 2)) (j₁ j₂ : Fin s) :
    partBVertex ha i₁ j₁ ≠ partAVertex ha i₂ j₂ :=
  (partAVertex_ne_partBVertex ha i₂ i₁ j₂ j₁).symm

@[simp]
private lemma partAVertex_ne_partXVertex {t s : ℕ} (ht_odd : Odd t) {a : Fin t → ℕ}
    (ha : ∀ p, s ≤ a p) (i : Fin (t / 2)) (j₁ j₂ : Fin s) :
    partAVertex ha i j₁ ≠ partXVertex ht_odd ha j₂ := fun h ↦ by
  have hv : i.val = 2 * (t / 2) := congrArg (fun v ↦ v.1.val) h; omega

@[simp]
private lemma partXVertex_ne_partAVertex {t s : ℕ} (ht_odd : Odd t) {a : Fin t → ℕ}
    (ha : ∀ p, s ≤ a p) (j₁ : Fin s) (i : Fin (t / 2)) (j₂ : Fin s) :
    partXVertex ht_odd ha j₁ ≠ partAVertex ha i j₂ :=
  (partAVertex_ne_partXVertex ht_odd ha i j₂ j₁).symm

@[simp]
private lemma partBVertex_ne_partXVertex {t s : ℕ} (ht_odd : Odd t) {a : Fin t → ℕ}
    (ha : ∀ p, s ≤ a p) (i : Fin (t / 2)) (j₁ j₂ : Fin s) :
    partBVertex ha i j₁ ≠ partXVertex ht_odd ha j₂ := fun h ↦ by
  have hv : t / 2 + i.val = 2 * (t / 2) := congrArg (fun v ↦ v.1.val) h; omega

@[simp]
private lemma partXVertex_ne_partBVertex {t s : ℕ} (ht_odd : Odd t) {a : Fin t → ℕ}
    (ha : ∀ p, s ≤ a p) (j₁ : Fin s) (i : Fin (t / 2)) (j₂ : Fin s) :
    partXVertex ht_odd ha j₁ ≠ partBVertex ha i j₂ :=
  (partBVertex_ne_partXVertex ht_odd ha i j₂ j₁).symm

private lemma multipartiteConstructionSym2_AB_ne_zero {t : ℕ} (a : Fin t → ℕ)
    {u v : Σ p : Fin t, Fin (a p)} (hu : u.1.val < t / 2)
    (hv1 : t / 2 ≤ v.1.val) (hv2 : v.1.val < 2 * (t / 2)) :
    multipartiteConstructionSym2 a s(u, v) ≠ 0 := by
  by_cases h : v.1.val = t / 2 + u.1.val
  · rw [multipartiteConstructionSym2_AB_eq a hu h]; decide
  · rw [multipartiteConstructionSym2_AB_ne a hu hv1 hv2 h]; decide

private lemma multipartiteConstructionSym2_BA_ne_zero {t : ℕ} (a : Fin t → ℕ)
    {u v : Σ p : Fin t, Fin (a p)} (hu1 : t / 2 ≤ u.1.val) (hu2 : u.1.val < 2 * (t / 2))
    (hv : v.1.val < t / 2) :
    multipartiteConstructionSym2 a s(u, v) ≠ 0 := by
  rw [multipartiteConstructionSym2_symm]
  exact multipartiteConstructionSym2_AB_ne_zero a hv hu1 hu2

private lemma mpartAdj {t : ℕ} {a : Fin t → ℕ} {u x : Σ p : Fin t, Fin (a p)}
    (h : u.1.val ≠ x.1.val) :
    (completeMultipartiteGraph (fun p : Fin t ↦ Fin (a p))).Adj u x :=
  Fin.ne_of_val_ne h

private def mpartTwoStep {t : ℕ} {a : Fin t → ℕ} {u x v : Σ p : Fin t, Fin (a p)}
    (hux : u.1.val ≠ x.1.val) (hxv : x.1.val ≠ v.1.val) :
    (completeMultipartiteGraph (fun p : Fin t ↦ Fin (a p))).Walk u v :=
  Walk.twoStep (mpartAdj hux) (mpartAdj hxv)

private def mpartThreeStep {t : ℕ} {a : Fin t → ℕ} {u x y v : Σ p : Fin t, Fin (a p)}
    (hux : u.1.val ≠ x.1.val) (hxy : x.1.val ≠ y.1.val) (hyv : y.1.val ≠ v.1.val) :
    (completeMultipartiteGraph (fun p : Fin t ↦ Fin (a p))).Walk u v :=
  Walk.threeStep (mpartAdj hux) (mpartAdj hxy) (mpartAdj hyv)

private lemma mpartTwoStep_pathWithInternal {t : ℕ} {a : Fin t → ℕ}
    {u x v : Σ p : Fin t, Fin (a p)} (huv : u ≠ v)
    (hux : u.1.val ≠ x.1.val) (hxv : x.1.val ≠ v.1.val)
    (hc : multipartiteConstructionSym2 a s(u, x) ≠ multipartiteConstructionSym2 a s(x, v)) :
    PathWithInternal (multipartiteConstructionColoring a) (mpartTwoStep hux hxv) {x} := by
  refine ⟨⟨x, by rw [mpartTwoStep, Walk.support_twoStep]; simp, by simp⟩, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rcases Set.mem_singleton_iff.mp hw with rfl
    exact ⟨fun h ↦ hux (congrArg (fun z ↦ z.1.val) h.symm),
      fun h ↦ hxv (congrArg (fun z ↦ z.1.val) h)⟩
  · intro w hw
    rw [mpartTwoStep, Walk.support_twoStep] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> simp
  · rw [mpartTwoStep, Walk.isPath_twoStep]; exact huv
  · rw [mpartTwoStep, Walk.isRainbow_twoStep_get, multipartiteConstructionColoring_get,
      multipartiteConstructionColoring_get]
    exact hc

private lemma mpartThreeStep_pathWithInternal {t : ℕ} {a : Fin t → ℕ}
    {u x y v : Σ p : Fin t, Fin (a p)} (huv : u ≠ v)
    (hux : u.1.val ≠ x.1.val) (hxy : x.1.val ≠ y.1.val) (hyv : y.1.val ≠ v.1.val)
    (huy : u.1.val ≠ y.1.val) (hxv : x.1.val ≠ v.1.val)
    {c₁ c₂ c₃ : Fin 3}
    (hc₁ : multipartiteConstructionSym2 a s(u, x) = c₁)
    (hc₂ : multipartiteConstructionSym2 a s(x, y) = c₂)
    (hc₃ : multipartiteConstructionSym2 a s(y, v) = c₃)
    (hdist : c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃) :
    PathWithInternal (multipartiteConstructionColoring a) (mpartThreeStep hux hxy hyv)
      {x, y} := by
  refine ⟨⟨x, by rw [mpartThreeStep, Walk.support_threeStep]; simp, by simp⟩, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw'
    · exact ⟨fun h ↦ hux (congrArg (fun z ↦ z.1.val) h.symm),
        fun h ↦ hxv (congrArg (fun z ↦ z.1.val) h)⟩
    · rcases Set.mem_singleton_iff.mp hw' with rfl
      exact ⟨fun h ↦ huy (congrArg (fun z ↦ z.1.val) h.symm),
        fun h ↦ hyv (congrArg (fun z ↦ z.1.val) h)⟩
  · intro w hw
    rw [mpartThreeStep, Walk.support_threeStep] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> simp
  · rw [mpartThreeStep, Walk.isPath_threeStep]
    exact ⟨fun h ↦ huy (congrArg (fun z ↦ z.1.val) h),
      fun h ↦ hxv (congrArg (fun z ↦ z.1.val) h), huv⟩
  · rw [mpartThreeStep, Walk.isRainbow_threeStep_get, multipartiteConstructionColoring_get,
      multipartiteConstructionColoring_get, multipartiteConstructionColoring_get, hc₁, hc₂, hc₃]
    exact hdist

private lemma le_half_mul_ceil_div_of_odd {k t : ℕ} (ht_odd : Odd t) (ht : 3 ≤ t) :
    k ≤ (t / 2) * ((2 * k + t - 2) / (t - 1)) := by
  have h1 := le_half_pred_mul_ceil_div (k := k) ht_odd ht
  have h2 : (t - 1) / 2 = t / 2 := by obtain ⟨m, rfl⟩ := ht_odd; omega
  rwa [h2] at h1

end WalkHelpers

/-! ### Odd `t ≥ 3` Upper Bound (Lemma 2.3) -/

section OddMultipartiteUpper

private lemma odd_AA {k t : ℕ} (ht_odd : Odd t) (ht : 3 ≤ t) {a : Fin t → ℕ}
    (ha : ∀ p, (2 * k + t - 2) / (t - 1) ≤ a p)
    {u v : Σ p : Fin t, Fin (a p)} (huv : u ≠ v)
    (hu : u.1.val < t / 2) (hv : v.1.val < t / 2) :
    ∃ Q : Fin k → (completeMultipartiteGraph (fun p : Fin t ↦ Fin (a p))).Walk u v,
      Injective Q ∧ (∀ i, (Q i).IsPath) ∧
      (∀ i, (Q i).IsRainbow (multipartiteConstructionColoring a)) ∧
      Pairwise fun i j ↦ (Q i).InternallyDisjoint (Q j) := by
  set s := (2 * k + t - 2) / (t - 1)
  let i₀ : Fin (t / 2) := ⟨u.1.val, hu⟩
  let i₁ : Fin (t / 2) := ⟨v.1.val, hv⟩
  let P : Fin (t / 2) × Fin s →
      (completeMultipartiteGraph (fun p : Fin t ↦ Fin (a p))).Walk u v := fun ⟨i, j⟩ ↦
    if hi₁ : i = i₁ then
      mpartThreeStep (x := partXVertex ht_odd ha j) (y := partBVertex ha i₁ j)
        (by simp; omega) (by simp; omega) (by simp; omega)
    else if hi₀ : i = i₀ then
      mpartTwoStep (x := partBVertex ha i₀ j) (by simp; omega) (by simp; omega)
    else
      mpartThreeStep (x := partAVertex ha i j) (y := partBVertex ha i j)
        (by have : i.val ≠ u.1.val := fun h ↦ hi₀ (Fin.ext h); simp; omega)
        (by simp; omega) (by simp; omega)
  let S : Fin (t / 2) × Fin s → Set (Σ p : Fin t, Fin (a p)) := fun ⟨i, j⟩ ↦
    if i = i₁ then {partXVertex ht_odd ha j, partBVertex ha i₁ j}
    else if i = i₀ then {partBVertex ha i₀ j}
    else {partAVertex ha i j, partBVertex ha i j}
  have hk_card : k ≤ Fintype.card (Fin (t / 2) × Fin s) := by
    simpa [Fintype.card_prod, Fintype.card_fin] using le_half_mul_ceil_div_of_odd ht_odd ht
  refine exists_fin_witness_of_pathWithInternal hk_card (P := P) (S := S)
    (fun ⟨i, j⟩ ↦ ?_) (fun ⟨i_a, j_a⟩ ⟨i_b, j_b⟩ w hw₁ hw₂ ↦ ?_)
  · dsimp only [P, S]
    split_ifs with hi₁ hi₀
    · exact mpartThreeStep_pathWithInternal huv
        (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
        (multipartiteConstructionSym2_AX a hu (by simp))
        (multipartiteConstructionSym2_XB a (by simp) (by simp))
        (multipartiteConstructionSym2_BA_eq a hv (by simp [i₁]))
        (by decide)
    · have hne_uv : u.1.val ≠ v.1.val := fun h ↦ hi₁ (hi₀.trans (Fin.ext h))
      refine mpartTwoStep_pathWithInternal huv (by simp; omega) (by simp; omega) ?_
      rw [multipartiteConstructionSym2_AB_eq a hu (by simp [i₀]),
        multipartiteConstructionSym2_BA_ne a hv (by simp) (by simp; omega) (by simp [i₀]; omega)]
      decide
    · have hne₀ : i.val ≠ u.1.val := fun h ↦ hi₀ (Fin.ext h)
      have hne₁ : i.val ≠ v.1.val := fun h ↦ hi₁ (Fin.ext h)
      exact mpartThreeStep_pathWithInternal huv
        (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
        (multipartiteConstructionSym2_AA a hu (by simp))
        (multipartiteConstructionSym2_AB_eq a (by simp) (by simp))
        (multipartiteConstructionSym2_BA_ne a hv (by simp) (by simp; omega) (by simp; omega))
        (by decide)
  · have hmem : ∀ (p : Fin (t / 2)) (q : Fin s), w ∈ S (p, q) →
        w = partBVertex ha p q ∨ (p = i₁ ∧ w = partXVertex ht_odd ha q) ∨
          w = partAVertex ha p q := by
      intro p q hm
      dsimp only [S] at hm
      split_ifs at hm with hp₁ hp₀
      · subst hp₁
        rcases Set.mem_insert_iff.mp hm with rfl | hm'
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inl (Set.mem_singleton_iff.mp hm')
      · subst hp₀; exact Or.inl (Set.mem_singleton_iff.mp hm)
      · rcases Set.mem_insert_iff.mp hm with rfl | hm'
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl (Set.mem_singleton_iff.mp hm')
    rcases hmem i_a j_a hw₁ with rfl | ⟨rfl, rfl⟩ | rfl <;>
      rcases hmem i_b j_b hw₂ with hb | ⟨rfl, hb⟩ | hb <;>
      simp only [partAVertex_eq_iff, partBVertex_eq_iff, partXVertex_eq_iff,
        partAVertex_ne_partBVertex, partBVertex_ne_partAVertex, partAVertex_ne_partXVertex,
        partXVertex_ne_partAVertex, partBVertex_ne_partXVertex, partXVertex_ne_partBVertex] at hb
    · exact Prod.ext hb.1 hb.2
    · exact Prod.ext rfl hb
    · exact Prod.ext hb.1 hb.2

private lemma odd_BB {k t : ℕ} (ht_odd : Odd t) (ht : 3 ≤ t) {a : Fin t → ℕ}
    (ha : ∀ p, (2 * k + t - 2) / (t - 1) ≤ a p)
    {u v : Σ p : Fin t, Fin (a p)} (huv : u ≠ v)
    (hu1 : t / 2 ≤ u.1.val) (hu2 : u.1.val < 2 * (t / 2))
    (hv1 : t / 2 ≤ v.1.val) (hv2 : v.1.val < 2 * (t / 2)) :
    ∃ Q : Fin k → (completeMultipartiteGraph (fun p : Fin t ↦ Fin (a p))).Walk u v,
      Injective Q ∧ (∀ i, (Q i).IsPath) ∧
      (∀ i, (Q i).IsRainbow (multipartiteConstructionColoring a)) ∧
      Pairwise fun i j ↦ (Q i).InternallyDisjoint (Q j) := by
  set s := (2 * k + t - 2) / (t - 1)
  let i₀ : Fin (t / 2) := ⟨u.1.val - t / 2, by omega⟩
  let i₁ : Fin (t / 2) := ⟨v.1.val - t / 2, by omega⟩
  let P : Fin (t / 2) × Fin s →
      (completeMultipartiteGraph (fun p : Fin t ↦ Fin (a p))).Walk u v := fun ⟨i, j⟩ ↦
    if hi₁ : i = i₁ then
      mpartThreeStep (x := partXVertex ht_odd ha j) (y := partAVertex ha i₁ j)
        (by simp; omega) (by simp; omega) (by simp; omega)
    else if hi₀ : i = i₀ then
      mpartTwoStep (x := partAVertex ha i₀ j) (by simp; omega) (by simp; omega)
    else
      mpartThreeStep (x := partBVertex ha i j) (y := partAVertex ha i j)
        (by have : i.val ≠ u.1.val - t / 2 := fun h ↦ hi₀ (Fin.ext h); simp; omega)
        (by simp; omega) (by simp; omega)
  let S : Fin (t / 2) × Fin s → Set (Σ p : Fin t, Fin (a p)) := fun ⟨i, j⟩ ↦
    if i = i₁ then {partXVertex ht_odd ha j, partAVertex ha i₁ j}
    else if i = i₀ then {partAVertex ha i₀ j}
    else {partBVertex ha i j, partAVertex ha i j}
  have hk_card : k ≤ Fintype.card (Fin (t / 2) × Fin s) := by
    simpa [Fintype.card_prod, Fintype.card_fin] using le_half_mul_ceil_div_of_odd ht_odd ht
  refine exists_fin_witness_of_pathWithInternal hk_card (P := P) (S := S)
    (fun ⟨i, j⟩ ↦ ?_) (fun ⟨i_a, j_a⟩ ⟨i_b, j_b⟩ w hw₁ hw₂ ↦ ?_)
  · dsimp only [P, S]
    split_ifs with hi₁ hi₀
    · exact mpartThreeStep_pathWithInternal huv
        (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
        (multipartiteConstructionSym2_BX a hu1 (by simp))
        (multipartiteConstructionSym2_XA a (by simp) (by simp))
        (multipartiteConstructionSym2_AB_eq a (by simp) (by simp [i₁]; omega))
        (by decide)
    · have hne_uv : u.1.val ≠ v.1.val := fun h ↦
        hi₁ (hi₀.trans (Fin.ext (by dsimp only [i₀, i₁]; omega)))
      refine mpartTwoStep_pathWithInternal huv (by simp; omega) (by simp; omega) ?_
      rw [multipartiteConstructionSym2_BA_eq a (by simp) (by simp [i₀]; omega),
        multipartiteConstructionSym2_AB_ne a (by simp) hv1 hv2 (by simp [i₀]; omega)]
      decide
    · have hne₀ : i.val ≠ u.1.val - t / 2 := fun h ↦ hi₀ (Fin.ext h)
      have hne₁ : i.val ≠ v.1.val - t / 2 := fun h ↦ hi₁ (Fin.ext h)
      exact mpartThreeStep_pathWithInternal huv
        (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
        (multipartiteConstructionSym2_BB a hu1 hu2 (by simp) (by simp; omega))
        (multipartiteConstructionSym2_BA_eq a (by simp) (by simp))
        (multipartiteConstructionSym2_AB_ne a (by simp) hv1 hv2 (by simp; omega))
        (by decide)
  · have hmem : ∀ (p : Fin (t / 2)) (q : Fin s), w ∈ S (p, q) →
        w = partAVertex ha p q ∨ (p = i₁ ∧ w = partXVertex ht_odd ha q) ∨
          w = partBVertex ha p q := by
      intro p q hm
      dsimp only [S] at hm
      split_ifs at hm with hp₁ hp₀
      · subst hp₁
        rcases Set.mem_insert_iff.mp hm with rfl | hm'
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inl (Set.mem_singleton_iff.mp hm')
      · subst hp₀; exact Or.inl (Set.mem_singleton_iff.mp hm)
      · rcases Set.mem_insert_iff.mp hm with rfl | hm'
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl (Set.mem_singleton_iff.mp hm')
    rcases hmem i_a j_a hw₁ with rfl | ⟨rfl, rfl⟩ | rfl <;>
      rcases hmem i_b j_b hw₂ with hb | ⟨rfl, hb⟩ | hb <;>
      simp only [partAVertex_eq_iff, partBVertex_eq_iff, partXVertex_eq_iff,
        partAVertex_ne_partBVertex, partBVertex_ne_partAVertex, partAVertex_ne_partXVertex,
        partXVertex_ne_partAVertex, partBVertex_ne_partXVertex, partXVertex_ne_partBVertex] at hb
    · exact Prod.ext hb.1 hb.2
    · exact Prod.ext rfl hb
    · exact Prod.ext hb.1 hb.2

private lemma odd_AB {k t : ℕ} (ht_odd : Odd t) (ht : 3 ≤ t) {a : Fin t → ℕ}
    (ha : ∀ p, (2 * k + t - 2) / (t - 1) ≤ a p)
    {u v : Σ p : Fin t, Fin (a p)} (huv : u ≠ v)
    (hu : u.1.val < t / 2) (hv1 : t / 2 ≤ v.1.val) (hv2 : v.1.val < 2 * (t / 2)) :
    ∃ Q : Fin k → (completeMultipartiteGraph (fun p : Fin t ↦ Fin (a p))).Walk u v,
      Injective Q ∧ (∀ i, (Q i).IsPath) ∧
      (∀ i, (Q i).IsRainbow (multipartiteConstructionColoring a)) ∧
      Pairwise fun i j ↦ (Q i).InternallyDisjoint (Q j) := by
  set s := (2 * k + t - 2) / (t - 1)
  let i₀ : Fin (t / 2) := ⟨u.1.val, hu⟩
  let P : Fin (t / 2) × Fin s →
      (completeMultipartiteGraph (fun p : Fin t ↦ Fin (a p))).Walk u v := fun ⟨i, j⟩ ↦
    if hi : i = i₀ then
      mpartTwoStep (x := partXVertex ht_odd ha j) (by simp; omega) (by simp; omega)
    else
      mpartTwoStep (x := partAVertex ha i j)
        (by have : i.val ≠ u.1.val := fun h ↦ hi (Fin.ext h); simp; omega) (by simp; omega)
  let S : Fin (t / 2) × Fin s → Set (Σ p : Fin t, Fin (a p)) := fun ⟨i, j⟩ ↦
    if i = i₀ then {partXVertex ht_odd ha j} else {partAVertex ha i j}
  have hk_card : k ≤ Fintype.card (Fin (t / 2) × Fin s) := by
    simpa [Fintype.card_prod, Fintype.card_fin] using le_half_mul_ceil_div_of_odd ht_odd ht
  refine exists_fin_witness_of_pathWithInternal hk_card (P := P) (S := S)
    (fun ⟨i, j⟩ ↦ ?_) (fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ w hw₁ hw₂ ↦ ?_)
  · dsimp only [P, S]
    split_ifs with hi
    · refine mpartTwoStep_pathWithInternal huv (by simp; omega) (by simp; omega) ?_
      rw [multipartiteConstructionSym2_AX a hu (by simp),
        multipartiteConstructionSym2_XB a (by simp) hv1]
      decide
    · have hne₀ : i.val ≠ u.1.val := fun h ↦ hi (Fin.ext h)
      refine mpartTwoStep_pathWithInternal huv (by simp; omega) (by simp; omega) ?_
      rw [multipartiteConstructionSym2_AA a hu (by simp)]
      exact (multipartiteConstructionSym2_AB_ne_zero a (by simp) hv1 hv2).symm
  · dsimp only [S] at hw₁ hw₂
    by_cases h₁ : i₁ = i₀ <;> by_cases h₂ : i₂ = i₀ <;>
      simp only [h₁, h₂, ↓reduceIte, Set.mem_singleton_iff] at hw₁ hw₂
    · subst hw₁; simp only [partXVertex_eq_iff] at hw₂; exact Prod.ext (h₁.trans h₂.symm) hw₂
    · subst hw₁; exact absurd hw₂ (by simp)
    · subst hw₁; exact absurd hw₂ (by simp)
    · subst hw₁; simp only [partAVertex_eq_iff] at hw₂; exact Prod.ext hw₂.1 hw₂.2

private lemma odd_AX {k t : ℕ} (ht_odd : Odd t) (ht : 3 ≤ t) {a : Fin t → ℕ}
    (ha : ∀ p, (2 * k + t - 2) / (t - 1) ≤ a p)
    {u v : Σ p : Fin t, Fin (a p)} (huv : u ≠ v)
    (hu : u.1.val < t / 2) (hv : v.1.val = 2 * (t / 2)) :
    ∃ Q : Fin k → (completeMultipartiteGraph (fun p : Fin t ↦ Fin (a p))).Walk u v,
      Injective Q ∧ (∀ i, (Q i).IsPath) ∧
      (∀ i, (Q i).IsRainbow (multipartiteConstructionColoring a)) ∧
      Pairwise fun i j ↦ (Q i).InternallyDisjoint (Q j) := by
  set s := (2 * k + t - 2) / (t - 1)
  let i₀ : Fin (t / 2) := ⟨u.1.val, hu⟩
  let P : Fin (t / 2) × Fin s →
      (completeMultipartiteGraph (fun p : Fin t ↦ Fin (a p))).Walk u v := fun ⟨i, j⟩ ↦
    if hi : i = i₀ then
      mpartTwoStep (x := partBVertex ha i₀ j) (by simp; omega) (by simp; omega)
    else
      mpartThreeStep (x := partAVertex ha i j) (y := partBVertex ha i j)
        (by have : i.val ≠ u.1.val := fun h ↦ hi (Fin.ext h); simp; omega)
        (by simp; omega) (by simp; omega)
  let S : Fin (t / 2) × Fin s → Set (Σ p : Fin t, Fin (a p)) := fun ⟨i, j⟩ ↦
    if i = i₀ then {partBVertex ha i₀ j} else {partAVertex ha i j, partBVertex ha i j}
  have hk_card : k ≤ Fintype.card (Fin (t / 2) × Fin s) := by
    simpa [Fintype.card_prod, Fintype.card_fin] using le_half_mul_ceil_div_of_odd ht_odd ht
  refine exists_fin_witness_of_pathWithInternal hk_card (P := P) (S := S)
    (fun ⟨i, j⟩ ↦ ?_) (fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ w hw₁ hw₂ ↦ ?_)
  · dsimp only [P, S]
    split_ifs with hi
    · refine mpartTwoStep_pathWithInternal huv (by simp; omega) (by simp; omega) ?_
      rw [multipartiteConstructionSym2_AB_eq a hu (by simp [i₀]),
        multipartiteConstructionSym2_BX a (by simp) hv]
      decide
    · have hne₀ : i.val ≠ u.1.val := fun h ↦ hi (Fin.ext h)
      exact mpartThreeStep_pathWithInternal huv
        (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
        (multipartiteConstructionSym2_AA a hu (by simp))
        (multipartiteConstructionSym2_AB_eq a (by simp) (by simp))
        (multipartiteConstructionSym2_BX a (by simp) hv)
        (by decide)
  · have hmem : ∀ (p : Fin (t / 2)) (q : Fin s), w ∈ S (p, q) →
        w = partBVertex ha p q ∨ w = partAVertex ha p q := by
      intro p q hm
      dsimp only [S] at hm
      split_ifs at hm with hp
      · subst hp; exact Or.inl (Set.mem_singleton_iff.mp hm)
      · rcases Set.mem_insert_iff.mp hm with rfl | hm'
        · exact Or.inr rfl
        · exact Or.inl (Set.mem_singleton_iff.mp hm')
    rcases hmem i₁ j₁ hw₁ with rfl | rfl <;> rcases hmem i₂ j₂ hw₂ with hb | hb <;>
      simp only [partAVertex_eq_iff, partBVertex_eq_iff, partAVertex_ne_partBVertex,
        partBVertex_ne_partAVertex] at hb
    · exact Prod.ext hb.1 hb.2
    · exact Prod.ext hb.1 hb.2

private lemma odd_BX {k t : ℕ} (ht_odd : Odd t) (ht : 3 ≤ t) {a : Fin t → ℕ}
    (ha : ∀ p, (2 * k + t - 2) / (t - 1) ≤ a p)
    {u v : Σ p : Fin t, Fin (a p)} (huv : u ≠ v)
    (hu1 : t / 2 ≤ u.1.val) (hu2 : u.1.val < 2 * (t / 2)) (hv : v.1.val = 2 * (t / 2)) :
    ∃ Q : Fin k → (completeMultipartiteGraph (fun p : Fin t ↦ Fin (a p))).Walk u v,
      Injective Q ∧ (∀ i, (Q i).IsPath) ∧
      (∀ i, (Q i).IsRainbow (multipartiteConstructionColoring a)) ∧
      Pairwise fun i j ↦ (Q i).InternallyDisjoint (Q j) := by
  set s := (2 * k + t - 2) / (t - 1)
  let P : Fin (t / 2) × Fin s →
      (completeMultipartiteGraph (fun p : Fin t ↦ Fin (a p))).Walk u v := fun ⟨i, j⟩ ↦
    mpartTwoStep (x := partAVertex ha i j) (by simp; omega) (by simp; omega)
  let S : Fin (t / 2) × Fin s → Set (Σ p : Fin t, Fin (a p)) := fun ⟨i, j⟩ ↦
    {partAVertex ha i j}
  have hk_card : k ≤ Fintype.card (Fin (t / 2) × Fin s) := by
    simpa [Fintype.card_prod, Fintype.card_fin] using le_half_mul_ceil_div_of_odd ht_odd ht
  refine exists_fin_witness_of_pathWithInternal hk_card (P := P) (S := S)
    (fun ⟨i, j⟩ ↦ ?_) (fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ w hw₁ hw₂ ↦ ?_)
  · refine mpartTwoStep_pathWithInternal huv (by simp; omega) (by simp; omega) ?_
    rw [multipartiteConstructionSym2_AX a (by simp) hv]
    exact multipartiteConstructionSym2_BA_ne_zero a hu1 hu2 (by simp)
  · rcases Set.mem_singleton_iff.mp hw₁ with rfl
    have h := Set.mem_singleton_iff.mp hw₂
    simp only [partAVertex_eq_iff] at h
    exact Prod.ext h.1 h.2

private lemma odd_XX {k t : ℕ} (ht_odd : Odd t) (ht : 3 ≤ t) {a : Fin t → ℕ}
    (ha : ∀ p, (2 * k + t - 2) / (t - 1) ≤ a p)
    {u v : Σ p : Fin t, Fin (a p)} (huv : u ≠ v)
    (hu : u.1.val = 2 * (t / 2)) (hv : v.1.val = 2 * (t / 2)) :
    ∃ Q : Fin k → (completeMultipartiteGraph (fun p : Fin t ↦ Fin (a p))).Walk u v,
      Injective Q ∧ (∀ i, (Q i).IsPath) ∧
      (∀ i, (Q i).IsRainbow (multipartiteConstructionColoring a)) ∧
      Pairwise fun i j ↦ (Q i).InternallyDisjoint (Q j) := by
  set s := (2 * k + t - 2) / (t - 1)
  let P : Fin (t / 2) × Fin s →
      (completeMultipartiteGraph (fun p : Fin t ↦ Fin (a p))).Walk u v := fun ⟨i, j⟩ ↦
    mpartThreeStep (x := partAVertex ha i j) (y := partBVertex ha i j)
      (by simp; omega) (by simp; omega) (by simp; omega)
  let S : Fin (t / 2) × Fin s → Set (Σ p : Fin t, Fin (a p)) := fun ⟨i, j⟩ ↦
    {partAVertex ha i j, partBVertex ha i j}
  have hk_card : k ≤ Fintype.card (Fin (t / 2) × Fin s) := by
    simpa [Fintype.card_prod, Fintype.card_fin] using le_half_mul_ceil_div_of_odd ht_odd ht
  refine exists_fin_witness_of_pathWithInternal hk_card (P := P) (S := S)
    (fun ⟨i, j⟩ ↦ ?_) (fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ w hw₁ hw₂ ↦ ?_)
  · exact mpartThreeStep_pathWithInternal huv
      (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
      (multipartiteConstructionSym2_XA a hu (by simp))
      (multipartiteConstructionSym2_AB_eq a (by simp) (by simp))
      (multipartiteConstructionSym2_BX a (by simp) hv)
      (by decide)
  · simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hw₁ hw₂
    rcases hw₁ with rfl | rfl <;> rcases hw₂ with h | h <;>
      simp only [partAVertex_eq_iff, partBVertex_eq_iff, partAVertex_ne_partBVertex,
        partBVertex_ne_partAVertex] at h
    · exact Prod.ext h.1 h.2
    · exact Prod.ext h.1 h.2

/-- For odd `t ≥ 3`, the $3$-coloring `multipartiteConstructionColoring a` is rainbow
`k`-connected whenever every part has size at least `(2 * k + t - 2) / (t - 1)`. -/
theorem isRainbowKConnectedColoring_multipartiteConstructionColoring_of_odd {k t : ℕ}
    (ht_odd : Odd t) (ht : 3 ≤ t) {a : Fin t → ℕ}
    (ha : ∀ i, (2 * k + t - 2) / (t - 1) ≤ a i) :
    (completeMultipartiteGraph (fun i : Fin t ↦ Fin (a i))).IsRainbowKConnectedColoring k
      (multipartiteConstructionColoring a) := by
  intro u v huv
  have hu_lt := u.1.isLt
  have hv_lt := v.1.isLt
  have ht_eq : t = 2 * (t / 2) + 1 := by obtain ⟨m, rfl⟩ := ht_odd; omega
  by_cases huA : u.1.val < t / 2
  · by_cases hvA : v.1.val < t / 2
    · exact odd_AA ht_odd ht ha huv huA hvA
    · by_cases hvB : v.1.val < 2 * (t / 2)
      · exact odd_AB ht_odd ht ha huv huA (not_lt.mp hvA) hvB
      · exact odd_AX ht_odd ht ha huv huA (by omega)
  · by_cases huB : u.1.val < 2 * (t / 2)
    · by_cases hvA : v.1.val < t / 2
      · exact exists_injective_isPath_isRainbow_internallyDisjoint_symm
          (odd_AB ht_odd ht ha huv.symm hvA (not_lt.mp huA) huB)
      · by_cases hvB : v.1.val < 2 * (t / 2)
        · exact odd_BB ht_odd ht ha huv (not_lt.mp huA) huB (not_lt.mp hvA) hvB
        · exact odd_BX ht_odd ht ha huv (not_lt.mp huA) huB (by omega)
    · have huX : u.1.val = 2 * (t / 2) := by omega
      by_cases hvA : v.1.val < t / 2
      · exact exists_injective_isPath_isRainbow_internallyDisjoint_symm
          (odd_AX ht_odd ht ha huv.symm hvA huX)
      · by_cases hvB : v.1.val < 2 * (t / 2)
        · exact exists_injective_isPath_isRainbow_internallyDisjoint_symm
            (odd_BX ht_odd ht ha huv.symm (not_lt.mp hvA) hvB huX)
        · exact odd_XX ht_odd ht ha huv huX (by omega)

/-- For odd `t ≥ 3`, if every part of a `t`-partite complete multipartite graph has size at least
`(2 * k + t - 2) / (t - 1)`, then its rainbow `k`-connection number is at most `3`. -/
theorem rainbowKConnectionNumber_completeMultipartiteGraph_le_three_of_odd {k t : ℕ}
    (ht_odd : Odd t) (ht : 3 ≤ t) {a : Fin t → ℕ}
    (ha : ∀ i, (2 * k + t - 2) / (t - 1) ≤ a i) :
    (completeMultipartiteGraph (fun i : Fin t ↦ Fin (a i))).rainbowKConnectionNumber k ≤ 3 :=
  HasRainbowKConnectedColoring.rainbowKConnectionNumber_le
    ⟨multipartiteConstructionColoring a,
      isRainbowKConnectedColoring_multipartiteConstructionColoring_of_odd ht_odd ht ha⟩

/-- Monotone-part-size form of the odd-`t` upper bound: for odd `t ≥ 3` and `Monotone a` with
`(2 * k : ℚ) / (t - 1) ≤ a 0`, the rainbow `k`-connection number is at most `3`. -/
theorem rainbowKConnectionNumber_completeMultipartiteGraph_le_three_of_odd_of_mono {k t : ℕ}
    (ht_odd : Odd t) (ht : 3 ≤ t) {a : Fin t → ℕ}
    (hlo : (2 * k : ℚ) / ((t : ℚ) - 1) ≤ a ⟨0, by omega⟩) (hmono : Monotone a) :
    (completeMultipartiteGraph (fun i : Fin t ↦ Fin (a i))).rainbowKConnectionNumber k ≤ 3 := by
  have hs : (2 * k + t - 2) / (t - 1) ≤ a ⟨0, by omega⟩ := by
    rw [← ceil_two_mul_div_pred_eq (by omega)]
    exact Nat.ceil_le.mpr hlo
  exact rainbowKConnectionNumber_completeMultipartiteGraph_le_three_of_odd ht_odd ht fun i ↦
    hs.trans (hmono (Fin.mk_le_mk.mpr (Nat.zero_le i.val)))

end OddMultipartiteUpper

/-! ### Even `t ≥ 4` Upper Bound (Lemma 2.4 and Figure 3) -/

section EvenMultipartiteUpper

private lemma even_AA_same {k t : ℕ} (ht_even : Even t) (ht : 4 ≤ t) {a : Fin t → ℕ}
    (ha : ∀ p, (2 * k + t - 2) / (t - 1) ≤ a p)
    {u v : Σ p : Fin t, Fin (a p)} (huv : u ≠ v)
    (hu : u.1.val < t / 2) (huv_part : u.1.val = v.1.val) :
    ∃ Q : Fin k → (completeMultipartiteGraph (fun p : Fin t ↦ Fin (a p))).Walk u v,
      Injective Q ∧ (∀ i, (Q i).IsPath) ∧
      (∀ i, (Q i).IsRainbow (multipartiteConstructionColoring a)) ∧
      Pairwise fun i j ↦ (Q i).InternallyDisjoint (Q j) := by
  set s := (2 * k + t - 2) / (t - 1)
  have hv : v.1.val < t / 2 := huv_part ▸ hu
  let s₁ := (s + 1) / 2
  let s₂ := s / 2
  let jMid : Fin s₁ → Fin s := fun j ↦ ⟨j.val, by omega⟩
  let jLo : Fin s₂ → Fin s := fun j ↦ ⟨j.val, by omega⟩
  let jHi : Fin s₂ → Fin s := fun j ↦ ⟨s₁ + j.val, by omega⟩
  let i₀ : Fin (t / 2) := ⟨u.1.val, hu⟩
  let i₁ : Fin (t / 2) := if u.1.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hi₁_val : i₁.val ≠ u.1.val := by
    dsimp only [i₁]; split_ifs <;> simp <;> omega
  have hi₁_ne : i₁ ≠ i₀ := fun h ↦ hi₁_val (congrArg Fin.val h)
  let others : Finset (Fin (t / 2)) := (Finset.univ.erase i₀).erase i₁
  have hcard_others : Fintype.card others = t / 2 - 2 := by
    rw [Fintype.card_coe,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi₁_ne, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    omega
  have hmem_others : ∀ p : others, p.1 ≠ i₀ ∧ p.1 ≠ i₁ := fun p ↦ by
    have hp := Finset.mem_erase.mp p.2
    exact ⟨(Finset.mem_erase.mp hp.2).1, hp.1⟩
  let Idx := (Fin s₁ ⊕ Fin s₂ ⊕ Fin s₂) ⊕ (others × Fin s)
  let P : Idx → (completeMultipartiteGraph (fun p : Fin t ↦ Fin (a p))).Walk u v
    | .inl (.inl j) =>
      mpartThreeStep (x := partAVertex ha i₁ (jMid j)) (y := partBVertex ha i₁ (jMid j))
        (by simp; omega) (by simp; omega) (by simp; omega)
    | .inl (.inr (.inl j)) =>
      mpartThreeStep (x := partAVertex ha i₁ (jHi j)) (y := partBVertex ha i₀ (jHi j))
        (by simp; omega) (by simp; omega) (by simp; omega)
    | .inl (.inr (.inr j)) =>
      mpartThreeStep (x := partBVertex ha i₀ (jLo j)) (y := partBVertex ha i₁ (jHi j))
        (by simp; omega) (by simp [i₀]; omega) (by simp; omega)
    | .inr ⟨p, j⟩ =>
      mpartThreeStep (x := partAVertex ha p.1 j) (y := partBVertex ha p.1 j)
        (by have : p.1.val ≠ u.1.val := fun h ↦ (hmem_others p).1 (Fin.ext h); simp; omega)
        (by simp; omega) (by simp; omega)
  let S : Idx → Set (Σ p : Fin t, Fin (a p))
    | .inl (.inl j) => {partAVertex ha i₁ (jMid j), partBVertex ha i₁ (jMid j)}
    | .inl (.inr (.inl j)) => {partAVertex ha i₁ (jHi j), partBVertex ha i₀ (jHi j)}
    | .inl (.inr (.inr j)) => {partBVertex ha i₀ (jLo j), partBVertex ha i₁ (jHi j)}
    | .inr ⟨p, j⟩ => {partAVertex ha p.1 j, partBVertex ha p.1 j}
  have hk_card : k ≤ Fintype.card Idx := by
    have hcard : Fintype.card Idx = (t / 2 - 1) * s + s / 2 := by
      simp only [Idx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hcard_others]
      have hmul : (t / 2 - 2) * s + s = (t / 2 - 1) * s := by
        have hm : t / 2 - 2 + 1 = t / 2 - 1 := by omega
        rw [← hm, Nat.succ_mul]
      omega
    rw [hcard]
    exact le_even_case1_count ht_even ht
  refine exists_fin_witness_of_pathWithInternal hk_card (P := P) (S := S)
    (fun idx ↦ ?_) (fun idx₁ idx₂ w hw₁ hw₂ ↦ ?_)
  · rcases idx with (j | j | j) | ⟨p, j⟩
    · exact mpartThreeStep_pathWithInternal huv
        (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
        (multipartiteConstructionSym2_AA a hu (by simp))
        (multipartiteConstructionSym2_AB_eq a (by simp) (by simp))
        (multipartiteConstructionSym2_BA_ne_of_even ht_even a hv (by simp) (by simp; omega))
        (by decide)
    · exact mpartThreeStep_pathWithInternal huv
        (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
        (multipartiteConstructionSym2_AA a hu (by simp))
        (multipartiteConstructionSym2_AB_ne_of_even ht_even a (by simp) (by simp)
          (by simp [i₀]; omega))
        (multipartiteConstructionSym2_BA_eq a hv (by simp [i₀, huv_part]))
        (by decide)
    · exact mpartThreeStep_pathWithInternal huv
        (by simp; omega) (by simp [i₀]; omega) (by simp; omega) (by simp; omega) (by simp; omega)
        (multipartiteConstructionSym2_AB_eq a hu (by simp [i₀]))
        (multipartiteConstructionSym2_BB_of_even ht_even a (by simp) (by simp))
        (multipartiteConstructionSym2_BA_ne_of_even ht_even a hv (by simp) (by simp; omega))
        (by decide)
    · have hp₀ : p.1.val ≠ u.1.val := fun h ↦ (hmem_others p).1 (Fin.ext h)
      exact mpartThreeStep_pathWithInternal huv
        (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
        (multipartiteConstructionSym2_AA a hu (by simp))
        (multipartiteConstructionSym2_AB_eq a (by simp) (by simp))
        (multipartiteConstructionSym2_BA_ne_of_even ht_even a hv (by simp) (by simp; omega))
        (by decide)
  · have hmid_ne_hi : ∀ (j₁ : Fin s₁) (j₂ : Fin s₂), jMid j₁ ≠ jHi j₂ := fun j₁ j₂ h ↦ by
      have hv := congrArg Fin.val h; dsimp only [jMid, jHi] at hv; omega
    have hlo_ne_hi : ∀ (j₁ j₂ : Fin s₂), jLo j₁ ≠ jHi j₂ := fun j₁ j₂ h ↦ by
      have hv := congrArg Fin.val h; dsimp only [jLo, jHi] at hv; omega
    have hmid_inj : Injective jMid := fun _ _ h ↦ by
      have hv := congrArg Fin.val h; exact Fin.ext hv
    have hlo_inj : Injective jLo := fun _ _ h ↦ by
      have hv := congrArg Fin.val h; exact Fin.ext hv
    have hhi_inj : Injective jHi := fun _ _ h ↦ Fin.ext (by
      have hv := congrArg Fin.val h; dsimp only [jHi] at hv; omega)
    rcases idx₁ with (j₁ | j₁ | j₁) | ⟨p₁, j₁⟩ <;>
      rcases idx₂ with (j₂ | j₂ | j₂) | ⟨p₂, j₂⟩ <;>
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hw₁ hw₂ <;>
      rcases hw₁ with rfl | rfl <;> rcases hw₂ with h | h <;>
      simp only [partAVertex_eq_iff, partBVertex_eq_iff, partAVertex_ne_partBVertex,
        partBVertex_ne_partAVertex, true_and] at h
    · exact congrArg Sum.inl (congrArg Sum.inl (hmid_inj h))
    · exact congrArg Sum.inl (congrArg Sum.inl (hmid_inj h))
    · exact absurd h (hmid_ne_hi j₁ j₂)
    · exact absurd h.1 hi₁_ne
    · exact absurd h.1 hi₁_ne
    · exact absurd h (hmid_ne_hi j₁ j₂)
    · exact absurd h.1.symm (hmem_others p₂).2
    · exact absurd h.1.symm (hmem_others p₂).2
    · exact absurd h.symm (hmid_ne_hi j₂ j₁)
    · exact absurd h.1.symm hi₁_ne
    · exact congrArg Sum.inl (congrArg Sum.inr (congrArg Sum.inl (hhi_inj h)))
    · exact congrArg Sum.inl (congrArg Sum.inr (congrArg Sum.inl (hhi_inj h)))
    · exact absurd h.symm (hlo_ne_hi j₂ j₁)
    · exact absurd h.1.symm hi₁_ne
    · exact absurd h.1.symm (hmem_others p₂).2
    · exact absurd h.1.symm (hmem_others p₂).1
    · exact absurd h.1.symm hi₁_ne
    · exact absurd h.symm (hmid_ne_hi j₂ j₁)
    · exact absurd h (hlo_ne_hi j₁ j₂)
    · exact absurd h.1 hi₁_ne
    · exact congrArg Sum.inl (congrArg Sum.inr (congrArg Sum.inr (hlo_inj h)))
    · exact absurd h.1.symm hi₁_ne
    · exact absurd h.1 hi₁_ne
    · exact congrArg Sum.inl (congrArg Sum.inr (congrArg Sum.inr (hhi_inj h)))
    · exact absurd h.1.symm (hmem_others p₂).1
    · exact absurd h.1.symm (hmem_others p₂).2
    · exact absurd h.1 (hmem_others p₁).2
    · exact absurd h.1 (hmem_others p₁).2
    · exact absurd h.1 (hmem_others p₁).2
    · exact absurd h.1 (hmem_others p₁).1
    · exact absurd h.1 (hmem_others p₁).1
    · exact absurd h.1 (hmem_others p₁).2
    · exact congrArg Sum.inr (Prod.ext (Subtype.ext h.1) h.2)
    · exact congrArg Sum.inr (Prod.ext (Subtype.ext h.1) h.2)

private lemma even_AA_diff {k t : ℕ} (ht_even : Even t) (ht : 4 ≤ t) {a : Fin t → ℕ}
    (ha : ∀ p, (2 * k + t - 2) / (t - 1) ≤ a p)
    {u v : Σ p : Fin t, Fin (a p)} (huv : u ≠ v)
    (hu : u.1.val < t / 2) (hv : v.1.val < t / 2) (huv_part : u.1.val ≠ v.1.val) :
    ∃ Q : Fin k → (completeMultipartiteGraph (fun p : Fin t ↦ Fin (a p))).Walk u v,
      Injective Q ∧ (∀ i, (Q i).IsPath) ∧
      (∀ i, (Q i).IsRainbow (multipartiteConstructionColoring a)) ∧
      Pairwise fun i j ↦ (Q i).InternallyDisjoint (Q j) := by
  set s := (2 * k + t - 2) / (t - 1)
  let i₀ : Fin (t / 2) := ⟨u.1.val, hu⟩
  let i₁ : Fin (t / 2) := ⟨v.1.val, hv⟩
  let P : Fin (t / 2) × Fin s →
      (completeMultipartiteGraph (fun p : Fin t ↦ Fin (a p))).Walk u v := fun ⟨i, j⟩ ↦
    if hi₀ : i = i₀ then
      mpartTwoStep (x := partBVertex ha i₀ j) (by simp; omega) (by simp; omega)
    else if hi₁ : i = i₁ then
      mpartTwoStep (x := partBVertex ha i₁ j) (by simp; omega) (by simp; omega)
    else
      mpartThreeStep (x := partAVertex ha i j) (y := partBVertex ha i j)
        (by have : i.val ≠ u.1.val := fun h ↦ hi₀ (Fin.ext h); simp; omega)
        (by simp; omega) (by simp; omega)
  let S : Fin (t / 2) × Fin s → Set (Σ p : Fin t, Fin (a p)) := fun ⟨i, j⟩ ↦
    if i = i₀ then {partBVertex ha i₀ j}
    else if i = i₁ then {partBVertex ha i₁ j}
    else {partAVertex ha i j, partBVertex ha i j}
  have hk_card : k ≤ Fintype.card (Fin (t / 2) × Fin s) := by
    simpa [Fintype.card_prod, Fintype.card_fin] using le_half_mul_ceil_div ht_even ht
  refine exists_fin_witness_of_pathWithInternal hk_card (P := P) (S := S)
    (fun ⟨i, j⟩ ↦ ?_) (fun ⟨i_a, j_a⟩ ⟨i_b, j_b⟩ w hw₁ hw₂ ↦ ?_)
  · dsimp only [P, S]
    split_ifs with hi₀ hi₁
    · refine mpartTwoStep_pathWithInternal huv (by simp; omega) (by simp; omega) ?_
      rw [multipartiteConstructionSym2_AB_eq a hu (by simp [i₀]),
        multipartiteConstructionSym2_BA_ne_of_even ht_even a hv (by simp) (by simp [i₀]; omega)]
      decide
    · refine mpartTwoStep_pathWithInternal huv (by simp; omega) (by simp; omega) ?_
      rw [multipartiteConstructionSym2_AB_ne_of_even ht_even a hu (by simp)
          (by simp [i₁]; omega),
        multipartiteConstructionSym2_BA_eq a hv (by simp [i₁])]
      decide
    · have hne₀ : i.val ≠ u.1.val := fun h ↦ hi₀ (Fin.ext h)
      have hne₁ : i.val ≠ v.1.val := fun h ↦ hi₁ (Fin.ext h)
      exact mpartThreeStep_pathWithInternal huv
        (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
        (multipartiteConstructionSym2_AA a hu (by simp))
        (multipartiteConstructionSym2_AB_eq a (by simp) (by simp))
        (multipartiteConstructionSym2_BA_ne_of_even ht_even a hv (by simp) (by simp; omega))
        (by decide)
  · have hmem : ∀ (p : Fin (t / 2)) (q : Fin s), w ∈ S (p, q) →
        w = partBVertex ha p q ∨ w = partAVertex ha p q := by
      intro p q hm
      dsimp only [S] at hm
      split_ifs at hm with hp₀ hp₁
      · subst hp₀; exact Or.inl (Set.mem_singleton_iff.mp hm)
      · subst hp₁; exact Or.inl (Set.mem_singleton_iff.mp hm)
      · rcases Set.mem_insert_iff.mp hm with rfl | hm'
        · exact Or.inr rfl
        · exact Or.inl (Set.mem_singleton_iff.mp hm')
    rcases hmem i_a j_a hw₁ with rfl | rfl <;> rcases hmem i_b j_b hw₂ with hb | hb <;>
      simp only [partAVertex_eq_iff, partBVertex_eq_iff, partAVertex_ne_partBVertex,
        partBVertex_ne_partAVertex] at hb
    · exact Prod.ext hb.1 hb.2
    · exact Prod.ext hb.1 hb.2

private lemma even_AB {k t : ℕ} (ht_even : Even t) (ht : 4 ≤ t) {a : Fin t → ℕ}
    (ha : ∀ p, (2 * k + t - 2) / (t - 1) ≤ a p)
    {u v : Σ p : Fin t, Fin (a p)} (huv : u ≠ v)
    (hu : u.1.val < t / 2) (hv : t / 2 ≤ v.1.val) :
    ∃ Q : Fin k → (completeMultipartiteGraph (fun p : Fin t ↦ Fin (a p))).Walk u v,
      Injective Q ∧ (∀ i, (Q i).IsPath) ∧
      (∀ i, (Q i).IsRainbow (multipartiteConstructionColoring a)) ∧
      Pairwise fun i j ↦ (Q i).InternallyDisjoint (Q j) := by
  set s := (2 * k + t - 2) / (t - 1)
  have hv2 : v.1.val < 2 * (t / 2) := by
    obtain ⟨m, rfl⟩ := ht_even; have := v.1.isLt; omega
  let i₀ : Fin (t / 2) := ⟨u.1.val, hu⟩
  let iStar : Fin (t / 2) :=
    if v.1.val = t / 2 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hiStar_ne : t / 2 + iStar.val ≠ v.1.val := by
    dsimp only [iStar]; split_ifs <;> simp <;> omega
  let P : Fin (t / 2) × Fin s →
      (completeMultipartiteGraph (fun p : Fin t ↦ Fin (a p))).Walk u v := fun ⟨i, j⟩ ↦
    if hi : i = i₀ then
      mpartTwoStep (x := partBVertex ha iStar j) (by simp; omega) (by simp; omega)
    else
      mpartTwoStep (x := partAVertex ha i j)
        (by have : i.val ≠ u.1.val := fun h ↦ hi (Fin.ext h); simp; omega) (by simp; omega)
  let S : Fin (t / 2) × Fin s → Set (Σ p : Fin t, Fin (a p)) := fun ⟨i, j⟩ ↦
    if i = i₀ then {partBVertex ha iStar j} else {partAVertex ha i j}
  have hk_card : k ≤ Fintype.card (Fin (t / 2) × Fin s) := by
    simpa [Fintype.card_prod, Fintype.card_fin] using le_half_mul_ceil_div ht_even ht
  refine exists_fin_witness_of_pathWithInternal hk_card (P := P) (S := S)
    (fun ⟨i, j⟩ ↦ ?_) (fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ w hw₁ hw₂ ↦ ?_)
  · dsimp only [P, S]
    split_ifs with hi
    · refine mpartTwoStep_pathWithInternal huv (by simp; omega) (by simp; omega) ?_
      rw [multipartiteConstructionSym2_BB_of_even ht_even a (by simp) hv]
      exact multipartiteConstructionSym2_AB_ne_zero a hu (by simp) (by simp; omega)
    · have hne₀ : i.val ≠ u.1.val := fun h ↦ hi (Fin.ext h)
      refine mpartTwoStep_pathWithInternal huv (by simp; omega) (by simp; omega) ?_
      rw [multipartiteConstructionSym2_AA a hu (by simp)]
      exact (multipartiteConstructionSym2_AB_ne_zero a (by simp) hv hv2).symm
  · dsimp only [S] at hw₁ hw₂
    by_cases h₁ : i₁ = i₀ <;> by_cases h₂ : i₂ = i₀ <;>
      simp only [h₁, h₂, ↓reduceIte, Set.mem_singleton_iff] at hw₁ hw₂
    · subst hw₁; simp only [partBVertex_eq_iff] at hw₂; exact Prod.ext (h₁.trans h₂.symm) hw₂.2
    · subst hw₁; exact absurd hw₂ (by simp)
    · subst hw₁; exact absurd hw₂ (by simp)
    · subst hw₁; simp only [partAVertex_eq_iff] at hw₂; exact Prod.ext hw₂.1 hw₂.2

private lemma even_u_in_A {k t : ℕ} (ht_even : Even t) (ht : 4 ≤ t) {a : Fin t → ℕ}
    (ha : ∀ p, (2 * k + t - 2) / (t - 1) ≤ a p)
    {u v : Σ p : Fin t, Fin (a p)} (huv : u ≠ v) (hu : u.1.val < t / 2) :
    ∃ Q : Fin k → (completeMultipartiteGraph (fun p : Fin t ↦ Fin (a p))).Walk u v,
      Injective Q ∧ (∀ i, (Q i).IsPath) ∧
      (∀ i, (Q i).IsRainbow (multipartiteConstructionColoring a)) ∧
      Pairwise fun i j ↦ (Q i).InternallyDisjoint (Q j) := by
  by_cases hv : v.1.val < t / 2
  · by_cases hp : u.1.val = v.1.val
    · exact even_AA_same ht_even ht ha huv hu hp
    · exact even_AA_diff ht_even ht ha huv hu hv hp
  · exact even_AB ht_even ht ha huv hu (not_lt.mp hv)

/-- For even `t ≥ 4`, the $3$-coloring `multipartiteConstructionColoring a` is rainbow
`k`-connected whenever every part has size at least `(2 * k + t - 2) / (t - 1)`. -/
theorem isRainbowKConnectedColoring_multipartiteConstructionColoring_of_even {k t : ℕ}
    (ht_even : Even t) (ht : 4 ≤ t) {a : Fin t → ℕ}
    (ha : ∀ i, (2 * k + t - 2) / (t - 1) ≤ a i) :
    (completeMultipartiteGraph (fun i : Fin t ↦ Fin (a i))).IsRainbowKConnectedColoring k
      (multipartiteConstructionColoring a) := by
  intro u v huv
  by_cases hu : u.1.val < t / 2
  · exact even_u_in_A ht_even ht ha huv hu
  · by_cases hv : v.1.val < t / 2
    · exact exists_injective_isPath_isRainbow_internallyDisjoint_symm
        (even_u_in_A ht_even ht ha huv.symm hv)
    · let e := completeMultipartiteGraphPermIso (fun i ↦ Fin (a i)) (swapABEquiv ht_even)
      let u' := e.symm u
      let v' := e.symm v
      have hu_eq : e u' = u := e.apply_symm_apply u
      have hv_eq : e v' = v := e.apply_symm_apply v
      have hu' : u'.1.val < t / 2 := by
        by_contra hge
        have hfst : (swapABEquiv ht_even u'.1).val = u.1.val := by
          simpa [e] using congrArg (fun z ↦ z.1.val) hu_eq
        rw [swapABEquiv_val_of_le ht_even (not_lt.mp hge)] at hfst
        have := u'.1.isLt
        obtain ⟨m, rfl⟩ := ht_even
        omega
      have huv' : u' ≠ v' := e.symm.injective.ne huv
      have ha' : ∀ p, (2 * k + t - 2) / (t - 1) ≤ (a ∘ swapABEquiv ht_even) p :=
        fun p ↦ ha (swapABEquiv ht_even p)
      obtain ⟨P, hinj, hpath, hrb, hdisj⟩ := even_u_in_A ht_even ht ha' huv' hu'
      refine ⟨fun i ↦ ((P i).map e.toHom).copy hu_eq hv_eq, fun i j hij ↦ ?_, fun i ↦ ?_,
        fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · have hmap : (P i).map e.toHom = (P j).map e.toHom := by
          simpa using congrArg (fun w ↦ w.copy hu_eq.symm hv_eq.symm) hij
        exact hinj (Walk.map_injective_of_injective e.injective u' v' hmap)
      · rw [Walk.isPath_copy, Walk.isPath_map_iff_of_injective e.injective]
        exact hpath i
      · rw [Walk.isRainbow_copy]
        have hrb' : (P i).IsRainbow ((multipartiteConstructionColoring a).pullback e.toHom) := by
          rw [multipartiteConstructionColoring_pullback_even_swapAB ht_even a]
          exact hrb i
        exact hrb'.map
      · dsimp only
        rw [Walk.internallyDisjoint_copy]
        exact (hdisj hij).map_of_injective e.injective

/-- For even `t ≥ 4`, if every part of a `t`-partite complete multipartite graph has size at least
`(2 * k + t - 2) / (t - 1)`, then its rainbow `k`-connection number is at most `3`. -/
theorem rainbowKConnectionNumber_completeMultipartiteGraph_le_three_of_even {k t : ℕ}
    (ht_even : Even t) (ht : 4 ≤ t) {a : Fin t → ℕ}
    (ha : ∀ i, (2 * k + t - 2) / (t - 1) ≤ a i) :
    (completeMultipartiteGraph (fun i : Fin t ↦ Fin (a i))).rainbowKConnectionNumber k ≤ 3 :=
  HasRainbowKConnectedColoring.rainbowKConnectionNumber_le
    ⟨multipartiteConstructionColoring a,
      isRainbowKConnectedColoring_multipartiteConstructionColoring_of_even ht_even ht ha⟩

/-- Monotone-part-size form of the even-`t` upper bound: for even `t ≥ 4` and `Monotone a` with
`(2 * k : ℚ) / (t - 1) ≤ a 0`, the rainbow `k`-connection number is at most `3`. -/
theorem rainbowKConnectionNumber_completeMultipartiteGraph_le_three_of_even_of_mono {k t : ℕ}
    (ht_even : Even t) (ht : 4 ≤ t) {a : Fin t → ℕ}
    (hlo : (2 * k : ℚ) / ((t : ℚ) - 1) ≤ a ⟨0, by omega⟩) (hmono : Monotone a) :
    (completeMultipartiteGraph (fun i : Fin t ↦ Fin (a i))).rainbowKConnectionNumber k ≤ 3 := by
  have hs : (2 * k + t - 2) / (t - 1) ≤ a ⟨0, by omega⟩ := by
    rw [← ceil_two_mul_div_pred_eq (by omega)]
    exact Nat.ceil_le.mpr hlo
  exact rainbowKConnectionNumber_completeMultipartiteGraph_le_three_of_even ht_even ht fun i ↦
    hs.trans (hmono (Fin.mk_le_mk.mpr (Nat.zero_le i.val)))

end EvenMultipartiteUpper

/-! ### Combined `t ≥ 3` Upper Bound -/

section CombinedMultipartiteUpper

/-- For any `t ≥ 3`, the $3$-coloring `multipartiteConstructionColoring a` is rainbow
`k`-connected whenever every part has size at least `(2 * k + t - 2) / (t - 1)`. -/
theorem isRainbowKConnectedColoring_multipartiteConstructionColoring {k t : ℕ} (ht : 3 ≤ t)
    {a : Fin t → ℕ} (ha : ∀ i, (2 * k + t - 2) / (t - 1) ≤ a i) :
    (completeMultipartiteGraph (fun i : Fin t ↦ Fin (a i))).IsRainbowKConnectedColoring k
      (multipartiteConstructionColoring a) := by
  rcases Nat.even_or_odd t with ht_even | ht_odd
  · exact isRainbowKConnectedColoring_multipartiteConstructionColoring_of_even ht_even
      (by obtain ⟨m, rfl⟩ := ht_even; omega) ha
  · exact isRainbowKConnectedColoring_multipartiteConstructionColoring_of_odd ht_odd ht ha

/-- For any `t ≥ 3`, if every part of a `t`-partite complete multipartite graph has size at least
`(2 * k + t - 2) / (t - 1)`, then its rainbow `k`-connection number is at most `3`. -/
theorem rainbowKConnectionNumber_completeMultipartiteGraph_le_three {k t : ℕ} (ht : 3 ≤ t)
    {a : Fin t → ℕ} (ha : ∀ i, (2 * k + t - 2) / (t - 1) ≤ a i) :
    (completeMultipartiteGraph (fun i : Fin t ↦ Fin (a i))).rainbowKConnectionNumber k ≤ 3 :=
  HasRainbowKConnectedColoring.rainbowKConnectionNumber_le
    ⟨multipartiteConstructionColoring a,
      isRainbowKConnectedColoring_multipartiteConstructionColoring ht ha⟩

/-- Monotone-part-size form of the combined `t ≥ 3` upper bound: for `t ≥ 3` and `Monotone a`
with `(2 * k : ℚ) / (t - 1) ≤ a 0`, the rainbow `k`-connection number is at most `3`. -/
theorem rainbowKConnectionNumber_completeMultipartiteGraph_le_three_of_mono {k t : ℕ} (ht : 3 ≤ t)
    {a : Fin t → ℕ} (hlo : (2 * k : ℚ) / ((t : ℚ) - 1) ≤ a ⟨0, by omega⟩) (hmono : Monotone a) :
    (completeMultipartiteGraph (fun i : Fin t ↦ Fin (a i))).rainbowKConnectionNumber k ≤ 3 := by
  have hs : (2 * k + t - 2) / (t - 1) ≤ a ⟨0, by omega⟩ := by
    rw [← ceil_two_mul_div_pred_eq (by omega)]
    exact Nat.ceil_le.mpr hlo
  exact rainbowKConnectionNumber_completeMultipartiteGraph_le_three ht fun i ↦
    hs.trans (hmono (Fin.mk_le_mk.mpr (Nat.zero_le i.val)))

end CombinedMultipartiteUpper

end Papers.arxiv_2210_12291
