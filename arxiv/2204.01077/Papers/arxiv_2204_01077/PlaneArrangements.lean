module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Edelsbrunner, Alexey Garber,
   Mohadese Ghafari, Teresa Heiss, Morteza Saghafian, Mathijs Wintraecken, "Brillouin Zones of
   Integer Lattices and Their Perturbations", arXiv:2204.01077,
   https://arxiv.org/abs/2204.01077, DOI: https://doi.org/10.1137/22m1489071. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.CrescentConfiguration
public import PaperLib.Geometry.HyperplaneArrangement.SimpleAffine
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Papers.arxiv_2204_01077.RayBoundary

/-!
# Bisector Arrangements, Rank/Crossing Stability, and Unit-Sphere Inversion (`arXiv:2204.01077`)

Formalizes the affine bisector arrangement enumeration (`§2.3`), the rank and radial-crossing
stability lemmas (`§4.1`), and unit-sphere inversion with finite $k$-set bounds (`§5.2`).

## Main declarations

- `plane_arrangements`, `bisectorArrangement`,
  `isSimpleAffine_bisectorArrangement_of_generalPosition`,
  `card_faceOfDim_bisectorArrangement_of_generalPosition`
- `minRank`, `minRank_comp_equiv`, `minRank_le_iff_le_card_le`, `lt_minRank_iff_card_le_lt`,
  `minRank_lt_iff_le_card_lt`, `le_minRank_iff_card_lt_lt`, `card_lt_le_of_le_minRank`,
  `stability_of_rank`, `stability_of_rank_lt`, `lipschitzWith_one_minRank`
- `stability_of_crossing`, `exists_uniform_stability_of_crossing`
- `unitSphereInv`, `unitSphereInv_eq_inversion`, `unitSphereInv_involutive`,
  `unitSphereInv_injective`, `unitSphereInv_injOn`, `norm_unitSphereInv`,
  `dist_lt_norm_iff_one_lt_two_mul_inner_unitSphereInv`,
  `dist_le_norm_iff_one_le_two_mul_inner_unitSphereInv`,
  `dist_eq_norm_iff_two_mul_inner_unitSphereInv_eq_one`
- `IsKSet`, `kSetFinset`, `maxKSets`, `card_kSetFinset_le_choose`, `bddAbove_card_kSetFinset`,
  `card_kSetFinset_le_maxKSets`, `maxKSets_le_choose`, `exists_card_kSetFinset_eq_maxKSets`,
  `maxKSets_zero`, `maxKSets_eq_zero_of_gt`, `isKSet_image_unitSphereInv_filter_dist_lt`,
  `exists_superset_card_eq_subset_kSetFinset_of_pos`

## Source correspondence

- `Brillouin_20240318.tex`:
  - , : `plane_arrangements`,
    `bisectorArrangement`, `isSimpleAffine_bisectorArrangement_of_generalPosition`,
    `card_faceOfDim_bisectorArrangement_of_generalPosition`.
  - , : `minRank`, `minRank_le_iff_le_card_le`,
    `card_lt_le_of_le_minRank`, `stability_of_rank`, `lipschitzWith_one_minRank`.
  - , : `stability_of_crossing`,
    `exists_uniform_stability_of_crossing`.
  -  (Section 5.2, lines 912–920): `unitSphereInv`,
    `dist_lt_norm_iff_one_lt_two_mul_inner_unitSphereInv`, `IsKSet`, `kSetFinset`, `maxKSets`,
    `card_kSetFinset_le_maxKSets`, `maxKSets_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset NNReal RealInnerProductSpace

namespace Papers.arxiv_2204_01077

/-! ### Section 2.3: Plane Arrangements and Bisector Arrangements -/

section PlaneArrangements

/-- In a simple affine arrangement of $n$ hyperplanes in $\mathbb{R}^d$, the number of
$p$-dimensional cells ($0 \le p \le d$) equals
$\sum_{i=0}^p \binom{d-i}{p-i} \binom{n}{d-i}$. -/
theorem plane_arrangements {d n p : ℕ}
    {A : Fin n → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) × ℝ}
    (hA : HyperplaneArrangement.IsSimpleAffine A) (hp : p ≤ d) :
    Fintype.card (HyperplaneArrangement.FaceOfDim A p) =
      ∑ i ∈ Finset.range (p + 1), (d - i).choose (p - i) * n.choose (d - i) := by
  have hp' : p ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simpa [finrank_euclideanSpace_fin] using hp
  simpa [finrank_euclideanSpace_fin, Fintype.card_fin] using
    HyperplaneArrangement.card_faceOfDim_of_isSimpleAffine hA hp'

/-- The affine hyperplane arrangement of perpendicular bisectors between $a_0 \in \mathbb{R}^d$ and
each $a \in A \setminus \{a_0\}$, sending $a$ to the linear functional
$x \mapsto 2 \langle a - a_0, x \rangle$ and threshold $\|a\|^2 - \|a_0\|^2$. -/
noncomputable def bisectorArrangement {d : ℕ} (a₀ : EuclideanSpace ℝ (Fin d))
    (A : Finset (EuclideanSpace ℝ (Fin d))) :
    ↥(A.erase a₀) → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) × ℝ :=
  fun a ↦ ((2 : ℝ) • (innerSL ℝ (a.1 - a₀)).toLinearMap, ‖a.1‖ ^ 2 - ‖a₀‖ ^ 2)

lemma bisectorArrangement_def {d : ℕ} (a₀ : EuclideanSpace ℝ (Fin d))
    (A : Finset (EuclideanSpace ℝ (Fin d))) :
    bisectorArrangement a₀ A =
      fun a ↦ ((2 : ℝ) • (innerSL ℝ (a.1 - a₀)).toLinearMap, ‖a.1‖ ^ 2 - ‖a₀‖ ^ 2) := rfl

@[simp, grind =]
lemma bisectorArrangement_fst_apply {d : ℕ} (a₀ : EuclideanSpace ℝ (Fin d))
    (A : Finset (EuclideanSpace ℝ (Fin d))) (a : ↥(A.erase a₀))
    (x : EuclideanSpace ℝ (Fin d)) :
    (bisectorArrangement a₀ A a).1 x = 2 * inner ℝ (a.1 - a₀) x := by
  simp only [bisectorArrangement_def, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    innerSL_apply_apply, smul_eq_mul]

@[simp, grind =]
lemma bisectorArrangement_snd {d : ℕ} (a₀ : EuclideanSpace ℝ (Fin d))
    (A : Finset (EuclideanSpace ℝ (Fin d))) (a : ↥(A.erase a₀)) :
    (bisectorArrangement a₀ A a).2 = ‖a.1‖ ^ 2 - ‖a₀‖ ^ 2 := rfl

/-- Signed evaluation of the bisector hyperplane of $a_0$ and $a$ at $x$ equals
$\mathrm{dist}(x, a_0)^2 - \mathrm{dist}(x, a)^2$. -/
theorem eval_bisectorArrangement_eq_dist_sq_sub {d : ℕ} (a₀ : EuclideanSpace ℝ (Fin d))
    (A : Finset (EuclideanSpace ℝ (Fin d))) (a : ↥(A.erase a₀))
    (x : EuclideanSpace ℝ (Fin d)) :
    HyperplaneArrangement.eval (bisectorArrangement a₀ A a) x =
      dist x a₀ ^ 2 - dist x a.1 ^ 2 := by
  rw [HyperplaneArrangement.eval_def, bisectorArrangement_fst_apply, bisectorArrangement_snd,
    dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real, inner_sub_left,
    real_inner_comm a.1 x, real_inner_comm a₀ x]
  ring

@[simp, grind =]
theorem eval_bisectorArrangement_eq_zero_iff {d : ℕ} {a₀ : EuclideanSpace ℝ (Fin d)}
    {A : Finset (EuclideanSpace ℝ (Fin d))} {a : ↥(A.erase a₀)}
    {x : EuclideanSpace ℝ (Fin d)} :
    HyperplaneArrangement.eval (bisectorArrangement a₀ A a) x = 0 ↔
      dist x a₀ = dist x a.1 := by
  rw [eval_bisectorArrangement_eq_dist_sq_sub, sub_eq_zero]
  exact ⟨fun h ↦ by nlinarith [dist_nonneg (x := x) (y := a₀), dist_nonneg (x := x) (y := a.1)],
    fun h ↦ by rw [h]⟩

theorem eval_bisectorArrangement_pos_iff {d : ℕ} {a₀ : EuclideanSpace ℝ (Fin d)}
    {A : Finset (EuclideanSpace ℝ (Fin d))} {a : ↥(A.erase a₀)}
    {x : EuclideanSpace ℝ (Fin d)} :
    0 < HyperplaneArrangement.eval (bisectorArrangement a₀ A a) x ↔
      dist x a.1 < dist x a₀ := by
  rw [eval_bisectorArrangement_eq_dist_sq_sub, sub_pos]
  exact ⟨fun h ↦ by nlinarith [dist_nonneg (x := x) (y := a₀), dist_nonneg (x := x) (y := a.1)],
    fun h ↦ by nlinarith [dist_nonneg (x := x) (y := a₀), dist_nonneg (x := x) (y := a.1)]⟩

theorem eval_bisectorArrangement_neg_iff {d : ℕ} {a₀ : EuclideanSpace ℝ (Fin d)}
    {A : Finset (EuclideanSpace ℝ (Fin d))} {a : ↥(A.erase a₀)}
    {x : EuclideanSpace ℝ (Fin d)} :
    HyperplaneArrangement.eval (bisectorArrangement a₀ A a) x < 0 ↔
      dist x a₀ < dist x a.1 := by
  rw [eval_bisectorArrangement_eq_dist_sq_sub, sub_neg]
  exact ⟨fun h ↦ by nlinarith [dist_nonneg (x := x) (y := a₀), dist_nonneg (x := x) (y := a.1)],
    fun h ↦ by nlinarith [dist_nonneg (x := x) (y := a₀), dist_nonneg (x := x) (y := a.1)]⟩

private lemma insert_map_erase_sub_and_card {d : ℕ}
    {a₀ : EuclideanSpace ℝ (Fin d)} {A : Finset (EuclideanSpace ℝ (Fin d))}
    (ha₀ : a₀ ∈ A) (U : Finset ↥(A.erase a₀)) :
    let T : Finset (EuclideanSpace ℝ (Fin d)) := insert a₀ (U.map (Function.Embedding.subtype _))
    (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ (A : Set (EuclideanSpace ℝ (Fin d))) ∧
      #T = #U + 1 := by
  classical
  dsimp only
  have ha₀_notMem : a₀ ∉ U.map (Function.Embedding.subtype _) := by
    intro hm
    obtain ⟨j, -, hj⟩ := Finset.mem_map.mp hm
    exact (Finset.mem_erase.mp j.2).1 hj
  refine ⟨fun z hz ↦ ?_, by rw [Finset.card_insert_of_notMem ha₀_notMem, Finset.card_map, add_comm]⟩
  rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with rfl | hzU
  · exact ha₀
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hzU
    exact Finset.erase_subset a₀ A j.2

/-- If $a_0 \in A$, $|A| \ge d + 1$, and $A \subseteq \mathbb{R}^d$ is in general position (no
$d + 1$ points on a hyperplane and no $d + 2$ points on a sphere), then the bisector arrangement
`bisectorArrangement a₀ A` is a simple affine hyperplane arrangement. -/
theorem isSimpleAffine_bisectorArrangement_of_generalPosition {d : ℕ}
    {a₀ : EuclideanSpace ℝ (Fin d)} {A : Finset (EuclideanSpace ℝ (Fin d))}
    (ha₀ : a₀ ∈ A) (hcard : d + 1 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin d)))) :
    HyperplaneArrangement.IsSimpleAffine (bisectorArrangement a₀ A) := by
  classical
  rw [EuclideanSpace.inCrescentGeneralPosition_iff] at hgp
  rcases hgp with ⟨haff, hsph⟩
  rw [HyperplaneArrangement.isSimpleAffine_def, finrank_euclideanSpace_fin]
  refine ⟨inferInstance, fun S hS ↦ ?_, fun S hS ↦ ?_⟩
  · have huniv : d ≤ #(Finset.univ : Finset ↥(A.erase a₀)) := by
      rw [Finset.card_univ, Fintype.card_coe, Finset.card_erase_of_mem ha₀]; omega
    obtain ⟨U, hSU, -, hUcard⟩ :=
      Finset.exists_subsuperset_card_eq (Finset.subset_univ S) hS huniv
    let T : Finset (EuclideanSpace ℝ (Fin d)) := insert a₀ (U.map (Function.Embedding.subtype _))
    obtain ⟨hTA, hTcard⟩ := insert_map_erase_sub_and_card ha₀ U
    have hTc : #T = d + 1 := by rw [hTcard, hUcard]
    have hai : AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin d)) :=
      (EuclideanSpace.inAffineGeneralPosition_iff_affineIndependent _).mp haff T hTA hTc
    have ha₀T : a₀ ∈ T := Finset.mem_insert_self a₀ _
    have hli_vsub := (affineIndependent_iff_linearIndependent_vsub ℝ
      ((↑) : T → EuclideanSpace ℝ (Fin d)) ⟨a₀, ha₀T⟩).mp hai
    let emb : S → {z : T // z ≠ ⟨a₀, ha₀T⟩} := fun i ↦
      ⟨⟨i.1.1, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i.1, hSU i.2, rfl⟩)⟩,
        fun h ↦ (Finset.mem_erase.mp i.1.2).1 (congrArg Subtype.val h)⟩
    have hemb : Function.Injective emb := fun _ _ h ↦
      Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.1.1) h))
    have hli_diff : LinearIndependent ℝ (fun i : S ↦ i.1.1 - a₀) := hli_vsub.comp emb hemb
    rw [Fintype.linearIndependent_iff] at hli_diff ⊢
    intro c hc
    let v : EuclideanSpace ℝ (Fin d) := ∑ i : S, c i • (i.1.1 - a₀)
    have hval := DFunLike.congr_fun hc v
    rw [LinearMap.sum_apply, LinearMap.zero_apply] at hval
    have hsum : (∑ i : S, (c i • (bisectorArrangement a₀ A i.1).1) v) = 2 * inner ℝ v v := by
      calc ∑ i : S, (c i • (bisectorArrangement a₀ A i.1).1) v
        _ = ∑ i : S, 2 * inner ℝ (c i • (i.1.1 - a₀)) v :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [LinearMap.smul_apply, bisectorArrangement_fst_apply, real_inner_smul_left]; ring
        _ = 2 * ∑ i : S, inner ℝ (c i • (i.1.1 - a₀)) v := (Finset.mul_sum _ _ _).symm
        _ = 2 * inner ℝ v v := by rw [← sum_inner]
    rw [hsum, mul_eq_zero] at hval
    exact hli_diff c (inner_self_eq_zero.mp (hval.resolve_left two_ne_zero))
  · obtain ⟨U, hUS, hUcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hS)
    ext x; simp only [Set.mem_empty_iff_false, iff_false]; intro hx
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, eval_bisectorArrangement_eq_zero_iff] at hx
    let T : Finset (EuclideanSpace ℝ (Fin d)) := insert a₀ (U.map (Function.Embedding.subtype _))
    obtain ⟨hTA, hTcard⟩ := insert_map_erase_sub_and_card ha₀ U
    have hTc : #T = d + 2 := by rw [hTcard, hUcard]
    have hcosph : EuclideanGeometry.Cospherical (T : Set (EuclideanSpace ℝ (Fin d))) := by
      refine ⟨x, dist a₀ x, fun p hp ↦ ?_⟩
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hp) with rfl | hpU
      · rfl
      · obtain ⟨j, hjU, rfl⟩ := Finset.mem_map.mp hpU
        change dist j.1 x = dist a₀ x
        rw [dist_comm, ← hx j (hUS hjU), dist_comm]
    exact (EuclideanSpace.inSphericalGeneralPosition_iff_not_cospherical_card_eq _).mp hsph
      T hTA hTc hcosph

/-- For a finite general-position set $A \subseteq \mathbb{R}^d$ with $a_0 \in A$ and
$|A| \ge d + 1$, the number of $p$-cells ($0 \le p \le d$) in `bisectorArrangement a₀ A` is
$\sum_{i=0}^p \binom{d-i}{p-i} \binom{|A|-1}{d-i}$. -/
theorem card_faceOfDim_bisectorArrangement_of_generalPosition {d p : ℕ}
    {a₀ : EuclideanSpace ℝ (Fin d)} {A : Finset (EuclideanSpace ℝ (Fin d))}
    (ha₀ : a₀ ∈ A) (hcard : d + 1 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin d))))
    (hp : p ≤ d) :
    Fintype.card (HyperplaneArrangement.FaceOfDim (bisectorArrangement a₀ A) p) =
      ∑ i ∈ Finset.range (p + 1), (d - i).choose (p - i) * (A.card - 1).choose (d - i) := by
  have hS := isSimpleAffine_bisectorArrangement_of_generalPosition ha₀ hcard hgp
  have hp' : p ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simpa [finrank_euclideanSpace_fin] using hp
  simpa [finrank_euclideanSpace_fin, Fintype.card_coe, Finset.card_erase_of_mem ha₀] using
    HyperplaneArrangement.card_faceOfDim_of_isSimpleAffine hS hp'

end PlaneArrangements

/-! ### Section 4.1: Two Technical Stability Lemmas -/

section StabilityLemmas

/-- The $k$-th smallest coordinate $\min_k(x)$ of a tuple $x \in \mathbb{R}^n$ ($1 \le k \le n$),
defaulting to $0$ outside $1 \le k \le n$. -/
noncomputable def minRank {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : ℝ :=
  if h : 1 ≤ k ∧ k ≤ n then x (Tuple.sort x ⟨k - 1, by omega⟩) else 0

lemma minRank_def {n : ℕ} (k : ℕ) (x : Fin n → ℝ) :
    minRank k x = if h : 1 ≤ k ∧ k ≤ n then x (Tuple.sort x ⟨k - 1, by omega⟩) else 0 := rfl

@[simp, grind =]
theorem minRank_eq_of_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (x : Fin n → ℝ) :
    minRank k x = x (Tuple.sort x ⟨k - 1, by omega⟩) := by
  rw [minRank_def, dite_eq_left ⟨hk1, hkn⟩]

@[simp]
theorem minRank_zero {n : ℕ} (x : Fin n → ℝ) : minRank 0 x = 0 := by simp [minRank_def]

theorem minRank_of_gt {n k : ℕ} (hkn : n < k) (x : Fin n → ℝ) : minRank k x = 0 := by
  rw [minRank_def, dite_eq_right]; omega

/-- Permuting the coordinates of $x \in \mathbb{R}^n$ preserves `minRank k`. -/
theorem minRank_comp_equiv {n : ℕ} (k : ℕ) (x : Fin n → ℝ) (e : Fin n ≃ Fin n) :
    minRank k (x ∘ e) = minRank k x := by
  by_cases hk : 1 ≤ k ∧ k ≤ n
  · rw [minRank_eq_of_le hk.1 hk.2, minRank_eq_of_le hk.1 hk.2]
    let σ : Equiv.Perm (Fin n) := (Tuple.sort (x ∘ e)).trans e
    have hmono : Monotone (x ∘ σ) := by
      simpa [σ, Function.comp_def] using Tuple.monotone_sort (x ∘ e)
    exact congrFun (Tuple.unique_monotone hmono (Tuple.monotone_sort x)) ⟨k - 1, by omega⟩
  · simp only [minRank_def, hk, ↓reduceDIte]

/-- For $1 \le k \le n$, $\min_k(x) \le c$ if and only if at least $k$ coordinates of $x$ are at
most $c$. -/
theorem minRank_le_iff_le_card_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (x : Fin n → ℝ) (c : ℝ) :
    minRank k x ≤ c ↔ k ≤ (Finset.univ.filter fun i ↦ x i ≤ c).card := by
  classical
  rw [minRank_eq_of_le hk1 hkn]
  let j : Fin n := ⟨k - 1, by omega⟩
  have hsort := (Tuple.lt_card_le_iff_apply_le_of_monotone (f := x ∘ Tuple.sort x) (j := j)
    (a := c) (Tuple.monotone_sort x)).symm
  have hcard : (Finset.univ.filter fun i : Fin n ↦ (x ∘ Tuple.sort x) i ≤ c).card =
      (Finset.univ.filter fun i : Fin n ↦ x i ≤ c).card :=
    Finset.card_bij (fun i _ ↦ Tuple.sort x i)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ (Tuple.sort x).injective h)
      (fun i hi ↦ ⟨(Tuple.sort x).symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa using (Finset.mem_filter.mp hi).2⟩, (Tuple.sort x).apply_symm_apply i⟩)
  change (x ∘ Tuple.sort x) j ≤ c ↔ _
  rw [hsort, hcard]; change k - 1 < _ ↔ _; omega

/-- For $1 \le k \le n$, $c < \min_k(x)$ if and only if strictly fewer than $k$ coordinates of $x$
are at most $c$. -/
theorem lt_minRank_iff_card_le_lt {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (x : Fin n → ℝ) (c : ℝ) :
    c < minRank k x ↔ (Finset.univ.filter fun i ↦ x i ≤ c).card < k := by
  rw [← not_le, minRank_le_iff_le_card_le hk1 hkn, not_le]

/-- For $1 \le k \le n$, $\min_k(x) < c$ if and only if at least $k$ coordinates of $x$ are
strictly less than $c$. -/
theorem minRank_lt_iff_le_card_lt {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (x : Fin n → ℝ) (c : ℝ) :
    minRank k x < c ↔ k ≤ (Finset.univ.filter fun i ↦ x i < c).card := by
  classical
  rw [minRank_eq_of_le hk1 hkn]
  let j : Fin n := ⟨k - 1, by omega⟩
  have hsort := (Tuple.lt_card_lt_iff_apply_lt_of_monotone (f := x ∘ Tuple.sort x) (j := j)
    (a := c) (Tuple.monotone_sort x)).symm
  have hcard : (Finset.univ.filter fun i : Fin n ↦ (x ∘ Tuple.sort x) i < c).card =
      (Finset.univ.filter fun i : Fin n ↦ x i < c).card :=
    Finset.card_bij (fun i _ ↦ Tuple.sort x i)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ (Tuple.sort x).injective h)
      (fun i hi ↦ ⟨(Tuple.sort x).symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa using (Finset.mem_filter.mp hi).2⟩, (Tuple.sort x).apply_symm_apply i⟩)
  change (x ∘ Tuple.sort x) j < c ↔ _
  rw [hsort, hcard]; change k - 1 < _ ↔ _; omega

/-- For $1 \le k \le n$, $c \le \min_k(x)$ if and only if strictly fewer than $k$ coordinates of
$x$ are strictly less than $c$. -/
theorem le_minRank_iff_card_lt_lt {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (x : Fin n → ℝ) (c : ℝ) :
    c ≤ minRank k x ↔ (Finset.univ.filter fun i ↦ x i < c).card < k := by
  rw [← not_lt, minRank_lt_iff_le_card_lt hk1 hkn, not_le]

/-- For $1 \le k \le n$, if $c \le \min_k(x)$, then at most $k - 1$ coordinates of $x$ are
strictly less than $c$. -/
theorem card_lt_le_of_le_minRank {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {x : Fin n → ℝ} {c : ℝ} (hc : c ≤ minRank k x) :
    (Finset.univ.filter fun i ↦ x i < c).card ≤ k - 1 := by
  have hlt := (le_minRank_iff_card_lt_lt hk1 hkn x c).mp hc; omega

private lemma minRank_le_add_of_forall_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {u v : Fin n → ℝ} {ε : ℝ} (huv : ∀ i : Fin n, u i ≤ v i + ε) :
    minRank k u ≤ minRank k v + ε := by
  classical
  rw [minRank_le_iff_le_card_le hk1 hkn]
  have hv := (minRank_le_iff_le_card_le hk1 hkn v (minRank k v)).mp le_rfl
  refine hv.trans (Finset.card_le_card fun i hi ↦ ?_)
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, (huv i).trans (by linarith [hi.2])⟩

/-- **Stability of Rank**: for $1 \le k \le n$, if $|x_i - y_i| \le \varepsilon$ for every
coordinate $i \in \mathrm{Fin}\, n$, then $|\min_k(x) - \min_k(y)| \le \varepsilon$. -/
theorem stability_of_rank {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {x y : Fin n → ℝ} {ε : ℝ} (hxy : ∀ i : Fin n, |x i - y i| ≤ ε) :
    |minRank k x - minRank k y| ≤ ε := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · linarith [minRank_le_add_of_forall_le hk1 hkn (u := x) (v := y) (ε := ε)
      fun i ↦ by linarith [(abs_sub_le_iff.mp (hxy i)).1]]
  · linarith [minRank_le_add_of_forall_le hk1 hkn (u := y) (v := x) (ε := ε)
      fun i ↦ by linarith [(abs_sub_le_iff.mp (hxy i)).2]]

/-- Strict $L_\infty$-perturbation form of `stability_of_rank`: for $1 \le k \le n$, if
$|x_i - y_i| < \varepsilon$ for all $i \in \mathrm{Fin}\, n$, then
$|\min_k(x) - \min_k(y)| < \varepsilon$. -/
theorem stability_of_rank_lt {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {x y : Fin n → ℝ} {ε : ℝ} (hxy : ∀ i : Fin n, |x i - y i| < ε) :
    |minRank k x - minRank k y| < ε := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let ε' : ℝ := Finset.univ.sup' hne fun i ↦ |x i - y i|
  have hε'_lt : ε' < ε := (Finset.sup'_lt_iff hne).mpr fun i _ ↦ hxy i
  exact (stability_of_rank hk1 hkn fun i ↦
    Finset.le_sup' (fun j ↦ |x j - y j|) (Finset.mem_univ i)).trans_lt hε'_lt

/-- For $1 \le k \le n$, `minRank k` is $1$-Lipschitz on `Fin n → ℝ` equipped with the $L_\infty$
supremum metric. -/
theorem lipschitzWith_one_minRank {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    LipschitzWith 1 (minRank (n := n) k) := by
  refine LipschitzWith.mk_one fun x y ↦ ?_
  rw [Real.dist_eq]
  exact stability_of_rank hk1 hkn fun i ↦ Real.dist_eq (x i) (y i) ▸
    (dist_pi_le_iff dist_nonneg).mp le_rfl i

/-- **Uniform Quantitative Stability of Radial Crossing**: for $\ell > 0$, $M > 0$, and
$\varepsilon > 0$, there exists $\tau > 0$ depending only on $(\ell, M, \varepsilon)$ such that
in every dimension $d$, for every unit direction $u \in \mathbb{S}^{d-1}$ and points
$a, p \in \mathbb{R}^d$ satisfying $\ell \le \langle u, a \rangle$, $\ell \le \|a\| \le M$, and
$\mathrm{dist}(p, a) < \tau$, one has $\langle u, p \rangle > 0$ and
$|\lambda(u, p) - \lambda(u, a)| < \varepsilon$. -/
theorem exists_uniform_stability_of_crossing {ℓ M ε : ℝ}
    (hℓ : 0 < ℓ) (hM : 0 < M) (hε : 0 < ε) :
    ∃ τ > 0, ∀ {d : ℕ} {u a p : EuclideanSpace ℝ (Fin d)},
      u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
      ℓ ≤ inner ℝ u a → ℓ ≤ ‖a‖ → ‖a‖ ≤ M → dist p a < τ →
      0 < inner ℝ u p ∧ |rayCrossing u p - rayCrossing u a| < ε := by
  let τ : ℝ := min (ℓ / 2) (ℓ ^ 2 * ε / (4 * M ^ 2))
  have hτ_pos : 0 < τ := lt_min (half_pos hℓ) (by positivity)
  refine ⟨τ, hτ_pos, fun {d u a p} hu hua ha_lo ha_hi hpa ↦ ?_⟩
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
  set r : ℝ := dist p a
  have hr_nonneg : 0 ≤ r := dist_nonneg
  have hr_lt_half : r < ℓ / 2 := hpa.trans_le (min_le_left _ _)
  have hr_lt_eps : r < ℓ ^ 2 * ε / (4 * M ^ 2) := hpa.trans_le (min_le_right _ _)
  have hinner_diff : |inner ℝ u p - inner ℝ u a| ≤ r := by
    rw [← inner_sub_right]
    calc |inner ℝ u (p - a)| ≤ ‖u‖ * ‖p - a‖ := abs_real_inner_le_norm u (p - a)
      _ = r := by rw [hu_norm, one_mul, ← dist_eq_norm]
  have hnorm_diff : |‖p‖ - ‖a‖| ≤ r := by
    rw [show r = ‖p - a‖ from dist_eq_norm p a]
    exact abs_norm_sub_norm_le p a
  have hup_pos : 0 < inner ℝ u p := by
    linarith [(abs_sub_le_iff.mp hinner_diff).2, hua, hr_lt_half]
  refine ⟨hup_pos, ?_⟩
  let δ : ℝ := r / ℓ
  have hδ_nonneg : 0 ≤ δ := div_nonneg hr_nonneg hℓ.le
  have hδ_lt_half : δ < 1 / 2 := by
    dsimp [δ]; rw [div_lt_iff₀ hℓ]; linarith
  have hr_eq : r = ℓ * δ := by
    dsimp [δ]; rw [mul_div_cancel₀ _ hℓ.ne']
  have hr_le_a : r ≤ ‖a‖ * δ := hr_eq ▸ mul_le_mul_of_nonneg_right ha_lo hδ_nonneg
  have hr_le_ua : r ≤ inner ℝ u a * δ := hr_eq ▸ mul_le_mul_of_nonneg_right hua hδ_nonneg
  have hp_hi : ‖p‖ ≤ ‖a‖ * (1 + δ) := by
    linarith [(abs_sub_le_iff.mp hnorm_diff).1, hr_le_a]
  have hp_lo : ‖a‖ * (1 - δ) ≤ ‖p‖ := by
    linarith [(abs_sub_le_iff.mp hnorm_diff).2, hr_le_a]
  have hup_hi : inner ℝ u p ≤ inner ℝ u a * (1 + δ) := by
    linarith [(abs_sub_le_iff.mp hinner_diff).1, hr_le_ua]
  have hup_lo : inner ℝ u a * (1 - δ) ≤ inner ℝ u p := by
    linarith [(abs_sub_le_iff.mp hinner_diff).2, hr_le_ua]
  have ha_pos : 0 < ‖a‖ := hℓ.trans_le ha_lo
  have hua_pos : 0 < inner ℝ u a := hℓ.trans_le hua
  have h1m_pos : 0 < 1 - δ := by linarith
  have h1p_pos : 0 < 1 + δ := by linarith
  have hp_sq_hi : ‖p‖ ^ 2 ≤ ‖a‖ ^ 2 * (1 + δ) ^ 2 := by
    have h1 := mul_self_le_mul_self (norm_nonneg p) hp_hi
    nlinarith
  have hp_sq_lo : ‖a‖ ^ 2 * (1 - δ) ^ 2 ≤ ‖p‖ ^ 2 := by
    have hnonneg : 0 ≤ ‖a‖ * (1 - δ) := mul_nonneg ha_pos.le h1m_pos.le
    have h1 := mul_self_le_mul_self hnonneg hp_lo
    nlinarith
  have hrc_pos : 0 < rayCrossing u a := by
    rw [rayCrossing_def]; positivity
  have hupper : rayCrossing u p - rayCrossing u a ≤ 8 * δ * rayCrossing u a := by
    have hrat : (1 + δ) ^ 2 ≤ (1 + 8 * δ) * (1 - δ) := by nlinarith
    have hstep : rayCrossing u p ≤ rayCrossing u a * (1 + 8 * δ) := by
      rw [rayCrossing_def, rayCrossing_def, div_le_iff₀ (by positivity)]
      calc ‖p‖ ^ 2
        _ ≤ ‖a‖ ^ 2 * (1 + δ) ^ 2 := hp_sq_hi
        _ ≤ ‖a‖ ^ 2 * ((1 + 8 * δ) * (1 - δ)) :=
            mul_le_mul_of_nonneg_left hrat (sq_nonneg _)
        _ = (‖a‖ ^ 2 / (2 * inner ℝ u a)) * (1 + 8 * δ) * (2 * (inner ℝ u a * (1 - δ))) := by
            field_simp [hua_pos.ne']
        _ ≤ (‖a‖ ^ 2 / (2 * inner ℝ u a)) * (1 + 8 * δ) * (2 * inner ℝ u p) := by
            have hfac : 0 ≤ (‖a‖ ^ 2 / (2 * inner ℝ u a)) * (1 + 8 * δ) := by positivity
            exact mul_le_mul_of_nonneg_left (by linarith) hfac
    linarith
  have hlower : rayCrossing u a - rayCrossing u p ≤ 8 * δ * rayCrossing u a := by
    have hrat : (1 - 8 * δ) * (1 + δ) ≤ (1 - δ) ^ 2 := by nlinarith
    have hstep : rayCrossing u a * (1 - 8 * δ) ≤ rayCrossing u p := by
      rw [rayCrossing_def, rayCrossing_def, le_div_iff₀ (by positivity)]
      by_cases h18 : 0 ≤ 1 - 8 * δ
      · calc (‖a‖ ^ 2 / (2 * inner ℝ u a)) * (1 - 8 * δ) * (2 * inner ℝ u p)
          _ ≤ (‖a‖ ^ 2 / (2 * inner ℝ u a)) * (1 - 8 * δ) * (2 * (inner ℝ u a * (1 + δ))) := by
              have hfac : 0 ≤ (‖a‖ ^ 2 / (2 * inner ℝ u a)) * (1 - 8 * δ) :=
                mul_nonneg (by positivity) h18
              exact mul_le_mul_of_nonneg_left (by linarith) hfac
          _ = ‖a‖ ^ 2 * ((1 - 8 * δ) * (1 + δ)) := by field_simp [hua_pos.ne']
          _ ≤ ‖a‖ ^ 2 * (1 - δ) ^ 2 := mul_le_mul_of_nonneg_left hrat (sq_nonneg _)
          _ ≤ ‖p‖ ^ 2 := hp_sq_lo
      · push Not at h18
        have hneg : (‖a‖ ^ 2 / (2 * inner ℝ u a)) * (1 - 8 * δ) * (2 * inner ℝ u p) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by positivity) h18.le) (by positivity)
        exact hneg.trans (sq_nonneg ‖p‖)
    linarith
  have habs_le : |rayCrossing u p - rayCrossing u a| ≤ 8 * δ * rayCrossing u a :=
    abs_sub_le_iff.mpr ⟨hupper, hlower⟩
  have hrc_le : rayCrossing u a ≤ M ^ 2 / (2 * ℓ) := by
    rw [rayCrossing_def]
    have hnum : ‖a‖ ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith [norm_nonneg a]) ha_hi
    exact div_le_div₀ (sq_nonneg M) hnum (by positivity) (by linarith)
  have hδ_lt : δ < ℓ * ε / (4 * M ^ 2) := by
    dsimp [δ]
    rw [div_lt_iff₀ hℓ]
    calc r < ℓ ^ 2 * ε / (4 * M ^ 2) := hr_lt_eps
      _ = (ℓ * ε / (4 * M ^ 2)) * ℓ := by ring
  calc |rayCrossing u p - rayCrossing u a|
    _ ≤ 8 * δ * rayCrossing u a := habs_le
    _ ≤ 8 * δ * (M ^ 2 / (2 * ℓ)) :=
        mul_le_mul_of_nonneg_left hrc_le (by positivity)
    _ < 8 * (ℓ * ε / (4 * M ^ 2)) * (M ^ 2 / (2 * ℓ)) :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hδ_lt (by norm_num)) (by positivity)
    _ = ε := by field_simp [hℓ.ne', hM.ne']; ring

/-- **Stability of Crossing**: for any unit vector $u \in \mathbb{S}^{d-1}$, nonzero point
$a \in \mathbb{R}^d \setminus \{0\}$ with $\langle u, a \rangle > 0$, and $\varepsilon > 0$, there
exists $\tau > 0$ such that every $p \in \mathbb{R}^d$ with $\mathrm{dist}(p, a) < \tau$ satisfies
$\langle u, p \rangle > 0$ and $\lambda(u, p) < \lambda(u, a) + \varepsilon$. -/
theorem stability_of_crossing {d : ℕ} {u a : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ha : a ≠ 0) (hua : 0 < inner ℝ u a) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ > 0, ∀ p : EuclideanSpace ℝ (Fin d), dist p a < τ →
      0 < inner ℝ u p ∧ rayCrossing u p < rayCrossing u a + ε := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  obtain ⟨τ, hτ, hstab⟩ :=
    exists_uniform_stability_of_crossing (lt_min hua ha_pos) ha_pos hε
  refine ⟨τ, hτ, fun p hpa ↦ ?_⟩
  obtain ⟨hup, habs⟩ := hstab hu (min_le_left _ _) (min_le_right _ _) le_rfl hpa
  exact ⟨hup, by linarith [(abs_sub_lt_iff.mp habs).1]⟩

end StabilityLemmas

/-! ### Section 5.2: Unit-Sphere Inversion and $k$-Sets -/

section InversionAndKSets

/-- Inversion in the unit sphere centered at the origin in $\mathbb{R}^d$, sending
$x \mapsto \|x\|^{-2} x$ (and $0 \mapsto 0$). -/
noncomputable def unitSphereInv {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (‖x‖ ^ 2)⁻¹ • x

lemma unitSphereInv_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    unitSphereInv x = (‖x‖ ^ 2)⁻¹ • x := rfl

/-- `unitSphereInv` coincides with `EuclideanGeometry.inversion 0 1` on all of $\mathbb{R}^d$. -/
theorem unitSphereInv_eq_inversion {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    unitSphereInv x = EuclideanGeometry.inversion 0 1 x := by
  rw [unitSphereInv_def, EuclideanGeometry.inversion_def]
  simp

@[simp, grind =]
theorem unitSphereInv_zero {d : ℕ} :
    unitSphereInv (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  rw [unitSphereInv_eq_inversion, EuclideanGeometry.inversion_self]

@[simp, grind =]
theorem unitSphereInv_eq_zero {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    unitSphereInv x = 0 ↔ x = 0 := by
  rw [unitSphereInv_eq_inversion, EuclideanGeometry.inversion_eq_center one_ne_zero]

theorem unitSphereInv_ne_zero {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    unitSphereInv x ≠ 0 :=
  unitSphereInv_eq_zero.not.mpr hx

@[simp, grind =]
theorem unitSphereInv_unitSphereInv {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    unitSphereInv (unitSphereInv x) = x := by
  rw [unitSphereInv_eq_inversion, unitSphereInv_eq_inversion,
    EuclideanGeometry.inversion_inversion 0 one_ne_zero]

/-- Unit-sphere inversion `unitSphereInv` is an involution on $\mathbb{R}^d$. -/
theorem unitSphereInv_involutive {d : ℕ} :
    Function.Involutive (unitSphereInv (d := d)) :=
  unitSphereInv_unitSphereInv

/-- Unit-sphere inversion `unitSphereInv` is globally injective on $\mathbb{R}^d$. -/
theorem unitSphereInv_injective {d : ℕ} :
    Function.Injective (unitSphereInv (d := d)) :=
  unitSphereInv_involutive.injective

/-- Unit-sphere inversion `unitSphereInv` is injective on every subset of $\mathbb{R}^d$. -/
theorem unitSphereInv_injOn {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} :
    Set.InjOn unitSphereInv S :=
  unitSphereInv_injective.injOn

@[simp, grind =]
theorem norm_unitSphereInv {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖unitSphereInv x‖ = ‖x‖⁻¹ := by
  have h := EuclideanGeometry.dist_inversion_center (0 : EuclideanSpace ℝ (Fin d)) x 1
  simpa [← unitSphereInv_eq_inversion, dist_zero_right] using h

/-- Unit-sphere inversion fixes every point on the unit sphere $\mathbb{S}^{d-1}$. -/
theorem unitSphereInv_of_mem_sphere_one {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    unitSphereInv x = x := by
  rw [unitSphereInv_eq_inversion]
  exact EuclideanGeometry.inversion_of_mem_sphere hx

/-- For $x \ne 0$, unit-sphere inversion maps points on or outside the unit sphere to points on or
inside the unit sphere. -/
theorem norm_unitSphereInv_le_one_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ‖unitSphereInv x‖ ≤ 1 ↔ 1 ≤ ‖x‖ := by
  rw [norm_unitSphereInv, inv_le_one₀ (norm_pos_iff.mpr hx)]

private lemma dist_sq_sub_norm_sq_eq_mul_unitSphereInv {d : ℕ}
    {x a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) :
    dist x a ^ 2 - ‖x‖ ^ 2 = ‖a‖ ^ 2 * (1 - 2 * inner ℝ x (unitSphereInv a)) := by
  have ha_sq : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  rw [dist_eq_norm, norm_sub_sq_real, unitSphereInv_def, real_inner_smul_right]
  field_simp [ha_sq]
  ring

/-- **Anchored-ball to open half-space duality**: for $a \ne 0$ and any center $x \in \mathbb{R}^d$,
$a$ lies strictly inside the $0$-anchored ball $B(x, \|x\|)$ if and only if its inversion
$\iota(a)$ satisfies $1 < 2 \langle x, \iota(a) \rangle$. -/
theorem dist_lt_norm_iff_one_lt_two_mul_inner_unitSphereInv {d : ℕ}
    {x a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) :
    dist x a < ‖x‖ ↔ 1 < 2 * inner ℝ x (unitSphereInv a) := by
  have ha_sq : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  have hsq : dist x a < ‖x‖ ↔ dist x a ^ 2 - ‖x‖ ^ 2 < 0 :=
    ⟨fun h ↦ by nlinarith [dist_nonneg (x := x) (y := a), norm_nonneg x],
     fun h ↦ by nlinarith [dist_nonneg (x := x) (y := a), norm_nonneg x]⟩
  rw [hsq, dist_sq_sub_norm_sq_eq_mul_unitSphereInv ha]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- Closed anchored-ball to closed half-space duality: for $a \ne 0$ and $x \in \mathbb{R}^d$,
$\mathrm{dist}(x, a) \le \|x\|$ if and only if $1 \le 2 \langle x, \iota(a) \rangle$. -/
theorem dist_le_norm_iff_one_le_two_mul_inner_unitSphereInv {d : ℕ}
    {x a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) :
    dist x a ≤ ‖x‖ ↔ 1 ≤ 2 * inner ℝ x (unitSphereInv a) := by
  have ha_sq : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  have hsq : dist x a ≤ ‖x‖ ↔ dist x a ^ 2 - ‖x‖ ^ 2 ≤ 0 :=
    ⟨fun h ↦ by nlinarith [dist_nonneg (x := x) (y := a), norm_nonneg x],
     fun h ↦ by nlinarith [dist_nonneg (x := x) (y := a), norm_nonneg x]⟩
  rw [hsq, dist_sq_sub_norm_sq_eq_mul_unitSphereInv ha]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- Anchored-sphere to hyperplane duality: for $a \ne 0$ and $x \in \mathbb{R}^d$,
$\mathrm{dist}(x, a) = \|x\|$ if and only if $2 \langle x, \iota(a) \rangle = 1$. -/
theorem dist_eq_norm_iff_two_mul_inner_unitSphereInv_eq_one {d : ℕ}
    {x a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) :
    dist x a = ‖x‖ ↔ 2 * inner ℝ x (unitSphereInv a) = 1 := by
  have ha_sq : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  have hsq : dist x a = ‖x‖ ↔ dist x a ^ 2 - ‖x‖ ^ 2 = 0 :=
    ⟨fun h ↦ by rw [h, sub_self],
     fun h ↦ by nlinarith [dist_nonneg (x := x) (y := a), norm_nonneg x]⟩
  rw [hsq, dist_sq_sub_norm_sq_eq_mul_unitSphereInv ha, mul_eq_zero]
  exact ⟨fun h ↦ by linarith [h.resolve_left ha_sq], fun h ↦ Or.inr (by linarith)⟩

/-- A subset $S \subseteq A$ of a finite point set $A \subseteq \mathbb{R}^d$ is a *$k$-set* of $A$
if $|S| = k$ and $S$ is the intersection of $A$ with an open half-space
$\{z \in \mathbb{R}^d \mid c < \langle u, z \rangle\}$ ($u \ne 0$). -/
def IsKSet {d : ℕ} (k : ℕ) (A S : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  S ⊆ A ∧ S.card = k ∧
    ∃ (u : EuclideanSpace ℝ (Fin d)) (c : ℝ),
      u ≠ 0 ∧ S = A.filter (fun z ↦ c < inner ℝ u z)

lemma isKSet_def {d : ℕ} (k : ℕ) (A S : Finset (EuclideanSpace ℝ (Fin d))) :
    IsKSet k A S =
      (S ⊆ A ∧ S.card = k ∧
        ∃ (u : EuclideanSpace ℝ (Fin d)) (c : ℝ),
          u ≠ 0 ∧ S = A.filter (fun z ↦ c < inner ℝ u z)) := rfl

@[simp, grind =]
theorem isKSet_iff {d k : ℕ} {A S : Finset (EuclideanSpace ℝ (Fin d))} :
    IsKSet k A S ↔
      S ⊆ A ∧ S.card = k ∧
        ∃ (u : EuclideanSpace ℝ (Fin d)) (c : ℝ),
          u ≠ 0 ∧ S = A.filter (fun z ↦ c < inner ℝ u z) := Iff.rfl

/-- The finite set of all $k$-sets of a finite point set $A \subseteq \mathbb{R}^d$. -/
noncomputable def kSetFinset {d : ℕ} (k : ℕ) (A : Finset (EuclideanSpace ℝ (Fin d))) :
    Finset (Finset (EuclideanSpace ℝ (Fin d))) := by
  classical exact A.powerset.filter (IsKSet k A)

lemma kSetFinset_def {d : ℕ} (k : ℕ) (A : Finset (EuclideanSpace ℝ (Fin d))) :
    kSetFinset k A = by classical exact A.powerset.filter (IsKSet k A) := rfl

@[simp, grind =]
theorem mem_kSetFinset_iff {d k : ℕ} {A S : Finset (EuclideanSpace ℝ (Fin d))} :
    S ∈ kSetFinset k A ↔ IsKSet k A S := by
  classical
  simp only [kSetFinset_def, Finset.mem_filter, Finset.mem_powerset, isKSet_iff]
  tauto

/-- Under unit-sphere inversion, the points of a finite set $F \subseteq \mathbb{R}^d \setminus
\{0\}$ lying strictly inside a nondegenerate $0$-anchored ball $B(x, \|x\|)$ ($x \ne 0$) map to a
$k$-set of $\iota(F)$ witnessed by an open half-space avoiding the origin ($c = 1/2 > 0$). -/
theorem isKSet_image_unitSphereInv_filter_dist_lt {d : ℕ}
    {F : Finset (EuclideanSpace ℝ (Fin d))} (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∉ F)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    IsKSet ((F.filter fun a ↦ dist x a < ‖x‖).card) (F.image unitSphereInv)
      ((F.filter fun a ↦ dist x a < ‖x‖).image unitSphereInv) := by
  classical
  have hcard : ((F.filter fun a ↦ dist x a < ‖x‖).image unitSphereInv).card =
      (F.filter fun a ↦ dist x a < ‖x‖).card :=
    Finset.card_image_of_injective _ unitSphereInv_injective
  refine ⟨Finset.image_subset_image (Finset.filter_subset _ F), hcard, x, 1 / 2, hx, ?_⟩
  ext z
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨a, ⟨haF, hlt⟩, rfl⟩
    have ha0 : a ≠ 0 := fun h ↦ h0 (h ▸ haF)
    have h2 := (dist_lt_norm_iff_one_lt_two_mul_inner_unitSphereInv ha0).mp hlt
    exact ⟨⟨a, haF, rfl⟩, by linarith⟩
  · rintro ⟨⟨a, haF, rfl⟩, hgt⟩
    have ha0 : a ≠ 0 := fun h ↦ h0 (h ▸ haF)
    refine ⟨a, ⟨haF, ?_⟩, rfl⟩
    exact (dist_lt_norm_iff_one_lt_two_mul_inner_unitSphereInv ha0).mpr (by linarith)

/-- Every finite set $A \subseteq \mathbb{R}^d$ has at most $\binom{|A|}{k}$ $k$-sets. -/
theorem card_kSetFinset_le_choose {d k : ℕ} (A : Finset (EuclideanSpace ℝ (Fin d))) :
    (kSetFinset k A).card ≤ A.card.choose k := by
  classical
  calc (kSetFinset k A).card
    _ ≤ (A.powersetCard k).card := Finset.card_le_card fun S hS ↦ by
        obtain ⟨hSA, hcard, -⟩ := (mem_kSetFinset_iff.mp hS)
        exact Finset.mem_powersetCard.mpr ⟨hSA, hcard⟩
    _ = A.card.choose k := Finset.card_powersetCard k A

/-- The set of $k$-set counts over all $n$-point subsets of $\mathbb{R}^d$ is bounded above by
$\binom{n}{k}$. -/
theorem bddAbove_card_kSetFinset (k d n : ℕ) :
    BddAbove ((fun A : Finset (EuclideanSpace ℝ (Fin d)) ↦ (kSetFinset k A).card) ''
      {A | A.card = n}) := by
  refine ⟨n.choose k, ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  rw [Set.mem_ofPred_eq] at hA
  exact hA ▸ card_kSetFinset_le_choose A

/-- Maximum number $f_k^{(d)}(n)$ of $k$-sets determined by any $n$-point set in $\mathbb{R}^d$. -/
noncomputable def maxKSets (k d n : ℕ) : ℕ :=
  sSup ((fun A : Finset (EuclideanSpace ℝ (Fin d)) ↦ (kSetFinset k A).card) ''
    {A | A.card = n})

lemma maxKSets_def (k d n : ℕ) :
    maxKSets k d n =
      sSup ((fun A : Finset (EuclideanSpace ℝ (Fin d)) ↦ (kSetFinset k A).card) ''
        {A | A.card = n}) := rfl

/-- Every $n$-point set $A \subseteq \mathbb{R}^d$ has at most `maxKSets k d n` $k$-sets. -/
theorem card_kSetFinset_le_maxKSets {d k n : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin d))} (hA : A.card = n) :
    (kSetFinset k A).card ≤ maxKSets k d n :=
  le_csSup (bddAbove_card_kSetFinset k d n) ⟨A, hA, rfl⟩

/-- The extremal $k$-set count $f_k^{(d)}(n)$ is at most $\binom{n}{k}$. -/
theorem maxKSets_le_choose (k d n : ℕ) :
    maxKSets k d n ≤ n.choose k := by
  let S := (fun A : Finset (EuclideanSpace ℝ (Fin d)) ↦ (kSetFinset k A).card) ''
    {A | A.card = n}
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [maxKSets_def, S, hS]
  · refine csSup_le hS ?_
    rintro _ ⟨A, hA, rfl⟩
    rw [Set.mem_ofPred_eq] at hA
    exact hA ▸ card_kSetFinset_le_choose A

private lemma exists_finset_card_eq_of_one_le {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ∃ A : Finset (EuclideanSpace ℝ (Fin d)), A.card = n := by
  classical
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : e₀ ≠ 0 := by
    intro h0
    have hval : e₀ ⟨0, hd⟩ = 0 := by rw [h0]; rfl
    simp [e₀] at hval
  have hinj : Function.Injective (fun m : ℕ ↦ (m : ℝ) • e₀) := fun m₁ m₂ h ↦ by
    have hsm := smul_left_injective ℝ he₀ h
    exact_mod_cast hsm
  refine ⟨(Finset.range n).image (fun m : ℕ ↦ (m : ℝ) • e₀), ?_⟩
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range]

/-- For $d \ge 1$, the supremum `maxKSets k d n` is attained by some $n$-point set in
$\mathbb{R}^d$. -/
theorem exists_card_kSetFinset_eq_maxKSets {d : ℕ} (hd : 1 ≤ d) (k n : ℕ) :
    ∃ A : Finset (EuclideanSpace ℝ (Fin d)),
      A.card = n ∧ (kSetFinset k A).card = maxKSets k d n := by
  obtain ⟨A₀, hA₀⟩ := exists_finset_card_eq_of_one_le hd n
  have hmem := Nat.sSup_mem (s := (fun A : Finset (EuclideanSpace ℝ (Fin d)) ↦
      (kSetFinset k A).card) '' {A | A.card = n})
    ⟨_, ⟨A₀, hA₀, rfl⟩⟩ (bddAbove_card_kSetFinset k d n)
  rcases hmem with ⟨A, hA, heq⟩
  exact ⟨A, hA, heq⟩

/-- In dimension $d \ge 1$, every $n$-point set has $\emptyset$ as its unique $0$-set, so
$f_0^{(d)}(n) = 1$. -/
theorem maxKSets_zero {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    maxKSets 0 d n = 1 := by
  classical
  have hcard_one : ∀ A : Finset (EuclideanSpace ℝ (Fin d)), (kSetFinset 0 A).card = 1 := fun A ↦ by
    let u : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    have hu : u ≠ 0 := by
      intro h0
      have hval : u ⟨0, hd⟩ = 0 := by rw [h0]; rfl
      simp [u] at hval
    have hemp : IsKSet 0 A ∅ := by
      refine ⟨Finset.empty_subset A, Finset.card_empty, u, ?_⟩
      rcases A.eq_empty_or_nonempty with rfl | hAne
      · exact ⟨0, hu, by simp⟩
      · refine ⟨A.sup' hAne (fun z ↦ inner ℝ u z), hu, ?_⟩
        symm
        rw [Finset.filter_eq_empty_iff]
        intro z hz
        exact not_lt_of_ge (Finset.le_sup' (fun w ↦ inner ℝ u w) hz)
    have hset : kSetFinset 0 A = {∅} := by
      ext S
      rw [mem_kSetFinset_iff, Finset.mem_singleton]
      exact ⟨fun h ↦ Finset.card_eq_zero.mp h.2.1, fun h ↦ h ▸ hemp⟩
    rw [hset, Finset.card_singleton]
  obtain ⟨A, hA, heq⟩ := exists_card_kSetFinset_eq_maxKSets hd 0 n
  rw [← heq, hcard_one A]

/-- When $k > n$, no $n$-point set can have a $k$-element subset, so $f_k^{(d)}(n) = 0$. -/
theorem maxKSets_eq_zero_of_gt {k d n : ℕ} (hkn : n < k) :
    maxKSets k d n = 0 :=
  Nat.eq_zero_of_le_zero ((maxKSets_le_choose k d n).trans (Nat.choose_eq_zero_of_lt hkn).le)

/-- Any finite collection $\mathcal{F}$ of $k$-subsets of $A \subseteq \mathbb{R}^d$ ($d \ge 1$,
$|A| \le n$) witnessed by open half-spaces strictly avoiding the origin ($c > 0$) remains a
collection of $k$-sets inside an enlarged $n$-point set $A' \supseteq A$. -/
theorem exists_superset_card_eq_subset_kSetFinset_of_pos {d k n : ℕ} (hd : 1 ≤ d)
    {A : Finset (EuclideanSpace ℝ (Fin d))} (hAn : A.card ≤ n)
    (ℱ : Finset (Finset (EuclideanSpace ℝ (Fin d))))
    (hℱ : ∀ S ∈ ℱ, S ⊆ A ∧ S.card = k ∧
      ∃ (u : EuclideanSpace ℝ (Fin d)) (c : ℝ),
        u ≠ 0 ∧ 0 < c ∧ S = A.filter (fun z ↦ c < inner ℝ u z)) :
    ∃ A' : Finset (EuclideanSpace ℝ (Fin d)),
      A ⊆ A' ∧ A'.card = n ∧ ℱ ⊆ kSetFinset k A' := by
  classical
  choose uFun cFun hu_ne hc_pos hS_eq using fun S : ℱ ↦ (hℱ S.1 S.2).2.2
  let boundHalf : ℝ :=
    if hne : ℱ.attach.Nonempty then
      ℱ.attach.inf' hne fun S ↦ cFun S / (2 * ‖uFun S‖)
    else 1
  have hbh_pos : 0 < boundHalf := by
    change 0 < if hne : ℱ.attach.Nonempty then
      ℱ.attach.inf' hne (fun S ↦ cFun S / (2 * ‖uFun S‖)) else 1
    split_ifs with hne
    · refine (Finset.lt_inf'_iff hne).mpr fun S _ ↦ ?_
      have hnorm : 0 < ‖uFun S‖ := norm_pos_iff.mpr (hu_ne S)
      exact div_pos (hc_pos S) (by positivity)
    · exact one_pos
  let Anz : Finset (EuclideanSpace ℝ (Fin d)) := A.filter (· ≠ 0)
  let boundAvoid : ℝ := if hne : Anz.Nonempty then Anz.inf' hne (fun z ↦ ‖z‖ / 2) else 1
  have hba_pos : 0 < boundAvoid := by
    change 0 < if hne : Anz.Nonempty then Anz.inf' hne (fun z ↦ ‖z‖ / 2) else 1
    split_ifs with hne
    · refine (Finset.lt_inf'_iff hne).mpr fun z hz ↦ ?_
      have hzn : 0 < ‖z‖ := norm_pos_iff.mpr (Finset.mem_filter.mp hz).2
      positivity
    · exact one_pos
  let r : ℝ := min boundHalf boundAvoid
  have hr_pos : 0 < r := lt_min hbh_pos hba_pos
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by simp [h] at he₀_norm
  let padPt : ℕ → EuclideanSpace ℝ (Fin d) := fun m ↦ (r / ((m : ℝ) + 1)) • e₀
  have hpad_inj : Function.Injective padPt := fun m₁ m₂ h ↦ by
    have hsm := smul_left_injective ℝ he₀_ne h
    have h1 : (0 : ℝ) < (m₁ : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (m₂ : ℝ) + 1 := by positivity
    have heq : (m₁ : ℝ) + 1 = (m₂ : ℝ) + 1 := by
      have hm := congrArg (fun t ↦ t * ((m₁ : ℝ) + 1) * ((m₂ : ℝ) + 1)) hsm
      have hsimp1 : r / ((m₁ : ℝ) + 1) * ((m₁ : ℝ) + 1) * ((m₂ : ℝ) + 1) =
          r * ((m₂ : ℝ) + 1) := by field_simp [h1.ne']
      have hsimp2 : r / ((m₂ : ℝ) + 1) * ((m₁ : ℝ) + 1) * ((m₂ : ℝ) + 1) =
          r * ((m₁ : ℝ) + 1) := by field_simp [h2.ne']
      change r / ((m₁ : ℝ) + 1) * ((m₁ : ℝ) + 1) * ((m₂ : ℝ) + 1) =
          r / ((m₂ : ℝ) + 1) * ((m₁ : ℝ) + 1) * ((m₂ : ℝ) + 1) at hm
      rw [hsimp1, hsimp2] at hm
      exact (mul_right_inj' hr_pos.ne').mp hm.symm
    exact_mod_cast add_right_cancel heq
  have hpad_norm : ∀ m : ℕ, 0 < ‖padPt m‖ ∧ ‖padPt m‖ ≤ r := fun m ↦ by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hpos : 0 < r / ((m : ℝ) + 1) := div_pos hr_pos (by positivity)
    rw [show ‖padPt m‖ = r / ((m : ℝ) + 1) by
      dsimp [padPt]; rw [norm_smul, Real.norm_of_nonneg hpos.le, he₀_norm, mul_one]]
    exact ⟨hpos, div_le_self hr_pos.le hm1⟩
  let P : Finset (EuclideanSpace ℝ (Fin d)) := (Finset.range (n - A.card)).image padPt
  have hdisj : Disjoint A P := Finset.disjoint_right.mpr fun w hwP hwA ↦ by
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hwP
    obtain ⟨hm_pos, hm_le⟩ := hpad_norm m
    have hwAnz : padPt m ∈ Anz := Finset.mem_filter.mpr ⟨hwA, norm_ne_zero_iff.mp hm_pos.ne'⟩
    have hba_le : boundAvoid ≤ ‖padPt m‖ / 2 := by
      change (if hne : Anz.Nonempty then Anz.inf' hne (fun z ↦ ‖z‖ / 2) else 1) ≤ _
      rw [dite_eq_left ⟨padPt m, hwAnz⟩]
      exact Finset.inf'_le (fun z ↦ ‖z‖ / 2) hwAnz
    linarith [min_le_right boundHalf boundAvoid]
  refine ⟨A ∪ P, Finset.subset_union_left, ?_, fun S hS ↦ ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hpad_inj,
      Finset.card_range]; omega
  · rw [mem_kSetFinset_iff]
    refine ⟨(hℱ S hS).1.trans Finset.subset_union_left, (hℱ S hS).2.1,
      uFun ⟨S, hS⟩, cFun ⟨S, hS⟩, hu_ne ⟨S, hS⟩, ?_⟩
    have hP_empty : P.filter (fun z ↦ cFun ⟨S, hS⟩ < inner ℝ (uFun ⟨S, hS⟩) z) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro w hwP
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hwP
      have hmem_att : (⟨S, hS⟩ : ℱ) ∈ ℱ.attach := Finset.mem_attach ℱ ⟨S, hS⟩
      have hbh_le : boundHalf ≤ cFun ⟨S, hS⟩ / (2 * ‖uFun ⟨S, hS⟩‖) := by
        change (if hne : ℱ.attach.Nonempty then
          ℱ.attach.inf' hne (fun T ↦ cFun T / (2 * ‖uFun T‖)) else 1) ≤ _
        rw [dite_eq_left ⟨⟨S, hS⟩, hmem_att⟩]
        exact Finset.inf'_le (fun T ↦ cFun T / (2 * ‖uFun T‖)) hmem_att
      have hle_bh : r ≤ cFun ⟨S, hS⟩ / (2 * ‖uFun ⟨S, hS⟩‖) :=
        (min_le_left boundHalf boundAvoid).trans hbh_le
      have hu_pos : 0 < ‖uFun ⟨S, hS⟩‖ := norm_pos_iff.mpr (hu_ne ⟨S, hS⟩)
      have hprod : ‖uFun ⟨S, hS⟩‖ * ‖padPt m‖ ≤ cFun ⟨S, hS⟩ / 2 := by
        calc ‖uFun ⟨S, hS⟩‖ * ‖padPt m‖
          _ ≤ ‖uFun ⟨S, hS⟩‖ * r := mul_le_mul_of_nonneg_left (hpad_norm m).2 hu_pos.le
          _ ≤ ‖uFun ⟨S, hS⟩‖ * (cFun ⟨S, hS⟩ / (2 * ‖uFun ⟨S, hS⟩‖)) :=
              mul_le_mul_of_nonneg_left hle_bh hu_pos.le
          _ = cFun ⟨S, hS⟩ / 2 := by field_simp [hu_pos.ne']
      have hin : inner ℝ (uFun ⟨S, hS⟩) (padPt m) ≤ ‖uFun ⟨S, hS⟩‖ * ‖padPt m‖ :=
        (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      have hc0 := hc_pos ⟨S, hS⟩
      exact not_lt_of_ge (by linarith)
    rw [Finset.filter_union, hP_empty, Finset.union_empty]
    exact hS_eq ⟨S, hS⟩

end InversionAndKSets

end Papers.arxiv_2204_01077

end
