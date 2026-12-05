module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishal Agrawal, Megha Pandey, Tanmoy Som,
   "Box Dimension and Fractional Integrals of Multivariate Fractal Interpolation Functions",
   arXiv:2206.13186, https://arxiv.org/abs/2206.13186. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_13186.Defs
public import Papers.arxiv_2206_13186.FractalInterpolation
public import Papers.arxiv_2206_13186.GraphDimension
public import TauCeti.Analysis.Holder.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Hölder Regularity and Dimension Bounds for Multivariate α-Fractal Functions

This module proves Hölder regularity and graph dimension bounds for multivariate `α`-fractal
functions over general rectangular affine contraction nets (Theorem 4.9 of `arXiv:2206.13186`).

## Main definitions and results
* `minAffineWidth`: minimum affine contraction width across all coordinates and subintervals.
* `alphaFractal_memHolder_of_norm_lt`: Hölder regularity of `A.alphaFractal` under
  `‖A.alpha‖ / (minAffineWidth hq Δ) ^ (σ : ℝ) < 1`.
* `theorem_4_9_holder_and_dim`: Hölder regularity in `TauCeti.HolderSpace` and graph dimension
  chain for `A.alphaFractal`.
-/

namespace Papers.arxiv_2206_13186

open scoped NNReal ENNReal BoundedContinuousFunction
open Set Metric ContinuousMap

public section

private lemma holderWith_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {K σ : ℝ≥0} {f : X → Y} (h : ∀ x y, dist (f x) (f y) ≤ (K : ℝ) * (dist x y) ^ (σ : ℝ)) :
    HolderWith K σ f := fun x y => by
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg σ.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h x y)

/-! ### Minimum Affine Width and Iterated Affine Cells -/

/-- Minimum subinterval width (equivalently, minimum absolute affine slope) across all
coordinates and subintervals of a rectangular grid net `Δ` on `I^q` (`q > 0`). -/
noncomputable def minAffineWidth {q : ℕ} {M : Fin q → ℕ} (hq : 0 < q) (Δ : GridNet q M) : ℝ :=
  (Finset.univ : Finset (Σ k : Fin q, Fin (M k))).inf'
    (Finset.univ_nonempty_iff.mpr ⟨⟨⟨0, hq⟩, ⟨0, (Δ.part ⟨0, hq⟩).pos_M⟩⟩⟩)
    (fun p => (Δ.part p.1).width p.2)

lemma minAffineWidth_def {q : ℕ} {M : Fin q → ℕ} (hq : 0 < q) (Δ : GridNet q M) :
    minAffineWidth hq Δ =
      (Finset.univ : Finset (Σ k : Fin q, Fin (M k))).inf'
        (Finset.univ_nonempty_iff.mpr ⟨⟨⟨0, hq⟩, ⟨0, (Δ.part ⟨0, hq⟩).pos_M⟩⟩⟩)
        (fun p => (Δ.part p.1).width p.2) := by
  rfl

lemma minAffineWidth_pos {q : ℕ} {M : Fin q → ℕ} (hq : 0 < q) (Δ : GridNet q M) :
    0 < minAffineWidth hq Δ := by
  rw [minAffineWidth_def, Finset.lt_inf'_iff]
  exact fun p _ => (Δ.part p.1).width_pos p.2

lemma minAffineWidth_le_width {q : ℕ} {M : Fin q → ℕ} (hq : 0 < q) (Δ : GridNet q M)
    (k : Fin q) (i : Fin (M k)) :
    minAffineWidth hq Δ ≤ (Δ.part k).width i := by
  rw [minAffineWidth_def]
  exact Finset.inf'_le (f := fun p : Σ l : Fin q, Fin (M l) => (Δ.part p.1).width p.2)
    (Finset.mem_univ ⟨k, i⟩)

lemma minAffineWidth_lt_one {q : ℕ} {M : Fin q → ℕ} (hq : 0 < q) (Δ : GridNet q M) :
    minAffineWidth hq Δ < 1 :=
  lt_of_le_of_lt (minAffineWidth_le_width hq Δ ⟨0, hq⟩ ⟨0, (Δ.part ⟨0, hq⟩).pos_M⟩)
    ((Δ.part ⟨0, hq⟩).width_lt_one _)

lemma minAffineWidth_le_abs_affineSlope {q : ℕ} {M : Fin q → ℕ} (hq : 0 < q) (Δ : GridNet q M)
    (k : Fin q) (i : Fin (M k)) :
    minAffineWidth hq Δ ≤ |affineSlope (Δ.part k) i| := by
  rw [abs_affineSlope]
  exact minAffineWidth_le_width hq Δ k i

/-- Iterated one-dimensional affine contraction map associated with a length-`m` word `w`. -/
def iterAffineMap {M : ℕ} (P : GridPartition M) : ∀ {m : ℕ}, (Fin m → Fin M) → ℝ → ℝ
  | 0, _, t => t
  | _ + 1, w, t => affineMap P (w 0) (iterAffineMap P (Fin.tail w) t)

@[simp] lemma iterAffineMap_zero {M : ℕ} (P : GridPartition M) (w : Fin 0 → Fin M) (t : ℝ) :
    iterAffineMap P w t = t := by
  rfl

@[simp] lemma iterAffineMap_succ {M : ℕ} (P : GridPartition M) {m : ℕ}
    (w : Fin (m + 1) → Fin M) (t : ℝ) :
    iterAffineMap P w t = affineMap P (w 0) (iterAffineMap P (Fin.tail w) t) := by
  rfl

private def iterMapBox {q : ℕ} {M : Fin q → ℕ} {Δ : GridNet q M} (U : ContractionNet Δ) :
    ∀ {m : ℕ}, (Fin m → MultiIdx M) → UnitCube q → UnitCube q
  | 0, _, x => x
  | _ + 1, w, x => U.mapBox (w 0) (iterMapBox U (Fin.tail w) x)

private lemma iterMapBox_zero {q : ℕ} {M : Fin q → ℕ} {Δ : GridNet q M} (U : ContractionNet Δ)
    (w : Fin 0 → MultiIdx M) (x : UnitCube q) :
    iterMapBox U w x = x := by
  rfl

private lemma iterMapBox_succ {q : ℕ} {M : Fin q → ℕ} {Δ : GridNet q M} (U : ContractionNet Δ)
    {m : ℕ} (w : Fin (m + 1) → MultiIdx M) (x : UnitCube q) :
    iterMapBox U w x = U.mapBox (w 0) (iterMapBox U (Fin.tail w) x) := by
  rfl

private lemma iterMapBox_affine_apply {q : ℕ} {M : Fin q → ℕ} (Δ : GridNet q M) :
    ∀ {m : ℕ} (w : Fin m → MultiIdx M) (x : UnitCube q) (k : Fin q),
      (iterMapBox (affineContractionNet Δ) w x).1 k =
        iterAffineMap (Δ.part k) (fun r => w r k) (x.1 k)
  | 0, _, _, _ => rfl
  | _ + 1, w, x, k => by
    rw [iterMapBox_succ, ContractionNet.mapBox_apply, affineContractionNet_coord,
      affineContractionMap_toFun_eq, iterAffineMap_succ]
    congr 1
    exact iterMapBox_affine_apply Δ (Fin.tail w) x k

private lemma dist_invBox_affine_le {q : ℕ} {M : Fin q → ℕ} (hq : 0 < q) (Δ : GridNet q M)
    (i : MultiIdx M) {x y : UnitCube q} (hx : x ∈ Δ.cellBox i) (hy : y ∈ Δ.cellBox i) :
    dist ((affineContractionNet Δ).invBox i x) ((affineContractionNet Δ).invBox i y) ≤
      (minAffineWidth hq Δ)⁻¹ * dist x y := by
  let a := minAffineWidth hq Δ
  have ha : 0 < a := minAffineWidth_pos hq Δ
  rw [UnitCube.dist_eq, UnitCube.dist_eq]
  have hsq : ∑ k : Fin q,
        (((affineContractionNet Δ).invBox i x).1 k -
          ((affineContractionNet Δ).invBox i y).1 k) ^ 2 ≤
      a⁻¹ ^ 2 * ∑ k : Fin q, (x.1 k - y.1 k) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [ContractionNet.invBox_apply_of_mem _ hx k, ContractionNet.invBox_apply_of_mem _ hy k,
      affineContractionNet_coord, affineContractionMap_invFun, affineContractionMap_invFun,
      show (x.1 k - affineIntercept (Δ.part k) (i k)) / affineSlope (Δ.part k) (i k) -
          (y.1 k - affineIntercept (Δ.part k) (i k)) / affineSlope (Δ.part k) (i k) =
        (x.1 k - y.1 k) / affineSlope (Δ.part k) (i k) by ring,
      div_pow, ← sq_abs (affineSlope (Δ.part k) (i k)), div_eq_mul_inv, mul_comm, ← inv_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg _))
        (inv_anti₀ ha (minAffineWidth_le_abs_affineSlope hq Δ k (i k))) 2)
      (sq_nonneg _)
  calc √(∑ k : Fin q,
        (((affineContractionNet Δ).invBox i x).1 k -
          ((affineContractionNet Δ).invBox i y).1 k) ^ 2)
      ≤ √(a⁻¹ ^ 2 * ∑ k : Fin q, (x.1 k - y.1 k) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = a⁻¹ * √(∑ k : Fin q, (x.1 k - y.1 k) ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr ha.le)]

private lemma affineMap_mem_Icc {M : ℕ} (P : GridPartition M) (i : Fin M)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    affineMap P i t ∈ Icc (0 : ℝ) 1 := by
  have hmem := (affineContractionMap P i).mapsTo ht
  rw [affineContractionMap_toFun_eq, GridPartition.mem_subinterval_iff] at hmem
  exact ⟨le_trans (P.node_mem_Icc _).1 hmem.1, le_trans hmem.2 (P.node_mem_Icc _).2⟩

private lemma affineMap_right_inv {M : ℕ} (P : GridPartition M) (i : Fin M)
    {t : ℝ} (ht : t ∈ P.subinterval i) :
    affineMap P i ((affineContractionMap P i).invFun t) = t := by
  rw [← affineContractionMap_toFun_eq]
  exact (affineContractionMap P i).right_inv t ht

private lemma affineContractionMap_invFun_dist {M : ℕ} (P : GridPartition M) (i : Fin M)
    (s t : ℝ) :
    |(affineContractionMap P i).invFun s - (affineContractionMap P i).invFun t| =
      |s - t| / P.width i := by
  rw [affineContractionMap_invFun, affineContractionMap_invFun,
    show (s - affineIntercept P i) / affineSlope P i -
        (t - affineIntercept P i) / affineSlope P i =
      (s - t) / affineSlope P i by ring,
    abs_div, abs_affineSlope]

private lemma affineMap_dist {M : ℕ} (P : GridPartition M) (i : Fin M) (s t : ℝ) :
    |affineMap P i s - affineMap P i t| = P.width i * |s - t| := by
  rw [affineMap_apply, affineMap_apply,
    show affineSlope P i * s + affineIntercept P i -
        (affineSlope P i * t + affineIntercept P i) = affineSlope P i * (s - t) by ring,
    abs_mul, abs_affineSlope]

private lemma iterAffineMap_cons_image {M : ℕ} (P : GridPartition M) {m : ℕ}
    (i : Fin M) (w : Fin m → Fin M) {t : ℝ} (ht : t ∈ iterAffineMap P w '' Icc (0 : ℝ) 1) :
    affineMap P i t ∈ iterAffineMap P (Fin.cons i w) '' Icc (0 : ℝ) 1 := by
  obtain ⟨u, hu, rfl⟩ := ht
  exact ⟨u, hu, by rw [iterAffineMap_succ, Fin.cons_zero, Fin.tail_cons]⟩

private lemma affineContractionMap_invFun_endpoint {M : ℕ} (P : GridPartition M) (i : Fin M)
    {u : ℝ} (hu : u = P.node i.castSucc ∨ u = P.node i.succ) :
    (affineContractionMap P i).invFun u = 0 ∨ (affineContractionMap P i).invFun u = 1 := by
  have h0 := (affineContractionMap P i).zero_eq
  have h1 := (affineContractionMap P i).one_eq
  have hl0 := (affineContractionMap P i).left_inv 0 ⟨le_rfl, zero_le_one⟩
  have hl1 := (affineContractionMap P i).left_inv 1 ⟨zero_le_one, le_rfl⟩
  by_cases he : Even i.val
  · rw [etaParity_zero_of_even he] at h0
    rw [etaParity_last_of_even P.pos_M he] at h1
    rcases hu with rfl | rfl
    · exact Or.inl (h0 ▸ hl0)
    · exact Or.inr (h1 ▸ hl1)
  · have hodd := Nat.not_even_iff_odd.mp he
    rw [etaParity_zero_of_odd hodd] at h0
    rw [etaParity_last_of_odd P.pos_M hodd] at h1
    rcases hu with rfl | rfl
    · exact Or.inr (h1 ▸ hl1)
    · exact Or.inl (h0 ▸ hl0)

private lemma exists_iterAffineMap_endpoint {M : ℕ} (P : GridPartition M) {a : ℝ}
    (ha₀ : 0 < a) (ha₁ : a ≤ 1) (ha_le : ∀ i : Fin M, a ≤ P.width i) :
    ∀ (m : ℕ) (e : ℝ), (e = 0 ∨ e = 1) → ∀ t ∈ Icc (0 : ℝ) 1, |t - e| ≤ a ^ m →
      ∃ w : Fin m → Fin M,
        e ∈ iterAffineMap P w '' Icc (0 : ℝ) 1 ∧ t ∈ iterAffineMap P w '' Icc (0 : ℝ) 1
  | 0, e, he, t, ht, _ => by
    have he_mem : e ∈ Icc (0 : ℝ) 1 := by
      rcases he with rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
    exact ⟨Fin.elim0, ⟨e, he_mem, rfl⟩, ⟨t, ht, rfl⟩⟩
  | m + 1, e, he, t, ht, hdist => by
    have hpow_le : a ^ (m + 1) ≤ a := by
      rw [pow_succ']
      exact mul_le_of_le_one_right ha₀.le (pow_le_one₀ ha₀.le ha₁)
    have hex_i : ∃ i : Fin M, (e = P.node i.castSucc ∨ e = P.node i.succ) ∧
        e ∈ P.subinterval i ∧ t ∈ P.subinterval i := by
      rcases he with rfl | rfl
      · let i0 : Fin M := ⟨0, P.pos_M⟩
        have hnode0 : P.node i0.castSucc = 0 := P.zero_eq
        have hw : P.width i0 = P.node i0.succ := by rw [GridPartition.width_def, hnode0, sub_zero]
        have htle : t ≤ P.node i0.succ := by
          rw [sub_zero, abs_of_nonneg ht.1] at hdist
          linarith [ha_le i0, hpow_le]
        exact ⟨i0, Or.inl hnode0.symm,
          (GridPartition.mem_subinterval_iff P i0).mpr ⟨hnode0.le, by linarith [P.width_pos i0]⟩,
          (GridPartition.mem_subinterval_iff P i0).mpr ⟨by linarith [ht.1], htle⟩⟩
      · let il : Fin M := ⟨M - 1, Nat.sub_lt P.pos_M Nat.one_pos⟩
        have hsucc : il.succ = ⟨M, Nat.lt_succ_self M⟩ := by
          ext; change M - 1 + 1 = M; have := P.pos_M; omega
        have hnode1 : P.node il.succ = 1 := by rw [hsucc]; exact P.last_eq
        have hw : P.width il = 1 - P.node il.castSucc := by rw [GridPartition.width_def, hnode1]
        have htge : P.node il.castSucc ≤ t := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)] at hdist
          linarith [ha_le il, hpow_le]
        exact ⟨il, Or.inr hnode1.symm,
          (GridPartition.mem_subinterval_iff P il).mpr ⟨by linarith [P.width_pos il], hnode1.ge⟩,
          (GridPartition.mem_subinterval_iff P il).mpr ⟨htge, by linarith [ht.2]⟩⟩
    obtain ⟨i, he_end, hei, hti⟩ := hex_i
    let e' := (affineContractionMap P i).invFun e
    let t' := (affineContractionMap P i).invFun t
    have he'_end : e' = 0 ∨ e' = 1 := affineContractionMap_invFun_endpoint P i he_end
    have hdist' : |t' - e'| ≤ a ^ m := by
      rw [affineContractionMap_invFun_dist]
      calc |t - e| / P.width i ≤ a ^ (m + 1) / a :=
            div_le_div₀ (pow_nonneg ha₀.le _) hdist ha₀ (ha_le i)
        _ = a ^ m := by rw [pow_succ', mul_div_cancel_left₀ _ ha₀.ne']
    obtain ⟨w, hew, htw⟩ := exists_iterAffineMap_endpoint P ha₀ ha₁ ha_le m e' he'_end t'
      ((affineContractionMap P i).inv_mapsTo hti) hdist'
    exact ⟨Fin.cons i w,
      affineMap_right_inv P i hei ▸ iterAffineMap_cons_image P i w hew,
      affineMap_right_inv P i hti ▸ iterAffineMap_cons_image P i w htw⟩

private lemma exists_iterAffineMap_node_and {M : ℕ} (P : GridPartition M) {a : ℝ}
    (ha₀ : 0 < a) (ha₁ : a ≤ 1) (ha_le : ∀ i : Fin M, a ≤ P.width i)
    (m : ℕ) (i : Fin M) {s u : ℝ} (hs : s ∈ P.subinterval i)
    (hu_end : u = P.node i.castSucc ∨ u = P.node i.succ) (hdist : |s - u| ≤ a ^ (m + 1)) :
    ∃ w : Fin (m + 1) → Fin M,
      s ∈ iterAffineMap P w '' Icc (0 : ℝ) 1 ∧ u ∈ iterAffineMap P w '' Icc (0 : ℝ) 1 := by
  have hu : u ∈ P.subinterval i := by
    rw [GridPartition.mem_subinterval_iff]
    rcases hu_end with rfl | rfl
    · exact ⟨le_rfl, (P.strictMono Fin.castSucc_lt_succ).le⟩
    · exact ⟨(P.strictMono Fin.castSucc_lt_succ).le, le_rfl⟩
  let s' := (affineContractionMap P i).invFun s
  let u' := (affineContractionMap P i).invFun u
  have hdist' : |s' - u'| ≤ a ^ m := by
    rw [affineContractionMap_invFun_dist]
    calc |s - u| / P.width i ≤ a ^ (m + 1) / a :=
          div_le_div₀ (pow_nonneg ha₀.le _) hdist ha₀ (ha_le i)
      _ = a ^ m := by rw [pow_succ', mul_div_cancel_left₀ _ ha₀.ne']
  obtain ⟨w, huw, hsw⟩ := exists_iterAffineMap_endpoint P ha₀ ha₁ ha_le m u'
    (affineContractionMap_invFun_endpoint P i hu_end) s'
    ((affineContractionMap P i).inv_mapsTo hs) hdist'
  exact ⟨Fin.cons i w,
    affineMap_right_inv P i hs ▸ iterAffineMap_cons_image P i w hsw,
    affineMap_right_inv P i hu ▸ iterAffineMap_cons_image P i w huw⟩

private lemma exists_midpoint_iterAffineMap {M : ℕ} (P : GridPartition M) {a : ℝ}
    (ha₀ : 0 < a) (ha₁ : a ≤ 1) (ha_le : ∀ i : Fin M, a ≤ P.width i) :
    ∀ m : ℕ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |s - t| ≤ a ^ m →
      ∃ u ∈ Icc (0 : ℝ) 1, |s - u| ≤ |s - t| ∧ |u - t| ≤ |s - t| ∧
        (∃ w₁ : Fin m → Fin M,
          s ∈ iterAffineMap P w₁ '' Icc (0 : ℝ) 1 ∧ u ∈ iterAffineMap P w₁ '' Icc (0 : ℝ) 1) ∧
        (∃ w₂ : Fin m → Fin M,
          u ∈ iterAffineMap P w₂ '' Icc (0 : ℝ) 1 ∧ t ∈ iterAffineMap P w₂ '' Icc (0 : ℝ) 1)
  | 0, s, hs, t, ht, _ =>
    ⟨s, hs, by simp, le_rfl,
      ⟨Fin.elim0, ⟨s, hs, rfl⟩, ⟨s, hs, rfl⟩⟩,
      ⟨Fin.elim0, ⟨s, hs, rfl⟩, ⟨t, ht, rfl⟩⟩⟩
  | m + 1, s, hs, t, ht, hdist => by
    suffices hle_case : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, x ≤ y → y - x ≤ a ^ (m + 1) →
        ∃ u ∈ Icc (0 : ℝ) 1, |x - u| ≤ |x - y| ∧ |u - y| ≤ |x - y| ∧
          (∃ w₁ : Fin (m + 1) → Fin M,
            x ∈ iterAffineMap P w₁ '' Icc (0 : ℝ) 1 ∧ u ∈ iterAffineMap P w₁ '' Icc (0 : ℝ) 1) ∧
          (∃ w₂ : Fin (m + 1) → Fin M,
            u ∈ iterAffineMap P w₂ '' Icc (0 : ℝ) 1 ∧ y ∈ iterAffineMap P w₂ '' Icc (0 : ℝ) 1) by
      rcases le_total s t with hst | hts
      · exact hle_case s hs t ht hst
          (by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)] at hdist)
      · obtain ⟨u, hu, h1, h2, ⟨w1, htw1, huw1⟩, ⟨w2, huw2, hsw2⟩⟩ :=
          hle_case t ht s hs hts (by rwa [abs_of_nonneg (sub_nonneg.mpr hts)] at hdist)
        exact ⟨u, hu, by rwa [abs_sub_comm s u, abs_sub_comm s t],
          by rwa [abs_sub_comm u t, abs_sub_comm s t], ⟨w2, hsw2, huw2⟩, ⟨w1, huw1, htw1⟩⟩
    intro x hx y hy hxy hyx
    by_cases hsame : ∃ i : Fin M, x ∈ P.subinterval i ∧ y ∈ P.subinterval i
    · obtain ⟨i, hxi, hyi⟩ := hsame
      let x' := (affineContractionMap P i).invFun x
      let y' := (affineContractionMap P i).invFun y
      have hdist' : |x' - y'| ≤ a ^ m := by
        rw [affineContractionMap_invFun_dist, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
        calc (y - x) / P.width i ≤ a ^ (m + 1) / a :=
              div_le_div₀ (pow_nonneg ha₀.le _) hyx ha₀ (ha_le i)
          _ = a ^ m := by rw [pow_succ', mul_div_cancel_left₀ _ ha₀.ne']
      obtain ⟨u', hu', h1', h2', ⟨w₁, hxw1, huw1⟩, ⟨w₂, huw2, hyw2⟩⟩ :=
        exists_midpoint_iterAffineMap P ha₀ ha₁ ha_le m x'
          ((affineContractionMap P i).inv_mapsTo hxi) y'
          ((affineContractionMap P i).inv_mapsTo hyi) hdist'
      have hrx := affineMap_right_inv P i hxi
      have hry := affineMap_right_inv P i hyi
      refine ⟨affineMap P i u', affineMap_mem_Icc P i hu', ?_, ?_,
        ⟨Fin.cons i w₁, hrx ▸ iterAffineMap_cons_image P i w₁ hxw1,
          iterAffineMap_cons_image P i w₁ huw1⟩,
        ⟨Fin.cons i w₂, iterAffineMap_cons_image P i w₂ huw2,
          hry ▸ iterAffineMap_cons_image P i w₂ hyw2⟩⟩
      · rw [← hrx, affineMap_dist, ← hry, affineMap_dist]
        exact mul_le_mul_of_nonneg_left h1' (P.width_pos i).le
      · rw [← hry, affineMap_dist, ← hrx, affineMap_dist]
        exact mul_le_mul_of_nonneg_left h2' (P.width_pos i).le
    · obtain ⟨i₁, hxi₁⟩ := P.exists_subinterval_mem hx
      have hy_not : y ∉ P.subinterval i₁ := fun hyi => hsame ⟨i₁, hxi₁, hyi⟩
      rw [GridPartition.mem_subinterval_iff] at hxi₁ hy_not
      have hnode_lt : P.node i₁.succ < y := by
        by_contra hle; exact hy_not ⟨le_trans hxi₁.1 hxy, le_of_not_gt hle⟩
      have hi₁_lt : i₁.val + 1 < M :=
        P.strictMono.lt_iff_lt.mp (lt_of_lt_of_le hnode_lt (P.last_eq.symm ▸ hy.2))
      let j : Fin M := ⟨i₁.val + 1, hi₁_lt⟩
      let u := P.node i₁.succ
      have hj_cast : j.castSucc = i₁.succ := Fin.ext rfl
      have hpow_le : a ^ (m + 1) ≤ a := by
        rw [pow_succ']; exact mul_le_of_le_one_right ha₀.le (pow_le_one₀ ha₀.le ha₁)
      have hyj : y ∈ P.subinterval j := by
        rw [GridPartition.mem_subinterval_iff, hj_cast]
        have hw : P.width j = P.node j.succ - u := by rw [GridPartition.width_def, hj_cast]
        exact ⟨hnode_lt.le, by linarith [ha_le j, hpow_le, hyx, hxi₁.2]⟩
      have hxu : |x - u| ≤ |x - y| := by
        rw [abs_sub_comm x u, abs_of_nonneg (sub_nonneg.mpr hxi₁.2),
          abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]; linarith
      have huy : |u - y| ≤ |x - y| := by
        rw [abs_sub_comm u y, abs_of_nonneg (sub_nonneg.mpr hnode_lt.le),
          abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]; linarith [hxi₁.2]
      have hxy_pow : |x - y| ≤ a ^ (m + 1) := by
        rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
      obtain ⟨w₁, hxw1, huw1⟩ := exists_iterAffineMap_node_and P ha₀ ha₁ ha_le m i₁
        ((GridPartition.mem_subinterval_iff P i₁).mpr hxi₁) (Or.inr rfl) (le_trans hxu hxy_pow)
      obtain ⟨w₂, hyw2, huw2⟩ := exists_iterAffineMap_node_and P ha₀ ha₁ ha_le m j hyj
        (Or.inl (by rw [hj_cast])) (by rw [abs_sub_comm]; exact le_trans huy hxy_pow)
      exact ⟨u, P.node_mem_Icc i₁.succ, hxu, huy, ⟨w₁, hxw1, huw1⟩, ⟨w₂, huw2, hyw2⟩⟩

private lemma exists_iterAffineMap_mem {M : ℕ} (P : GridPartition M) (m : ℕ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ w : Fin m → Fin M, t ∈ iterAffineMap P w '' Icc (0 : ℝ) 1 := by
  induction m generalizing t with
  | zero => exact ⟨Fin.elim0, t, ht, rfl⟩
  | succ m ih =>
    obtain ⟨i, hi⟩ := P.exists_subinterval_mem ht
    obtain ⟨w, hw⟩ := ih ((affineContractionMap P i).inv_mapsTo hi)
    exact ⟨Fin.cons i w, affineMap_right_inv P i hi ▸ iterAffineMap_cons_image P i w hw⟩

private lemma alphaFractal_oneStep_bound {q : ℕ} {M : Fin q → ℕ} {Δ : GridNet q M}
    (hq : 0 < q) (A : AlphaFractalData (affineContractionNet Δ))
    {σ Kf Kα Ks : ℝ≥0}
    (hf : HolderWith Kf σ (A.f : UnitCube q → ℝ))
    (hα : HolderWith Kα σ (A.alpha : UnitCube q → ℝ))
    (hs : HolderWith Ks σ (A.s : UnitCube q → ℝ))
    (i : MultiIdx M) {x y : UnitCube q} (hx : x ∈ Δ.cellBox i) (hy : y ∈ Δ.cellBox i) :
    |A.alphaFractal x - A.alphaFractal y| ≤
      ((Kf : ℝ) + (Kα : ℝ) * (‖A.alphaFractal‖ + ‖A.s‖) +
          ‖A.alpha‖ / (minAffineWidth hq Δ) ^ (σ : ℝ) * (Ks : ℝ)) * (dist x y) ^ (σ : ℝ) +
        ‖A.alpha‖ *
          |A.alphaFractal ((affineContractionNet Δ).invBox i x) -
            A.alphaFractal ((affineContractionNet Δ).invBox i y)| := by
  let U := affineContractionNet Δ
  let a := minAffineWidth hq Δ
  have ha : 0 < a := minAffineWidth_pos hq Δ
  have hsplit : A.alphaFractal x - A.alphaFractal y =
      (A.f x - A.f y) +
      (A.alpha x - A.alpha y) * (A.alphaFractal (U.invBox i x) - A.s (U.invBox i x)) +
      A.alpha y * (A.alphaFractal (U.invBox i x) - A.alphaFractal (U.invBox i y)) +
      A.alpha y * (A.s (U.invBox i y) - A.s (U.invBox i x)) := by
    rw [A.alphaFractal_selfRef i hx, A.alphaFractal_selfRef i hy]; ring
  have htri : |A.alphaFractal x - A.alphaFractal y| ≤
      |A.f x - A.f y| +
      |A.alpha x - A.alpha y| * |A.alphaFractal (U.invBox i x) - A.s (U.invBox i x)| +
      |A.alpha y| * |A.alphaFractal (U.invBox i x) - A.alphaFractal (U.invBox i y)| +
      |A.alpha y| * |A.s (U.invBox i y) - A.s (U.invBox i x)| := by
    rw [hsplit]
    refine le_trans (abs_add_le _ _)
      (le_trans (add_le_add (abs_add_le _ _) le_rfl) ?_)
    refine le_trans (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) ?_
    simp only [abs_mul, le_refl]
  have hfb : |A.f x - A.f y| ≤ (Kf : ℝ) * (dist x y) ^ (σ : ℝ) := by
    simpa only [Real.dist_eq] using hf.dist_le x y
  have hαb : |A.alpha x - A.alpha y| ≤ (Kα : ℝ) * (dist x y) ^ (σ : ℝ) := by
    simpa only [Real.dist_eq] using hα.dist_le x y
  have hfs_norm : |A.alphaFractal (U.invBox i x) - A.s (U.invBox i x)| ≤
      ‖A.alphaFractal‖ + ‖A.s‖ :=
    le_trans (abs_sub _ _)
      (add_le_add (ContinuousMap.norm_coe_le_norm A.alphaFractal _)
        (ContinuousMap.norm_coe_le_norm A.s _))
  have hαy : |A.alpha y| ≤ ‖A.alpha‖ := ContinuousMap.norm_coe_le_norm A.alpha y
  have hsb : |A.s (U.invBox i y) - A.s (U.invBox i x)| ≤
      (Ks : ℝ) * (a⁻¹ * dist x y) ^ (σ : ℝ) := by
    have h1s : |A.s (U.invBox i y) - A.s (U.invBox i x)| ≤
        (Ks : ℝ) * (dist (U.invBox i y) (U.invBox i x)) ^ (σ : ℝ) := by
      simpa only [Real.dist_eq] using hs.dist_le (U.invBox i y) (U.invBox i x)
    refine le_trans h1s (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg ?_ σ.coe_nonneg) Ks.coe_nonneg)
    rw [dist_comm (U.invBox i y)]
    exact dist_invBox_affine_le hq Δ i hx hy
  have hterm2 : |A.alpha x - A.alpha y| * |A.alphaFractal (U.invBox i x) - A.s (U.invBox i x)| ≤
      (Kα : ℝ) * (‖A.alphaFractal‖ + ‖A.s‖) * (dist x y) ^ (σ : ℝ) := by
    have := mul_le_mul hαb hfs_norm (abs_nonneg _)
      (mul_nonneg Kα.coe_nonneg (Real.rpow_nonneg dist_nonneg _))
    linarith
  have hterm3 : |A.alpha y| * |A.alphaFractal (U.invBox i x) - A.alphaFractal (U.invBox i y)| ≤
      ‖A.alpha‖ * |A.alphaFractal (U.invBox i x) - A.alphaFractal (U.invBox i y)| :=
    mul_le_mul_of_nonneg_right hαy (abs_nonneg _)
  have hterm4 : |A.alpha y| * |A.s (U.invBox i y) - A.s (U.invBox i x)| ≤
      (‖A.alpha‖ / a ^ (σ : ℝ) * (Ks : ℝ)) * (dist x y) ^ (σ : ℝ) := by
    calc |A.alpha y| * |A.s (U.invBox i y) - A.s (U.invBox i x)|
        ≤ ‖A.alpha‖ * ((Ks : ℝ) * (a⁻¹ * dist x y) ^ (σ : ℝ)) :=
          mul_le_mul hαy hsb (abs_nonneg _) (norm_nonneg _)
      _ = (‖A.alpha‖ / a ^ (σ : ℝ) * (Ks : ℝ)) * (dist x y) ^ (σ : ℝ) := by
          rw [Real.mul_rpow (inv_nonneg.mpr ha.le) dist_nonneg, Real.inv_rpow ha.le,
            div_eq_mul_inv]; ring
  linarith

private lemma alphaFractal_level_bound {q : ℕ} {M : Fin q → ℕ} {Δ : GridNet q M}
    (hq : 0 < q) (A : AlphaFractalData (affineContractionNet Δ))
    {σ Kf Kα Ks : ℝ≥0}
    (hf : HolderWith Kf σ (A.f : UnitCube q → ℝ))
    (hα : HolderWith Kα σ (A.alpha : UnitCube q → ℝ))
    (hs : HolderWith Ks σ (A.s : UnitCube q → ℝ))
    (hθ : ‖A.alpha‖ / (minAffineWidth hq Δ) ^ (σ : ℝ) < 1) :
    let θ := ‖A.alpha‖ / (minAffineWidth hq Δ) ^ (σ : ℝ)
    let L₀ := (Kf : ℝ) + (Kα : ℝ) * (‖A.alphaFractal‖ + ‖A.s‖) + θ * (Ks : ℝ)
    ∀ (m : ℕ) (w : Fin m → MultiIdx M) (u v : UnitCube q),
      let x := iterMapBox (affineContractionNet Δ) w u
      let y := iterMapBox (affineContractionNet Δ) w v
      |A.alphaFractal x - A.alphaFractal y| ≤
        (L₀ / (1 - θ)) * (dist x y) ^ (σ : ℝ) + 2 * ‖A.alphaFractal‖ * ‖A.alpha‖ ^ m := by
  intro θ L₀ m
  have ha : 0 < minAffineWidth hq Δ := minAffineWidth_pos hq Δ
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ
  have hθ_nonneg : 0 ≤ θ := div_nonneg (norm_nonneg _) (Real.rpow_nonneg ha.le _)
  have hL₀_nonneg : 0 ≤ L₀ := by
    have : 0 ≤ ‖A.alphaFractal‖ + ‖A.s‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    positivity
  induction m with
  | zero =>
    intro w u v
    simp only [iterMapBox_zero, pow_zero, mul_one]
    have hdiff : |A.alphaFractal u - A.alphaFractal v| ≤ 2 * ‖A.alphaFractal‖ := by
      have hu : |A.alphaFractal u| ≤ ‖A.alphaFractal‖ :=
        ContinuousMap.norm_coe_le_norm A.alphaFractal u
      have hv : |A.alphaFractal v| ≤ ‖A.alphaFractal‖ :=
        ContinuousMap.norm_coe_le_norm A.alphaFractal v
      linarith [abs_sub (A.alphaFractal u) (A.alphaFractal v)]
    have hnonneg : 0 ≤ (L₀ / (1 - θ)) * (dist u v) ^ (σ : ℝ) :=
      mul_nonneg (div_nonneg hL₀_nonneg h1θ.le) (Real.rpow_nonneg dist_nonneg _)
    linarith
  | succ m ih =>
    intro w u v
    let U := affineContractionNet Δ
    let i := w 0
    let x' := iterMapBox U (Fin.tail w) u
    let y' := iterMapBox U (Fin.tail w) v
    let x := U.mapBox i x'
    let y := U.mapBox i y'
    have hx : x ∈ Δ.cellBox i := U.mapBox_mem_cellBox i x'
    have hy : y ∈ Δ.cellBox i := U.mapBox_mem_cellBox i y'
    have hinv_x : U.invBox i x = x' := U.invBox_mapBox i x'
    have hinv_y : U.invBox i y = y' := U.invBox_mapBox i y'
    have hstep := alphaFractal_oneStep_bound hq A hf hα hs i hx hy
    rw [hinv_x, hinv_y] at hstep
    have hrpow' : (dist x' y') ^ (σ : ℝ) ≤
        ((minAffineWidth hq Δ) ^ (σ : ℝ))⁻¹ * (dist x y) ^ (σ : ℝ) := by
      calc (dist x' y') ^ (σ : ℝ)
          ≤ ((minAffineWidth hq Δ)⁻¹ * dist x y) ^ (σ : ℝ) :=
            Real.rpow_le_rpow dist_nonneg
              (by rw [← hinv_x, ← hinv_y]; exact dist_invBox_affine_le hq Δ i hx hy) σ.coe_nonneg
        _ = ((minAffineWidth hq Δ) ^ (σ : ℝ))⁻¹ * (dist x y) ^ (σ : ℝ) := by
            rw [Real.mul_rpow (inv_nonneg.mpr ha.le) dist_nonneg, Real.inv_rpow ha.le]
    have hcomb : ‖A.alpha‖ * |A.alphaFractal x' - A.alphaFractal y'| ≤
        (θ * (L₀ / (1 - θ))) * (dist x y) ^ (σ : ℝ) +
          2 * ‖A.alphaFractal‖ * ‖A.alpha‖ ^ (m + 1) := by
      calc ‖A.alpha‖ * |A.alphaFractal x' - A.alphaFractal y'|
          ≤ ‖A.alpha‖ * ((L₀ / (1 - θ)) * (dist x' y') ^ (σ : ℝ) +
              2 * ‖A.alphaFractal‖ * ‖A.alpha‖ ^ m) :=
            mul_le_mul_of_nonneg_left (ih (Fin.tail w) u v) (norm_nonneg _)
        _ ≤ ‖A.alpha‖ * ((L₀ / (1 - θ)) *
              (((minAffineWidth hq Δ) ^ (σ : ℝ))⁻¹ * (dist x y) ^ (σ : ℝ)) +
              2 * ‖A.alphaFractal‖ * ‖A.alpha‖ ^ m) := by gcongr
        _ = (θ * (L₀ / (1 - θ))) * (dist x y) ^ (σ : ℝ) +
              2 * ‖A.alphaFractal‖ * ‖A.alpha‖ ^ (m + 1) := by
            simp only [θ, div_eq_mul_inv, pow_succ]; ring
    have halg : L₀ + θ * (L₀ / (1 - θ)) = L₀ / (1 - θ) := by
      have hne : 1 - θ ≠ 0 := h1θ.ne'
      field_simp [hne]; ring
    change |A.alphaFractal x - A.alphaFractal y| ≤
      (L₀ / (1 - θ)) * (dist x y) ^ (σ : ℝ) + 2 * ‖A.alphaFractal‖ * ‖A.alpha‖ ^ (m + 1)
    linarith [hstep, hcomb,
      show L₀ * (dist x y) ^ (σ : ℝ) + (θ * (L₀ / (1 - θ))) * (dist x y) ^ (σ : ℝ) =
        (L₀ / (1 - θ)) * (dist x y) ^ (σ : ℝ) by rw [← add_mul, halg]]

private lemma exists_common_iterMapBox_of_coord_eq {q : ℕ} {M : Fin q → ℕ} (Δ : GridNet q M)
    {m : ℕ} {x y : UnitCube q} (k : Fin q) (hother : ∀ l : Fin q, l ≠ k → x.1 l = y.1 l)
    {wk : Fin m → Fin (M k)}
    (hxk : x.1 k ∈ iterAffineMap (Δ.part k) wk '' Icc (0 : ℝ) 1)
    (hyk : y.1 k ∈ iterAffineMap (Δ.part k) wk '' Icc (0 : ℝ) 1) :
    ∃ (w : Fin m → MultiIdx M) (u v : UnitCube q),
      iterMapBox (affineContractionNet Δ) w u = x ∧
      iterMapBox (affineContractionNet Δ) w v = y := by
  have hall : ∀ l : Fin q, ∃ wl : Fin m → Fin (M l),
      x.1 l ∈ iterAffineMap (Δ.part l) wl '' Icc (0 : ℝ) 1 ∧
      y.1 l ∈ iterAffineMap (Δ.part l) wl '' Icc (0 : ℝ) 1 := by
    intro l
    by_cases hlk : l = k
    · subst hlk; exact ⟨wk, hxk, hyk⟩
    · obtain ⟨wl, hwl⟩ := exists_iterAffineMap_mem (Δ.part l) m (x.2 l)
      exact ⟨wl, hwl, hother l hlk ▸ hwl⟩
  choose wl hxl hyl using hall
  choose u₀ hu₀ hxu using hxl
  choose v₀ hv₀ hyv using hyl
  refine ⟨fun r l => wl l r, UnitCube.ofFn u₀ hu₀, UnitCube.ofFn v₀ hv₀, ?_, ?_⟩
  · ext l; rw [iterMapBox_affine_apply, UnitCube.ofFn_apply]; exact hxu l
  · ext l; rw [iterMapBox_affine_apply, UnitCube.ofFn_apply]; exact hyv l

private lemma dist_eq_abs_of_coord_eq {q : ℕ} {x y : UnitCube q} (k : Fin q)
    (hother : ∀ l : Fin q, l ≠ k → x.1 l = y.1 l) :
    dist x y = |x.1 k - y.1 k| := by
  rw [UnitCube.dist_eq, Finset.sum_eq_single k]
  · exact Real.sqrt_sq_eq_abs _
  · intro l _ hlk; rw [hother l hlk, sub_self, zero_pow two_ne_zero]
  · exact fun h => absurd (Finset.mem_univ k) h

/-! ### Hölder Regularity and Dimension Bounds for `α`-Fractal Functions -/

/-- If `f`, `α`, and `s` are `σ`-Hölder continuous on `I^q` (`q > 0`) and
`‖α‖_∞ / a ^ σ < 1` where `a` is the minimum affine contraction width of `Δ`, then the
multivariate `α`-fractal function `A.alphaFractal` is `σ`-Hölder continuous. -/
theorem alphaFractal_memHolder_of_norm_lt {q : ℕ} {M : Fin q → ℕ} {Δ : GridNet q M}
    (hq : 0 < q) (A : AlphaFractalData (affineContractionNet Δ)) {σ : ℝ≥0}
    (hf : MemHolder σ (A.f : UnitCube q → ℝ))
    (hα : MemHolder σ (A.alpha : UnitCube q → ℝ))
    (hs : MemHolder σ (A.s : UnitCube q → ℝ))
    (hθ : ‖A.alpha‖ / (minAffineWidth hq Δ) ^ (σ : ℝ) < 1) :
    MemHolder σ (A.alphaFractal : UnitCube q → ℝ) := by
  let a := minAffineWidth hq Δ
  have ha₀ : 0 < a := minAffineWidth_pos hq Δ
  have ha₁ : a < 1 := minAffineWidth_lt_one hq Δ
  have hfa := memHolder_iff_holderWith.mp hf
  have hαa := memHolder_iff_holderWith.mp hα
  have hsa := memHolder_iff_holderWith.mp hs
  let θ := ‖A.alpha‖ / a ^ (σ : ℝ)
  let L₀ := (nnHolderNorm σ (A.f : UnitCube q → ℝ) : ℝ) +
    (nnHolderNorm σ (A.alpha : UnitCube q → ℝ) : ℝ) * (‖A.alphaFractal‖ + ‖A.s‖) +
    θ * (nnHolderNorm σ (A.s : UnitCube q → ℝ) : ℝ)
  let C : ℝ := max (2 * ‖A.alphaFractal‖)
    ((2 * (q : ℝ)) * (L₀ / (1 - θ) + 2 * ‖A.alphaFractal‖ * a ^ (-(σ : ℝ))))
  have hC_nonneg : 0 ≤ C := le_trans (mul_nonneg zero_le_two (norm_nonneg _)) (le_max_left _ _)
  let K : ℝ≥0 := Real.toNNReal C
  have hK : (K : ℝ) = C := Real.coe_toNNReal C hC_nonneg
  suffices hhold : HolderWith K σ (A.alphaFractal : UnitCube q → ℝ) from hhold.memHolder
  refine holderWith_of_dist_le fun x y => ?_
  rw [Real.dist_eq, hK]
  by_cases hxy : dist x y = 0
  · obtain rfl : x = y := dist_eq_zero.mp hxy
    rw [sub_self, abs_zero]
    exact mul_nonneg hC_nonneg (Real.rpow_nonneg dist_nonneg _)
  have hdist_pos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hxy)
  by_cases hge1 : 1 ≤ dist x y
  · have hdiff : |A.alphaFractal x - A.alphaFractal y| ≤ 2 * ‖A.alphaFractal‖ := by
      have hx : |A.alphaFractal x| ≤ ‖A.alphaFractal‖ :=
        ContinuousMap.norm_coe_le_norm A.alphaFractal x
      have hy : |A.alphaFractal y| ≤ ‖A.alphaFractal‖ :=
        ContinuousMap.norm_coe_le_norm A.alphaFractal y
      linarith [abs_sub (A.alphaFractal x) (A.alphaFractal y)]
    calc |A.alphaFractal x - A.alphaFractal y|
        ≤ C := le_trans hdiff (le_max_left _ _)
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * (dist x y) ^ (σ : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.one_le_rpow hge1 σ.coe_nonneg) hC_nonneg
  · have hdist_lt1 : dist x y < 1 := lt_of_not_ge hge1
    have hex_n : ∃ n : ℕ, a ^ n < dist x y :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one ha₀.le ha₁).eventually
        (gt_mem_nhds hdist_pos)).exists
    classical
    let n : ℕ := Nat.find hex_n
    have hn_lt : a ^ n < dist x y := Nat.find_spec hex_n
    have hn_pos : 0 < n := by
      by_contra h0
      have h0' : n = 0 := Nat.eq_zero_of_not_pos h0
      rw [h0', pow_zero] at hn_lt; linarith
    let m : ℕ := n - 1
    have hm_ge : dist x y ≤ a ^ m := by
      by_contra hlt; push Not at hlt
      exact Nat.find_min hex_n (by omega : m < n) hlt
    have hm_le : a ^ (m + 1) ≤ dist x y := by rw [Nat.sub_add_cancel hn_pos]; exact hn_lt.le
    let z : Fin (q + 1) → UnitCube q := fun j =>
      UnitCube.ofFn (fun l => if l.val < j.val then y.1 l else x.1 l) fun l => by
        split_ifs
        · exact y.2 l
        · exact x.2 l
    have htele : A.alphaFractal x - A.alphaFractal y =
        ∑ k : Fin q, (A.alphaFractal (z k.castSucc) - A.alphaFractal (z k.succ)) := by
      have hz0 : z 0 = x := by ext l; simp [z]
      have hzq : z ⟨q, Nat.lt_succ_self q⟩ = y := by ext l; simp [z]
      let g : ℕ → ℝ := fun j => if hj : j < q + 1 then A.alphaFractal (z ⟨j, hj⟩) else 0
      have hr := Finset.sum_range_sub' g q
      have hg0 : g 0 = A.alphaFractal x := by simp [g, hz0]
      have hgq : g q = A.alphaFractal y := by simp [g, hzq]
      rw [hg0, hgq] at hr
      rw [← hr, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [g]
      rfl
    have hL₀_nonneg : 0 ≤ L₀ / (1 - θ) := by
      have : 0 < 1 - θ := sub_pos.mpr hθ
      have : 0 ≤ θ := div_nonneg (norm_nonneg _) (Real.rpow_nonneg ha₀.le _)
      have : 0 ≤ ‖A.alphaFractal‖ + ‖A.s‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
      positivity
    have hstep_k : ∀ k : Fin q,
        |A.alphaFractal (z k.castSucc) - A.alphaFractal (z k.succ)| ≤
          2 * ((L₀ / (1 - θ)) * (dist x y) ^ (σ : ℝ) +
            2 * ‖A.alphaFractal‖ * ‖A.alpha‖ ^ m) := by
      intro k
      obtain ⟨uk, huk_mem, hxuk, huky, ⟨wk1, hxk1, huk1⟩, ⟨wk2, huk2, hyk2⟩⟩ :=
        exists_midpoint_iterAffineMap (Δ.part k) ha₀ ha₁.le
          (fun i => minAffineWidth_le_width hq Δ k i) m (x.1 k) (x.2 k) (y.1 k) (y.2 k)
          (le_trans (UnitCube.abs_sub_le_dist x y k) hm_ge)
      let mid : UnitCube q :=
        UnitCube.ofFn (fun l => if l = k then uk else (z k.castSucc).1 l) fun l => by
          split_ifs
          · exact huk_mem
          · exact (z k.castSucc).2 l
      have hother1 : ∀ l : Fin q, l ≠ k → (z k.castSucc).1 l = mid.1 l := fun l hlk => by
        simp [mid, hlk]
      have hother2 : ∀ l : Fin q, l ≠ k → mid.1 l = (z k.succ).1 l := fun l hlk => by
        simp only [mid, UnitCube.ofFn_apply, ite_eq_right_iff.mpr (fun h => absurd h hlk), z,
          Fin.val_castSucc, Fin.val_succ]
        have hne : l.val ≠ k.val := fun h => hlk (Fin.ext h)
        have hiff : l.val < k.val ↔ l.val < k.val + 1 := by omega
        simp [hiff]
      have hzk_eq : (z k.castSucc).1 k = x.1 k := by simp [z]
      have hzk1_eq : (z k.succ).1 k = y.1 k := by simp [z]
      have hmid_eq : mid.1 k = uk := by simp [mid]
      obtain ⟨w1, u1, v1, hu1, hv1⟩ := exists_common_iterMapBox_of_coord_eq Δ k hother1
        (hzk_eq.symm ▸ hxk1) (hmid_eq.symm ▸ huk1)
      obtain ⟨w2, u2, v2, hu2, hv2⟩ := exists_common_iterMapBox_of_coord_eq Δ k hother2
        (hmid_eq.symm ▸ huk2) (hzk1_eq.symm ▸ hyk2)
      have hb1 := alphaFractal_level_bound hq A hfa hαa hsa hθ m w1 u1 v1
      have hb2 := alphaFractal_level_bound hq A hfa hαa hsa hθ m w2 u2 v2
      rw [hu1, hv1] at hb1; rw [hu2, hv2] at hb2
      have hdist1 : dist (z k.castSucc) mid ≤ dist x y := by
        rw [dist_eq_abs_of_coord_eq k hother1, hzk_eq, hmid_eq]
        exact le_trans hxuk (UnitCube.abs_sub_le_dist x y k)
      have hdist2 : dist mid (z k.succ) ≤ dist x y := by
        rw [dist_eq_abs_of_coord_eq k hother2, hmid_eq, hzk1_eq]
        exact le_trans huky (UnitCube.abs_sub_le_dist x y k)
      have hb1' : |A.alphaFractal (z k.castSucc) - A.alphaFractal mid| ≤
          (L₀ / (1 - θ)) * (dist x y) ^ (σ : ℝ) + 2 * ‖A.alphaFractal‖ * ‖A.alpha‖ ^ m :=
        le_trans hb1 (add_le_add
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdist1 σ.coe_nonneg)
            hL₀_nonneg) le_rfl)
      have hb2' : |A.alphaFractal mid - A.alphaFractal (z k.succ)| ≤
          (L₀ / (1 - θ)) * (dist x y) ^ (σ : ℝ) + 2 * ‖A.alphaFractal‖ * ‖A.alpha‖ ^ m :=
        le_trans hb2 (add_le_add
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdist2 σ.coe_nonneg)
            hL₀_nonneg) le_rfl)
      have htri : |A.alphaFractal (z k.castSucc) - A.alphaFractal (z k.succ)| ≤
          |A.alphaFractal (z k.castSucc) - A.alphaFractal mid| +
            |A.alphaFractal mid - A.alphaFractal (z k.succ)| := by
        rw [show A.alphaFractal (z k.castSucc) - A.alphaFractal (z k.succ) =
          (A.alphaFractal (z k.castSucc) - A.alphaFractal mid) +
            (A.alphaFractal mid - A.alphaFractal (z k.succ)) by ring]
        exact abs_add_le _ _
      linarith
    have hsum_le : |A.alphaFractal x - A.alphaFractal y| ≤
        (2 * (q : ℝ)) * ((L₀ / (1 - θ)) * (dist x y) ^ (σ : ℝ) +
          2 * ‖A.alphaFractal‖ * ‖A.alpha‖ ^ m) := by
      rw [htele]
      calc |∑ k : Fin q, (A.alphaFractal (z k.castSucc) - A.alphaFractal (z k.succ))|
          ≤ ∑ k : Fin q, |A.alphaFractal (z k.castSucc) - A.alphaFractal (z k.succ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin q,
              (2 * ((L₀ / (1 - θ)) * (dist x y) ^ (σ : ℝ) +
                2 * ‖A.alphaFractal‖ * ‖A.alpha‖ ^ m)) :=
            Finset.sum_le_sum fun k _ => hstep_k k
        _ = (2 * (q : ℝ)) * ((L₀ / (1 - θ)) * (dist x y) ^ (σ : ℝ) +
              2 * ‖A.alphaFractal‖ * ‖A.alpha‖ ^ m) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hαm_le : ‖A.alpha‖ ^ m ≤ a ^ (-(σ : ℝ)) * (dist x y) ^ (σ : ℝ) := by
      have hα_le : ‖A.alpha‖ ≤ a ^ (σ : ℝ) :=
        ((div_lt_one (Real.rpow_pos_of_pos ha₀ _)).mp hθ).le
      calc ‖A.alpha‖ ^ m
          ≤ (a ^ (σ : ℝ)) ^ m := pow_le_pow_left₀ (norm_nonneg _) hα_le m
        _ = (a ^ m) ^ (σ : ℝ) := by
            rw [← Real.rpow_natCast (a ^ (σ : ℝ)) m, ← Real.rpow_mul ha₀.le, mul_comm,
              Real.rpow_mul ha₀.le, Real.rpow_natCast]
        _ = a ^ (-(σ : ℝ)) * (a ^ (m + 1)) ^ (σ : ℝ) := by
            rw [pow_succ', Real.mul_rpow ha₀.le (pow_nonneg ha₀.le m), ← mul_assoc,
              ← Real.rpow_add ha₀, neg_add_cancel, Real.rpow_zero, one_mul]
        _ ≤ a ^ (-(σ : ℝ)) * (dist x y) ^ (σ : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (pow_nonneg ha₀.le _) hm_le σ.coe_nonneg)
              (Real.rpow_nonneg ha₀.le _)
    calc |A.alphaFractal x - A.alphaFractal y|
        ≤ (2 * (q : ℝ)) * ((L₀ / (1 - θ)) * (dist x y) ^ (σ : ℝ) +
            2 * ‖A.alphaFractal‖ * (a ^ (-(σ : ℝ)) * (dist x y) ^ (σ : ℝ))) := by
          refine le_trans hsum_le (mul_le_mul_of_nonneg_left ?_ (by positivity)); gcongr
      _ = ((2 * (q : ℝ)) * (L₀ / (1 - θ) + 2 * ‖A.alphaFractal‖ * a ^ (-(σ : ℝ)))) *
            (dist x y) ^ (σ : ℝ) := by ring
      _ ≤ C * (dist x y) ^ (σ : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)

/-- Hölder regularity and Hausdorff/box dimension chain for a multivariate `α`-fractal function
whose germ, scaling, and base functions lie in `TauCeti.HolderSpace σ (UnitCube q) ℝ` with
`max (‖α‖_∞ / a^σ) ‖α‖ < 1`. -/
theorem theorem_4_9_holder_and_dim {q : ℕ} {M : Fin q → ℕ} {Δ : GridNet q M}
    (hq : 0 < q) (A : AlphaFractalData (affineContractionNet Δ))
    {σ : ℝ≥0} (hσ₀ : (0 : ℝ≥0) < σ) (hσ₁ : σ ≤ 1)
    (fH αH sH : TauCeti.HolderSpace σ (UnitCube q) ℝ)
    (hf : (fH : UnitCube q → ℝ) = A.f)
    (hα : (αH : UnitCube q → ℝ) = A.alpha)
    (hs : (sH : UnitCube q → ℝ) = A.s)
    (hmax : max (‖A.alpha‖ / (minAffineWidth hq Δ) ^ (σ : ℝ)) ‖αH‖ < 1) :
    MemHolder σ (A.alphaFractal : UnitCube q → ℝ) ∧
    (∃ gH : TauCeti.HolderSpace σ (UnitCube q) ℝ, (gH : UnitCube q → ℝ) = A.alphaFractal) ∧
    ((q : ℝ≥0∞) ≤ dimH (graph A.alphaFractal) ∧
      dimH (graph A.alphaFractal) ≤ Metric.lowerBoxDim (graph A.alphaFractal) ∧
      Metric.lowerBoxDim (graph A.alphaFractal) ≤ Metric.upperBoxDim (graph A.alphaFractal) ∧
      Metric.upperBoxDim (graph A.alphaFractal) ≤ ENNReal.ofReal ((q : ℝ) + 1 - (σ : ℝ))) := by
  have hθ : ‖A.alpha‖ / (minAffineWidth hq Δ) ^ (σ : ℝ) < 1 :=
    lt_of_le_of_lt (le_max_left _ _) hmax
  have hfM : MemHolder σ (A.f : UnitCube q → ℝ) := by
    rw [← hf, ← fH.coe_toBoundedContinuousFunction]; exact fH.memHolder
  have hαM : MemHolder σ (A.alpha : UnitCube q → ℝ) := by
    rw [← hα, ← αH.coe_toBoundedContinuousFunction]; exact αH.memHolder
  have hsM : MemHolder σ (A.s : UnitCube q → ℝ) := by
    rw [← hs, ← sH.coe_toBoundedContinuousFunction]; exact sH.memHolder
  have hmem : MemHolder σ (A.alphaFractal : UnitCube q → ℝ) :=
    alphaFractal_memHolder_of_norm_lt hq A hfM hαM hsM hθ
  let gB : UnitCube q →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact A.alphaFractal
  have hgB_coe : (gB : UnitCube q → ℝ) = A.alphaFractal :=
    funext fun x => BoundedContinuousFunction.mkOfCompact_apply A.alphaFractal x
  let gH : TauCeti.HolderSpace σ (UnitCube q) ℝ :=
    TauCeti.HolderSpace.ofBoundedContinuousFunction gB (hgB_coe.symm ▸ hmem)
  have hgH_coe : (gH : UnitCube q → ℝ) = A.alphaFractal := by
    funext x
    rw [TauCeti.HolderSpace.ofBoundedContinuousFunction_apply]
    exact BoundedContinuousFunction.mkOfCompact_apply A.alphaFractal x
  exact ⟨hmem, ⟨gH, hgH_coe⟩,
    upperBoxDim_graph_le_of_holder hσ₀ hσ₁ (memHolder_iff_holderWith.mp hmem)⟩

end

end Papers.arxiv_2206_13186
