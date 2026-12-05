module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pham, Steven Senger, Michael Tait, Vu
   Thi Huong Thu, "Geometric structures in pseudo-random graphs", arXiv:2208.04399,
   https://arxiv.org/abs/2208.04399, DOI: https://doi.org/10.4153/s0008414x24000245. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.PseudoCographsPolar.UnitaryCayley
public import Papers.arxiv_2208_04399.PathCycleCounting

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Cycle Distribution via the Second Counting Lemma and Tensor Product Spectral Bound

This module proves under standard Lean axioms that the tensor product of `(n, d, λ)`-graphs is an
`(n^2, d^2, d λ)`-graph (`IsNdlGraph.tensorProd`, `IsNdlGraph.tensorProd_self`), and formalizes
the second-counting-lemma analysis of  in Section 3.5 using solely
`PathCycleCounting`.

## Main declarations

* `Papers.arxiv_2208_04399.IsNdlGraph.tensorProd`, `IsNdlGraph.tensorProd_self`:
  tensor product of `(n, d, λ)`-graphs is an `(n^2, d^2, d λ)`-graph.
* `Papers.arxiv_2208_04399.exists_const_closedWalkCount_four_le_second`,
  `closedWalkCount_four_isBigO_of_isLittleO_second`,
  `exists_const_abs_closedWalkCount_four_sub_le_second`,
  `closedWalkCount_four_sub_isLittleO_second`: coarse and refined `C_4(U)` bounds via the second
  counting lemma.
* `Papers.arxiv_2208_04399.exists_const_closedWalkCount_le_second`,
  `exists_const_abs_closedWalkCount_odd_sub_le_second`,
  `exists_const_abs_closedWalkCount_five_sub_le_second`,
  `closedWalkCount_odd_sub_isBigO_of_isLittleO_second`,
  `exists_const_abs_closedWalkCount_even_sub_le_second`,
  `exists_const_abs_closedWalkCount_even_sub_le_second_of_regime`,
  `tensorProd_paleyGraph_zmod_17_line_967_counterexample`: inductive Section 3.5 bounds and
  even-cycle gap-interval witness.

## Source correspondence

* `main.tex` (`arXiv:2208.04399`): line 180
  (`IsNdlGraph.tensorProd`, `IsNdlGraph.tensorProd_self`) and Section 3.5, lines 883–1006.

## Formalization Notes

On lines 961–968 of `main.tex` (`arXiv:2208.04399`), for even
`m = 2k ≥ 6` (`k ≥ 3`), line 967 claims that when `|U| < λ (n / d)^{(2k-3)/(2k-4)}` the cross-term
`λ^{k-1} |U|^{k+1} (d / n)^{(2k+1)/2}` is bounded by `λ^{2k-2} |U|^2 (d / n)`. Because
`(2k - 1)/(2k - 2) < (2k - 3)/(2k - 4)` for `k ≥ 3`, this requires
`|U| ≤ λ (n / d)^{(2k-1)/(2k-2)}` (`tensorProd_paleyGraph_zmod_17_line_967_counterexample` refutes
line 967 at `k = 3`, `#U = 160` on the tensor square of `paleyGraph (ZMod 17)`). For odd
`m = 2k + 1 ≥ 5` (line 1005), only the coarse `C_{2k}(U)` bound is needed and the two-term bound
holds unconditionally (`exists_const_abs_closedWalkCount_odd_sub_le_second`). See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2208_04399

open Finset SimpleGraph FiniteField Asymptotics
open scoped BigOperators Matrix

/-! ### 1. Tensor Product of `(n, d, λ)`-Graphs -/

private lemma sum_adjMatrix_mulVec_eq {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {d : ℕ} (hreg : H.IsRegularOfDegree d) (v : W → ℝ) :
    (∑ y : W, (H.adjMatrix ℝ *ᵥ v) y) = (d : ℝ) * ∑ w : W, v w := by
  trans ∑ w : W, (∑ y : W, H.adjMatrix ℝ w y) * v w
  · change (∑ y : W, ∑ w : W, H.adjMatrix ℝ y w * v w) = _
    rw [sum_comm]; exact sum_congr rfl fun w _ ↦ by
      rw [sum_mul]; exact sum_congr rfl fun y _ ↦ by rw [(H.isSymm_adjMatrix (α := ℝ)).apply w y]
  · rw [mul_sum]; refine sum_congr rfl fun w _ ↦ congrArg (· * v w) ?_
    have hmv := SimpleGraph.adjMatrix_mulVec_const_apply (G := H) (α := ℝ) (a := 1) (v := w)
    rw [hreg.degree_eq w, mul_one] at hmv; simpa [Matrix.mulVec, dotProduct] using hmv

private lemma adjMatrix_mulVec_dotProduct_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (u : V → ℝ) :
    (G.adjMatrix ℝ *ᵥ u) ⬝ᵥ (G.adjMatrix ℝ *ᵥ u) ≤ (d : ℝ) ^ 2 * (u ⬝ᵥ u) := by
  have hpt : ∀ x : V, ((G.adjMatrix ℝ *ᵥ u) x) ^ 2 ≤
      (d : ℝ) * ∑ z ∈ G.neighborFinset x, u z ^ 2 := fun x ↦ by
    rw [SimpleGraph.adjMatrix_mulVec_apply, ← sq_abs]
    have hcs := (abs_sum_le_sum_abs _ _).trans <| by
      simpa [sq_abs, SimpleGraph.card_neighborFinset_eq_degree, hreg x] using
        Real.sum_mul_le_sqrt_mul_sqrt (G.neighborFinset x) (fun _ ↦ (1 : ℝ)) (fun z ↦ |u z|)
    exact (pow_le_pow_left₀ (abs_nonneg _) hcs 2).trans_eq <| by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d),
        Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hswap : (∑ x : V, ∑ z ∈ G.neighborFinset x, u z ^ 2) = (d : ℝ) * ∑ z : V, u z ^ 2 :=
    (sum_congr rfl fun x _ ↦ by rw [SimpleGraph.adjMatrix_mulVec_apply]).trans
      (sum_adjMatrix_mulVec_eq hreg (fun z ↦ u z ^ 2))
  calc (G.adjMatrix ℝ *ᵥ u) ⬝ᵥ (G.adjMatrix ℝ *ᵥ u)
      = ∑ x : V, ((G.adjMatrix ℝ *ᵥ u) x) ^ 2 := by simp [dotProduct, sq]
    _ ≤ ∑ x : V, (d : ℝ) * ∑ z ∈ G.neighborFinset x, u z ^ 2 := sum_le_sum fun x _ ↦ hpt x
    _ = (d : ℝ) ^ 2 * (u ⬝ᵥ u) := by rw [← mul_sum, hswap]; simp [dotProduct, sq]; ring

/-- The tensor product `G.tensorProd H` of `(n, d, λ)`-graphs is an `(n^2, d^2, d λ)`-graph. -/
theorem IsNdlGraph.tensorProd {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {n d : ℕ} {lam : ℝ}
    (hG : IsNdlGraph G n d lam) (hH : IsNdlGraph H n d lam) :
    IsNdlGraph (G.tensorProd H) (n ^ 2) (d ^ 2) ((d : ℝ) * lam) := by
  classical
  have hcard : Fintype.card (V × W) = n ^ 2 := by
    rw [Fintype.card_prod, hG.card_eq, hH.card_eq, sq]
  have hregGH : (G.tensorProd H).IsRegularOfDegree (d ^ 2) := by
    rintro ⟨x, y⟩
    have hnb : (G.tensorProd H).neighborFinset (x, y) =
        G.neighborFinset x ×ˢ H.neighborFinset y := by
      ext ⟨u, v⟩; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.tensorProd_adj]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, card_product,
      SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
      hG.isRegularOfDegree x, hH.isRegularOfDegree y, sq]
  rw [isNdlGraph_iff_toDigraph_isSpectralExpander]
  refine ⟨hcard, Digraph.isSpectralExpander_iff_mulVec.mpr
    ⟨mul_nonneg (Nat.cast_nonneg d) hG.lam_nonneg, toDigraph_isRegularOfDegree_iff.mpr hregGH,
      fun g hg ↦ ?_⟩⟩
  rw [toDigraph_adjMatrix_eq]
  rcases isEmpty_or_nonempty W with hW | hW
  · simp
  · have hW_pos : (0 : ℝ) < (Fintype.card W : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hmulG := (Digraph.isSpectralExpander_iff_mulVec.mp hG.toDigraph_isSpectralExpander).2.2
    have hmulH := (Digraph.isSpectralExpander_iff_mulVec.mp hH.toDigraph_isSpectralExpander).2.2
    let g₂ : V → ℝ := fun z ↦ (Fintype.card W : ℝ)⁻¹ * ∑ w : W, g (z, w)
    let g₁ : V × W → ℝ := fun p ↦ g p - g₂ p.1
    have hg₁_row : ∀ z : V, ∑ w : W, g₁ (z, w) = 0 := fun z ↦ by
      simp only [g₁, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, g₂]
      field_simp [hW_pos.ne']; ring
    have hg₂_sum : ∑ z : V, g₂ z = 0 := by
      simp only [g₂, ← mul_sum, ← Fintype.sum_prod_type, hg, mul_zero]
    have hdecomp : ∀ (a : V × W → ℝ) (b : V → ℝ), (∀ z : V, ∑ w : W, a (z, w) = 0) →
        (a + fun p ↦ b p.1) ⬝ᵥ (a + fun p ↦ b p.1) =
          a ⬝ᵥ a + (Fintype.card W : ℝ) * (b ⬝ᵥ b) := fun a b ha ↦ by
      have horth : a ⬝ᵥ (fun p : V × W ↦ b p.1) = 0 := by
        simp only [dotProduct, Fintype.sum_prod_type, ← sum_mul, ha, zero_mul, sum_const_zero]
      rw [add_dotProduct, dotProduct_add, dotProduct_add, horth,
        dotProduct_comm (fun p : V × W ↦ b p.1) a, horth, add_zero, zero_add]
      congr 1; simp [dotProduct, Fintype.sum_prod_type, mul_sum, nsmul_eq_mul]
    have hg_eq : g = g₁ + fun p ↦ g₂ p.1 := funext fun p ↦ by simp [g₁]
    have hGH : ∀ (h : V × W → ℝ) (x : V) (y : W), ((G.tensorProd H).adjMatrix ℝ *ᵥ h) (x, y) =
        (G.adjMatrix ℝ *ᵥ fun z ↦ (H.adjMatrix ℝ *ᵥ fun w ↦ h (z, w)) y) x := fun h x y ↦ by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, SimpleGraph.adjMatrix_apply,
        SimpleGraph.tensorProd_adj]
      exact sum_congr rfl fun z _ ↦ by by_cases hxz : G.Adj x z <;> simp [hxz]
    let f : V → W → ℝ := fun z ↦ H.adjMatrix ℝ *ᵥ fun w ↦ g₁ (z, w)
    let c₁ : V × W → ℝ := fun p ↦ (G.adjMatrix ℝ *ᵥ fun z ↦ f z p.2) p.1
    let c₂ : V → ℝ := fun x ↦ (d : ℝ) * (G.adjMatrix ℝ *ᵥ g₂) x
    have hc₁_row : ∀ x : V, ∑ y : W, c₁ (x, y) = 0 := fun x ↦ by
      trans ∑ z : V, G.adjMatrix ℝ x z * ∑ y : W, f z y
      · change (∑ y : W, ∑ z : V, G.adjMatrix ℝ x z * f z y) = _
        rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ (mul_sum _ _ _).symm
      · exact sum_eq_zero fun z _ ↦ by
          rw [sum_adjMatrix_mulVec_eq hH.isRegularOfDegree, hg₁_row z, mul_zero, mul_zero]
    have hAg_eq : (G.tensorProd H).adjMatrix ℝ *ᵥ g = c₁ + fun p ↦ c₂ p.1 := by
      ext ⟨x, y⟩; rw [hg_eq, Matrix.mulVec_add, Pi.add_apply, Pi.add_apply, hGH, hGH]; congr 1
      have hcH : ∀ z : V, (H.adjMatrix ℝ *ᵥ fun _w : W ↦ g₂ z) y = (d : ℝ) * g₂ z := fun z ↦ by
        have hmv :=
          SimpleGraph.adjMatrix_mulVec_const_apply (G := H) (α := ℝ) (a := g₂ z) (v := y)
        rwa [hH.isRegularOfDegree.degree_eq y] at hmv
      simp only [hcH, c₂]; change (G.adjMatrix ℝ *ᵥ ((d : ℝ) • g₂)) x = _
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have hc₁_le : c₁ ⬝ᵥ c₁ ≤ ((d : ℝ) * lam) ^ 2 * (g₁ ⬝ᵥ g₁) := by
      have hrow : ∀ z : V, (∑ y : W, f z y * f z y) ≤
          lam ^ 2 * ∑ w : W, g₁ (z, w) * g₁ (z, w) := fun z ↦ by
        have h := hmulH (fun w ↦ g₁ (z, w)) (hg₁_row z); rwa [toDigraph_adjMatrix_eq] at h
      calc c₁ ⬝ᵥ c₁ = ∑ y : W, ∑ x : V, c₁ (x, y) * c₁ (x, y) := by
            simp only [dotProduct, Fintype.sum_prod_type]; exact sum_comm
        _ ≤ ∑ y : W, (d : ℝ) ^ 2 * ∑ z : V, f z y * f z y := sum_le_sum fun y _ ↦
            adjMatrix_mulVec_dotProduct_le hG.isRegularOfDegree (fun z ↦ f z y)
        _ = (d : ℝ) ^ 2 * ∑ z : V, ∑ y : W, f z y * f z y := by rw [← mul_sum, sum_comm]
        _ ≤ (d : ℝ) ^ 2 * ∑ z : V, lam ^ 2 * ∑ w : W, g₁ (z, w) * g₁ (z, w) :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun z _ ↦ hrow z) (sq_nonneg _)
        _ = ((d : ℝ) * lam) ^ 2 * (g₁ ⬝ᵥ g₁) := by
            rw [← mul_sum]; simp only [dotProduct, Fintype.sum_prod_type]; ring
    have hc₂_le : c₂ ⬝ᵥ c₂ ≤ ((d : ℝ) * lam) ^ 2 * (g₂ ⬝ᵥ g₂) := by
      have h := hmulG g₂ hg₂_sum; rw [toDigraph_adjMatrix_eq] at h
      refine (show c₂ ⬝ᵥ c₂ = (d : ℝ) ^ 2 * ((G.adjMatrix ℝ *ᵥ g₂) ⬝ᵥ (G.adjMatrix ℝ *ᵥ g₂)) by
        simp only [dotProduct, c₂, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring).trans_le ?_
      exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq (by ring)
    rw [hAg_eq, hdecomp c₁ c₂ hc₁_row, show g ⬝ᵥ g = g₁ ⬝ᵥ g₁ + (Fintype.card W : ℝ) * (g₂ ⬝ᵥ g₂)
      by conv_lhs => rw [hg_eq]; exact hdecomp g₁ g₂ hg₁_row, mul_add]
    exact add_le_add hc₁_le ((mul_le_mul_of_nonneg_left hc₂_le hW_pos.le).trans_eq (by ring))

/-- The tensor square `G.tensorProd G` of an `(n, d, λ)`-graph is an `(n^2, d^2, d λ)`-graph. -/
theorem IsNdlGraph.tensorProd_self {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n d : ℕ} {lam : ℝ} (hG : IsNdlGraph G n d lam) :
    IsNdlGraph (G.tensorProd G) (n ^ 2) (d ^ 2) ((d : ℝ) * lam) :=
  hG.tensorProd hG

/-! ### 2. Inductive Coarse Upper Bound and Odd/Even Cycle Bounds via Second Counting Lemma -/

private lemma abs_sub_le_sq_add_mul_sqrt {C A B : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : |C - A| ≤ B * Real.sqrt C) : |C - A| ≤ B ^ 2 + B * Real.sqrt A := by
  have hsq : (Real.sqrt C - B / 2) ^ 2 ≤ (Real.sqrt A + B / 2) ^ 2 := by
    nlinarith [(le_abs_self _).trans h, Real.sq_sqrt hC, Real.sq_sqrt hA,
      mul_nonneg hB (Real.sqrt_nonneg A)]
  have hle : Real.sqrt C ≤ Real.sqrt A + B := by
    linarith [(abs_le_of_sq_le_sq' hsq (by positivity)).2]
  exact h.trans ((mul_le_mul_of_nonneg_left hle hB).trans_eq (by ring))

private lemma sqrt_mul_sq_add_sq_le {c X Y : ℝ} (hc : 0 ≤ c) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    Real.sqrt (c * (X ^ 2 + Y ^ 2)) ≤ Real.sqrt c * (X + Y) := by
  have hsq : Real.sqrt (X ^ 2 + Y ^ 2) ^ 2 ≤ (Real.sqrt (X ^ 2) + Real.sqrt (Y ^ 2)) ^ 2 := by
    nlinarith [Real.sq_sqrt (add_nonneg (sq_nonneg X) (sq_nonneg Y)), Real.sq_sqrt (sq_nonneg X),
      Real.sq_sqrt (sq_nonneg Y),
      mul_nonneg (Real.sqrt_nonneg (X ^ 2)) (Real.sqrt_nonneg (Y ^ 2))]
  rw [Real.sqrt_mul hc]
  exact (mul_le_mul_of_nonneg_left (abs_le_of_sq_le_sq' hsq (by positivity)).2
    (Real.sqrt_nonneg c)).trans_eq (by rw [Real.sqrt_sq hX, Real.sqrt_sq hY])

private lemma rpow_half_eq_sqrt_pow {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    r ^ ((m : ℝ) / 2) = Real.sqrt r ^ m := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr]; ring_nf

private lemma le_mul_card_of_norm_le {V : Type*} {x c : ℝ} {s : Finset V}
    (h : ‖x‖ ≤ c * ‖(#s : ℝ)‖) : x ≤ c * (#s : ℝ) := by
  have h1 : x ≤ c * |(#s : ℝ)| := by simpa only [Real.norm_eq_abs] using (le_abs_self x).trans h
  rwa [abs_of_nonneg (Nat.cast_nonneg #s)] at h1

private lemma isBigO_of_le_of_isLittleO {ι : Type*} {V : ι → Type*} {n d : ι → ℕ} {lam : ι → ℝ}
    {U : ∀ i, Finset (V i)} {l : Filter ι} {f g : ι → ℝ} {C : ℝ}
    (ho : (fun i ↦ lam i * (n i : ℝ) / (d i : ℝ)) =o[l] (fun i ↦ (#(U i) : ℝ)))
    (hg : ∀ i, 0 ≤ g i)
    (hbd : ∀ i, lam i * (n i : ℝ) / (d i : ℝ) ≤ (#(U i) : ℝ) → |f i| ≤ C * g i) :
    f =O[l] g := by
  rw [Asymptotics.isBigO_iff]; refine ⟨C, ?_⟩
  filter_upwards [ho.bound zero_lt_one] with i hi
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hg i)]
  exact hbd i (by simpa only [one_mul] using le_mul_card_of_norm_le hi)

private lemma lam_mul_pow_div_le {n d : ℕ} {lam u : ℝ} (hd : (0 : ℝ) < d) (hn : (0 : ℝ) < n)
    (hu : 0 ≤ u) (hU : lam * (n : ℝ) / (d : ℝ) ≤ u) (j : ℕ) :
    lam * u ^ j * (d : ℝ) ^ j / (n : ℝ) ^ j ≤
      u ^ (j + 1) * (d : ℝ) ^ (j + 1) / (n : ℝ) ^ (j + 1) := by
  let q : ℝ := u * d / n
  have hle : lam ≤ q := by rw [le_div_iff₀ hn]; linarith [(div_le_iff₀ hd).mp hU]
  calc lam * u ^ j * (d : ℝ) ^ j / (n : ℝ) ^ j
      = lam * q ^ j := by dsimp [q]; rw [div_pow, mul_pow]; ring
    _ ≤ q * q ^ j := mul_le_mul_of_nonneg_right hle (pow_nonneg (by positivity) j)
    _ = u ^ (j + 1) * (d : ℝ) ^ (j + 1) / (n : ℝ) ^ (j + 1) := by
        rw [← pow_succ' q]; dsimp [q]; rw [div_pow, mul_pow]

private lemma exists_const_dn_mul_walkCount_bounds (j : ℕ) :
    ∃ C > 0, ∀ {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} {n d : ℕ} {lam : ℝ},
      IsNdlGraph G n d lam → 0 < d → ∀ U : Finset V, lam * (n : ℝ) / (d : ℝ) ≤ (#U : ℝ) →
        |((d : ℝ) / (n : ℝ)) * (walkCount G U j : ℝ) -
            (#U : ℝ) ^ (j + 1) * (d : ℝ) ^ (j + 1) / (n : ℝ) ^ (j + 1)| ≤
          C * (lam * (#U : ℝ) ^ j * (d : ℝ) ^ j / (n : ℝ) ^ j) ∧
        ((d : ℝ) / (n : ℝ)) * (walkCount G U j : ℝ) ≤
          (1 + C) * ((#U : ℝ) ^ (j + 1) * (d : ℝ) ^ (j + 1) / (n : ℝ) ^ (j + 1)) := by
  obtain ⟨C, hC, hwalk⟩ := exists_const_abs_walkCount_sub_le j
  refine ⟨C, hC, fun {V} _ _ {G n d lam} hG hd U hU ↦ ?_⟩
  have hn : (0 : ℝ) < (n : ℝ) := hG.card_eq ▸ Nat.cast_pos.mpr Fintype.card_pos
  have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hU' : (0 : ℝ) < (#U : ℝ) := zero_lt_one.trans ((hG.one_lt_lam_mul_div hd).trans_le hU)
  have hdn : (0 : ℝ) ≤ (d : ℝ) / (n : ℝ) := div_nonneg hd'.le hn.le
  have hdisc : |((d : ℝ) / (n : ℝ)) * (walkCount G U j : ℝ) -
      (#U : ℝ) ^ (j + 1) * (d : ℝ) ^ (j + 1) / (n : ℝ) ^ (j + 1)| ≤
      C * (lam * (#U : ℝ) ^ j * (d : ℝ) ^ j / (n : ℝ) ^ j) := by
    rw [show ((d : ℝ) / (n : ℝ)) * (walkCount G U j : ℝ) -
      (#U : ℝ) ^ (j + 1) * (d : ℝ) ^ (j + 1) / (n : ℝ) ^ (j + 1) = ((d : ℝ) / (n : ℝ)) *
        ((walkCount G U j : ℝ) - (#U : ℝ) ^ (j + 1) * (d : ℝ) ^ j / (n : ℝ) ^ j) by
      rw [pow_succ (d : ℝ), pow_succ (n : ℝ)]; field_simp [hn.ne'], abs_mul, abs_of_nonneg hdn]
    refine (mul_le_mul_of_nonneg_left (hwalk hG hd U hU) hdn).trans_eq ?_
    rw [pow_succ (#U : ℝ)]; field_simp [hn.ne', hd'.ne', hU'.ne']
  have herr := lam_mul_pow_div_le hd' hn (Nat.cast_nonneg _) hU j
  exact ⟨hdisc, by linarith [(le_abs_self _).trans hdisc, mul_le_mul_of_nonneg_left herr hC.le]⟩

private lemma lam_sq_mul_coarse_le {k n d : ℕ} (hk : 2 ≤ k) {lam u C Kp : ℝ}
    (hd : (0 : ℝ) < d) (hn : (0 : ℝ) < n) (hlam : 0 ≤ lam) (hu : 0 ≤ u) (hKp : 0 < Kp)
    (hU : lam * (n : ℝ) / (d : ℝ) ≤ u)
    (hC : C ≤ Kp * (u ^ (2 * k - 2) * (d : ℝ) ^ (2 * k - 2) / (n : ℝ) ^ (2 * k - 2) +
      lam ^ (2 * k - 2 - 2) * u ^ 2 * d / n)) :
    lam ^ 2 * C ≤ Kp * (lam * u ^ (2 * k - 1) * (d : ℝ) ^ (2 * k - 1) / (n : ℝ) ^ (2 * k - 1) +
      lam ^ (2 * k - 2) * u ^ 2 * d / n) ∧
    lam ^ 2 * C ≤ Kp * (u ^ (2 * k) * (d : ℝ) ^ (2 * k) / (n : ℝ) ^ (2 * k) +
      lam ^ (2 * k - 2) * u ^ 2 * d / n) := by
  have hm := mul_le_mul_of_nonneg_left hC (sq_nonneg lam)
  have h1 : lam ^ 2 * (u ^ (2 * k - 2) * (d : ℝ) ^ (2 * k - 2) / (n : ℝ) ^ (2 * k - 2)) ≤
      lam * u ^ (2 * k - 1) * (d : ℝ) ^ (2 * k - 1) / (n : ℝ) ^ (2 * k - 1) :=
    ((mul_le_mul_of_nonneg_left (lam_mul_pow_div_le hd hn hu hU (2 * k - 2)) hlam).trans_eq
      (by rw [show 2 * k - 2 + 1 = 2 * k - 1 by omega]; ring)).trans_eq' (by ring)
  have h2 := lam_mul_pow_div_le hd hn hu hU (2 * k - 1)
  rw [show 2 * k - 1 + 1 = 2 * k by omega] at h2
  have herr : lam ^ 2 * (lam ^ (2 * k - 2 - 2) * u ^ 2 * d / n) =
      lam ^ (2 * k - 2) * u ^ 2 * d / n := by
    conv_rhs => rw [show 2 * k - 2 = 2 + (2 * k - 2 - 2) by omega, pow_add]
    ring
  exact ⟨by nlinarith, by nlinarith⟩

private lemma abs_closedWalkCount_odd_sub_le_of_even_le.{u} {k : ℕ} (hk : 2 ≤ k) {K₂k : ℝ}
    (hK₂k_pos : 0 < K₂k)
    (hK₂k : ∀ {V : Type u} [Fintype V] [Nonempty V] {G : SimpleGraph V} {n d : ℕ} {lam : ℝ},
      IsNdlGraph G n d lam → 0 < d → ∀ U : Finset V, lam * (n : ℝ) / (d : ℝ) ≤ (#U : ℝ) →
        (closedWalkCount G U (2 * k) : ℝ) ≤
          K₂k * ((#U : ℝ) ^ (2 * k) * (d : ℝ) ^ (2 * k) / (n : ℝ) ^ (2 * k) +
            lam ^ (2 * k - 2) * (#U : ℝ) ^ 2 * (d : ℝ) / (n : ℝ))) :
    ∃ C > 0, ∀ {V : Type u} [Fintype V] [Nonempty V] {G : SimpleGraph V} {n d : ℕ} {lam : ℝ},
      IsNdlGraph G n d lam → 0 < d → ∀ U : Finset V, lam * (n : ℝ) / (d : ℝ) ≤ (#U : ℝ) →
        |(closedWalkCount G U (2 * k + 1) : ℝ) -
            (#U : ℝ) ^ (2 * k + 1) * (d : ℝ) ^ (2 * k + 1) / (n : ℝ) ^ (2 * k + 1)| ≤
          C * (lam * (#U : ℝ) ^ (2 * k) * (d : ℝ) ^ (2 * k) / (n : ℝ) ^ (2 * k) +
            lam ^ (2 * k - 1) * (#U : ℝ) ^ 2 * (d : ℝ) / (n : ℝ)) := by
  obtain ⟨c₂k, hc₂k_pos, hc₂k⟩ := exists_const_dn_mul_walkCount_bounds (2 * k)
  refine ⟨c₂k + K₂k, by positivity, fun {V} _ _ {G n d lam} hG hd U hU ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := hG.card_eq ▸ Nat.cast_pos.mpr Fintype.card_pos
  have hlam_nn : 0 ≤ lam := hG.lam_nonneg
  have hC : lam * (closedWalkCount G U (2 * k) : ℝ) ≤
      K₂k * (lam * (#U : ℝ) ^ (2 * k) * (d : ℝ) ^ (2 * k) / (n : ℝ) ^ (2 * k) +
        lam ^ (2 * k - 1) * (#U : ℝ) ^ 2 * (d : ℝ) / (n : ℝ)) := by
    refine (mul_le_mul_of_nonneg_left (hK₂k hG hd U hU) hlam_nn).trans_eq ?_
    conv_rhs => rw [show 2 * k - 1 = (2 * k - 2) + 1 by omega, pow_succ]
    ring
  have htri := (abs_sub_le (closedWalkCount G U (2 * k + 1) : ℝ)
    (((d : ℝ) / (n : ℝ)) * (walkCount G U (2 * k) : ℝ))
    ((#U : ℝ) ^ (2 * k + 1) * (d : ℝ) ^ (2 * k + 1) / (n : ℝ) ^ (2 * k + 1))).trans
    (add_le_add ((hG.abs_closedWalkCount_odd_sub_walkCount_le U k).trans hC) (hc₂k hG hd U hU).1)
  have : 0 ≤ lam * (#U : ℝ) ^ (2 * k) * (d : ℝ) ^ (2 * k) / (n : ℝ) ^ (2 * k) := by positivity
  have : 0 ≤ lam ^ (2 * k - 1) * (#U : ℝ) ^ 2 * (d : ℝ) / (n : ℝ) := by positivity
  nlinarith

private lemma exists_const_closedWalkCount_le_aux {m : ℕ} (hm : m = 2 ∨ 4 ≤ m) :
    ∃ C > 0, ∀ {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} {n d : ℕ} {lam : ℝ},
      IsNdlGraph G n d lam → 0 < d → ∀ U : Finset V, lam * (n : ℝ) / (d : ℝ) ≤ (#U : ℝ) →
        (closedWalkCount G U m : ℝ) ≤
          C * ((#U : ℝ) ^ m * (d : ℝ) ^ m / (n : ℝ) ^ m +
            lam ^ (m - 2) * (#U : ℝ) ^ 2 * (d : ℝ) / (n : ℝ)) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases hm with rfl | hm4
    · obtain ⟨c₁, hc₁_pos, hc₁⟩ := exists_const_dn_mul_walkCount_bounds 1
      refine ⟨1 + c₁, by positivity, fun {V} _ _ {G n d lam} hG hd U hU ↦ ?_⟩
      have hn : (0 : ℝ) < (n : ℝ) := hG.card_eq ▸ Nat.cast_pos.mpr Fintype.card_pos
      have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      have hup := mul_le_mul_of_nonneg_left (hc₁ hG hd U hU).2 (div_nonneg hn.le hd'.le)
      have h1 : (walkCount G U 1 : ℝ) ≤ (1 + c₁) * ((#U : ℝ) ^ 2 * (d : ℝ) / (n : ℝ)) :=
        (hup.trans_eq' (by field_simp [hn.ne', hd'.ne'])).trans_eq
          (by field_simp [hn.ne', hd'.ne']; ring)
      rw [closedWalkCount_two_eq_walkCount_one, show 2 - 2 = 0 by rfl, pow_zero, one_mul]
      have hnn : 0 ≤ (#U : ℝ) ^ 2 * (d : ℝ) ^ 2 / (n : ℝ) ^ 2 :=
        div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
      nlinarith
    · by_cases hodd : m % 2 = 1
      · let k : ℕ := m / 2
        have hm_eq : m = 2 * k + 1 := by omega
        obtain ⟨K₂k, hK₂k_pos, hK₂k⟩ := ih (2 * k) (by omega) (Or.inr (by omega))
        obtain ⟨Co, hCo_pos, hCo⟩ :=
          abs_closedWalkCount_odd_sub_le_of_even_le (k := k) (by omega) hK₂k_pos hK₂k
        refine ⟨1 + Co, by positivity, fun {V} _ _ {G n d lam} hG hd U hU ↦ ?_⟩
        have hn_pos : (0 : ℝ) < (n : ℝ) := hG.card_eq ▸ Nat.cast_pos.mpr Fintype.card_pos
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
        rw [hm_eq, show 2 * k + 1 - 2 = 2 * k - 1 by omega]
        have hdisc := (le_abs_self _).trans (hCo hG hd U hU)
        have hlam_main := lam_mul_pow_div_le hd_pos hn_pos (Nat.cast_nonneg _) hU (2 * k)
        have herr_nn : 0 ≤ lam ^ (2 * k - 1) * (#U : ℝ) ^ 2 * (d : ℝ) / (n : ℝ) :=
          div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hG.lam_nonneg _) (sq_nonneg _))
            hd_pos.le) hn_pos.le
        nlinarith
      · let k : ℕ := m / 2
        have hm_eq : m = 2 * k := by omega
        obtain ⟨cp, hcp_pos, hcp⟩ := exists_const_dn_mul_walkCount_bounds (2 * k - 1)
        obtain ⟨Kp, hKp_pos, hKp⟩ := ih (2 * k - 2) (by omega) (by omega)
        refine ⟨2 * (1 + cp) + Kp, by positivity, fun {V} _ _ {G n d lam} hG hd U hU ↦ ?_⟩
        have hn_pos : (0 : ℝ) < (n : ℝ) := hG.card_eq ▸ Nat.cast_pos.mpr Fintype.card_pos
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
        rw [hm_eq]
        have hrec := (le_abs_self _).trans
          (hG.abs_closedWalkCount_even_sub_walkCount_le U (k := k) (by omega))
        rw [Real.sqrt_mul (Nat.cast_nonneg _)] at hrec
        have hquad : (closedWalkCount G U (2 * k) : ℝ) ≤
            2 * ((d : ℝ) / (n : ℝ) * (walkCount G U (2 * k - 1) : ℝ)) +
              lam ^ 2 * (closedWalkCount G U (2 * k - 2) : ℝ) := by
          nlinarith [sq_nonneg (Real.sqrt (closedWalkCount G U (2 * k) : ℝ) -
            lam * Real.sqrt (closedWalkCount G U (2 * k - 2) : ℝ)),
            Real.sq_sqrt (Nat.cast_nonneg (closedWalkCount G U (2 * k))),
            Real.sq_sqrt (Nat.cast_nonneg (closedWalkCount G U (2 * k - 2)))]
        have hP := (hcp hG hd U hU).2
        rw [show 2 * k - 1 + 1 = 2 * k by omega] at hP
        have hlam2 := (lam_sq_mul_coarse_le (by omega) hd_pos hn_pos hG.lam_nonneg
          (Nat.cast_nonneg _) hKp_pos hU (hKp hG hd U hU)).2
        have herr_nn : 0 ≤ lam ^ (2 * k - 2) * (#U : ℝ) ^ 2 * (d : ℝ) / (n : ℝ) :=
          div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hG.lam_nonneg _) (sq_nonneg _))
            hd_pos.le) hn_pos.le
        nlinarith

/-- **Coarse `C_m(U)` upper bound via the second counting lemma**: for every `m ≥ 4`,
`C_m(U) ≤ C (#U^m d^m / n^m + λ^{m-2} #U^2 d / n)` whenever `λ n / d ≤ #U`. -/
theorem exists_const_closedWalkCount_le_second {m : ℕ} (hm : 4 ≤ m) :
    ∃ C > 0, ∀ {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} {n d : ℕ} {lam : ℝ},
      IsNdlGraph G n d lam → 0 < d → ∀ U : Finset V, lam * (n : ℝ) / (d : ℝ) ≤ (#U : ℝ) →
        (closedWalkCount G U m : ℝ) ≤
          C * ((#U : ℝ) ^ m * (d : ℝ) ^ m / (n : ℝ) ^ m +
            lam ^ (m - 2) * (#U : ℝ) ^ 2 * (d : ℝ) / (n : ℝ)) :=
  exists_const_closedWalkCount_le_aux (Or.inr hm)

/-- **Coarse `C_4(U)` upper bound via the second counting lemma**: `C_4(U) ≤ C (#U^4 d^4 / n^4 +
λ^2 #U^2 d / n)` whenever `λ n / d ≤ #U`. -/
theorem exists_const_closedWalkCount_four_le_second :
    ∃ C > 0, ∀ {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} {n d : ℕ} {lam : ℝ},
      IsNdlGraph G n d lam → 0 < d → ∀ U : Finset V, lam * (n : ℝ) / (d : ℝ) ≤ (#U : ℝ) →
        (closedWalkCount G U 4 : ℝ) ≤
          C * ((#U : ℝ) ^ 4 * (d : ℝ) ^ 4 / (n : ℝ) ^ 4 +
            lam ^ 2 * (#U : ℝ) ^ 2 * (d : ℝ) / (n : ℝ)) :=
  exists_const_closedWalkCount_le_second (by decide)

/-- **Asymptotic coarse `C_4(U)` upper bound via the second counting lemma** under
`(λ_i n_i / d_i) =o[l] #U_i`. -/
theorem closedWalkCount_four_isBigO_of_isLittleO_second {ι : Type*} {V : ι → Type*}
    [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] {G : ∀ i, SimpleGraph (V i)}
    {n d : ι → ℕ} {lam : ι → ℝ} {U : ∀ i, Finset (V i)} {l : Filter ι}
    (hG : ∀ i, IsNdlGraph (G i) (n i) (d i) (lam i)) (hd : ∀ i, 0 < d i)
    (ho : (fun i ↦ lam i * (n i : ℝ) / (d i : ℝ)) =o[l] (fun i ↦ (#(U i) : ℝ))) :
    (fun i ↦ (closedWalkCount (G i) (U i) 4 : ℝ)) =O[l]
      (fun i ↦ (#(U i) : ℝ) ^ 4 * (d i : ℝ) ^ 4 / (n i : ℝ) ^ 4 +
        lam i ^ 2 * (#(U i) : ℝ) ^ 2 * (d i : ℝ) / (n i : ℝ)) := by
  obtain ⟨C, -, hC⟩ := exists_const_closedWalkCount_four_le_second
  exact isBigO_of_le_of_isLittleO ho (fun i ↦ by
    have : (0 : ℝ) < (n i : ℝ) := (hG i).card_eq ▸ Nat.cast_pos.mpr Fintype.card_pos; positivity)
    fun i hle ↦ (abs_of_nonneg (Nat.cast_nonneg _)).trans_le (hC (hG i) (hd i) (U i) hle)

/-- **Unconditional odd-cycle distribution via the second counting lemma**: for every `k ≥ 2`
(`m = 2k + 1 ≥ 5`), the exact two-term discrepancy bound holds unconditionally whenever
`λ n / d ≤ #U`. -/
theorem exists_const_abs_closedWalkCount_odd_sub_le_second {k : ℕ} (hk : 2 ≤ k) :
    ∃ C > 0, ∀ {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} {n d : ℕ} {lam : ℝ},
      IsNdlGraph G n d lam → 0 < d → ∀ U : Finset V, lam * (n : ℝ) / (d : ℝ) ≤ (#U : ℝ) →
        |(closedWalkCount G U (2 * k + 1) : ℝ) -
            (#U : ℝ) ^ (2 * k + 1) * (d : ℝ) ^ (2 * k + 1) / (n : ℝ) ^ (2 * k + 1)| ≤
          C * (lam * (#U : ℝ) ^ (2 * k) * (d : ℝ) ^ (2 * k) / (n : ℝ) ^ (2 * k) +
            lam ^ (2 * k - 1) * (#U : ℝ) ^ 2 * (d : ℝ) / (n : ℝ)) := by
  obtain ⟨K₂k, hK₂k_pos, hK₂k⟩ := exists_const_closedWalkCount_le_second (m := 2 * k) (by omega)
  exact abs_closedWalkCount_odd_sub_le_of_even_le hk hK₂k_pos hK₂k

/-- **Unconditional `C_5(U)` discrepancy bound via the second counting lemma** (`k = 2`). -/
theorem exists_const_abs_closedWalkCount_five_sub_le_second :
    ∃ C > 0, ∀ {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} {n d : ℕ} {lam : ℝ},
      IsNdlGraph G n d lam → 0 < d → ∀ U : Finset V, lam * (n : ℝ) / (d : ℝ) ≤ (#U : ℝ) →
        |(closedWalkCount G U 5 : ℝ) - (#U : ℝ) ^ 5 * (d : ℝ) ^ 5 / (n : ℝ) ^ 5| ≤
          C * (lam * (#U : ℝ) ^ 4 * (d : ℝ) ^ 4 / (n : ℝ) ^ 4 +
            lam ^ 3 * (#U : ℝ) ^ 2 * (d : ℝ) / (n : ℝ)) := by
  simpa using exists_const_abs_closedWalkCount_odd_sub_le_second (k := 2) (by decide)

/-- **Asymptotic odd-cycle distribution via the second counting lemma** for all `k ≥ 2` under
`(λ_i n_i / d_i) =o[l] #U_i`. -/
theorem closedWalkCount_odd_sub_isBigO_of_isLittleO_second {ι : Type*} {V : ι → Type*}
    [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] {G : ∀ i, SimpleGraph (V i)}
    {n d : ι → ℕ} {lam : ι → ℝ} {U : ∀ i, Finset (V i)} {l : Filter ι}
    (hG : ∀ i, IsNdlGraph (G i) (n i) (d i) (lam i)) (hd : ∀ i, 0 < d i)
    (ho : (fun i ↦ lam i * (n i : ℝ) / (d i : ℝ)) =o[l] (fun i ↦ (#(U i) : ℝ)))
    {k : ℕ} (hk : 2 ≤ k) :
    (fun i ↦ (closedWalkCount (G i) (U i) (2 * k + 1) : ℝ) -
        (#(U i) : ℝ) ^ (2 * k + 1) * (d i : ℝ) ^ (2 * k + 1) / (n i : ℝ) ^ (2 * k + 1)) =O[l]
      (fun i ↦ lam i * (#(U i) : ℝ) ^ (2 * k) * (d i : ℝ) ^ (2 * k) / (n i : ℝ) ^ (2 * k) +
        lam i ^ (2 * k - 1) * (#(U i) : ℝ) ^ 2 * (d i : ℝ) / (n i : ℝ)) := by
  obtain ⟨C, -, hC⟩ := exists_const_abs_closedWalkCount_odd_sub_le_second hk
  exact isBigO_of_le_of_isLittleO ho (fun i ↦ by
    have : (0 : ℝ) < (n i : ℝ) := (hG i).card_eq ▸ Nat.cast_pos.mpr Fintype.card_pos
    have := (hG i).lam_nonneg; positivity) fun i hle ↦ hC (hG i) (hd i) (U i) hle

private lemma exists_const_abs_closedWalkCount_even_sub_le_aux {k : ℕ} (hk : 2 ≤ k) :
    ∃ C > 0, ∀ {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} {n d : ℕ} {lam : ℝ},
      IsNdlGraph G n d lam → 0 < d → ∀ U : Finset V, lam * (n : ℝ) / (d : ℝ) ≤ (#U : ℝ) →
        |(closedWalkCount G U (2 * k) : ℝ) -
            (#U : ℝ) ^ (2 * k) * (d : ℝ) ^ (2 * k) / (n : ℝ) ^ (2 * k)| ≤
          C * (lam * (#U : ℝ) ^ (2 * k - 1) * (d : ℝ) ^ (2 * k - 1) / (n : ℝ) ^ (2 * k - 1) +
            lam ^ (2 * k - 2) * (#U : ℝ) ^ 2 * (d : ℝ) / (n : ℝ) +
            lam ^ (k - 1) * (#U : ℝ) ^ (k + 1) *
              ((d : ℝ) / (n : ℝ)) ^ (((2 * k + 1 : ℕ) : ℝ) / 2)) := by
  obtain ⟨cp, hcp_pos, hcp⟩ := exists_const_dn_mul_walkCount_bounds (2 * k - 1)
  obtain ⟨Kp, hKp_pos, hKp⟩ := exists_const_closedWalkCount_le_aux (m := 2 * k - 2) (by omega)
  let K : ℝ := Real.sqrt (Kp * (1 + cp))
  refine ⟨Kp + K + cp + 1, by positivity, fun {V} _ _ {G n d lam} hG hd U hU ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := hG.card_eq ▸ Nat.cast_pos.mpr Fintype.card_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hlam_nn : 0 ≤ lam := hG.lam_nonneg
  let r : ℝ := (d : ℝ) / (n : ℝ)
  have hr_nn : 0 ≤ r := div_nonneg hd_pos.le hn_pos.le
  have hrec := hG.abs_closedWalkCount_even_sub_walkCount_le U (k := k) (by omega)
  rw [Real.sqrt_mul (Nat.cast_nonneg _), mul_comm (Real.sqrt _), ← mul_assoc] at hrec
  let A : ℝ := ((d : ℝ) / (n : ℝ)) * (walkCount G U (2 * k - 1) : ℝ)
  let B : ℝ := lam * Real.sqrt (closedWalkCount G U (2 * k - 2) : ℝ)
  have hquad := abs_sub_le_sq_add_mul_sqrt (Nat.cast_nonneg _) (by positivity : 0 ≤ A)
    (by positivity : 0 ≤ B) hrec
  obtain ⟨hP_disc, hP_up⟩ := hcp hG hd U hU
  rw [show 2 * k - 1 + 1 = 2 * k by omega] at hP_disc hP_up
  have hC := hKp hG hd U hU
  have hB_sq_bd : B ^ 2 ≤ Kp * (lam * (#U : ℝ) ^ (2 * k - 1) * (d : ℝ) ^ (2 * k - 1) /
      (n : ℝ) ^ (2 * k - 1) + lam ^ (2 * k - 2) * (#U : ℝ) ^ 2 * (d : ℝ) / (n : ℝ)) := by
    rw [show B ^ 2 = lam ^ 2 * (closedWalkCount G U (2 * k - 2) : ℝ) by
      dsimp [B]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]]
    exact (lam_sq_mul_coarse_le hk hd_pos hn_pos hlam_nn (Nat.cast_nonneg _) hKp_pos hU hC).1
  let X : ℝ := (#U : ℝ) ^ (2 * k - 1) * (d : ℝ) ^ (2 * k - 1) / (n : ℝ) ^ (2 * k - 1)
  let Y : ℝ := lam ^ (k - 2) * (#U : ℝ) ^ (k + 1) * r ^ (((2 * k + 1 : ℕ) : ℝ) / 2)
  have hBA_prod : (closedWalkCount G U (2 * k - 2) : ℝ) * A ≤ (Kp * (1 + cp)) * (X ^ 2 + Y ^ 2) :=
    by
      have hrpow_sq : (r ^ (((2 * k + 1 : ℕ) : ℝ) / 2)) ^ 2 = r ^ (2 * k + 1) := by
        rw [rpow_half_eq_sqrt_pow hr_nn (2 * k + 1), ← pow_mul, mul_comm _ 2, pow_mul,
          Real.sq_sqrt hr_nn]
      have hX_sq : X ^ 2 = (#U : ℝ) ^ (2 * k - 2) * r ^ (2 * k - 2) *
          ((#U : ℝ) ^ (2 * k) * r ^ (2 * k)) := by
        rw [show X = (#U : ℝ) ^ (2 * k - 1) * r ^ (2 * k - 1) by dsimp [X, r]; rw [div_pow]; ring,
          mul_pow, ← pow_mul (#U : ℝ), ← pow_mul r,
          show (2 * k - 1) * 2 = (2 * k - 2) + 2 * k by omega, pow_add, pow_add]; ring
      have hY_sq : Y ^ 2 = lam ^ (2 * k - 2 - 2) * (#U : ℝ) ^ 2 * r *
          ((#U : ℝ) ^ (2 * k) * r ^ (2 * k)) := by
        dsimp only [Y]; rw [mul_pow, mul_pow, hrpow_sq, ← pow_mul lam, ← pow_mul (#U : ℝ),
          show (k - 2) * 2 = 2 * k - 2 - 2 by omega, show (k + 1) * 2 = 2 + 2 * k by omega,
          pow_add (#U : ℝ) 2 (2 * k), pow_succ' r (2 * k)]; ring
      refine (mul_le_mul hC hP_up (by positivity : 0 ≤ A) (by positivity)).trans_eq ?_
      rw [hX_sq, hY_sq]; simp only [r, div_pow]; ring
  have hBsqrtA_bd : B * Real.sqrt A ≤ K * (lam * (#U : ℝ) ^ (2 * k - 1) * (d : ℝ) ^ (2 * k - 1) /
      (n : ℝ) ^ (2 * k - 1) + lam ^ (k - 1) * (#U : ℝ) ^ (k + 1) *
        ((d : ℝ) / (n : ℝ)) ^ (((2 * k + 1 : ℕ) : ℝ) / 2)) := by
    rw [show B * Real.sqrt A = lam * Real.sqrt ((closedWalkCount G U (2 * k - 2) : ℝ) * A) by
      dsimp [B]; rw [mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg _)]]
    have hs := (Real.sqrt_le_sqrt hBA_prod).trans (sqrt_mul_sq_add_sq_le (by positivity)
      (by dsimp [X]; positivity) (by dsimp [Y]; positivity))
    refine (mul_le_mul_of_nonneg_left hs hlam_nn).trans_eq ?_
    dsimp [K, X, Y, r]; conv_rhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ lam]
    ring
  have htri := (abs_sub_le (closedWalkCount G U (2 * k) : ℝ) A
    ((#U : ℝ) ^ (2 * k) * (d : ℝ) ^ (2 * k) / (n : ℝ) ^ (2 * k))).trans
    (add_le_add (hquad.trans (add_le_add hB_sq_bd hBsqrtA_bd)) hP_disc)
  have : 0 ≤ lam * (#U : ℝ) ^ (2 * k - 1) * (d : ℝ) ^ (2 * k - 1) / (n : ℝ) ^ (2 * k - 1) := by
    positivity
  have : 0 ≤ lam ^ (2 * k - 2) * (#U : ℝ) ^ 2 * (d : ℝ) / (n : ℝ) := by positivity
  have : 0 ≤ lam ^ (k - 1) * (#U : ℝ) ^ (k + 1) *
      ((d : ℝ) / (n : ℝ)) ^ (((2 * k + 1 : ℕ) : ℝ) / 2) := by positivity
  nlinarith [Real.sqrt_nonneg (Kp * (1 + cp))]

/-- **Refined `C_4(U)` discrepancy bound via the second counting lemma**: bounds
`|C_4(U) - #U^4 d^4 / n^4|` by `C (λ^2 #U^2 d / n + λ #U^3 d^3 / n^3 + λ #U^3 (d / n)^{5/2})`. -/
theorem exists_const_abs_closedWalkCount_four_sub_le_second :
    ∃ C > 0, ∀ {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} {n d : ℕ} {lam : ℝ},
      IsNdlGraph G n d lam → 0 < d → ∀ U : Finset V, lam * (n : ℝ) / (d : ℝ) ≤ (#U : ℝ) →
        |(closedWalkCount G U 4 : ℝ) - (#U : ℝ) ^ 4 * (d : ℝ) ^ 4 / (n : ℝ) ^ 4| ≤
          C * (lam ^ 2 * (#U : ℝ) ^ 2 * (d : ℝ) / (n : ℝ) +
            lam * (#U : ℝ) ^ 3 * (d : ℝ) ^ 3 / (n : ℝ) ^ 3 +
            lam * (#U : ℝ) ^ 3 * ((d : ℝ) / (n : ℝ)) ^ ((5 : ℝ) / 2)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_const_abs_closedWalkCount_even_sub_le_aux (k := 2) (by decide)
  refine ⟨C, hC_pos, fun {V} _ _ {G n d lam} hG hd U hU ↦ (hC hG hd U hU).trans_eq ?_⟩
  rw [show (((2 * 2 + 1 : ℕ) : ℝ) / 2) = (5 : ℝ) / 2 by norm_num]; ring

/-- **Asymptotic `C_4(U) = (1 + o(1)) #U^4 d^4 / n^4` via the second counting lemma** under the
restrictive condition `λ_i (n_i / d_i)^{3/2} = o(#U_i)`. -/
theorem closedWalkCount_four_sub_isLittleO_second {ι : Type*} {V : ι → Type*}
    [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] {G : ∀ i, SimpleGraph (V i)}
    {n d : ι → ℕ} {lam : ι → ℝ} {U : ∀ i, Finset (V i)} {l : Filter ι}
    (hG : ∀ i, IsNdlGraph (G i) (n i) (d i) (lam i)) (hd : ∀ i, 0 < d i)
    (ho : (fun i ↦ lam i * ((n i : ℝ) / (d i : ℝ)) ^ ((3 : ℝ) / 2)) =o[l]
      (fun i ↦ (#(U i) : ℝ))) :
    (fun i ↦ (closedWalkCount (G i) (U i) 4 : ℝ) -
        (#(U i) : ℝ) ^ 4 * (d i : ℝ) ^ 4 / (n i : ℝ) ^ 4) =o[l]
      (fun i ↦ (#(U i) : ℝ) ^ 4 * (d i : ℝ) ^ 4 / (n i : ℝ) ^ 4) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_const_abs_closedWalkCount_four_sub_le_second
  rw [Asymptotics.isLittleO_iff]; intro ε hε
  let δ : ℝ := min 1 (ε / (3 * C))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  filter_upwards [ho.bound hδ_pos] with i hi
  have hn_pos : (0 : ℝ) < (n i : ℝ) := (hG i).card_eq ▸ Nat.cast_pos.mpr Fintype.card_pos
  have hd_pos : (0 : ℝ) < (d i : ℝ) := Nat.cast_pos.mpr (hd i)
  let s : ℝ := Real.sqrt ((d i : ℝ) / (n i : ℝ))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hd_pos hn_pos)
  have hs_sq : s ^ 2 = (d i : ℝ) / (n i : ℝ) := Real.sq_sqrt (div_nonneg hd_pos.le hn_pos.le)
  have hs_le1 : s ≤ 1 := (abs_le_of_sq_le_sq'
    (by rw [hs_sq, one_pow, div_le_one hn_pos]; exact Nat.cast_le.mpr (hG i).degree_lt_card.le)
    zero_le_one).2
  have hlam_s3 : lam i ≤ δ * (#(U i) : ℝ) * s ^ 3 := by
    have hinv : ((n i : ℝ) / (d i : ℝ)) ^ ((3 : ℝ) / 2) * s ^ 3 = 1 := by
      rw [show ((3 : ℝ) / 2) = ((3 : ℕ) : ℝ) / 2 by norm_num,
        rpow_half_eq_sqrt_pow (div_nonneg hn_pos.le hd_pos.le) 3, ← mul_pow,
        ← Real.sqrt_mul (div_nonneg hn_pos.le hd_pos.le),
        show (n i : ℝ) / (d i : ℝ) * ((d i : ℝ) / (n i : ℝ)) = 1 by
          field_simp [hn_pos.ne', hd_pos.ne'], Real.sqrt_one, one_pow]
    have hm := mul_le_mul_of_nonneg_right (le_mul_card_of_norm_le hi) (pow_nonneg hs_pos.le 3)
    rwa [mul_assoc, hinv, mul_one] at hm
  have hthresh : lam i * (n i : ℝ) / (d i : ℝ) ≤ (#(U i) : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right hlam_s3 (div_nonneg hn_pos.le hd_pos.le)
    have h1 : δ * (#(U i) : ℝ) * s ^ 3 * ((n i : ℝ) / (d i : ℝ)) = (δ * s) * (#(U i) : ℝ) := by
      rw [show s ^ 3 = s * s ^ 2 by ring, hs_sq]; field_simp [hn_pos.ne', hd_pos.ne']
    rw [← mul_div_assoc] at hm
    linarith [mul_le_mul_of_nonneg_right (show δ * s ≤ 1 by nlinarith) (Nat.cast_nonneg #(U i))]
  let M : ℝ := (#(U i) : ℝ) ^ 4 * (d i : ℝ) ^ 4 / (n i : ℝ) ^ 4
  have hM_nn : 0 ≤ M := by positivity
  have hM_eq : (#(U i) : ℝ) ^ 4 * s ^ 8 = M := by
    rw [show s ^ 8 = (s ^ 2) ^ 4 by ring, hs_sq, div_pow]; dsimp [M]; ring
  have ht1 : lam i ^ 2 * (#(U i) : ℝ) ^ 2 * (d i : ℝ) / (n i : ℝ) ≤ δ * M := by
    calc lam i ^ 2 * (#(U i) : ℝ) ^ 2 * (d i : ℝ) / (n i : ℝ)
        = lam i ^ 2 * ((#(U i) : ℝ) ^ 2 * s ^ 2) := by rw [hs_sq]; ring
      _ ≤ (δ * (#(U i) : ℝ) * s ^ 3) ^ 2 * ((#(U i) : ℝ) ^ 2 * s ^ 2) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hG i).lam_nonneg hlam_s3 2)
            (by positivity)
      _ = δ ^ 2 * M := by rw [← hM_eq]; ring
      _ ≤ δ * M := mul_le_mul_of_nonneg_right (by nlinarith) hM_nn
  have ht2 : lam i * (#(U i) : ℝ) ^ 3 * (d i : ℝ) ^ 3 / (n i : ℝ) ^ 3 ≤ δ * M := by
    rw [mul_div_assoc, ← div_pow, ← hs_sq, show (s ^ 2) ^ 3 = s ^ 6 by ring, mul_assoc]
    exact (mul_le_mul_of_nonneg_right hlam_s3 (by positivity)).trans
      ((by rw [← hM_eq]; ring : _ = s * (δ * M)).trans_le
        ((mul_le_mul_of_nonneg_right hs_le1 (by positivity)).trans_eq (one_mul _)))
  have ht3 : lam i * (#(U i) : ℝ) ^ 3 * ((d i : ℝ) / (n i : ℝ)) ^ ((5 : ℝ) / 2) ≤ δ * M := by
    rw [show ((5 : ℝ) / 2) = ((5 : ℕ) : ℝ) / 2 by norm_num,
      rpow_half_eq_sqrt_pow (div_nonneg hd_pos.le hn_pos.le) 5]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlam_s3 (by positivity))
      (by positivity)).trans_eq (by rw [← hM_eq]; ring)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hM_nn]
  have hsum := mul_le_mul_of_nonneg_left (add_le_add (add_le_add ht1 ht2) ht3) hC_pos.le
  have h3δ : 3 * C * δ ≤ ε := (mul_le_mul_of_nonneg_left (min_le_right 1 (ε / (3 * C)))
    (by positivity)).trans_eq (mul_div_cancel₀ ε (by positivity))
  exact (hC (hG i) (hd i) (U i) hthresh).trans
    (hsum.trans ((by ring_nf : C * (δ * M + δ * M + δ * M) = (3 * C * δ) * M).trans_le
      (mul_le_mul_of_nonneg_right h3δ hM_nn)))

/-- **Unconditional three-term even-cycle discrepancy bound via the second counting lemma** for
all `k ≥ 3` (`m = 2k ≥ 6`) whenever `λ n / d ≤ #U`. -/
theorem exists_const_abs_closedWalkCount_even_sub_le_second {k : ℕ} (hk : 3 ≤ k) :
    ∃ C > 0, ∀ {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} {n d : ℕ} {lam : ℝ},
      IsNdlGraph G n d lam → 0 < d → ∀ U : Finset V, lam * (n : ℝ) / (d : ℝ) ≤ (#U : ℝ) →
        |(closedWalkCount G U (2 * k) : ℝ) -
            (#U : ℝ) ^ (2 * k) * (d : ℝ) ^ (2 * k) / (n : ℝ) ^ (2 * k)| ≤
          C * (lam * (#U : ℝ) ^ (2 * k - 1) * (d : ℝ) ^ (2 * k - 1) / (n : ℝ) ^ (2 * k - 1) +
            lam ^ (2 * k - 2) * (#U : ℝ) ^ 2 * (d : ℝ) / (n : ℝ) +
            lam ^ (k - 1) * (#U : ℝ) ^ (k + 1) *
              ((d : ℝ) / (n : ℝ)) ^ (((2 * k + 1 : ℕ) : ℝ) / 2)) :=
  exists_const_abs_closedWalkCount_even_sub_le_aux (by omega)

/-! ### 3. Even-Cycle Regime Dichotomy and Genuine-Carrier Counterexample (`m = 6`) -/

private lemma rpow_div_pow_mul_rpow_half {a b c : ℕ} (hb : b ≠ 0) (hc : c = 2 * b) {n d : ℝ}
    (hd : 0 < d) (hn : 0 < n) :
    ((n / d) ^ ((a : ℝ) / (c : ℝ))) ^ b * (d / n) ^ ((a : ℝ) / 2) = 1 := by
  subst hc
  rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hn.le hd.le),
    show (a : ℝ) / ((2 * b : ℕ) : ℝ) * (b : ℝ) = (a : ℝ) / 2 by
      push_cast; field_simp [Nat.cast_ne_zero.mpr hb],
    ← Real.mul_rpow (div_nonneg hn.le hd.le) (div_nonneg hd.le hn.le),
    show n / d * (d / n) = 1 by field_simp [hd.ne', hn.ne'], Real.one_rpow]

private lemma cross_term_le_first_of_ge {k : ℕ} (hk : 3 ≤ k) {u d n lam : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hlam : 0 ≤ lam) (hu : 0 ≤ u)
    (hge : lam * (n / d) ^ (((2 * k - 3 : ℕ) : ℝ) / ((2 * k - 4 : ℕ) : ℝ)) ≤ u) :
    lam ^ (k - 1) * u ^ (k + 1) * (d / n) ^ (((2 * k + 1 : ℕ) : ℝ) / 2) ≤
      lam * u ^ (2 * k - 1) * d ^ (2 * k - 1) / n ^ (2 * k - 1) := by
  have hr_pos : 0 < d / n := div_pos hd hn
  have hpow := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hge (k - 2))
    (Real.rpow_nonneg hr_pos.le (((2 * k - 3 : ℕ) : ℝ) / 2))
  rw [mul_pow, mul_assoc, rpow_div_pow_mul_rpow_half (by omega) (by omega) hd hn, mul_one] at hpow
  have hr_sum : (d / n) ^ (((2 * k - 3 : ℕ) : ℝ) / 2) *
      (d / n) ^ (((2 * k + 1 : ℕ) : ℝ) / 2) = d ^ (2 * k - 1) / n ^ (2 * k - 1) := by
    rw [← Real.rpow_add hr_pos, show ((2 * k - 3 : ℕ) : ℝ) / 2 + ((2 * k + 1 : ℕ) : ℝ) / 2 =
      ((2 * k - 1 : ℕ) : ℝ) by
        have : ((2 * k - 3 : ℕ) : ℝ) + (2 * k + 1 : ℕ) = 2 * (2 * k - 1 : ℕ) := by
          exact_mod_cast (by omega : (2 * k - 3) + (2 * k + 1) = 2 * (2 * k - 1))
        linarith, Real.rpow_natCast, div_pow]
  refine (le_of_eq (by rw [show k - 1 = (k - 2) + 1 by omega, pow_succ lam]; ring)).trans <|
    (mul_le_mul_of_nonneg_right hpow
      (by positivity : 0 ≤ lam * u ^ (k + 1) * (d / n) ^ (((2 * k + 1 : ℕ) : ℝ) / 2))).trans_eq ?_
  conv_rhs => rw [mul_div_assoc, ← hr_sum, show 2 * k - 1 = (k - 2) + (k + 1) by omega, pow_add u]
  ring

private lemma cross_term_le_second_of_le {k : ℕ} (hk : 3 ≤ k) {u d n lam : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hlam : 0 ≤ lam) (hu : 0 ≤ u)
    (hle : u ≤ lam * (n / d) ^ (((2 * k - 1 : ℕ) : ℝ) / ((2 * k - 2 : ℕ) : ℝ))) :
    lam ^ (k - 1) * u ^ (k + 1) * (d / n) ^ (((2 * k + 1 : ℕ) : ℝ) / 2) ≤
      lam ^ (2 * k - 2) * u ^ 2 * d / n := by
  have hr_pos : 0 < d / n := div_pos hd hn
  have hpow := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu hle (k - 1))
    (Real.rpow_nonneg hr_pos.le (((2 * k - 1 : ℕ) : ℝ) / 2))
  rw [mul_pow, mul_assoc, rpow_div_pow_mul_rpow_half (by omega) (by omega) hd hn, mul_one] at hpow
  have hr_sum : (d / n) ^ (((2 * k - 1 : ℕ) : ℝ) / 2) * (d / n) =
      (d / n) ^ (((2 * k + 1 : ℕ) : ℝ) / 2) := by
    conv_lhs => arg 2; rw [← Real.rpow_one (d / n)]
    rw [← Real.rpow_add hr_pos]; congr 1
    have : ((2 * k - 1 : ℕ) : ℝ) + 2 = (2 * k + 1 : ℕ) := by
      exact_mod_cast (by omega : (2 * k - 1) + 2 = 2 * k + 1)
    linarith
  refine (le_of_eq (by rw [← hr_sum, show k + 1 = k - 1 + 2 by omega, pow_add u]; ring)).trans <|
    (mul_le_mul_of_nonneg_right hpow
      (by positivity : 0 ≤ lam ^ (k - 1) * u ^ 2 * (d / n))).trans_eq ?_
  rw [show 2 * k - 2 = (k - 1) + (k - 1) by omega, pow_add lam]; ring

/-- **Regime-guarded two-term even-cycle bound via the second counting lemma**: for every `k ≥ 3`,
the two-term bound holds whenever `λ n / d ≤ #U` and `#U` lies outside the gap interval
`(λ (n / d)^{(2k-1)/(2k-2)}, λ (n / d)^{(2k-3)/(2k-4)})`. -/
theorem exists_const_abs_closedWalkCount_even_sub_le_second_of_regime {k : ℕ} (hk : 3 ≤ k) :
    ∃ C > 0, ∀ {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} {n d : ℕ} {lam : ℝ},
      IsNdlGraph G n d lam → 0 < d → ∀ U : Finset V, lam * (n : ℝ) / (d : ℝ) ≤ (#U : ℝ) →
      ((#U : ℝ) ≤
          lam * ((n : ℝ) / (d : ℝ)) ^ (((2 * k - 1 : ℕ) : ℝ) / ((2 * k - 2 : ℕ) : ℝ)) ∨
        lam * ((n : ℝ) / (d : ℝ)) ^ (((2 * k - 3 : ℕ) : ℝ) / ((2 * k - 4 : ℕ) : ℝ)) ≤
          (#U : ℝ)) →
        |(closedWalkCount G U (2 * k) : ℝ) -
            (#U : ℝ) ^ (2 * k) * (d : ℝ) ^ (2 * k) / (n : ℝ) ^ (2 * k)| ≤
          C * (lam * (#U : ℝ) ^ (2 * k - 1) * (d : ℝ) ^ (2 * k - 1) / (n : ℝ) ^ (2 * k - 1) +
            lam ^ (2 * k - 2) * (#U : ℝ) ^ 2 * (d : ℝ) / (n : ℝ)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_const_abs_closedWalkCount_even_sub_le_second hk
  refine ⟨2 * C₀, by positivity, fun {V} _ _ {G n d lam} hG hd U hU hreg ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := hG.card_eq ▸ Nat.cast_pos.mpr Fintype.card_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hlam_nn : 0 ≤ lam := hG.lam_nonneg
  have hmain := hC₀ hG hd U hU
  have : 0 ≤ lam * (#U : ℝ) ^ (2 * k - 1) * (d : ℝ) ^ (2 * k - 1) / (n : ℝ) ^ (2 * k - 1) := by
    positivity
  have : 0 ≤ lam ^ (2 * k - 2) * (#U : ℝ) ^ 2 * (d : ℝ) / (n : ℝ) := by positivity
  rcases hreg with hle | hge
  · have hc := cross_term_le_second_of_le hk hd_pos hn_pos hlam_nn (Nat.cast_nonneg _) hle
    nlinarith
  · have hc := cross_term_le_first_of_ge hk hd_pos hn_pos hlam_nn (Nat.cast_nonneg _) hge
    nlinarith

/-- **Concrete genuine-carrier counterexample in the `m = 6` (`k = 3`) gap interval**: on the
tensor square `G = G₀.tensorProd G₀` of `G₀ = paleyGraph (ZMod 17)`, `G` is a
`(289, 64, 4 (√17 + 1))`-graph and a subset `U` of cardinality `160` satisfies `λ n / d ≤ #U` and
`#U < λ (n / d)^{(2k-3)/(2k-4)}` at `k = 3`, while the cross-term strictly exceeds
`λ^{2k-2} #U^2 d / n`. -/
theorem tensorProd_paleyGraph_zmod_17_line_967_counterexample :
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    let G₀ := paleyGraph (ZMod 17) (by decide)
    let G := G₀.tensorProd G₀
    let lam : ℝ := 4 * (Real.sqrt 17 + 1)
    ∃ U : Finset (ZMod 17 × ZMod 17),
      #U = 160 ∧ IsNdlGraph G 289 64 lam ∧ 0 < (64 : ℕ) ∧
      lam * (289 : ℝ) / (64 : ℝ) ≤ (#U : ℝ) ∧
      (#U : ℝ) < lam * ((289 : ℝ) / (64 : ℝ)) ^ (((2 * 3 - 3 : ℕ) : ℝ) / ((2 * 3 - 4 : ℕ) : ℝ)) ∧
      lam ^ (2 * 3 - 2) * (#U : ℝ) ^ 2 * (64 : ℝ) / (289 : ℝ) <
        lam ^ (3 - 1) * (#U : ℝ) ^ (3 + 1) *
          ((64 : ℝ) / (289 : ℝ)) ^ (((2 * 3 + 1 : ℕ) : ℝ) / 2) := by
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  let G₀ := paleyGraph (ZMod 17) (by decide)
  let G := G₀.tensorProd G₀
  let lam : ℝ := 4 * (Real.sqrt 17 + 1)
  have hG₀ : IsNdlGraph G₀ 17 8 ((Real.sqrt 17 + 1) / 2) :=
    isNdlGraph_paleyGraph_zmod (p := 17) (by decide)
  have hG : IsNdlGraph G 289 64 lam := (show 17 ^ 2 = 289 by rfl) ▸ (show 8 ^ 2 = 64 by rfl) ▸
    (show ((8 : ℕ) : ℝ) * ((Real.sqrt 17 + 1) / 2) = lam by dsimp [lam]; ring) ▸
    hG₀.tensorProd_self
  obtain ⟨U, -, hU_card⟩ :=
    Finset.exists_subset_card_eq (by simp : 160 ≤ #(Finset.univ : Finset (ZMod 17 × ZMod 17)))
  have hU_real : (#U : ℝ) = 160 := by exact_mod_cast hU_card
  have hsqrt_gt : (103 : ℝ) / 25 < Real.sqrt 17 :=
    (abs_lt_of_sq_lt_sq' (by rw [Real.sq_sqrt (by norm_num)]; norm_num) (Real.sqrt_nonneg _)).2
  have hsqrt_lt : Real.sqrt 17 < (33 : ℝ) / 8 :=
    (abs_lt_of_sq_lt_sq' (by rw [Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num)).2
  have hlam_gt : (512 : ℝ) / 25 < lam := by dsimp [lam]; linarith
  have hlam_lt : lam < (41 : ℝ) / 2 := by dsimp [lam]; linarith
  have hr32 : ((289 : ℝ) / (64 : ℝ)) ^ (((2 * 3 - 3 : ℕ) : ℝ) / ((2 * 3 - 4 : ℕ) : ℝ)) =
      (4913 : ℝ) / 512 := by
    rw [show (((2 * 3 - 3 : ℕ) : ℝ) / ((2 * 3 - 4 : ℕ) : ℝ)) = ((3 : ℕ) : ℝ) / 2 by norm_num,
      rpow_half_eq_sqrt_pow (by norm_num) 3, show Real.sqrt ((289 : ℝ) / 64) = (17 : ℝ) / 8 by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 8)]; congr 1; norm_num]; norm_num
  have hr72 : ((64 : ℝ) / (289 : ℝ)) ^ (((2 * 3 + 1 : ℕ) : ℝ) / 2) =
      (2097152 : ℝ) / 410338673 := by
    rw [rpow_half_eq_sqrt_pow (by norm_num) (2 * 3 + 1),
      show Real.sqrt ((64 : ℝ) / 289) = (8 : ℝ) / 17 by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8 / 17)]; congr 1; norm_num]; norm_num
  refine ⟨U, hU_card, hG, by decide, by rw [hU_real]; linarith,
    by rw [hU_real, hr32]; linarith, ?_⟩
  rw [hU_real, hr72, show lam ^ (2 * 3 - 2) = lam ^ 2 * lam ^ 2 by ring]
  have hlam2_pos : 0 < lam ^ 2 := sq_pos_of_pos (by linarith)
  have hlam2_lt : lam ^ 2 < (1681 : ℝ) / 4 :=
    (pow_lt_pow_left₀ hlam_lt (by linarith) (by decide)).trans_eq (by norm_num)
  nlinarith

end Papers.arxiv_2208_04399
