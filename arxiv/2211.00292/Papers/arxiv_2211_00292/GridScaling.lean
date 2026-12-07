module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Tran, Sansen Wei, Claire Donnat, "The
   Generalized Elastic Net for least squares regression with network-aligned signal and
   correlated design", arXiv:2211.00292 (v2), https://arxiv.org/abs/2211.00292, DOI:
   https://doi.org/10.1109/TSIPN.2025.3617171. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.FlatRectGrid
public import Papers.arxiv_2211_00292.GraphScaling

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Inverse Scaling Factor Bounds for Two-Dimensional and Multi-Dimensional Grid Graphs

Formalizes the connected-graph trace lower bound on `invScalingFactor`, graph isomorphisms and
structural parameters (`p = N^r`, `kerDim = 1`, `maxDegree ≤ 2r`, `m = r N^(r-1) (N - 1)`) for 2D
and `r`-D grids, the exact tensor-product Laplacian eigenbasis formula for `‖s_j‖₂²`, and two-sided
scaling bounds `ρ(Γ) asymp [1, √(log p)]` on 2D grids and
`c(r) ≤ ρ(Γ) ≤ C(r)` on `r`-D grids (`r ≥ 3`).
Source: `arXiv:2211.00292v2`, Section 2.2 & Appendix A (lines 408–483). Errata: None.
-/

public section
namespace Papers.arxiv_2211_00292
open scoped BigOperators InnerProductSpace Matrix
open Finset Matrix

/-! ### 1. Eigenbasis Column-Norm Identity & Connected Trace Lower Bound -/

/-- **Pseudoinverse column norm squared in an orthonormal eigenbasis of `Γᵀ * Γ`.** -/
theorem norm_sq_pinvCol_eq_sum_eigenbasis {m p : ℕ} {ι : Type*} [Fintype ι]
    (Γ : Matrix (Fin m) (Fin p) ℝ) (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin p)))
    (lam : ι → ℝ) (heig : ∀ α : ι, (Γᵀ * Γ).toEuclideanLin (b α) = lam α • b α) (j : Fin m) :
    ‖pinvCol Γ j‖ ^ 2 = ∑ α : ι, (lam α)⁻¹ ^ 2 * (Γ.toEuclideanLin (b α) j) ^ 2 := by
  classical
  have hid : (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin (pinvCol Γ j) = pinvCol Γ j := by
    ext x; simp
  simpa [spectralProj_empty, hid] using norm_sq_sub_spectralProj_pinvCol Γ b lam heig ∅ j

/-- For connected `G` on `Fin p`, `kerProj (graphIncMatrix G e)` equals `(1 / p) • J`. -/
theorem kerProj_graphIncMatrix_of_connected {p m : ℕ} {G : SimpleGraph (Fin p)}
    [DecidableRel G.Adj] (hG : G.Connected) (e : Fin m ≃ G.edgeFinset) :
    kerProj (graphIncMatrix G e) = Matrix.of (fun _ _ ↦ 1 / (p : ℝ)) := by
  obtain ⟨v₀⟩ := hG.nonempty
  have hp : 1 ≤ p := v₀.pos
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let Γ := graphIncMatrix G e
  let u₀ : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 fun _ ↦ 1 / Real.sqrt (p : ℝ)
  have hu₀_inner : ⟪u₀, u₀⟫_ℝ = 1 := by
    rw [PiLp.inner_apply]; simp only [u₀, RCLike.inner_apply, conj_trivial, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (Nat.cast_nonneg p), mul_div_cancel₀ _ hp0]
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ by simp [h] at hu₀_inner
  have hu₀_ker : Γ.toEuclideanLin u₀ = 0 := by
    ext r; obtain ⟨i, j, hij, _, hr⟩ := exists_eq_sym2_adj G e r
    rw [graphIncMatrix_toEuclideanLin_apply G e u₀ hij hr]; simp [u₀]
  have hspan : LinearMap.ker Γ.toEuclideanLin = Submodule.span ℝ {u₀} :=
    (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu₀_ker))
      (by rw [finrank_span_singleton hu₀_ne, ← kerDim_def,
            kerDim_graphIncMatrix_eq_one_of_connected hG e])).symm
  have hproj : ∀ v : EuclideanSpace ℝ (Fin p),
      (kerProj Γ).toEuclideanLin v = ⟪u₀, v⟫_ℝ • u₀ := fun v ↦ by
    have hmem : (kerProj Γ).toEuclideanLin v ∈ Submodule.span ℝ {u₀} := by
      rw [← hspan, ← range_toEuclideanLin_kerProj]; exact ⟨v, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hcv : c = ⟪u₀, v⟫_ℝ := by
      calc c = ⟪u₀, c • u₀⟫_ℝ := by rw [real_inner_smul_right, hu₀_inner, mul_one]
        _ = ⟪u₀, (kerProj Γ).toEuclideanLin v⟫_ℝ := by rw [← hc]
        _ = ⟪u₀, v⟫_ℝ := by
          rw [real_inner_comm, inner_toEuclideanLin_left, transpose_kerProj,
            toEuclideanLin_kerProj_eq_self_iff.mpr hu₀_ker, real_inner_comm]
    exact hc.symm.trans (by rw [hcv])
  ext x y
  have hxy := congrArg (fun w : EuclideanSpace ℝ (Fin p) ↦ w x)
    (hproj (WithLp.toLp 2 (Pi.single y (1 : ℝ))))
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_toLp, Pi.single_apply,
    mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    u₀] at hxy
  rw [hxy, Matrix.of_apply, div_mul_div_comm, one_mul, Real.mul_self_sqrt (Nat.cast_nonneg p)]

/-- **Connected-graph trace lower bound:** for connected `G` on `Fin p` (`2 ≤ p`) with `m` edges,
`((p : ℝ) - 1) / (√2 * m) ≤ invScalingFactor (graphIncMatrix G e)`. -/
theorem invScalingFactor_ge_of_connected {p m : ℕ} {G : SimpleGraph (Fin p)} [DecidableRel G.Adj]
    (hp : 2 ≤ p) (hG : G.Connected) (e : Fin m ≃ G.edgeFinset) :
    ((p : ℝ) - 1) / (Real.sqrt 2 * (m : ℝ)) ≤ invScalingFactor (graphIncMatrix G e) := by
  let Γ := graphIncMatrix G e
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htr : (p : ℝ) - 1 = ∑ j : Fin m, (Γ * Γ.pinv) j j := by
    calc (p : ℝ) - 1 = Matrix.trace (1 - Matrix.of (fun (_ _ : Fin p) ↦ 1 / (p : ℝ))) := by
          simp [Matrix.trace, Matrix.diag]; field_simp [hp0]
      _ = Matrix.trace (Γ.pinv * Γ) := by
          rw [← kerProj_graphIncMatrix_of_connected hG e, one_sub_kerProj]
      _ = ∑ j : Fin m, (Γ * Γ.pinv) j j := by
          rw [Matrix.trace_mul_comm]; rfl
  have hdiag : ∀ j : Fin m, (Γ * Γ.pinv) j j ≤ Real.sqrt 2 * invScalingFactor Γ := fun j ↦ by
    obtain ⟨u, v, huv, _, hj⟩ := exists_eq_sym2_adj G e j
    let s := pinvCol Γ j
    have hentry : (Γ * Γ.pinv) j j = s u - s v := by
      have h1 := graphIncMatrix_toEuclideanLin_apply G e s huv hj
      simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, s] using h1
    have hpair : s u ^ 2 + s v ^ 2 ≤ ‖s‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simpa [Real.norm_eq_abs, sq_abs, Finset.sum_pair (ne_of_lt huv)] using
        Finset.sum_le_univ_sum_of_nonneg (s := ({u, v} : Finset (Fin p))) fun k ↦ sq_nonneg (s k)
    have hsq : (s u - s v) ^ 2 ≤ (Real.sqrt 2 * ‖s‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith [sq_nonneg (s u + s v), hpair]
    have habs : s u - s v ≤ Real.sqrt 2 * ‖s‖ :=
      (le_abs_self _).trans ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (by positivity)))
    exact hentry.le.trans (habs.trans
      (mul_le_mul_of_nonneg_left (norm_pinvCol_le_invScalingFactor Γ j) (by positivity)))
  have hsum : (p : ℝ) - 1 ≤ (m : ℝ) * (Real.sqrt 2 * invScalingFactor Γ) := by
    rw [htr]; simpa [nsmul_eq_mul] using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hdiag j
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_zero : m = 0 := Nat.eq_zero_of_not_pos hm0
    simp only [hm_zero, Nat.cast_zero, zero_mul] at hsum
    linarith [show (2 : ℝ) ≤ p from Nat.ofNat_le_cast.mpr hp]
  rw [div_le_iff₀ (by positivity)]; linarith

/-! ### 2. Grid Graph Isomorphisms, Structural Parameters & Lower Bounds -/

/-- Canonical graph isomorphism `rectGridGraph N N ≃g boxPower 2 (pathGraph N)`. -/
def rectGridGraphIsoBoxPower (N : ℕ) :
    Combinatorics.Grid.rectGridGraph N N ≃g SimpleGraph.boxPower 2 (SimpleGraph.pathGraph N) where
  toEquiv := (finTwoArrowEquiv (Fin N)).symm
  map_rel_iff' {u v} := by
    simp only [Combinatorics.Grid.rectGridGraph_eq_boxProd, SimpleGraph.boxProd_adj,
      SimpleGraph.boxPower_adj, Fin.exists_fin_two, Fin.forall_fin_two, Fin.isValue, ne_eq,
      one_ne_zero, not_false_eq_true, zero_ne_one, not_true_eq_false, IsEmpty.forall_iff, true_and,
      and_true, finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    tauto

theorem rectGridGraphIsoBoxPower_def (N : ℕ) :
    (rectGridGraphIsoBoxPower N).toEquiv = (finTwoArrowEquiv (Fin N)).symm := by
  unfold rectGridGraphIsoBoxPower; rfl
@[simp] theorem rectGridGraphIsoBoxPower_apply (N : ℕ) (u : Fin N × Fin N) :
    rectGridGraphIsoBoxPower N u = (finTwoArrowEquiv (Fin N)).symm u := by
  unfold rectGridGraphIsoBoxPower; rfl
@[simp] theorem rectGridGraphIsoBoxPower_symm_apply (N : ℕ) (x : Fin 2 → Fin N) :
    (rectGridGraphIsoBoxPower N).symm x = finTwoArrowEquiv (Fin N) x := by
  unfold rectGridGraphIsoBoxPower; rfl

/-- Canonical graph isomorphism `flatRectGridGraph N N ≃g boxPower 2 (pathGraph N)`. -/
def flatRectGridGraphIsoBoxPower (N : ℕ) :
    Combinatorics.Grid.flatRectGridGraph N N ≃g
      SimpleGraph.boxPower 2 (SimpleGraph.pathGraph N) :=
  (Combinatorics.Grid.rectGridIsoFlat N N).symm.trans (rectGridGraphIsoBoxPower N)

theorem flatRectGridGraphIsoBoxPower_def (N : ℕ) :
    flatRectGridGraphIsoBoxPower N =
      (Combinatorics.Grid.rectGridIsoFlat N N).symm.trans (rectGridGraphIsoBoxPower N) := by
  unfold flatRectGridGraphIsoBoxPower; rfl
@[simp] theorem flatRectGridGraphIsoBoxPower_apply (N : ℕ) (u : Fin (N * N)) :
    flatRectGridGraphIsoBoxPower N u =
      rectGridGraphIsoBoxPower N (finProdFinEquiv.symm u) := by
  unfold flatRectGridGraphIsoBoxPower; simp
@[simp] theorem flatRectGridGraphIsoBoxPower_symm_apply (N : ℕ) (x : Fin 2 → Fin N) :
    (flatRectGridGraphIsoBoxPower N).symm x =
      finProdFinEquiv ((rectGridGraphIsoBoxPower N).symm x) := by
  unfold flatRectGridGraphIsoBoxPower; simp

/-- Vertex degree in `SimpleGraph.boxPower r H` is the coordinatewise sum of degrees in `H`. -/
theorem degree_boxPower {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (r : ℕ) (x : Fin r → V) :
    (SimpleGraph.boxPower r H).degree x = ∑ i : Fin r, H.degree (x i) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hnbhd : (SimpleGraph.boxPower r H).neighborFinset x = Finset.univ.biUnion
      (fun i : Fin r ↦ (H.neighborFinset (x i)).image (Function.update x i)) := by
    ext y; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.boxPower_adj, Finset.mem_biUnion,
      Finset.mem_univ, Finset.mem_image, true_and]
    exact ⟨fun ⟨i, hadj, heq⟩ ↦ ⟨i, y i, hadj, funext fun j ↦ by
        by_cases hji : j = i; · subst hji; simp
        · simp [hji, heq j hji]⟩,
      fun ⟨i, v, hadj, hy⟩ ↦ hy ▸ ⟨i, by simpa using hadj, fun j hj ↦ by simp [hj]⟩⟩
  rw [hnbhd, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_image_of_injective _ fun v₁ v₂ h ↦ by simpa using congrFun h i,
      SimpleGraph.card_neighborFinset_eq_degree]
  · intro i _ j _ hij; change Disjoint _ _; rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hy₁
    obtain ⟨v₂, _, hEq⟩ := Finset.mem_image.mp hy₂
    have hv₁_ne : v₁ ≠ x i := ((SimpleGraph.mem_neighborFinset H (x i) v₁).mp hv₁).ne.symm
    have hval := congrFun hEq i; simp [hij] at hval; exact hv₁_ne hval.symm
/-- Every vertex of `boxPower r (pathGraph N)` has degree at most `2 * r`. -/
theorem degree_boxPower_pathGraph_le (r N : ℕ) (x : Fin r → Fin N) :
    (SimpleGraph.boxPower r (SimpleGraph.pathGraph N)).degree x ≤ 2 * r := by
  rw [degree_boxPower]
  simpa [mul_comm] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    degree_pathGraph_le_two N (x i)
/-- The `r`-dimensional grid `boxPower r (pathGraph N)` has `r * N ^ (r - 1) * (N - 1)` edges. -/
theorem card_edgeFinset_boxPower_pathGraph {r N : ℕ} :
    #(SimpleGraph.boxPower r (SimpleGraph.pathGraph N)).edgeFinset =
      r * N ^ (r - 1) * (N - 1) := by
  let H := SimpleGraph.boxPower r (SimpleGraph.pathGraph N)
  have h2 : 2 * #H.edgeFinset = 2 * (r * N ^ (r - 1) * (N - 1)) := by
    rw [← H.sum_degrees_eq_twice_card_edges]; simp_rw [H, degree_boxPower]; rw [Finset.sum_comm]
    have hcoord : ∀ i : Fin r,
        (∑ x : Fin r → Fin N, (SimpleGraph.pathGraph N).degree (x i)) =
          2 * (N - 1) * N ^ (r - 1) := fun i ↦ by
      rw [Fintype.sum_equiv (Equiv.piSplitAt i fun _ : Fin r ↦ Fin N)
          (fun x : Fin r → Fin N ↦ (SimpleGraph.pathGraph N).degree (x i))
          (fun p : Fin N × ({j : Fin r // j ≠ i} → Fin N) ↦
            (SimpleGraph.pathGraph N).degree p.1) fun _ ↦ rfl,
        Fintype.sum_prod_type, Finset.sum_congr rfl fun u _ ↦ show
          (∑ _ : {j : Fin r // j ≠ i} → Fin N, (SimpleGraph.pathGraph N).degree u) =
            (SimpleGraph.pathGraph N).degree u * N ^ (r - 1) by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun]; simp [mul_comm],
        ← Finset.sum_mul, SimpleGraph.sum_degrees_eq_twice_card_edges, card_edgeFinset_pathGraph]
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) h2
private lemma degree_eq_of_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj] (φ : G ≃g H) (u : V) :
    G.degree u = H.degree (φ u) := by
  rw [← G.card_neighborSet_eq_degree, ← H.card_neighborSet_eq_degree]
  exact Fintype.card_congr (φ.mapNeighborSet u)
private lemma card_edgeFinset_eq_of_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj] (φ : G ≃g H) :
    #G.edgeFinset = #H.edgeFinset := by
  classical
  have h2 : 2 * #G.edgeFinset = 2 * #H.edgeFinset := by
    rw [← G.sum_degrees_eq_twice_card_edges, ← H.sum_degrees_eq_twice_card_edges]
    exact Fintype.sum_equiv φ.toEquiv _ _ (degree_eq_of_iso φ)
  exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) h2
/-- Structural parameters (`p = N^r`, `kerDim = 1`, `maxDegree ≤ 2r`, `m = r N^(r-1)(N-1)`) for any
graph `G` on `Fin p` isomorphic to `SimpleGraph.boxPower r (SimpleGraph.pathGraph N)`. -/
theorem boxPower_grid_params {p m r N : ℕ} {G : SimpleGraph (Fin p)} [DecidableRel G.Adj]
    (hN : 1 ≤ N) (φ : G ≃g SimpleGraph.boxPower r (SimpleGraph.pathGraph N))
    (e : Fin m ≃ G.edgeFinset) :
    p = N ^ r ∧ kerDim (graphIncMatrix G e) = 1 ∧
      G.maxDegree ≤ 2 * r ∧ m = r * N ^ (r - 1) * (N - 1) := by
  have hp : p = N ^ r := by
    simpa [Fintype.card_fin, Fintype.card_fun] using Fintype.card_congr φ.toEquiv
  have hconn : G.Connected := φ.connected_iff.mpr
    (SimpleGraph.boxPower_connected (SimpleGraph.connected_pathGraph.mpr (by omega)))
  refine ⟨hp, kerDim_graphIncMatrix_eq_one_of_connected hconn e,
    SimpleGraph.maxDegree_le_of_forall_degree_le G (2 * r) fun u ↦
      (degree_eq_of_iso φ u).le.trans (degree_boxPower_pathGraph_le r N (φ u)), ?_⟩
  rw [← Fintype.card_fin m, Fintype.card_congr e, Fintype.card_coe, card_edgeFinset_eq_of_iso φ,
    card_edgeFinset_boxPower_pathGraph]
/-- Structural parameters (`p = N * N`, `kerDim = 1`, `maxDegree ≤ 4`, `m = 2 * N * (N - 1)`) for
any graph `G` on `Fin p` isomorphic to `Combinatorics.Grid.rectGridGraph N N`. -/
theorem rectGrid_params {p m N : ℕ} {G : SimpleGraph (Fin p)} [DecidableRel G.Adj]
    (hN : 1 ≤ N) (φ : G ≃g Combinatorics.Grid.rectGridGraph N N) (e : Fin m ≃ G.edgeFinset) :
    p = N * N ∧ kerDim (graphIncMatrix G e) = 1 ∧ G.maxDegree ≤ 4 ∧ m = 2 * N * (N - 1) := by
  obtain ⟨hp, hker, hdeg, hm⟩ :=
    boxPower_grid_params hN (φ.trans (rectGridGraphIsoBoxPower N)) e
  exact ⟨by simpa [sq] using hp, hker, hdeg, by simpa using hm⟩
/-- Structural parameters (`kerDim = 1`, `maxDegree ≤ 4`, `m = 2 * N * (N - 1)`) on the flattened
2D grid `Combinatorics.Grid.flatRectGridGraph`. -/
theorem flatRectGrid_params {m N : ℕ} (hN : 1 ≤ N)
    (e : Fin m ≃ (Combinatorics.Grid.flatRectGridGraph N N).edgeFinset) :
    kerDim (graphIncMatrix (Combinatorics.Grid.flatRectGridGraph N N) e) = 1 ∧
      (Combinatorics.Grid.flatRectGridGraph N N).maxDegree ≤ 4 ∧ m = 2 * N * (N - 1) := by
  obtain ⟨_, hker, hdeg, hm⟩ :=
    rectGrid_params hN (Combinatorics.Grid.rectGridIsoFlat N N).symm e
  exact ⟨hker, hdeg, hm⟩
/-- **Dimension-general grid lower bound:** for `1 ≤ r`, `2 ≤ N`, and
`φ : G ≃g boxPower r (pathGraph N)`, `1 / (√2 * r) ≤ invScalingFactor (graphIncMatrix G e)`. -/
theorem invScalingFactor_boxPower_ge {p m r N : ℕ} {G : SimpleGraph (Fin p)} [DecidableRel G.Adj]
    (hr : 1 ≤ r) (hN : 2 ≤ N) (φ : G ≃g SimpleGraph.boxPower r (SimpleGraph.pathGraph N))
    (e : Fin m ≃ G.edgeFinset) :
    1 / (Real.sqrt 2 * (r : ℝ)) ≤ invScalingFactor (graphIncMatrix G e) := by
  obtain ⟨hp_eq, _, _, hm_eq⟩ := boxPower_grid_params (by omega) φ e
  have hp2 : 2 ≤ p := hp_eq ▸ (pow_one 2).symm.le.trans
    ((Nat.pow_le_pow_left hN 1).trans (Nat.pow_le_pow_right (by omega) hr))
  have hpow_pos : 1 ≤ N ^ (r - 1) := Nat.one_le_pow _ _ (by omega)
  have hm_pos : 0 < m := hm_eq ▸ Nat.mul_pos (Nat.mul_pos hr hpow_pos) (by omega)
  have hm_le_nat : m ≤ r * (p - 1) := by
    have hsplit : N ^ r = N ^ (r - 1) * (N - 1) + N ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
      calc N ^ (r - 1) * N = N ^ (r - 1) * ((N - 1) + 1) := by rw [Nat.sub_add_cancel (by omega)]
        _ = N ^ (r - 1) * (N - 1) + N ^ (r - 1) := by ring
    rw [hm_eq, hp_eq, Nat.mul_assoc]; exact Nat.mul_le_mul_left r (by omega)
  have hm_le : (m : ℝ) ≤ (r : ℝ) * ((p : ℝ) - 1) := by
    have hcast : (m : ℝ) ≤ ((r * (p - 1) : ℕ) : ℝ) := Nat.cast_le.mpr hm_le_nat
    rwa [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at hcast
  have hconn : G.Connected := φ.connected_iff.mpr
    (SimpleGraph.boxPower_connected (SimpleGraph.connected_pathGraph.mpr (by omega)))
  have hhr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hhm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  refine le_trans ?_ (invScalingFactor_ge_of_connected hp2 hconn e)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.sqrt_nonneg 2]

/-! ### 3. Product Eigenbasis Column-Norm Formula & Upper Bounds for 2D and `r`-D Grids -/
private noncomputable def gridEigenvec {p r N : ℕ} {G : SimpleGraph (Fin p)}
    (φ : G ≃g SimpleGraph.boxPower r (SimpleGraph.pathGraph N)) (k : Fin r → Fin N) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun x : Fin p ↦ SimpleGraph.boxPowerPathLaplacianBasis r N k (φ x)
private noncomputable def gridEigenbasis {p r N : ℕ} {G : SimpleGraph (Fin p)}
    (φ : G ≃g SimpleGraph.boxPower r (SimpleGraph.pathGraph N)) :
    OrthonormalBasis (Fin r → Fin N) ℝ (EuclideanSpace ℝ (Fin p)) := by
  have horth : Orthonormal ℝ (gridEigenvec φ) := by
    rw [orthonormal_iff_ite]; intro k₁ k₂
    have h0 := (orthonormal_iff_ite.mp
      (SimpleGraph.boxPowerPathLaplacianBasis r N).orthonormal) k₁ k₂
    rw [PiLp.inner_apply] at h0 ⊢
    exact (Fintype.sum_equiv φ.toEquiv _ _ fun _ ↦ rfl).trans h0
  exact OrthonormalBasis.mk horth (horth.linearIndependent.span_eq_top_of_card_eq_finrank'
    (by rw [finrank_euclideanSpace, Fintype.card_congr φ.toEquiv])).ge
private lemma gridEigenbasis_apply {p r N : ℕ} {G : SimpleGraph (Fin p)}
    (φ : G ≃g SimpleGraph.boxPower r (SimpleGraph.pathGraph N)) (k : Fin r → Fin N) (x : Fin p) :
    gridEigenbasis φ k x = ∏ t : Fin r, SimpleGraph.pathLaplacianBasis N (k t) (φ x t) := by
  rw [gridEigenbasis, OrthonormalBasis.coe_mk, gridEigenvec, WithLp.ofLp_toLp,
    SimpleGraph.boxPowerPathLaplacianBasis_apply]
private lemma heig_gridEigenbasis {p m r N : ℕ} {G : SimpleGraph (Fin p)} [DecidableRel G.Adj]
    (φ : G ≃g SimpleGraph.boxPower r (SimpleGraph.pathGraph N)) (e : Fin m ≃ G.edgeFinset)
    (k : Fin r → Fin N) :
    ((graphIncMatrix G e)ᵀ * graphIncMatrix G e).toEuclideanLin (gridEigenbasis φ k) =
      (∑ t : Fin r, SimpleGraph.pathLaplacianEigenvalue N (k t)) • gridEigenbasis φ k := by
  let H := SimpleGraph.boxPower r (SimpleGraph.pathGraph N)
  have hlap : ∀ u v : Fin p, G.lapMatrix ℝ u v = H.lapMatrix ℝ (φ u) (φ v) := fun u v ↦ by
    by_cases huv : u = v
    · subst huv
      simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
        Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.of_apply, SimpleGraph.irrefl, ite_false,
        degree_eq_of_iso φ, H]
    · simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
        Matrix.sub_apply, Matrix.diagonal_apply_ne _ huv,
        Matrix.diagonal_apply_ne _ (φ.injective.ne huv), Matrix.of_apply, ← φ.map_rel_iff, H]
  rw [transpose_mul_graphIncMatrix_eq_lapMatrix]; ext x
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.smul_apply, smul_eq_mul, hlap]
  have hsum : (∑ y : Fin p, H.lapMatrix ℝ (φ x) (φ y) * gridEigenbasis φ k y) =
      (H.lapMatrix ℝ *ᵥ ⇑(SimpleGraph.boxPowerPathLaplacianBasis r N k)) (φ x) :=
    Fintype.sum_equiv φ.toEquiv _ _ fun y ↦ by
      rw [gridEigenbasis_apply, SimpleGraph.boxPowerPathLaplacianBasis_apply]; rfl
  rw [hsum, congrFun (SimpleGraph.lapMatrix_mulVec_boxPowerPathLaplacianBasis r N k) (φ x),
    Pi.smul_apply, smul_eq_mul, gridEigenbasis_apply, SimpleGraph.boxPowerPathLaplacianBasis_apply]

/-- **Exact tensor-product Laplacian eigenbasis formula for `‖pinvCol Γ j‖ ^ 2`** on an
`r`-dimensional grid (`appendix_proofs.tex` lines 413 & 457). -/
theorem norm_sq_pinvCol_boxPower_iso_eq {p m r N : ℕ} {G : SimpleGraph (Fin p)}
    [DecidableRel G.Adj] (φ : G ≃g SimpleGraph.boxPower r (SimpleGraph.pathGraph N))
    (e : Fin m ≃ G.edgeFinset) (j : Fin m) :
    ∃ (u v : Fin p) (i₀ : Fin r), u < v ∧ (e j).1 = s(u, v) ∧
      (SimpleGraph.pathGraph N).Adj (φ u i₀) (φ v i₀) ∧ (∀ t : Fin r, t ≠ i₀ → φ u t = φ v t) ∧
      ‖pinvCol (graphIncMatrix G e) j‖ ^ 2 =
        ∑ k ∈ Finset.univ.filter (fun k : Fin r → Fin N ↦ (k i₀).val ≠ 0),
          (∑ t : Fin r, SimpleGraph.pathLaplacianEigenvalue N (k t))⁻¹ ^ 2 *
            (SimpleGraph.pathLaplacianBasis N (k i₀) (φ u i₀) -
              SimpleGraph.pathLaplacianBasis N (k i₀) (φ v i₀)) ^ 2 *
            ∏ t ∈ Finset.univ.erase i₀, SimpleGraph.pathLaplacianBasis N (k t) (φ u t) ^ 2 := by
  obtain ⟨u, v, huv, hadj, hj⟩ := exists_eq_sym2_adj G e j
  obtain ⟨i₀, hadj₀, heq₀⟩ := SimpleGraph.boxPower_adj.mp (φ.map_rel_iff.mpr hadj)
  refine ⟨u, v, i₀, huv, hj, hadj₀, heq₀, ?_⟩
  rw [norm_sq_pinvCol_eq_sum_eigenbasis (graphIncMatrix G e) (gridEigenbasis φ) _
    (heig_gridEigenbasis φ e) j, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [graphIncMatrix_toEuclideanLin_apply G e _ huv hj, gridEigenbasis_apply, gridEigenbasis_apply,
    ← Finset.mul_prod_erase Finset.univ
      (fun t ↦ SimpleGraph.pathLaplacianBasis N (k t) (φ u t)) (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase Finset.univ
      (fun t ↦ SimpleGraph.pathLaplacianBasis N (k t) (φ v t)) (Finset.mem_univ i₀)]
  have hprod_eq : (∏ t ∈ Finset.univ.erase i₀, SimpleGraph.pathLaplacianBasis N (k t) (φ v t)) =
      ∏ t ∈ Finset.univ.erase i₀, SimpleGraph.pathLaplacianBasis N (k t) (φ u t) :=
    Finset.prod_congr rfl fun t ht ↦ by rw [heq₀ t (Finset.ne_of_mem_erase ht)]
  rw [hprod_eq, ← sub_mul, mul_pow, Finset.prod_pow]
  by_cases hk0 : (k i₀).val = 0
  · simp [hk0, SimpleGraph.pathLaplacianBasis_apply]
  · simp only [hk0, ne_eq, not_false_eq_true, ↓reduceIte]; ring
private def modeMax {r N : ℕ} (k : Fin r → Fin N) : ℕ :=
  Finset.univ.sup fun t : Fin r ↦ (k t).val
private lemma pathLaplacianBasis_sq_le {N : ℕ} (i x : Fin N) :
    SimpleGraph.pathLaplacianBasis N i x ^ 2 ≤ 2 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr x.pos
  rw [SimpleGraph.pathLaplacianBasis_apply]; split_ifs
  · rw [div_pow, one_pow, Real.sq_sqrt hN_pos.le]
    exact div_le_div_of_nonneg_right (by norm_num) hN_pos.le
  · rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact (mul_le_mul_of_nonneg_left (Real.cos_sq_le_one _) (by positivity)).trans_eq (mul_one _)
private lemma mode_term_le {r N : ℕ} (hr2 : 2 ≤ r) {i₀ : Fin r} {a b : Fin N}
    (hadj : (SimpleGraph.pathGraph N).Adj a b) (x : Fin r → Fin N)
    {k : Fin r → Fin N} (hk0 : (k i₀).val ≠ 0) :
    (∑ t : Fin r, SimpleGraph.pathLaplacianEigenvalue N (k t))⁻¹ ^ 2 *
      (SimpleGraph.pathLaplacianBasis N (k i₀) a - SimpleGraph.pathLaplacianBasis N (k i₀) b) ^ 2 *
      (∏ t ∈ Finset.univ.erase i₀, SimpleGraph.pathLaplacianBasis N (k t) (x t) ^ 2) ≤
    (2 / (N : ℝ)) ^ (r - 2) * (1 / (modeMax k : ℝ) ^ 2) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr a.pos
  obtain ⟨tmax, _, htmax⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨i₀, Finset.mem_univ i₀⟩ fun t : Fin r ↦ (k t).val
  let s : ℕ := modeMax k; have hs_eq : (k tmax).val = s := htmax.symm
  have hs_pos : 1 ≤ s := le_trans (Nat.pos_of_ne_zero hk0)
    (Finset.le_sup (f := fun t : Fin r ↦ (k t).val) (Finset.mem_univ i₀))
  have hs_lt : s < N := hs_eq ▸ (k tmax).isLt
  let Λ : ℝ := ∑ t : Fin r, SimpleGraph.pathLaplacianEigenvalue N (k t)
  have hli₀_le : SimpleGraph.pathLaplacianEigenvalue N (k i₀) ≤ Λ :=
    Finset.single_le_sum (fun t _ ↦ SimpleGraph.pathLaplacianEigenvalue_nonneg N (k t))
      (Finset.mem_univ i₀)
  have hls_le : SimpleGraph.pathLaplacianEigenvalue N s ≤ Λ := hs_eq ▸
    Finset.single_le_sum (fun t _ ↦ SimpleGraph.pathLaplacianEigenvalue_nonneg N (k t))
      (Finset.mem_univ tmax)
  have hjord : (s : ℝ) / (N : ℝ) ≤ Real.sin (Real.pi * (s : ℝ) / (2 * (N : ℝ))) := by
    simpa [show 2 / Real.pi * (Real.pi * (s : ℝ) / (2 * (N : ℝ))) = (s : ℝ) / (N : ℝ) by
      field_simp [Real.pi_pos.ne']] using Real.mul_le_sin
      (show (0 : ℝ) ≤ Real.pi * (s : ℝ) / (2 * (N : ℝ)) by positivity)
      ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr
        (by nlinarith [Real.pi_pos, show (s : ℝ) ≤ N from Nat.cast_le.mpr hs_lt.le]))
  have hs_rpos : (0 : ℝ) < s := Nat.cast_pos.mpr hs_pos
  have hls_ge : 4 * (s : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ SimpleGraph.pathLaplacianEigenvalue N s := by
    rw [SimpleGraph.pathLaplacianEigenvalue_def, show 4 * (s : ℝ) ^ 2 / (N : ℝ) ^ 2 =
      4 * ((s : ℝ) / (N : ℝ)) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hjord 2) (by norm_num)
  have hls_pos : 0 < SimpleGraph.pathLaplacianEigenvalue N s :=
    lt_of_lt_of_le (by positivity) hls_ge
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le hls_pos hls_le
  have hinv_le : Λ⁻¹ ^ 2 * SimpleGraph.pathLaplacianEigenvalue N (k i₀) ≤
      (N : ℝ) ^ 2 / (4 * (s : ℝ) ^ 2) := by
    calc Λ⁻¹ ^ 2 * SimpleGraph.pathLaplacianEigenvalue N (k i₀)
        ≤ Λ⁻¹ ^ 2 * Λ := mul_le_mul_of_nonneg_left hli₀_le (sq_nonneg _)
      _ = 1 / Λ := by field_simp [hΛ_pos.ne']
      _ ≤ 1 / (4 * (s : ℝ) ^ 2 / (N : ℝ) ^ 2) :=
          one_div_le_one_div_of_le (by positivity) (hls_ge.trans hls_le)
      _ = (N : ℝ) ^ 2 / (4 * (s : ℝ) ^ 2) := by field_simp
  have hprod_aux : ∀ A : Finset (Fin r),
      (∏ t ∈ A, SimpleGraph.pathLaplacianBasis N (k t) (x t) ^ 2) ≤ (2 / (N : ℝ)) ^ #A := fun A ↦ by
    induction A using Finset.induction with
    | empty => simp
    | insert t A ht ih =>
      rw [Finset.prod_insert ht, Finset.card_insert_of_notMem ht]
      conv_rhs => rw [pow_succ']
      exact mul_le_mul (pathLaplacianBasis_sq_le (k t) (x t)) ih
        (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  have hprod_le : (∏ t ∈ Finset.univ.erase i₀, SimpleGraph.pathLaplacianBasis N (k t) (x t) ^ 2) ≤
      (2 / (N : ℝ)) ^ (r - 1) := by
    simpa [Finset.card_erase_of_mem (Finset.mem_univ i₀)] using hprod_aux (Finset.univ.erase i₀)
  have hfac_nn : 0 ≤ Λ⁻¹ ^ 2 * ((2 / (N : ℝ)) * SimpleGraph.pathLaplacianEigenvalue N (k i₀)) :=
    mul_nonneg (sq_nonneg _)
      (mul_nonneg (by positivity) (SimpleGraph.pathLaplacianEigenvalue_nonneg N (k i₀)))
  calc Λ⁻¹ ^ 2 *
        (SimpleGraph.pathLaplacianBasis N (k i₀) a -
          SimpleGraph.pathLaplacianBasis N (k i₀) b) ^ 2 *
        (∏ t ∈ Finset.univ.erase i₀, SimpleGraph.pathLaplacianBasis N (k t) (x t) ^ 2)
      ≤ Λ⁻¹ ^ 2 * ((2 / (N : ℝ)) * SimpleGraph.pathLaplacianEigenvalue N (k i₀)) *
          (2 / (N : ℝ)) ^ (r - 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (sq_sub_pathLaplacianBasis_le (k i₀) a b hadj)
          (sq_nonneg _)) hprod_le (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _) hfac_nn
    _ = (2 / (N : ℝ)) ^ r * (Λ⁻¹ ^ 2 * SimpleGraph.pathLaplacianEigenvalue N (k i₀)) := by
        conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
        ring
    _ ≤ (2 / (N : ℝ)) ^ r * ((N : ℝ) ^ 2 / (4 * (s : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hinv_le (by positivity)
    _ = (2 / (N : ℝ)) ^ (r - 2) * (1 / (s : ℝ) ^ 2) := by
        conv_lhs => rw [show r = (r - 2) + 2 by omega, pow_add]
        field_simp [hN_pos.ne', hs_rpos.ne']; ring

private lemma succ_pow_sub_pow_le (r s : ℕ) : (s + 1) ^ r - s ^ r ≤ r * (s + 1) ^ (r - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rcases r with _ | r
    · simp
    · have hle : s ^ (r + 1) ≤ (s + 1) ^ (r + 1) := Nat.pow_le_pow_left (Nat.le_succ s) (r + 1)
      have hsplit : (s + 1) ^ (r + 2) - s ^ (r + 2) =
          (s + 1) ^ (r + 1) + s * ((s + 1) ^ (r + 1) - s ^ (r + 1)) := by
        rw [pow_succ (s + 1) (r + 1), pow_succ s (r + 1), Nat.mul_comm (s ^ (r + 1)) s,
          Nat.mul_sub_left_distrib]
        have h1 : s * s ^ (r + 1) ≤ s * (s + 1) ^ (r + 1) := Nat.mul_le_mul_left s hle
        have h2 : (s + 1) ^ (r + 1) * (s + 1) = (s + 1) ^ (r + 1) + s * (s + 1) ^ (r + 1) := by
          ring
        omega
      rw [hsplit, Nat.add_sub_cancel]
      calc (s + 1) ^ (r + 1) + s * ((s + 1) ^ (r + 1) - s ^ (r + 1))
          ≤ (s + 1) ^ (r + 1) + (s + 1) * ((r + 1) * (s + 1) ^ r) :=
            Nat.add_le_add_left (Nat.mul_le_mul (Nat.le_succ s) (by simpa using ih)) _
        _ = (r + 2) * (s + 1) ^ (r + 1) := by rw [pow_succ]; ring

private lemma card_modeMax_eq_le {r N s : ℕ} (hr1 : 1 ≤ r) (hs1 : 1 ≤ s) (hsN : s < N) :
    (#(Finset.univ.filter fun k : Fin r → Fin N ↦ modeMax k = s) : ℝ) ≤
      (r : ℝ) * 2 ^ (r - 1) * (s : ℝ) ^ (r - 1) := by
  let B : ℕ → Finset (Fin r → Fin N) := fun m ↦
    Finset.univ.filter fun k : Fin r → Fin N ↦ ∀ t : Fin r, (k t).val < m
  have hcardB : ∀ m : ℕ, m ≤ N → #(B m) = m ^ r := fun m hm ↦ by
    rw [show m ^ r = #(Finset.univ : Finset (Fin r → Fin m)) by simp [Fintype.card_fin]]
    symm
    exact Finset.card_bij (fun (g : Fin r → Fin m) _ t ↦ ⟨(g t).val, lt_of_lt_of_le (g t).isLt hm⟩)
      (fun g _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ↦ (g t).isLt⟩)
      (fun g₁ _ g₂ _ h ↦ funext fun t ↦ Fin.ext (by simpa [Fin.ext_iff] using congrFun h t))
      fun k hk ↦ ⟨fun t ↦ ⟨(k t).val, (Finset.mem_filter.mp hk).2 t⟩, Finset.mem_univ _,
        funext fun _ ↦ Fin.ext rfl⟩
  have hsubB : B s ⊆ B (s + 1) := fun k hk ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun t ↦ lt_trans ((Finset.mem_filter.mp hk).2 t) (Nat.lt_succ_self s)⟩
  have hsub_shell : (Finset.univ.filter fun k : Fin r → Fin N ↦ modeMax k = s) ⊆
      B (s + 1) \ B s := fun k hk ↦ by
    have hks : modeMax k = s := (Finset.mem_filter.mp hk).2
    obtain ⟨tmax, _, htmax⟩ := Finset.exists_mem_eq_sup Finset.univ
      ⟨⟨0, hr1⟩, Finset.mem_univ _⟩ fun t : Fin r ↦ (k t).val
    change modeMax k = (k tmax).val at htmax
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ↦
      Nat.lt_succ_of_le (hks ▸ Finset.le_sup (f := fun t : Fin r ↦ (k t).val)
        (Finset.mem_univ t))⟩, fun hBs ↦ ?_⟩
    have hlt := (Finset.mem_filter.mp hBs).2 tmax
    omega
  have hsdiff_add : #(B (s + 1) \ B s) + #(B s) = #(B (s + 1)) := by
    rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hsubB]
  have hcard_nat : #(Finset.univ.filter fun k : Fin r → Fin N ↦ modeMax k = s) ≤
      r * 2 ^ (r - 1) * s ^ (r - 1) := by
    have h1 := Finset.card_le_card hsub_shell
    rw [hcardB s hsN.le, hcardB (s + 1) hsN] at hsdiff_add
    have h2 : #(B (s + 1) \ B s) ≤ r * (s + 1) ^ (r - 1) := by
      have := succ_pow_sub_pow_le r s; omega
    exact h1.trans (h2.trans (by
      rw [Nat.mul_assoc, ← Nat.mul_pow]
      exact Nat.mul_le_mul_left r (Nat.pow_le_pow_left (by omega) (r - 1))))
  exact_mod_cast hcard_nat

private lemma norm_sq_pinvCol_le_shell_sum {p m r N : ℕ} {G : SimpleGraph (Fin p)}
    [DecidableRel G.Adj] (hr2 : 2 ≤ r)
    (φ : G ≃g SimpleGraph.boxPower r (SimpleGraph.pathGraph N))
    (e : Fin m ≃ G.edgeFinset) (j : Fin m) :
    ‖pinvCol (graphIncMatrix G e) j‖ ^ 2 ≤
      ∑ s ∈ Finset.Ico 1 N,
        (r : ℝ) * 2 ^ (r - 1) * (2 / (N : ℝ)) ^ (r - 2) * (s : ℝ) ^ (r - 1) *
          (1 / (s : ℝ) ^ 2) := by
  obtain ⟨u, v, i₀, _, _, hadj₀, _, hcol⟩ := norm_sq_pinvCol_boxPower_iso_eq φ e j
  rw [hcol]
  let S := Finset.univ.filter fun k : Fin r → Fin N ↦ (k i₀).val ≠ 0
  have hmaps : ∀ k ∈ S, modeMax k ∈ Finset.Ico 1 N := fun k hk ↦ by
    have hk0 : (k i₀).val ≠ 0 := (Finset.mem_filter.mp hk).2
    obtain ⟨tmax, _, htmax⟩ := Finset.exists_mem_eq_sup Finset.univ
      ⟨i₀, Finset.mem_univ i₀⟩ fun t : Fin r ↦ (k t).val
    change modeMax k = (k tmax).val at htmax
    have htmax_lt := (k tmax).isLt
    exact Finset.mem_Ico.mpr
      ⟨le_trans (Nat.pos_of_ne_zero hk0)
        (Finset.le_sup (f := fun t : Fin r ↦ (k t).val) (Finset.mem_univ i₀)), by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun s hs ↦ ?_
  rw [Finset.mem_Ico] at hs
  have hshell : ∑ k ∈ S with modeMax k = s,
      (∑ t : Fin r, SimpleGraph.pathLaplacianEigenvalue N (k t))⁻¹ ^ 2 *
        (SimpleGraph.pathLaplacianBasis N (k i₀) (φ u i₀) -
          SimpleGraph.pathLaplacianBasis N (k i₀) (φ v i₀)) ^ 2 *
        (∏ t ∈ Finset.univ.erase i₀, SimpleGraph.pathLaplacianBasis N (k t) (φ u t) ^ 2) ≤
      (#(S.filter fun k ↦ modeMax k = s) : ℝ) *
        ((2 / (N : ℝ)) ^ (r - 2) * (1 / (s : ℝ) ^ 2)) := by
    refine (Finset.sum_le_sum (g := fun _ ↦ (2 / (N : ℝ)) ^ (r - 2) * (1 / (s : ℝ) ^ 2))
      fun k hk ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    obtain ⟨hkS, hks⟩ := Finset.mem_filter.mp hk
    rw [← hks]; exact mode_term_le hr2 hadj₀ (φ u) (Finset.mem_filter.mp hkS).2
  have hcard : (#(S.filter fun k ↦ modeMax k = s) : ℝ) ≤
      (r : ℝ) * 2 ^ (r - 1) * (s : ℝ) ^ (r - 1) :=
    (Nat.cast_le.mpr (Finset.card_le_card fun k hk ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)).trans
      (card_modeMax_eq_le (by omega) hs.1 hs.2)
  exact hshell.trans ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring))

private lemma sum_inv_Ico_le_one_add_log {N : ℕ} (hN : 2 ≤ N) :
    ∑ s ∈ Finset.Ico 1 N, (1 / (s : ℝ)) ≤ 1 + Real.log (N : ℝ) := by
  have hstep : ∀ s : ℕ, 2 ≤ s → 1 / (s : ℝ) ≤ Real.log (s : ℝ) - Real.log ((s - 1 : ℕ) : ℝ) :=
    fun s hs ↦ by
      have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
      have hs1_pos : (0 : ℝ) < (s - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      have hrat : ((s - 1 : ℕ) : ℝ) / (s : ℝ) = -(1 / (s : ℝ)) + 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp; ring
      have hlog := Real.log_le_log (div_pos hs1_pos hs_pos)
        (hrat ▸ Real.add_one_le_exp (-(1 / (s : ℝ))))
      rw [Real.log_div hs1_pos.ne' hs_pos.ne', Real.log_exp] at hlog; linarith
  have hind : ∀ n : ℕ, 2 ≤ n →
      ∑ s ∈ Finset.Ico 1 n, (1 / (s : ℝ)) ≤ 1 + Real.log ((n - 1 : ℕ) : ℝ) :=
    Nat.le_induction (by simp) fun n hn ih ↦ by
      rw [Finset.sum_Ico_succ_top (by omega)]
      have h1 := hstep n hn
      simp only [Nat.add_sub_cancel]
      linarith
  have hmono : Real.log ((N - 1 : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (Nat.sub_le N 1))
  linarith [hind N hN]

/-- **Two-dimensional grid scaling bounds (`boxPower 2 (pathGraph N)` form):**
`1 / (2 √2) ≤ ρ(Γ) ≤ √6 √(log p)` (`2 ≤ N`). -/
theorem invScalingFactor_twoDimBoxPower_bounds {p m N : ℕ} {G : SimpleGraph (Fin p)}
    [DecidableRel G.Adj] (hN : 2 ≤ N)
    (φ : G ≃g SimpleGraph.boxPower 2 (SimpleGraph.pathGraph N)) (e : Fin m ≃ G.edgeFinset) :
    1 / (2 * Real.sqrt 2) ≤ invScalingFactor (graphIncMatrix G e) ∧
      invScalingFactor (graphIncMatrix G e) ≤ Real.sqrt 6 * Real.sqrt (Real.log (p : ℝ)) := by
  obtain ⟨hp_eq, _, _, _⟩ := boxPower_grid_params (by omega) φ e
  have hlow : 1 / (2 * Real.sqrt 2) ≤ invScalingFactor (graphIncMatrix G e) := by
    simpa [mul_comm] using invScalingFactor_boxPower_ge (by norm_num) hN φ e
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hexp : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hexp
    rw [one_div, Real.log_inv, Real.log_exp] at h; linarith
  have hp4 : (4 : ℝ) ≤ p := by
    have : 4 ≤ p := hp_eq ▸ Nat.pow_le_pow_left hN 2
    exact_mod_cast this
  have hlogp_ge_one : 1 ≤ Real.log (p : ℝ) := by
    have h4 : Real.log (4 : ℝ) ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) hp4
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow] at h4; push_cast at h4; linarith
  have hlogN : Real.log (N : ℝ) = (1 / 2 : ℝ) * Real.log (p : ℝ) := by
    have hp_cast : (p : ℝ) = (N : ℝ) ^ 2 := by exact_mod_cast hp_eq
    rw [hp_cast, Real.log_pow]; push_cast; ring
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := by linarith
  refine ⟨hlow, (invScalingFactor_le_iff (by positivity)).mpr fun j ↦ ?_⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (by norm_num),
    Real.sq_sqrt hlog_nn]
  refine (norm_sq_pinvCol_le_shell_sum le_rfl φ e j).trans ?_
  have hsimp : ∑ s ∈ Finset.Ico 1 N,
      ((2 : ℕ) : ℝ) * 2 ^ (2 - 1) * (2 / (N : ℝ)) ^ (2 - 2) * (s : ℝ) ^ (2 - 1) *
        (1 / (s : ℝ) ^ 2) = 4 * ∑ s ∈ Finset.Ico 1 N, (1 / (s : ℝ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by rw [Finset.mem_Ico] at hs; omega)
    norm_num; field_simp [hs0]
  rw [hsimp]
  nlinarith [sum_inv_Ico_le_one_add_log hN]

/-- **Lemma (`\label{lem:2-dim-rho}`, `theory.tex:110-112`):** for any graph `G` on `Fin p`
isomorphic to the `N × N` 2D grid `rectGridGraph N N` (`2 ≤ N`),
`1 / (2 √2) ≤ invScalingFactor (graphIncMatrix G e) ≤ √6 * √(log p)`. -/
theorem invScalingFactor_twoDimGrid_bounds {p m N : ℕ} {G : SimpleGraph (Fin p)}
    [DecidableRel G.Adj] (hN : 2 ≤ N)
    (φ : G ≃g Combinatorics.Grid.rectGridGraph N N) (e : Fin m ≃ G.edgeFinset) :
    1 / (2 * Real.sqrt 2) ≤ invScalingFactor (graphIncMatrix G e) ∧
      invScalingFactor (graphIncMatrix G e) ≤ Real.sqrt 6 * Real.sqrt (Real.log (p : ℝ)) :=
  invScalingFactor_twoDimBoxPower_bounds hN (φ.trans (rectGridGraphIsoBoxPower N)) e

/-- **Two-dimensional grid scaling bounds on `flatRectGridGraph N N` (`p = N * N`, `2 ≤ N`).** -/
theorem invScalingFactor_flatRectGrid_bounds {m N : ℕ} (hN : 2 ≤ N)
    (e : Fin m ≃ (Combinatorics.Grid.flatRectGridGraph N N).edgeFinset) :
    1 / (2 * Real.sqrt 2) ≤
      invScalingFactor (graphIncMatrix (Combinatorics.Grid.flatRectGridGraph N N) e) ∧
      invScalingFactor (graphIncMatrix (Combinatorics.Grid.flatRectGridGraph N N) e) ≤
        Real.sqrt 6 * Real.sqrt (Real.log ((N * N : ℕ) : ℝ)) :=
  invScalingFactor_twoDimBoxPower_bounds hN (flatRectGridGraphIsoBoxPower N) e

/-- **Lemma (`\label{lem:r-dim-rho}`, `theory.tex:139-143`):** for `3 ≤ r`, `2 ≤ N`, and any graph
`G` on `Fin p` isomorphic to `SimpleGraph.boxPower r (SimpleGraph.pathGraph N)`,
`1 / (√2 * r) ≤ invScalingFactor (graphIncMatrix G e) ≤ √(r * 4 ^ (r - 1) / 2)`. -/
theorem invScalingFactor_rDimGrid_bounds {p m r N : ℕ} {G : SimpleGraph (Fin p)}
    [DecidableRel G.Adj] (hr : 3 ≤ r) (hN : 2 ≤ N)
    (φ : G ≃g SimpleGraph.boxPower r (SimpleGraph.pathGraph N)) (e : Fin m ≃ G.edgeFinset) :
    1 / (Real.sqrt 2 * (r : ℝ)) ≤ invScalingFactor (graphIncMatrix G e) ∧
      invScalingFactor (graphIncMatrix G e) ≤ Real.sqrt ((r : ℝ) * 4 ^ (r - 1) / 2) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  refine ⟨invScalingFactor_boxPower_ge (by omega) hN φ e,
    (invScalingFactor_le_iff (Real.sqrt_nonneg _)).mpr fun j ↦ ?_⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  refine (norm_sq_pinvCol_le_shell_sum (by omega) φ e j).trans ?_
  have hterm : ∀ s ∈ Finset.Ico 1 N,
      (r : ℝ) * 2 ^ (r - 1) * (2 / (N : ℝ)) ^ (r - 2) * (s : ℝ) ^ (r - 1) * (1 / (s : ℝ) ^ 2) ≤
        ((r : ℝ) * 4 ^ (r - 1) / 2) * (1 / (N : ℝ)) := fun s hs ↦ by
    rw [Finset.mem_Ico] at hs
    have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hs_pow : (s : ℝ) ^ (r - 3) ≤ (N : ℝ) ^ (r - 3) :=
      pow_le_pow_left₀ (Nat.cast_nonneg s) (Nat.cast_le.mpr hs.2.le) (r - 3)
    have hpow2 : (2 : ℝ) ^ (r - 1) * (2 : ℝ) ^ (r - 2) = (4 : ℝ) ^ (r - 1) / 2 := by
      rw [← pow_add, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, eq_div_iff two_ne_zero,
        ← pow_succ, show (r - 1) + (r - 2) + 1 = 2 * (r - 1) by omega]
    calc (r : ℝ) * 2 ^ (r - 1) * (2 / (N : ℝ)) ^ (r - 2) * (s : ℝ) ^ (r - 1) * (1 / (s : ℝ) ^ 2)
        = (r : ℝ) * (2 ^ (r - 1) * 2 ^ (r - 2)) * ((s : ℝ) ^ (r - 3) / (N : ℝ) ^ (r - 2)) := by
          rw [div_pow, show r - 1 = (r - 3) + 2 by omega, pow_add]
          field_simp [hs0, hN_pos.ne']; ring
      _ ≤ (r : ℝ) * (4 ^ (r - 1) / 2) * ((N : ℝ) ^ (r - 3) / (N : ℝ) ^ (r - 2)) := by
          rw [hpow2]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs_pow (by positivity))
            (by positivity)
      _ = ((r : ℝ) * 4 ^ (r - 1) / 2) * (1 / (N : ℝ)) := by
          conv_lhs => rw [show r - 2 = (r - 3) + 1 by omega, pow_succ]
          field_simp [hN_pos.ne']
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hcard_le : ((N - 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr (Nat.sub_le N 1)
  calc ((N - 1 : ℕ) : ℝ) * (((r : ℝ) * 4 ^ (r - 1) / 2) * (1 / (N : ℝ)))
      ≤ (N : ℝ) * (((r : ℝ) * 4 ^ (r - 1) / 2) * (1 / (N : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = (r : ℝ) * 4 ^ (r - 1) / 2 := by field_simp [hN_pos.ne']

end Papers.arxiv_2211_00292
