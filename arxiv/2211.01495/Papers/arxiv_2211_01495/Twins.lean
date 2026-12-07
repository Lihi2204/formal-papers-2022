/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Connor Albright, Kimberly P. Hadaway, Ari
   Holcombe Pomerance, Joel Jeffries, Kate J. Lorenzen, Abigail K. Nix, "On the Edge Derivative
   of the Normalized Laplacian with Applications to Kemeny's Constant", arXiv:2211.01495v2,
   https://arxiv.org/abs/2211.01495. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.Twin
public import Papers.arxiv_2211_01495.SpectralStructure

import Mathlib.Algebra.Order.Star.Real

/-!
# Twin Vertices and Normalized Laplacian Edge Derivatives

Formalization of the connected (true) twin and non-adjacent (false) twin eigenvalue and edge
derivative theorems from Sections 2.1 and 2.3 of *On the Edge Derivative of the Normalized
Laplacian with Applications to Kemeny's Constant* (`arXiv:2211.01495v2`), under standard Lean
axioms:

1. **Connected (true) twins**: if `x` and `y` are adjacent twins (`G.IsTrueTwin x y`) of common
   degree `d = G.degree x`, then `μ = (d + 1) / d` is an eigenvalue of `G.normLapMatrix` with
   alternating unit eigenvector `(e_x - e_y) / √2`, its edge derivative with respect to `{x, y}`
   satisfies `G.normLapEdgeDeriv {s(x, y)} μ ≤ (k : ℝ)⁻¹ * ((d - 1) / d ^ 2)` where `k` is the
   multiplicity of `μ` (with equality when `k = 1`, maximized at `d = 2, k = 1` with value
   `1 / 4`), and every scalar `μ ≠ (d + 1) / d` satisfies `G.normLapEdgeDeriv {s(x, y)} μ ≤ 0`.
2. **Non-adjacent (false) twins**: if `x` and `y` are non-adjacent twins (`G.IsFalseTwin x y`) of
   common positive degree `d = G.degree x` (discharged automatically when `G.Connected`), then
   `1` is an eigenvalue of `G.normLapMatrix`, its edge derivative with respect to `{x, y}`
   satisfies `G.normLapEdgeDeriv {s(x, y)} 1 ≤ (k : ℝ)⁻¹ * d⁻¹` where `k` is the multiplicity of
   `1` (with equality `d⁻¹` when `k = 1`, maximized at `d = 1, k = 1` with value `1`), and every
   scalar `μ ≠ 1` satisfies `G.normLapEdgeDeriv {s(x, y)} μ ≤ 0`.
3. **Smooth simple-eigenpair branches and concrete witnesses**: analytical `HasDerivAt` curves for
   simple twin eigenvalues, together with concrete verifications on `⊤ : SimpleGraph (Fin 3)`,
   `⊤ : SimpleGraph (Fin 2)`, and `SimpleGraph.pathGraph 3`.

## Main declarations

- `Papers.arxiv_2211_01495.isTrueTwin_degree_eq`,
  `Papers.arxiv_2211_01495.eigenvalue_of_isTrueTwin`,
  `Papers.arxiv_2211_01495.normLapEdgeDeriv_isTrueTwin_le`,
  `Papers.arxiv_2211_01495.normLapEdgeDeriv_isTrueTwin_eq_of_finrank_eq_one`,
  `Papers.arxiv_2211_01495.normLapEdgeDeriv_isTrueTwin_le_quarter`,
  `Papers.arxiv_2211_01495.normLapEdgeDeriv_isTrueTwin_eq_quarter`,
  `Papers.arxiv_2211_01495.normLapEdgeDeriv_isTrueTwin_ne_le_zero`.
- `Papers.arxiv_2211_01495.isFalseTwin_degree_eq`,
  `Papers.arxiv_2211_01495.eigenvalue_one_of_isFalseTwin`,
  `Papers.arxiv_2211_01495.normLapEdgeDeriv_isFalseTwin_one_le`,
  `Papers.arxiv_2211_01495.normLapEdgeDeriv_isFalseTwin_one_eq_of_finrank_eq_one`,
  `Papers.arxiv_2211_01495.normLapEdgeDeriv_isFalseTwin_one_le_one`,
  `Papers.arxiv_2211_01495.normLapEdgeDeriv_isFalseTwin_ne_one_le_zero`.
- `Papers.arxiv_2211_01495.eigenvalue_one_of_connected_isFalseTwin`,
  `Papers.arxiv_2211_01495.normLapEdgeDeriv_isFalseTwin_one_le_of_connected`,
  `Papers.arxiv_2211_01495.normLapEdgeDeriv_isFalseTwin_one_eq_of_connected`,
  `Papers.arxiv_2211_01495.normLapEdgeDeriv_isFalseTwin_one_le_one_of_connected`,
  `Papers.arxiv_2211_01495.normLapEdgeDeriv_isFalseTwin_ne_one_le_zero_of_connected`.
- `Papers.arxiv_2211_01495.exists_hasDerivAt_isTrueTwin_of_finrank_eq_one`,
  `Papers.arxiv_2211_01495.exists_hasDerivAt_isFalseTwin_one_of_finrank_eq_one`,
  `Papers.arxiv_2211_01495.exists_hasDerivAt_isFalseTwin_one_of_connected`,
  `Papers.arxiv_2211_01495.top_fin_three_isTrueTwin_witness`,
  `Papers.arxiv_2211_01495.top_fin_two_isTrueTwin_simple_witness`,
  `Papers.arxiv_2211_01495.pathGraph_three_isFalseTwin_witness`.

## Source correspondence

- `main.tex`:
  - Section 2.1 twin definitions & Theorem `\ref{twins connected}` (lines 492–525):
    `isTrueTwin_degree_eq`, `eigenvalue_of_isTrueTwin`, `normLapEdgeDeriv_isTrueTwin_le`,
    `normLapEdgeDeriv_isTrueTwin_eq_of_finrank_eq_one`,
    `exists_hasDerivAt_isTrueTwin_of_finrank_eq_one`.
  - Section 2.1 extremal remark (`d = 2, k = 1` gives `1 / 4`, line 527):
    `normLapEdgeDeriv_isTrueTwin_le_quarter`, `normLapEdgeDeriv_isTrueTwin_eq_quarter`.
  - Corollary `\ref{cor: twins connected}` (lines 531–543):
    `normLapEdgeDeriv_isTrueTwin_ne_le_zero`.
  - Section 2.3 Theorem `\ref{twins non-adjacent}` (lines 705–730):
    `isFalseTwin_degree_eq`, `eigenvalue_one_of_isFalseTwin`,
    `normLapEdgeDeriv_isFalseTwin_one_le`,
    `normLapEdgeDeriv_isFalseTwin_one_eq_of_finrank_eq_one`,
    `eigenvalue_one_of_connected_isFalseTwin`,
    `normLapEdgeDeriv_isFalseTwin_one_le_of_connected`,
    `normLapEdgeDeriv_isFalseTwin_one_eq_of_connected`,
    `exists_hasDerivAt_isFalseTwin_one_of_finrank_eq_one`,
    `exists_hasDerivAt_isFalseTwin_one_of_connected`.
  - Section 2.3 extremal remark (`d = 1, k = 1` gives `1`, line 732):
    `normLapEdgeDeriv_isFalseTwin_one_le_one`,
    `normLapEdgeDeriv_isFalseTwin_one_le_one_of_connected`,
    `pathGraph_three_isFalseTwin_witness`.
  - Corollary `\ref{cor:twins iso}` (lines 734–746):
    `normLapEdgeDeriv_isFalseTwin_ne_one_le_zero`,
    `normLapEdgeDeriv_isFalseTwin_ne_one_le_zero_of_connected`.
-/

public section

noncomputable section

open Filter Finset Matrix Topology
open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2211_01495

/-! ### 1. Twin Degrees, Alternating Unit Vector, and Orthogonal Basis Decomposition -/

section TwinHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- Connected (true) twin vertices in a finite simple graph have equal degree. -/
theorem isTrueTwin_degree_eq {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (h : G.IsTrueTwin x y) : G.degree x = G.degree y := by
  classical
  have heq := (G.isTrueTwin_iff_insert_neighborFinset_eq).mp h |>.2
  have hx : x ∉ G.neighborFinset x := by simp
  have hy : y ∉ G.neighborFinset y := by simp
  have hcard := congrArg Finset.card heq
  rw [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hy,
    G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hcard
  omega

omit [DecidableEq V] in
/-- Non-adjacent (false) twin vertices in a finite simple graph have equal degree. -/
theorem isFalseTwin_degree_eq {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (h : G.IsFalseTwin x y) : G.degree x = G.degree y := by
  have heq := (G.isFalseTwin_iff_neighborFinset_eq).mp h |>.2
  rw [← G.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, heq]

omit [DecidableEq V] in
private lemma degree_pos_of_isTrueTwin {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (h : G.IsTrueTwin x y) : 0 < G.degree x := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨y, (G.mem_neighborFinset x y).mpr h.adj⟩

omit [DecidableEq V] in
private lemma degree_pos_of_connected_isFalseTwin {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {x y : V} (h : G.IsFalseTwin x y) : 0 < G.degree x := by
  have : Nontrivial V := ⟨⟨x, y, h.ne⟩⟩
  exact degree_pos_of_connected_nontrivial hconn x

private def twinAltVec (x y : V) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 fun z ↦
    if z = x then (Real.sqrt 2)⁻¹ else if z = y then -(Real.sqrt 2)⁻¹ else 0

omit [Fintype V] in
private lemma twinAltVec_apply (x y z : V) :
    (twinAltVec x y : EuclideanSpace ℝ V) z =
      if z = x then (Real.sqrt 2)⁻¹ else if z = y then -(Real.sqrt 2)⁻¹ else 0 :=
  rfl

private lemma sum_mul_twinAltVec {x y : V} (hxy : x ≠ y) (g : V → ℝ) :
    ∑ z : V, g z * twinAltVec x y z = (Real.sqrt 2)⁻¹ * (g x - g y) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x),
    ← Finset.add_sum_erase (Finset.univ.erase x) _
      (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩)]
  have hrest : ∑ z ∈ (Finset.univ.erase x).erase y, g z * twinAltVec x y z = 0 := by
    refine Finset.sum_eq_zero fun z hz ↦ ?_
    have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
    have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
    simp [twinAltVec_apply, hzx, hzy]
  rw [hrest, add_zero]
  simp only [twinAltVec_apply, ↓reduceIte, hxy.symm]
  ring

private lemma twinAltVec_norm {x y : V} (hxy : x ≠ y) : ‖twinAltVec x y‖ = 1 := by
  have hsum : ∑ z : V, ‖twinAltVec x y z‖ ^ 2 = 1 := by
    have hsq : ∀ z : V, ‖twinAltVec x y z‖ ^ 2 = twinAltVec x y z * twinAltVec x y z :=
      fun z ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
    simp_rw [hsq, sum_mul_twinAltVec hxy]
    simp only [twinAltVec_apply, ↓reduceIte, hxy.symm]
    have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne2]
    nlinarith [hs2]
  refine le_antisymm ?_ ?_
  all_goals
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [EuclideanSpace.norm_sq_eq, hsum, one_pow]

private lemma apply_eq_of_inner_twinAltVec_eq_zero {x y : V} (hxy : x ≠ y)
    {w : EuclideanSpace ℝ V} (hw : ⟪twinAltVec x y, w⟫_ℝ = 0) : w x = w y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    sum_mul_twinAltVec hxy] at hw
  have hne : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne'
  linarith [(mul_eq_zero.mp hw).resolve_left hne]

private lemma normLapMatrix_eq_of_areTwins {G : SimpleGraph V} [DecidableRel G.Adj] {x y z : V}
    (h : G.AreTwins x y) (hdeg : G.degree y = G.degree x) (hzx : z ≠ x) (hzy : z ≠ y) :
    G.normLapMatrix z x = G.normLapMatrix z y := by
  have hiff := h.adj_iff hzx hzy
  by_cases hadj : G.Adj z x
  · have hadjy : G.Adj z y := (hiff.mp hadj.symm).symm
    rw [SimpleGraph.normLapMatrix_apply_of_adj G hadj,
      SimpleGraph.normLapMatrix_apply_of_adj G hadjy, hdeg]
  · have hnadjy : ¬ G.Adj z y := fun hy ↦ hadj (hiff.mpr hy.symm).symm
    rw [SimpleGraph.normLapMatrix_apply_of_ne_not_adj G hzx hadj,
      SimpleGraph.normLapMatrix_apply_of_ne_not_adj G hzy hnadjy]

private lemma normLapMatrix_mulVec_twinAltVec_of_isTrueTwin {G : SimpleGraph V}
    [DecidableRel G.Adj] {x y : V} (h : G.IsTrueTwin x y) :
    G.normLapMatrix.toEuclideanLin (twinAltVec x y) =
      (((G.degree x : ℝ) + 1) / (G.degree x : ℝ)) • twinAltVec x y := by
  apply WithLp.ofLp_injective 2
  change G.normLapMatrix *ᵥ (twinAltVec x y : V → ℝ) =
    (((G.degree x : ℝ) + 1) / (G.degree x : ℝ)) • (twinAltVec x y : V → ℝ)
  have hd_eq : G.degree y = G.degree x := (isTrueTwin_degree_eq h).symm
  have hd_pos : 0 < G.degree x := degree_pos_of_isTrueTwin h
  have hd_r : (G.degree x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hsq : Real.sqrt ((G.degree x : ℝ) * (G.degree x : ℝ)) = G.degree x := by
    rw [← sq, Real.sqrt_sq (Nat.cast_nonneg _)]
  ext z
  simp only [Matrix.mulVec, dotProduct, sum_mul_twinAltVec h.ne, Pi.smul_apply, smul_eq_mul]
  by_cases hzx : z = x
  · subst hzx
    rw [SimpleGraph.normLapMatrix_apply_self_of_degree_pos G hd_pos,
      SimpleGraph.normLapMatrix_apply_of_adj G h.adj, hd_eq, hsq]
    simp only [twinAltVec_apply, ↓reduceIte]
    field_simp [hd_r]; ring
  · by_cases hzy : z = y
    · subst hzy
      rw [SimpleGraph.normLapMatrix_apply_of_adj G h.adj.symm,
        SimpleGraph.normLapMatrix_apply_self_of_degree_pos G (hd_eq ▸ hd_pos), hd_eq, hsq]
      simp only [twinAltVec_apply, hzx, ↓reduceIte]
      field_simp [hd_r]; ring
    · rw [normLapMatrix_eq_of_areTwins h.areTwins hd_eq hzx hzy, sub_self, mul_zero]
      simp [twinAltVec_apply, hzx, hzy]

private lemma normLapMatrix_mulVec_twinAltVec_of_isFalseTwin {G : SimpleGraph V}
    [DecidableRel G.Adj] {x y : V} (h : G.IsFalseTwin x y) (hpos : 0 < G.degree x) :
    G.normLapMatrix.toEuclideanLin (twinAltVec x y) = (1 : ℝ) • twinAltVec x y := by
  apply WithLp.ofLp_injective 2
  change G.normLapMatrix *ᵥ (twinAltVec x y : V → ℝ) = (1 : ℝ) • (twinAltVec x y : V → ℝ)
  have hd_eq : G.degree y = G.degree x := (isFalseTwin_degree_eq h).symm
  ext z
  simp only [Matrix.mulVec, dotProduct, sum_mul_twinAltVec h.ne, Pi.smul_apply, smul_eq_mul,
    one_mul]
  by_cases hzx : z = x
  · subst hzx
    rw [SimpleGraph.normLapMatrix_apply_self_of_degree_pos G hpos,
      SimpleGraph.normLapMatrix_apply_of_ne_not_adj G h.ne h.not_adj]
    simp [twinAltVec_apply]
  · by_cases hzy : z = y
    · subst hzy
      rw [SimpleGraph.normLapMatrix_apply_of_ne_not_adj G h.ne.symm (fun ha ↦ h.not_adj ha.symm),
        SimpleGraph.normLapMatrix_apply_self_of_degree_pos G (hd_eq ▸ hpos)]
      simp [twinAltVec_apply, hzx]
    · rw [normLapMatrix_eq_of_areTwins h.areTwins hd_eq hzx hzy, sub_self, mul_zero]
      simp [twinAltVec_apply, hzx, hzy]

omit [DecidableEq V] in
private lemma normLapEdgeDerivTerm_le_zero_of_apply_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    {v : V → ℝ} {x y : V} (hdeg : G.degree x = G.degree y) (hxy : v x = v y)
    {μ : ℝ} (hμ : 0 ≤ μ) :
    G.normLapEdgeDerivTerm v μ s(x, y) ≤ 0 := by
  rw [G.normLapEdgeDerivTerm_mk, hdeg, hxy]
  have hsq : Real.sqrt ((G.degree y : ℝ) * (G.degree y : ℝ)) = G.degree y := by
    rw [← sq, Real.sqrt_sq (Nat.cast_nonneg _)]
  rw [hsq]
  have heq : (1 - μ) * (v y ^ 2 / (G.degree y : ℝ) + v y ^ 2 / (G.degree y : ℝ)) -
      2 * (v y * v y) / (G.degree y : ℝ) =
      -μ * (2 * v y ^ 2 / (G.degree y : ℝ)) := by
    ring
  rw [heq]
  have hpos : 0 ≤ 2 * v y ^ 2 / (G.degree y : ℝ) := by positivity
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ) hpos

private lemma normLapEdgeDeriv_of_span_twinAltVec_plus_orthog (G : SimpleGraph V)
    [DecidableRel G.Adj] {x y : V} (hxy : x ≠ y) (hdeg : G.degree x = G.degree y)
    {μ : ℝ} (hμ : 0 ≤ μ)
    (hv_mem : twinAltVec x y ∈ Module.End.eigenspace G.normLapMatrix.toEuclideanLin μ) :
    let E_μ := Module.End.eigenspace G.normLapMatrix.toEuclideanLin μ
    let k := Module.finrank ℝ E_μ
    1 ≤ k ∧ ∃ w_sum : ℝ, w_sum ≤ 0 ∧
      G.normLapEdgeDeriv {s(x, y)} μ =
        (k : ℝ)⁻¹ * (G.normLapEdgeDerivTerm (twinAltVec x y) μ s(x, y) + w_sum) := by
  classical
  intro E_μ k
  let v₀ : E_μ := ⟨twinAltVec x y, hv_mem⟩
  have hv₀_norm : ‖v₀‖ = 1 := twinAltVec_norm hxy
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ by simp [h] at hv₀_norm
  have hk_pos : 1 ≤ k := by
    have hle : Module.finrank ℝ (Submodule.span ℝ {v₀}) ≤ Module.finrank ℝ E_μ :=
      Submodule.finrank_le (Submodule.span ℝ {v₀})
    rwa [finrank_span_singleton hv₀_ne] at hle
  refine ⟨hk_pos, ?_⟩
  let S₀ : Submodule ℝ E_μ := Submodule.span ℝ {v₀}
  let W : Submodule ℝ E_μ := S₀ᗮ
  have hW_dim : Module.finrank ℝ W = k - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal S₀
    rw [finrank_span_singleton hv₀_ne] at hadd
    change 1 + Module.finrank ℝ W = k at hadd
    omega
  let bW : OrthonormalBasis (Fin (k - 1)) ℝ W :=
    (stdOrthonormalBasis ℝ W).reindex (finCongr hW_dim)
  let f : Option (Fin (k - 1)) → E_μ := fun o ↦ match o with
    | none => v₀
    | some i => (bW i : E_μ)
  have hf_orth : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro a b
    rcases a with _ | i <;> rcases b with _ | j
    · simp [f, hv₀_norm]
    · simp only [f, reduceCtorEq, ↓reduceIte]
      exact (Submodule.mem_orthogonal S₀ (bW j).1).mp (bW j).2 v₀
        (Submodule.subset_span (Set.mem_singleton v₀))
    · simp only [f, reduceCtorEq, ↓reduceIte]
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal S₀ (bW i).1).mp (bW i).2 v₀
        (Submodule.subset_span (Set.mem_singleton v₀))
    · simp only [f, Option.some.injEq]
      exact orthonormal_iff_ite.mp bW.orthonormal i j
  have hf_span : ⊤ ≤ Submodule.span ℝ (Set.range f) := by
    apply le_of_eq
    symm
    apply Submodule.eq_top_of_finrank_eq
    have hcard : Fintype.card (Option (Fin (k - 1))) = k := by simp; omega
    rw [finrank_span_eq_card hf_orth.linearIndependent, hcard]
  let B : OrthonormalBasis (Option (Fin (k - 1))) ℝ E_μ := OrthonormalBasis.mk hf_orth hf_span
  have hEC : ∀ e' ∈ ({s(x, y)} : Finset (Sym2 V)), ¬ e'.IsDiag := fun e' he' ↦ by
    rw [Finset.mem_singleton] at he'; subst he'; simpa [Sym2.mk_isDiag_iff] using hxy
  rw [G.normLapEdgeDeriv_eq_orthonormalBasis {s(x, y)} hEC μ B]
  have hcard : (Fintype.card (Option (Fin (k - 1))) : ℝ) = (k : ℝ) := by
    norm_cast; simp; omega
  rw [hcard]
  simp only [Finset.sum_singleton]
  rw [Fintype.sum_option]
  refine ⟨∑ i : Fin (k - 1),
      G.normLapEdgeDerivTerm (B (some i) : EuclideanSpace ℝ V) μ s(x, y), ?_, ?_⟩
  · refine Finset.sum_nonpos fun i _ ↦ ?_
    have hB_eq : (B (some i) : E_μ) = (bW i : E_μ) := by
      simp [B, OrthonormalBasis.coe_mk, f]
    have hperp : ⟪twinAltVec x y, (B (some i) : EuclideanSpace ℝ V)⟫_ℝ = 0 := by
      change ⟪v₀, (B (some i) : E_μ)⟫_ℝ = 0
      rw [hB_eq]
      exact (Submodule.mem_orthogonal S₀ (bW i).1).mp (bW i).2 v₀
        (Submodule.subset_span (Set.mem_singleton v₀))
    exact normLapEdgeDerivTerm_le_zero_of_apply_eq G hdeg
      (apply_eq_of_inner_twinAltVec_eq_zero hxy hperp) hμ
  · simp [B, OrthonormalBasis.coe_mk, f, v₀]

private lemma normLapEdgeDeriv_le_zero_of_twinAltVec_eigenvector_ne (G : SimpleGraph V)
    [DecidableRel G.Adj] {x y : V} (hxy : x ≠ y) (hdeg : G.degree x = G.degree y)
    {ν μ : ℝ} (hne : μ ≠ ν)
    (hv₀ : G.normLapMatrix.toEuclideanLin (twinAltVec x y) = ν • twinAltVec x y) :
    G.normLapEdgeDeriv {s(x, y)} μ ≤ 0 := by
  classical
  let E_μ := Module.End.eigenspace G.normLapMatrix.toEuclideanLin μ
  by_cases hdim : Module.finrank ℝ E_μ = 0
  · exact le_of_eq (G.normLapEdgeDeriv_of_finrank_eq_zero {s(x, y)} hdim)
  have hne_bot : E_μ ≠ ⊥ := fun hbot ↦ hdim (by simp [hbot])
  have hμ_nn : 0 ≤ μ := (eigenvalue_nonneg_and_le_two_of_ne_bot G hne_bot).1
  let b : OrthonormalBasis (Fin (Module.finrank ℝ E_μ)) ℝ E_μ := stdOrthonormalBasis ℝ E_μ
  have hEC : ∀ e' ∈ ({s(x, y)} : Finset (Sym2 V)), ¬ e'.IsDiag := fun e' he' ↦ by
    rw [Finset.mem_singleton] at he'; subst he'; simpa [Sym2.mk_isDiag_iff] using hxy
  rw [G.normLapEdgeDeriv_eq_orthonormalBasis {s(x, y)} hEC μ b]
  refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
  rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_singleton _ _]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  have hsymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_normLapMatrix
  have hv_mem : (b i : EuclideanSpace ℝ V) ∈ E_μ := (b i).2
  rw [Module.End.mem_eigenspace_iff] at hv_mem
  have hperp : ⟪twinAltVec x y, (b i : EuclideanSpace ℝ V)⟫_ℝ = 0 := by
    have hmul : (ν - μ) * ⟪twinAltVec x y, (b i : EuclideanSpace ℝ V)⟫_ℝ = 0 := by
      calc (ν - μ) * ⟪twinAltVec x y, (b i : EuclideanSpace ℝ V)⟫_ℝ
          = ⟪ν • twinAltVec x y, (b i : EuclideanSpace ℝ V)⟫_ℝ -
              ⟪twinAltVec x y, μ • (b i : EuclideanSpace ℝ V)⟫_ℝ := by
            rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]; ring
        _ = ⟪G.normLapMatrix.toEuclideanLin (twinAltVec x y), (b i : EuclideanSpace ℝ V)⟫_ℝ -
              ⟪twinAltVec x y, G.normLapMatrix.toEuclideanLin (b i : EuclideanSpace ℝ V)⟫_ℝ := by
            rw [hv₀, hv_mem]
        _ = 0 := by rw [hsymm _ _, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne.symm)
  exact normLapEdgeDerivTerm_le_zero_of_apply_eq G hdeg
    (apply_eq_of_inner_twinAltVec_eq_zero hxy hperp) hμ_nn

end TwinHelpers

/-! ### 2. Connected (True) Twins -/

section ConnectedTwins

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma normLapEdgeDerivTerm_twinAltVec_of_isTrueTwin {G : SimpleGraph V}
    [DecidableRel G.Adj] {x y : V} (h : G.IsTrueTwin x y) :
    G.normLapEdgeDerivTerm (twinAltVec x y)
      (((G.degree x : ℝ) + 1) / (G.degree x : ℝ)) s(x, y) =
      ((G.degree x : ℝ) - 1) / (G.degree x : ℝ) ^ 2 := by
  have hdeg : G.degree x = G.degree y := isTrueTwin_degree_eq h
  have hd_pos : 0 < G.degree x := degree_pos_of_isTrueTwin h
  have hd_r : (G.degree x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  rw [G.normLapEdgeDerivTerm_mk, ← hdeg]
  have hsq : Real.sqrt ((G.degree x : ℝ) * (G.degree x : ℝ)) = G.degree x := by
    rw [← sq, Real.sqrt_sq (Nat.cast_nonneg _)]
  rw [hsq]
  simp only [twinAltVec_apply, ↓reduceIte, h.ne.symm]
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hd_r, hne2]
  nlinarith [hs2]

/-- If `x` and `y` are connected (true) twins of degree `d = G.degree x` in `G`, then
`(d + 1) / d` is an eigenvalue of `G.normLapMatrix` with nontrivial eigenspace. -/
theorem eigenvalue_of_isTrueTwin {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (h : G.IsTrueTwin x y) :
    Module.End.eigenspace G.normLapMatrix.toEuclideanLin
      (((G.degree x : ℝ) + 1) / (G.degree x : ℝ)) ≠ ⊥ := by
  have hne : twinAltVec x y ≠ 0 := fun hz ↦ by
    have := twinAltVec_norm h.ne
    simp [hz] at this
  have hmem : twinAltVec x y ∈ Module.End.eigenspace G.normLapMatrix.toEuclideanLin
      (((G.degree x : ℝ) + 1) / (G.degree x : ℝ)) :=
    Module.End.mem_eigenspace_iff.mpr (normLapMatrix_mulVec_twinAltVec_of_isTrueTwin h)
  exact (Submodule.ne_bot_iff _).mpr ⟨twinAltVec x y, hmem, hne⟩

/-- For connected (true) twins `x` and `y` of degree `d = G.degree x`, the normalized Laplacian
eigenvalue `μ = (d + 1) / d` has positive multiplicity `k ≥ 1` and its edge derivative with
respect to `{x, y}` satisfies `G.normLapEdgeDeriv {s(x, y)} μ ≤ (k : ℝ)⁻¹ * ((d - 1) / d ^ 2)`. -/
theorem normLapEdgeDeriv_isTrueTwin_le {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (h : G.IsTrueTwin x y) :
    let μ : ℝ := ((G.degree x : ℝ) + 1) / (G.degree x : ℝ)
    let k : ℕ := Module.finrank ℝ (Module.End.eigenspace G.normLapMatrix.toEuclideanLin μ)
    1 ≤ k ∧ G.normLapEdgeDeriv {s(x, y)} μ ≤
      (k : ℝ)⁻¹ * (((G.degree x : ℝ) - 1) / (G.degree x : ℝ) ^ 2) := by
  intro μ k
  have hμ_nn : 0 ≤ μ := by dsimp only [μ]; positivity
  have hmem : twinAltVec x y ∈ Module.End.eigenspace G.normLapMatrix.toEuclideanLin μ :=
    Module.End.mem_eigenspace_iff.mpr (normLapMatrix_mulVec_twinAltVec_of_isTrueTwin h)
  obtain ⟨hk, w_sum, hw_le, hform⟩ :=
    normLapEdgeDeriv_of_span_twinAltVec_plus_orthog G h.ne (isTrueTwin_degree_eq h) hμ_nn hmem
  refine ⟨hk, ?_⟩
  rw [hform, normLapEdgeDerivTerm_twinAltVec_of_isTrueTwin h]
  exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- When `(d + 1) / d` is a simple eigenvalue (`finrank = 1`) for connected (true) twins `x` and
`y` of degree `d = G.degree x`, its edge derivative with respect to `{x, y}` equals
`(d - 1) / d ^ 2`. -/
theorem normLapEdgeDeriv_isTrueTwin_eq_of_finrank_eq_one {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y : V} (h : G.IsTrueTwin x y)
    (hsimple : Module.finrank ℝ
      (Module.End.eigenspace G.normLapMatrix.toEuclideanLin
        (((G.degree x : ℝ) + 1) / (G.degree x : ℝ))) = 1) :
    G.normLapEdgeDeriv {s(x, y)} (((G.degree x : ℝ) + 1) / (G.degree x : ℝ)) =
      ((G.degree x : ℝ) - 1) / (G.degree x : ℝ) ^ 2 := by
  have hEC : ∀ e' ∈ ({s(x, y)} : Finset (Sym2 V)), ¬ e'.IsDiag := fun e' he' ↦ by
    rw [Finset.mem_singleton] at he'; subst he'; simpa [Sym2.mk_isDiag_iff] using h.ne
  rw [G.normLapEdgeDeriv_eq_simple {s(x, y)} hEC (normLapMatrix_mulVec_twinAltVec_of_isTrueTwin h)
    (twinAltVec_norm h.ne) hsimple, Finset.sum_singleton,
    normLapEdgeDerivTerm_twinAltVec_of_isTrueTwin h]

/-- For any connected (true) twins `x` and `y` in `G`, the edge derivative of the twin eigenvalue
`(d + 1) / d` with respect to `{x, y}` is at most `1 / 4`. -/
theorem normLapEdgeDeriv_isTrueTwin_le_quarter {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (h : G.IsTrueTwin x y) :
    G.normLapEdgeDeriv {s(x, y)} (((G.degree x : ℝ) + 1) / (G.degree x : ℝ)) ≤ 1 / 4 := by
  obtain ⟨hk, hle⟩ := normLapEdgeDeriv_isTrueTwin_le h
  refine hle.trans ?_
  let d : ℝ := (G.degree x : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr (degree_pos_of_isTrueTwin h)
  have hd_ge_one : 1 ≤ d := Nat.one_le_cast.mpr (degree_pos_of_isTrueTwin h)
  have hquarter : (d - 1) / d ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hd_pos) (by norm_num : (0 : ℝ) < 4)]
    nlinarith [sq_nonneg (d - 2)]
  have hnn : 0 ≤ (d - 1) / d ^ 2 := div_nonneg (by linarith) (sq_nonneg d)
  have hk_inv : ((Module.finrank ℝ (Module.End.eigenspace G.normLapMatrix.toEuclideanLin
      ((d + 1) / d)) : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hk)
  exact (mul_le_of_le_one_left hnn hk_inv).trans hquarter

/-- When connected (true) twins `x` and `y` have degree `2` and `3 / 2` is a simple eigenvalue of
`G.normLapMatrix`, the edge derivative `G.normLapEdgeDeriv {s(x, y)} (3 / 2)` attains the maximum
value `1 / 4`. -/
theorem normLapEdgeDeriv_isTrueTwin_eq_quarter {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (h : G.IsTrueTwin x y) (hdeg2 : G.degree x = 2)
    (hsimple : Module.finrank ℝ
      (Module.End.eigenspace G.normLapMatrix.toEuclideanLin (3 / 2)) = 1) :
    G.normLapEdgeDeriv {s(x, y)} (3 / 2) = 1 / 4 := by
  have hμ : (((G.degree x : ℝ) + 1) / (G.degree x : ℝ)) = 3 / 2 := by rw [hdeg2]; norm_num
  rw [← hμ, normLapEdgeDeriv_isTrueTwin_eq_of_finrank_eq_one h (hμ.symm ▸ hsimple), hdeg2]
  norm_num

/-- Smooth unit-norm eigenpair curve around `t = 0` for a simple connected-twin eigenvalue
`μ = (d + 1) / d`, with analytical derivative `(d - 1) / d ^ 2` along `{x, y}`. -/
theorem exists_hasDerivAt_isTrueTwin_of_finrank_eq_one {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y : V} (h : G.IsTrueTwin x y)
    (hsimple : Module.finrank ℝ
      (Module.End.eigenspace G.normLapMatrix.toEuclideanLin
        (((G.degree x : ℝ) + 1) / (G.degree x : ℝ))) = 1) :
    ∃ (lam : ℝ → ℝ) (v : ℝ → EuclideanSpace ℝ V),
      ContDiffAt ℝ (⊤ : ℕ∞) lam 0 ∧ ContDiffAt ℝ (⊤ : ℕ∞) v 0 ∧
      lam 0 = ((G.degree x : ℝ) + 1) / (G.degree x : ℝ) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ),
        (paramNormLapMatrix G {s(x, y)} t).toEuclideanLin (v t) = lam t • v t ∧ ‖v t‖ = 1) ∧
      HasDerivAt lam (((G.degree x : ℝ) - 1) / (G.degree x : ℝ) ^ 2) 0 := by
  have hsub : ({s(x, y)} : Finset (Sym2 V)) ⊆ G.edgeFinset := by
    intro e he
    rw [Finset.mem_singleton] at he
    subst he
    exact G.mem_edgeFinset.mpr h.adj
  obtain ⟨lam, v, hlam_sm, hv_sm, hlam0, _, hev, _, hderiv⟩ :=
    exists_hasDerivAt_simple_eigenvalue_of_subset_edgeFinset G hsub
      (normLapMatrix_mulVec_twinAltVec_of_isTrueTwin h) (twinAltVec_norm h.ne) hsimple
  rw [normLapEdgeDeriv_isTrueTwin_eq_of_finrank_eq_one h hsimple] at hderiv
  exact ⟨lam, v, hlam_sm, hv_sm, hlam0, hev, hderiv⟩

/-- For connected (true) twins `x` and `y` of degree `d = G.degree x` and any scalar
`μ ≠ (d + 1) / d`, the edge derivative `G.normLapEdgeDeriv {s(x, y)} μ` is nonpositive. -/
theorem normLapEdgeDeriv_isTrueTwin_ne_le_zero {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (h : G.IsTrueTwin x y) {μ : ℝ} (hμ : μ ≠ ((G.degree x : ℝ) + 1) / (G.degree x : ℝ)) :
    G.normLapEdgeDeriv {s(x, y)} μ ≤ 0 :=
  normLapEdgeDeriv_le_zero_of_twinAltVec_eigenvector_ne G h.ne (isTrueTwin_degree_eq h) hμ
    (normLapMatrix_mulVec_twinAltVec_of_isTrueTwin h)

end ConnectedTwins

/-! ### 3. Non-Adjacent (False) Twins: Positive-Degree and Connected-Graph Forms -/

section NonAdjacentTwins

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma normLapEdgeDerivTerm_twinAltVec_of_isFalseTwin {G : SimpleGraph V}
    [DecidableRel G.Adj] {x y : V} (h : G.IsFalseTwin x y) (hpos : 0 < G.degree x) :
    G.normLapEdgeDerivTerm (twinAltVec x y) 1 s(x, y) = (G.degree x : ℝ)⁻¹ := by
  have hdeg : G.degree x = G.degree y := isFalseTwin_degree_eq h
  have hd_r : (G.degree x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  rw [G.normLapEdgeDerivTerm_mk, ← hdeg]
  have hsq : Real.sqrt ((G.degree x : ℝ) * (G.degree x : ℝ)) = G.degree x := by
    rw [← sq, Real.sqrt_sq (Nat.cast_nonneg _)]
  rw [hsq, sub_self, zero_mul, zero_sub]
  simp only [twinAltVec_apply, ↓reduceIte, h.ne.symm]
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hd_r, hne2]
  nlinarith [hs2]

/-- If `x` and `y` are non-adjacent (false) twins in `G` with positive degree `0 < G.degree x`,
then `1` is an eigenvalue of `G.normLapMatrix` with nontrivial eigenspace. -/
theorem eigenvalue_one_of_isFalseTwin {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (h : G.IsFalseTwin x y) (hpos : 0 < G.degree x) :
    Module.End.eigenspace G.normLapMatrix.toEuclideanLin 1 ≠ ⊥ := by
  have hne : twinAltVec x y ≠ 0 := fun hz ↦ by
    have := twinAltVec_norm h.ne
    simp [hz] at this
  have hmem : twinAltVec x y ∈ Module.End.eigenspace G.normLapMatrix.toEuclideanLin 1 :=
    Module.End.mem_eigenspace_iff.mpr (normLapMatrix_mulVec_twinAltVec_of_isFalseTwin h hpos)
  exact (Submodule.ne_bot_iff _).mpr ⟨twinAltVec x y, hmem, hne⟩

/-- For non-adjacent (false) twins `x` and `y` of positive degree `d = G.degree x`, the normalized
Laplacian eigenvalue `1` has positive multiplicity `k ≥ 1` and its edge derivative with respect to
the non-edge `{x, y}` satisfies `G.normLapEdgeDeriv {s(x, y)} 1 ≤ (k : ℝ)⁻¹ * d⁻¹`. -/
theorem normLapEdgeDeriv_isFalseTwin_one_le {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (h : G.IsFalseTwin x y) (hpos : 0 < G.degree x) :
    let k : ℕ := Module.finrank ℝ (Module.End.eigenspace G.normLapMatrix.toEuclideanLin 1)
    1 ≤ k ∧ G.normLapEdgeDeriv {s(x, y)} 1 ≤ (k : ℝ)⁻¹ * (G.degree x : ℝ)⁻¹ := by
  intro k
  have hmem : twinAltVec x y ∈ Module.End.eigenspace G.normLapMatrix.toEuclideanLin 1 :=
    Module.End.mem_eigenspace_iff.mpr (normLapMatrix_mulVec_twinAltVec_of_isFalseTwin h hpos)
  obtain ⟨hk, w_sum, hw_le, hform⟩ :=
    normLapEdgeDeriv_of_span_twinAltVec_plus_orthog G h.ne (isFalseTwin_degree_eq h) zero_le_one
      hmem
  refine ⟨hk, ?_⟩
  rw [hform, normLapEdgeDerivTerm_twinAltVec_of_isFalseTwin h hpos]
  exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- When `1` is a simple eigenvalue (`finrank = 1`) for non-adjacent (false) twins `x` and `y` of
positive degree `d = G.degree x`, its edge derivative with respect to `{x, y}` equals `d⁻¹`. -/
theorem normLapEdgeDeriv_isFalseTwin_one_eq_of_finrank_eq_one {G : SimpleGraph V}
    [DecidableRel G.Adj] {x y : V} (h : G.IsFalseTwin x y) (hpos : 0 < G.degree x)
    (hsimple : Module.finrank ℝ (Module.End.eigenspace G.normLapMatrix.toEuclideanLin 1) = 1) :
    G.normLapEdgeDeriv {s(x, y)} 1 = (G.degree x : ℝ)⁻¹ := by
  have hEC : ∀ e' ∈ ({s(x, y)} : Finset (Sym2 V)), ¬ e'.IsDiag := fun e' he' ↦ by
    rw [Finset.mem_singleton] at he'; subst he'; simpa [Sym2.mk_isDiag_iff] using h.ne
  rw [G.normLapEdgeDeriv_eq_simple {s(x, y)} hEC
    (normLapMatrix_mulVec_twinAltVec_of_isFalseTwin h hpos) (twinAltVec_norm h.ne) hsimple,
    Finset.sum_singleton, normLapEdgeDerivTerm_twinAltVec_of_isFalseTwin h hpos]

/-- For non-adjacent (false) twins `x` and `y` of positive degree, the edge derivative of the twin
eigenvalue `1` with respect to `{x, y}` is at most `1`. -/
theorem normLapEdgeDeriv_isFalseTwin_one_le_one {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (h : G.IsFalseTwin x y) (hpos : 0 < G.degree x) :
    G.normLapEdgeDeriv {s(x, y)} 1 ≤ 1 := by
  obtain ⟨hk, hle⟩ := normLapEdgeDeriv_isFalseTwin_one_le h hpos
  refine hle.trans ?_
  have hk1 : ((Module.finrank ℝ
      (Module.End.eigenspace G.normLapMatrix.toEuclideanLin 1) : ℝ))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hk)
  have hd1 : (G.degree x : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hpos)
  exact (mul_le_of_le_one_left (inv_nonneg.mpr (Nat.cast_nonneg _)) hk1).trans hd1

/-- Smooth unit-norm eigenpair curve around `t = 0` for a simple non-adjacent-twin eigenvalue `1`
with positive twin degree `d = G.degree x`, having analytical derivative `d⁻¹` along `{x, y}`. -/
theorem exists_hasDerivAt_isFalseTwin_one_of_finrank_eq_one {G : SimpleGraph V}
    [DecidableRel G.Adj] {x y : V} (h : G.IsFalseTwin x y) (hpos : 0 < G.degree x)
    (hsimple : Module.finrank ℝ (Module.End.eigenspace G.normLapMatrix.toEuclideanLin 1) = 1) :
    ∃ (lam : ℝ → ℝ) (v : ℝ → EuclideanSpace ℝ V),
      ContDiffAt ℝ (⊤ : ℕ∞) lam 0 ∧ ContDiffAt ℝ (⊤ : ℕ∞) v 0 ∧
      lam 0 = 1 ∧
      (∀ᶠ t in 𝓝 (0 : ℝ),
        (paramNormLapMatrix G {s(x, y)} t).toEuclideanLin (v t) = lam t • v t ∧ ‖v t‖ = 1) ∧
      HasDerivAt lam (G.degree x : ℝ)⁻¹ 0 := by
  have hEC : ∀ e ∈ ({s(x, y)} : Finset (Sym2 V)), ¬ e.IsDiag := fun e he ↦ by
    rw [Finset.mem_singleton] at he; subst he; simpa [Sym2.mk_isDiag_iff] using h.ne
  have hdeg : ∀ u w : V, u ≠ w → s(u, w) ∈ ({s(x, y)} : Finset (Sym2 V)) → 0 < G.degree u := by
    intro u w _ hmem
    rw [Finset.mem_singleton, Sym2.eq_iff] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hpos
    · exact isFalseTwin_degree_eq h ▸ hpos
  obtain ⟨lam, v, hlam_sm, hv_sm, hlam0, _, hev, _, hderiv⟩ :=
    exists_hasDerivAt_simple_eigenvalue_paramNormLapMatrix G {s(x, y)} hEC hdeg
      (normLapMatrix_mulVec_twinAltVec_of_isFalseTwin h hpos) (twinAltVec_norm h.ne) hsimple
  rw [normLapEdgeDeriv_isFalseTwin_one_eq_of_finrank_eq_one h hpos hsimple] at hderiv
  exact ⟨lam, v, hlam_sm, hv_sm, hlam0, hev, hderiv⟩

/-- For non-adjacent (false) twins `x` and `y` with `0 < G.degree x` and any scalar `μ ≠ 1`, the
edge derivative `G.normLapEdgeDeriv {s(x, y)} μ` is nonpositive. -/
theorem normLapEdgeDeriv_isFalseTwin_ne_one_le_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y : V} (h : G.IsFalseTwin x y) (hpos : 0 < G.degree x) {μ : ℝ} (hμ : μ ≠ 1) :
    G.normLapEdgeDeriv {s(x, y)} μ ≤ 0 :=
  normLapEdgeDeriv_le_zero_of_twinAltVec_eigenvector_ne G h.ne (isFalseTwin_degree_eq h) hμ
    (normLapMatrix_mulVec_twinAltVec_of_isFalseTwin h hpos)

/-- On any connected finite simple graph `G` with non-adjacent (false) twins `x` and `y`, `1` is
an eigenvalue of `G.normLapMatrix` with nontrivial eigenspace. -/
theorem eigenvalue_one_of_connected_isFalseTwin {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {x y : V} (h : G.IsFalseTwin x y) :
    Module.End.eigenspace G.normLapMatrix.toEuclideanLin 1 ≠ ⊥ :=
  eigenvalue_one_of_isFalseTwin h (degree_pos_of_connected_isFalseTwin hconn h)

/-- On any connected finite simple graph `G` with non-adjacent (false) twins `x` and `y` of degree
`d = G.degree x`, the normalized Laplacian eigenvalue `1` has multiplicity `k ≥ 1` and satisfies
`G.normLapEdgeDeriv {s(x, y)} 1 ≤ (k : ℝ)⁻¹ * d⁻¹`. -/
theorem normLapEdgeDeriv_isFalseTwin_one_le_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {x y : V} (h : G.IsFalseTwin x y) :
    let k : ℕ := Module.finrank ℝ (Module.End.eigenspace G.normLapMatrix.toEuclideanLin 1)
    1 ≤ k ∧ G.normLapEdgeDeriv {s(x, y)} 1 ≤ (k : ℝ)⁻¹ * (G.degree x : ℝ)⁻¹ :=
  normLapEdgeDeriv_isFalseTwin_one_le h (degree_pos_of_connected_isFalseTwin hconn h)

/-- On any connected finite simple graph `G` with non-adjacent (false) twins `x` and `y` of degree
`d = G.degree x`, if `1` is a simple eigenvalue (`finrank = 1`) of `G.normLapMatrix`, then
`G.normLapEdgeDeriv {s(x, y)} 1 = d⁻¹`. -/
theorem normLapEdgeDeriv_isFalseTwin_one_eq_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {x y : V} (h : G.IsFalseTwin x y)
    (hsimple : Module.finrank ℝ (Module.End.eigenspace G.normLapMatrix.toEuclideanLin 1) = 1) :
    G.normLapEdgeDeriv {s(x, y)} 1 = (G.degree x : ℝ)⁻¹ :=
  normLapEdgeDeriv_isFalseTwin_one_eq_of_finrank_eq_one h
    (degree_pos_of_connected_isFalseTwin hconn h) hsimple

/-- On any connected finite simple graph `G` with non-adjacent (false) twins `x` and `y`, the edge
derivative `G.normLapEdgeDeriv {s(x, y)} 1` is at most `1`. -/
theorem normLapEdgeDeriv_isFalseTwin_one_le_one_of_connected {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {x y : V} (h : G.IsFalseTwin x y) :
    G.normLapEdgeDeriv {s(x, y)} 1 ≤ 1 :=
  normLapEdgeDeriv_isFalseTwin_one_le_one h (degree_pos_of_connected_isFalseTwin hconn h)

/-- Smooth unit-norm eigenpair curve around `t = 0` for a simple non-adjacent-twin eigenvalue `1`
on a connected finite simple graph `G`, with analytical derivative `(G.degree x : ℝ)⁻¹`. -/
theorem exists_hasDerivAt_isFalseTwin_one_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {x y : V} (h : G.IsFalseTwin x y)
    (hsimple : Module.finrank ℝ (Module.End.eigenspace G.normLapMatrix.toEuclideanLin 1) = 1) :
    ∃ (lam : ℝ → ℝ) (v : ℝ → EuclideanSpace ℝ V),
      ContDiffAt ℝ (⊤ : ℕ∞) lam 0 ∧ ContDiffAt ℝ (⊤ : ℕ∞) v 0 ∧
      lam 0 = 1 ∧
      (∀ᶠ t in 𝓝 (0 : ℝ),
        (paramNormLapMatrix G {s(x, y)} t).toEuclideanLin (v t) = lam t • v t ∧ ‖v t‖ = 1) ∧
      HasDerivAt lam (G.degree x : ℝ)⁻¹ 0 :=
  exists_hasDerivAt_isFalseTwin_one_of_finrank_eq_one h
    (degree_pos_of_connected_isFalseTwin hconn h) hsimple

/-- On any connected finite simple graph `G` with non-adjacent (false) twins `x` and `y` and any
scalar `μ ≠ 1`, the edge derivative `G.normLapEdgeDeriv {s(x, y)} μ` is nonpositive. -/
theorem normLapEdgeDeriv_isFalseTwin_ne_one_le_zero_of_connected {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {x y : V} (h : G.IsFalseTwin x y)
    {μ : ℝ} (hμ : μ ≠ 1) :
    G.normLapEdgeDeriv {s(x, y)} μ ≤ 0 :=
  normLapEdgeDeriv_isFalseTwin_ne_one_le_zero h (degree_pos_of_connected_isFalseTwin hconn h) hμ

end NonAdjacentTwins

/-! ### 4. Concrete Instantiations on Complete and Path Graphs -/

section ConcreteWitnesses

/-- On the complete graph `⊤ : SimpleGraph (Fin 3)`, vertices `0` and `1` are connected (true)
twins of degree `2`, `3 / 2` is an eigenvalue of `(⊤ : SimpleGraph (Fin 3)).normLapMatrix`, its
edge derivative along `{0, 1}` is bounded above by `1 / 4`, and the distinct eigenvalue `0` has
nonpositive edge derivative. -/
theorem top_fin_three_isTrueTwin_witness :
    let G : SimpleGraph (Fin 3) := ⊤
    G.IsTrueTwin 0 1 ∧
      G.degree 0 = 2 ∧
      Module.End.eigenspace G.normLapMatrix.toEuclideanLin (3 / 2) ≠ ⊥ ∧
      G.normLapEdgeDeriv {s(0, 1)} (3 / 2) ≤ 1 / 4 ∧
      G.normLapEdgeDeriv {s(0, 1)} 0 ≤ 0 := by
  dsimp only
  have htwin : (⊤ : SimpleGraph (Fin 3)).IsTrueTwin 0 1 :=
    SimpleGraph.isTrueTwin_top_iff.mpr (by decide)
  have hdeg : (⊤ : SimpleGraph (Fin 3)).degree 0 = 2 := by decide
  have hμ : (((⊤ : SimpleGraph (Fin 3)).degree (0 : Fin 3) : ℝ) + 1) /
      ((⊤ : SimpleGraph (Fin 3)).degree (0 : Fin 3) : ℝ) = 3 / 2 := by
    rw [hdeg]; norm_num
  refine ⟨htwin, hdeg, ?_, ?_, ?_⟩
  · rw [← hμ]; exact eigenvalue_of_isTrueTwin htwin
  · rw [← hμ]; exact normLapEdgeDeriv_isTrueTwin_le_quarter htwin
  · exact normLapEdgeDeriv_isTrueTwin_ne_le_zero htwin (by rw [hμ]; norm_num)

/-- On `⊤ : SimpleGraph (Fin 2)`, vertices `0` and `1` are connected (true) twins of degree `1`
with simple twin eigenvalue `2`, realizing the `k = 1` equality formula `(1 - 1) / 1 ^ 2 = 0`. -/
theorem top_fin_two_isTrueTwin_simple_witness :
    let G : SimpleGraph (Fin 2) := ⊤
    G.IsTrueTwin 0 1 ∧
      G.degree 0 = 1 ∧
      Module.finrank ℝ (Module.End.eigenspace G.normLapMatrix.toEuclideanLin 2) = 1 ∧
      G.normLapEdgeDeriv {s(0, 1)} 2 = 0 := by
  dsimp only
  have htwin : (⊤ : SimpleGraph (Fin 2)).IsTrueTwin 0 1 :=
    SimpleGraph.isTrueTwin_top_iff.mpr (by decide)
  have hdeg : (⊤ : SimpleGraph (Fin 2)).degree 0 = 1 := by decide
  have hconn : (⊤ : SimpleGraph (Fin 2)).Connected := SimpleGraph.connected_top
  have hbip : (⊤ : SimpleGraph (Fin 2)).IsBipartite :=
    ⟨SimpleGraph.Coloring.mk id fun {u v} hadj ↦ hadj⟩
  have hsimple : Module.finrank ℝ
      (Module.End.eigenspace (⊤ : SimpleGraph (Fin 2)).normLapMatrix.toEuclideanLin 2) = 1 :=
    (normLapEdgeDeriv_two_of_connected_bipartite hconn hbip htwin.adj).1
  have hμ : (((⊤ : SimpleGraph (Fin 2)).degree (0 : Fin 2) : ℝ) + 1) /
      ((⊤ : SimpleGraph (Fin 2)).degree (0 : Fin 2) : ℝ) = 2 := by
    rw [hdeg]; norm_num
  refine ⟨htwin, hdeg, hsimple, ?_⟩
  have heq := normLapEdgeDeriv_isTrueTwin_eq_of_finrank_eq_one htwin (hμ.symm ▸ hsimple)
  rw [hμ, hdeg] at heq
  norm_num at heq
  exact heq

/-- On the `3`-vertex path graph `SimpleGraph.pathGraph 3`, leaf vertices `0` and `2` are
non-adjacent (false) twins of degree `1` in a connected graph, the twin eigenvalue `1` is simple,
and `normLapEdgeDeriv_isFalseTwin_one_eq_of_connected` yields the extremal edge derivative `1`. -/
theorem pathGraph_three_isFalseTwin_witness :
    let G := SimpleGraph.pathGraph 3
    G.Connected ∧
      G.IsFalseTwin 0 2 ∧
      G.degree 0 = 1 ∧
      Module.finrank ℝ (Module.End.eigenspace G.normLapMatrix.toEuclideanLin 1) = 1 ∧
      G.normLapEdgeDeriv {s(0, 2)} 1 = 1 ∧
      G.normLapEdgeDeriv {s(0, 2)} 0 ≤ 0 := by
  dsimp only
  have hconn : (SimpleGraph.pathGraph 3).Connected :=
    SimpleGraph.connected_pathGraph.mpr (by decide)
  have htwin : (SimpleGraph.pathGraph 3).IsFalseTwin 0 2 := by decide
  have hdeg : (SimpleGraph.pathGraph 3).degree 0 = 1 := by decide
  have hsimple := SimpleGraph.finrank_eigenspace_normLapMatrix_pathGraph_three_one
  refine ⟨hconn, htwin, hdeg, hsimple, ?_, ?_⟩
  · rw [normLapEdgeDeriv_isFalseTwin_one_eq_of_connected hconn htwin hsimple, hdeg]
    norm_num
  · exact normLapEdgeDeriv_isFalseTwin_ne_one_le_zero_of_connected hconn htwin zero_ne_one

end ConcreteWitnesses

end Papers.arxiv_2211_01495
