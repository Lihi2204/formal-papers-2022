module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Marques Alves, "Projective splitting
   with backward, half-forward and proximal-Newton steps", arXiv:2208.10680v1,
   https://arxiv.org/abs/2208.10680. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2208_10680.BracketingProcedure
public import Papers.arxiv_2208_10680.IterateBoundedness

import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Weak Convergence of Projective Splitting with Backward, Half-Forward, and Proximal-Newton Steps

Weak cluster-point optimality via graph-subspace orthogonal projections, full primal-dual and
inner-loop weak convergence of the projective splitting algorithm with backward, half-forward, and
proximal-Newton steps, constructive existence of weakly convergent execution traces, and a concrete
infinite-dimensional three-block witness on $\ell^2(\mathbb{N}; \mathbb{R})$ under standard Lean
axioms:

1. **Weak cluster-point optimality**: every weak sequential cluster point $p^\infty$ of $(p^k)$
   belongs to the extended solution set $\mathcal{S}$, proved by decomposing the Minty pairing of
   $R \times S$ across the graph subspace $V = \mathrm{gra}(G)$ and its orthogonal complement
   $V^\perp$.
2. **Main weak convergence theorems**: weak convergence of $(p^k)$ to a unique Kuhn–Tucker point
   $\bar{p} = (\bar{z}, \bar{w}) \in \mathcal{S}$, weak convergence of $z^k \rightharpoonup
   \bar{z}$, $w_b^k \rightharpoonup \bar{w}_b$, $x_b^k \rightharpoonup G_b \bar{z}$, and
   $y_b^k \rightharpoonup \bar{w}_b$ across all blocks $b$, and unconditional existence of weakly
   convergent execution traces from arbitrary initial data $(z_0, w_0)$.
3. **Infinite-dimensional three-block witness**: concrete problem `l2ThreeBlockExample` on
   $\ell^2(\mathbb{N}; \mathbb{R})$ combining nontrivial maximal monotone, Lipschitz monotone,
   finite- and $\infty$-cocoercive, and active/inactive smooth operator blocks with non-identity
   coupling and non-stationary initial data firing the proximal-Newton and projection steps.

## Main declarations

* **Weak cluster-point membership and main convergence**:
  `AlgMainTrace.mem_extendedSolutionSet_of_isWeakSeqClusterPt`,
  `AlgMainTrace.weak_convergence`, `AlgMainTrace.weak_convergence_components`,
  `AlgMainTrace.existsUnique_weak_limit_full`, `exists_weakly_convergent_algMainTrace`.
* **Infinite-dimensional three-block witness on $\ell^2(\mathbb{N}; \mathbb{R})$**:
  `l2ThreeBlockExample`, `zero_mem_l2ThreeBlockExample_compositeZeroSet`, `l2ThreeBlockInitialZ`,
  `zero_notMem_l2ThreeBlockExample_blockT_some_zero`,
  `initial_notMem_l2ThreeBlockExample_extendedSolutionSet`,
  `exists_weakly_convergent_l2ThreeBlockExample_trace`.

## Source correspondence

Anchored to M. Marques Alves, *Projective splitting with backward, half-forward and proximal-Newton
steps*, `arXiv:2208.10680v1` (`main.tex`, Section 4):
* , , , ,
  , , , ,
  , , , ,
  , , , ,
  , , , :
  `AlgMainTrace.mem_extendedSolutionSet_of_isWeakSeqClusterPt`, `AlgMainTrace.weak_convergence`,
  `AlgMainTrace.weak_convergence_components`, `AlgMainTrace.existsUnique_weak_limit_full`,
  `exists_weakly_convergent_algMainTrace`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_10680

open Bornology Filter Set Topology
open scoped ENNReal InnerProductSpace NNReal

universe u

/-! ### 1. Weak-Topology and Orthogonal-Decomposition Helpers -/

section WeakHelpers

private theorem tendsto_finset_sum_zero {α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset α) {f : α → ℕ → E}
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ a ∈ s, f a k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private theorem tendsto_toWeakSpace_clm {α E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {l : Filter α} {u : α → E} {x : E}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) l (𝓝 (toWeakSpace ℝ E x))) :
    Tendsto (fun n ↦ toWeakSpace ℝ F (L (u n))) l (𝓝 (toWeakSpace ℝ F (L x))) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hu ⊢
  exact fun f ↦ hu (f.comp L)

private theorem tendsto_toWeakSpace_add_of_tendsto_zero {α E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter α} {d u : α → E} {x : E}
    (hd : Tendsto d l (𝓝 0))
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) l (𝓝 (toWeakSpace ℝ E x))) :
    Tendsto (fun n ↦ toWeakSpace ℝ E (d n + u n)) l (𝓝 (toWeakSpace ℝ E x)) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hu ⊢
  intro f
  have hfd : Tendsto (fun n ↦ f (d n)) l (𝓝 0) := by
    have hc := (f.continuous.tendsto 0).comp hd
    rwa [map_zero] at hc
  have hsum := hfd.add (hu f)
  rw [zero_add] at hsum
  exact hsum.congr fun n ↦ (map_add f (d n) (u n)).symm

private theorem tendsto_toWeakSpace_sub_const_left {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E) {u : ℕ → E} {x : E}
    (hu : Tendsto (fun j ↦ toWeakSpace ℝ E (u j)) atTop (𝓝 (toWeakSpace ℝ E x))) :
    Tendsto (fun j ↦ toWeakSpace ℝ E (c - u j)) atTop (𝓝 (toWeakSpace ℝ E (c - x))) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hu ⊢
  intro f
  have hsub := tendsto_const_nhds (x := f c).sub (hu f)
  rw [← map_sub f c x] at hsub
  exact hsub.congr fun j ↦ (map_sub f c (u j)).symm

private theorem tendsto_toWeakSpace_toLp_prod {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {u : ℕ → E} {v : ℕ → F} {u₀ : E} {v₀ : F}
    (hu : Tendsto (fun j ↦ toWeakSpace ℝ E (u j)) atTop (𝓝 (toWeakSpace ℝ E u₀)))
    (hv : Tendsto (fun j ↦ toWeakSpace ℝ F (v j)) atTop (𝓝 (toWeakSpace ℝ F v₀))) :
    Tendsto (fun j ↦ toWeakSpace ℝ (WithLp 2 (E × F)) (WithLp.toLp 2 (u j, v j)))
      atTop (𝓝 (toWeakSpace ℝ (WithLp 2 (E × F)) (WithLp.toLp 2 (u₀, v₀)))) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hp : Tendsto (fun j ↦ toWeakSpace ℝ (WeightedHilbertProd 1 E F) ⟨u j, v j⟩)
      atTop (𝓝 (toWeakSpace ℝ (WeightedHilbertProd 1 E F) ⟨u₀, v₀⟩)) :=
    tendsto_toWeakSpace_weightedHilbertProd_iff.mpr ⟨hu, hv⟩
  have hclm := tendsto_toWeakSpace_clm
    (weightedHilbertProdEquiv 1 E F).toLinearIsometry.toContinuousLinearMap hp
  have heq : ∀ a : E, ∀ b : F,
      (weightedHilbertProdEquiv 1 E F).toLinearIsometry.toContinuousLinearMap ⟨a, b⟩ =
        WithLp.toLp 2 (a, b) := fun a b ↦ by
    change weightedHilbertProdEquiv 1 E F ⟨a, b⟩ = WithLp.toLp 2 (a, b)
    rw [weightedHilbertProdEquiv_apply, Real.sqrt_one, one_smul]
  rw [heq u₀ v₀] at hclm
  exact hclm.congr fun j ↦ heq (u j) (v j)

private theorem tendsto_toLp_prod_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {u : ℕ → E} {v : ℕ → F}
    (hu : Tendsto u atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun k ↦ WithLp.toLp 2 (u k, v k)) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hu_sq : Tendsto (fun k ↦ ‖u k‖ ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hu).pow 2
  have hv_sq : Tendsto (fun k ↦ ‖v k‖ ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hv).pow 2
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp (by simpa using hu_sq.add hv_sq :
    Tendsto (fun k ↦ ‖u k‖ ^ 2 + ‖v k‖ ^ 2) atTop (𝓝 0))
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun k ↦ ?_
  dsimp only [Function.comp_def]
  rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 (u k, v k))), WithLp.prod_norm_sq_eq_of_L2]
  rfl

private theorem exists_norm_blockPair_le {ι : Type*} [Fintype ι]
    {H₀ : Type u} [NormedAddCommGroup H₀]
    {H : ι → Type u} [∀ i, NormedAddCommGroup (H i)]
    {f : ℕ → ∀ b : Option ι, BlockSpace H₀ H b}
    (hf : ∀ b : Option ι, IsBounded (range fun k ↦ f k b)) :
    ∃ M : ℝ, ∀ k : ℕ,
      ‖WithLp.toLp 2 (f k none, (WithLp.toLp 2 fun i : ι ↦ f k (some i) : PrimalSpace H))‖ ≤ M := by
  have hper : ∀ b : Option ι, ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ‖f k b‖ ≤ C := fun b ↦ by
    obtain ⟨C, hC_pos, hC⟩ := (hf b).exists_pos_norm_le
    exact ⟨C, hC_pos, fun k ↦ hC _ (mem_range_self k)⟩
  choose C _ hC using hper
  let R : ℝ := (C none) ^ 2 + ∑ i : ι, (C (some i)) ^ 2
  have hR_nn : 0 ≤ R := add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  refine ⟨√R, fun k ↦ (Real.le_sqrt (norm_nonneg _) hR_nn).mpr ?_⟩
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖f k none‖ ^ 2 + ‖(WithLp.toLp 2 fun i : ι ↦ f k (some i) : PrimalSpace H)‖ ^ 2 ≤ R
  rw [PiLp.norm_sq_eq_of_L2]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hC none k) 2)
    (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hC (some i) k) 2)

private theorem tendsto_inner_of_tendsto_toWeakSpace_of_tendsto {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : ℕ → E} {u₀ v₀ : E} {M : ℝ} (hM : ∀ j, ‖u j‖ ≤ M)
    (hu : Tendsto (fun j ↦ toWeakSpace ℝ E (u j)) atTop (𝓝 (toWeakSpace ℝ E u₀)))
    (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun j ↦ ⟪u j, v j⟫_ℝ) atTop (𝓝 ⟪u₀, v₀⟫_ℝ) := by
  have hdiff_zero : Tendsto (fun j ↦ ‖v j - v₀‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hv)
  have hrem : Tendsto (fun j ↦ ⟪u j, v j - v₀⟫_ℝ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun j ↦ ?_) (by simpa using hdiff_zero.const_mul (max M 0))
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm (u j) (v j - v₀)).trans
      (mul_le_mul_of_nonneg_right ((hM j).trans (le_max_left M 0)) (norm_nonneg _))
  have hweak : Tendsto (fun j ↦ ⟪u j, v₀⟫_ℝ) atTop (𝓝 ⟪u₀, v₀⟫_ℝ) := by
    simpa [real_inner_comm] using
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu) (innerSL ℝ v₀)
  have hadd := hrem.add hweak
  rw [zero_add] at hadd
  exact hadd.congr fun j ↦ by rw [← inner_add_right, sub_add_cancel]

private theorem inner_eq_starProjection_add_orthogonal {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V : Submodule ℝ E) [V.HasOrthogonalProjection] (x y : E) :
    ⟪x, y⟫_ℝ = ⟪V.starProjection x, V.starProjection y⟫_ℝ +
      ⟪Vᗮ.starProjection x, Vᗮ.starProjection y⟫_ℝ := by
  have hx := (Submodule.starProjection_add_starProjection_orthogonal (K := V) x).symm
  have hy := (Submodule.starProjection_add_starProjection_orthogonal (K := V) y).symm
  have horth₁ : ⟪V.starProjection x, Vᗮ.starProjection y⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal V _).mp (Submodule.starProjection_apply_mem Vᗮ y) _
      (Submodule.starProjection_apply_mem V x)
  have horth₂ : ⟪Vᗮ.starProjection x, V.starProjection y⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal V _).mp (Submodule.starProjection_apply_mem Vᗮ x) _
      (Submodule.starProjection_apply_mem V y)
  conv_lhs => rw [hx, hy]
  rw [inner_add_left, inner_add_right, inner_add_right, horth₁, horth₂]
  ring

private theorem starProjection_orthogonal_eq_zero_of_mem {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V : Submodule ℝ E) [V.HasOrthogonalProjection] {x : E} (hx : x ∈ V) :
    Vᗮ.starProjection x = 0 := by
  have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := V) x
  rw [Submodule.starProjection_eq_self_iff.mpr hx] at hsum
  exact add_eq_left.mp hsum

private theorem starProjection_eq_zero_of_mem_orthogonal {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V : Submodule ℝ E) [V.HasOrthogonalProjection] {x : E} (hx : x ∈ Vᗮ) :
    V.starProjection x = 0 := by
  have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := V) x
  rw [Submodule.starProjection_eq_self_iff.mpr hx] at hsum
  exact add_eq_right.mp hsum

end WeakHelpers

/-! ### 2. Weak Cluster-Point Membership and Main Weak Convergence Theorem -/

namespace AlgMainTrace

variable {ι : Type*} [Fintype ι]
  {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  {H : ι → Type u} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
  [∀ i, CompleteSpace (H i)]
  {P : CompositeInclusion H₀ H} {cfg : SplittingThresholds}

private theorem tendsto_components_of_tendsto_iterP (tr : AlgMainTrace P cfg)
    (hSol : P.compositeZeroSet.Nonempty) (hStep : StepBounds tr)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {pLim : ExtendedSpace cfg.γ H₀ H}
    (hlim : Tendsto (fun j ↦ toWeakSpace ℝ (ExtendedSpace cfg.γ H₀ H) (tr.iterP (φ j)))
      atTop (𝓝 (toWeakSpace ℝ (ExtendedSpace cfg.γ H₀ H) pLim))) :
    Tendsto (fun j ↦ toWeakSpace ℝ H₀ (tr.z (φ j))) atTop (𝓝 (toWeakSpace ℝ H₀ pLim.fst)) ∧
      Tendsto (fun j ↦ toWeakSpace ℝ (PrimalSpace H) (tr.w (φ j)))
        atTop (𝓝 (toWeakSpace ℝ (PrimalSpace H) pLim.snd)) ∧
      (∀ b : Option ι,
        Tendsto (fun j ↦ toWeakSpace ℝ (BlockSpace H₀ H b) (tr.blockW (φ j) b))
          atTop (𝓝 (toWeakSpace ℝ (BlockSpace H₀ H b) (P.blockDual pLim.snd b)))) ∧
      (∀ b : Option ι,
        Tendsto (fun j ↦ toWeakSpace ℝ (BlockSpace H₀ H b) (tr.x (φ j) b))
          atTop (𝓝 (toWeakSpace ℝ (BlockSpace H₀ H b) (P.blockG b pLim.fst)))) ∧
      (∀ b : Option ι,
        Tendsto (fun j ↦ toWeakSpace ℝ (BlockSpace H₀ H b) (tr.y (φ j) b))
          atTop (𝓝 (toWeakSpace ℝ (BlockSpace H₀ H b) (P.blockDual pLim.snd b)))) := by
  obtain ⟨hz', hw'⟩ := (tendsto_toWeakSpace_weightedHilbertProd_iff
    (p := fun j ↦ tr.iterP (φ j)) (q := pLim)).mp hlim
  have hz := hz'.congr fun j ↦ by rw [tr.iterP_fst]
  have hw := hw'.congr fun j ↦ by rw [tr.iterP_snd]
  have hw_coord :=
    (tendsto_toWeakSpace_piLp_iff (w := fun j ↦ tr.w (φ j)) (w₀ := pLim.snd)).mp hw
  have hblockW : ∀ b : Option ι,
      Tendsto (fun j ↦ toWeakSpace ℝ (BlockSpace H₀ H b) (tr.blockW (φ j) b))
        atTop (𝓝 (toWeakSpace ℝ (BlockSpace H₀ H b) (P.blockDual pLim.snd b))) := fun b ↦ by
    cases b with
    | some i =>
      rw [P.blockDual_some]
      exact (hw_coord i).congr fun j ↦ (tr.blockW_some (φ j) i).symm
    | none =>
      have hn := tendsto_toWeakSpace_clm (-P.couplingCLM.adjoint) hw
      rw [P.blockDual_none, P.lastDual_eq_neg_adjoint_couplingCLM]
      exact hn.congr fun j ↦ by
        rw [tr.blockW_none, P.lastDual_eq_neg_adjoint_couplingCLM, neg_apply]
  have hx : ∀ b : Option ι,
      Tendsto (fun j ↦ toWeakSpace ℝ (BlockSpace H₀ H b) (tr.x (φ j) b))
        atTop (𝓝 (toWeakSpace ℝ (BlockSpace H₀ H b) (P.blockG b pLim.fst))) := fun b ↦ by
    have hdiff := (tr.tendsto_x_sub_blockG_zero hSol hStep b).comp hφ
    exact (tendsto_toWeakSpace_add_of_tendsto_zero hdiff
      (tendsto_toWeakSpace_clm (P.blockG b) hz)).congr fun j ↦ by
      dsimp only [Function.comp_def]; rw [sub_add_cancel]
  have hy : ∀ b : Option ι,
      Tendsto (fun j ↦ toWeakSpace ℝ (BlockSpace H₀ H b) (tr.y (φ j) b))
        atTop (𝓝 (toWeakSpace ℝ (BlockSpace H₀ H b) (P.blockDual pLim.snd b))) := fun b ↦ by
    have hdiff := (tr.tendsto_y_sub_blockW_zero hSol hStep b).comp hφ
    exact (tendsto_toWeakSpace_add_of_tendsto_zero hdiff (hblockW b)).congr fun j ↦ by
      dsimp only [Function.comp_def]; rw [sub_add_cancel]
  exact ⟨hz, hw, hblockW, hx, hy⟩

private theorem neumann_three_point_ineq (tr : AlgMainTrace P cfg) (k : ℕ)
    {r u : H₀} {s v : PrimalSpace H}
    (hu : u ∈ P.blockT none r) (hv : ∀ i : ι, v i ∈ P.blockT (some i) (s i)) :
    0 ≤ ⟪WithLp.toLp 2 (r, s) -
          WithLp.toLp 2 (tr.x k none, (WithLp.toLp 2 fun i ↦ tr.x k (some i) : PrimalSpace H)),
        WithLp.toLp 2 (u, v) -
          WithLp.toLp 2 (tr.y k none, (WithLp.toLp 2 fun i ↦ tr.y k (some i) : PrimalSpace H))⟫_ℝ +
      ∑ b : Option ι, (4 : ℝ)⁻¹ * invBeta (P.β b) * ‖tr.x k b - P.blockG b (tr.z k)‖ ^ 2 := by
  have h_none : 0 ≤ ⟪r - tr.x k none, u - tr.y k none⟫_ℝ +
      (4 : ℝ)⁻¹ * invBeta (P.β none) * ‖tr.x k none - P.blockG none (tr.z k)‖ ^ 2 := by
    have hb := tr.inner_sub_le_quarter_invBeta_of_mem_A k none (P.mem_blockT_iff.mp hu)
    have hsub : tr.y k none - (P.B none r + P.C none r + P.D none r) -
        (u - (P.B none r + P.C none r + P.D none r)) = -(u - tr.y k none) := by abel
    rw [hsub, inner_neg_right] at hb; linarith
  have h_some : ∀ i : ι, 0 ≤ ⟪s i - tr.x k (some i), v i - tr.y k (some i)⟫_ℝ +
      (4 : ℝ)⁻¹ * invBeta (P.β (some i)) *
        ‖tr.x k (some i) - P.blockG (some i) (tr.z k)‖ ^ 2 := fun i ↦ by
    have hb := tr.inner_sub_le_quarter_invBeta_of_mem_A k (some i) (P.mem_blockT_iff.mp (hv i))
    have hsub : tr.y k (some i) -
        (P.B (some i) (s i) + P.C (some i) (s i) + P.D (some i) (s i)) -
        (v i - (P.B (some i) (s i) + P.C (some i) (s i) + P.D (some i) (s i))) =
        -(v i - tr.y k (some i)) := by abel
    rw [hsub, inner_neg_right] at hb; linarith
  have hsum_some := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ h_some i
  rw [Finset.sum_add_distrib] at hsum_some
  rw [WithLp.prod_inner_apply, Fintype.sum_option]
  change 0 ≤ (⟪r - tr.x k none, u - tr.y k none⟫_ℝ +
      ⟪s - (WithLp.toLp 2 fun i ↦ tr.x k (some i) : PrimalSpace H),
        v - (WithLp.toLp 2 fun i ↦ tr.y k (some i) : PrimalSpace H)⟫_ℝ) +
    ((4 : ℝ)⁻¹ * invBeta (P.β none) * ‖tr.x k none - P.blockG none (tr.z k)‖ ^ 2 +
      ∑ i : ι, (4 : ℝ)⁻¹ * invBeta (P.β (some i)) *
        ‖tr.x k (some i) - P.blockG (some i) (tr.z k)‖ ^ 2)
  rw [PiLp.inner_apply]
  change 0 ≤ (⟪r - tr.x k none, u - tr.y k none⟫_ℝ +
      ∑ i : ι, ⟪s i - tr.x k (some i), v i - tr.y k (some i)⟫_ℝ) + _
  linarith

/-- Every weak sequential cluster point $p^\infty$ of the primal-dual iterate sequence
$(p^k)_{k \in \mathbb{N}}$ belongs to the extended solution set $\mathcal{S}$. -/
theorem mem_extendedSolutionSet_of_isWeakSeqClusterPt (tr : AlgMainTrace P cfg)
    (hSol : P.compositeZeroSet.Nonempty) (hStep : StepBounds tr)
    {pInf : ExtendedSpace cfg.γ H₀ H} (hclus : IsWeakSeqClusterPt tr.iterP pInf) :
    pInf ∈ P.extendedSolutionSet cfg.γ := by
  rw [P.mem_extendedSolutionSet_iff_forall_inner_nonneg]
  intro r s u v hu hv
  obtain ⟨ψ, hψ, hlim⟩ := isWeakSeqClusterPt_iff.mp hclus
  obtain ⟨_, _, _, hx_weak, hy_weak⟩ :=
    tr.tendsto_components_of_tendsto_iterP hSol hStep hψ.tendsto_atTop hlim
  let rk : ℕ → H₀ := fun k ↦ tr.x k none
  let sk : ℕ → PrimalSpace H := fun k ↦ WithLp.toLp 2 fun i ↦ tr.x k (some i)
  let uk : ℕ → H₀ := fun k ↦ tr.y k none
  let vk : ℕ → PrimalSpace H := fun k ↦ WithLp.toLp 2 fun i ↦ tr.y k (some i)
  let zPair : WithLp 2 (H₀ × PrimalSpace H) := WithLp.toLp 2 (pInf.fst, P.couplingCLM pInf.fst)
  let wPair : WithLp 2 (H₀ × PrimalSpace H) :=
    WithLp.toLp 2 (-P.couplingCLM.adjoint pInf.snd, pInf.snd)
  have hr_weak : Tendsto (fun j ↦ toWeakSpace ℝ H₀ (rk (ψ j)))
      atTop (𝓝 (toWeakSpace ℝ H₀ pInf.fst)) := by
    have h0 := hx_weak none; rwa [P.blockG_none, ContinuousLinearMap.id_apply] at h0
  have hs_weak : Tendsto (fun j ↦ toWeakSpace ℝ (PrimalSpace H) (sk (ψ j)))
      atTop (𝓝 (toWeakSpace ℝ (PrimalSpace H) (P.couplingCLM pInf.fst))) :=
    (tendsto_toWeakSpace_piLp_iff (w := fun j ↦ sk (ψ j)) (w₀ := P.couplingCLM pInf.fst)).mpr
      fun i ↦ by have hi := hx_weak (some i); rwa [P.blockG_some, ← P.couplingCLM_apply] at hi
  have hu_weak : Tendsto (fun j ↦ toWeakSpace ℝ H₀ (uk (ψ j)))
      atTop (𝓝 (toWeakSpace ℝ H₀ (-P.couplingCLM.adjoint pInf.snd))) := by
    have h0 := hy_weak none
    rwa [P.blockDual_none, P.lastDual_eq_neg_adjoint_couplingCLM] at h0
  have hv_weak : Tendsto (fun j ↦ toWeakSpace ℝ (PrimalSpace H) (vk (ψ j)))
      atTop (𝓝 (toWeakSpace ℝ (PrimalSpace H) pInf.snd)) :=
    (tendsto_toWeakSpace_piLp_iff (w := fun j ↦ vk (ψ j)) (w₀ := pInf.snd)).mpr
      fun i ↦ by have hi := hy_weak (some i); rwa [P.blockDual_some] at hi
  let V := graphSubmodule P.couplingCLM
  let PV := V.starProjection
  let PVperp := Vᗮ.starProjection
  have hPV_ukvk_zero : Tendsto (fun k ↦ PV (WithLp.toLp 2 (uk k, vk k))) atTop (𝓝 0) := by
    have hsum_eq : ∀ k, uk k + P.couplingCLM.adjoint (vk k) = tr.vecV k := fun k ↦ by
      rw [P.couplingCLM_adjoint_apply, tr.vecV_def, add_comm]
    have hev := ((idAddAdjointCompEquiv P.couplingCLM).symm.continuous.tendsto 0).comp
      (tr.tendsto_vecV_zero hSol hStep)
    rw [map_zero] at hev
    have hGev := (P.couplingCLM.continuous.tendsto 0).comp hev
    rw [map_zero] at hGev
    refine (tendsto_toLp_prod_zero hev hGev).congr fun k ↦ ?_
    dsimp only [Function.comp_def, PV]
    rw [starProjection_graphSubmodule_apply, hsum_eq k]
  have hPVperp_rksk_zero : Tendsto (fun k ↦ PVperp (WithLp.toLp 2 (rk k, sk k))) atTop (𝓝 0) := by
    have hdiff_eq : ∀ k, P.couplingCLM (rk k) - sk k = -tr.vecU k := fun k ↦ by
      ext i
      rw [PiLp.sub_apply, P.couplingCLM_apply, PiLp.neg_apply, tr.vecU_apply]
      change P.G i (tr.x k none) - tr.x k (some i) = -(tr.x k (some i) - P.G i (tr.x k none))
      abel
    have hnegU : Tendsto (fun k ↦ -tr.vecU k) atTop (𝓝 0) := by
      simpa using (tr.tendsto_vecU_zero hSol hStep).neg
    have hev := ((idAddCompAdjointEquiv P.couplingCLM).symm.continuous.tendsto 0).comp hnegU
    rw [map_zero] at hev
    have hadj := (P.couplingCLM.adjoint.continuous.tendsto 0).comp hev
    rw [map_zero] at hadj
    have hneg_ev : Tendsto
        (fun k ↦ -((idAddCompAdjointEquiv P.couplingCLM).symm (-tr.vecU k))) atTop (𝓝 0) := by
      have h := hev.neg
      rwa [neg_zero] at h
    refine (tendsto_toLp_prod_zero hadj hneg_ev).congr fun k ↦ ?_
    dsimp only [Function.comp_def, PVperp]
    rw [starProjection_graphSubmodule_orthogonal_apply, hdiff_eq k]
  have hPV_rksk_weak := tendsto_toWeakSpace_clm PV (tendsto_toWeakSpace_toLp_prod hr_weak hs_weak)
  have hPVperp_ukvk_weak :=
    tendsto_toWeakSpace_clm PVperp (tendsto_toWeakSpace_toLp_prod hu_weak hv_weak)
  obtain ⟨Mx, hMx⟩ := exists_norm_blockPair_le (fun b ↦ tr.isBounded_range_x hSol hStep b)
  obtain ⟨My, hMy⟩ := exists_norm_blockPair_le (fun b ↦ tr.isBounded_range_y hSol hStep b)
  let rsPair := WithLp.toLp 2 (r, s)
  let uvPair := WithLp.toLp 2 (u, v)
  have hμ : Tendsto
      (fun j ↦ ⟪PV rsPair - PV (WithLp.toLp 2 (rk (ψ j), sk (ψ j))),
        PV uvPair - PV (WithLp.toLp 2 (uk (ψ j), vk (ψ j)))⟫_ℝ)
      atTop (𝓝 ⟪PV rsPair - PV zPair, PV uvPair⟫_ℝ) := by
    have hbnd : ∀ j, ‖PV rsPair - PV (WithLp.toLp 2 (rk (ψ j), sk (ψ j)))‖ ≤
        ‖PV rsPair‖ + ‖PV‖ * Mx := fun j ↦
      (norm_sub_le _ _).trans (add_le_add le_rfl
        ((PV.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hMx (ψ j)) (norm_nonneg PV))))
    have hs_sub : Tendsto (fun j ↦ PV uvPair - PV (WithLp.toLp 2 (uk (ψ j), vk (ψ j))))
        atTop (𝓝 (PV uvPair)) := by
      simpa using tendsto_const_nhds.sub (hPV_ukvk_zero.comp hψ.tendsto_atTop)
    exact tendsto_inner_of_tendsto_toWeakSpace_of_tendsto hbnd
      (tendsto_toWeakSpace_sub_const_left (PV rsPair) hPV_rksk_weak) hs_sub
  have hν : Tendsto
      (fun j ↦ ⟪PVperp rsPair - PVperp (WithLp.toLp 2 (rk (ψ j), sk (ψ j))),
        PVperp uvPair - PVperp (WithLp.toLp 2 (uk (ψ j), vk (ψ j)))⟫_ℝ)
      atTop (𝓝 ⟪PVperp rsPair, PVperp uvPair - PVperp wPair⟫_ℝ) := by
    have hbnd : ∀ j, ‖PVperp uvPair - PVperp (WithLp.toLp 2 (uk (ψ j), vk (ψ j)))‖ ≤
        ‖PVperp uvPair‖ + ‖PVperp‖ * My := fun j ↦
      (norm_sub_le _ _).trans (add_le_add le_rfl
        ((PVperp.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hMy (ψ j)) (norm_nonneg PVperp))))
    have hs_sub : Tendsto (fun j ↦ PVperp rsPair - PVperp (WithLp.toLp 2 (rk (ψ j), sk (ψ j))))
        atTop (𝓝 (PVperp rsPair)) := by
      simpa using tendsto_const_nhds.sub (hPVperp_rksk_zero.comp hψ.tendsto_atTop)
    have hcomm := tendsto_inner_of_tendsto_toWeakSpace_of_tendsto hbnd
      (tendsto_toWeakSpace_sub_const_left (PVperp uvPair) hPVperp_ukvk_weak) hs_sub
    rw [real_inner_comm (PVperp rsPair) (PVperp uvPair - PVperp wPair)] at hcomm
    exact hcomm.congr fun j ↦ real_inner_comm _ _
  have hη_eq : ⟪PV rsPair - PV zPair, PV uvPair⟫_ℝ +
      ⟪PVperp rsPair, PVperp uvPair - PVperp wPair⟫_ℝ = ⟪rsPair - zPair, uvPair - wPair⟫_ℝ := by
    have h1 := inner_eq_starProjection_add_orthogonal V (rsPair - zPair) (uvPair - wPair)
    have hPV_w0 : PV wPair = 0 := starProjection_eq_zero_of_mem_orthogonal V
      (toLp_neg_adjoint_mem_graphSubmodule_orthogonal P.couplingCLM pInf.snd)
    have hPVperp_z0 : PVperp zPair = 0 := starProjection_orthogonal_eq_zero_of_mem V
      (toLp_mem_graphSubmodule P.couplingCLM pInf.fst)
    change ⟪rsPair - zPair, uvPair - wPair⟫_ℝ =
      ⟪PV (rsPair - zPair), PV (uvPair - wPair)⟫_ℝ +
        ⟪PVperp (rsPair - zPair), PVperp (uvPair - wPair)⟫_ℝ at h1
    rw [map_sub, map_sub, map_sub, map_sub, hPV_w0, hPVperp_z0, sub_zero, sub_zero] at h1
    exact h1.symm
  have hmiranda : Tendsto
      (fun j ↦ ⟪rsPair - WithLp.toLp 2 (rk (ψ j), sk (ψ j)),
        uvPair - WithLp.toLp 2 (uk (ψ j), vk (ψ j))⟫_ℝ)
      atTop (𝓝 ⟪rsPair - zPair, uvPair - wPair⟫_ℝ) := by
    have hsum := hμ.add hν
    rw [hη_eq] at hsum
    refine hsum.congr fun j ↦ ?_
    have hnewt := inner_eq_starProjection_add_orthogonal V
      (rsPair - WithLp.toLp 2 (rk (ψ j), sk (ψ j)))
      (uvPair - WithLp.toLp 2 (uk (ψ j), vk (ψ j)))
    change ⟪rsPair - WithLp.toLp 2 (rk (ψ j), sk (ψ j)),
        uvPair - WithLp.toLp 2 (uk (ψ j), vk (ψ j))⟫_ℝ =
      ⟪PV (rsPair - WithLp.toLp 2 (rk (ψ j), sk (ψ j))),
        PV (uvPair - WithLp.toLp 2 (uk (ψ j), vk (ψ j)))⟫_ℝ +
      ⟪PVperp (rsPair - WithLp.toLp 2 (rk (ψ j), sk (ψ j))),
        PVperp (uvPair - WithLp.toLp 2 (uk (ψ j), vk (ψ j)))⟫_ℝ at hnewt
    rw [map_sub, map_sub, map_sub, map_sub] at hnewt
    exact hnewt.symm
  have hpen_zero : Tendsto
      (fun j ↦ ∑ b : Option ι,
        (4 : ℝ)⁻¹ * invBeta (P.β b) * ‖tr.x (ψ j) b - P.blockG b (tr.z (ψ j))‖ ^ 2)
      atTop (𝓝 0) := by
    have hfull : Tendsto
        (fun k ↦ ∑ b : Option ι,
          (4 : ℝ)⁻¹ * invBeta (P.β b) * ‖tr.x k b - P.blockG b (tr.z k)‖ ^ 2) atTop (𝓝 0) :=
      tendsto_finset_sum_zero Finset.univ fun b _ ↦ by
        have hn := tendsto_zero_iff_norm_tendsto_zero.mp
          (tr.tendsto_x_sub_blockG_zero hSol hStep b)
        simpa using (hn.pow 2).const_mul ((4 : ℝ)⁻¹ * invBeta (P.β b))
    exact hfull.comp hψ.tendsto_atTop
  have htotal := hmiranda.add hpen_zero
  rw [add_zero] at htotal
  exact neg_nonpos.mp (le_of_tendsto htotal.neg
    (Filter.Eventually.of_forall fun j ↦ neg_nonpos.mpr (tr.neumann_three_point_ineq (ψ j) hu hv)))

/-- Weak convergence of the projective splitting algorithm: when the composite zero set is nonempty
and `StepBounds` holds, $(p^k)_{k \in \mathbb{N}}$ converges weakly in $\boldsymbol{\mathcal{H}}$ to
a unique extended solution $\bar{p} \in \mathcal{S}$. -/
theorem weak_convergence (tr : AlgMainTrace P cfg)
    (hSol : P.compositeZeroSet.Nonempty) (hStep : StepBounds tr) :
    ∃! pBar : ExtendedSpace cfg.γ H₀ H,
      pBar ∈ P.extendedSolutionSet cfg.γ ∧
        Tendsto (fun k ↦ toWeakSpace ℝ (ExtendedSpace cfg.γ H₀ H) (tr.iterP k))
          atTop (𝓝 (toWeakSpace ℝ (ExtendedSpace cfg.γ H₀ H) pBar)) := by
  have h := (tr.toSepProjTrace hSol).existsUnique_tendsto_toWeakSpace fun z hz ↦ by
    rw [tr.toSepProjTrace_p hSol] at hz
    exact tr.mem_extendedSolutionSet_of_isWeakSeqClusterPt hSol hStep hz
  simpa only [tr.toSepProjTrace_p hSol] using h

/-- Componentwise optimality and weak convergence conclusions for any weak limit
$\bar{p} = (\bar{z}, \bar{w}) \in \mathcal{S}$ of $(p^k)_{k \in \mathbb{N}}$: primal zero-set
membership $\bar{z} \in \mathrm{zer}(\sum_b G_b^* T_b G_b)$, Kuhn–Tucker inclusions
$\bar{w}_b \in T_b(G_b \bar{z})$, and weak limits $z^k \rightharpoonup \bar{z}$,
$w_b^k \rightharpoonup \bar{w}_b$, $x_b^k \rightharpoonup G_b \bar{z}$, and
$y_b^k \rightharpoonup \bar{w}_b$ for all $b \in \mathrm{Option}\,\iota$. -/
theorem weak_convergence_components (tr : AlgMainTrace P cfg)
    (hStep : StepBounds tr) {pBar : ExtendedSpace cfg.γ H₀ H}
    (hpBar : pBar ∈ P.extendedSolutionSet cfg.γ)
    (htend : Tendsto (fun k ↦ toWeakSpace ℝ (ExtendedSpace cfg.γ H₀ H) (tr.iterP k))
      atTop (𝓝 (toWeakSpace ℝ (ExtendedSpace cfg.γ H₀ H) pBar))) :
    pBar.fst ∈ P.compositeZeroSet ∧
      (∀ b : Option ι, P.blockDual pBar.snd b ∈ P.blockT b (P.blockG b pBar.fst)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H₀ (tr.z k)) atTop (𝓝 (toWeakSpace ℝ H₀ pBar.fst)) ∧
      (∀ b : Option ι, Tendsto (fun k ↦ toWeakSpace ℝ (BlockSpace H₀ H b) (tr.blockW k b))
        atTop (𝓝 (toWeakSpace ℝ (BlockSpace H₀ H b) (P.blockDual pBar.snd b)))) ∧
      (∀ b : Option ι, Tendsto (fun k ↦ toWeakSpace ℝ (BlockSpace H₀ H b) (tr.x k b))
        atTop (𝓝 (toWeakSpace ℝ (BlockSpace H₀ H b) (P.blockG b pBar.fst)))) ∧
      (∀ b : Option ι, Tendsto (fun k ↦ toWeakSpace ℝ (BlockSpace H₀ H b) (tr.y k b))
        atTop (𝓝 (toWeakSpace ℝ (BlockSpace H₀ H b) (P.blockDual pBar.snd b)))) := by
  have hz_sol : pBar.fst ∈ P.compositeZeroSet :=
    (P.mem_compositeZeroSet_iff_exists_extendedSolutionSet cfg.γ pBar.fst).mpr ⟨pBar.snd, hpBar⟩
  obtain ⟨hz, _, hblockW, hx, hy⟩ :=
    tr.tendsto_components_of_tendsto_iterP ⟨pBar.fst, hz_sol⟩ hStep tendsto_id htend
  exact ⟨hz_sol, P.mem_extendedSolutionSet_iff.mp hpBar, hz, hblockW, hx, hy⟩

/-- Complete self-contained weak convergence theorem packaging unique Kuhn–Tucker limit existence
and all primal, dual, and inner-loop block weak limits of $(p^k)$, $(z^k)$, $(w_b^k)$, $(x_b^k)$,
and $(y_b^k)$. -/
theorem existsUnique_weak_limit_full (tr : AlgMainTrace P cfg)
    (hSol : P.compositeZeroSet.Nonempty) (hStep : StepBounds tr) :
    ∃! pBar : ExtendedSpace cfg.γ H₀ H,
      pBar ∈ P.extendedSolutionSet cfg.γ ∧
        pBar.fst ∈ P.compositeZeroSet ∧
        (∀ b : Option ι, P.blockDual pBar.snd b ∈ P.blockT b (P.blockG b pBar.fst)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ (ExtendedSpace cfg.γ H₀ H) (tr.iterP k))
          atTop (𝓝 (toWeakSpace ℝ (ExtendedSpace cfg.γ H₀ H) pBar)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H₀ (tr.z k)) atTop (𝓝 (toWeakSpace ℝ H₀ pBar.fst)) ∧
        (∀ b : Option ι, Tendsto (fun k ↦ toWeakSpace ℝ (BlockSpace H₀ H b) (tr.blockW k b))
          atTop (𝓝 (toWeakSpace ℝ (BlockSpace H₀ H b) (P.blockDual pBar.snd b)))) ∧
        (∀ b : Option ι, Tendsto (fun k ↦ toWeakSpace ℝ (BlockSpace H₀ H b) (tr.x k b))
          atTop (𝓝 (toWeakSpace ℝ (BlockSpace H₀ H b) (P.blockG b pBar.fst)))) ∧
        (∀ b : Option ι, Tendsto (fun k ↦ toWeakSpace ℝ (BlockSpace H₀ H b) (tr.y k b))
          atTop (𝓝 (toWeakSpace ℝ (BlockSpace H₀ H b) (P.blockDual pBar.snd b)))) := by
  refine (existsUnique_congr fun pBar ↦ ?_).mp (tr.weak_convergence hSol hStep)
  exact ⟨fun ⟨hpBar, htend⟩ ↦
    let ⟨hz_sol, hKT, hz, hblockW, hx, hy⟩ := tr.weak_convergence_components hStep hpBar htend
    ⟨hpBar, hz_sol, hKT, htend, hz, hblockW, hx, hy⟩,
    fun ⟨hpBar, _, _, htend, _, _, _, _⟩ ↦ ⟨hpBar, htend⟩⟩

end AlgMainTrace

/-- End-to-end constructive weak convergence theorem: for any composite inclusion problem `P` with
nonempty zero set, threshold parameters `cfg`, and initial primal-dual pair $(z_0, w_0)$, there
exists an execution trace `tr : AlgMainTrace P cfg` starting at $(z_0, w_0)$ with uniform
`StepBounds` whose iterates $(p^k)$, $(z^k)$, $(w_b^k)$, $(x_b^k)$, and $(y_b^k)$ converge weakly
to a unique Kuhn–Tucker solution $\bar{p} \in \mathcal{S}$. -/
theorem exists_weakly_convergent_algMainTrace
    {ι : Type*} [Fintype ι]
    {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    {H : ι → Type u} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    [∀ i, CompleteSpace (H i)]
    (P : CompositeInclusion H₀ H) (cfg : SplittingThresholds)
    (hSol : P.compositeZeroSet.Nonempty) (z₀ : H₀) (w₀ : PrimalSpace H) :
    ∃ tr : AlgMainTrace P cfg,
      tr.z 0 = z₀ ∧ tr.w 0 = w₀ ∧ Nonempty (StepBounds tr) ∧
        ∃! pBar : ExtendedSpace cfg.γ H₀ H,
          pBar ∈ P.extendedSolutionSet cfg.γ ∧
            pBar.fst ∈ P.compositeZeroSet ∧
            (∀ b : Option ι, P.blockDual pBar.snd b ∈ P.blockT b (P.blockG b pBar.fst)) ∧
            Tendsto (fun k ↦ toWeakSpace ℝ (ExtendedSpace cfg.γ H₀ H) (tr.iterP k))
              atTop (𝓝 (toWeakSpace ℝ (ExtendedSpace cfg.γ H₀ H) pBar)) ∧
            Tendsto (fun k ↦ toWeakSpace ℝ H₀ (tr.z k)) atTop (𝓝 (toWeakSpace ℝ H₀ pBar.fst)) ∧
            (∀ b : Option ι, Tendsto (fun k ↦ toWeakSpace ℝ (BlockSpace H₀ H b) (tr.blockW k b))
              atTop (𝓝 (toWeakSpace ℝ (BlockSpace H₀ H b) (P.blockDual pBar.snd b)))) ∧
            (∀ b : Option ι, Tendsto (fun k ↦ toWeakSpace ℝ (BlockSpace H₀ H b) (tr.x k b))
              atTop (𝓝 (toWeakSpace ℝ (BlockSpace H₀ H b) (P.blockG b pBar.fst)))) ∧
            (∀ b : Option ι, Tendsto (fun k ↦ toWeakSpace ℝ (BlockSpace H₀ H b) (tr.y k b))
              atTop (𝓝 (toWeakSpace ℝ (BlockSpace H₀ H b) (P.blockDual pBar.snd b)))) := by
  obtain ⟨tr, hz₀, hw₀, ⟨hStep⟩⟩ := exists_algMainTrace_with_stepBounds P cfg z₀ w₀
  exact ⟨tr, hz₀, hw₀, ⟨hStep⟩, tr.existsUnique_weak_limit_full hSol hStep⟩

/-! ### 3. Infinite-Dimensional Three-Block Witness on $\ell^2(\mathbb{N}; \mathbb{R})$ -/

section InfiniteDimWitness

private theorem isExtCocoercive_one_id {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IsExtCocoercive (1 : ℝ≥0∞) (id : E → E) := by
  change IsExtCocoercive ((1 : ℝ≥0) : ℝ≥0∞) (id : E → E)
  rw [isExtCocoercive_coe_iff, isCocoercive_iff]
  intro x y; simp

private theorem lipschitzWith_fderiv_id {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    LipschitzWith 1 (fderiv ℝ (id : E → E)) := by
  have hf : fderiv ℝ (id : E → E) = fun _ ↦ ContinuousLinearMap.id ℝ E := by ext x; simp
  rw [hf]; exact (LipschitzWith.const _).weaken zero_le_one

/-- Concrete three-block (`ι = Fin 2`) infinite-dimensional composite monotone inclusion problem on
$\ell^2(\mathbb{N}; \mathbb{R})$ with non-identity coupling $G_0 = 2 I$, $G_1 = I$, maximal
monotone $A_b = \mathrm{id}$, $1$-Lipschitz monotone $B_b = \mathrm{id}$, mixed finite and infinite
cocoercivity ($\beta_{\mathrm{some}\,0} = 1$ with $C_{\mathrm{some}\,0} = \mathrm{id}$ and
$\beta_{\mathrm{none}} = \beta_{\mathrm{some}\,1} = \infty$ with $C = 0$), and active smooth block
$\mathcal{I}_{\mathcal{D}} = \{\mathrm{some}\,0\}$ with $D_{\mathrm{some}\,0} = \mathrm{id}$,
$m_{\mathrm{some}\,0} = 1$ alongside inactive non-smooth blocks with $D = 0$, $m = 0$. -/
noncomputable def l2ThreeBlockExample :
    CompositeInclusion (lp (fun _ : ℕ ↦ ℝ) 2) (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 2) where
  G i := if i = 0 then (2 : ℝ) • ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
    else ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
  A b := match b with | none => MonotoneOperator.ofFun id | some _ => MonotoneOperator.ofFun id
  B b := match b with | none => id | some _ => id
  C b := match b with | none => 0 | some i => if i = 0 then id else 0
  D b := match b with | none => 0 | some i => if i = 0 then id else 0
  ℓ _ := 1
  β b := if b = some 0 then 1 else ⊤
  m b := if b = some 0 then 1 else 0
  smoothSet := {some 0}
  isMaximalMonotone_A b := by
    cases b <;> exact MonotoneOperator.isMaximalMonotone_ofFun_continuousLinearMap
      (S := ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) fun _ ↦ real_inner_self_nonneg
  isMonotone_B b := by cases b <;> exact isMonotoneOperator_iff.mpr fun _ _ ↦ real_inner_self_nonneg
  lipschitz_B b := by cases b <;> exact LipschitzWith.id
  β_pos b := by by_cases hb : b = some 0 <;> simp [hb]
  isCocoercive_C b := by
    cases b with
    | none => simp
    | some i => by_cases hi : i = 0; · subst hi; simpa using isExtCocoercive_one_id
                · simp [hi]
  contDiff_D b := by
    cases b with
    | none => exact contDiff_const
    | some i =>
      by_cases hi : i = 0
      · simp only [hi, ↓reduceIte]; exact contDiff_id
      · simp only [hi, ↓reduceIte]; exact contDiff_const
  isMonotone_D b := by
    cases b with
    | none => simp
    | some i => by_cases hi : i = 0 <;> simp [hi]
  lipschitz_fderiv_D b := by
    cases b with
    | none => simp
    | some i => by_cases hi : i = 0; · subst hi; simpa using lipschitzWith_fderiv_id
                · simp [hi]
  m_pos_of_mem b hb := by rw [Finset.mem_singleton] at hb; subst hb; simp
  m_eq_zero_of_notMem b hb := by
    rw [Finset.mem_singleton] at hb; simp [hb]
  D_eq_zero_of_notMem b hb := by
    rw [Finset.mem_singleton] at hb
    cases b with
    | none => rfl
    | some i => have hi : i ≠ 0 := fun h ↦ hb (congrArg some h); simp [hi]

/-- The zero sequence in $\ell^2(\mathbb{N}; \mathbb{R})$ solves `l2ThreeBlockExample`. -/
theorem zero_mem_l2ThreeBlockExample_compositeZeroSet :
    (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ l2ThreeBlockExample.compositeZeroSet := by
  rw [l2ThreeBlockExample.mem_compositeZeroSet_iff_exists_extendedSolutionSet 1 0]
  refine ⟨0, l2ThreeBlockExample.mem_extendedSolutionSet_iff.mpr fun b ↦ ?_⟩
  rw [l2ThreeBlockExample.mem_blockT_iff, map_zero]
  cases b with
  | none =>
    rw [l2ThreeBlockExample.blockDual_none, l2ThreeBlockExample.lastDual_def]
    simp [l2ThreeBlockExample, MonotoneOperator.mem_ofFun_iff]
  | some i =>
    rw [l2ThreeBlockExample.blockDual_some]
    by_cases hi : i = 0 <;> simp [l2ThreeBlockExample, hi, MonotoneOperator.mem_ofFun_iff]

/-- Standard basis vector $z_0 = e_0 \in \ell^2(\mathbb{N}; \mathbb{R})$ serving as a
non-stationary primal initial point for `l2ThreeBlockExample`. -/
noncomputable def l2ThreeBlockInitialZ : lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.single 2 0 (1 : ℝ)

/-- At $(z_0, w_0) = (e_0, 0)$, the dual component $w_{0, 0} = 0$ does not belong to the active
smooth block operator $T_{\mathrm{some}\,0}(G_{\mathrm{some}\,0} z_0)$, so the proximal-Newton
bracketing-bisection subroutine genuinely executes on block `some 0`. -/
theorem zero_notMem_l2ThreeBlockExample_blockT_some_zero :
    (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∉
      l2ThreeBlockExample.blockT (some 0)
        (l2ThreeBlockExample.blockG (some 0) l2ThreeBlockInitialZ) := by
  rw [l2ThreeBlockExample.mem_blockT_iff, l2ThreeBlockExample.blockG_some]
  intro hmem
  change (0 : lp (fun _ : ℕ ↦ ℝ) 2) - _ ∈ MonotoneOperator.ofFun id _ at hmem
  rw [MonotoneOperator.mem_ofFun_iff] at hmem
  have heval := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f 0) hmem
  simp only [l2ThreeBlockExample, ↓reduceIte, id_eq, smul_apply, ContinuousLinearMap.id_apply,
    lp.coeFn_zero, lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.zero_apply, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, l2ThreeBlockInitialZ, lp.single_apply_self] at heval
  norm_num at heval

/-- The initial primal-dual pair $(e_0, 0)$ lies strictly outside the extended solution set
$\mathcal{S}$ of `l2ThreeBlockExample` for every threshold configuration `cfg`. -/
theorem initial_notMem_l2ThreeBlockExample_extendedSolutionSet (cfg : SplittingThresholds) :
    (⟨l2ThreeBlockInitialZ, 0⟩ :
      ExtendedSpace cfg.γ (lp (fun _ : ℕ ↦ ℝ) 2) (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 2)) ∉
      l2ThreeBlockExample.extendedSolutionSet cfg.γ := by
  rw [l2ThreeBlockExample.mem_extendedSolutionSet_iff]
  intro hAll
  have h0 := hAll (some 0)
  rw [l2ThreeBlockExample.blockDual_some] at h0
  exact zero_notMem_l2ThreeBlockExample_blockT_some_zero h0

/-- Joint infinite-dimensional non-vacuity witness on $\ell^2(\mathbb{N}; \mathbb{R})$: starting
from the non-stationary pair $(e_0, 0) \notin \mathcal{S}$ with active proximal-Newton block
$0 \notin T_{\mathrm{some}\,0}(G_{\mathrm{some}\,0} e_0)$, `l2ThreeBlockExample` admits an execution
trace with `StepBounds` converging weakly in $\boldsymbol{\mathcal{H}}$ and across all primal, dual,
and inner-loop block sequences to a unique Kuhn–Tucker point $\bar{p} \in \mathcal{S}$. -/
theorem exists_weakly_convergent_l2ThreeBlockExample_trace :
    ∃ tr : AlgMainTrace l2ThreeBlockExample defaultSplittingThresholdsExample,
      tr.z 0 = l2ThreeBlockInitialZ ∧ tr.w 0 = 0 ∧
        tr.iterP 0 ∉ l2ThreeBlockExample.extendedSolutionSet defaultSplittingThresholdsExample.γ ∧
        tr.blockW 0 (some 0) ∉
          l2ThreeBlockExample.blockT (some 0) (l2ThreeBlockExample.blockG (some 0) (tr.z 0)) ∧
        Nonempty (StepBounds tr) ∧
        ∃! pBar,
          pBar ∈ l2ThreeBlockExample.extendedSolutionSet defaultSplittingThresholdsExample.γ ∧
            pBar.fst ∈ l2ThreeBlockExample.compositeZeroSet ∧
            (∀ b : Option (Fin 2),
              l2ThreeBlockExample.blockDual pBar.snd b ∈
                l2ThreeBlockExample.blockT b (l2ThreeBlockExample.blockG b pBar.fst)) ∧
            Tendsto (fun k ↦ toWeakSpace ℝ _ (tr.iterP k)) atTop (𝓝 (toWeakSpace ℝ _ pBar)) ∧
            Tendsto (fun k ↦ toWeakSpace ℝ _ (tr.z k)) atTop (𝓝 (toWeakSpace ℝ _ pBar.fst)) ∧
            (∀ b : Option (Fin 2), Tendsto (fun k ↦ toWeakSpace ℝ _ (tr.blockW k b))
              atTop (𝓝 (toWeakSpace ℝ _ (l2ThreeBlockExample.blockDual pBar.snd b)))) ∧
            (∀ b : Option (Fin 2), Tendsto (fun k ↦ toWeakSpace ℝ _ (tr.x k b))
              atTop (𝓝 (toWeakSpace ℝ _ (l2ThreeBlockExample.blockG b pBar.fst)))) ∧
            (∀ b : Option (Fin 2), Tendsto (fun k ↦ toWeakSpace ℝ _ (tr.y k b))
              atTop (𝓝 (toWeakSpace ℝ _ (l2ThreeBlockExample.blockDual pBar.snd b)))) := by
  have hSol : l2ThreeBlockExample.compositeZeroSet.Nonempty :=
    ⟨0, zero_mem_l2ThreeBlockExample_compositeZeroSet⟩
  obtain ⟨tr, hz₀, hw₀, ⟨hStep⟩, hfull⟩ := exists_weakly_convergent_algMainTrace
    l2ThreeBlockExample defaultSplittingThresholdsExample hSol l2ThreeBlockInitialZ 0
  have hiter0 : tr.iterP 0 = ⟨l2ThreeBlockInitialZ, 0⟩ :=
    WeightedHilbertProd.ext (by rw [tr.iterP_fst, hz₀]) (by rw [tr.iterP_snd, hw₀])
  have hnotS :
      tr.iterP 0 ∉ l2ThreeBlockExample.extendedSolutionSet defaultSplittingThresholdsExample.γ := by
    rw [hiter0]
    exact initial_notMem_l2ThreeBlockExample_extendedSolutionSet defaultSplittingThresholdsExample
  have hnotT0 : tr.blockW 0 (some 0) ∉
      l2ThreeBlockExample.blockT (some 0) (l2ThreeBlockExample.blockG (some 0) (tr.z 0)) := by
    rw [tr.blockW_some, hw₀, hz₀]
    exact zero_notMem_l2ThreeBlockExample_blockT_some_zero
  exact ⟨tr, hz₀, hw₀, hnotS, hnotT0, ⟨hStep⟩, hfull⟩

end InfiniteDimWitness

end Papers.arxiv_2208_10680
