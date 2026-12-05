module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kwangjun Ahn, Zakaria Mhammedi, Horia Mania, Zhang-Wei Hong, Ali Jadbabaie,
"Model Predictive Control via On-Policy Imitation Learning", arXiv:2210.09206 (v1),
https://arxiv.org/abs/2210.09206. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Topology.PL.Algebra
public import PaperLib.Topology.PL.Lipschitz
public import Papers.arxiv_2210_09206.MPC.NominalMPC
public import Papers.arxiv_2210_09206.MPC.ParametricQP
public import Papers.arxiv_2210_09206.MPC.RobustMPC

/-!
# Polyhedral Invariant Sets and Explicit Piecewise-Affine MPC

Formalization of the polyhedral closure properties of tube-based MPC sets and the explicit
piecewise-affine / global Lipschitz structure of constrained linear MPC (`mpcOptSeq`, `mpcPolicy`)
used in Section 3, Section 4, and Appendix C.4 of `arXiv:2210.09206v1`:

1. **Polyhedral closure**: `isConvexPolyhedron_pontryaginDiff` (Pontryagin difference of a convex
   polyhedron by any bounded set) and `isConvexPolyhedron_maxLQRPosInvariant` (Gilbert--Tan
   finite-horizon polyhedral representation of $\mathcal{O}_\infty^{\mathrm{lqr}}$).
2. **Piecewise-affine & Lipschitz explicit MPC and tube-RMPC**: transcription of the
   finite-horizon nominal MPC and tube-RMPC problems into parametric strictly convex QPs over
   polyhedral constraints, yielding `isPiecewiseAffineOn_mpcOptSeq`,
   `isPiecewiseAffineOn_mpcPolicy`, `exists_lipschitzOnWith_mpcPolicy`,
   `isPiecewiseAffineOn_rmpcOptPair`, `isPiecewiseAffineOn_rmpcPolicy`, and
   `exists_lipschitzOnWith_rmpcPolicy`.

## Main declarations

- `Papers.arxiv_2210_09206.isConvexPolyhedron_pontryaginDiff`,
  `Papers.arxiv_2210_09206.isConvexPolyhedron_maxLQRPosInvariant`.
- `Papers.arxiv_2210_09206.isPiecewiseAffineOn_mpcOptSeq`,
  `Papers.arxiv_2210_09206.isPiecewiseAffineOn_mpcPolicy`,
  `Papers.arxiv_2210_09206.exists_lipschitzOnWith_mpcPolicy`.
- `Papers.arxiv_2210_09206.isPiecewiseAffineOn_rmpcOptPair`,
  `Papers.arxiv_2210_09206.isPiecewiseAffineOn_rmpcPolicy`,
  `Papers.arxiv_2210_09206.exists_lipschitzOnWith_rmpcPolicy`.

## Source correspondence

In `main.tex` (`arXiv:2210.09206v1`):
- Section 3 (, polytopic $\mathcal{O}_\infty^{\mathrm{lqr}}$) & Section 4.1
  (polytopic $\bar{\mathcal{X}}, \bar{\mathcal{U}}, \bar{\mathcal{O}}_\infty$):
  `isConvexPolyhedron_pontryaginDiff`, `isConvexPolyhedron_maxLQRPosInvariant`.
- Section 4 (`main.tex:265`) & Appendix C.4 (, `main.tex:795`):
  `isPiecewiseAffineOn_mpcOptSeq`, `isPiecewiseAffineOn_mpcPolicy`,
  `exists_lipschitzOnWith_mpcPolicy`, `isPiecewiseAffineOn_rmpcOptPair`,
  `isPiecewiseAffineOn_rmpcPolicy`, `exists_lipschitzOnWith_rmpcPolicy`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_09206

open Filter Matrix Set Topology
open scoped BigOperators NNReal Pointwise

/-! ### Part 1: Convex polyhedra under Pontryagin difference and maximal LQR invariance -/

section PolyhedralClosure

/-- **Pontryagin difference of a convex polyhedron by a bounded set is a convex polyhedron**:
if $P = \{x \mid \forall i,\, g_i(x) \le 0\}$ and $Y$ is bounded in a real normed space $E$, then
$P \ominus Y$ is cut out by $g_i(x) + \max(0, \sup_{y \in Y} L_i(y)) \le 0$. -/
theorem isConvexPolyhedron_pontryaginDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P Y : Set E} (hP : TauCeti.IsConvexPolyhedron P) (hY : Bornology.IsBounded Y) :
    TauCeti.IsConvexPolyhedron (pontryaginDiff P Y) := by
  obtain ⟨k, g, rfl⟩ := TauCeti.isConvexPolyhedron_iff.mp hP
  have hbdd : ∀ i : Fin k, BddAbove ((g i).contLinear '' Y) := fun i ↦ by
    obtain ⟨R, hR⟩ := hY.subset_closedBall (0 : E)
    refine ⟨‖(g i).contLinear‖ * max R 0, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hyR : ‖y‖ ≤ max R 0 :=
      (show ‖y‖ ≤ R from by simpa [dist_zero_right] using hR hy).trans (le_max_left _ _)
    exact (le_abs_self _).trans (((g i).contLinear.le_opNorm y).trans
      (mul_le_mul_of_nonneg_left hyR (norm_nonneg _)))
  by_cases hYne : Y.Nonempty
  · let shift : Fin k → ℝ := fun i ↦ max 0 (sSup ((g i).contLinear '' Y))
    let g' : Fin k → (E →ᴬ[ℝ] ℝ) := fun i ↦ g i + ContinuousAffineMap.const ℝ E (shift i)
    refine TauCeti.isConvexPolyhedron_iff.mpr ⟨k, g', ?_⟩
    ext x
    simp only [mem_pontryaginDiff, Set.mem_ofPred_eq, g', ContinuousAffineMap.add_apply,
      ContinuousAffineMap.coe_const, Function.const_apply]
    have hadd_eq : ∀ (i : Fin k) (y : E), g i (x + y) = g i x + (g i).contLinear y := fun i y ↦ by
      have hv := (g i).map_vadd x y
      simpa [vadd_eq_add, add_comm] using hv
    refine ⟨fun ⟨hx0, hxY⟩ i ↦ ?_, fun h ↦ ⟨fun i ↦ ?_, fun y hy i ↦ ?_⟩⟩
    · dsimp only [shift]
      rw [add_max, add_zero, max_le_iff]
      refine ⟨hx0 i, ?_⟩
      have hsup_le : sSup ((g i).contLinear '' Y) ≤ -g i x := by
        refine csSup_le (hYne.image _) ?_
        rintro _ ⟨y, hy, rfl⟩
        have hxy := hxY y hy i
        rw [hadd_eq] at hxy; linarith
      linarith
    · have hi := h i
      have hsh_nn : 0 ≤ shift i := le_max_left 0 _
      linarith
    · have hi := h i
      have hle_sup : (g i).contLinear y ≤ sSup ((g i).contLinear '' Y) :=
        le_csSup (hbdd i) ⟨y, hy, rfl⟩
      have hle_sh : (g i).contLinear y ≤ shift i := hle_sup.trans (le_max_right 0 _)
      rw [hadd_eq]; linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hYne
    subst hYne
    have hpdiff : pontryaginDiff {x : E | ∀ i, g i x ≤ 0} ∅ = {x : E | ∀ i, g i x ≤ 0} := by
      ext x; simp [mem_pontryaginDiff]
    rw [hpdiff]
    exact TauCeti.isConvexPolyhedron_iff.mpr ⟨k, g, rfl⟩

/-- **Gilbert--Tan finite-horizon polyhedral representation of `maxLQRPosInvariant`**:
when `X` and `U` are convex polyhedra in `EuclideanSpace ℝ`, `X` is bounded, `0 ∈ interior X`,
`0 ∈ interior U`, and `A + B * K` is Schur stable, the maximal positively invariant set
`maxLQRPosInvariant A B K X U` equals a finite intersection of polyhedral preimages and is
therefore itself a convex polyhedron. -/
theorem isConvexPolyhedron_maxLQRPosInvariant {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {K : Matrix m n ℝ}
    {X : Set (EuclideanSpace ℝ n)} {U : Set (EuclideanSpace ℝ m)}
    (hX_poly : TauCeti.IsConvexPolyhedron X) (hU_poly : TauCeti.IsConvexPolyhedron U)
    (hX_bdd : Bornology.IsBounded X)
    (hX0 : (0 : EuclideanSpace ℝ n) ∈ interior X)
    (hU0 : (0 : EuclideanSpace ℝ m) ∈ interior U)
    (hstab : (A + B * K).IsSchurStable) :
    TauCeti.IsConvexPolyhedron (maxLQRPosInvariant A B K X U) := by
  obtain ⟨rX, hrX, hballX⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hX0)
  obtain ⟨rU, hrU, hballU⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hU0)
  obtain ⟨BX, hBX⟩ := hX_bdd.subset_closedBall (0 : EuclideanSpace ℝ n)
  obtain ⟨M, hM, γ, hγ, hpow⟩ := Matrix.isSchurStable_iff_exists_mulVec_norm_bound.mp hstab
  let rMin : ℝ := min rX (rU / (‖matCLM K‖ + 1))
  have hrMin_pos : 0 < rMin := lt_min hrX (div_pos hrU (by positivity))
  let R₀ : ℝ := max BX 0 + 1
  have htend : Tendsto (fun t : ℕ ↦ M * γ ^ t * R₀) atTop (𝓝 0) := by
    simpa [mul_assoc] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1.le hγ.2).const_mul M).mul_const R₀
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp htend).2 rMin hrMin_pos)
  let stepSet : ℕ → Set (EuclideanSpace ℝ n) := fun t ↦
    ((matCLM ((A + B * K) ^ t)).toContinuousAffineMap ⁻¹' X) ∩
      (((matCLM K).comp (matCLM ((A + B * K) ^ t))).toContinuousAffineMap ⁻¹' U)
  have hstep_poly : ∀ t : ℕ, TauCeti.IsConvexPolyhedron (stepSet t) := fun t ↦
    (hX_poly.preimage _).inter (hU_poly.preimage _)
  have hfin_poly : ∀ N : ℕ, TauCeti.IsConvexPolyhedron (⋂ t ∈ Finset.range (N + 1), stepSet t) := by
    intro N
    induction N with
    | zero => simpa using hstep_poly 0
    | succ N ih =>
      rw [Finset.range_add_one, Finset.set_biInter_insert]
      exact (hstep_poly (N + 1)).inter ih
  have heq : maxLQRPosInvariant A B K X U = ⋂ t ∈ Finset.range (T₀ + 1), stepSet t := by
    ext x
    simp only [mem_maxLQRPosInvariant, mem_iInter, Finset.mem_range, stepSet, mem_inter_iff,
      mem_preimage, ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousLinearMap.comp_apply]
    refine ⟨fun hx t _ ↦ hx t, fun hx t ↦ ?_⟩
    by_cases ht : t < T₀ + 1
    · exact hx t ht
    · have ht_ge : T₀ ≤ t := by omega
      have hx0 : x ∈ X := by simpa using (hx 0 (Nat.zero_lt_succ T₀)).1
      have hx_norm : ‖x‖ ≤ R₀ := by
        have h1 : ‖x‖ ≤ BX := by simpa [dist_zero_right] using hBX hx0
        dsimp only [R₀]; linarith [le_max_left BX 0]
      have hxt_lt : ‖matCLM ((A + B * K) ^ t) x‖ < rMin :=
        calc ‖matCLM ((A + B * K) ^ t) x‖
            ≤ M * γ ^ t * ‖x‖ := hpow t x.ofLp
          _ ≤ M * γ ^ t * R₀ :=
              mul_le_mul_of_nonneg_left hx_norm (mul_nonneg hM.le (pow_nonneg hγ.1.le t))
          _ < rMin := hT₀ t ht_ge
      refine ⟨hballX ?_, hballU ?_⟩
      · rw [Metric.mem_ball, dist_zero_right]
        exact hxt_lt.trans_le (min_le_left _ _)
      · rw [Metric.mem_ball, dist_zero_right]
        calc ‖matCLM K (matCLM ((A + B * K) ^ t) x)‖
            ≤ ‖matCLM K‖ * ‖matCLM ((A + B * K) ^ t) x‖ := (matCLM K).le_opNorm _
          _ ≤ (‖matCLM K‖ + 1) * ‖matCLM ((A + B * K) ^ t) x‖ :=
              mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          _ < (‖matCLM K‖ + 1) * (rU / (‖matCLM K‖ + 1)) :=
              mul_lt_mul_of_pos_left (hxt_lt.trans_le (min_le_right _ _)) (by positivity)
          _ = rU := mul_div_cancel₀ rU (by positivity)
  rw [heq]
  exact hfin_poly T₀

end PolyhedralClosure

/-! ### Part 2: Explicit piecewise-affine and Lipschitz properties of nominal MPC -/

section ExplicitMPC

variable {n m : Type*} [Fintype n] [Fintype m]

private noncomputable def toLpCLM (ι : Type*) :
    (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι :=
  (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap

private noncomputable def ofLpCLM (ι : Type*) :
    EuclideanSpace ℝ ι →L[ℝ] (ι → ℝ) :=
  (EuclideanSpace.equiv ι ℝ).toContinuousLinearMap

private noncomputable def linearTrajLinear (A : Matrix n n ℝ) (B : Matrix n m ℝ) (N : ℕ) :
    ℕ → (EuclideanSpace ℝ n × (Fin N × m → ℝ)) →L[ℝ] EuclideanSpace ℝ n
  | 0 => ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ n) (Fin N × m → ℝ)
  | k + 1 =>
    let prev := linearTrajLinear A B N k
    if hk : k < N then
      let uk : (Fin N × m → ℝ) →L[ℝ] EuclideanSpace ℝ m :=
        (toLpCLM m).comp
          (ContinuousLinearMap.pi fun j : m ↦
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N × m ↦ ℝ) (⟨k, hk⟩, j))
      (matCLM A).comp prev +
        (matCLM B).comp (uk.comp (ContinuousLinearMap.snd ℝ _ _))
    else
      (matCLM A).comp prev

private lemma linearTrajLinear_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (N k : ℕ)
    (x : EuclideanSpace ℝ n) (p : Fin N × m → ℝ) :
    linearTrajLinear A B N k (x, p) =
      linearTraj A B x (fun s : Fin N ↦ WithLp.toLp 2 (fun j : m ↦ p (s, j))) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < N
    · simp only [linearTrajLinear, hk, ↓reduceDIte, add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', ih,
        linearTraj_succ_of_lt _ _ _ _ hk]
      rfl
    · simp only [linearTrajLinear, hk, ↓reduceDIte, ContinuousLinearMap.comp_apply, ih,
        linearTraj_succ_of_not_lt _ _ _ _ hk]

private lemma symm_quad_add {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ} (hS : S.IsSymm)
    (a b : ι → ℝ) :
    (a + b) ⬝ᵥ (S *ᵥ (a + b)) = a ⬝ᵥ (S *ᵥ a) + 2 * (a ⬝ᵥ (S *ᵥ b)) + b ⬝ᵥ (S *ᵥ b) := by
  have hcomm : b ⬝ᵥ (S *ᵥ a) = a ⬝ᵥ (S *ᵥ b) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hS.eq, dotProduct_comm]
  simp only [mulVec_add, dotProduct_add, add_dotProduct, hcomm]
  ring

private lemma quad_form_mulVec {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (S : Matrix α α ℝ) (p : β → ℝ) :
    (M *ᵥ p) ⬝ᵥ (S *ᵥ (M *ᵥ p)) = p ⬝ᵥ ((Mᵀ * S * M) *ᵥ p) := by
  calc (M *ᵥ p) ⬝ᵥ (S *ᵥ (M *ᵥ p))
      = ((S *ᵥ (M *ᵥ p)) ᵥ* M) ⬝ᵥ p := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec]
    _ = (Mᵀ *ᵥ (S *ᵥ (M *ᵥ p))) ⬝ᵥ p := by rw [← Matrix.mulVec_transpose]
    _ = ((Mᵀ * S * M) *ᵥ p) ⬝ᵥ p := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = p ⬝ᵥ ((Mᵀ * S * M) *ᵥ p) := dotProduct_comm _ _

private lemma bilinear_form_mulVec {α β : Type*} [Fintype α] [Fintype β]
    {S : Matrix α α ℝ} (hS : S.IsSymm) (M : Matrix α β ℝ) (v : α → ℝ) (p : β → ℝ) :
    v ⬝ᵥ (S *ᵥ (M *ᵥ p)) = (((Mᵀ * S) *ᵥ v) ⬝ᵥ p) := by
  calc v ⬝ᵥ (S *ᵥ (M *ᵥ p))
      = (v ᵥ* S) ⬝ᵥ (M *ᵥ p) := Matrix.dotProduct_mulVec v S (M *ᵥ p)
    _ = (Sᵀ *ᵥ v) ⬝ᵥ (M *ᵥ p) := by rw [← Matrix.mulVec_transpose]
    _ = (S *ᵥ v) ⬝ᵥ (M *ᵥ p) := by rw [hS.eq]
    _ = ((S *ᵥ v) ᵥ* M) ⬝ᵥ p := Matrix.dotProduct_mulVec (S *ᵥ v) M p
    _ = (Mᵀ *ᵥ (S *ᵥ v)) ⬝ᵥ p := by rw [← Matrix.mulVec_transpose]
    _ = (((Mᵀ * S) *ᵥ v) ⬝ᵥ p) := by rw [Matrix.mulVec_mulVec]

private noncomputable def matrixOfLinearMap {α β : Type*} [DecidableEq β]
    (L : (β → ℝ) →ₗ[ℝ] (α → ℝ)) : Matrix α β ℝ :=
  fun i j ↦ L (Pi.single j 1) i

private lemma matrixOfLinearMap_mulVec {α β : Type*} [Fintype β] [DecidableEq β]
    (L : (β → ℝ) →ₗ[ℝ] (α → ℝ)) (v : β → ℝ) : matrixOfLinearMap L *ᵥ v = L v := by
  ext i
  have hv : v = ∑ j : β, v j • Pi.single j (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
    matrixOfLinearMap]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma isSymm_finset_sum {ι α : Type*} {s : Finset α} {f : α → Matrix ι ι ℝ}
    (hf : ∀ a ∈ s, (f a).IsSymm) : (∑ a ∈ s, f a).IsSymm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.isSymm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- **Piecewise affineness of the optimal MPC control sequence `mpcOptSeq`** on `mpcFeasibleDom`
when `X`, `U`, and `Xf` are convex polyhedra. -/
theorem isPiecewiseAffineOn_mpcOptSeq {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Pf : Matrix n n ℝ}
    {X : Set (EuclideanSpace ℝ n)} {U : Set (EuclideanSpace ℝ m)} {Xf : Set (EuclideanSpace ℝ n)}
    (hX_poly : TauCeti.IsConvexPolyhedron X) (hU_poly : TauCeti.IsConvexPolyhedron U)
    (hXf_poly : TauCeti.IsConvexPolyhedron Xf)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hPf : Pf.PosSemidef) (N : ℕ) :
    TauCeti.IsPiecewiseAffineOn (mpcOptSeq A B Q R Pf X U Xf N)
      (mpcFeasibleDom A B X U Xf N) := by
  classical
  let ι := Fin N × m
  let Lx : ℕ → EuclideanSpace ℝ n →L[ℝ] (n → ℝ) := fun k ↦
    (ofLpCLM n).comp ((linearTrajLinear A B N k).comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ n) (ι → ℝ)))
  let Lu : ℕ → (ι → ℝ) →L[ℝ] (n → ℝ) := fun k ↦
    (ofLpCLM n).comp ((linearTrajLinear A B N k).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ n) (ι → ℝ)))
  let Uproj : Fin N → (ι → ℝ) →L[ℝ] (m → ℝ) := fun k ↦
    ContinuousLinearMap.pi fun j : m ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) (k, j)
  have htraj_split : ∀ (k : ℕ) (x : EuclideanSpace ℝ n) (p : ι → ℝ),
      (linearTraj A B x (fun s ↦ WithLp.toLp 2 (fun j ↦ p (s, j))) k).ofLp =
        Lx k x + Lu k p := fun k x p ↦ by
    have hpair : (x, p) = ContinuousLinearMap.inl ℝ _ _ x + ContinuousLinearMap.inr ℝ _ _ p := by
      ext <;> simp
    rw [← linearTrajLinear_apply, hpair, map_add]; rfl
  let M_u : ℕ → Matrix n ι ℝ := fun k ↦ matrixOfLinearMap (Lu k).toLinearMap
  let M_ctrl : Fin N → Matrix m ι ℝ := fun k ↦ matrixOfLinearMap (Uproj k).toLinearMap
  have hMu_mul : ∀ k p, M_u k *ᵥ p = Lu k p := fun k p ↦ matrixOfLinearMap_mulVec _ p
  have hMc_mul : ∀ k p, M_ctrl k *ᵥ p = Uproj k p := fun k p ↦ matrixOfLinearMap_mulVec _ p
  let H : Matrix ι ι ℝ :=
    2 • ((∑ k : Fin N, ((M_u k.1)ᵀ * Q * M_u k.1 + (M_ctrl k)ᵀ * R * M_ctrl k)) +
      (M_u N)ᵀ * Pf * M_u N)
  let G_clm : EuclideanSpace ℝ n →L[ℝ] (ι → ℝ) :=
    2 • ((∑ k : Fin N, (continuousLinearOfMatrix ((M_u k.1)ᵀ * Q)).comp (Lx k.1)) +
      (continuousLinearOfMatrix ((M_u N)ᵀ * Pf)).comp (Lx N))
  let gAff : EuclideanSpace ℝ n →ᴬ[ℝ] (ι → ℝ) := G_clm.toContinuousAffineMap
  have hQ_symm : Q.IsSymm := hQ.isHermitian.isSymm
  have hR_symm : R.IsSymm := hR.isHermitian.isSymm
  have hPf_symm : Pf.IsSymm := hPf.isHermitian.isSymm
  have hcost_qp : ∀ (x : EuclideanSpace ℝ n) (p : ι → ℝ),
      mpcCost A B Q R Pf N x (fun s ↦ WithLp.toLp 2 (fun j ↦ p (s, j))) =
        mpcCost A B Q R Pf N x 0 + Optimization.qpObj H (gAff x) p := by
    intro x p
    have h0_split : ∀ k : ℕ, (linearTraj A B x 0 k).ofLp = Lx k x := fun k ↦ by
      have h := htraj_split k x 0
      simp only [map_zero, add_zero] at h
      convert h using 3; ext s j; rfl
    have hquad_u : ∀ k : Fin N,
        (WithLp.toLp 2 (fun j ↦ p (k, j))).ofLp ⬝ᵥ
          (R *ᵥ (WithLp.toLp 2 (fun j ↦ p (k, j))).ofLp) =
        p ⬝ᵥ (((M_ctrl k)ᵀ * R * M_ctrl k) *ᵥ p) := fun k ↦ by
      rw [show (WithLp.toLp 2 (fun j ↦ p (k, j))).ofLp = M_ctrl k *ᵥ p from (hMc_mul k p).symm]
      exact quad_form_mulVec (M_ctrl k) R p
    have hquad_x : ∀ (k : ℕ) {S : Matrix n n ℝ}, S.IsSymm →
        (Lx k x + Lu k p) ⬝ᵥ (S *ᵥ (Lx k x + Lu k p)) =
          Lx k x ⬝ᵥ (S *ᵥ Lx k x) +
          2 * ((((M_u k)ᵀ * S) *ᵥ Lx k x) ⬝ᵥ p) +
          p ⬝ᵥ (((M_u k)ᵀ * S * M_u k) *ᵥ p) := fun k S hS ↦ by
      rw [symm_quad_add hS, ← hMu_mul k p, bilinear_form_mulVec hS (M_u k) (Lx k x) p,
        quad_form_mulVec (M_u k) S p]
    rw [mpcCost_def, mpcCost_def, Optimization.qpObj_def]
    simp only [h0_split, stageCost_def, Pi.zero_apply, WithLp.ofLp_zero, mulVec_zero,
      dotProduct_zero, add_zero, htraj_split]
    have hH_dot : (1 / 2 : ℝ) * (p ⬝ᵥ (H *ᵥ p)) =
        (∑ k : Fin N, (p ⬝ᵥ (((M_u k.1)ᵀ * Q * M_u k.1) *ᵥ p) +
          p ⬝ᵥ (((M_ctrl k)ᵀ * R * M_ctrl k) *ᵥ p))) +
        p ⬝ᵥ (((M_u N)ᵀ * Pf * M_u N) *ᵥ p) := by
      dsimp only [H]
      simp only [Matrix.smul_mulVec, dotProduct_smul, Matrix.add_mulVec,
        dotProduct_add, Matrix.sum_mulVec, dotProduct_sum]
      rw [nsmul_eq_mul]
      ring
    have hg_dot : gAff x ⬝ᵥ p =
        (∑ k : Fin N, 2 * ((((M_u k.1)ᵀ * Q) *ᵥ Lx k.1 x) ⬝ᵥ p)) +
        2 * ((((M_u N)ᵀ * Pf) *ᵥ Lx N x) ⬝ᵥ p) := by
      dsimp only [gAff, G_clm]
      simp only [ContinuousLinearMap.coe_toContinuousAffineMap, smul_apply, add_apply,
        sum_apply, ContinuousLinearMap.comp_apply, continuousLinearOfMatrix_apply,
        smul_dotProduct, add_dotProduct, sum_dotProduct]
      rw [nsmul_eq_mul, Nat.cast_ofNat, mul_add, Finset.mul_sum]
    rw [hH_dot, hg_dot, hquad_x N hPf_symm]
    have hsum_stage :
        (∑ k : Fin N, ((Lx k.1 x + Lu k.1 p) ⬝ᵥ (Q *ᵥ (Lx k.1 x + Lu k.1 p)) +
          (WithLp.toLp 2 fun j ↦ p (k, j)).ofLp ⬝ᵥ
            (R *ᵥ (WithLp.toLp 2 fun j ↦ p (k, j)).ofLp))) =
        (∑ k : Fin N, Lx k.1 x ⬝ᵥ (Q *ᵥ Lx k.1 x)) +
        (∑ k : Fin N, 2 * ((((M_u k.1)ᵀ * Q) *ᵥ Lx k.1 x) ⬝ᵥ p)) +
        ∑ k : Fin N, (p ⬝ᵥ (((M_u k.1)ᵀ * Q * M_u k.1) *ᵥ p) +
          p ⬝ᵥ (((M_ctrl k)ᵀ * R * M_ctrl k) *ᵥ p)) := by
      simp_rw [hquad_x _ hQ_symm, hquad_u]
      simp only [Finset.sum_add_distrib]
      ring
    rw [hsum_stage]
    ring
  have hH_symm : H.IsSymm := by
    have hterm_u : ∀ (k : ℕ) {S : Matrix n n ℝ}, S.IsSymm →
        ((M_u k)ᵀ * S * M_u k).IsSymm := fun k S hS ↦ by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hS.eq, Matrix.mul_assoc]
    have hterm_c : ∀ k : Fin N, ((M_ctrl k)ᵀ * R * M_ctrl k).IsSymm := fun k ↦ by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hR_symm.eq, Matrix.mul_assoc]
    dsimp only [H]
    exact ((isSymm_finset_sum fun k _ ↦ (hterm_u k.1 hQ_symm).add (hterm_c k)).add
      (hterm_u N hPf_symm)).smul 2
  have hH_pos : H.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr hH_symm) fun p hp ↦ ?_
    have hexists : ∃ k : Fin N, Uproj k p ≠ 0 := by
      by_contra hall; push Not at hall
      apply hp; ext ⟨k, j⟩
      exact congr_fun (hall k) j
    obtain ⟨k₀, hk₀⟩ := hexists
    have h0_eq := hcost_qp 0 p
    rw [mpcCost_zero_state_zero_control, zero_add,
      show gAff 0 = 0 from map_zero G_clm, Optimization.qpObj_zero_grad] at h0_eq
    let uSeq : Fin N → EuclideanSpace ℝ m := fun s ↦ WithLp.toLp 2 (fun j ↦ p (s, j))
    have hcost_pos : 0 < mpcCost A B Q R Pf N 0 uSeq := by
      rw [mpcCost_def]
      have hterm_nn : 0 ≤ (linearTraj A B 0 uSeq N).ofLp ⬝ᵥ
          (Pf *ᵥ (linearTraj A B 0 uSeq N).ofLp) := by
        simpa using hPf.dotProduct_mulVec_nonneg _
      have hstage_pos : 0 < stageCost Q R (linearTraj A B 0 uSeq k₀.1) (uSeq k₀) := by
        rw [stageCost_def]
        have hQ_nn : 0 ≤ (linearTraj A B 0 uSeq k₀.1).ofLp ⬝ᵥ
            (Q *ᵥ (linearTraj A B 0 uSeq k₀.1).ofLp) := by
          simpa using hQ.dotProduct_mulVec_nonneg _
        have hR_p : 0 < (Uproj k₀ p) ⬝ᵥ (R *ᵥ (Uproj k₀ p)) := by
          simpa using hR.dotProduct_mulVec_pos hk₀
        have heq_u : (uSeq k₀).ofLp = Uproj k₀ p := rfl
        rw [heq_u]; linarith
      have hsum_pos : 0 < ∑ k : Fin N, stageCost Q R (linearTraj A B 0 uSeq k.1) (uSeq k) :=
        lt_of_lt_of_le hstage_pos (Finset.single_le_sum
          (f := fun k : Fin N ↦ stageCost Q R (linearTraj A B 0 uSeq k.1) (uSeq k))
          (fun k _ ↦ stageCost_nonneg hQ hR.posSemidef _ _) (Finset.mem_univ k₀))
      linarith
    have hstar : star p ⬝ᵥ (H *ᵥ p) = p ⬝ᵥ (H *ᵥ p) := by simp
    rw [hstar]; linarith
  obtain ⟨kX, gX, rfl⟩ := TauCeti.isConvexPolyhedron_iff.mp hX_poly
  obtain ⟨kU, gU, rfl⟩ := TauCeti.isConvexPolyhedron_iff.mp hU_poly
  obtain ⟨kXf, gXf, rfl⟩ := TauCeti.isConvexPolyhedron_iff.mp hXf_poly
  let X₀ : Set (EuclideanSpace ℝ n) := {x | ∀ i, gX i x ≤ 0}
  let U₀ : Set (EuclideanSpace ℝ m) := {u | ∀ i, gU i u ≤ 0}
  let Xf₀ : Set (EuclideanSpace ℝ n) := {x | ∀ i, gXf i x ≤ 0}
  let κ := (Fin N × Fin kX) ⊕ (Fin N × Fin kU) ⊕ Fin kXf
  let ineqPair : κ → (EuclideanSpace ℝ n × (ι → ℝ)) →ᴬ[ℝ] ℝ := fun c ↦
    match c with
    | Sum.inl (s, i) => (gX i).comp (linearTrajLinear A B N s.1).toContinuousAffineMap
    | Sum.inr (Sum.inl (s, i)) =>
        (gU i).comp (((toLpCLM m).comp (Uproj s)).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ n) (ι → ℝ))).toContinuousAffineMap
    | Sum.inr (Sum.inr i) => (gXf i).comp (linearTrajLinear A B N N).toContinuousAffineMap
  let C_lin : (ι → ℝ) →L[ℝ] (κ → ℝ) :=
    ContinuousLinearMap.pi fun c : κ ↦
      (ineqPair c).contLinear.comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ n) (ι → ℝ))
  let C_mat : Matrix κ ι ℝ := matrixOfLinearMap C_lin.toLinearMap
  have hC_mul : ∀ p : ι → ℝ, C_mat *ᵥ p = C_lin p := matrixOfLinearMap_mulVec _
  let bAff0 : κ → ℝ := fun c ↦ -ineqPair c (0, 0)
  let bAff_lin : EuclideanSpace ℝ n →L[ℝ] (κ → ℝ) :=
    ContinuousLinearMap.pi fun c : κ ↦
      -((ineqPair c).contLinear.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ n) (ι → ℝ)))
  let bAff : EuclideanSpace ℝ n →ᴬ[ℝ] (κ → ℝ) :=
    bAff_lin.toContinuousAffineMap + ContinuousAffineMap.const ℝ _ bAff0
  have hineq_decomp : ∀ (c : κ) (x : EuclideanSpace ℝ n) (p : ι → ℝ),
      ineqPair c (x, p) ≤ 0 ↔ (C_mat *ᵥ p) c ≤ bAff x c := fun c x p ↦ by
    have hv := (ineqPair c).map_vadd (0, 0) (x, p)
    have hv' : ineqPair c (x, p) =
        (ineqPair c).contLinear (ContinuousLinearMap.inl ℝ _ _ x) +
        (ineqPair c).contLinear (ContinuousLinearMap.inr ℝ _ _ p) +
        ineqPair c (0, 0) := by
      have hpair : (x, p) = ContinuousLinearMap.inl ℝ _ _ x + ContinuousLinearMap.inr ℝ _ _ p := by
        ext <;> simp
      have hv2 : (x, p) +ᵥ ((0 : EuclideanSpace ℝ n), (0 : ι → ℝ)) = (x, p) := by simp
      rw [hv2] at hv
      rw [hv, vadd_eq_add, hpair, map_add, ContinuousAffineMap.coe_contLinear]
    rw [hC_mul p]
    change ineqPair c (x, p) ≤ 0 ↔
      (ineqPair c).contLinear (ContinuousLinearMap.inr ℝ _ _ p) ≤
        -(ineqPair c).contLinear (ContinuousLinearMap.inl ℝ _ _ x) + (-ineqPair c (0, 0))
    rw [hv']
    constructor <;> intro h <;> linarith
  have hu_eval : ∀ (s : Fin N) (p : ι → ℝ),
      toLpCLM m (Uproj s p) = WithLp.toLp 2 (fun j ↦ p (s, j)) := fun s p ↦ rfl
  have hadm_iff_qp : ∀ (x : EuclideanSpace ℝ n) (p : ι → ℝ),
      IsMPCAdmissible A B X₀ U₀ Xf₀ N x
        (fun s ↦ WithLp.toLp 2 (fun j ↦ p (s, j))) ↔
      Optimization.IsQPFeasible C_mat (bAff x) p := fun x p ↦ by
    rw [isMPCAdmissible_iff, Optimization.isQPFeasible_iff]
    constructor
    · rintro ⟨hXU, hXf_end⟩ c
      rw [← hineq_decomp c x p]
      rcases c with ⟨s, i⟩ | ⟨s, i⟩ | i
      · change gX i (linearTrajLinear A B N s.1 (x, p)) ≤ 0
        rw [linearTrajLinear_apply]; exact (hXU s).1 i
      · change gU i (toLpCLM m (Uproj s p)) ≤ 0
        rw [hu_eval]; exact (hXU s).2 i
      · change gXf i (linearTrajLinear A B N N (x, p)) ≤ 0
        rw [linearTrajLinear_apply]; exact hXf_end i
    · intro hfeas
      refine ⟨fun s ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_⟩
      · have h : gX i (linearTrajLinear A B N s.1 (x, p)) ≤ 0 :=
          (hineq_decomp (Sum.inl (s, i)) x p).mpr (hfeas (Sum.inl (s, i)))
        rwa [linearTrajLinear_apply] at h
      · have h : gU i (toLpCLM m (Uproj s p)) ≤ 0 :=
          (hineq_decomp (Sum.inr (Sum.inl (s, i))) x p).mpr
            (hfeas (Sum.inr (Sum.inl (s, i))))
        rwa [hu_eval] at h
      · have h : gXf i (linearTrajLinear A B N N (x, p)) ≤ 0 :=
          (hineq_decomp (Sum.inr (Sum.inr i)) x p).mpr (hfeas (Sum.inr (Sum.inr i)))
        rwa [linearTrajLinear_apply] at h
  let pOpt : EuclideanSpace ℝ n → (ι → ℝ) := fun x q ↦
    (mpcOptSeq A B Q R Pf X₀ U₀ Xf₀ N x q.1).ofLp q.2
  have hpOpt_primal : ∀ x ∈ mpcFeasibleDom A B X₀ U₀ Xf₀ N,
      Optimization.IsQPPrimalOpt H (gAff x) C_mat (bAff x) (pOpt x) := by
    intro x hx
    obtain ⟨hadm, hmin⟩ := isMPCAdmissible_and_isMinOn_mpcOptSeq
      (TauCeti.isConvexPolyhedron_setOf_forall gX).isClosed
      (TauCeti.isConvexPolyhedron_setOf_forall gX).convex
      (TauCeti.isConvexPolyhedron_setOf_forall gU).isClosed
      (TauCeti.isConvexPolyhedron_setOf_forall gU).convex
      (TauCeti.isConvexPolyhedron_setOf_forall gXf).isClosed
      (TauCeti.isConvexPolyhedron_setOf_forall gXf).convex
      hQ hR hPf N hx
    have hrec : (fun s : Fin N ↦ WithLp.toLp 2 (fun j ↦ pOpt x (s, j))) =
        mpcOptSeq A B Q R Pf X₀ U₀ Xf₀ N x := by
      funext s; ext j; rfl
    refine ⟨(hadm_iff_qp x (pOpt x)).mp (by rwa [hrec]), fun q hq ↦ ?_⟩
    have hq_adm : IsMPCAdmissible A B X₀ U₀ Xf₀ N x (fun s ↦ WithLp.toLp 2 (fun j ↦ q (s, j))) :=
      (hadm_iff_qp x q).mpr hq
    have hle := isMinOn_iff.mp hmin _ hq_adm
    have hc1 := hcost_qp x (pOpt x)
    have hc2 := hcost_qp x q
    rw [hrec] at hc1
    linarith
  have hpOpt_pa : TauCeti.IsPiecewiseAffineOn pOpt
      (mpcFeasibleDom A B {x | ∀ i, gX i x ≤ 0} {u | ∀ i, gU i u ≤ 0} {x | ∀ i, gXf i x ≤ 0} N) :=
    isPiecewiseAffineOn_parametricQP hH_pos C_mat gAff bAff _ pOpt hpOpt_primal
  let unpak : (ι → ℝ) →L[ℝ] (Fin N → EuclideanSpace ℝ m) :=
    ContinuousLinearMap.pi fun s : Fin N ↦ (toLpCLM m).comp (Uproj s)
  exact ((unpak.isPiecewiseAffineOn univ).comp hpOpt_pa (mapsTo_univ _ _)).congr
    fun x _ ↦ by funext s; ext j; rfl

/-- **Piecewise affineness of the receding-horizon MPC policy `mpcPolicy`** on `mpcFeasibleDom`
when `X`, `U`, and `Xf` are convex polyhedra. -/
theorem isPiecewiseAffineOn_mpcPolicy {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Pf : Matrix n n ℝ}
    {X : Set (EuclideanSpace ℝ n)} {U : Set (EuclideanSpace ℝ m)} {Xf : Set (EuclideanSpace ℝ n)}
    (hX_poly : TauCeti.IsConvexPolyhedron X) (hU_poly : TauCeti.IsConvexPolyhedron U)
    (hXf_poly : TauCeti.IsConvexPolyhedron Xf)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hPf : Pf.PosSemidef) (N : ℕ) :
    TauCeti.IsPiecewiseAffineOn (mpcPolicy A B Q R Pf X U Xf N)
      (mpcFeasibleDom A B X U Xf N) := by
  by_cases hN : 0 < N
  · have hseq := isPiecewiseAffineOn_mpcOptSeq (A := A) (B := B) hX_poly hU_poly hXf_poly
      hQ hR hPf N
    exact (hseq.eval ⟨0, hN⟩).congr fun x _ ↦ by simp [mpcPolicy_def, hN]
  · exact (TauCeti.isPiecewiseAffineOn_zero _).congr fun x _ ↦ by simp [mpcPolicy_def, hN]

/-- **Global Lipschitz continuity of `mpcPolicy` on `mpcFeasibleDom`** (Bemporad et al. 2002):
when `X`, `U`, and `Xf` are convex polyhedra, `mpcPolicy` is `LipschitzOnWith Lπ` on the convex
feasible domain `mpcFeasibleDom A B X U Xf N`. -/
theorem exists_lipschitzOnWith_mpcPolicy {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Pf : Matrix n n ℝ}
    {X : Set (EuclideanSpace ℝ n)} {U : Set (EuclideanSpace ℝ m)} {Xf : Set (EuclideanSpace ℝ n)}
    (hX_poly : TauCeti.IsConvexPolyhedron X) (hU_poly : TauCeti.IsConvexPolyhedron U)
    (hXf_poly : TauCeti.IsConvexPolyhedron Xf)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hPf : Pf.PosSemidef) (N : ℕ) :
    ∃ Lπ : ℝ≥0, LipschitzOnWith Lπ (mpcPolicy A B Q R Pf X U Xf N)
      (mpcFeasibleDom A B X U Xf N) := by
  obtain ⟨k, C, Aff, hC, hcov, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.mp
    (isPiecewiseAffineOn_mpcPolicy (A := A) (B := B) hX_poly hU_poly hXf_poly hQ hR hPf N)
  have hconv := convex_mpcFeasibleDom (A := A) (B := B) hX_poly.convex hU_poly.convex
    hXf_poly.convex N
  exact ⟨_, TauCeti.lipschitzOnWith_univ_sup_of_isConvexPolyhedron_cover hconv hC hcov heq⟩

/-! ### Part 3: Explicit piecewise-affine and Lipschitz properties of tube-based Robust MPC -/

/-- **Piecewise affineness of the optimal tube-RMPC pair `rmpcOptPair`** on
`mpcFeasibleDom A B Xbar Ubar Obar (N + 1) + Δ` when `Xbar`, `Ubar`, `Obar`, and `Δ` are convex
polyhedra and `Q.PosDef`, `R.PosDef`, `Plqr.PosSemidef`. -/
theorem isPiecewiseAffineOn_rmpcOptPair {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Plqr : Matrix n n ℝ}
    {Xbar : Set (EuclideanSpace ℝ n)} {Ubar : Set (EuclideanSpace ℝ m)}
    {Obar Δ : Set (EuclideanSpace ℝ n)}
    (hXb_poly : TauCeti.IsConvexPolyhedron Xbar) (hUb_poly : TauCeti.IsConvexPolyhedron Ubar)
    (hO_poly : TauCeti.IsConvexPolyhedron Obar) (hΔ_poly : TauCeti.IsConvexPolyhedron Δ)
    (hQ : Q.PosDef) (hR : R.PosDef) (hP : Plqr.PosSemidef) (N : ℕ) :
    TauCeti.IsPiecewiseAffineOn (rmpcOptPair A B Q R Plqr Xbar Ubar Obar Δ (N + 1))
      (mpcFeasibleDom A B Xbar Ubar Obar (N + 1) + Δ) := by
  classical
  let ι := n ⊕ (Fin (N + 1) × m)
  let Xproj : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ n :=
    (toLpCLM n).comp
      (ContinuousLinearMap.pi fun i : n ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) (Sum.inl i))
  let Uraw : (ι → ℝ) →L[ℝ] (Fin (N + 1) × m → ℝ) :=
    ContinuousLinearMap.pi fun q : Fin (N + 1) × m ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) (Sum.inr q)
  let Uproj : Fin (N + 1) → (ι → ℝ) →L[ℝ] (m → ℝ) := fun k ↦
    ContinuousLinearMap.pi fun j : m ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) (Sum.inr (k, j))
  let TrajCLM : ℕ → (ι → ℝ) →L[ℝ] (n → ℝ) := fun k ↦
    (ofLpCLM n).comp ((linearTrajLinear A B (N + 1) k).comp (Xproj.prod Uraw))
  have htraj_eq : ∀ (k : ℕ) (p : ι → ℝ),
      (linearTraj A B (Xproj p)
        (fun s ↦ WithLp.toLp 2 (fun j ↦ p (Sum.inr (s, j)))) k).ofLp = TrajCLM k p :=
    fun k p ↦ (congrArg WithLp.ofLp (linearTrajLinear_apply A B (N + 1) k (Xproj p) (Uraw p))).symm
  let M_x : ℕ → Matrix n ι ℝ := fun k ↦ matrixOfLinearMap (TrajCLM k).toLinearMap
  let M_c : Fin (N + 1) → Matrix m ι ℝ := fun k ↦ matrixOfLinearMap (Uproj k).toLinearMap
  have hMx_mul : ∀ k p, M_x k *ᵥ p = TrajCLM k p := fun k p ↦ matrixOfLinearMap_mulVec _ p
  have hMc_mul : ∀ k p, M_c k *ᵥ p = Uproj k p := fun k p ↦ matrixOfLinearMap_mulVec _ p
  let H : Matrix ι ι ℝ :=
    2 • ((∑ k : Fin (N + 1), ((M_x k.1)ᵀ * Q * M_x k.1 + (M_c k)ᵀ * R * M_c k)) +
      (M_x (N + 1))ᵀ * Plqr * M_x (N + 1))
  let gAff : EuclideanSpace ℝ n →ᴬ[ℝ] (ι → ℝ) := ContinuousAffineMap.const ℝ _ 0
  have hQ_symm : Q.IsSymm := hQ.isHermitian.isSymm
  have hR_symm : R.IsSymm := hR.isHermitian.isSymm
  have hP_symm : Plqr.IsSymm := hP.isHermitian.isSymm
  have hcost_qp : ∀ p : ι → ℝ,
      mpcCost A B Q R Plqr (N + 1) (Xproj p)
        (fun s ↦ WithLp.toLp 2 (fun j ↦ p (Sum.inr (s, j)))) =
      Optimization.qpObj H 0 p := by
    intro p
    rw [mpcCost_def, Optimization.qpObj_zero_grad]
    simp only [stageCost_def, htraj_eq]
    have hqx : ∀ (k : ℕ) {S : Matrix n n ℝ},
        TrajCLM k p ⬝ᵥ (S *ᵥ TrajCLM k p) = p ⬝ᵥ (((M_x k)ᵀ * S * M_x k) *ᵥ p) := fun k S ↦ by
      rw [← hMx_mul k p, quad_form_mulVec]
    have hqu : ∀ k : Fin (N + 1),
        (WithLp.toLp 2 fun j ↦ p (Sum.inr (k, j))).ofLp ⬝ᵥ
          (R *ᵥ (WithLp.toLp 2 fun j ↦ p (Sum.inr (k, j))).ofLp) =
        p ⬝ᵥ (((M_c k)ᵀ * R * M_c k) *ᵥ p) := fun k ↦ by
      rw [show (WithLp.toLp 2 fun j ↦ p (Sum.inr (k, j))).ofLp = M_c k *ᵥ p from (hMc_mul k p).symm]
      exact quad_form_mulVec (M_c k) R p
    simp_rw [hqx, hqu]
    dsimp only [H]
    simp only [Matrix.smul_mulVec, dotProduct_smul, Matrix.add_mulVec,
      dotProduct_add, Matrix.sum_mulVec, dotProduct_sum]
    rw [nsmul_eq_mul]
    ring
  have hH_symm : H.IsSymm := by
    have htx : ∀ (k : ℕ) {S : Matrix n n ℝ}, S.IsSymm → ((M_x k)ᵀ * S * M_x k).IsSymm :=
      fun k S hS ↦ by
        rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          hS.eq, Matrix.mul_assoc]
    have htc : ∀ k : Fin (N + 1), ((M_c k)ᵀ * R * M_c k).IsSymm := fun k ↦ by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hR_symm.eq, Matrix.mul_assoc]
    dsimp only [H]
    exact ((isSymm_finset_sum fun k _ ↦ (htx k.1 hQ_symm).add (htc k)).add
      (htx (N + 1) hP_symm)).smul 2
  have hH_pos : H.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr hH_symm) fun p hp ↦ ?_
    have hex : Xproj p ≠ 0 ∨ ∃ k : Fin (N + 1), Uproj k p ≠ 0 := by
      by_contra hall; push Not at hall
      apply hp; ext q
      rcases q with i | ⟨k, j⟩
      · exact congr_fun (congrArg WithLp.ofLp hall.1) i
      · exact congr_fun (hall.2 k) j
    have h0_eq := hcost_qp p
    rw [Optimization.qpObj_zero_grad] at h0_eq
    let uSeq : Fin (N + 1) → EuclideanSpace ℝ m :=
      fun s ↦ WithLp.toLp 2 (fun j ↦ p (Sum.inr (s, j)))
    have hcost_pos : 0 < mpcCost A B Q R Plqr (N + 1) (Xproj p) uSeq := by
      rw [mpcCost_def]
      have hterm_nn : 0 ≤ (linearTraj A B (Xproj p) uSeq (N + 1)).ofLp ⬝ᵥ
          (Plqr *ᵥ (linearTraj A B (Xproj p) uSeq (N + 1)).ofLp) := by
        simpa using hP.dotProduct_mulVec_nonneg _
      rcases hex with hx0 | ⟨k₀, hk₀⟩
      · have hs0 : 0 < stageCost Q R (linearTraj A B (Xproj p) uSeq 0) (uSeq 0) := by
          rw [stageCost_def, linearTraj_zero]
          have hQp : 0 < (Xproj p).ofLp ⬝ᵥ (Q *ᵥ (Xproj p).ofLp) :=
            hQ.dotProduct_mulVec_pos fun h ↦ hx0 (by ext i; exact congr_fun h i)
          have hRnn : 0 ≤ (uSeq 0).ofLp ⬝ᵥ (R *ᵥ (uSeq 0).ofLp) := by
            simpa using hR.posSemidef.dotProduct_mulVec_nonneg _
          linarith
        have hsum_pos : 0 < ∑ k : Fin (N + 1),
            stageCost Q R (linearTraj A B (Xproj p) uSeq k.1) (uSeq k) :=
          lt_of_lt_of_le hs0 (Finset.single_le_sum
            (f := fun k : Fin (N + 1) ↦
              stageCost Q R (linearTraj A B (Xproj p) uSeq k.1) (uSeq k))
            (fun k _ ↦ stageCost_nonneg hQ.posSemidef hR.posSemidef _ _) (Finset.mem_univ 0))
        linarith
      · have hsk : 0 < stageCost Q R (linearTraj A B (Xproj p) uSeq k₀.1) (uSeq k₀) := by
          rw [stageCost_def]
          have hQnn : 0 ≤ (linearTraj A B (Xproj p) uSeq k₀.1).ofLp ⬝ᵥ
              (Q *ᵥ (linearTraj A B (Xproj p) uSeq k₀.1).ofLp) := by
            simpa using hQ.posSemidef.dotProduct_mulVec_nonneg _
          have hRp : 0 < (Uproj k₀ p) ⬝ᵥ (R *ᵥ (Uproj k₀ p)) := by
            simpa using hR.dotProduct_mulVec_pos hk₀
          have hequ : (uSeq k₀).ofLp = Uproj k₀ p := rfl
          rw [hequ]; linarith
        have hsum_pos : 0 < ∑ k : Fin (N + 1),
            stageCost Q R (linearTraj A B (Xproj p) uSeq k.1) (uSeq k) :=
          lt_of_lt_of_le hsk (Finset.single_le_sum
            (f := fun k : Fin (N + 1) ↦
              stageCost Q R (linearTraj A B (Xproj p) uSeq k.1) (uSeq k))
            (fun k _ ↦ stageCost_nonneg hQ.posSemidef hR.posSemidef _ _) (Finset.mem_univ k₀))
        linarith
    have hstar : star p ⬝ᵥ (H *ᵥ p) = p ⬝ᵥ (H *ᵥ p) := by simp
    rw [hstar]; linarith
  obtain ⟨kXb, gXb, rfl⟩ := TauCeti.isConvexPolyhedron_iff.mp hXb_poly
  obtain ⟨kUb, gUb, rfl⟩ := TauCeti.isConvexPolyhedron_iff.mp hUb_poly
  obtain ⟨kO, gO, rfl⟩ := TauCeti.isConvexPolyhedron_iff.mp hO_poly
  obtain ⟨kΔ, gΔ, rfl⟩ := TauCeti.isConvexPolyhedron_iff.mp hΔ_poly
  let Xb₀ : Set (EuclideanSpace ℝ n) := {x | ∀ i, gXb i x ≤ 0}
  let Ub₀ : Set (EuclideanSpace ℝ m) := {u | ∀ i, gUb i u ≤ 0}
  let O₀ : Set (EuclideanSpace ℝ n) := {x | ∀ i, gO i x ≤ 0}
  let Δ₀ : Set (EuclideanSpace ℝ n) := {d | ∀ i, gΔ i d ≤ 0}
  let κ := (Fin (N + 1) × Fin kXb) ⊕ (Fin (N + 1) × Fin kUb) ⊕ Fin kO ⊕ Fin kΔ
  let diffCLM : (EuclideanSpace ℝ n × (ι → ℝ)) →L[ℝ] EuclideanSpace ℝ n :=
    ContinuousLinearMap.fst ℝ _ _ - Xproj.comp (ContinuousLinearMap.snd ℝ _ _)
  let ineqPair : κ → (EuclideanSpace ℝ n × (ι → ℝ)) →ᴬ[ℝ] ℝ := fun c ↦
    match c with
    | Sum.inl (s, i) =>
        (gXb i).comp ((linearTrajLinear A B (N + 1) s.1).comp
          ((Xproj.prod Uraw).comp (ContinuousLinearMap.snd ℝ _ _))).toContinuousAffineMap
    | Sum.inr (Sum.inl (s, i)) =>
        (gUb i).comp (((toLpCLM m).comp (Uproj s)).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ n) (ι → ℝ))).toContinuousAffineMap
    | Sum.inr (Sum.inr (Sum.inl i)) =>
        (gO i).comp ((linearTrajLinear A B (N + 1) (N + 1)).comp
          ((Xproj.prod Uraw).comp (ContinuousLinearMap.snd ℝ _ _))).toContinuousAffineMap
    | Sum.inr (Sum.inr (Sum.inr i)) =>
        (gΔ i).comp diffCLM.toContinuousAffineMap
  let C_lin : (ι → ℝ) →L[ℝ] (κ → ℝ) :=
    ContinuousLinearMap.pi fun c : κ ↦
      (ineqPair c).contLinear.comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ n) (ι → ℝ))
  let C_mat : Matrix κ ι ℝ := matrixOfLinearMap C_lin.toLinearMap
  have hC_mul : ∀ p : ι → ℝ, C_mat *ᵥ p = C_lin p := matrixOfLinearMap_mulVec _
  let bAff0 : κ → ℝ := fun c ↦ -ineqPair c (0, 0)
  let bAff_lin : EuclideanSpace ℝ n →L[ℝ] (κ → ℝ) :=
    ContinuousLinearMap.pi fun c : κ ↦
      -((ineqPair c).contLinear.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ n) (ι → ℝ)))
  let bAff : EuclideanSpace ℝ n →ᴬ[ℝ] (κ → ℝ) :=
    bAff_lin.toContinuousAffineMap + ContinuousAffineMap.const ℝ _ bAff0
  have hineq_decomp : ∀ (c : κ) (x : EuclideanSpace ℝ n) (p : ι → ℝ),
      ineqPair c (x, p) ≤ 0 ↔ (C_mat *ᵥ p) c ≤ bAff x c := fun c x p ↦ by
    have hv := (ineqPair c).map_vadd (0, 0) (x, p)
    have hv' : ineqPair c (x, p) =
        (ineqPair c).contLinear (ContinuousLinearMap.inl ℝ _ _ x) +
        (ineqPair c).contLinear (ContinuousLinearMap.inr ℝ _ _ p) +
        ineqPair c (0, 0) := by
      have hpair : (x, p) = ContinuousLinearMap.inl ℝ _ _ x + ContinuousLinearMap.inr ℝ _ _ p := by
        ext <;> simp
      have hv2 : (x, p) +ᵥ ((0 : EuclideanSpace ℝ n), (0 : ι → ℝ)) = (x, p) := by simp
      rw [hv2] at hv
      rw [hv, vadd_eq_add, hpair, map_add, ContinuousAffineMap.coe_contLinear]
    rw [hC_mul p]
    change ineqPair c (x, p) ≤ 0 ↔
      (ineqPair c).contLinear (ContinuousLinearMap.inr ℝ _ _ p) ≤
        -(ineqPair c).contLinear (ContinuousLinearMap.inl ℝ _ _ x) + (-ineqPair c (0, 0))
    rw [hv']
    constructor <;> intro h <;> linarith
  have hadm_iff_qp : ∀ (x : EuclideanSpace ℝ n) (p : ι → ℝ),
      IsRMPCAdmissible A B Xb₀ Ub₀ O₀ Δ₀ (N + 1) x (Xproj p)
        (fun s ↦ WithLp.toLp 2 (fun j ↦ p (Sum.inr (s, j)))) ↔
      Optimization.IsQPFeasible C_mat (bAff x) p := fun x p ↦ by
    rw [isRMPCAdmissible_iff, isMPCAdmissible_iff, Optimization.isQPFeasible_iff]
    constructor
    · rintro ⟨⟨hXU, hO_end⟩, hΔ_in⟩ c
      rw [← hineq_decomp c x p]
      rcases c with ⟨s, i⟩ | ⟨s, i⟩ | i | i
      · change gXb i (linearTrajLinear A B (N + 1) s.1 (Xproj p, Uraw p)) ≤ 0
        rw [linearTrajLinear_apply]; exact (hXU s).1 i
      · exact (hXU s).2 i
      · change gO i (linearTrajLinear A B (N + 1) (N + 1) (Xproj p, Uraw p)) ≤ 0
        rw [linearTrajLinear_apply]; exact hO_end i
      · exact hΔ_in i
    · intro hfeas
      refine ⟨⟨fun s ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_⟩, fun i ↦ ?_⟩
      · have h := (hineq_decomp (Sum.inl (s, i)) x p).mpr (hfeas (Sum.inl (s, i)))
        change gXb i (linearTrajLinear A B (N + 1) s.1 (Xproj p, Uraw p)) ≤ 0 at h
        rwa [linearTrajLinear_apply] at h
      · exact (hineq_decomp (Sum.inr (Sum.inl (s, i))) x p).mpr
          (hfeas (Sum.inr (Sum.inl (s, i))))
      · have h := (hineq_decomp (Sum.inr (Sum.inr (Sum.inl i))) x p).mpr
          (hfeas (Sum.inr (Sum.inr (Sum.inl i))))
        change gO i (linearTrajLinear A B (N + 1) (N + 1) (Xproj p, Uraw p)) ≤ 0 at h
        rwa [linearTrajLinear_apply] at h
      · exact (hineq_decomp (Sum.inr (Sum.inr (Sum.inr i))) x p).mpr
          (hfeas (Sum.inr (Sum.inr (Sum.inr i))))
  let pOpt : EuclideanSpace ℝ n → (ι → ℝ) := fun x q ↦
    match q with
    | Sum.inl i => (rmpcOptPair A B Q R Plqr Xb₀ Ub₀ O₀ Δ₀ (N + 1) x).1.ofLp i
    | Sum.inr (s, j) => ((rmpcOptPair A B Q R Plqr Xb₀ Ub₀ O₀ Δ₀ (N + 1) x).2 s).ofLp j
  have hrec1 : ∀ x, Xproj (pOpt x) = rmpcRefState A B Q R Plqr Xb₀ Ub₀ O₀ Δ₀ (N + 1) x :=
    fun x ↦ by rw [rmpcRefState_def]; ext i; rfl
  have hrec2 : ∀ x, (fun s ↦ WithLp.toLp 2 (fun j ↦ pOpt x (Sum.inr (s, j)))) =
      rmpcOptSeq A B Q R Plqr Xb₀ Ub₀ O₀ Δ₀ (N + 1) x :=
    fun x ↦ by rw [rmpcOptSeq_def]
  have hpOpt_primal : ∀ x ∈ mpcFeasibleDom A B Xb₀ Ub₀ O₀ (N + 1) + Δ₀,
      Optimization.IsQPPrimalOpt H (gAff x) C_mat (bAff x) (pOpt x) := by
    intro x hx
    obtain ⟨hadm, hmin⟩ := isRMPCAdmissible_and_isMinOn_rmpcOptPair
      (TauCeti.isConvexPolyhedron_setOf_forall gXb).isClosed
      (TauCeti.isConvexPolyhedron_setOf_forall gXb).convex
      (TauCeti.isConvexPolyhedron_setOf_forall gUb).isClosed
      (TauCeti.isConvexPolyhedron_setOf_forall gUb).convex
      (TauCeti.isConvexPolyhedron_setOf_forall gO).isClosed
      (TauCeti.isConvexPolyhedron_setOf_forall gO).convex
      (TauCeti.isConvexPolyhedron_setOf_forall gΔ).isClosed
      (TauCeti.isConvexPolyhedron_setOf_forall gΔ).convex
      hQ hR hP N hx
    have hhadm : IsRMPCAdmissible A B Xb₀ Ub₀ O₀ Δ₀ (N + 1) x (Xproj (pOpt x))
        (fun s ↦ WithLp.toLp 2 (fun j ↦ pOpt x (Sum.inr (s, j)))) := by
      rw [hrec1 x, hrec2 x]; exact hadm
    refine ⟨(hadm_iff_qp x (pOpt x)).mp hhadm, fun q hq ↦ ?_⟩
    have hq_adm := (hadm_iff_qp x q).mpr hq
    have hle := isMinOn_iff.mp hmin
      (Xproj q, fun s ↦ WithLp.toLp 2 (fun j ↦ q (Sum.inr (s, j)))) hq_adm
    have hc1 := hcost_qp (pOpt x)
    have hc2 := hcost_qp q
    rw [hrec1 x, hrec2 x, rmpcRefState_def, rmpcOptSeq_def] at hc1
    change Optimization.qpObj H 0 (pOpt x) ≤ Optimization.qpObj H 0 q
    linarith
  have hpOpt_pa : TauCeti.IsPiecewiseAffineOn pOpt
      (mpcFeasibleDom A B Xb₀ Ub₀ O₀ (N + 1) + Δ₀) :=
    isPiecewiseAffineOn_parametricQP hH_pos C_mat gAff bAff _ pOpt hpOpt_primal
  let unpak : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ n × (Fin (N + 1) → EuclideanSpace ℝ m) :=
    Xproj.prod (ContinuousLinearMap.pi fun s : Fin (N + 1) ↦ (toLpCLM m).comp (Uproj s))
  exact ((unpak.isPiecewiseAffineOn univ).comp hpOpt_pa (mapsTo_univ _ _)).congr fun x _ ↦ by
    ext : 1
    · exact hrec1 x
    · exact hrec2 x

/-- **Piecewise affineness of `rmpcPolicy`** on `mpcFeasibleDom A B Xbar Ubar Obar (N + 1) + Δ`
when `Xbar`, `Ubar`, `Obar`, and `Δ` are convex polyhedra. -/
theorem isPiecewiseAffineOn_rmpcPolicy {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Plqr : Matrix n n ℝ} (K : Matrix m n ℝ)
    {Xbar : Set (EuclideanSpace ℝ n)} {Ubar : Set (EuclideanSpace ℝ m)}
    {Obar Δ : Set (EuclideanSpace ℝ n)}
    (hXb_poly : TauCeti.IsConvexPolyhedron Xbar) (hUb_poly : TauCeti.IsConvexPolyhedron Ubar)
    (hO_poly : TauCeti.IsConvexPolyhedron Obar) (hΔ_poly : TauCeti.IsConvexPolyhedron Δ)
    (hQ : Q.PosDef) (hR : R.PosDef) (hP : Plqr.PosSemidef) (N : ℕ) :
    TauCeti.IsPiecewiseAffineOn (rmpcPolicy A B Q R Plqr K Xbar Ubar Obar Δ (N + 1))
      (mpcFeasibleDom A B Xbar Ubar Obar (N + 1) + Δ) := by
  let dom := mpcFeasibleDom A B Xbar Ubar Obar (N + 1) + Δ
  have hpair := isPiecewiseAffineOn_rmpcOptPair (A := A) (B := B)
    hXb_poly hUb_poly hO_poly hΔ_poly hQ hR hP N
  have href : TauCeti.IsPiecewiseAffineOn (rmpcRefState A B Q R Plqr Xbar Ubar Obar Δ (N + 1))
      dom :=
    (((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ n)
      (Fin (N + 1) → EuclideanSpace ℝ m)).isPiecewiseAffineOn univ).comp
      hpair (mapsTo_univ _ _)).congr fun x _ ↦ (rmpcRefState_def _ _ _ _ _ _ _ _ _ _ x).symm
  have hu0 : TauCeti.IsPiecewiseAffineOn
      (fun x ↦ rmpcOptSeq A B Q R Plqr Xbar Ubar Obar Δ (N + 1) x 0) dom :=
    ((((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (N + 1) ↦ EuclideanSpace ℝ m) 0).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ n)
        (Fin (N + 1) → EuclideanSpace ℝ m))).isPiecewiseAffineOn univ).comp
      hpair (mapsTo_univ _ _)).congr fun x _ ↦ by
      rw [Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.proj_apply, ← rmpcOptSeq_def]
  have hid : TauCeti.IsPiecewiseAffineOn (fun x : EuclideanSpace ℝ n ↦ x) dom :=
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n)).isPiecewiseAffineOn dom
  have hKdiff : TauCeti.IsPiecewiseAffineOn
      (fun x ↦ matCLM K (x - rmpcRefState A B Q R Plqr Xbar Ubar Obar Δ (N + 1) x)) dom :=
    ((matCLM K).isPiecewiseAffineOn univ).comp (hid.sub href) (mapsTo_univ _ _)
  exact (hu0.add hKdiff).congr fun x _ ↦ (rmpcPolicy_succ A B Q R Plqr K Xbar Ubar Obar Δ N x).symm

/-- **Global Lipschitz continuity of `rmpcPolicy`** on
`mpcFeasibleDom A B Xbar Ubar Obar (N + 1) + Δ` when `Xbar`, `Ubar`, `Obar`, and `Δ` are convex
polyhedra. -/
theorem exists_lipschitzOnWith_rmpcPolicy {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Plqr : Matrix n n ℝ} (K : Matrix m n ℝ)
    {Xbar : Set (EuclideanSpace ℝ n)} {Ubar : Set (EuclideanSpace ℝ m)}
    {Obar Δ : Set (EuclideanSpace ℝ n)}
    (hXb_poly : TauCeti.IsConvexPolyhedron Xbar) (hUb_poly : TauCeti.IsConvexPolyhedron Ubar)
    (hO_poly : TauCeti.IsConvexPolyhedron Obar) (hΔ_poly : TauCeti.IsConvexPolyhedron Δ)
    (hQ : Q.PosDef) (hR : R.PosDef) (hP : Plqr.PosSemidef) (N : ℕ) :
    ∃ Lπ : ℝ≥0, LipschitzOnWith Lπ (rmpcPolicy A B Q R Plqr K Xbar Ubar Obar Δ (N + 1))
      (mpcFeasibleDom A B Xbar Ubar Obar (N + 1) + Δ) := by
  obtain ⟨k, C, Aff, hC, hcov, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.mp
    (isPiecewiseAffineOn_rmpcPolicy (A := A) (B := B) K hXb_poly hUb_poly hO_poly hΔ_poly
      hQ hR hP N)
  have hconv_dom : Convex ℝ (mpcFeasibleDom A B Xbar Ubar Obar (N + 1) + Δ) :=
    (convex_mpcFeasibleDom (A := A) (B := B) hXb_poly.convex hUb_poly.convex
      hO_poly.convex (N + 1)).add hΔ_poly.convex
  exact ⟨_, TauCeti.lipschitzOnWith_univ_sup_of_isConvexPolyhedron_cover hconv_dom hC hcov heq⟩

end ExplicitMPC

end Papers.arxiv_2210_09206
