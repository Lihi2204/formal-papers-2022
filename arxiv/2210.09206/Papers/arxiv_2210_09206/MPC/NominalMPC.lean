module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kwangjun Ahn, Zakaria Mhammedi, Horia Mania, Zhang-Wei Hong, Ali Jadbabaie,
"Model Predictive Control via On-Policy Imitation Learning", arXiv:2210.09206 (v1),
https://arxiv.org/abs/2210.09206. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.Minimax.ParametricEnvelope
public import Papers.arxiv_2210_09206.MPC.LinearSystem

/-!
# Nominal Constrained Linear MPC: Existence, Persistent Feasibility, and LQR Agreement

Formalization of Section 3 of `arXiv:2210.09206v1`:
existence and uniqueness of the constrained MPC minimizer via strong convexity on
`EuclideanSpace ℝ`, receding-horizon policy `mpcPolicy` and value `mpcValue`, persistent
feasibility (`mpc_persistent_feasibility`), Bellman value decrease
(`mpcValue_step_le_sub_stageCost`), and exact agreement with unconstrained LQR on
`maxLQRPosInvariant` (`mpcValue_eq_quad_of_mem_maxLQRPosInvariant`,
`mpcPolicy_eq_klqr_of_mem_maxLQRPosInvariant`).

## Main declarations

- `Papers.arxiv_2210_09206.flatControl`, `unflatControl`, `existsUnique_isMPCMinimizer`,
  `mpcOptSeq`, `mpcOptSeq_def`, `mpcValue`, `mpcValue_def`, `mpcPolicy`, `mpcPolicy_def`,
  `mpcPolicy_succ`, `isMPCAdmissible_and_isMinOn_mpcOptSeq`, `mpcOptSeq_eq_iff`,
  `mpcValue_le_of_isMPCAdmissible`.
- `Papers.arxiv_2210_09206.mpcShiftSeq`, `mpcShiftSeq_def`, `mpcShiftSeq_castSucc`,
  `mpcShiftSeq_last`, `isMPCAdmissible_mpcShiftSeq`, `mpc_persistent_feasibility`,
  `mpcValue_step_le_sub_stageCost`, `mpcValue_eq_quad_of_mem_maxLQRPosInvariant`,
  `mpcPolicy_eq_klqr_of_mem_maxLQRPosInvariant`.

## Source correspondence

In `main.tex` (`arXiv:2210.09206v1`):
- Section 3: `existsUnique_isMPCMinimizer`, `mpcOptSeq`, `mpcValue`,
  `mpcPolicy`, `mpc_persistent_feasibility`, `mpcValue_step_le_sub_stageCost`.
- Section 3: `mpcValue_eq_quad_of_mem_maxLQRPosInvariant`,
  `mpcPolicy_eq_klqr_of_mem_maxLQRPosInvariant`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_09206

open Filter Set Topology
open scoped Matrix InnerProductSpace Pointwise

section FlatDecisionHelpers

private lemma real_norm_sq_euclidean {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq x

private lemma quad_nonneg {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (x : EuclideanSpace ℝ ι) : 0 ≤ x.ofLp ⬝ᵥ (S *ᵥ x.ofLp) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg x.ofLp

lemma continuous_toLp_proj {ι κ : Type*} [Finite ι] [Finite κ] (e : κ ↪ ι) :
    Continuous (fun u : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 (fun j ↦ u (e j))) := by
  have := Fintype.ofFinite ι; have := Fintype.ofFinite κ; classical
  refine LipschitzWith.continuous (K := 1) ?_
  rw [lipschitzWith_iff_dist_le_mul]; intro u₁ u₂
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]; refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have hle : ∑ j : κ, (u₁ (e j) - u₂ (e j)) * (u₁ (e j) - u₂ (e j)) ≤
      ∑ i : ι, (u₁ i - u₂ i) * (u₁ i - u₂ i) := by
    rw [← Finset.sum_image (f := fun i ↦ (u₁ i - u₂ i) * (u₁ i - u₂ i))
      (fun _ _ _ _ h ↦ e.injective h)]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ mul_self_nonneg _
  simpa [real_norm_sq_euclidean, dotProduct] using hle

/-- Reshape a flattened finite-horizon control vector into `Fin N → EuclideanSpace ℝ m`. -/
def flatControl {m : Type*} {N : ℕ} (u : EuclideanSpace ℝ (Fin N × m)) :
    Fin N → EuclideanSpace ℝ m := fun k ↦ WithLp.toLp 2 (fun i ↦ u (k, i))

/-- Flatten a control sequence `Fin N → EuclideanSpace ℝ m` into `EuclideanSpace ℝ (Fin N × m)`.
-/
def unflatControl {m : Type*} {N : ℕ} (u : Fin N → EuclideanSpace ℝ m) :
    EuclideanSpace ℝ (Fin N × m) := WithLp.toLp 2 (fun p : Fin N × m ↦ u p.1 p.2)

lemma flatControl_unflatControl {m : Type*} {N : ℕ} (u : Fin N → EuclideanSpace ℝ m) :
    flatControl (unflatControl u) = u := by funext k; ext i; rfl

lemma flatControl_add {m : Type*} {N : ℕ} (u₁ u₂ : EuclideanSpace ℝ (Fin N × m)) :
    flatControl (u₁ + u₂) = flatControl u₁ + flatControl u₂ := by funext k; ext i; rfl

lemma flatControl_smul {m : Type*} {N : ℕ} (c : ℝ) (u : EuclideanSpace ℝ (Fin N × m)) :
    flatControl (c • u) = c • flatControl u := by funext k; ext i; rfl

lemma continuous_flatControl_coord {m : Type*} {N : ℕ} [Finite m] (k : Fin N) :
    Continuous (fun u : EuclideanSpace ℝ (Fin N × m) ↦ flatControl u k) := by
  have := Fintype.ofFinite m
  exact continuous_toLp_proj ⟨fun i ↦ (k, i), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩

end FlatDecisionHelpers

section MPCOptimalityCore
variable {n m : Type*} [Fintype n] [Fintype m]

private lemma norm_sq_flatControl_sum {N : ℕ} (u : EuclideanSpace ℝ (Fin N × m)) :
    (∑ k : Fin N, ‖(flatControl u : Fin N → EuclideanSpace ℝ m) k‖ ^ 2) = ‖u‖ ^ 2 := by
  simp only [real_norm_sq_euclidean, dotProduct]
  exact (Fintype.sum_prod_type' fun k i ↦ u.ofLp (k, i) * u.ofLp (k, i)).symm

lemma continuous_linearTraj_comp {E : Type*} [TopologicalSpace E] {N : ℕ}
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : E → EuclideanSpace ℝ n) (hx₀ : Continuous x₀)
    (u : Fin N → E → EuclideanSpace ℝ m) (hu : ∀ k : Fin N, Continuous (u k)) (k : ℕ) :
    Continuous (fun z : E ↦ linearTraj A B (x₀ z) (fun j ↦ u j z) k) := by
  induction k with | zero => exact hx₀ | succ k ih =>
    by_cases hk : k < N
    · rw [show (fun z : E ↦ linearTraj A B (x₀ z) (fun j ↦ u j z) (k + 1)) =
          fun z ↦ matCLM A (linearTraj A B (x₀ z) (fun j ↦ u j z) k) + matCLM B (u ⟨k, hk⟩ z) by
        ext z; rw [linearTraj_succ_of_lt _ _ _ _ hk]]
      exact ((matCLM A).continuous.comp ih).add ((matCLM B).continuous.comp (hu ⟨k, hk⟩))
    · rw [show (fun z : E ↦ linearTraj A B (x₀ z) (fun j ↦ u j z) (k + 1)) =
          fun z ↦ matCLM A (linearTraj A B (x₀ z) (fun j ↦ u j z) k) by
        funext z; exact linearTraj_succ_of_not_lt A B _ _ hk]; exact (matCLM A).continuous.comp ih

lemma continuous_mpcCost_comp {E : Type*} [TopologicalSpace E]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (Pf : Matrix n n ℝ) (N : ℕ) (x₀ : E → EuclideanSpace ℝ n) (hx₀ : Continuous x₀)
    (u : Fin N → E → EuclideanSpace ℝ m) (hu : ∀ k : Fin N, Continuous (u k)) :
    Continuous (fun z : E ↦ mpcCost A B Q R Pf N (x₀ z) (fun j ↦ u j z)) := by
  have hsum : ∀ s : Finset (Fin N), Continuous (fun z : E ↦
      ∑ k ∈ s, stageCost Q R (linearTraj A B (x₀ z) (fun j ↦ u j z) k.1) (u k z)) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert k s hk ih =>
      rw [show (fun z : E ↦
          ∑ j ∈ insert k s, stageCost Q R (linearTraj A B (x₀ z) (fun i ↦ u i z) j.1) (u j z)) =
          fun z ↦ ((linearTraj A B (x₀ z) (fun i ↦ u i z) k.1).ofLp ⬝ᵥ
              (Q *ᵥ (linearTraj A B (x₀ z) (fun i ↦ u i z) k.1).ofLp) +
            (u k z).ofLp ⬝ᵥ (R *ᵥ (u k z).ofLp)) +
            ∑ j ∈ s, stageCost Q R (linearTraj A B (x₀ z) (fun i ↦ u i z) j.1) (u j z) by
        ext z; rw [Finset.sum_insert hk, stageCost_def]]
      exact (((continuous_quad Q).comp (continuous_linearTraj_comp A B x₀ hx₀ u hu k.1)).add
        ((continuous_quad R).comp (hu k))).add ih
  exact (hsum Finset.univ).add
    ((continuous_quad Pf).comp (continuous_linearTraj_comp A B x₀ hx₀ u hu N))

lemma convexOn_linearTraj_quad {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ}
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {S : Matrix n n ℝ} (hS : S.PosSemidef)
    (Lx : E →ₗ[ℝ] EuclideanSpace ℝ n) (xc : EuclideanSpace ℝ n)
    (Lu : E →ₗ[ℝ] (Fin N → EuclideanSpace ℝ m)) (k : ℕ) :
    ConvexOn ℝ univ (fun z : E ↦ (linearTraj A B (Lx z + xc) (Lu z) k).ofLp ⬝ᵥ
      (S *ᵥ (linearTraj A B (Lx z + xc) (Lu z) k).ofLp)) := by
  let L : E →ₗ[ℝ] EuclideanSpace ℝ n :=
    { toFun := fun z ↦ linearTraj A B (Lx z) (Lu z) k
      map_add' := fun z₁ z₂ ↦ by simp only [map_add]; exact linearTraj_add A B _ _ _ _ k
      map_smul' := fun c z ↦ by simp only [map_smul]; exact linearTraj_smul A B c _ _ k }
  have heq : (fun z : E ↦ (linearTraj A B (Lx z + xc) (Lu z) k).ofLp ⬝ᵥ
      (S *ᵥ (linearTraj A B (Lx z + xc) (Lu z) k).ofLp)) =
      fun z ↦ (L z + linearTraj A B xc (0 : Fin N → EuclideanSpace ℝ m) k).ofLp ⬝ᵥ
        (S *ᵥ (L z + linearTraj A B xc (0 : Fin N → EuclideanSpace ℝ m) k).ofLp) := by
    ext z; have hadd := linearTraj_add A B (Lx z) xc (Lu z) (0 : Fin N → EuclideanSpace ℝ m) k
    rw [add_zero] at hadd; change _ = (linearTraj A B (Lx z) (Lu z) k +
        linearTraj A B xc (0 : Fin N → EuclideanSpace ℝ m) k).ofLp ⬝ᵥ
      (S *ᵥ (linearTraj A B (Lx z) (Lu z) k +
        linearTraj A B xc (0 : Fin N → EuclideanSpace ℝ m) k).ofLp); rw [hadd]
  rw [heq]; exact convexOn_quad hS L (linearTraj A B xc (0 : Fin N → EuclideanSpace ℝ m) k)

private lemma strongConvexOn_of_sub_convexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : ℝ} {f : E → ℝ}
    (hconv : ConvexOn ℝ univ (fun z ↦ f z - μ * ‖z‖ ^ 2)) : StrongConvexOn univ (2 * μ) f := by
  rw [strongConvexOn_iff_convex]; rwa [mul_div_cancel_left₀ μ (two_ne_zero' ℝ)]

lemma strongConvexOn_mpcCost_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Pf : Matrix n n ℝ} (hQ : Q.PosSemidef) (hPf : Pf.PosSemidef) {N : ℕ}
    (Lx : E →ₗ[ℝ] EuclideanSpace ℝ n) (xc : EuclideanSpace ℝ n)
    (Lu : E →ₗ[ℝ] (Fin N → EuclideanSpace ℝ m)) {μ : ℝ} (hμ : 0 < μ)
    (hbase : ConvexOn ℝ univ (fun z : E ↦
      (∑ k : Fin N, (Lu z k).ofLp ⬝ᵥ (R *ᵥ (Lu z k).ofLp)) - μ * ‖z‖ ^ 2)) :
    ∃ μ' > 0, StrongConvexOn univ μ' (fun z : E ↦ mpcCost A B Q R Pf N (Lx z + xc) (Lu z)) := by
  refine ⟨2 * μ, by positivity, strongConvexOn_of_sub_convexOn ?_⟩
  have hterm : ∀ k : ℕ, ∀ {S : Matrix n n ℝ}, S.PosSemidef → ConvexOn ℝ univ
      (fun z : E ↦ (linearTraj A B (Lx z + xc) (Lu z) k).ofLp ⬝ᵥ
        (S *ᵥ (linearTraj A B (Lx z + xc) (Lu z) k).ofLp)) :=
    fun k S hS ↦ convexOn_linearTraj_quad A B hS Lx xc Lu k
  have hconv_x := (convexOn_finset_sum_univ Finset.univ fun (k : Fin N) _ ↦ hterm k.1 hQ).add
    (hterm N hPf)
  rw [show (fun z : E ↦ mpcCost A B Q R Pf N (Lx z + xc) (Lu z) - μ * ‖z‖ ^ 2) = fun z ↦
      ((∑ k : Fin N, (linearTraj A B (Lx z + xc) (Lu z) k.1).ofLp ⬝ᵥ
          (Q *ᵥ (linearTraj A B (Lx z + xc) (Lu z) k.1).ofLp)) +
        (linearTraj A B (Lx z + xc) (Lu z) N).ofLp ⬝ᵥ
          (Pf *ᵥ (linearTraj A B (Lx z + xc) (Lu z) N).ofLp)) +
      ((∑ k : Fin N, (Lu z k).ofLp ⬝ᵥ (R *ᵥ (Lu z k).ofLp)) - μ * ‖z‖ ^ 2) by
    ext z; rw [mpcCost_def, show (∑ k : Fin N, stageCost Q R
        (linearTraj A B (Lx z + xc) (Lu z) k.1) (Lu z k)) =
        (∑ k : Fin N, (linearTraj A B (Lx z + xc) (Lu z) k.1).ofLp ⬝ᵥ
          (Q *ᵥ (linearTraj A B (Lx z + xc) (Lu z) k.1).ofLp)) +
        ∑ k : Fin N, (Lu z k).ofLp ⬝ᵥ (R *ᵥ (Lu z k).ofLp) by
      simp_rw [stageCost_def]; exact Finset.sum_add_distrib]; ring]
  exact hconv_x.add hbase

private lemma strongConvexOn_mpcCost_flat {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Pf : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hPf : Pf.PosSemidef) (N : ℕ) (x : EuclideanSpace ℝ n) :
    ∃ μ > 0, StrongConvexOn univ μ
      (fun u : EuclideanSpace ℝ (Fin N × m) ↦ mpcCost A B Q R Pf N x (flatControl u)) := by
  obtain ⟨μR, _, hμR, _, hbdsR⟩ := exists_pos_quad_bounds hR
  let Lu : EuclideanSpace ℝ (Fin N × m) →ₗ[ℝ] (Fin N → EuclideanSpace ℝ m) :=
    { toFun := flatControl, map_add' := flatControl_add, map_smul' := flatControl_smul }
  have hsum := convexOn_finset_sum_univ Finset.univ fun (k : Fin N) _ ↦
    (convexOn_quad_sub_norm_sq (fun v ↦ (hbdsR v).1) hR).comp_linearMap ((LinearMap.proj k).comp Lu)
  have hbase : ConvexOn ℝ univ (fun u : EuclideanSpace ℝ (Fin N × m) ↦
      (∑ k : Fin N, (Lu u k).ofLp ⬝ᵥ (R *ᵥ (Lu u k).ofLp)) - μR * ‖u‖ ^ 2) := by
    convert hsum using 1; ext u
    simp only [Function.comp_apply, LinearMap.coe_comp, LinearMap.proj_apply, Lu,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, norm_sq_flatControl_sum]
  simpa [Lu] using strongConvexOn_mpcCost_aux (A := A) (B := B) hQ hPf 0 x Lu hμR hbase

lemma existsUnique_isMinOn_via_fn {E α : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (fwd : E → α) (bwd : α → E)
    (hfb : ∀ a, fwd (bwd a) = a) {P : α → Prop} {g : α → ℝ} {μ : ℝ}
    (hC_cl : IsClosed {z : E | P (fwd z)}) (hC_ne : ∃ a : α, P a) (hμ : 0 < μ)
    (hsc : StrongConvexOn {z : E | P (fwd z)} μ (fun z ↦ g (fwd z)))
    (hcont : Continuous (fun z : E ↦ g (fwd z))) : ∃! a : α, P a ∧ IsMinOn g {b | P b} a := by
  obtain ⟨a₀, ha₀⟩ := hC_ne
  obtain ⟨zStar, ⟨hz_P, hz_min⟩, huniq⟩ :=
    PaperLib.Optimization.existsUnique_isMinOn_of_strongConvexOn_closed
      hC_cl ⟨bwd a₀, by simpa only [Set.mem_ofPred_eq, hfb] using ha₀⟩ hμ hsc
      hcont.continuousOn.lowerSemicontinuousOn
  refine ⟨fwd zStar, ⟨hz_P, fun b hb ↦ by
    have hle := isMinOn_iff.mp hz_min (bwd b) (by simpa only [Set.mem_ofPred_eq, hfb] using hb)
    rwa [hfb] at hle⟩, fun b ⟨hb_P, hb_min⟩ ↦ ?_⟩
  have hb_min_E : IsMinOn (fun z ↦ g (fwd z)) {z : E | P (fwd z)} (bwd b) := fun w hw ↦ by
    have hle := isMinOn_iff.mp hb_min (fwd w) hw
    change g (fwd (bwd b)) ≤ g (fwd w); rwa [hfb]
  have heq := congrArg fwd (huniq (bwd b)
    ⟨by simpa only [Set.mem_ofPred_eq, hfb] using hb_P, hb_min_E⟩)
  rwa [hfb] at heq

lemma isClosed_mpcSet_comp {E : Type*} [TopologicalSpace E] {N : ℕ}
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {X : Set (EuclideanSpace ℝ n)}
    {U : Set (EuclideanSpace ℝ m)} {Xf : Set (EuclideanSpace ℝ n)}
    (hX_cl : IsClosed X) (hU_cl : IsClosed U) (hXf_cl : IsClosed Xf)
    (x₀ : E → EuclideanSpace ℝ n) (hx₀ : Continuous x₀)
    (u : Fin N → E → EuclideanSpace ℝ m) (hu : ∀ k : Fin N, Continuous (u k)) :
    IsClosed {z : E | IsMPCAdmissible A B X U Xf N (x₀ z) (fun k ↦ u k z)} := by
  rw [show {z : E | IsMPCAdmissible A B X U Xf N (x₀ z) (fun k ↦ u k z)} =
      (⋂ k : Fin N, ((fun z : E ↦ linearTraj A B (x₀ z) (fun j ↦ u j z) k.1) ⁻¹' X) ∩
        ((fun z : E ↦ u k z) ⁻¹' U)) ∩
      ((fun z : E ↦ linearTraj A B (x₀ z) (fun j ↦ u j z) N) ⁻¹' Xf) by
    ext z; simp only [Set.mem_ofPred_eq, isMPCAdmissible_iff, mem_inter_iff, mem_iInter,
      mem_preimage]]
  exact (isClosed_iInter fun k ↦
    (hX_cl.preimage (continuous_linearTraj_comp A B x₀ hx₀ u hu k.1)).inter
      (hU_cl.preimage (hu k))).inter
    (hXf_cl.preimage (continuous_linearTraj_comp A B x₀ hx₀ u hu N))

lemma convex_mpcSet_comp {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ}
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {X : Set (EuclideanSpace ℝ n)}
    {U : Set (EuclideanSpace ℝ m)} {Xf : Set (EuclideanSpace ℝ n)}
    (hX_cv : Convex ℝ X) (hU_cv : Convex ℝ U) (hXf_cv : Convex ℝ Xf)
    (x₀ : E → EuclideanSpace ℝ n)
    (hx₀_aff : ∀ z₁ z₂ : E, ∀ a b : ℝ, a + b = 1 → x₀ (a • z₁ + b • z₂) = a • x₀ z₁ + b • x₀ z₂)
    (u : Fin N → E → EuclideanSpace ℝ m)
    (hu_aff : ∀ (k : Fin N) (z₁ z₂ : E) (a b : ℝ),
      a + b = 1 → u k (a • z₁ + b • z₂) = a • u k z₁ + b • u k z₂) :
    Convex ℝ {z : E | IsMPCAdmissible A B X U Xf N (x₀ z) (fun k ↦ u k z)} := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  have htraj : ∀ k : ℕ, linearTraj A B (x₀ (a • z₁ + b • z₂)) (fun j ↦ u j (a • z₁ + b • z₂)) k =
      a • linearTraj A B (x₀ z₁) (fun j ↦ u j z₁) k +
        b • linearTraj A B (x₀ z₂) (fun j ↦ u j z₂) k := fun k ↦ by
    rw [hx₀_aff z₁ z₂ a b hab, show (fun j ↦ u j (a • z₁ + b • z₂)) =
        a • (fun j ↦ u j z₁) + b • (fun j ↦ u j z₂) by funext j; exact hu_aff j z₁ z₂ a b hab,
      linearTraj_add, linearTraj_smul, linearTraj_smul]
  refine ⟨fun k ↦ ⟨htraj k.1 ▸ hX_cv (hz₁.1 k).1 (hz₂.1 k).1 ha hb hab, ?_⟩,
    htraj N ▸ hXf_cv hz₁.2 hz₂.2 ha hb hab⟩
  change u k (a • z₁ + b • z₂) ∈ U; rw [hu_aff k z₁ z₂ a b hab]
  exact hU_cv (hz₁.1 k).2 (hz₂.1 k).2 ha hb hab

lemma strongConvexOn_restrict {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {μ : ℝ} {f : E → ℝ} (hC : Convex ℝ C) (hf : StrongConvexOn univ μ f) :
    StrongConvexOn C μ f :=
  ⟨hC, fun u₁ _ u₂ _ _ _ ha hb hab ↦ hf.2 (mem_univ u₁) (mem_univ u₂) ha hb hab⟩

/-- **Existence and uniqueness of the constrained MPC optimal control sequence**
(Eq. `\eqref{eq:mpc}`). -/
theorem existsUnique_isMPCMinimizer {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {Pf : Matrix n n ℝ} {X : Set (EuclideanSpace ℝ n)}
    {U : Set (EuclideanSpace ℝ m)} {Xf : Set (EuclideanSpace ℝ n)}
    (hX_cl : IsClosed X) (hX_cv : Convex ℝ X) (hU_cl : IsClosed U) (hU_cv : Convex ℝ U)
    (hXf_cl : IsClosed Xf) (hXf_cv : Convex ℝ Xf) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hPf : Pf.PosSemidef) (N : ℕ) {x : EuclideanSpace ℝ n} (hx : x ∈ mpcFeasibleDom A B X U Xf N) :
    ∃! u : Fin N → EuclideanSpace ℝ m, IsMPCAdmissible A B X U Xf N x u ∧
      IsMinOn (mpcCost A B Q R Pf N x) {v | IsMPCAdmissible A B X U Xf N x v} u := by
  obtain ⟨μ, hμ, hsc_univ⟩ := strongConvexOn_mpcCost_flat (A := A) (B := B) (Pf := Pf) hQ hR hPf N x
  exact existsUnique_isMinOn_via_fn flatControl unflatControl flatControl_unflatControl
    (isClosed_mpcSet_comp (E := EuclideanSpace ℝ (Fin N × m)) hX_cl hU_cl hXf_cl (fun _ ↦ x)
      continuous_const (fun k u ↦ flatControl u k) continuous_flatControl_coord)
    ((mem_mpcFeasibleDom_iff_exists_isMPCAdmissible A B X U Xf N x).mp hx) hμ
    (strongConvexOn_restrict (convex_mpcSet_comp (E := EuclideanSpace ℝ (Fin N × m))
      hX_cv hU_cv hXf_cv (fun _ ↦ x) (fun _ _ a b hab ↦ by rw [← add_smul, hab, one_smul])
      (fun k u ↦ flatControl u k) (fun k u₁ u₂ a b _ ↦ by
        rw [flatControl_add, flatControl_smul, flatControl_smul]; rfl)) hsc_univ)
    (continuous_mpcCost_comp (E := EuclideanSpace ℝ (Fin N × m)) A B Q R Pf N (fun _ ↦ x)
      continuous_const (fun k u ↦ flatControl u k) continuous_flatControl_coord)

section MPCSolAPI
variable (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
  (Pf : Matrix n n ℝ) (X : Set (EuclideanSpace ℝ n)) (U : Set (EuclideanSpace ℝ m))
  (Xf : Set (EuclideanSpace ℝ n)) (N : ℕ) (x : EuclideanSpace ℝ n)

/-- **Optimal open-loop control sequence** $u^\star(x)$ solving `\eqref{eq:mpc}`. -/
noncomputable def mpcOptSeq : Fin N → EuclideanSpace ℝ m := by
  classical
  exact if h : ∃ u : Fin N → EuclideanSpace ℝ m, IsMPCAdmissible A B X U Xf N x u ∧
      IsMinOn (mpcCost A B Q R Pf N x) {v | IsMPCAdmissible A B X U Xf N x v} u
    then Classical.choose h else 0
theorem mpcOptSeq_def : mpcOptSeq A B Q R Pf X U Xf N x = @dite (Fin N → EuclideanSpace ℝ m)
    (∃ u : Fin N → EuclideanSpace ℝ m, IsMPCAdmissible A B X U Xf N x u ∧
      IsMinOn (mpcCost A B Q R Pf N x) {v | IsMPCAdmissible A B X U Xf N x v} u)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0) := rfl

/-- **Optimal MPC value function** $V^{\mathrm{MPC}}(x) = V_N(x, u^\star(x))$
for `\eqref{eq:mpc}`. -/
noncomputable def mpcValue : ℝ := mpcCost A B Q R Pf N x (mpcOptSeq A B Q R Pf X U Xf N x)
theorem mpcValue_def : mpcValue A B Q R Pf X U Xf N x =
    mpcCost A B Q R Pf N x (mpcOptSeq A B Q R Pf X U Xf N x) := rfl

/-- **Receding-horizon MPC feedback controller** $\pi^{\mathrm{mpc}}(x) = u_0^\star(x)$. -/
noncomputable def mpcPolicy : EuclideanSpace ℝ m :=
  if hN : 0 < N then mpcOptSeq A B Q R Pf X U Xf N x ⟨0, hN⟩ else 0
theorem mpcPolicy_def : mpcPolicy A B Q R Pf X U Xf N x =
    if hN : 0 < N then mpcOptSeq A B Q R Pf X U Xf N x ⟨0, hN⟩ else 0 := rfl

end MPCSolAPI

@[simp, grind =] lemma mpcPolicy_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) (X : Set (EuclideanSpace ℝ n))
    (U : Set (EuclideanSpace ℝ m)) (Xf : Set (EuclideanSpace ℝ n)) (N : ℕ)
    (x : EuclideanSpace ℝ n) : mpcPolicy A B Q R Pf X U Xf (N + 1) x =
      mpcOptSeq A B Q R Pf X U Xf (N + 1) x 0 := by simp [mpcPolicy]

/-- Optimality and admissibility of `mpcOptSeq` whenever `x ∈ mpcFeasibleDom`. -/
theorem isMPCAdmissible_and_isMinOn_mpcOptSeq {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Pf : Matrix n n ℝ} {X : Set (EuclideanSpace ℝ n)}
    {U : Set (EuclideanSpace ℝ m)} {Xf : Set (EuclideanSpace ℝ n)} (hX_cl : IsClosed X)
    (hX_cv : Convex ℝ X) (hU_cl : IsClosed U) (hU_cv : Convex ℝ U) (hXf_cl : IsClosed Xf)
    (hXf_cv : Convex ℝ Xf) (hQ : Q.PosSemidef) (hR : R.PosDef) (hPf : Pf.PosSemidef)
    (N : ℕ) {x : EuclideanSpace ℝ n} (hx : x ∈ mpcFeasibleDom A B X U Xf N) :
    IsMPCAdmissible A B X U Xf N x (mpcOptSeq A B Q R Pf X U Xf N x) ∧
      IsMinOn (mpcCost A B Q R Pf N x) {v | IsMPCAdmissible A B X U Xf N x v}
        (mpcOptSeq A B Q R Pf X U Xf N x) := by
  have hex := (existsUnique_isMPCMinimizer hX_cl hX_cv hU_cl hU_cv hXf_cl hXf_cv
    hQ hR hPf N hx).exists
  rw [mpcOptSeq_def]; simp only [hex, ↓reduceDIte]; exact Classical.choose_spec hex

/-- Characterization of `mpcOptSeq` as the unique constrained minimizer on the feasible set. -/
theorem mpcOptSeq_eq_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {Pf : Matrix n n ℝ} {X : Set (EuclideanSpace ℝ n)}
    {U : Set (EuclideanSpace ℝ m)} {Xf : Set (EuclideanSpace ℝ n)} (hX_cl : IsClosed X)
    (hX_cv : Convex ℝ X) (hU_cl : IsClosed U) (hU_cv : Convex ℝ U) (hXf_cl : IsClosed Xf)
    (hXf_cv : Convex ℝ Xf) (hQ : Q.PosSemidef) (hR : R.PosDef) (hPf : Pf.PosSemidef)
    (N : ℕ) {x : EuclideanSpace ℝ n} (hx : x ∈ mpcFeasibleDom A B X U Xf N)
    (u : Fin N → EuclideanSpace ℝ m) : mpcOptSeq A B Q R Pf X U Xf N x = u ↔
      IsMPCAdmissible A B X U Xf N x u ∧
        IsMinOn (mpcCost A B Q R Pf N x) {v | IsMPCAdmissible A B X U Xf N x v} u :=
  ⟨fun h ↦ h ▸ isMPCAdmissible_and_isMinOn_mpcOptSeq hX_cl hX_cv hU_cl hU_cv hXf_cl hXf_cv hQ hR hPf
      N hx, fun hu ↦ (existsUnique_isMPCMinimizer hX_cl hX_cv hU_cl hU_cv hXf_cl hXf_cv hQ hR hPf
      N hx).unique (isMPCAdmissible_and_isMinOn_mpcOptSeq hX_cl hX_cv hU_cl hU_cv hXf_cl hXf_cv
      hQ hR hPf N hx) hu⟩

lemma mpcValue_le_of_isMPCAdmissible {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {Pf : Matrix n n ℝ} {X : Set (EuclideanSpace ℝ n)}
    {U : Set (EuclideanSpace ℝ m)} {Xf : Set (EuclideanSpace ℝ n)} (hX_cl : IsClosed X)
    (hX_cv : Convex ℝ X) (hU_cl : IsClosed U) (hU_cv : Convex ℝ U) (hXf_cl : IsClosed Xf)
    (hXf_cv : Convex ℝ Xf) (hQ : Q.PosSemidef) (hR : R.PosDef) (hPf : Pf.PosSemidef)
    (N : ℕ) {x : EuclideanSpace ℝ n} {u : Fin N → EuclideanSpace ℝ m}
    (hadm : IsMPCAdmissible A B X U Xf N x u) :
    mpcValue A B Q R Pf X U Xf N x ≤ mpcCost A B Q R Pf N x u :=
  (isMPCAdmissible_and_isMinOn_mpcOptSeq hX_cl hX_cv hU_cl hU_cv hXf_cl hXf_cv
    hQ hR hPf N ((mem_mpcFeasibleDom_iff_exists_isMPCAdmissible A B X U Xf N x).mpr
      ⟨u, hadm⟩)).2 hadm

/-- Shifted control sequence $(u_1, \dots, u_N, K x_{N+1})$ appending terminal linear feedback. -/
noncomputable def mpcShiftSeq {N : ℕ} (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) (u : Fin (N + 1) → EuclideanSpace ℝ m) :
    Fin (N + 1) → EuclideanSpace ℝ m :=
  Fin.snoc (fun i : Fin N ↦ u i.succ) (matCLM K (linearTraj A B x u (N + 1)))
theorem mpcShiftSeq_def {N : ℕ} (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) (u : Fin (N + 1) → EuclideanSpace ℝ m) : mpcShiftSeq A B K x u =
      Fin.snoc (fun i : Fin N ↦ u i.succ) (matCLM K (linearTraj A B x u (N + 1))) := rfl
@[simp, grind =] lemma mpcShiftSeq_castSucc {N : ℕ} (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (u : Fin (N + 1) → EuclideanSpace ℝ m) (j : Fin N) :
    mpcShiftSeq A B K x u j.castSucc = u j.succ := by simp [mpcShiftSeq]
@[simp, grind =] lemma mpcShiftSeq_last {N : ℕ} (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (u : Fin (N + 1) → EuclideanSpace ℝ m) :
    mpcShiftSeq A B K x u (Fin.last N) = matCLM K (linearTraj A B x u (N + 1)) := by
  simp [mpcShiftSeq]

private lemma linearTraj_mpcShiftSeq {N : ℕ} (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (u : Fin (N + 1) → EuclideanSpace ℝ m) :
    (∀ k : Fin (N + 1), linearTraj A B (matCLM A x + matCLM B (u 0))
        (mpcShiftSeq A B K x u) k.1 = linearTraj A B x u (k.1 + 1)) ∧
      linearTraj A B (matCLM A x + matCLM B (u 0)) (mpcShiftSeq A B K x u) (N + 1) =
        matCLM A (linearTraj A B x u (N + 1)) +
          matCLM B (matCLM K (linearTraj A B x u (N + 1))) := by
  have hprefix : ∀ j ≤ N, linearTraj A B (matCLM A x + matCLM B (u 0))
      (mpcShiftSeq A B K x u) j = linearTraj A B x u (j + 1) := fun j hj ↦ by
    induction j with
    | zero =>
      rw [linearTraj_zero, linearTraj_succ_of_lt A B x u (Nat.zero_lt_succ N), linearTraj_zero]; rfl
    | succ j ih =>
      have hjN : j < N := Nat.lt_of_succ_le hj
      rw [linearTraj_succ_of_lt _ _ _ _ (Nat.lt_succ_of_lt hjN), ih hjN.le,
        linearTraj_succ_of_lt A B x u (Nat.succ_lt_succ hjN)]
      exact congrArg (matCLM A (linearTraj A B x u (j + 1)) + matCLM B ·)
        (mpcShiftSeq_castSucc A B K x u ⟨j, hjN⟩)
  exact ⟨fun k ↦ hprefix k.1 (Nat.lt_succ_iff.mp k.isLt), by
    rw [linearTraj_succ_of_lt _ _ _ _ (Nat.lt_succ_self N), hprefix N le_rfl]
    exact congrArg (matCLM A (linearTraj A B x u (N + 1)) + matCLM B ·)
      (mpcShiftSeq_last A B K x u)⟩

lemma isMPCAdmissible_mpcShiftSeq [DecidableEq n] {N : ℕ} {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {K : Matrix m n ℝ} {X : Set (EuclideanSpace ℝ n)} {U : Set (EuclideanSpace ℝ m)}
    {x : EuclideanSpace ℝ n} {u : Fin (N + 1) → EuclideanSpace ℝ m}
    (hadm : IsMPCAdmissible A B X U (maxLQRPosInvariant A B K X U) (N + 1) x u) :
    IsMPCAdmissible A B X U (maxLQRPosInvariant A B K X U) (N + 1)
      (matCLM A x + matCLM B (u 0)) (mpcShiftSeq A B K x u) := by
  have hinv := (isGreatest_maxLQRPosInvariant A B K X U).1
  obtain ⟨htraj, hterm⟩ := linearTraj_mpcShiftSeq A B K x u
  refine ⟨fun k ↦ ?_, ?_⟩
  · rw [htraj k]; rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
    · rw [mpcShiftSeq_castSucc]; exact ⟨(hadm.1 j.succ).1, (hadm.1 j.succ).2⟩
    · simp only [Fin.val_last, mpcShiftSeq_last]; exact ⟨hinv.1 hadm.2, (hinv.2 _ hadm.2).2⟩
  · rw [hterm, show matCLM A (linearTraj A B x u (N + 1)) +
        matCLM B (matCLM K (linearTraj A B x u (N + 1))) =
        matCLM (A + B * K) (linearTraj A B x u (N + 1)) by
      rw [matCLM_add, add_apply, matCLM_mul_apply]]
    exact (hinv.2 _ hadm.2).1

/-- **Persistent feasibility of receding-horizon MPC** when
$X_f = \mathcal{O}_\infty^{\mathrm{lqr}}$. -/
theorem mpc_persistent_feasibility [DecidableEq n] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Pf : Matrix n n ℝ} {K : Matrix m n ℝ}
    {X : Set (EuclideanSpace ℝ n)} {U : Set (EuclideanSpace ℝ m)} (hX_cl : IsClosed X)
    (hX_cv : Convex ℝ X) (hU_cl : IsClosed U) (hU_cv : Convex ℝ U) (hQ : Q.PosSemidef)
    (hR : R.PosDef) (hPf : Pf.PosSemidef) (N : ℕ) {x : EuclideanSpace ℝ n}
    (hx : x ∈ mpcFeasibleDom A B X U (maxLQRPosInvariant A B K X U) (N + 1)) :
    let O := maxLQRPosInvariant A B K X U; let u₀ := mpcPolicy A B Q R Pf X U O (N + 1) x
    x ∈ X ∧ u₀ ∈ U ∧ matCLM A x + matCLM B u₀ ∈ mpcFeasibleDom A B X U O (N + 1) := by
  intro O u₀
  have hadm := (isMPCAdmissible_and_isMinOn_mpcOptSeq hX_cl hX_cv hU_cl hU_cv
    (isClosed_maxLQRPosInvariant hX_cl hU_cl) (convex_maxLQRPosInvariant hX_cv hU_cv)
    hQ hR hPf (N + 1) hx).1
  exact ⟨by simpa using (hadm.1 0).1, by simpa [u₀] using (hadm.1 0).2,
    (mem_mpcFeasibleDom_iff_exists_isMPCAdmissible A B X U O (N + 1) _).mpr
      ⟨mpcShiftSeq A B K x (mpcOptSeq A B Q R Pf X U O (N + 1) x),
        isMPCAdmissible_mpcShiftSeq hadm⟩⟩

/-- **MPC Bellman value-function decrease** when $P_f = P^{\mathrm{lqr}}$ and
$X_f = \mathcal{O}_\infty^{\mathrm{lqr}}(X, U)$. -/
theorem mpcValue_step_le_sub_stageCost [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Plqr : Matrix n n ℝ} {X : Set (EuclideanSpace ℝ n)} {U : Set (EuclideanSpace ℝ m)}
    (hX_cl : IsClosed X) (hX_cv : Convex ℝ X) (hU_cl : IsClosed U) (hU_cv : Convex ℝ U)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hDARE : Matrix.IsStabilizingDARE A B Q R Plqr)
    (N : ℕ) {x : EuclideanSpace ℝ n}
    (hx : x ∈ mpcFeasibleDom A B X U (maxLQRPosInvariant A B (klqr A B R Plqr) X U) (N + 1)) :
    let K := klqr A B R Plqr; let O := maxLQRPosInvariant A B K X U
    let uStar := mpcOptSeq A B Q R Plqr X U O (N + 1) x
    let xNext := matCLM A x + matCLM B (mpcPolicy A B Q R Plqr X U O (N + 1) x)
    mpcCost A B Q R Plqr (N + 1) xNext (mpcShiftSeq A B K x uStar) =
      mpcValue A B Q R Plqr X U O (N + 1) x -
        stageCost Q R x (mpcPolicy A B Q R Plqr X U O (N + 1) x) ∧
    mpcValue A B Q R Plqr X U O (N + 1) xNext - mpcValue A B Q R Plqr X U O (N + 1) x ≤
      -stageCost Q R x (mpcPolicy A B Q R Plqr X U O (N + 1) x) := by
  intro K O uStar xNext
  have hP_psd := (Matrix.isStabilizingDARE_iff.mp hDARE).1
  have hO_cl := isClosed_maxLQRPosInvariant (A := A) (B := B) (K := K) hX_cl hU_cl
  have hO_cv := convex_maxLQRPosInvariant (A := A) (B := B) (K := K) hX_cv hU_cv
  have hadm := (isMPCAdmissible_and_isMinOn_mpcOptSeq hX_cl hX_cv hU_cl hU_cv hO_cl hO_cv
    hQ hR hP_psd (N + 1) hx).1
  have hxNext_eq : xNext = matCLM A x + matCLM B (uStar 0) := by
    dsimp only [xNext, uStar]; rw [mpcPolicy_succ]
  obtain ⟨htraj, hterm⟩ := linearTraj_mpcShiftSeq A B K x uStar
  have hclf := (lqr_clf_decrease hR hDARE hadm.2).2.2
  have hcost_shift : mpcCost A B Q R Plqr (N + 1) xNext (mpcShiftSeq A B K x uStar) =
      mpcValue A B Q R Plqr X U O (N + 1) x -
        stageCost Q R x (mpcPolicy A B Q R Plqr X U O (N + 1) x) := by
    rw [mpcValue_def, mpcPolicy_succ, hxNext_eq]
    change mpcCost A B Q R Plqr (N + 1) (matCLM A x + matCLM B (uStar 0))
        (mpcShiftSeq A B K x uStar) =
      mpcCost A B Q R Plqr (N + 1) x uStar - stageCost Q R x (uStar 0)
    rw [mpcCost_def, mpcCost_def, show (∑ k : Fin (N + 1), stageCost Q R (linearTraj A B
        (matCLM A x + matCLM B (uStar 0)) (mpcShiftSeq A B K x uStar) k.1)
        (mpcShiftSeq A B K x uStar k)) = (∑ j : Fin N, stageCost Q R (linearTraj A B x uStar
          (j.1 + 1)) (uStar j.succ)) + stageCost Q R (linearTraj A B x uStar (N + 1))
          (matCLM K (linearTraj A B x uStar (N + 1))) by
        rw [Fin.sum_univ_castSucc]; congr 1
        · exact Finset.sum_congr rfl fun j _ ↦ by
            rw [htraj j.castSucc, Fin.val_castSucc, mpcShiftSeq_castSucc]
        · rw [htraj (Fin.last N), Fin.val_last, mpcShiftSeq_last],
      show (∑ k : Fin (N + 1), stageCost Q R (linearTraj A B x uStar k.1) (uStar k)) =
        stageCost Q R x (uStar 0) + ∑ j : Fin N, stageCost Q R
          (linearTraj A B x uStar (j.1 + 1)) (uStar j.succ) by rw [Fin.sum_univ_succ]; simp,
      hterm]; dsimp only [K, uStar] at hclf ⊢; linarith
  have hmin_next := mpcValue_le_of_isMPCAdmissible hX_cl hX_cv hU_cl hU_cv hO_cl hO_cv
    hQ hR hP_psd (N + 1) (hxNext_eq ▸ isMPCAdmissible_mpcShiftSeq hadm)
  exact ⟨hcost_shift, by linarith⟩

private lemma riccatiIter_eq_of_dare [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Plqr : Matrix n n ℝ}
    (hdare : Matrix.riccatiStep A B Q R Plqr = Plqr) (k : ℕ) :
    Matrix.riccatiIter A B Q R Plqr k = Plqr := by
  induction k with | zero => rfl | succ k ih => rw [Matrix.riccatiIter_succ, ih, hdare]

private lemma lqrOptimalTrajectory_eq_pow_of_dare [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Plqr : Matrix n n ℝ} (hdare : Matrix.riccatiStep A B Q R Plqr = Plqr)
    (N : ℕ) (x : EuclideanSpace ℝ n) {k : ℕ} (hk : k ≤ N) :
    WithLp.toLp 2 (Matrix.lqrOptimalTrajectory A B Q R Plqr N x.ofLp k) =
      matCLM ((A + B * klqr A B R Plqr) ^ k) x := by
  induction k with | zero => simp | succ k ih =>
    have hk_lt : k < N := Nat.lt_of_succ_le hk
    simp only [Matrix.lqrOptimalTrajectory_succ, hk_lt, ↓reduceIte,
      riccatiIter_eq_of_dare hdare (N - 1 - k), pow_succ', matCLM_mul_apply, ← ih hk_lt.le]
    apply WithLp.ofLp_injective 2
    change A *ᵥ Matrix.lqrOptimalTrajectory A B Q R Plqr N x.ofLp k + B *ᵥ -(Matrix.lqrGain A B R
      Plqr *ᵥ Matrix.lqrOptimalTrajectory A B Q R Plqr N x.ofLp k) = (A + B * klqr A B R Plqr) *ᵥ
      Matrix.lqrOptimalTrajectory A B Q R Plqr N x.ofLp k
    rw [klqr_def, Matrix.mul_neg, Matrix.add_mulVec, Matrix.neg_mulVec,
      Matrix.mulVec_neg, Matrix.mulVec_mulVec]

/-- **Agreement of the MPC value function with $x^\top P^{\mathrm{lqr}} x$** on
$\mathcal{O}_\infty^{\mathrm{lqr}}(X, U)$ (Section 3, Eq. `\eqref{lqr_tinf}`). -/
theorem mpcValue_eq_quad_of_mem_maxLQRPosInvariant [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Plqr : Matrix n n ℝ} {X : Set (EuclideanSpace ℝ n)} {U : Set (EuclideanSpace ℝ m)}
    (hX_cl : IsClosed X) (hX_cv : Convex ℝ X) (hU_cl : IsClosed U) (hU_cv : Convex ℝ U)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hDARE : Matrix.IsStabilizingDARE A B Q R Plqr)
    (N : ℕ) {x : EuclideanSpace ℝ n} (hx : x ∈ maxLQRPosInvariant A B (klqr A B R Plqr) X U) :
    let K := klqr A B R Plqr; let O := maxLQRPosInvariant A B K X U
    mpcOptSeq A B Q R Plqr X U O N x = (fun k : Fin N ↦ matCLM K (matCLM ((A + B * K) ^ k.1) x)) ∧
      mpcValue A B Q R Plqr X U O N x = x.ofLp ⬝ᵥ (Plqr *ᵥ x.ofLp) := by
  intro K O; obtain ⟨hP_psd, hdare, -⟩ := Matrix.isStabilizingDARE_iff.mp hDARE
  let uLQR : Fin N → EuclideanSpace ℝ m := fun k ↦ matCLM K (matCLM ((A + B * K) ^ k.1) x)
  have huLQR_ext : (fun j ↦ if h : j < N then (uLQR ⟨j, h⟩).ofLp else 0) =
      Matrix.lqrOptimalControl A B Q R Plqr N x.ofLp := by
    funext j; by_cases hj : j < N
    · simp only [hj, ↓reduceDIte, Matrix.lqrOptimalControl_of_lt A B Q R Plqr N x.ofLp hj,
        riccatiIter_eq_of_dare hdare (N - 1 - j)]
      have htr := congrArg WithLp.ofLp (lqrOptimalTrajectory_eq_pow_of_dare hdare N x hj.le)
      dsimp only [uLQR, K]; rw [ofLp_matCLM, ← htr, klqr_def, Matrix.neg_mulVec]
    · simp [hj, Matrix.lqrOptimalControl_of_le A B Q R Plqr N x.ofLp (Nat.le_of_not_lt hj)]
  have htraj_lqr : ∀ k ≤ N, linearTraj A B x uLQR k = matCLM ((A + B * K) ^ k) x := fun k hk ↦ by
    apply WithLp.ofLp_injective 2
    rw [ofLp_linearTraj_eq_controlTrajectory, huLQR_ext, Matrix.controlTrajectory_lqrOptimalControl]
    exact congrArg WithLp.ofLp (lqrOptimalTrajectory_eq_pow_of_dare hdare N x hk)
  have hu_eq : mpcOptSeq A B Q R Plqr X U O N x = uLQR :=
    (mpcOptSeq_eq_iff hX_cl hX_cv hU_cl hU_cv (isClosed_maxLQRPosInvariant hX_cl hU_cl)
      (convex_maxLQRPosInvariant hX_cv hU_cv) hQ hR hP_psd N
      (maxLQRPosInvariant_subset_mpcFeasibleDom A B K X U N hx) uLQR).mpr
      ⟨⟨fun k ↦ by rw [htraj_lqr k.1 k.isLt.le]; exact ⟨(hx k.1).1, (hx k.1).2⟩,
        fun t ↦ by rw [htraj_lqr N le_rfl, ← matCLM_mul_apply, ← pow_add]; exact hx (t + N)⟩,
      fun v _ ↦ by
        change mpcCost A B Q R Plqr N x uLQR ≤ mpcCost A B Q R Plqr N x v
        rw [mpcCost_eq_lqrFiniteCost, huLQR_ext, mpcCost_eq_lqrFiniteCost]
        exact Matrix.lqrFiniteCost_lqrOptimalControl_le A B hQ hR hP_psd N x.ofLp _⟩
  exact ⟨hu_eq, by rw [mpcValue_def, hu_eq, mpcCost_eq_lqrFiniteCost, huLQR_ext,
    Matrix.lqrFiniteCost_lqrOptimalControl A B hQ hR hP_psd N x.ofLp,
    riccatiIter_eq_of_dare hdare N]⟩

/-- **Exact agreement of receding-horizon MPC and unconstrained LQR on**
$\mathcal{O}_\infty^{\mathrm{lqr}}(X, U)$ (`\eqref{lqr_tinf}`). -/
theorem mpcPolicy_eq_klqr_of_mem_maxLQRPosInvariant [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Plqr : Matrix n n ℝ} {X : Set (EuclideanSpace ℝ n)} {U : Set (EuclideanSpace ℝ m)}
    (hX_cl : IsClosed X) (hX_cv : Convex ℝ X) (hU_cl : IsClosed U) (hU_cv : Convex ℝ U)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hDARE : Matrix.IsStabilizingDARE A B Q R Plqr)
    {N : ℕ} (hN : 0 < N) {x : EuclideanSpace ℝ n}
    (hx : x ∈ maxLQRPosInvariant A B (klqr A B R Plqr) X U) :
    mpcPolicy A B Q R Plqr X U (maxLQRPosInvariant A B (klqr A B R Plqr) X U) N x =
      matCLM (klqr A B R Plqr) x := by
  have hu := (mpcValue_eq_quad_of_mem_maxLQRPosInvariant hX_cl hX_cv hU_cl hU_cv
    hQ hR hDARE N hx).1
  simp [mpcPolicy_def, hN, hu]

end MPCOptimalityCore

end Papers.arxiv_2210_09206
