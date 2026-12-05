module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kwangjun Ahn, Zakaria Mhammedi, Horia Mania, Zhang-Wei Hong, Ali Jadbabaie,
"Model Predictive Control via On-Policy Imitation Learning", arXiv:2210.09206 (v1),
https://arxiv.org/abs/2210.09206. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2210_09206.MPC.NominalMPC

/-!
# Tube-Based Robust MPC, Disturbance Invariance, and Pontryagin Difference

Formalization of Section 4.1 and Appendix D (`Proposition 2` of Mayne et al.
2005) from `arXiv:2210.09206v1`.

## Main declarations

- `Papers.arxiv_2210_09206.IsDisturbanceInvariant`, `isDisturbanceInvariant_def`,
  `isDisturbanceInvariant_iff`, `minDisturbanceInvariant`, `minDisturbanceInvariant_def`,
  `mem_minDisturbanceInvariant`, `isDisturbanceInvariant_minDisturbanceInvariant`,
  `minDisturbanceInvariant_subset_closedBall`.
- `Papers.arxiv_2210_09206.pontryaginDiff`, `pontryaginDiff_def`, `mem_pontryaginDiff`,
  `pontryaginDiff_add_subset`, `isClosed_pontryaginDiff`, `convex_pontryaginDiff`.
- `Papers.arxiv_2210_09206.IsRMPCAdmissible`, `isRMPCAdmissible_def`, `isRMPCAdmissible_iff`,
  `existsUnique_isRMPCMinimizer`, `rmpcOptPair`, `rmpcRefState`, `rmpcOptSeq`, `rmpcValue`,
  `rmpcPolicy`, `isRMPCAdmissible_and_isMinOn_rmpcOptPair`, `rmpcValue_eq_mpcValue_ref`,
  `rmpcPolicy_eq_mpcPolicy_ref_add_klqr`, `rmpc_of_mem_disturbanceInvariant`.

## Source correspondence

In `main.tex` (`arXiv:2210.09206v1`):
- Section 4.1: `IsDisturbanceInvariant`.
- Section 4.1: `minDisturbanceInvariant`,
  `isDisturbanceInvariant_minDisturbanceInvariant`.
- Section 4.1: `minDisturbanceInvariant_subset_closedBall`.
- Section 4.1 (`X ⊖ Y`): `pontryaginDiff`, `pontryaginDiff_add_subset`.
- Section 4.1: `IsRMPCAdmissible`, `existsUnique_isRMPCMinimizer`,
  `rmpcOptPair`, `rmpcRefState`, `rmpcOptSeq`, `rmpcValue`, `rmpcPolicy`.
- Appendix D (Mayne et al. 2005, Proposition 2): `rmpcValue_eq_mpcValue_ref`,
  `rmpcPolicy_eq_mpcPolicy_ref_add_klqr`, `rmpc_of_mem_disturbanceInvariant`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_09206

open Filter Set Topology
open scoped Matrix InnerProductSpace Pointwise

/-! ### Part 1: Disturbance invariance and Pontryagin difference -/

section DisturbanceInvariance
variable {n : Type*} [Fintype n]

/-- **Disturbance invariant set** $\Delta_\mathcal{W}$
(Definition ). -/
def IsDisturbanceInvariant (A_K : Matrix n n ℝ) (W Δ : Set (EuclideanSpace ℝ n)) : Prop :=
  (0 : EuclideanSpace ℝ n) ∈ interior Δ ∧ ∀ z ∈ Δ, ∀ w ∈ W, matCLM A_K z + w ∈ Δ
theorem isDisturbanceInvariant_def (A_K : Matrix n n ℝ) (W Δ : Set (EuclideanSpace ℝ n)) :
    IsDisturbanceInvariant A_K W Δ =
      ((0 : EuclideanSpace ℝ n) ∈ interior Δ ∧ ∀ z ∈ Δ, ∀ w ∈ W, matCLM A_K z + w ∈ Δ) := rfl
@[simp, grind =] lemma isDisturbanceInvariant_iff {A_K : Matrix n n ℝ}
    {W Δ : Set (EuclideanSpace ℝ n)} : IsDisturbanceInvariant A_K W Δ ↔
      (0 : EuclideanSpace ℝ n) ∈ interior Δ ∧ ∀ z ∈ Δ, ∀ w ∈ W, matCLM A_K z + w ∈ Δ := Iff.rfl

/-- **Minimal disturbance invariant set** (Eq. `\eqref{eq:min_inv}`). -/
def minDisturbanceInvariant [DecidableEq n] (A_K : Matrix n n ℝ)
    (W : Set (EuclideanSpace ℝ n)) : Set (EuclideanSpace ℝ n) :=
  {x | ∃ w : ℕ → EuclideanSpace ℝ n, (∀ k, w k ∈ W) ∧ HasSum (fun k ↦ matCLM (A_K ^ k) (w k)) x}
theorem minDisturbanceInvariant_def [DecidableEq n] (A_K : Matrix n n ℝ)
    (W : Set (EuclideanSpace ℝ n)) : minDisturbanceInvariant A_K W =
      {x | ∃ w : ℕ → EuclideanSpace ℝ n, (∀ k, w k ∈ W) ∧
        HasSum (fun k ↦ matCLM (A_K ^ k) (w k)) x} := rfl
@[simp, grind =] lemma mem_minDisturbanceInvariant [DecidableEq n] {A_K : Matrix n n ℝ}
    {W : Set (EuclideanSpace ℝ n)} {x : EuclideanSpace ℝ n} : x ∈ minDisturbanceInvariant A_K W ↔
      ∃ w : ℕ → EuclideanSpace ℝ n, (∀ k, w k ∈ W) ∧
        HasSum (fun k ↦ matCLM (A_K ^ k) (w k)) x := Iff.rfl

/-- **Minimal disturbance invariant set is disturbance invariant** whenever
$0 \in \mathrm{interior}\,\mathcal{W}$. -/
theorem isDisturbanceInvariant_minDisturbanceInvariant [DecidableEq n] {A_K : Matrix n n ℝ}
    {W : Set (EuclideanSpace ℝ n)} (hW0 : (0 : EuclideanSpace ℝ n) ∈ interior W) :
    IsDisturbanceInvariant A_K W (minDisturbanceInvariant A_K W) := by
  have hW_mem0 : (0 : EuclideanSpace ℝ n) ∈ W := interior_subset hW0
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hW0)
  refine ⟨?_, fun z ⟨v, hvW, hv_sum⟩ w hw ↦ ?_⟩
  · refine mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (Metric.ball_mem_nhds 0 hr_pos) fun x hx ↦
        ⟨fun k ↦ if k = 0 then x else 0, fun k ↦ ?_, ?_⟩)
    · by_cases hk : k = 0
      · subst hk; exact hr_sub hx
      · simp [hk, hW_mem0]
    · rw [show (fun k ↦ matCLM (A_K ^ k) (if k = 0 then x else 0)) = fun k ↦ if k = 0 then x else 0
        by ext k i; split_ifs with hk <;> simp [hk]]; exact hasSum_ite_eq 0 x
  · let v' : ℕ → EuclideanSpace ℝ n := fun k ↦ Nat.casesOn k w v
    refine ⟨v', fun k ↦ by cases k with | zero => exact hw | succ k => exact hvW k, ?_⟩
    have htail : HasSum (fun k ↦ matCLM (A_K ^ (k + 1)) (v k)) (matCLM A_K z) :=
      (hv_sum.mapL (matCLM A_K)).congr_fun fun k ↦ by rw [pow_succ', matCLM_mul_apply]
    have hterm0 : matCLM (A_K ^ 0) (v' 0) = w := by
      change matCLM (A_K ^ 0) w = w; rw [pow_zero, matCLM_one, ContinuousLinearMap.id_apply]
    exact (hasSum_nat_add_iff' 1).mp (by simpa [Finset.sum_range_one] using
      (by simpa [hterm0, v', add_sub_cancel_right] using htail :
        HasSum (fun k ↦ matCLM (A_K ^ (k + 1)) (v' (k + 1)))
          ((matCLM A_K z + w) - matCLM (A_K ^ 0) (v' 0))))

/-- **Radius bound on the minimal disturbance invariant set** (Claim ). -/
theorem minDisturbanceInvariant_subset_closedBall [DecidableEq n] {A_K : Matrix n n ℝ}
    {τ ρ ε : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hbound : ∀ k : ℕ, ‖matCLM (A_K ^ k)‖ ≤ τ * ρ ^ k) :
    minDisturbanceInvariant A_K (Metric.closedBall 0 ε) ⊆
      Metric.closedBall 0 ((τ / (1 - ρ)) * ε) := by
  intro x ⟨w, hw, hsum⟩; rw [Metric.mem_closedBall, dist_zero_right]
  have hτ : 0 ≤ τ := by
    have h0 := hbound 0
    simp only [pow_zero, mul_one] at h0
    exact (norm_nonneg _).trans h0
  have hε : 0 ≤ ε := (norm_nonneg (w 0)).trans (by simpa [dist_zero_right] using hw 0)
  have hgeom : HasSum (fun k : ℕ ↦ (τ * ε) * ρ ^ k) ((τ / (1 - ρ)) * ε) := by
    have hs := (hasSum_geometric_of_lt_one hρ0 hρ1).mul_left (τ * ε)
    rwa [show τ * ε * (1 - ρ)⁻¹ = (τ / (1 - ρ)) * ε by ring] at hs
  refine hsum.norm_le_of_bounded hgeom fun k ↦ ?_
  have hwk : ‖w k‖ ≤ ε := by simpa [dist_zero_right] using hw k
  calc ‖matCLM (A_K ^ k) (w k)‖ ≤ ‖matCLM (A_K ^ k)‖ * ‖w k‖ := (matCLM (A_K ^ k)).le_opNorm (w k)
    _ ≤ (τ * ρ ^ k) * ε := mul_le_mul (hbound k) hwk (norm_nonneg _) (by positivity)
    _ = (τ * ε) * ρ ^ k := by ring

end DisturbanceInvariance

section PontryaginDifference
variable {E : Type*} [AddCommGroup E]

/-- **Pontryagin difference** $X \ominus Y = \{x \in X \mid \forall y \in Y,\; x + y \in X\}$. -/
def pontryaginDiff (X Y : Set E) : Set E := {x ∈ X | ∀ y ∈ Y, x + y ∈ X}
theorem pontryaginDiff_def (X Y : Set E) :
    pontryaginDiff X Y = {x ∈ X | ∀ y ∈ Y, x + y ∈ X} := rfl
@[simp, grind =] lemma mem_pontryaginDiff {X Y : Set E} {x : E} :
    x ∈ pontryaginDiff X Y ↔ x ∈ X ∧ ∀ y ∈ Y, x + y ∈ X := Iff.rfl

/-- Adding any $y \in Y$ to a point in $X \ominus Y$ stays inside $X$. -/
theorem pontryaginDiff_add_subset (X Y : Set E) : pontryaginDiff X Y + Y ⊆ X := by
  rintro _ ⟨x, hx, y, hy, rfl⟩; exact hx.2 y hy

lemma isClosed_pontryaginDiff [TopologicalSpace E] [ContinuousAdd E]
    {X Y : Set E} (hX : IsClosed X) : IsClosed (pontryaginDiff X Y) := by
  rw [show pontryaginDiff X Y = X ∩ ⋂ y : Y, ((fun x ↦ x + y.1) ⁻¹' X) by ext x; simp]
  exact hX.inter (isClosed_iInter fun y ↦ hX.preimage (continuous_id.add continuous_const))

lemma convex_pontryaginDiff [Module ℝ E] {X Y : Set E} (hX : Convex ℝ X) :
    Convex ℝ (pontryaginDiff X Y) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  refine ⟨hX hx₁.1 hx₂.1 ha hb hab, fun y hy ↦ ?_⟩
  have hlin : (a • x₁ + b • x₂) + y = a • (x₁ + y) + b • (x₂ + y) := by
    have hy_ab : y = a • y + b • y := by rw [← add_smul, hab, one_smul]
    rw [smul_add, smul_add]; conv_lhs => rw [hy_ab]
    abel_nf
  rw [hlin]; exact hX (hx₁.2 y hy) (hx₂.2 y hy) ha hb hab

end PontryaginDifference

/-! ### Part 2: Robust MPC (`\eqref{eq:mpc_robust}`) and existence/uniqueness of solution -/

section FlatPairHelpers
variable {n m : Type*} {N : ℕ}

private def flatPair (z : EuclideanSpace ℝ (n ⊕ (Fin N × m))) :
    EuclideanSpace ℝ n × (Fin N → EuclideanSpace ℝ m) :=
  (WithLp.toLp 2 (fun i ↦ z (Sum.inl i)), fun k ↦ WithLp.toLp 2 (fun i ↦ z (Sum.inr (k, i))))
private def unflatPair (p : EuclideanSpace ℝ n × (Fin N → EuclideanSpace ℝ m)) :
    EuclideanSpace ℝ (n ⊕ (Fin N × m)) :=
  WithLp.toLp 2 (Sum.elim p.1.ofLp (fun q ↦ p.2 q.1 q.2))
private lemma flatPair_unflatPair (p : EuclideanSpace ℝ n × (Fin N → EuclideanSpace ℝ m)) :
    flatPair (unflatPair p) = p :=
  Prod.ext (WithLp.ofLp_injective 2 rfl) (funext fun _ ↦ WithLp.ofLp_injective 2 rfl)
private lemma flatPair_add (z₁ z₂ : EuclideanSpace ℝ (n ⊕ (Fin N × m))) :
    flatPair (z₁ + z₂) = ((flatPair z₁).1 + (flatPair z₂).1, (flatPair z₁).2 + (flatPair z₂).2) :=
  Prod.ext (WithLp.ofLp_injective 2 rfl) (funext fun _ ↦ WithLp.ofLp_injective 2 rfl)
private lemma flatPair_smul (c : ℝ) (z : EuclideanSpace ℝ (n ⊕ (Fin N × m))) :
    flatPair (c • z) = (c • (flatPair z).1, c • (flatPair z).2) :=
  Prod.ext (WithLp.ofLp_injective 2 rfl) (funext fun _ ↦ WithLp.ofLp_injective 2 rfl)
private lemma continuous_flatPair_fst [Finite n] [Finite m] :
    Continuous (fun z : EuclideanSpace ℝ (n ⊕ (Fin N × m)) ↦ (flatPair z).1) := by
  have := Fintype.ofFinite n; have := Fintype.ofFinite m
  exact continuous_toLp_proj ⟨Sum.inl, fun _ _ h ↦ Sum.inl.inj h⟩
private lemma continuous_flatPair_snd_coord [Finite n] [Finite m] (k : Fin N) :
    Continuous (fun z : EuclideanSpace ℝ (n ⊕ (Fin N × m)) ↦ (flatPair z).2 k) := by
  have := Fintype.ofFinite n; have := Fintype.ofFinite m
  exact continuous_toLp_proj
    ⟨fun i ↦ Sum.inr (k, i), fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2⟩

end FlatPairHelpers

section RobustMPCSetup
variable {n m : Type*} [Fintype n] [Fintype m]

private lemma real_norm_sq_euclidean {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq x

private lemma strongConvexOn_of_sub_convexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : ℝ} {f : E → ℝ}
    (hconv : ConvexOn ℝ univ (fun z ↦ f z - μ * ‖z‖ ^ 2)) : StrongConvexOn univ (2 * μ) f := by
  rw [strongConvexOn_iff_convex]; rwa [mul_div_cancel_left₀ μ (two_ne_zero' ℝ)]

private lemma norm_sq_flatPair_sum {N : ℕ} (z : EuclideanSpace ℝ (n ⊕ (Fin N × m))) :
    ‖(flatPair z).1‖ ^ 2 + ∑ k : Fin N, ‖(flatPair z).2 k‖ ^ 2 = ‖z‖ ^ 2 := by
  simp only [real_norm_sq_euclidean, dotProduct]
  rw [Fintype.sum_sum_type, ← Fintype.sum_prod_type']; rfl

/-- Feasibility predicate for the **tube-based Robust MPC** problem `\eqref{eq:mpc_robust}`. -/
def IsRMPCAdmissible (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Xbar : Set (EuclideanSpace ℝ n))
    (Ubar : Set (EuclideanSpace ℝ m)) (Obar Δ : Set (EuclideanSpace ℝ n)) (N : ℕ)
    (x x₀ : EuclideanSpace ℝ n) (u : Fin N → EuclideanSpace ℝ m) : Prop :=
  IsMPCAdmissible A B Xbar Ubar Obar N x₀ u ∧ x - x₀ ∈ Δ
theorem isRMPCAdmissible_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Xbar : Set (EuclideanSpace ℝ n)) (Ubar : Set (EuclideanSpace ℝ m))
    (Obar Δ : Set (EuclideanSpace ℝ n)) (N : ℕ) (x x₀ : EuclideanSpace ℝ n)
    (u : Fin N → EuclideanSpace ℝ m) : IsRMPCAdmissible A B Xbar Ubar Obar Δ N x x₀ u =
      (IsMPCAdmissible A B Xbar Ubar Obar N x₀ u ∧ x - x₀ ∈ Δ) := rfl
@[simp, grind =] lemma isRMPCAdmissible_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Xbar : Set (EuclideanSpace ℝ n)} {Ubar : Set (EuclideanSpace ℝ m)}
    {Obar Δ : Set (EuclideanSpace ℝ n)} {N : ℕ} {x x₀ : EuclideanSpace ℝ n}
    {u : Fin N → EuclideanSpace ℝ m} : IsRMPCAdmissible A B Xbar Ubar Obar Δ N x x₀ u ↔
      IsMPCAdmissible A B Xbar Ubar Obar N x₀ u ∧ x - x₀ ∈ Δ := Iff.rfl

private lemma strongConvexOn_mpcCost_flatPair {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Pf : Matrix n n ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hPf : Pf.PosSemidef) (N : ℕ) :
    ∃ μ > 0, StrongConvexOn univ μ
      (fun z : EuclideanSpace ℝ (n ⊕ (Fin (N + 1) × m)) ↦
        mpcCost A B Q R Pf (N + 1) (flatPair z).1 (flatPair z).2) := by
  obtain ⟨μQ, _, _, _, hbdsQ⟩ := exists_pos_quad_bounds hQ
  obtain ⟨μR, _, _, _, hbdsR⟩ := exists_pos_quad_bounds hR
  let μ : ℝ := min μQ μR; refine ⟨2 * μ, by positivity, strongConvexOn_of_sub_convexOn ?_⟩
  have hconvQ0 := convexOn_quad_sub_norm_sq
    (fun v ↦ (mul_le_mul_of_nonneg_right (min_le_left μQ μR) (sq_nonneg _)).trans (hbdsQ v).1) hQ
  have hconvR0 := convexOn_quad_sub_norm_sq
    (fun v ↦ (mul_le_mul_of_nonneg_right (min_le_right μQ μR) (sq_nonneg _)).trans (hbdsR v).1) hR
  let Lx : EuclideanSpace ℝ (n ⊕ (Fin (N + 1) × m)) →ₗ[ℝ] EuclideanSpace ℝ n :=
    { toFun := fun z ↦ (flatPair z).1, map_add' := fun _ _ ↦ by rw [flatPair_add]
      map_smul' := fun _ _ ↦ by rw [flatPair_smul]; rfl }
  let Lu : EuclideanSpace ℝ (n ⊕ (Fin (N + 1) × m)) →ₗ[ℝ] (Fin (N + 1) → EuclideanSpace ℝ m) :=
    { toFun := fun z ↦ (flatPair z).2, map_add' := fun _ _ ↦ by rw [flatPair_add]
      map_smul' := fun _ _ ↦ by rw [flatPair_smul]; rfl }
  have hconv_u : ConvexOn ℝ univ (fun z : EuclideanSpace ℝ (n ⊕ (Fin (N + 1) × m)) ↦
      (∑ k : Fin (N + 1), (Lu z k).ofLp ⬝ᵥ (R *ᵥ (Lu z k).ofLp)) -
        μ * ∑ k : Fin (N + 1), ‖Lu z k‖ ^ 2) := by
    have hsum := convexOn_finset_sum_univ Finset.univ fun (k : Fin (N + 1)) _ ↦
      hconvR0.comp_linearMap ((LinearMap.proj k).comp Lu)
    convert hsum using 1; ext z
    simp only [Function.comp_apply, LinearMap.coe_comp, LinearMap.proj_apply, Lu,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hterm : ∀ k : ℕ, ∀ {S : Matrix n n ℝ}, S.PosSemidef → ConvexOn ℝ univ
      (fun z : EuclideanSpace ℝ (n ⊕ (Fin (N + 1) × m)) ↦
        (linearTraj A B (flatPair z).1 (flatPair z).2 k).ofLp ⬝ᵥ
          (S *ᵥ (linearTraj A B (flatPair z).1 (flatPair z).2 k).ofLp)) :=
    fun k S hS ↦ by simpa [Lx, Lu] using convexOn_linearTraj_quad A B hS Lx 0 Lu k
  have hconv_rest := ((convexOn_finset_sum_univ Finset.univ fun (k : Fin N) _ ↦
    hterm (k.1 + 1) hQ.posSemidef).add (hterm (N + 1) hPf)).add
    ((hconvQ0.comp_linearMap Lx).add hconv_u)
  rw [show (fun z : EuclideanSpace ℝ (n ⊕ (Fin (N + 1) × m)) ↦
      mpcCost A B Q R Pf (N + 1) (flatPair z).1 (flatPair z).2 - μ * ‖z‖ ^ 2) = fun z ↦
      ((∑ k : Fin N, (linearTraj A B (flatPair z).1 (flatPair z).2 (k.1 + 1)).ofLp ⬝ᵥ
          (Q *ᵥ (linearTraj A B (flatPair z).1 (flatPair z).2 (k.1 + 1)).ofLp)) +
        (linearTraj A B (flatPair z).1 (flatPair z).2 (N + 1)).ofLp ⬝ᵥ
          (Pf *ᵥ (linearTraj A B (flatPair z).1 (flatPair z).2 (N + 1)).ofLp)) +
      (((Lx z).ofLp ⬝ᵥ (Q *ᵥ (Lx z).ofLp) - μ * ‖Lx z‖ ^ 2) +
        ((∑ k : Fin (N + 1), (Lu z k).ofLp ⬝ᵥ (R *ᵥ (Lu z k).ofLp)) -
          μ * ∑ k : Fin (N + 1), ‖Lu z k‖ ^ 2)) by
    ext z; rw [mpcCost_def, ← norm_sq_flatPair_sum z, Fin.sum_univ_succ, stageCost_def]
    simp only [Fin.val_zero, linearTraj_zero, Fin.val_succ, Lx, Lu, LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [show (∑ k : Fin N, stageCost Q R (linearTraj A B (flatPair z).1 (flatPair z).2 (k.1 + 1))
          ((flatPair z).2 k.succ)) = (∑ k : Fin N, (linearTraj A B (flatPair z).1 (flatPair z).2
          (k.1 + 1)).ofLp ⬝ᵥ (Q *ᵥ (linearTraj A B (flatPair z).1 (flatPair z).2 (k.1 + 1)).ofLp)) +
          ∑ k : Fin N, ((flatPair z).2 k.succ).ofLp ⬝ᵥ (R *ᵥ ((flatPair z).2 k.succ).ofLp) by
        simp_rw [stageCost_def]; exact Finset.sum_add_distrib,
      Fin.sum_univ_succ (fun k : Fin (N + 1) ↦ ((flatPair z).2 k).ofLp ⬝ᵥ
        (R *ᵥ ((flatPair z).2 k).ofLp))]; ring]
  exact hconv_rest

/-- **Existence and uniqueness of the Robust MPC minimizer** $(\bar x_0(x), \bar u(x))$
for `\eqref{eq:mpc_robust}` (horizon $N + 1 \ge 1$). -/
theorem existsUnique_isRMPCMinimizer {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {Plqr : Matrix n n ℝ} {Xbar : Set (EuclideanSpace ℝ n)}
    {Ubar : Set (EuclideanSpace ℝ m)} {Obar Δ : Set (EuclideanSpace ℝ n)} (hX_cl : IsClosed Xbar)
    (hX_cv : Convex ℝ Xbar) (hU_cl : IsClosed Ubar) (hU_cv : Convex ℝ Ubar) (hO_cl : IsClosed Obar)
    (hO_cv : Convex ℝ Obar) (hΔ_cl : IsClosed Δ) (hΔ_cv : Convex ℝ Δ) (hQ : Q.PosDef)
    (hR : R.PosDef) (hP : Plqr.PosSemidef) (N : ℕ) {x : EuclideanSpace ℝ n}
    (hx : x ∈ mpcFeasibleDom A B Xbar Ubar Obar (N + 1) + Δ) :
    ∃! p : EuclideanSpace ℝ n × (Fin (N + 1) → EuclideanSpace ℝ m),
      IsRMPCAdmissible A B Xbar Ubar Obar Δ (N + 1) x p.1 p.2 ∧
        IsMinOn (fun q ↦ mpcCost A B Q R Plqr (N + 1) q.1 q.2)
          {q | IsRMPCAdmissible A B Xbar Ubar Obar Δ (N + 1) x q.1 q.2} p := by
  obtain ⟨x₀, hx₀, d, hd, hxd⟩ := hx
  obtain ⟨u₀, hu₀⟩ :=
    (mem_mpcFeasibleDom_iff_exists_isMPCAdmissible A B Xbar Ubar Obar (N + 1) x₀).mp hx₀
  obtain ⟨μ, hμ, hsc_univ⟩ := strongConvexOn_mpcCost_flatPair (A := A) (B := B) (Pf := Plqr)
    hQ hR hP N
  have hC_cv : Convex ℝ {z : EuclideanSpace ℝ (n ⊕ (Fin (N + 1) × m)) |
      IsRMPCAdmissible A B Xbar Ubar Obar Δ (N + 1) x (flatPair z).1 (flatPair z).2} := by
    have h1 := convex_mpcSet_comp (E := EuclideanSpace ℝ (n ⊕ (Fin (N + 1) × m))) (A := A) (B := B)
      hX_cv hU_cv hO_cv (fun z ↦ (flatPair z).1)
      (fun z₁ z₂ a b _ ↦ by rw [flatPair_add, flatPair_smul, flatPair_smul])
      (fun k z ↦ (flatPair z).2 k)
      (fun k z₁ z₂ a b _ ↦ by rw [flatPair_add, flatPair_smul, flatPair_smul]; rfl)
    have h2 : Convex ℝ {z : EuclideanSpace ℝ (n ⊕ (Fin (N + 1) × m)) | x - (flatPair z).1 ∈ Δ} := by
      intro z₁ hz₁ z₂ hz₂ a b ha hb hab
      have hsub : x - (flatPair (a • z₁ + b • z₂)).1 =
          a • (x - (flatPair z₁).1) + b • (x - (flatPair z₂).1) := by
        rw [flatPair_add, flatPair_smul, flatPair_smul]
        conv_lhs => rw [show x = a • x + b • x by rw [← add_smul, hab, one_smul]]
        module
      change x - (flatPair (a • z₁ + b • z₂)).1 ∈ Δ; rw [hsub]; exact hΔ_cv hz₁ hz₂ ha hb hab
    rw [show {z : EuclideanSpace ℝ (n ⊕ (Fin (N + 1) × m)) |
        IsRMPCAdmissible A B Xbar Ubar Obar Δ (N + 1) x (flatPair z).1 (flatPair z).2} =
        {z | IsMPCAdmissible A B Xbar Ubar Obar (N + 1) (flatPair z).1 fun k ↦
            (flatPair z).2 k} ∩ {z | x - (flatPair z).1 ∈ Δ} by ext z; simp]
    exact h1.inter h2
  exact existsUnique_isMinOn_via_fn flatPair unflatPair flatPair_unflatPair
    ((isClosed_mpcSet_comp (E := EuclideanSpace ℝ (n ⊕ (Fin (N + 1) × m))) (A := A) (B := B)
      hX_cl hU_cl hO_cl (fun z ↦ (flatPair z).1) continuous_flatPair_fst
      (fun k z ↦ (flatPair z).2 k) continuous_flatPair_snd_coord).inter
      (hΔ_cl.preimage (continuous_const.sub continuous_flatPair_fst)))
    ⟨(x₀, u₀), hu₀, by simpa [← hxd] using hd⟩ hμ (strongConvexOn_restrict hC_cv hsc_univ)
    (continuous_mpcCost_comp (E := EuclideanSpace ℝ (n ⊕ (Fin (N + 1) × m))) A B Q R Plqr (N + 1)
      (fun z ↦ (flatPair z).1) continuous_flatPair_fst (fun k z ↦ (flatPair z).2 k)
      continuous_flatPair_snd_coord)

section RMPCSolAPI
variable (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
  (Plqr : Matrix n n ℝ) (Xbar : Set (EuclideanSpace ℝ n)) (Ubar : Set (EuclideanSpace ℝ m))
  (Obar Δ : Set (EuclideanSpace ℝ n)) (N : ℕ) (x : EuclideanSpace ℝ n)

/-- **Optimal Robust MPC `(x₀, u)` pair** solving `\eqref{eq:mpc_robust}`. -/
noncomputable def rmpcOptPair : EuclideanSpace ℝ n × (Fin N → EuclideanSpace ℝ m) := by
  classical
  exact if h : ∃ p : EuclideanSpace ℝ n × (Fin N → EuclideanSpace ℝ m),
      IsRMPCAdmissible A B Xbar Ubar Obar Δ N x p.1 p.2 ∧
        IsMinOn (fun q ↦ mpcCost A B Q R Plqr N q.1 q.2)
          {q | IsRMPCAdmissible A B Xbar Ubar Obar Δ N x q.1 q.2} p
    then Classical.choose h else 0
theorem rmpcOptPair_def : rmpcOptPair A B Q R Plqr Xbar Ubar Obar Δ N x =
    @dite (EuclideanSpace ℝ n × (Fin N → EuclideanSpace ℝ m))
      (∃ p : EuclideanSpace ℝ n × (Fin N → EuclideanSpace ℝ m),
        IsRMPCAdmissible A B Xbar Ubar Obar Δ N x p.1 p.2 ∧
          IsMinOn (fun q ↦ mpcCost A B Q R Plqr N q.1 q.2)
            {q | IsRMPCAdmissible A B Xbar Ubar Obar Δ N x q.1 q.2} p)
      (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0) := rfl

/-- **Optimal nominal reference state** $\bar x_0(x)$ in `\eqref{eq:mpc_robust}`. -/
noncomputable def rmpcRefState : EuclideanSpace ℝ n :=
  (rmpcOptPair A B Q R Plqr Xbar Ubar Obar Δ N x).1
theorem rmpcRefState_def : rmpcRefState A B Q R Plqr Xbar Ubar Obar Δ N x =
    (rmpcOptPair A B Q R Plqr Xbar Ubar Obar Δ N x).1 := rfl

/-- **Optimal Robust MPC nominal control sequence** $\bar u(x)$ in `\eqref{eq:mpc_robust}`. -/
noncomputable def rmpcOptSeq : Fin N → EuclideanSpace ℝ m :=
  (rmpcOptPair A B Q R Plqr Xbar Ubar Obar Δ N x).2
theorem rmpcOptSeq_def : rmpcOptSeq A B Q R Plqr Xbar Ubar Obar Δ N x =
    (rmpcOptPair A B Q R Plqr Xbar Ubar Obar Δ N x).2 := rfl

/-- **Optimal Robust MPC value function** $V^{\mathrm{RMPC}}(x)$ in `\eqref{eq:mpc_robust}`. -/
noncomputable def rmpcValue : ℝ := mpcCost A B Q R Plqr N
  (rmpcRefState A B Q R Plqr Xbar Ubar Obar Δ N x) (rmpcOptSeq A B Q R Plqr Xbar Ubar Obar Δ N x)
theorem rmpcValue_def : rmpcValue A B Q R Plqr Xbar Ubar Obar Δ N x = mpcCost A B Q R Plqr N
    (rmpcRefState A B Q R Plqr Xbar Ubar Obar Δ N x)
    (rmpcOptSeq A B Q R Plqr Xbar Ubar Obar Δ N x) := rfl

end RMPCSolAPI

/-- **Robust MPC feedback controller** (Section 4.1):
$\boldsymbol{\pi}(x) = \bar u_0(x) + K (x - \bar x_0(x))$ for $N \ge 1$. -/
noncomputable def rmpcPolicy (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (Plqr : Matrix n n ℝ) (K : Matrix m n ℝ) (Xbar : Set (EuclideanSpace ℝ n))
    (Ubar : Set (EuclideanSpace ℝ m)) (Obar Δ : Set (EuclideanSpace ℝ n)) (N : ℕ)
    (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ m :=
  (if hN : 0 < N then rmpcOptSeq A B Q R Plqr Xbar Ubar Obar Δ N x ⟨0, hN⟩ else 0) +
    matCLM K (x - rmpcRefState A B Q R Plqr Xbar Ubar Obar Δ N x)
theorem rmpcPolicy_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (Plqr : Matrix n n ℝ) (K : Matrix m n ℝ) (Xbar : Set (EuclideanSpace ℝ n))
    (Ubar : Set (EuclideanSpace ℝ m)) (Obar Δ : Set (EuclideanSpace ℝ n)) (N : ℕ)
    (x : EuclideanSpace ℝ n) : rmpcPolicy A B Q R Plqr K Xbar Ubar Obar Δ N x =
      (if hN : 0 < N then rmpcOptSeq A B Q R Plqr Xbar Ubar Obar Δ N x ⟨0, hN⟩ else 0) +
        matCLM K (x - rmpcRefState A B Q R Plqr Xbar Ubar Obar Δ N x) := rfl

@[simp, grind =] lemma rmpcPolicy_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (Plqr : Matrix n n ℝ) (K : Matrix m n ℝ) (Xbar : Set (EuclideanSpace ℝ n))
    (Ubar : Set (EuclideanSpace ℝ m)) (Obar Δ : Set (EuclideanSpace ℝ n)) (N : ℕ)
    (x : EuclideanSpace ℝ n) : rmpcPolicy A B Q R Plqr K Xbar Ubar Obar Δ (N + 1) x =
      rmpcOptSeq A B Q R Plqr Xbar Ubar Obar Δ (N + 1) x 0 +
        matCLM K (x - rmpcRefState A B Q R Plqr Xbar Ubar Obar Δ (N + 1) x) := by
  rw [rmpcPolicy_def, dite_eq_left (Nat.zero_lt_succ N)]; rfl

lemma isRMPCAdmissible_and_isMinOn_rmpcOptPair {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Plqr : Matrix n n ℝ}
    {Xbar : Set (EuclideanSpace ℝ n)} {Ubar : Set (EuclideanSpace ℝ m)}
    {Obar Δ : Set (EuclideanSpace ℝ n)} (hX_cl : IsClosed Xbar) (hX_cv : Convex ℝ Xbar)
    (hU_cl : IsClosed Ubar) (hU_cv : Convex ℝ Ubar) (hO_cl : IsClosed Obar) (hO_cv : Convex ℝ Obar)
    (hΔ_cl : IsClosed Δ) (hΔ_cv : Convex ℝ Δ) (hQ : Q.PosDef) (hR : R.PosDef) (hP : Plqr.PosSemidef)
    (N : ℕ) {x : EuclideanSpace ℝ n} (hx : x ∈ mpcFeasibleDom A B Xbar Ubar Obar (N + 1) + Δ) :
    IsRMPCAdmissible A B Xbar Ubar Obar Δ (N + 1) x
        (rmpcRefState A B Q R Plqr Xbar Ubar Obar Δ (N + 1) x)
        (rmpcOptSeq A B Q R Plqr Xbar Ubar Obar Δ (N + 1) x) ∧
      IsMinOn (fun q ↦ mpcCost A B Q R Plqr (N + 1) q.1 q.2)
        {q | IsRMPCAdmissible A B Xbar Ubar Obar Δ (N + 1) x q.1 q.2}
        (rmpcOptPair A B Q R Plqr Xbar Ubar Obar Δ (N + 1) x) := by
  have hex := (existsUnique_isRMPCMinimizer hX_cl hX_cv hU_cl hU_cv hO_cl hO_cv hΔ_cl hΔ_cv
    hQ hR hP N hx).exists
  rw [rmpcRefState_def, rmpcOptSeq_def, rmpcOptPair_def]
  simp only [hex, ↓reduceDIte]; exact Classical.choose_spec hex

/-- **Proposition D.1 (Part 1)** (Mayne et al. 2005, Prop. 2): $V^{\mathrm{RMPC}}(x) =
V^{\overline{\mathrm{MPC}}}(\bar x_0(x))$ and $\bar u(x) = u^\star(\bar x_0(x))$. -/
theorem rmpcValue_eq_mpcValue_ref {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {Plqr : Matrix n n ℝ} {Xbar : Set (EuclideanSpace ℝ n)}
    {Ubar : Set (EuclideanSpace ℝ m)} {Obar Δ : Set (EuclideanSpace ℝ n)}
    (hX_cl : IsClosed Xbar) (hX_cv : Convex ℝ Xbar) (hU_cl : IsClosed Ubar) (hU_cv : Convex ℝ Ubar)
    (hO_cl : IsClosed Obar) (hO_cv : Convex ℝ Obar) (hΔ_cl : IsClosed Δ) (hΔ_cv : Convex ℝ Δ)
    (hQ : Q.PosDef) (hR : R.PosDef) (hP : Plqr.PosSemidef) (N : ℕ) {x : EuclideanSpace ℝ n}
    (hx : x ∈ mpcFeasibleDom A B Xbar Ubar Obar (N + 1) + Δ) :
    let x₀ := rmpcRefState A B Q R Plqr Xbar Ubar Obar Δ (N + 1) x
    rmpcOptSeq A B Q R Plqr Xbar Ubar Obar Δ (N + 1) x =
        mpcOptSeq A B Q R Plqr Xbar Ubar Obar (N + 1) x₀ ∧
      rmpcValue A B Q R Plqr Xbar Ubar Obar Δ (N + 1) x =
        mpcValue A B Q R Plqr Xbar Ubar Obar (N + 1) x₀ := by
  intro x₀
  obtain ⟨hadm, hmin⟩ := isRMPCAdmissible_and_isMinOn_rmpcOptPair
    hX_cl hX_cv hU_cl hU_cv hO_cl hO_cv hΔ_cl hΔ_cv hQ hR hP N hx
  have heq : mpcOptSeq A B Q R Plqr Xbar Ubar Obar (N + 1) x₀ =
      rmpcOptSeq A B Q R Plqr Xbar Ubar Obar Δ (N + 1) x :=
    (mpcOptSeq_eq_iff hX_cl hX_cv hU_cl hU_cv hO_cl hO_cv hQ.posSemidef hR hP (N + 1)
      ((mem_mpcFeasibleDom_iff_exists_isMPCAdmissible A B Xbar Ubar Obar (N + 1) x₀).mpr
        ⟨_, hadm.1⟩) _).mpr ⟨hadm.1, fun v hv ↦ isMinOn_iff.mp hmin (x₀, v) ⟨hv, hadm.2⟩⟩
  exact ⟨heq.symm, by rw [rmpcValue_def, mpcValue_def, ← heq]⟩

/-- **Proposition D.1 (Part 1, policy form)**:
$\boldsymbol{\pi}(x) = \bar\pi(\bar x_0(x)) + K (x - \bar x_0(x))$. -/
theorem rmpcPolicy_eq_mpcPolicy_ref_add_klqr {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Plqr : Matrix n n ℝ} (K : Matrix m n ℝ)
    {Xbar : Set (EuclideanSpace ℝ n)} {Ubar : Set (EuclideanSpace ℝ m)}
    {Obar Δ : Set (EuclideanSpace ℝ n)} (hX_cl : IsClosed Xbar) (hX_cv : Convex ℝ Xbar)
    (hU_cl : IsClosed Ubar) (hU_cv : Convex ℝ Ubar) (hO_cl : IsClosed Obar) (hO_cv : Convex ℝ Obar)
    (hΔ_cl : IsClosed Δ) (hΔ_cv : Convex ℝ Δ) (hQ : Q.PosDef) (hR : R.PosDef)
    (hP : Plqr.PosSemidef) (N : ℕ) {x : EuclideanSpace ℝ n}
    (hx : x ∈ mpcFeasibleDom A B Xbar Ubar Obar (N + 1) + Δ) :
    let x₀ := rmpcRefState A B Q R Plqr Xbar Ubar Obar Δ (N + 1) x
    rmpcPolicy A B Q R Plqr K Xbar Ubar Obar Δ (N + 1) x =
      mpcPolicy A B Q R Plqr Xbar Ubar Obar (N + 1) x₀ + matCLM K (x - x₀) := by
  have hseq := (rmpcValue_eq_mpcValue_ref hX_cl hX_cv hU_cl hU_cv hO_cl hO_cv hΔ_cl hΔ_cv
    hQ hR hP N hx).1
  intro x₀; rw [rmpcPolicy_succ, mpcPolicy_succ, hseq]

/-- **Proposition D.1 (Part 2)** (Mayne et al. 2005, Prop. 2): when $x \in \Delta$ and
$0 \in \bar{\mathcal{X}}, \bar{\mathcal{U}}, \bar{\mathcal{O}}_\infty$, we have
$V^{\mathrm{RMPC}}(x) = 0$, $\bar x_0(x) = 0$, $\bar u(x) = 0$, and $\boldsymbol{\pi}(x) = K x$. -/
theorem rmpc_of_mem_disturbanceInvariant {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {Plqr : Matrix n n ℝ} (K : Matrix m n ℝ)
    {Xbar : Set (EuclideanSpace ℝ n)} {Ubar : Set (EuclideanSpace ℝ m)}
    {Obar Δ : Set (EuclideanSpace ℝ n)} (hX_cl : IsClosed Xbar) (hX_cv : Convex ℝ Xbar)
    (hX0 : (0 : EuclideanSpace ℝ n) ∈ Xbar) (hU_cl : IsClosed Ubar) (hU_cv : Convex ℝ Ubar)
    (hU0 : (0 : EuclideanSpace ℝ m) ∈ Ubar) (hO_cl : IsClosed Obar) (hO_cv : Convex ℝ Obar)
    (hO0 : (0 : EuclideanSpace ℝ n) ∈ Obar) (hΔ_cl : IsClosed Δ) (hΔ_cv : Convex ℝ Δ)
    (hQ : Q.PosDef) (hR : R.PosDef) (hP : Plqr.PosSemidef) (N : ℕ) {x : EuclideanSpace ℝ n}
    (hxΔ : x ∈ Δ) : rmpcRefState A B Q R Plqr Xbar Ubar Obar Δ (N + 1) x = 0 ∧
      rmpcOptSeq A B Q R Plqr Xbar Ubar Obar Δ (N + 1) x = 0 ∧
      rmpcValue A B Q R Plqr Xbar Ubar Obar Δ (N + 1) x = 0 ∧
      rmpcPolicy A B Q R Plqr K Xbar Ubar Obar Δ (N + 1) x = matCLM K x := by
  have hx_dom : x ∈ mpcFeasibleDom A B Xbar Ubar Obar (N + 1) + Δ :=
    ⟨0, zero_mem_mpcFeasibleDom hX0 hU0 hO0 (N + 1), x, hxΔ, zero_add x⟩
  have hp : rmpcOptPair A B Q R Plqr Xbar Ubar Obar Δ (N + 1) x = (0, 0) :=
    (existsUnique_isRMPCMinimizer hX_cl hX_cv hU_cl hU_cv hO_cl hO_cv hΔ_cl hΔ_cv
      hQ hR hP N hx_dom).unique
      (isRMPCAdmissible_and_isMinOn_rmpcOptPair hX_cl hX_cv hU_cl hU_cv hO_cl hO_cv
        hΔ_cl hΔ_cv hQ hR hP N hx_dom)
      ⟨⟨⟨fun _ ↦ ⟨by simp [hX0], hU0⟩, by simp [hO0]⟩, by simpa using hxΔ⟩, fun q _ ↦ by
        change mpcCost A B Q R Plqr (N + 1) 0 0 ≤ mpcCost A B Q R Plqr (N + 1) q.1 q.2
        rw [mpcCost_zero_state_zero_control]
        exact mpcCost_nonneg hQ.posSemidef hR.posSemidef hP (N + 1) q.1 q.2⟩
  have href : rmpcRefState A B Q R Plqr Xbar Ubar Obar Δ (N + 1) x = 0 := by
    rw [rmpcRefState_def, hp]
  have hseq : rmpcOptSeq A B Q R Plqr Xbar Ubar Obar Δ (N + 1) x = 0 := by
    rw [rmpcOptSeq_def, hp]
  refine ⟨href, hseq, by rw [rmpcValue_def, href, hseq, mpcCost_zero_state_zero_control], ?_⟩
  rw [rmpcPolicy_succ, href, hseq, Pi.zero_apply, sub_zero, zero_add]

end RobustMPCSetup

end Papers.arxiv_2210_09206
