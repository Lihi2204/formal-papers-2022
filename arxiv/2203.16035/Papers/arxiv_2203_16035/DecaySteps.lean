module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lina Zhao, Eric Chung, "Constraint energy
   minimizing generalized multiscale finite element method for convection diffusion equation",
   arXiv:2203.16035, https://arxiv.org/abs/2203.16035. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16035.SaddlePointBasis

/-!
# Oversampling Cutoff and Exterior Energy Estimates for Basis Decay

This module formalizes Steps 1 and 2 in the proof of Lemma 4.3 of
Lina Zhao and Eric Chung, "Constraint energy minimizing generalized multiscale finite element
method for convection diffusion equation" (`arXiv:2203.16035`), establishing exterior and
annular energy decompositions and bounding the cutoff residual `(1 - χ_i^{k, k-1}) η` and
annular right inverse `μ`.

## Main declarations

* `Papers.arxiv_2203_16035.LocalSpectralSystem.remEnergy`,
  `Papers.arxiv_2203_16035.LocalSpectralSystem.annEnergy`: exterior and annular cell-summed
  diffusion energies `‖w‖_{a(Ω \ K_{i,r})}²` and `‖w‖_{a(K_{i,r} \ K_{i,r-1})}²`.
* `Papers.arxiv_2203_16035.LocalSpectralSystem.step1_cutoff_residual_energy_le`: Step 1 energy
  bound `2 ‖(1 - χ_i^{k, k-1}) η‖_a² ≤ D (1 + Λ⁻¹) ‖η‖_{a(Ω \ K_{i,k-1})}²`.
* `Papers.arxiv_2203_16035.LocalSpectralSystem.step2_rightInverse_exists`: Step 2 existence and
  energy bound `2 ‖μ‖_a² ≤ 2 D (1 + Λ⁻¹) ‖η‖_{a(Ω \ K_{i,k-1})}²` for `μ` supported in
  `K_{i,k} \ K_{i,k-1}` with `-μ + χ_i^{k, k-1} η ∈ Ṽ_0(K_{i,k})`.

## Source correspondence

* `paper2.tex`:
  * Section 4, Lemma 4.3, Steps 1–2
    (`\eqref{eq:decay2}`–`\eqref{eq:step12}`):
    `LocalSpectralSystem.remEnergy`, `LocalSpectralSystem.annEnergy`,
    `LocalSpectralSystem.step1_cutoff_residual_energy_le`,
    `LocalSpectralSystem.step2_rightInverse_exists`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2203_16035

open MeasureTheory Set TopologicalSpace
open scoped Distributions Gradient InnerProductSpace Matrix

private theorem integrable_kappa_dot_gradient (P : ConvectionDiffusionPDE) (u v : H10 P.Omega) :
    Integrable (fun x ↦ P.kappa x *
      (TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x ⬝ᵥ
        TauCeti.W1p.gradient (v : TauCeti.W1p volume P.Omega 2) x))
      (volume.restrict (P.Omega : Set Domain2D)) := by
  have h1 := TauCeti.PDE.integrable_energyIntegrand_jetField P.memLp_diffIntegrand
    (u : TauCeti.W1p volume P.Omega 2) (v : TauCeti.W1p volume P.Omega 2)
  refine h1.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.jetField_apply,
    ConvectionDiffusionPDE.diffMatrix_apply, TauCeti.PDE.matrixBilinearForm_apply,
    TauCeti.PDE.driftForm_apply, TauCeti.PDE.massForm_apply, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
    inner_zero_left, zero_mul, add_zero]
  ring

namespace LocalSpectralSystem

variable {P : ConvectionDiffusionPDE} {G : CoarseMeshHierarchy P} (S : LocalSpectralSystem P G)

theorem localABilin_eq_localEnergyNorm_sq (m : Fin G.numCoarse) (w : H10 P.Omega) :
    S.localABilin m (w : TauCeti.W1p volume P.Omega 2) (w : TauCeti.W1p volume P.Omega 2) =
      P.localEnergyNorm (G.cell m) w ^ 2 := by
  rw [S.localABilin_def, P.localEnergyNorm_sq (G.hcell_le m)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hdot : TauCeti.W1p.gradient (w : TauCeti.W1p volume P.Omega 2) x ⬝ᵥ
      TauCeti.W1p.gradient (w : TauCeti.W1p volume P.Omega 2) x =
      ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume P.Omega 2) x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    rfl
  dsimp only
  rw [hdot]

theorem localABilin_self_nonneg (m : Fin G.numCoarse) (w : H10 P.Omega) :
    0 ≤ S.localABilin m (w : TauCeti.W1p volume P.Omega 2) (w : TauCeti.W1p volume P.Omega 2) := by
  rw [localABilin_eq_localEnergyNorm_sq]
  exact sq_nonneg _

theorem diffBilin_eq_sum_localABilin (u v : H10 P.Omega) :
    P.diffBilin u v =
      ∑ m : Fin G.numCoarse,
        S.localABilin m (u : TauCeti.W1p volume P.Omega 2) (v : TauCeti.W1p volume P.Omega 2) := by
  rw [P.diffBilin_eq_integral, integral_eq_sum_cell (G := G) (integrable_kappa_dot_gradient P u v)]
  simp only [S.localABilin_def]

/-- Exterior energy `‖w‖_{a(Ω \ K_{i,r})}² = ∑_{m ∉ oversampleCells i r} a_m(w, w)`. -/
def remEnergy (i : Fin G.numCoarse) (r : ℕ) (w : H10 P.Omega) : ℝ :=
  ∑ m ∈ Finset.univ \ G.oversampleCells i r,
    S.localABilin m (w : TauCeti.W1p volume P.Omega 2) (w : TauCeti.W1p volume P.Omega 2)

theorem remEnergy_def (i : Fin G.numCoarse) (r : ℕ) (w : H10 P.Omega) :
    S.remEnergy i r w =
      ∑ m ∈ Finset.univ \ G.oversampleCells i r,
        S.localABilin m
          (w : TauCeti.W1p volume P.Omega 2) (w : TauCeti.W1p volume P.Omega 2) := by rfl

/-- Annulus energy `‖w‖_{a(K_{i,r} \ K_{i,r-1})}² = ∑_{m ∈ oversampleCells i r \ ...} a_m(w, w)`. -/
def annEnergy (i : Fin G.numCoarse) (r : ℕ) (w : H10 P.Omega) : ℝ :=
  ∑ m ∈ G.oversampleCells i r \ G.oversampleCells i (r - 1),
    S.localABilin m (w : TauCeti.W1p volume P.Omega 2) (w : TauCeti.W1p volume P.Omega 2)

theorem annEnergy_def (i : Fin G.numCoarse) (r : ℕ) (w : H10 P.Omega) :
    S.annEnergy i r w =
      ∑ m ∈ G.oversampleCells i r \ G.oversampleCells i (r - 1),
        S.localABilin m
          (w : TauCeti.W1p volume P.Omega 2) (w : TauCeti.W1p volume P.Omega 2) := by rfl

theorem remEnergy_nonneg (i : Fin G.numCoarse) (r : ℕ) (w : H10 P.Omega) :
    0 ≤ S.remEnergy i r w :=
  Finset.sum_nonneg fun m _ ↦ S.localABilin_self_nonneg m w

theorem annEnergy_nonneg (i : Fin G.numCoarse) (r : ℕ) (w : H10 P.Omega) :
    0 ≤ S.annEnergy i r w :=
  Finset.sum_nonneg fun m _ ↦ S.localABilin_self_nonneg m w

theorem remEnergy_zero_le (i : Fin G.numCoarse) (w : H10 P.Omega) :
    S.remEnergy i 0 w ≤ P.diffBilin w w := by
  rw [remEnergy, S.diffBilin_eq_sum_localABilin]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset)
    fun m _ _ ↦ S.localABilin_self_nonneg m w

theorem remEnergy_pred_eq_add (i : Fin G.numCoarse) {r : ℕ} (_hr : 1 ≤ r)
    (w : H10 P.Omega) :
    S.remEnergy i (r - 1) w = S.remEnergy i r w + S.annEnergy i r w := by
  have hsub : G.oversampleCells i (r - 1) ⊆ G.oversampleCells i r :=
    (G.hoversample_mono i (Nat.sub_le r 1)).2
  have hunion :
      (Finset.univ \ G.oversampleCells i r) ∪
        (G.oversampleCells i r \ G.oversampleCells i (r - 1)) =
        Finset.univ \ G.oversampleCells i (r - 1) := by
    ext m
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro (hm | ⟨_, hm⟩)
      · exact fun h ↦ hm (hsub h)
      · exact hm
    · intro hm
      by_cases hmr : m ∈ G.oversampleCells i r
      · exact Or.inr ⟨hmr, hm⟩
      · exact Or.inl hmr
  have hdisj : Disjoint (Finset.univ \ G.oversampleCells i r)
      (G.oversampleCells i r \ G.oversampleCells i (r - 1)) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    exact (Finset.mem_sdiff.mp hm1).2 (Finset.mem_sdiff.mp hm2).1
  rw [remEnergy, remEnergy, annEnergy, ← hunion, Finset.sum_union hdisj]

private theorem lp_finset_sum_ae_ds {ι : Type*} (s : Finset ι)
    (f : ι → Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    ∀ᵐ x ∂volume.restrict (P.Omega : Set Domain2D),
      ((∑ r ∈ s, f r : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) : Domain2D → ℝ) x =
        ∑ r ∈ s, (f r : Domain2D → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (P.Omega : Set Domain2D))] with x hx
    rw [Finset.sum_empty, hx, Pi.zero_apply, Finset.sum_empty]
  | @insert a t ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ r ∈ t, f r), ih] with x hadd hih
    rw [Finset.sum_insert ha, hadd, Pi.add_apply, hih, Finset.sum_insert ha]

private theorem map_finset_sum_real {M : Type*} [AddCommMonoid M]
    (f : M → ℝ) (hf0 : f 0 = 0) (hfadd : ∀ u v, f (u + v) = f u + f v)
    {ι : Type*} (s : Finset ι) (g : ι → M) :
    f (∑ x ∈ s, g x) = ∑ x ∈ s, f (g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hf0]
  | @insert a t ha ih => rw [Finset.sum_insert ha, hfadd, ih, Finset.sum_insert ha]

private theorem localSBilin_add_right (m : Fin G.numCoarse)
    (u v w : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.localSBilin m u (v + w) = S.localSBilin m u v + S.localSBilin m u w := by
  rw [S.localSBilin_comm, S.localSBilin_add_left, S.localSBilin_comm m v u,
    S.localSBilin_comm m w u]

private theorem localSBilin_smul_right (m : Fin G.numCoarse) (c : ℝ)
    (u v : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.localSBilin m u (c • v) = c * S.localSBilin m u v := by
  rw [S.localSBilin_comm, S.localSBilin_smul_left, S.localSBilin_comm m v u]

private theorem localSBilin_zero_right (m : Fin G.numCoarse)
    (u : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.localSBilin m u 0 = 0 := by
  rw [S.localSBilin_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
    (Lp.coeFn_zero ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))] with x hx
  rw [hx, Pi.zero_apply, mul_zero]

private theorem gradient_sub_ae (u v : TauCeti.W1p volume P.Omega 2) :
    ∀ᵐ x ∂volume.restrict (P.Omega : Set Domain2D),
      TauCeti.W1p.gradient (u - v) x = TauCeti.W1p.gradient u x - TauCeti.W1p.gradient v x := by
  filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient v)] with x hsub
  rw [← TauCeti.W1p.gradientL_apply (u - v), map_sub,
    TauCeti.W1p.gradientL_apply u, TauCeti.W1p.gradientL_apply v, hsub, Pi.sub_apply]

private theorem h10_coe_sub (u v : H10 P.Omega) :
    ((u - v : H10 P.Omega) : TauCeti.W1p volume P.Omega 2) =
      (u : TauCeti.W1p volume P.Omega 2) - (v : TauCeti.W1p volume P.Omega 2) := rfl

private theorem value_h10_add_ds (u v : H10 P.Omega) :
    TauCeti.W1p.value ((u + v : H10 P.Omega) : TauCeti.W1p volume P.Omega 2) =
      TauCeti.W1p.value (u : TauCeti.W1p volume P.Omega 2) +
        TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2) := by
  rw [AddMemClass.coe_add]
  simpa only [← TauCeti.W1p.valueL_apply] using
    map_add (TauCeti.W1p.valueL (mu := volume) (Omega := P.Omega) (p := 2))
      (u : TauCeti.W1p volume P.Omega 2) (v : TauCeti.W1p volume P.Omega 2)

private theorem value_h10_neg_ds (u : H10 P.Omega) :
    TauCeti.W1p.value ((-u : H10 P.Omega) : TauCeti.W1p volume P.Omega 2) =
      -TauCeti.W1p.value (u : TauCeti.W1p volume P.Omega 2) := by
  rw [Submodule.coe_neg]
  simpa only [← TauCeti.W1p.valueL_apply] using
    map_neg (TauCeti.W1p.valueL (mu := volume) (Omega := P.Omega) (p := 2))
      (u : TauCeti.W1p volume P.Omega 2)

private theorem sum_ite_not_mem {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ) :
    (∑ m ∈ s, if m ∉ t then f m else 0) = ∑ m ∈ s \ t, f m := by
  rw [← Finset.sum_filter]
  congr 1
  ext m
  simp [Finset.mem_filter, Finset.mem_sdiff]

private theorem sum_const_mul_real {α : Type*} (s : Finset α) (c : ℝ) (f : α → ℝ) :
    (∑ m ∈ s, c * f m) = c * ∑ m ∈ s, f m :=
  (Finset.mul_sum s f c).symm

private theorem sum_add_real {α : Type*} (s : Finset α) (f g : α → ℝ) :
    (∑ m ∈ s, (f m + g m)) = (∑ m ∈ s, f m) + ∑ m ∈ s, g m :=
  Finset.sum_add_distrib

private theorem integral_const_mul_real (μ : Measure Domain2D) (c : ℝ) (f : Domain2D → ℝ) :
    (∫ x, c * f x ∂μ) = c * ∫ x, f x ∂μ :=
  integral_const_mul c f

private theorem dotProduct_self_domain2d (v : Domain2D) : v ⬝ᵥ v = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  rfl

private theorem localProj_sum (m : Fin G.numCoarse) {ι : Type*} (s : Finset ι)
    (f : ι → Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.localProj m (∑ x ∈ s, f x) = ∑ x ∈ s, S.localProj m (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [S.localProj_zero]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, S.localProj_add, ih, Finset.sum_insert ha]

private theorem globalProj_neg (u : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.globalProj (-u) = -S.globalProj u := by
  have h1 : (-u : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) = (-1 : ℝ) • u :=
    (neg_one_smul ℝ u).symm
  rw [h1, S.globalProj_smul]
  exact neg_one_smul ℝ (S.globalProj u)

private theorem localProj_eigenfun_self (a : Fin G.numCoarse) (t : Fin (S.numModes a)) :
    S.localProj a (S.eigenfunL2 a t) = S.eigenfunL2 a t := by
  rw [S.localProj_def, Finset.sum_eq_single t]
  · have hpos : 0 < S.localSBilin a (S.eigenfunL2 a t) (S.eigenfunL2 a t) := by
      rw [S.localSBilin_eigenfunL2_eigenfunL2]
      simpa only [sq, mul_assoc] using S.heigenfun_norm_pos a t
    rw [div_self hpos.ne', one_smul]
  · intro t' _ ht'
    have horth : S.localSBilin a (S.eigenfunL2 a t) (S.eigenfunL2 a t') = 0 := by
      rw [S.localSBilin_eigenfunL2_eigenfunL2]
      simpa only [mul_assoc] using S.heigenfun_orth a ht'.symm
    rw [horth, zero_div, zero_smul]
  · intro hmem
    exact absurd (Finset.mem_univ t) hmem

private theorem localProj_value_ae_eq_zero_outside_cell
    (r : Fin G.numCoarse) (u : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    ∀ᵐ x ∂volume.restrict P.Omega,
      x ∉ (G.cell r : Set Domain2D) → (S.localProj r u : Domain2D → ℝ) x = 0 := by
  rw [S.localProj_def]
  have hsum_ae := lp_finset_sum_ae_ds (P := P) (Finset.univ : Finset (Fin (S.numModes r)))
    (fun s ↦ (S.localSBilin r u (S.eigenfunL2 r s) /
      S.localSBilin r (S.eigenfunL2 r s) (S.eigenfunL2 r s)) • S.eigenfunL2 r s)
  have hall_s : ∀ᵐ x ∂volume.restrict P.Omega,
      ∀ s ∈ (Finset.univ : Finset (Fin (S.numModes r))),
        x ∉ (G.cell r : Set Domain2D) →
          (((S.localSBilin r u (S.eigenfunL2 r s) /
            S.localSBilin r (S.eigenfunL2 r s) (S.eigenfunL2 r s)) •
            S.eigenfunL2 r s : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
            Domain2D → ℝ) x = 0 := by
    rw [Filter.eventually_all_finset]
    intro s _
    filter_upwards [Lp.coeFn_smul
        (S.localSBilin r u (S.eigenfunL2 r s) /
          S.localSBilin r (S.eigenfunL2 r s) (S.eigenfunL2 r s))
        (S.eigenfunL2 r s),
      S.eigenfunL2_ae_eq_zero_of_notMem r s] with x hsmul hsupp hxnot
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hsupp hxnot, mul_zero]
  filter_upwards [hsum_ae, hall_s] with x hxs halls hxnot
  rw [hxs]
  exact Finset.sum_eq_zero fun s hs ↦ halls s hs hxnot

private theorem localProj_globalProj (m : Fin G.numCoarse)
    (u : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.localProj m (S.globalProj u) = S.localProj m u := by
  rw [S.globalProj_def, S.localProj_sum (ι := Fin G.numCoarse), Finset.sum_eq_single m]
  · have hinner :
        S.localProj m
          (∑ t : Fin (S.numModes m),
            (S.localSBilin m u (S.eigenfunL2 m t) /
              S.localSBilin m (S.eigenfunL2 m t) (S.eigenfunL2 m t)) • S.eigenfunL2 m t) =
        ∑ t : Fin (S.numModes m),
          S.localProj m
            ((S.localSBilin m u (S.eigenfunL2 m t) /
              S.localSBilin m (S.eigenfunL2 m t) (S.eigenfunL2 m t)) •
              S.eigenfunL2 m t) :=
      S.localProj_sum m Finset.univ _
    calc
      S.localProj m (S.localProj m u) =
          S.localProj m
            (∑ t : Fin (S.numModes m),
              (S.localSBilin m u (S.eigenfunL2 m t) /
                S.localSBilin m (S.eigenfunL2 m t) (S.eigenfunL2 m t)) •
                S.eigenfunL2 m t) := by
        rw [← S.localProj_def]
      _ = ∑ t : Fin (S.numModes m),
            S.localProj m
              ((S.localSBilin m u (S.eigenfunL2 m t) /
                S.localSBilin m (S.eigenfunL2 m t) (S.eigenfunL2 m t)) •
                S.eigenfunL2 m t) := hinner
      _ = ∑ t : Fin (S.numModes m),
            (S.localSBilin m u (S.eigenfunL2 m t) /
              S.localSBilin m (S.eigenfunL2 m t) (S.eigenfunL2 m t)) • S.eigenfunL2 m t := by
        refine Finset.sum_congr (rfl : (Finset.univ : Finset (Fin (S.numModes m))) = _) fun t _ ↦ ?_
        rw [S.localProj_smul, S.localProj_eigenfun_self]
      _ = S.localProj m u := (S.localProj_def m u).symm
  · intro a _ ham
    rw [S.localProj_def]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have horth : S.localSBilin m (S.localProj a u) (S.eigenfunL2 m t) = 0 := by
      rw [S.localSBilin_def]
      refine integral_eq_zero_of_ae ?_
      have hdisj := G.hcell_disjoint ham
      filter_upwards [ae_restrict_mem (G.cell m).isOpen.measurableSet,
        ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
          (S.localProj_value_ae_eq_zero_outside_cell a u)] with x hxm hx0
      have hxnot : x ∉ (G.cell a : Set Domain2D) := Set.disjoint_right.mp hdisj hxm
      rw [hx0 hxnot, mul_zero, zero_mul, Pi.zero_apply]
    rw [horth, zero_div, zero_smul]
  · intro hm
    exact absurd (Finset.mem_univ m) hm

private theorem localSBilin_localProj_le_self (m : Fin G.numCoarse)
    (u : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.localSBilin m (S.localProj m u) (S.localProj m u) ≤ S.localSBilin m u u := by
  have horth_ej : ∀ j : Fin (S.numModes m),
      S.localSBilin m (u - S.localProj m u) (S.eigenfunL2 m j) = 0 := by
    intro j
    rw [S.localSBilin_sub_left, sub_eq_zero, S.localSBilin_comm m (S.localProj m u) _,
      S.localProj_def,
      map_finset_sum_real (fun z ↦ S.localSBilin m (S.eigenfunL2 m j) z)
        (S.localSBilin_zero_right m _) (fun z₁ z₂ ↦ S.localSBilin_add_right m _ z₁ z₂),
      Finset.sum_eq_single j]
    · rw [S.localSBilin_smul_right]
      have hpos : 0 < S.localSBilin m (S.eigenfunL2 m j) (S.eigenfunL2 m j) := by
        rw [S.localSBilin_eigenfunL2_eigenfunL2]
        simpa only [sq, mul_assoc] using S.heigenfun_norm_pos m j
      rw [div_mul_cancel₀ _ hpos.ne']
    · intro t _ htj
      rw [S.localSBilin_smul_right]
      have horth : S.localSBilin m (S.eigenfunL2 m j) (S.eigenfunL2 m t) = 0 := by
        rw [S.localSBilin_eigenfunL2_eigenfunL2]
        simpa only [mul_assoc] using S.heigenfun_orth m htj.symm
      rw [horth, mul_zero]
    · intro hm
      exact absurd (Finset.mem_univ j) hm
  have horth_proj : S.localSBilin m (u - S.localProj m u) (S.localProj m u) = 0 := by
    conv_lhs => rhs; rw [S.localProj_def]
    rw [map_finset_sum_real (fun z ↦ S.localSBilin m (u - S.localProj m u) z)
      (S.localSBilin_zero_right m _) (fun z₁ z₂ ↦ S.localSBilin_add_right m _ z₁ z₂)]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [S.localSBilin_smul_right, horth_ej t, mul_zero]
  have hnonneg : 0 ≤ S.localSBilin m (u - S.localProj m u) (u - S.localProj m u) :=
    S.localSBilin_self_nonneg m _
  have hexp : S.localSBilin m (u - S.localProj m u) (u - S.localProj m u) =
      S.localSBilin m u u -
        2 * S.localSBilin m (u - S.localProj m u) (S.localProj m u) -
        S.localSBilin m (S.localProj m u) (S.localProj m u) := by
    rw [S.localSBilin_sub_left, S.localSBilin_comm m u (u - S.localProj m u),
      S.localSBilin_sub_left, S.localSBilin_comm m (S.localProj m u) (u - S.localProj m u),
      S.localSBilin_sub_left, S.localSBilin_comm m (S.localProj m u) u]
    ring
  linarith

theorem localProj_eq_of_ae_eq_cell (m : Fin G.numCoarse)
    (u w : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))
    (h : ∀ᵐ x ∂volume.restrict (G.cell m), u x = w x) :
    S.localProj m u = S.localProj m w := by
  rw [S.localProj_def, S.localProj_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hnum : S.localSBilin m u (S.eigenfunL2 m j) =
      S.localSBilin m w (S.eigenfunL2 m j) := by
    rw [S.localSBilin_def, S.localSBilin_def]
    refine integral_congr_ae ?_
    filter_upwards [h] with x hx
    rw [hx]
  rw [hnum]

theorem localProj_cutoffMul_eq_zero_of_mem_inner
    {i m : Fin G.numCoarse} {M inner : ℕ} (h : inner < M)
    {η : H10 P.Omega} (hη : η ∈ S.auxKernel) (hm : m ∈ G.oversampleCells i inner) :
    S.localProj m (TauCeti.W1p.value ((G.cutoffMul i M inner h η : H10 P.Omega) :
      TauCeti.W1p volume P.Omega 2)) = 0 := by
  have hae : ∀ᵐ x ∂volume.restrict (G.cell m),
      TauCeti.W1p.value ((G.cutoffMul i M inner h η : H10 P.Omega) :
        TauCeti.W1p volume P.Omega 2) x =
      TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2) x := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
      (G.value_cutoffMul_ae i M inner h η),
      ae_restrict_mem (G.cell m).isOpen.measurableSet] with x hx hxm
    have hxin : x ∈ (G.oversample i inner : Set Domain2D) :=
      (G.hoversample_union i inner).2 m hm hxm
    rw [hx, G.hcutoff_one i M inner h x hxin, one_mul]
  rw [S.localProj_eq_of_ae_eq_cell m _ _ hae, ← S.localProj_globalProj m,
    S.mem_auxKernel_iff.mp hη, S.localProj_zero]

theorem localProj_cutoffMul_eq_zero_of_notMem_outer
    {i m : Fin G.numCoarse} {M inner : ℕ} (h : inner < M)
    (η : H10 P.Omega) (hm : m ∉ G.oversampleCells i M) :
    S.localProj m (TauCeti.W1p.value ((G.cutoffMul i M inner h η : H10 P.Omega) :
      TauCeti.W1p volume P.Omega 2)) = 0 := by
  have hae : ∀ᵐ x ∂volume.restrict (G.cell m),
      (TauCeti.W1p.value ((G.cutoffMul i M inner h η : H10 P.Omega) :
        TauCeti.W1p volume P.Omega 2) : Domain2D → ℝ) x =
      (0 : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) x := by
    have hmem := G.cutoffMul_mem_zeroTraceSubmodule i M inner h η
    rw [P.mem_zeroTraceSubmodule_iff] at hmem
    have hdisj : Disjoint (G.cell m : Set Domain2D)
        (⋃ r ∈ G.oversampleCells i M, (G.cell r : Set Domain2D)) := by
      rw [Set.disjoint_iUnion₂_right]
      intro r hr
      exact G.hcell_disjoint (fun hEq ↦ hm (hEq ▸ hr))
    have hnull : volume ((G.cell m : Set Domain2D) ∩ (G.oversample i M : Set Domain2D)) = 0 := by
      refine measure_mono_null (fun x ⟨hxm, hxM⟩ ↦ ?_) (G.hoversample_union i M).1
      exact ⟨hxM, fun hxu ↦ Set.disjoint_left.mp hdisj hxm hxu⟩
    have hnotM : ∀ᵐ x ∂volume.restrict (G.cell m), x ∉ (G.oversample i M : Set Domain2D) := by
      rw [ae_restrict_iff' (G.cell m).isOpen.measurableSet, ae_iff]
      have hcomp :
          {a | ¬(a ∈ (G.cell m : Set Domain2D) → a ∉ (G.oversample i M : Set Domain2D))} =
            (G.cell m : Set Domain2D) ∩ (G.oversample i M : Set Domain2D) := by
        ext x
        simp
      rw [hcomp]
      exact hnull
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le m) hmem,
      hnotM,
      ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
        (Lp.coeFn_zero ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))] with x hx hxM hz
    rw [hx hxM, hz, Pi.zero_apply]
  rw [S.localProj_eq_of_ae_eq_cell m _ _ hae, S.localProj_zero]

private theorem norm_sub_sq_le_two_mul_add_two_mul {E : Type*} [SeminormedAddCommGroup E]
    (a b : E) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 : ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
  have h2 : ‖a - b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 := sq_nonneg (‖a‖ - ‖b‖)
  linarith

private lemma step1_pointwise_algebra
    {g_res g_η g_χ : Domain2D} {v_η χ_x κ_x b_x C_g β₀ H : ℝ}
    (hgx : g_res = (1 - χ_x) • g_η - v_η • g_χ)
    (hχ0 : 0 ≤ χ_x) (hχ1 : χ_x ≤ 1)
    (hcg : ‖g_χ‖ ≤ C_g * H⁻¹)
    (hH : 0 < H) (hβ0 : 0 < β₀) (hb : β₀ ≤ b_x) (hκ : 0 ≤ κ_x) :
    κ_x * (g_res ⬝ᵥ g_res) ≤
      2 * (κ_x * (g_η ⬝ᵥ g_η)) +
        2 * (C_g ^ 2 * β₀ ^ (-2 : ℝ)) * (H ^ (-2 : ℝ) * κ_x * b_x ^ 2 * v_η * v_η) := by
  have hnorm_res : ‖g_res‖ ^ 2 = ‖(1 - χ_x) • g_η - v_η • g_χ‖ ^ 2 :=
    congrArg (fun v : Domain2D ↦ ‖v‖ ^ 2) hgx
  have hnorm_split := norm_sub_sq_le_two_mul_add_two_mul ((1 - χ_x) • g_η) (v_η • g_χ)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs, sq_abs] at hnorm_split
  have h1m_sq : (1 - χ_x) ^ 2 ≤ 1 := by nlinarith
  have hg_sq : ‖g_χ‖ ^ 2 ≤ C_g ^ 2 * H ^ (-2 : ℝ) := by
    have h1 : ‖g_χ‖ ^ 2 ≤ (C_g * H⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcg 2
    have h2 : H⁻¹ ^ 2 = H ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hH.le, Real.rpow_two, inv_pow]
    calc
      ‖g_χ‖ ^ 2 ≤ (C_g * H⁻¹) ^ 2 := h1
      _ = C_g ^ 2 * H⁻¹ ^ 2 := by ring
      _ = C_g ^ 2 * H ^ (-2 : ℝ) := by rw [h2]
  have hbeta_sq : 1 ≤ β₀ ^ (-2 : ℝ) * b_x ^ 2 := by
    have hb_pow : β₀ ^ 2 ≤ b_x ^ 2 := pow_le_pow_left₀ hβ0.le hb 2
    have hpow2 : β₀ ^ (-2 : ℝ) = (β₀ ^ 2)⁻¹ := by
      rw [Real.rpow_neg hβ0.le, Real.rpow_two]
    rw [hpow2, ← div_eq_inv_mul, one_le_div (sq_pos_of_pos hβ0)]
    exact hb_pow
  have hterm1 : (1 - χ_x) ^ 2 * ‖g_η‖ ^ 2 ≤ ‖g_η‖ ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) h1m_sq
  have hterm2 : v_η ^ 2 * ‖g_χ‖ ^ 2 ≤
      (C_g ^ 2 * β₀ ^ (-2 : ℝ)) * (H ^ (-2 : ℝ) * b_x ^ 2 * v_η ^ 2) := by
    have h1 : v_η ^ 2 * ‖g_χ‖ ^ 2 ≤ v_η ^ 2 * (C_g ^ 2 * H ^ (-2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hg_sq (sq_nonneg _)
    have hH_nonneg : 0 ≤ H ^ (-2 : ℝ) := Real.rpow_nonneg hH.le _
    have hc_nonneg : 0 ≤ C_g ^ 2 := sq_nonneg _
    calc
      v_η ^ 2 * ‖g_χ‖ ^ 2 ≤ v_η ^ 2 * (C_g ^ 2 * H ^ (-2 : ℝ)) := h1
      _ = (C_g ^ 2 * H ^ (-2 : ℝ) * v_η ^ 2) * 1 := by ring
      _ ≤ (C_g ^ 2 * H ^ (-2 : ℝ) * v_η ^ 2) * (β₀ ^ (-2 : ℝ) * b_x ^ 2) :=
          mul_le_mul_of_nonneg_left hbeta_sq (by positivity)
      _ = (C_g ^ 2 * β₀ ^ (-2 : ℝ)) * (H ^ (-2 : ℝ) * b_x ^ 2 * v_η ^ 2) := by ring
  rw [dotProduct_self_domain2d, dotProduct_self_domain2d, hnorm_res]
  calc
    κ_x * ‖(1 - χ_x) • g_η - v_η • g_χ‖ ^ 2 ≤
        κ_x * (2 * ((1 - χ_x) ^ 2 * ‖g_η‖ ^ 2) + 2 * (v_η ^ 2 * ‖g_χ‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hnorm_split hκ
    _ ≤ κ_x * (2 * ‖g_η‖ ^ 2 +
          2 * ((C_g ^ 2 * β₀ ^ (-2 : ℝ)) * (H ^ (-2 : ℝ) * b_x ^ 2 * v_η ^ 2))) := by
        gcongr
    _ = 2 * (κ_x * ‖g_η‖ ^ 2) +
          2 * (C_g ^ 2 * β₀ ^ (-2 : ℝ)) * (H ^ (-2 : ℝ) * κ_x * b_x ^ 2 * v_η * v_η) := by ring

private theorem step1_cell_bound
    (i m : Fin G.numCoarse) {k : ℕ} (hk_lt : k - 1 < k)
    (η res : H10 P.Omega) (hres : res = η - G.cutoffMul i k (k - 1) hk_lt η) :
    S.localABilin m (res : TauCeti.W1p volume P.Omega 2)
      (res : TauCeti.W1p volume P.Omega 2) ≤
    if m ∈ G.oversampleCells i (k - 1) then (0 : ℝ)
    else 2 * S.localABilin m (η : TauCeti.W1p volume P.Omega 2)
        (η : TauCeti.W1p volume P.Omega 2) +
      2 * (G.cutoffGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)) *
        S.localSBilin m (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2))
          (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2)) := by
  by_cases hm : m ∈ G.oversampleCells i (k - 1)
  · simp only [hm, ↓reduceIte]
    have hval0 : ∀ᵐ x ∂volume.restrict (G.cell m),
        TauCeti.W1p.value (res : TauCeti.W1p volume P.Omega 2) x = 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
          (Lp.coeFn_sub (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2))
            (TauCeti.W1p.value ((G.cutoffMul i k (k - 1) hk_lt η : H10 P.Omega) :
              TauCeti.W1p volume P.Omega 2))),
        ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
          (G.value_cutoffMul_ae i k (k - 1) hk_lt η),
        ae_restrict_mem (G.cell m).isOpen.measurableSet] with x hsub hcut hxm
      have hxin : x ∈ (G.oversample i (k - 1) : Set Domain2D) :=
        (G.hoversample_union i (k - 1)).2 m hm hxm
      rw [hres, Submodule.coe_sub, ← TauCeti.W1p.valueL_apply, map_sub,
        TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply, hsub, Pi.sub_apply, hcut,
        G.hcutoff_one i k (k - 1) hk_lt x hxin, one_mul, sub_self]
    have hgrad0 := TauCeti.W1p.gradient_ae_eq_zero_of_value_ae_eq_zero (G.hcell_le m) hval0
    rw [S.localABilin_def]
    have heq0 : (∫ x in G.cell m, P.kappa x *
        (TauCeti.W1p.gradient (res : TauCeti.W1p volume P.Omega 2) x ⬝ᵥ
          TauCeti.W1p.gradient (res : TauCeti.W1p volume P.Omega 2) x)) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hgrad0] with x hx
      simp [hx]
    exact le_of_eq heq0
  · simp only [hm, ↓reduceIte, S.localABilin_def, S.localSBilin_def]
    let cutH : H10 P.Omega := G.cutoffMul i k (k - 1) hk_lt η
    have hgrad_cut : ∀ᵐ x ∂volume.restrict (G.cell m),
        TauCeti.W1p.gradient (cutH : TauCeti.W1p volume P.Omega 2) x =
          G.cutoff i k (k - 1) hk_lt x •
            TauCeti.W1p.gradient (η : TauCeti.W1p volume P.Omega 2) x +
          TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2) x •
            _root_.gradient (G.cutoff i k (k - 1) hk_lt) x :=
      ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
        (G.gradient_cutoffMul_ae i k (k - 1) hk_lt η)
    have hgrad_ae : ∀ᵐ x ∂volume.restrict (G.cell m),
        TauCeti.W1p.gradient (res : TauCeti.W1p volume P.Omega 2) x =
          (1 - G.cutoff i k (k - 1) hk_lt x) •
            TauCeti.W1p.gradient (η : TauCeti.W1p volume P.Omega 2) x -
          TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2) x •
            _root_.gradient (G.cutoff i k (k - 1) hk_lt) x := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
          (gradient_sub_ae (P := P) (η : TauCeti.W1p volume P.Omega 2)
            (cutH : TauCeti.W1p volume P.Omega 2)),
        hgrad_cut] with x hsub hgrad
      have hres' : res = η - cutH := hres
      rw [hres', h10_coe_sub, hsub, hgrad]
      module
    have hcell_sub : (G.cell m : Set Domain2D) ⊆ (P.Omega : Set Domain2D) := G.hcell_le m
    have hint1 := (integrable_kappa_dot_gradient P res res).mono_measure
      (Measure.restrict_mono_set volume hcell_sub)
    have ha' := (integrable_kappa_dot_gradient P η η).mono_measure
      (Measure.restrict_mono_set volume hcell_sub)
    have hs := integrable_localSBilin (P := P) (G := G) m
      (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2))
      (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2))
    have hint2 := (ha'.const_mul 2).add
      (hs.const_mul (2 * (G.cutoffGradConst ^ 2 * P.beta0 ^ (-2 : ℝ))))
    have hrhs_eq :
        (∫ x in G.cell m,
          (2 * (P.kappa x *
            (TauCeti.W1p.gradient (η : TauCeti.W1p volume P.Omega 2) x ⬝ᵥ
              TauCeti.W1p.gradient (η : TauCeti.W1p volume P.Omega 2) x)) +
          2 * (G.cutoffGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)) *
            (G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
              TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2) x *
              TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2) x))) =
        (2 * ∫ x in G.cell m,
            P.kappa x *
              (TauCeti.W1p.gradient (η : TauCeti.W1p volume P.Omega 2) x ⬝ᵥ
                TauCeti.W1p.gradient (η : TauCeti.W1p volume P.Omega 2) x)) +
          2 * (G.cutoffGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)) *
            ∫ x in G.cell m,
              G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
                TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2) x *
                TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2) x := by
      have hi1 := integral_const_mul_real (volume.restrict (G.cell m)) (2 : ℝ)
        (fun x ↦ P.kappa x *
          (TauCeti.W1p.gradient (η : TauCeti.W1p volume P.Omega 2) x ⬝ᵥ
            TauCeti.W1p.gradient (η : TauCeti.W1p volume P.Omega 2) x))
      have hi2 := integral_const_mul_real (volume.restrict (G.cell m))
        (2 * (G.cutoffGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)))
        (fun x ↦ G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
          TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2) x *
          TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2) x)
      exact (integral_add (ha'.const_mul 2) (hs.const_mul _)).trans (congrArg₂ (· + ·) hi1 hi2)
    refine (integral_mono_ae hint1 hint2 ?_).trans_eq hrhs_eq
    filter_upwards [ae_restrict_mem (G.cell m).isOpen.measurableSet, hgrad_ae] with x hxm hgx
    have hk := P.hkappa_bounds x (G.hcell_le m hxm)
    have hb := P.hbeta_bounds x (G.hcell_le m hxm)
    have hcut_b := G.hcutoff_bounds i k (k - 1) hk_lt x
    have hcut_g := G.hcutoff_grad i k (k - 1) hk_lt x (G.hcell_le m hxm)
    exact step1_pointwise_algebra hgx hcut_b.1 hcut_b.2 hcut_g G.hmeshSize P.beta0_pos hb.1
      (le_trans P.kappa0_pos.le hk.1)

private theorem sum_sdiff_localSBilin_le_inv_spectralGap_mul_remEnergy
    (i : Fin G.numCoarse) (r : ℕ) {η : H10 P.Omega} (hη : η ∈ S.auxKernel) :
    (∑ m ∈ Finset.univ \ G.oversampleCells i r,
      S.localSBilin m (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2))
        (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2))) ≤
    S.spectralGap⁻¹ * S.remEnergy i r η := by
  have hspec := S.sum_cell_sNorm_sq_le_inv_spectralGap (w := η) hη
    (Finset.univ \ G.oversampleCells i r)
  have hcongr :
      (∑ m ∈ Finset.univ \ G.oversampleCells i r,
        P.localEnergyNorm (G.cell m) η ^ 2) =
      S.remEnergy i r η := by
    rw [remEnergy]
    exact Finset.sum_congr rfl fun m _ ↦ (S.localABilin_eq_localEnergyNorm_sq m _).symm
  rw [hcongr] at hspec
  exact hspec

/-- Step 1 of Lemma 4.3: energy bound on `(1 - χ_i^{k, k-1}) η`. -/
theorem step1_cutoff_residual_energy_le
    (i : Fin G.numCoarse) {k : ℕ} (hk_lt : k - 1 < k)
    {η : H10 P.Omega} (hη : η ∈ S.auxKernel) :
    2 * P.energyNorm (η - G.cutoffMul i k (k - 1) hk_lt η) ^ 2 ≤
      S.rightInverseConst * (1 + S.spectralGap⁻¹) * S.remEnergy i (k - 1) η := by
  obtain ⟨res, hres⟩ : ∃ res : H10 P.Omega, res = η - G.cutoffMul i k (k - 1) hk_lt η := ⟨_, rfl⟩
  rw [← hres]
  have hcell_le : ∀ m ∈ (Finset.univ : Finset (Fin G.numCoarse)),
      S.localABilin m (res : TauCeti.W1p volume P.Omega 2)
        (res : TauCeti.W1p volume P.Omega 2) ≤
      if m ∈ G.oversampleCells i (k - 1) then (0 : ℝ)
      else 2 * S.localABilin m (η : TauCeti.W1p volume P.Omega 2)
          (η : TauCeti.W1p volume P.Omega 2) +
        2 * (G.cutoffGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)) *
          S.localSBilin m (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2))
            (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2)) :=
    fun m _ ↦ S.step1_cell_bound i m hk_lt η res hres
  have hite : ∀ m : Fin G.numCoarse,
      (if m ∈ G.oversampleCells i (k - 1) then (0 : ℝ)
       else 2 * S.localABilin m (η : TauCeti.W1p volume P.Omega 2)
          (η : TauCeti.W1p volume P.Omega 2) +
        2 * (G.cutoffGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)) *
          S.localSBilin m (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2))
            (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2))) =
      if m ∉ G.oversampleCells i (k - 1) then
        2 * S.localABilin m (η : TauCeti.W1p volume P.Omega 2)
          (η : TauCeti.W1p volume P.Omega 2) +
        2 * (G.cutoffGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)) *
          S.localSBilin m (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2))
            (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2))
      else 0 := by
    intro m
    by_cases hm : m ∈ G.oversampleCells i (k - 1) <;> simp [hm]
  have hsum_res : P.energyNorm res ^ 2 ≤
      2 * S.remEnergy i (k - 1) η +
      2 * (G.cutoffGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)) *
        ∑ m ∈ Finset.univ \ G.oversampleCells i (k - 1),
          S.localSBilin m (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2))
            (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2)) := by
    rw [P.energyNorm_sq, S.diffBilin_eq_sum_localABilin]
    calc
      (∑ m : Fin G.numCoarse,
          S.localABilin m (res : TauCeti.W1p volume P.Omega 2)
            (res : TauCeti.W1p volume P.Omega 2)) ≤
          ∑ m : Fin G.numCoarse,
            (if m ∈ G.oversampleCells i (k - 1) then (0 : ℝ)
             else 2 * S.localABilin m (η : TauCeti.W1p volume P.Omega 2)
                (η : TauCeti.W1p volume P.Omega 2) +
              2 * (G.cutoffGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)) *
                S.localSBilin m (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2))
                  (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2))) :=
        Finset.sum_le_sum hcell_le
      _ = ∑ m ∈ Finset.univ \ G.oversampleCells i (k - 1),
            (2 * S.localABilin m (η : TauCeti.W1p volume P.Omega 2)
                (η : TauCeti.W1p volume P.Omega 2) +
              2 * (G.cutoffGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)) *
                S.localSBilin m (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2))
                  (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2))) := by
          have hcongr0 :
              (∑ m : Fin G.numCoarse,
                (if m ∈ G.oversampleCells i (k - 1) then (0 : ℝ)
                 else 2 * S.localABilin m (η : TauCeti.W1p volume P.Omega 2)
                    (η : TauCeti.W1p volume P.Omega 2) +
                  2 * (G.cutoffGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)) *
                    S.localSBilin m (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2))
                      (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2)))) =
              ∑ m : Fin G.numCoarse,
                if m ∉ G.oversampleCells i (k - 1) then
                  2 * S.localABilin m (η : TauCeti.W1p volume P.Omega 2)
                    (η : TauCeti.W1p volume P.Omega 2) +
                  2 * (G.cutoffGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)) *
                    S.localSBilin m (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2))
                      (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2))
                else 0 :=
            Finset.sum_congr rfl fun m _ ↦ hite m
          rw [hcongr0, sum_ite_not_mem]
      _ = 2 * S.remEnergy i (k - 1) η +
          2 * (G.cutoffGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)) *
            ∑ m ∈ Finset.univ \ G.oversampleCells i (k - 1),
              S.localSBilin m (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2))
                (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2)) := by
          have h1 := sum_add_real (Finset.univ \ G.oversampleCells i (k - 1))
            (fun m ↦ 2 * S.localABilin m (η : TauCeti.W1p volume P.Omega 2)
              (η : TauCeti.W1p volume P.Omega 2))
            (fun m ↦ 2 * (G.cutoffGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)) *
              S.localSBilin m (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2))
                (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2)))
          have h2 := sum_const_mul_real (Finset.univ \ G.oversampleCells i (k - 1)) (2 : ℝ)
            (fun m ↦ S.localABilin m (η : TauCeti.W1p volume P.Omega 2)
              (η : TauCeti.W1p volume P.Omega 2))
          have h3 := sum_const_mul_real (Finset.univ \ G.oversampleCells i (k - 1))
            (2 * (G.cutoffGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)))
            (fun m ↦ S.localSBilin m (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2))
              (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2)))
          exact h1.trans (congrArg₂ (· + ·) h2 h3)
  have hspec' := S.sum_sdiff_localSBilin_le_inv_spectralGap_mul_remEnergy i (k - 1) hη
  have hc_nonneg : 0 ≤ 2 * (G.cutoffGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)) := by
    have : 0 ≤ P.beta0 ^ (-2 : ℝ) := Real.rpow_nonneg P.beta0_pos.le _
    positivity
  have hrem_nonneg := S.remEnergy_nonneg i (k - 1) η
  have hgap_nonneg : 0 ≤ S.spectralGap⁻¹ := inv_nonneg.mpr S.hspectralGap_pos.le
  have hD_ge : 4 * (1 + G.cutoffGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)) ≤ S.rightInverseConst :=
    S.four_mul_cutoff_le_rightInverseConst
  let E_res : ℝ := P.energyNorm res ^ 2
  let R : ℝ := S.remEnergy i (k - 1) η
  let c : ℝ := G.cutoffGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)
  let Λinv : ℝ := S.spectralGap⁻¹
  have hsum_res' : E_res ≤ 2 * R + (2 * c) * (Λinv * R) :=
    hsum_res.trans (add_le_add_right (mul_le_mul_of_nonneg_left hspec' hc_nonneg) _)
  have hc_nonneg' : 0 ≤ c := by
    dsimp only [c]
    have : 0 ≤ P.beta0 ^ (-2 : ℝ) := Real.rpow_nonneg P.beta0_pos.le _
    positivity
  calc
    2 * E_res ≤ 2 * (2 * R + (2 * c) * (Λinv * R)) :=
      mul_le_mul_of_nonneg_left hsum_res' zero_le_two
    _ = 4 * R + 4 * (c * Λinv * R) := by ring
    _ ≤ 4 * R + 4 * (Λinv * R) + 4 * (c * R) + 4 * (c * Λinv * R) := by
      have h1 : 0 ≤ Λinv * R := mul_nonneg hgap_nonneg hrem_nonneg
      have h2 : 0 ≤ c * R := mul_nonneg hc_nonneg' hrem_nonneg
      linarith
    _ = 4 * (1 + c) * (1 + Λinv) * R := by ring
    _ ≤ S.rightInverseConst * (1 + Λinv) * R := by
      have h1 : 0 ≤ (1 + Λinv) * R := mul_nonneg (by linarith) hrem_nonneg
      calc
        4 * (1 + c) * (1 + Λinv) * R = (4 * (1 + c)) * ((1 + Λinv) * R) := by ring
        _ ≤ S.rightInverseConst * ((1 + Λinv) * R) := mul_le_mul_of_nonneg_right hD_ge h1
        _ = S.rightInverseConst * (1 + Λinv) * R := by ring

private theorem localSBilin_globalProj_cell_eq
    {i m : Fin G.numCoarse} {k : ℕ} (hk_lt : k - 1 < k)
    {η : H10 P.Omega} (hη : η ∈ S.auxKernel) (χ₁ : H10 P.Omega)
    (hχ₁ : χ₁ = G.cutoffMul i k (k - 1) hk_lt η) :
    S.localSBilin m
      (S.globalProj (TauCeti.W1p.value (χ₁ : TauCeti.W1p volume P.Omega 2)))
      (S.globalProj (TauCeti.W1p.value (χ₁ : TauCeti.W1p volume P.Omega 2))) =
    if m ∈ G.oversampleCells i (k - 1) then 0
    else S.localSBilin m
      (S.localProj m (TauCeti.W1p.value (χ₁ : TauCeti.W1p volume P.Omega 2)))
      (S.localProj m (TauCeti.W1p.value (χ₁ : TauCeti.W1p volume P.Omega 2))) := by
  have hproj_m : ∀ᵐ x ∂volume.restrict (G.cell m),
      (S.globalProj (TauCeti.W1p.value (χ₁ : TauCeti.W1p volume P.Omega 2)) :
        Domain2D → ℝ) x =
        (S.localProj m (TauCeti.W1p.value (χ₁ : TauCeti.W1p volume P.Omega 2)) :
          Domain2D → ℝ) x := by
    rw [S.globalProj_def]
    have hsum_ae := ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
      (lp_finset_sum_ae_ds (P := P) (Finset.univ : Finset (Fin G.numCoarse))
        fun r ↦ S.localProj r (TauCeti.W1p.value (χ₁ : TauCeti.W1p volume P.Omega 2)))
    have hoth : ∀ᵐ x ∂volume.restrict (G.cell m),
        ∀ r ∈ (Finset.univ : Finset (Fin G.numCoarse)), r ≠ m →
          (S.localProj r (TauCeti.W1p.value (χ₁ : TauCeti.W1p volume P.Omega 2)) :
            Domain2D → ℝ) x = 0 := by
      rw [Filter.eventually_all_finset]
      intro r _
      refine Filter.eventually_imp_distrib_left.mpr fun hrm ↦ ?_
      filter_upwards [ae_restrict_mem (G.cell m).isOpen.measurableSet,
        ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
          (S.localProj_value_ae_eq_zero_outside_cell r
            (TauCeti.W1p.value (χ₁ : TauCeti.W1p volume P.Omega 2)))] with x hxm hx0
      exact hx0 (Set.disjoint_left.mp (G.hcell_disjoint hrm.symm) hxm)
    filter_upwards [hsum_ae, hoth] with x hxs hxo
    rw [hxs, Finset.sum_eq_single m]
    · intro r hr hrm; exact hxo r hr hrm
    · intro hm; exact absurd (Finset.mem_univ m) hm
  have heq_m : S.localSBilin m
      (S.globalProj (TauCeti.W1p.value (χ₁ : TauCeti.W1p volume P.Omega 2)))
      (S.globalProj (TauCeti.W1p.value (χ₁ : TauCeti.W1p volume P.Omega 2))) =
      S.localSBilin m
        (S.localProj m (TauCeti.W1p.value (χ₁ : TauCeti.W1p volume P.Omega 2)))
        (S.localProj m (TauCeti.W1p.value (χ₁ : TauCeti.W1p volume P.Omega 2))) := by
    rw [S.localSBilin_def, S.localSBilin_def]
    refine integral_congr_ae ?_
    filter_upwards [hproj_m] with x hx
    rw [hx]
  rw [heq_m]
  by_cases hm : m ∈ G.oversampleCells i (k - 1)
  · simp only [hm, ↓reduceIte]
    rw [hχ₁, S.localProj_cutoffMul_eq_zero_of_mem_inner hk_lt hη hm, S.localSBilin_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
      (Lp.coeFn_zero ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))] with x hx
    rw [hx, Pi.zero_apply, mul_zero]
  · simp only [hm, ↓reduceIte]

private theorem localSBilin_localProj_cutoffMul_le
    {i m : Fin G.numCoarse} {k : ℕ} (hk_lt : k - 1 < k) (η χ₁ : H10 P.Omega)
    (hχ₁ : χ₁ = G.cutoffMul i k (k - 1) hk_lt η) :
    S.localSBilin m
      (S.localProj m (TauCeti.W1p.value (χ₁ : TauCeti.W1p volume P.Omega 2)))
      (S.localProj m (TauCeti.W1p.value (χ₁ : TauCeti.W1p volume P.Omega 2))) ≤
    S.localSBilin m (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2))
      (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2)) := by
  refine (S.localSBilin_localProj_le_self m
    (TauCeti.W1p.value (χ₁ : TauCeti.W1p volume P.Omega 2))).trans ?_
  rw [S.localSBilin_def, S.localSBilin_def]
  refine integral_mono_ae (integrable_localSBilin (P := P) (G := G) m _ _)
    (integrable_localSBilin (P := P) (G := G) m _ _) ?_
  filter_upwards [ae_restrict_mem (G.cell m).isOpen.measurableSet,
    ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
      (G.value_cutoffMul_ae i k (k - 1) hk_lt η)] with x hxm hcut
  have hk := P.hkappa_bounds x (G.hcell_le m hxm)
  have hk_nonneg : 0 ≤ P.kappa x := le_trans P.kappa0_pos.le hk.1
  have hH_nonneg : 0 ≤ G.meshSize ^ (-2 : ℝ) := Real.rpow_nonneg G.hmeshSize.le _
  have hcb := G.hcutoff_bounds i k (k - 1) hk_lt x
  have hsq_le : G.cutoff i k (k - 1) hk_lt x ^ 2 ≤ 1 := by nlinarith [hcb.1, hcb.2]
  rw [hχ₁, hcut]
  calc
    G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
        (G.cutoff i k (k - 1) hk_lt x *
          TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2) x) *
        (G.cutoff i k (k - 1) hk_lt x *
          TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2) x) =
        (G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
          TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2) x ^ 2) *
          G.cutoff i k (k - 1) hk_lt x ^ 2 := by ring
    _ ≤ (G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
          TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2) x ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left hsq_le (by positivity)
    _ = G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
          TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2) x *
          TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2) x := by ring

private theorem step2_aux
    (i : Fin G.numCoarse) {k : ℕ} (hk_lt : k - 1 < k)
    {η : H10 P.Omega} (hη : η ∈ S.auxKernel) (χ₁ : H10 P.Omega)
    (hχ₁ : χ₁ = G.cutoffMul i k (k - 1) hk_lt η) :
    ∃ μ : H10 P.Omega,
      μ ∈ P.zeroTraceSubmodule (G.oversample i k) ∧
      -μ + χ₁ ∈ P.zeroTraceSubmodule (G.oversample i k) ∧
      -μ + χ₁ ∈ S.auxKernel ∧
      2 * P.energyNorm μ ^ 2 ≤
        2 * S.rightInverseConst * (1 + S.spectralGap⁻¹) * S.remEnergy i (k - 1) η := by
  choose μ hμ_proj hμ_energy hμ_zero using
    S.exists_rightInverse_globalProj (TauCeti.W1p.value (χ₁ : TauCeti.W1p volume P.Omega 2))
  have hμ_cell0 : ∀ m : Fin G.numCoarse, m ∉ G.oversampleCells i k →
      ∀ᵐ x ∂volume.restrict (G.cell m),
        TauCeti.W1p.value (μ : TauCeti.W1p volume P.Omega 2) x = 0 := by
    intro m hm
    have hz := S.localProj_cutoffMul_eq_zero_of_notMem_outer hk_lt η hm
    rw [← hχ₁] at hz
    exact hμ_zero m hz
  have hμ_over : μ ∈ P.zeroTraceSubmodule (G.oversample i k) := by
    rw [P.mem_zeroTraceSubmodule_iff]
    have hall : ∀ᵐ x ∂volume.restrict (P.Omega : Set Domain2D),
        ∀ m ∈ (Finset.univ \ G.oversampleCells i k : Finset (Fin G.numCoarse)),
          x ∈ (G.cell m : Set Domain2D) →
            TauCeti.W1p.value (μ : TauCeti.W1p volume P.Omega 2) x = 0 := by
      rw [Filter.eventually_all_finset]
      intro m hm
      have hm_not : m ∉ G.oversampleCells i k := (Finset.mem_sdiff.mp hm).2
      have hz := hμ_cell0 m hm_not
      rw [ae_restrict_iff' (G.cell m).isOpen.measurableSet] at hz
      exact ae_restrict_of_ae hz
    have hnot_null : ∀ᵐ x ∂volume.restrict (P.Omega : Set Domain2D),
        x ∉ (P.Omega : Set Domain2D) \ ⋃ r : Fin G.numCoarse, (G.cell r : Set Domain2D) := by
      rw [ae_restrict_iff' P.Omega.isOpen.measurableSet, ae_iff]
      simp only [Classical.not_imp, not_not]
      exact measure_mono_null (fun x hx ↦ hx.2) G.hcell_cover
    filter_upwards [ae_restrict_mem P.Omega.isOpen.measurableSet, hall, hnot_null] with
      x hxO hallx hnn hx_not_over
    by_cases hex : ∃ m : Fin G.numCoarse, x ∈ (G.cell m : Set Domain2D)
    · rcases hex with ⟨m, hxm⟩
      have hm_not : m ∉ G.oversampleCells i k :=
        fun hmk ↦ hx_not_over ((G.hoversample_union i k).2 m hmk hxm)
      exact hallx m (Finset.mem_sdiff.mpr ⟨Finset.mem_univ m, hm_not⟩) hxm
    · exact absurd ⟨hxO, fun h ↦ hex (Set.mem_iUnion.mp h)⟩ hnn
  have hχ₁_mem : χ₁ ∈ P.zeroTraceSubmodule (G.oversample i k) := by
    rw [hχ₁]
    exact G.cutoffMul_mem_zeroTraceSubmodule i k (k - 1) hk_lt η
  have hv_over : -μ + χ₁ ∈ P.zeroTraceSubmodule (G.oversample i k) :=
    add_mem (neg_mem hμ_over) hχ₁_mem
  have hv_ker : -μ + χ₁ ∈ S.auxKernel := by
    rw [S.mem_auxKernel_iff, value_h10_add_ds, value_h10_neg_ds,
      S.globalProj_add, globalProj_neg, hμ_proj, neg_add_cancel]
  have hite : ∀ m : Fin G.numCoarse,
      (if m ∈ G.oversampleCells i (k - 1) then (0 : ℝ)
       else S.localSBilin m
          (S.localProj m (TauCeti.W1p.value (χ₁ : TauCeti.W1p volume P.Omega 2)))
          (S.localProj m (TauCeti.W1p.value (χ₁ : TauCeti.W1p volume P.Omega 2)))) =
      if m ∉ G.oversampleCells i (k - 1) then
        S.localSBilin m
          (S.localProj m (TauCeti.W1p.value (χ₁ : TauCeti.W1p volume P.Omega 2)))
          (S.localProj m (TauCeti.W1p.value (χ₁ : TauCeti.W1p volume P.Omega 2)))
      else 0 := by
    intro m
    by_cases hm : m ∈ G.oversampleCells i (k - 1) <;> simp [hm]
  have hs_proj_le :
      S.sNorm (S.globalProj (TauCeti.W1p.value (χ₁ : TauCeti.W1p volume P.Omega 2))) ^ 2 ≤
      S.spectralGap⁻¹ * S.remEnergy i (k - 1) η := by
    rw [S.sNorm_sq, S.globalSBilin_def]
    have hsum_cells :
        (∑ m : Fin G.numCoarse,
          S.localSBilin m
            (S.globalProj (TauCeti.W1p.value (χ₁ : TauCeti.W1p volume P.Omega 2)))
            (S.globalProj (TauCeti.W1p.value (χ₁ : TauCeti.W1p volume P.Omega 2)))) =
        ∑ m ∈ Finset.univ \ G.oversampleCells i (k - 1),
          S.localSBilin m
            (S.localProj m (TauCeti.W1p.value (χ₁ : TauCeti.W1p volume P.Omega 2)))
            (S.localProj m (TauCeti.W1p.value (χ₁ : TauCeti.W1p volume P.Omega 2))) := by
      have hcongr1 :
          (∑ m : Fin G.numCoarse,
            S.localSBilin m
              (S.globalProj (TauCeti.W1p.value (χ₁ : TauCeti.W1p volume P.Omega 2)))
              (S.globalProj (TauCeti.W1p.value (χ₁ : TauCeti.W1p volume P.Omega 2)))) =
          ∑ m : Fin G.numCoarse,
            if m ∉ G.oversampleCells i (k - 1) then
              S.localSBilin m
                (S.localProj m (TauCeti.W1p.value (χ₁ : TauCeti.W1p volume P.Omega 2)))
                (S.localProj m (TauCeti.W1p.value (χ₁ : TauCeti.W1p volume P.Omega 2)))
            else 0 := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [S.localSBilin_globalProj_cell_eq hk_lt hη χ₁ hχ₁, hite]
      rw [hcongr1, sum_ite_not_mem]
    rw [hsum_cells]
    have hspec' := S.sum_sdiff_localSBilin_le_inv_spectralGap_mul_remEnergy i (k - 1) hη
    have hproj_le : ∀ m ∈ Finset.univ \ G.oversampleCells i (k - 1),
        S.localSBilin m
          (S.localProj m (TauCeti.W1p.value (χ₁ : TauCeti.W1p volume P.Omega 2)))
          (S.localProj m (TauCeti.W1p.value (χ₁ : TauCeti.W1p volume P.Omega 2))) ≤
        S.localSBilin m (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2))
          (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2)) :=
      fun m _ ↦ S.localSBilin_localProj_cutoffMul_le hk_lt η χ₁ hχ₁
    exact (Finset.sum_le_sum hproj_le).trans hspec'
  refine ⟨μ, hμ_over, hv_over, hv_ker, ?_⟩
  have hD_nonneg : 0 ≤ S.rightInverseConst := S.rightInverseConst_pos.le
  calc
    2 * P.energyNorm μ ^ 2 ≤
        2 * (S.rightInverseConst *
          S.sNorm (S.globalProj (TauCeti.W1p.value (χ₁ : TauCeti.W1p volume P.Omega 2))) ^ 2) :=
      mul_le_mul_of_nonneg_left hμ_energy zero_le_two
    _ ≤ 2 * (S.rightInverseConst * (S.spectralGap⁻¹ * S.remEnergy i (k - 1) η)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs_proj_le hD_nonneg) zero_le_two
    _ ≤ 2 * S.rightInverseConst * (1 + S.spectralGap⁻¹) * S.remEnergy i (k - 1) η := by
      have hrem := S.remEnergy_nonneg i (k - 1) η
      have h1 : S.spectralGap⁻¹ ≤ 1 + S.spectralGap⁻¹ := le_add_of_nonneg_left zero_le_one
      calc
        2 * (S.rightInverseConst * (S.spectralGap⁻¹ * S.remEnergy i (k - 1) η)) =
            2 * S.rightInverseConst * S.spectralGap⁻¹ * S.remEnergy i (k - 1) η := by ring
        _ ≤ 2 * S.rightInverseConst * (1 + S.spectralGap⁻¹) * S.remEnergy i (k - 1) η := by
            gcongr

/-- Step 2 of Lemma 4.3: bounded right inverse `μ` of `π(χ_i^{k, k-1} η)`
supported in `K_{i,k} \ K_{i,k-1}`. -/
theorem step2_rightInverse_exists
    (i : Fin G.numCoarse) {k : ℕ} (hk_lt : k - 1 < k)
    {η : H10 P.Omega} (hη : η ∈ S.auxKernel) :
    ∃ μ : H10 P.Omega,
      μ ∈ P.zeroTraceSubmodule (G.oversample i k) ∧
      -μ + G.cutoffMul i k (k - 1) hk_lt η ∈ P.zeroTraceSubmodule (G.oversample i k) ∧
      -μ + G.cutoffMul i k (k - 1) hk_lt η ∈ S.auxKernel ∧
      2 * P.energyNorm μ ^ 2 ≤
        2 * S.rightInverseConst * (1 + S.spectralGap⁻¹) * S.remEnergy i (k - 1) η :=
  S.step2_aux i hk_lt hη (G.cutoffMul i k (k - 1) hk_lt η) rfl

end LocalSpectralSystem

end Papers.arxiv_2203_16035
