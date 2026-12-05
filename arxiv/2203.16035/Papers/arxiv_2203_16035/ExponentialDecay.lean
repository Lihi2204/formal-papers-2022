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

public import Papers.arxiv_2203_16035.ExponentialDecayStep

/-!
# Exponential Decay of Multiscale Basis Functions (Lemma 4.3)

This module completes the formalization of Lemma 4.3 of Lina Zhao and
Eric Chung, "Constraint energy minimizing generalized multiscale finite element method for
convection diffusion equation" (`arXiv:2203.16035`), proving the Caccioppoli recursive decay
across oversampling layers and deriving the exponential decay bound
`‖ψ_j^{(i)} - ψ_{j,ms}^{(i)}‖_a² ≤ E(k) ‖φ_j^{(i)}‖_{s(K_i)}²` for `k ≥ 2`.

## Main declarations

* `Papers.arxiv_2203_16035.LocalSpectralSystem.energyNorm_globalMultiscaleBasis_sub_local_sq_le`:
  Lemma 4.3 proving
  `‖ψ_j^{(i)} - ψ_{j,ms}^{(i)}‖_a² ≤ E(k) ‖φ_j^{(i)}‖_{s(K_i)}²` for all `k ≥ 2`.

## Source correspondence

* `paper2.tex`:
  * Section 4, Lemma 4.3:
    `LocalSpectralSystem.energyNorm_globalMultiscaleBasis_sub_local_sq_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2203_16035

open MeasureTheory Set TopologicalSpace
open scoped Distributions Gradient InnerProductSpace Matrix

namespace LocalSpectralSystem

variable {P : ConvectionDiffusionPDE} {G : CoarseMeshHierarchy P} (S : LocalSpectralSystem P G)

private theorem coe_sub_two_smul_add (u a b : H10 P.Omega) :
    ((u - (2 : ℝ) • a + b : H10 P.Omega) : TauCeti.W1p volume P.Omega 2) =
      (u : TauCeti.W1p volume P.Omega 2) -
        (2 : ℝ) • (a : TauCeti.W1p volume P.Omega 2) +
        (b : TauCeti.W1p volume P.Omega 2) := rfl

private theorem w1p_value_sub_two_smul_add_ae (u a b : TauCeti.W1p volume P.Omega 2) :
    ∀ᵐ x ∂volume.restrict P.Omega,
      TauCeti.W1p.value (u - (2 : ℝ) • a + b) x =
        TauCeti.W1p.value u x - 2 * TauCeti.W1p.value a x + TauCeti.W1p.value b x := by
  have h1 := TauCeti.W1p.value_add_ae (u - (2 : ℝ) • a) b
  have h2 := TauCeti.W1p.value_sub_ae u ((2 : ℝ) • a)
  have h3 := TauCeti.W1p.value_smul_ae (2 : ℝ) a
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  rw [hx1, Pi.add_apply, hx2, Pi.sub_apply, hx3, Pi.smul_apply, smul_eq_mul]

private theorem w1p_gradient_sub_two_smul_add_ae (u a b : TauCeti.W1p volume P.Omega 2) :
    ∀ᵐ x ∂volume.restrict P.Omega,
      TauCeti.W1p.gradient (u - (2 : ℝ) • a + b) x =
        TauCeti.W1p.gradient u x - (2 : ℝ) • TauCeti.W1p.gradient a x +
          TauCeti.W1p.gradient b x := by
  have hsmul : TauCeti.W1p.gradient ((2 : ℝ) • a) = (2 : ℝ) • TauCeti.W1p.gradient a := by
    rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
  have htot : TauCeti.W1p.gradient (u - (2 : ℝ) • a + b) =
      TauCeti.W1p.gradient u - (2 : ℝ) • TauCeti.W1p.gradient a + TauCeti.W1p.gradient b := by
    rw [TauCeti.W1p.gradient_add, TauCeti.W1p.gradient_sub, hsmul]
  filter_upwards [Lp.coeFn_add (TauCeti.W1p.gradient u - (2 : ℝ) • TauCeti.W1p.gradient a)
      (TauCeti.W1p.gradient b),
    Lp.coeFn_sub (TauCeti.W1p.gradient u) ((2 : ℝ) • TauCeti.W1p.gradient a),
    Lp.coeFn_smul (2 : ℝ) (TauCeti.W1p.gradient a)] with x hadd hsub hsmulx
  rw [htot, hadd, Pi.add_apply, hsub, Pi.sub_apply, hsmulx, Pi.smul_apply]

private theorem value_h10_sub_exp (u v : H10 P.Omega) :
    TauCeti.W1p.value ((u - v : H10 P.Omega) : TauCeti.W1p volume P.Omega 2) =
      TauCeti.W1p.value (u : TauCeti.W1p volume P.Omega 2) -
        TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2) := by
  rw [Submodule.coe_sub]
  simpa only [← TauCeti.W1p.valueL_apply] using
    map_sub (TauCeti.W1p.valueL (mu := volume) (Omega := P.Omega) (p := 2))
      (u : TauCeti.W1p volume P.Omega 2) (v : TauCeti.W1p volume P.Omega 2)

private theorem lp_finset_sum_ae_exp {ι : Type*} (s : Finset ι)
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

private theorem localProj_mem_auxKernel_eq_zero {η : H10 P.Omega} (hη : η ∈ S.auxKernel)
    (m : Fin G.numCoarse) :
    S.localProj m (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2)) = 0 := by
  rw [S.localProj_def]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [S.localSBilin_eigenfun_eq_zero_of_mem_auxKernel hη m t, zero_div, zero_smul]

private theorem cutoff_twice_value_ae (i : Fin G.numCoarse) (r s : ℕ) (hr_lt : s < r)
    (η c₁ c₂ w_ξ : H10 P.Omega)
    (hc1 : c₁ = G.cutoffMul i r s hr_lt η)
    (hc2 : c₂ = G.cutoffMul i r s hr_lt c₁)
    (hw : w_ξ = η - (2 : ℝ) • c₁ + c₂) :
    ∀ᵐ x ∂volume.restrict P.Omega,
      TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2) x =
        (1 - G.cutoff i r s hr_lt x) ^ 2 *
          TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2) x := by
  have hlin := w1p_value_sub_two_smul_add_ae (P := P)
    (η : TauCeti.W1p volume P.Omega 2)
    (c₁ : TauCeti.W1p volume P.Omega 2)
    (c₂ : TauCeti.W1p volume P.Omega 2)
  have hvc1 := G.value_cutoffMul_ae i r s hr_lt η
  have hvc2 := G.value_cutoffMul_ae i r s hr_lt c₁
  filter_upwards [hlin, hvc1, hvc2] with x hx h1 h2
  rw [hw, coe_sub_two_smul_add, hx, hc2, h2, hc1, h1]
  ring

private theorem cutoff_twice_gradient_ae (i : Fin G.numCoarse) (r s : ℕ) (hr_lt : s < r)
    (η c₁ c₂ w_ξ : H10 P.Omega)
    (hc1 : c₁ = G.cutoffMul i r s hr_lt η)
    (hc2 : c₂ = G.cutoffMul i r s hr_lt c₁)
    (hw : w_ξ = η - (2 : ℝ) • c₁ + c₂) :
    ∀ᵐ x ∂volume.restrict P.Omega,
      TauCeti.W1p.gradient (w_ξ : TauCeti.W1p volume P.Omega 2) x =
        (1 - G.cutoff i r s hr_lt x) ^ 2 •
          TauCeti.W1p.gradient (η : TauCeti.W1p volume P.Omega 2) x -
        (2 * (1 - G.cutoff i r s hr_lt x) *
          TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2) x) •
          _root_.gradient (G.cutoff i r s hr_lt) x := by
  have hlin := w1p_gradient_sub_two_smul_add_ae (P := P)
    (η : TauCeti.W1p volume P.Omega 2)
    (c₁ : TauCeti.W1p volume P.Omega 2)
    (c₂ : TauCeti.W1p volume P.Omega 2)
  have hgc1 := G.gradient_cutoffMul_ae i r s hr_lt η
  have hgc2 := G.gradient_cutoffMul_ae i r s hr_lt c₁
  have hvc1 := G.value_cutoffMul_ae i r s hr_lt η
  filter_upwards [hlin, hgc1, hgc2, hvc1] with x hx hg1 hg2 hv1
  rw [hw, coe_sub_two_smul_add, hx, hc2, hg2, hc1, hv1, hg1]
  module

private theorem localProj_value_ae_eq_zero_outside_cell
    (r : Fin G.numCoarse) (u : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    ∀ᵐ x ∂volume.restrict P.Omega,
      x ∉ (G.cell r : Set Domain2D) → (S.localProj r u : Domain2D → ℝ) x = 0 := by
  rw [S.localProj_def]
  have hsum_ae := lp_finset_sum_ae_exp (P := P) (Finset.univ : Finset (Fin (S.numModes r)))
    (fun s ↦ (S.localSBilin r u (S.eigenfunL2 r s) /
      S.localSBilin r (S.eigenfunL2 r s) (S.eigenfunL2 r s)) • S.eigenfunL2 r s)
  have hall_s : ∀ᵐ x ∂volume.restrict P.Omega,
      ∀ s ∈ (Finset.univ : Finset (Fin (S.numModes r))),
        x ∉ (G.cell r : Set Domain2D) →
          (((S.localSBilin r u (S.eigenfunL2 r s) /
            S.localSBilin r (S.eigenfunL2 r s) (S.eigenfunL2 r s)) • S.eigenfunL2 r s :
            Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) : Domain2D → ℝ) x = 0 := by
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

private theorem localSBilin_globalProj_eq_localProj
    (m : Fin G.numCoarse) (u : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.localSBilin m (S.globalProj u) (S.globalProj u) =
      S.localSBilin m (S.localProj m u) (S.localProj m u) := by
  have hproj_m : ∀ᵐ x ∂volume.restrict (G.cell m),
      (S.globalProj u : Domain2D → ℝ) x = (S.localProj m u : Domain2D → ℝ) x := by
    rw [S.globalProj_def]
    have hsum_ae := ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
      (lp_finset_sum_ae_exp (P := P) (Finset.univ : Finset (Fin G.numCoarse))
        fun r ↦ S.localProj r u)
    have hoth : ∀ᵐ x ∂volume.restrict (G.cell m),
        ∀ r ∈ (Finset.univ : Finset (Fin G.numCoarse)), r ≠ m →
          (S.localProj r u : Domain2D → ℝ) x = 0 := by
      rw [Filter.eventually_all_finset]
      intro r _
      refine Filter.eventually_imp_distrib_left.mpr fun hrm ↦ ?_
      filter_upwards [ae_restrict_mem (G.cell m).isOpen.measurableSet,
        ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
          (localProj_value_ae_eq_zero_outside_cell S r u)] with x hxm hx0
      exact hx0 (Set.disjoint_left.mp (G.hcell_disjoint hrm.symm) hxm)
    filter_upwards [hsum_ae, hoth] with x hxs hxo
    rw [hxs, Finset.sum_eq_single m]
    · intro r hr hrm; exact hxo r hr hrm
    · intro hm; exact absurd (Finset.mem_univ m) hm
  rw [S.localSBilin_def, S.localSBilin_def]
  refine integral_congr_ae ?_
  filter_upwards [hproj_m] with x hx
  rw [hx]

private theorem localSBilin_comm' (m : Fin G.numCoarse)
    (u v : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.localSBilin m u v = S.localSBilin m v u :=
  S.localSBilin_comm m u v

private theorem localSBilin_add_right' (m : Fin G.numCoarse)
    (u v w : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.localSBilin m u (v + w) = S.localSBilin m u v + S.localSBilin m u w := by
  rw [S.localSBilin_comm, S.localSBilin_add_left, S.localSBilin_comm m v u,
    S.localSBilin_comm m w u]

private theorem localSBilin_smul_right' (m : Fin G.numCoarse) (c : ℝ)
    (u v : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.localSBilin m u (c • v) = c * S.localSBilin m u v := by
  rw [S.localSBilin_comm, S.localSBilin_smul_left, S.localSBilin_comm m v u]

private theorem localSBilin_zero_right' (m : Fin G.numCoarse)
    (u : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.localSBilin m u 0 = 0 := by
  rw [S.localSBilin_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
    (Lp.coeFn_zero ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))] with x hx
  rw [hx, Pi.zero_apply, mul_zero]

private theorem map_finset_sum_localSBilin {ι : Type*} (m : Fin G.numCoarse)
    (u : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))
    (s : Finset ι) (f : ι → Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.localSBilin m u (∑ x ∈ s, f x) = ∑ x ∈ s, S.localSBilin m u (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [localSBilin_zero_right']
  | @insert a t ha ih => rw [Finset.sum_insert ha, localSBilin_add_right', ih, Finset.sum_insert ha]

private theorem localSBilin_localProj_le_self' (m : Fin G.numCoarse)
    (u : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.localSBilin m (S.localProj m u) (S.localProj m u) ≤ S.localSBilin m u u := by
  have horth_ej : ∀ j : Fin (S.numModes m),
      S.localSBilin m (u - S.localProj m u) (S.eigenfunL2 m j) = 0 := by
    intro j
    rw [S.localSBilin_sub_left, sub_eq_zero, S.localSBilin_comm m (S.localProj m u) _,
      S.localProj_def, map_finset_sum_localSBilin, Finset.sum_eq_single j]
    · rw [localSBilin_smul_right']
      have hpos : 0 < S.localSBilin m (S.eigenfunL2 m j) (S.eigenfunL2 m j) := by
        rw [S.localSBilin_eigenfunL2_eigenfunL2]
        simpa only [sq, mul_assoc] using S.heigenfun_norm_pos m j
      rw [div_mul_cancel₀ _ hpos.ne']
    · intro t _ htj
      rw [localSBilin_smul_right']
      have horth : S.localSBilin m (S.eigenfunL2 m j) (S.eigenfunL2 m t) = 0 := by
        rw [S.localSBilin_eigenfunL2_eigenfunL2]
        simpa only [mul_assoc] using S.heigenfun_orth m htj.symm
      rw [horth, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ j) hm
  have horth_proj : S.localSBilin m (u - S.localProj m u) (S.localProj m u) = 0 := by
    conv_lhs => rhs; rw [S.localProj_def]
    rw [map_finset_sum_localSBilin]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [localSBilin_smul_right', horth_ej t, mul_zero]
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

private theorem localSBilin_zero_self (m : Fin G.numCoarse) :
    S.localSBilin m 0 0 = 0 := by
  rw [S.localSBilin_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
    (Lp.coeFn_zero ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))] with x hx
  rw [hx, Pi.zero_apply, mul_zero]

private theorem sum_univ_ite_mem_eq {N : ℕ} (s : Finset (Fin N)) (f : Fin N → ℝ) :
    (∑ m : Fin N, if m ∈ s then f m else 0) = ∑ m ∈ s, f m := by
  rw [← Finset.sum_filter]
  congr 1
  ext m
  simp

private theorem sum_coarse_split {N : ℕ} (I₀ I₁ : Finset (Fin N)) (hsub : I₀ ⊆ I₁)
    (f : Fin N → ℝ) :
    (∑ m : Fin N, f m) =
      (∑ m ∈ Finset.univ \ I₁, f m) + (∑ m ∈ I₁ \ I₀, f m) + ∑ m ∈ I₀, f m := by
  have hunion1 : (Finset.univ \ I₁) ∪ (I₁ \ I₀) = Finset.univ \ I₀ := by
    ext m
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro (hm | ⟨_, hm⟩)
      · exact fun h ↦ hm (hsub h)
      · exact hm
    · intro hm
      by_cases hmr : m ∈ I₁
      · exact Or.inr ⟨hmr, hm⟩
      · exact Or.inl hmr
  have hunion2 : (Finset.univ \ I₀) ∪ I₀ = Finset.univ :=
    Finset.sdiff_union_of_subset (Finset.subset_univ _)
  have hdisj1 : Disjoint (Finset.univ \ I₁) (I₁ \ I₀) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    exact (Finset.mem_sdiff.mp hm1).2 (Finset.mem_sdiff.mp hm2).1
  have hdisj2 : Disjoint (Finset.univ \ I₀) I₀ := Finset.sdiff_disjoint
  have h1 : (∑ m : Fin N, f m) = ∑ m ∈ (Finset.univ \ I₀) ∪ I₀, f m :=
    congrArg (fun s ↦ ∑ m ∈ s, f m) hunion2.symm
  have h2 : (∑ m ∈ Finset.univ \ I₀, f m) = ∑ m ∈ (Finset.univ \ I₁) ∪ (I₁ \ I₀), f m :=
    congrArg (fun s ↦ ∑ m ∈ s, f m) hunion1.symm
  exact h1.trans ((Finset.sum_union hdisj2).trans
    (congrArg (· + ∑ m ∈ I₀, f m) (h2.trans (Finset.sum_union hdisj1))))

private theorem step4_diffBilin_eq_sum_ann
    (i : Fin G.numCoarse) {r : ℕ} (η w_ξ γ : H10 P.Omega)
    (hγ_zero : ∀ m : Fin G.numCoarse,
      S.localProj m (TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2)) = 0 →
        ∀ᵐ x ∂volume.restrict (G.cell m),
          TauCeti.W1p.value (γ : TauCeti.W1p volume P.Omega 2) x = 0)
    (hw_proj_inner : ∀ m ∈ G.oversampleCells i (r - 1),
      S.localProj m (TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2)) = 0)
    (hw_proj_outer : ∀ m ∉ G.oversampleCells i r,
      S.localProj m (TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2)) = 0) :
    P.diffBilin η γ =
      ∑ m ∈ G.oversampleCells i r \ G.oversampleCells i (r - 1),
        S.localABilin m (η : TauCeti.W1p volume P.Omega 2)
          (γ : TauCeti.W1p volume P.Omega 2) := by
  have hzero_out : ∀ m : Fin G.numCoarse,
      m ∉ G.oversampleCells i r \ G.oversampleCells i (r - 1) →
        S.localProj m (TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2)) = 0 := by
    intro m hm
    by_cases hmr : m ∈ G.oversampleCells i r
    · exact hw_proj_inner m (by
        by_contra hnot
        exact hm (Finset.mem_sdiff.mpr ⟨hmr, hnot⟩))
    · exact hw_proj_outer m hmr
  have hif : (∑ m : Fin G.numCoarse,
      S.localABilin m (η : TauCeti.W1p volume P.Omega 2) (γ : TauCeti.W1p volume P.Omega 2)) =
      ∑ m : Fin G.numCoarse,
        if m ∈ G.oversampleCells i r \ G.oversampleCells i (r - 1) then
          S.localABilin m (η : TauCeti.W1p volume P.Omega 2) (γ : TauCeti.W1p volume P.Omega 2)
        else 0 := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs with hma
    · rfl
    · have hg0 := TauCeti.W1p.gradient_ae_eq_zero_of_value_ae_eq_zero (G.hcell_le m)
        (hγ_zero m (hzero_out m hma))
      rw [S.localABilin_def]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hg0] with x hx
      simp [hx]
  exact (S.diffBilin_eq_sum_localABilin η γ).trans
    (hif.trans (sum_univ_ite_mem_eq (G.oversampleCells i r \ G.oversampleCells i (r - 1)) _))

private theorem step4_sNorm_globalProj_sq_le_ann
    (i : Fin G.numCoarse) {r : ℕ} (η w_ξ : H10 P.Omega) (hη : η ∈ S.auxKernel)
    (hw_proj_inner : ∀ m ∈ G.oversampleCells i (r - 1),
      S.localProj m (TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2)) = 0)
    (hw_proj_outer : ∀ m ∉ G.oversampleCells i r,
      S.localProj m (TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2)) = 0)
    (hw_le_η : ∀ m : Fin G.numCoarse,
      S.localSBilin m (TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2))
          (TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2)) ≤
        S.localSBilin m (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2))
          (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2))) :
    S.sNorm (S.globalProj (TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2))) ^ 2 ≤
      S.spectralGap⁻¹ * S.annEnergy i r η := by
  have hzero_out : ∀ m : Fin G.numCoarse,
      m ∉ G.oversampleCells i r \ G.oversampleCells i (r - 1) →
        S.localProj m (TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2)) = 0 := by
    intro m hm
    by_cases hmr : m ∈ G.oversampleCells i r
    · exact hw_proj_inner m (by
        by_contra hnot
        exact hm (Finset.mem_sdiff.mpr ⟨hmr, hnot⟩))
    · exact hw_proj_outer m hmr
  have hcell_s : ∀ m : Fin G.numCoarse,
      S.localSBilin m
          (S.globalProj (TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2)))
          (S.globalProj (TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2))) =
      if m ∈ G.oversampleCells i r \ G.oversampleCells i (r - 1) then
        S.localSBilin m
          (S.localProj m (TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2)))
          (S.localProj m (TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2)))
      else 0 := by
    intro m
    rw [localSBilin_globalProj_eq_localProj]
    split_ifs with hma
    · rfl
    · rw [hzero_out m hma, localSBilin_zero_self]
  have hif_s : S.sNorm
        (S.globalProj (TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2))) ^ 2 =
      ∑ m ∈ G.oversampleCells i r \ G.oversampleCells i (r - 1),
        S.localSBilin m
          (S.localProj m (TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2)))
          (S.localProj m (TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2))) := by
    have h1 :=
      (S.sNorm_sq (S.globalProj (TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2)))).trans
        (S.globalSBilin_def _ _)
    have h2 : (∑ m : Fin G.numCoarse,
        S.localSBilin m
          (S.globalProj (TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2)))
          (S.globalProj (TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2)))) =
        ∑ m : Fin G.numCoarse,
          if m ∈ G.oversampleCells i r \ G.oversampleCells i (r - 1) then
            S.localSBilin m
              (S.localProj m (TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2)))
              (S.localProj m (TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2)))
          else 0 :=
      Finset.sum_congr rfl fun m _ ↦ hcell_s m
    exact h1.trans (h2.trans
      (sum_univ_ite_mem_eq (G.oversampleCells i r \ G.oversampleCells i (r - 1)) _))
  have hproj_le_η : ∀ m ∈ G.oversampleCells i r \ G.oversampleCells i (r - 1),
      S.localSBilin m
          (S.localProj m (TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2)))
          (S.localProj m (TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2))) ≤
      S.localSBilin m (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2))
        (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2)) :=
    fun m _ ↦ (localSBilin_localProj_le_self' S m _).trans (hw_le_η m)
  have hspec := S.sum_cell_sNorm_sq_le_inv_spectralGap hη
    (G.oversampleCells i r \ G.oversampleCells i (r - 1))
  have hspec_eq :
      (S.spectralGap⁻¹ * ∑ m ∈ G.oversampleCells i r \ G.oversampleCells i (r - 1),
        P.localEnergyNorm (G.cell m) η ^ 2) =
      S.spectralGap⁻¹ * S.annEnergy i r η := by
    refine congrArg (S.spectralGap⁻¹ * ·)
      ((Finset.sum_congr rfl fun m _ ↦ (S.localABilin_eq_localEnergyNorm_sq m η).symm).trans
        (S.annEnergy_def i r η).symm)
  exact hif_s.le.trans ((Finset.sum_le_sum hproj_le_η).trans (hspec.trans_eq hspec_eq))

private theorem step4_sum_ann_localABilin_le
    (i : Fin G.numCoarse) (r : ℕ) (η γ : H10 P.Omega) :
    (∑ m ∈ G.oversampleCells i r \ G.oversampleCells i (r - 1),
      S.localABilin m (η : TauCeti.W1p volume P.Omega 2) (γ : TauCeti.W1p volume P.Omega 2)) ≤
      Real.sqrt (S.annEnergy i r η) * P.energyNorm γ := by
  have h1 : (∑ m ∈ G.oversampleCells i r \ G.oversampleCells i (r - 1),
      S.localABilin m (η : TauCeti.W1p volume P.Omega 2) (γ : TauCeti.W1p volume P.Omega 2)) ≤
      ∑ m ∈ G.oversampleCells i r \ G.oversampleCells i (r - 1),
        Real.sqrt (S.localABilin m (η : TauCeti.W1p volume P.Omega 2)
          (η : TauCeti.W1p volume P.Omega 2)) *
        Real.sqrt (S.localABilin m (γ : TauCeti.W1p volume P.Omega 2)
          (γ : TauCeti.W1p volume P.Omega 2)) :=
    Finset.sum_le_sum fun m _ ↦
      (le_abs_self _).trans (abs_localABilin_le_sqrt_mul_sqrt S m η γ)
  have hcs_fin := Finset.sum_mul_sq_le_sq_mul_sq
    (G.oversampleCells i r \ G.oversampleCells i (r - 1))
    (fun m ↦ Real.sqrt (S.localABilin m (η : TauCeti.W1p volume P.Omega 2)
      (η : TauCeti.W1p volume P.Omega 2)))
    (fun m ↦ Real.sqrt (S.localABilin m (γ : TauCeti.W1p volume P.Omega 2)
      (γ : TauCeti.W1p volume P.Omega 2)))
  have hsq_η : (∑ m ∈ G.oversampleCells i r \ G.oversampleCells i (r - 1),
      Real.sqrt (S.localABilin m (η : TauCeti.W1p volume P.Omega 2)
        (η : TauCeti.W1p volume P.Omega 2)) ^ 2) = S.annEnergy i r η :=
    (Finset.sum_congr rfl fun m _ ↦ Real.sq_sqrt (S.localABilin_self_nonneg m η)).trans
      (S.annEnergy_def i r η).symm
  have hsq_γ : (∑ m ∈ G.oversampleCells i r \ G.oversampleCells i (r - 1),
      Real.sqrt (S.localABilin m (γ : TauCeti.W1p volume P.Omega 2)
        (γ : TauCeti.W1p volume P.Omega 2)) ^ 2) ≤ P.energyNorm γ ^ 2 := by
    have ha :
        (∑ m ∈ G.oversampleCells i r \ G.oversampleCells i (r - 1),
          Real.sqrt (S.localABilin m (γ : TauCeti.W1p volume P.Omega 2)
            (γ : TauCeti.W1p volume P.Omega 2)) ^ 2) =
        ∑ m ∈ G.oversampleCells i r \ G.oversampleCells i (r - 1),
          S.localABilin m (γ : TauCeti.W1p volume P.Omega 2)
            (γ : TauCeti.W1p volume P.Omega 2) :=
      Finset.sum_congr rfl fun m _ ↦ Real.sq_sqrt (S.localABilin_self_nonneg m γ)
    have hb : (∑ m ∈ G.oversampleCells i r \ G.oversampleCells i (r - 1),
        S.localABilin m (γ : TauCeti.W1p volume P.Omega 2) (γ : TauCeti.W1p volume P.Omega 2)) ≤
        ∑ m : Fin G.numCoarse,
          S.localABilin m (γ : TauCeti.W1p volume P.Omega 2) (γ : TauCeti.W1p volume P.Omega 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun m _ _ ↦ S.localABilin_self_nonneg m γ
    have hc : (∑ m : Fin G.numCoarse,
        S.localABilin m (γ : TauCeti.W1p volume P.Omega 2) (γ : TauCeti.W1p volume P.Omega 2)) =
        P.energyNorm γ ^ 2 :=
      (S.diffBilin_eq_sum_localABilin γ γ).symm.trans (P.energyNorm_sq γ).symm
    exact ha.le.trans (hb.trans_eq hc)
  have hsq2 : (∑ m ∈ G.oversampleCells i r \ G.oversampleCells i (r - 1),
      Real.sqrt (S.localABilin m (η : TauCeti.W1p volume P.Omega 2)
        (η : TauCeti.W1p volume P.Omega 2)) *
      Real.sqrt (S.localABilin m (γ : TauCeti.W1p volume P.Omega 2)
        (γ : TauCeti.W1p volume P.Omega 2))) ^ 2 ≤
      (Real.sqrt (S.annEnergy i r η) * P.energyNorm γ) ^ 2 := by
    have h1' := hcs_fin.trans_eq (congrArg (· * _) hsq_η)
    have h2' := h1'.trans (mul_le_mul_of_nonneg_left hsq_γ (S.annEnergy_nonneg i r η))
    exact h2'.trans_eq (by rw [mul_pow, Real.sq_sqrt (S.annEnergy_nonneg i r η)])
  have hprod_le : (∑ m ∈ G.oversampleCells i r \ G.oversampleCells i (r - 1),
      Real.sqrt (S.localABilin m (η : TauCeti.W1p volume P.Omega 2)
        (η : TauCeti.W1p volume P.Omega 2)) *
      Real.sqrt (S.localABilin m (γ : TauCeti.W1p volume P.Omega 2)
        (γ : TauCeti.W1p volume P.Omega 2))) ≤
      Real.sqrt (S.annEnergy i r η) * P.energyNorm γ := by
    rw [← Real.sqrt_sq (Finset.sum_nonneg fun m _ ↦
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
      ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (P.energyNorm_nonneg γ))]
    exact Real.sqrt_le_sqrt hsq2
  exact h1.trans hprod_le

private theorem step4_diffBilin_ann_bound
    (i : Fin G.numCoarse) {r : ℕ}
    (η w_ξ γ : H10 P.Omega) (hη : η ∈ S.auxKernel)
    (hγ_energy : P.energyNorm γ ^ 2 ≤
      S.rightInverseConst *
        S.sNorm (S.globalProj (TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2))) ^ 2)
    (hγ_zero : ∀ m : Fin G.numCoarse,
      S.localProj m (TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2)) = 0 →
        ∀ᵐ x ∂volume.restrict (G.cell m),
          TauCeti.W1p.value (γ : TauCeti.W1p volume P.Omega 2) x = 0)
    (hw_proj_inner : ∀ m ∈ G.oversampleCells i (r - 1),
      S.localProj m (TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2)) = 0)
    (hw_proj_outer : ∀ m ∉ G.oversampleCells i r,
      S.localProj m (TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2)) = 0)
    (hw_le_η : ∀ m : Fin G.numCoarse,
      S.localSBilin m (TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2))
          (TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2)) ≤
        S.localSBilin m (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2))
          (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2))) :
    P.diffBilin η γ ≤
      (Real.sqrt S.rightInverseConst / Real.sqrt S.spectralGap) * S.annEnergy i r η := by
  have hsum_γ := step4_diffBilin_eq_sum_ann S i η w_ξ γ hγ_zero hw_proj_inner hw_proj_outer
  have hγ_s_le :=
    step4_sNorm_globalProj_sq_le_ann S i η w_ξ hη hw_proj_inner hw_proj_outer hw_le_η
  have hγ_norm : P.energyNorm γ ≤
      (Real.sqrt S.rightInverseConst / Real.sqrt S.spectralGap) *
        Real.sqrt (S.annEnergy i r η) := by
    have hsq : P.energyNorm γ ^ 2 ≤
        ((Real.sqrt S.rightInverseConst / Real.sqrt S.spectralGap) *
          Real.sqrt (S.annEnergy i r η)) ^ 2 := by
      have hD_nonneg : 0 ≤ S.rightInverseConst := S.rightInverseConst_pos.le
      have hL_nonneg : 0 ≤ S.spectralGap := S.hspectralGap_pos.le
      have ha_nonneg : 0 ≤ S.annEnergy i r η := S.annEnergy_nonneg i r η
      rw [mul_pow, div_pow, Real.sq_sqrt hD_nonneg, Real.sq_sqrt hL_nonneg,
        Real.sq_sqrt ha_nonneg, ← inv_mul_eq_div]
      exact hγ_energy.trans ((mul_le_mul_of_nonneg_left hγ_s_le hD_nonneg).trans_eq (by ring))
    rw [← Real.sqrt_sq (P.energyNorm_nonneg γ),
      ← Real.sqrt_sq (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _))]
    exact Real.sqrt_le_sqrt hsq
  have hsum_γ_le := step4_sum_ann_localABilin_le S i r η γ
  rw [hsum_γ]
  calc
    (∑ m ∈ G.oversampleCells i r \ G.oversampleCells i (r - 1),
        S.localABilin m (η : TauCeti.W1p volume P.Omega 2)
          (γ : TauCeti.W1p volume P.Omega 2)) ≤
        Real.sqrt (S.annEnergy i r η) * P.energyNorm γ := hsum_γ_le
    _ ≤ Real.sqrt (S.annEnergy i r η) *
          ((Real.sqrt S.rightInverseConst / Real.sqrt S.spectralGap) *
            Real.sqrt (S.annEnergy i r η)) :=
        mul_le_mul_of_nonneg_left hγ_norm (Real.sqrt_nonneg _)
    _ = (Real.sqrt S.rightInverseConst / Real.sqrt S.spectralGap) *
          (Real.sqrt (S.annEnergy i r η) * Real.sqrt (S.annEnergy i r η)) := by ring
    _ = (Real.sqrt S.rightInverseConst / Real.sqrt S.spectralGap) * S.annEnergy i r η := by
        rw [Real.mul_self_sqrt (S.annEnergy_nonneg i r η)]

private theorem cell_kappa_dot_grad_integrable (m : Fin G.numCoarse) (u v : H10 P.Omega) :
    Integrable (fun x ↦ P.kappa x *
      (TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x ⬝ᵥ
        TauCeti.W1p.gradient (v : TauCeti.W1p volume P.Omega 2) x))
      (volume.restrict (G.cell m)) := by
  have hsub := Measure.restrict_mono_set volume (G.hcell_le m :
    (G.cell m : Set Domain2D) ⊆ (P.Omega : Set Domain2D))
  have h1 := (TauCeti.PDE.integrable_energyIntegrand_jetField P.memLp_diffIntegrand
    (u : TauCeti.W1p volume P.Omega 2) (v : TauCeti.W1p volume P.Omega 2)).mono_measure hsub
  refine h1.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.jetField_apply,
    ConvectionDiffusionPDE.diffMatrix_apply, TauCeti.PDE.matrixBilinearForm_apply,
    TauCeti.PDE.driftForm_apply, TauCeti.PDE.massForm_apply, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
    inner_zero_left, zero_mul, add_zero]
  ring

private theorem dotProduct_self_eq_norm_sq' (v : Domain2D) : v ⬝ᵥ v = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  rfl

private theorem cell_kappa_norm_grad_sq_integrable (m : Fin G.numCoarse) (u : H10 P.Omega) :
    Integrable (fun x ↦ P.kappa x *
      ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x‖ ^ 2)
      (volume.restrict (G.cell m)) := by
  refine (cell_kappa_dot_grad_integrable m u u).congr
    (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [dotProduct_self_eq_norm_sq']

private lemma step4_pointwise_integrand_eq
    {κ_x H C_g β₀ b_x v_η g_η : ℝ} (hκ : 0 ≤ κ_x) :
    κ_x * (H⁻¹ * C_g * β₀⁻¹ * b_x) * (‖v_η‖ * g_η) =
      (Real.sqrt κ_x * (H⁻¹ * C_g * β₀⁻¹ * b_x * |v_η|)) * (Real.sqrt κ_x * g_η) := by
  have hk : Real.sqrt κ_x * Real.sqrt κ_x = κ_x := Real.mul_self_sqrt hκ
  rw [Real.norm_eq_abs]
  calc
    κ_x * (H⁻¹ * C_g * β₀⁻¹ * b_x) * (|v_η| * g_η) =
        (Real.sqrt κ_x * Real.sqrt κ_x) * (H⁻¹ * C_g * β₀⁻¹ * b_x) * (|v_η| * g_η) := by
      rw [hk]
    _ = (Real.sqrt κ_x * (H⁻¹ * C_g * β₀⁻¹ * b_x * |v_η|)) * (Real.sqrt κ_x * g_η) := by ring

private lemma step4_pointwise_neg_integrand_le
    {g_η g_w g_χ : Domain2D} {κ_x χ_x v_η C_g β₀ b_x H : ℝ}
    (hgx : g_w = (1 - χ_x) ^ 2 • g_η - (2 * (1 - χ_x) * v_η) • g_χ)
    (hκ : 0 ≤ κ_x) (hχ0 : 0 ≤ χ_x) (hχ1 : χ_x ≤ 1)
    (hcg : ‖g_χ‖ ≤ C_g * H⁻¹) (hH : 0 ≤ H) (hC : 0 ≤ C_g) (hβ0 : 0 < β₀) (hb : β₀ ≤ b_x) :
    -(κ_x * (g_η ⬝ᵥ g_w)) ≤
      2 * ((Real.sqrt κ_x * (H⁻¹ * C_g * β₀⁻¹ * b_x * |v_η|)) *
        (Real.sqrt κ_x * ‖g_η‖)) := by
  have h1m0 : 0 ≤ 1 - χ_x := sub_nonneg.mpr hχ1
  have h1m1 : 1 - χ_x ≤ 1 := sub_le_self 1 hχ0
  have hbeta1 : 1 ≤ β₀⁻¹ * b_x := by
    rw [← div_eq_inv_mul, one_le_div hβ0]
    exact hb
  have hdot_exp : g_η ⬝ᵥ g_w =
      (1 - χ_x) ^ 2 * ‖g_η‖ ^ 2 - (2 * (1 - χ_x) * v_η) * (g_η ⬝ᵥ g_χ) := by
    rw [hgx, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_smul, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_self_eq_norm_sq']
  have hcs_pt : |g_η ⬝ᵥ g_χ| ≤ ‖g_η‖ * ‖g_χ‖ := by
    have h := abs_real_inner_le_norm g_η g_χ
    simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct,
      Fin.sum_univ_two, mul_comm] using h
  have hcross : (2 * (1 - χ_x) * v_η) * (g_η ⬝ᵥ g_χ) ≤
      2 * (H⁻¹ * C_g * β₀⁻¹ * b_x * |v_η| * ‖g_η‖) := by
    have h1 : (2 * (1 - χ_x) * v_η) * (g_η ⬝ᵥ g_χ) ≤
        |(2 * (1 - χ_x) * v_η) * (g_η ⬝ᵥ g_χ)| := le_abs_self _
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg h1m0] at h1
    have h2 : 2 * (1 - χ_x) * |v_η| * |g_η ⬝ᵥ g_χ| ≤
        2 * 1 * |v_η| * (‖g_η‖ * (C_g * H⁻¹)) := by
      gcongr
      exact hcs_pt.trans (mul_le_mul_of_nonneg_left hcg (norm_nonneg _))
    have hHinv : 0 ≤ H⁻¹ := inv_nonneg.mpr hH
    have hnonneg : 0 ≤ 2 * (H⁻¹ * C_g * |v_η| * ‖g_η‖) := by positivity
    have h3 : 2 * 1 * |v_η| * (‖g_η‖ * (C_g * H⁻¹)) ≤
        (2 * (H⁻¹ * C_g * |v_η| * ‖g_η‖)) * (β₀⁻¹ * b_x) := by
      calc
        _ = (2 * (H⁻¹ * C_g * |v_η| * ‖g_η‖)) * 1 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hbeta1 hnonneg
    calc
      _ ≤ _ := h1
      _ ≤ _ := h2
      _ ≤ _ := h3
      _ = _ := by ring
  have hsq_nonneg : 0 ≤ (1 - χ_x) ^ 2 * ‖g_η‖ ^ 2 := by positivity
  have hk : Real.sqrt κ_x * Real.sqrt κ_x = κ_x := Real.mul_self_sqrt hκ
  rw [hdot_exp]
  calc
    -(κ_x * ((1 - χ_x) ^ 2 * ‖g_η‖ ^ 2 - (2 * (1 - χ_x) * v_η) * (g_η ⬝ᵥ g_χ))) ≤
        κ_x * (2 * (H⁻¹ * C_g * β₀⁻¹ * b_x * |v_η| * ‖g_η‖)) := by
      nlinarith [mul_nonneg hκ hsq_nonneg]
    _ = 2 * ((Real.sqrt κ_x * (H⁻¹ * C_g * β₀⁻¹ * b_x * |v_η|)) *
          (Real.sqrt κ_x * ‖g_η‖)) := by
      calc
        κ_x * (2 * (H⁻¹ * C_g * β₀⁻¹ * b_x * |v_η| * ‖g_η‖)) =
            (Real.sqrt κ_x * Real.sqrt κ_x) *
              (2 * (H⁻¹ * C_g * β₀⁻¹ * b_x * |v_η| * ‖g_η‖)) := by rw [hk]
        _ = _ := by ring

private lemma step4_ann_neg_cell_alg
    {negAB intAB intA2 intB2 c_g β₀ s_m a_m Λ : ℝ}
    (hneg : negAB ≤ 2 * intAB)
    (hcs : intAB ^ 2 ≤ intA2 * intB2)
    (hA2 : intA2 = (c_g * β₀⁻¹) ^ 2 * s_m)
    (hB2 : intB2 = a_m)
    (hspec : s_m ≤ Λ⁻¹ * a_m)
    (hintAB : 0 ≤ intAB)
    (hc_g : 0 ≤ c_g) (hβ0 : 0 ≤ β₀) (ha_m : 0 ≤ a_m) (hΛ : 0 < Λ) :
    negAB ≤ (2 * c_g * β₀⁻¹ / Real.sqrt Λ) * a_m := by
  have hsq : (2 * intAB) ^ 2 ≤ ((2 * c_g * β₀⁻¹ / Real.sqrt Λ) * a_m) ^ 2 := by
    have hc_nonneg : 0 ≤ (c_g * β₀⁻¹) ^ 2 := sq_nonneg _
    rw [hA2, hB2] at hcs
    calc
      (2 * intAB) ^ 2 = 4 * intAB ^ 2 := by ring
      _ ≤ 4 * (((c_g * β₀⁻¹) ^ 2 * s_m) * a_m) := mul_le_mul_of_nonneg_left hcs zero_le_four
      _ ≤ 4 * (((c_g * β₀⁻¹) ^ 2 * (Λ⁻¹ * a_m)) * a_m) := by gcongr
      _ = ((2 * c_g * β₀⁻¹ / Real.sqrt Λ) * a_m) ^ 2 := by
          rw [div_eq_mul_inv]
          simp only [mul_pow, inv_pow, Real.sq_sqrt hΛ.le]
          ring
  have hrhs_nonneg : 0 ≤ (2 * c_g * β₀⁻¹ / Real.sqrt Λ) * a_m := by positivity
  have h2int_le : 2 * intAB ≤ (2 * c_g * β₀⁻¹ / Real.sqrt Λ) * a_m := by
    rw [← Real.sqrt_sq (mul_nonneg zero_le_two hintAB), ← Real.sqrt_sq hrhs_nonneg]
    exact Real.sqrt_le_sqrt hsq
  exact hneg.trans h2int_le

private def annCellA (P : ConvectionDiffusionPDE) (G : CoarseMeshHierarchy P)
    (η : H10 P.Omega) (x : Domain2D) : ℝ :=
  Real.sqrt (P.kappa x) *
    (G.meshSize⁻¹ * G.cutoffGradConst * P.beta0⁻¹ * ‖P.beta x‖ *
      |TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2) x|)

private def annCellB (P : ConvectionDiffusionPDE) (η : H10 P.Omega) (x : Domain2D) : ℝ :=
  Real.sqrt (P.kappa x) * ‖TauCeti.W1p.gradient (η : TauCeti.W1p volume P.Omega 2) x‖

private theorem step4_ann_neg_cell_bound
    (i m : Fin G.numCoarse) {r : ℕ} (hr_lt : r - 1 < r)
    {η w_ξ : H10 P.Omega} (hη : η ∈ S.auxKernel)
    (hw_grad_ae : ∀ᵐ x ∂volume.restrict P.Omega,
      TauCeti.W1p.gradient (w_ξ : TauCeti.W1p volume P.Omega 2) x =
        (1 - G.cutoff i r (r - 1) hr_lt x) ^ 2 •
          TauCeti.W1p.gradient (η : TauCeti.W1p volume P.Omega 2) x -
        (2 * (1 - G.cutoff i r (r - 1) hr_lt x) *
          TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2) x) •
          _root_.gradient (G.cutoff i r (r - 1) hr_lt) x) :
    -S.localABilin m (η : TauCeti.W1p volume P.Omega 2)
      (w_ξ : TauCeti.W1p volume P.Omega 2) ≤
      (2 * G.cutoffGradConst * P.beta0⁻¹ / Real.sqrt S.spectralGap) *
        S.localABilin m (η : TauCeti.W1p volume P.Omega 2)
          (η : TauCeti.W1p volume P.Omega 2) := by
  have hsub := Measure.restrict_mono_set volume (G.hcell_le m :
    (G.cell m : Set Domain2D) ⊆ (P.Omega : Set Domain2D))
  have hA_sq_ae : (fun x ↦ annCellA P G η x ^ 2) =ᵐ[volume.restrict (G.cell m)]
      fun x ↦ (G.cutoffGradConst * P.beta0⁻¹) ^ 2 *
        (G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
          TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2) x *
          TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2) x) := by
    filter_upwards [ae_restrict_mem (G.cell m).isOpen.measurableSet] with x hxm
    have hk := le_trans P.kappa0_pos.le (P.hkappa_bounds x (G.hcell_le m hxm)).1
    have hH : G.meshSize⁻¹ ^ 2 = G.meshSize ^ (-2 : ℝ) := by
      rw [Real.rpow_neg G.hmeshSize.le, Real.rpow_two, inv_pow]
    dsimp only [annCellA]
    simp only [mul_pow, Real.sq_sqrt hk, sq_abs]
    rw [hH]
    ring
  have hA_sq : (∫ x in G.cell m, annCellA P G η x ^ 2) =
      (G.cutoffGradConst * P.beta0⁻¹) ^ 2 *
        S.localSBilin m (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2))
          (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2)) := by
    rw [integral_congr_ae hA_sq_ae, integral_const_mul, S.localSBilin_def]
  have hB_sq_ae : (fun x ↦ annCellB P η x ^ 2) =ᵐ[volume.restrict (G.cell m)]
      fun x ↦ P.kappa x * ‖TauCeti.W1p.gradient (η : TauCeti.W1p volume P.Omega 2) x‖ ^ 2 := by
    filter_upwards [ae_restrict_mem (G.cell m).isOpen.measurableSet] with x hxm
    have hk := le_trans P.kappa0_pos.le (P.hkappa_bounds x (G.hcell_le m hxm)).1
    dsimp only [annCellB]
    rw [mul_pow, Real.sq_sqrt hk]
  have hB_sq : (∫ x in G.cell m, annCellB P η x ^ 2) =
      S.localABilin m (η : TauCeti.W1p volume P.Omega 2)
        (η : TauCeti.W1p volume P.Omega 2) := by
    rw [S.localABilin_def, integral_congr_ae hB_sq_ae]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [dotProduct_self_eq_norm_sq']
  have hA_int : Integrable (fun x ↦ annCellA P G η x ^ 2) (volume.restrict (G.cell m)) :=
    ((integrable_localSBilin (P := P) (G := G) m
      (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2))
      (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2))).const_mul
      ((G.cutoffGradConst * P.beta0⁻¹) ^ 2)).congr hA_sq_ae.symm
  have hB_int : Integrable (fun x ↦ annCellB P η x ^ 2) (volume.restrict (G.cell m)) :=
    (cell_kappa_norm_grad_sq_integrable m η).congr hB_sq_ae.symm
  have hAB_int : Integrable (fun x ↦ annCellA P G η x * annCellB P η x)
      (volume.restrict (G.cell m)) := by
    have hprod :=
      ((Lp.memLp (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2))).mono_measure
        hsub).norm.integrable_mul
      ((Lp.memLp (TauCeti.W1p.gradient (η : TauCeti.W1p volume P.Omega 2))).mono_measure
        hsub).norm
    let C1 : ℝ :=
      max P.kappa1 0 * (G.meshSize⁻¹ * G.cutoffGradConst * P.beta0⁻¹ * max P.beta1 0)
    have haes : AEStronglyMeasurable
        (fun x ↦ P.kappa x * (G.meshSize⁻¹ * G.cutoffGradConst * P.beta0⁻¹ * ‖P.beta x‖))
        (volume.restrict (G.cell m)) :=
      (P.hkappa_meas.mono_measure hsub).mul
        (aestronglyMeasurable_const.mul (P.hbeta_meas.mono_measure hsub).norm)
    refine (hprod.bdd_mul (c := C1) haes ?_).congr ?_
    · filter_upwards [ae_restrict_mem (G.cell m).isOpen.measurableSet] with x hxm
      have hk := P.hkappa_bounds x (G.hcell_le m hxm)
      have hb := P.hbeta_bounds x (G.hcell_le m hxm)
      have hk_nonneg : 0 ≤ P.kappa x := le_trans P.kappa0_pos.le hk.1
      have hb_nonneg : 0 ≤ ‖P.beta x‖ := norm_nonneg _
      have hconst_nonneg : 0 ≤ G.meshSize⁻¹ * G.cutoffGradConst * P.beta0⁻¹ := by
        have := G.hmeshSize.le; have := G.hcutoffGrad_pos.le; have := P.beta0_pos.le
        positivity
      rw [Real.norm_of_nonneg (by positivity)]
      dsimp only [C1]
      gcongr
      · exact le_trans hk.2 (le_max_left _ _)
      · exact le_trans hb.2 (le_max_left _ _)
    · filter_upwards [ae_restrict_mem (G.cell m).isOpen.measurableSet] with x hxm
      have hk := le_trans P.kappa0_pos.le (P.hkappa_bounds x (G.hcell_le m hxm)).1
      dsimp only [annCellA, annCellB, Pi.mul_apply]
      exact step4_pointwise_integrand_eq hk
  have hneg_le : -S.localABilin m (η : TauCeti.W1p volume P.Omega 2)
      (w_ξ : TauCeti.W1p volume P.Omega 2) ≤
      2 * ∫ x in G.cell m, annCellA P G η x * annCellB P η x := by
    rw [S.localABilin_def, ← integral_neg, ← integral_const_mul]
    have hint_lhs := (cell_kappa_dot_grad_integrable m η w_ξ).neg
    refine integral_mono_ae hint_lhs (hAB_int.const_mul 2) ?_
    filter_upwards [ae_restrict_mem (G.cell m).isOpen.measurableSet,
      ae_restrict_of_ae_restrict_of_subset (G.hcell_le m) hw_grad_ae] with x hxm hgx
    have hk := le_trans P.kappa0_pos.le (P.hkappa_bounds x (G.hcell_le m hxm)).1
    have hb := P.hbeta_bounds x (G.hcell_le m hxm)
    have hcb := G.hcutoff_bounds i r (r - 1) hr_lt x
    have hcg := G.hcutoff_grad i r (r - 1) hr_lt x (G.hcell_le m hxm)
    dsimp only [annCellA, annCellB]
    exact step4_pointwise_neg_integrand_le hgx hk hcb.1 hcb.2 hcg G.hmeshSize.le
      G.hcutoffGrad_pos.le P.beta0_pos hb.1
  have hcs := sq_integral_mul_le_cell (G := G) hA_int hB_int hAB_int
  have hspec_m : S.localSBilin m (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2))
      (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2)) ≤
      S.spectralGap⁻¹ * S.localABilin m (η : TauCeti.W1p volume P.Omega 2)
        (η : TauCeti.W1p volume P.Omega 2) := by
    have h1 := S.sum_cell_sNorm_sq_le_inv_spectralGap hη {m}
    simpa only [Finset.sum_singleton, S.localABilin_eq_localEnergyNorm_sq] using h1
  have hintAB_nonneg : 0 ≤ ∫ x in G.cell m, annCellA P G η x * annCellB P η x := by
    refine integral_nonneg fun x ↦ ?_
    dsimp only [annCellA, annCellB]
    have := G.hmeshSize.le; have := G.hcutoffGrad_pos.le; have := P.beta0_pos.le
    positivity
  exact step4_ann_neg_cell_alg hneg_le hcs hA_sq hB_sq hspec_m hintAB_nonneg
    G.hcutoffGrad_pos.le P.beta0_pos.le (S.localABilin_self_nonneg m η) S.hspectralGap_pos

private theorem two_mul_cutoff_inv_beta0_le_sqrt_rightInverse :
    2 * G.cutoffGradConst * P.beta0⁻¹ ≤ Real.sqrt S.rightInverseConst := by
  have hD4 : 4 * G.cutoffGradConst ^ 2 * P.beta0 ^ (-2 : ℝ) ≤ S.rightInverseConst := by
    have h0 : 4 * G.cutoffGradConst ^ 2 * P.beta0 ^ (-2 : ℝ) ≤
        4 * (1 + G.cutoffGradConst ^ 2 * P.beta0 ^ (-2 : ℝ)) := by linarith only
    exact h0.trans S.four_mul_cutoff_le_rightInverseConst
  have hp2 : P.beta0⁻¹ ^ 2 = P.beta0 ^ (-2 : ℝ) := by
    rw [Real.rpow_neg P.beta0_pos.le, Real.rpow_two, inv_pow]
  have hsq : (2 * G.cutoffGradConst * P.beta0⁻¹) ^ 2 ≤ S.rightInverseConst := by
    calc
      (2 * G.cutoffGradConst * P.beta0⁻¹) ^ 2 = 4 * G.cutoffGradConst ^ 2 * P.beta0⁻¹ ^ 2 := by
        ring
      _ = 4 * G.cutoffGradConst ^ 2 * P.beta0 ^ (-2 : ℝ) := by rw [hp2]
      _ ≤ S.rightInverseConst := hD4
  exact Real.le_sqrt_of_sq_le hsq

private theorem step4_ann_neg_bound
    (i : Fin G.numCoarse) {r : ℕ} (hr_lt : r - 1 < r)
    {η w_ξ : H10 P.Omega} (hη : η ∈ S.auxKernel)
    (hw_grad_ae : ∀ᵐ x ∂volume.restrict P.Omega,
      TauCeti.W1p.gradient (w_ξ : TauCeti.W1p volume P.Omega 2) x =
        (1 - G.cutoff i r (r - 1) hr_lt x) ^ 2 •
          TauCeti.W1p.gradient (η : TauCeti.W1p volume P.Omega 2) x -
        (2 * (1 - G.cutoff i r (r - 1) hr_lt x) *
          TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2) x) •
          _root_.gradient (G.cutoff i r (r - 1) hr_lt) x) :
    -(∑ m ∈ G.oversampleCells i r \ G.oversampleCells i (r - 1),
        S.localABilin m (η : TauCeti.W1p volume P.Omega 2)
          (w_ξ : TauCeti.W1p volume P.Omega 2)) ≤
      (Real.sqrt S.rightInverseConst / Real.sqrt S.spectralGap) * S.annEnergy i r η := by
  have hcell_bound : ∀ m : Fin G.numCoarse,
      -S.localABilin m (η : TauCeti.W1p volume P.Omega 2)
        (w_ξ : TauCeti.W1p volume P.Omega 2) ≤
      (2 * G.cutoffGradConst * P.beta0⁻¹ / Real.sqrt S.spectralGap) *
        S.localABilin m (η : TauCeti.W1p volume P.Omega 2)
          (η : TauCeti.W1p volume P.Omega 2) :=
    fun m ↦ S.step4_ann_neg_cell_bound i m hr_lt hη hw_grad_ae
  have hD_half := S.two_mul_cutoff_inv_beta0_le_sqrt_rightInverse
  have ha_nonneg : 0 ≤ S.annEnergy i r η := S.annEnergy_nonneg i r η
  have hneg : -(∑ m ∈ G.oversampleCells i r \ G.oversampleCells i (r - 1),
      S.localABilin m (η : TauCeti.W1p volume P.Omega 2)
        (w_ξ : TauCeti.W1p volume P.Omega 2)) =
      ∑ m ∈ G.oversampleCells i r \ G.oversampleCells i (r - 1),
        -S.localABilin m (η : TauCeti.W1p volume P.Omega 2)
          (w_ξ : TauCeti.W1p volume P.Omega 2) := by
    rw [Finset.sum_neg_distrib]
  have h1 : -(∑ m ∈ G.oversampleCells i r \ G.oversampleCells i (r - 1),
      S.localABilin m (η : TauCeti.W1p volume P.Omega 2)
        (w_ξ : TauCeti.W1p volume P.Omega 2)) ≤
      ∑ m ∈ G.oversampleCells i r \ G.oversampleCells i (r - 1),
        (2 * G.cutoffGradConst * P.beta0⁻¹ / Real.sqrt S.spectralGap) *
          S.localABilin m (η : TauCeti.W1p volume P.Omega 2)
            (η : TauCeti.W1p volume P.Omega 2) :=
    hneg.le.trans (Finset.sum_le_sum fun m _ ↦ hcell_bound m)
  have h2 : (∑ m ∈ G.oversampleCells i r \ G.oversampleCells i (r - 1),
      (2 * G.cutoffGradConst * P.beta0⁻¹ / Real.sqrt S.spectralGap) *
        S.localABilin m (η : TauCeti.W1p volume P.Omega 2)
          (η : TauCeti.W1p volume P.Omega 2)) =
      (2 * G.cutoffGradConst * P.beta0⁻¹ / Real.sqrt S.spectralGap) * S.annEnergy i r η :=
    (Finset.mul_sum _ _ _).symm.trans (congrArg _ (S.annEnergy_def i r η).symm)
  have h3 : (2 * G.cutoffGradConst * P.beta0⁻¹ / Real.sqrt S.spectralGap) * S.annEnergy i r η ≤
      (Real.sqrt S.rightInverseConst / Real.sqrt S.spectralGap) * S.annEnergy i r η :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hD_half (Real.sqrt_nonneg _)) ha_nonneg
  exact h1.trans (h2.le.trans h3)

private theorem gradient_sub_ae' (u v : TauCeti.W1p volume P.Omega 2) :
    ∀ᵐ x ∂volume.restrict (P.Omega : Set Domain2D),
      TauCeti.W1p.gradient (u - v) x = TauCeti.W1p.gradient u x - TauCeti.W1p.gradient v x := by
  filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient v)] with x hsub
  rw [← TauCeti.W1p.gradientL_apply (u - v), map_sub,
    TauCeti.W1p.gradientL_apply u, TauCeti.W1p.gradientL_apply v, hsub, Pi.sub_apply]

private theorem h10_coe_sub' (u v : H10 P.Omega) :
    ((u - v : H10 P.Omega) : TauCeti.W1p volume P.Omega 2) =
      (u : TauCeti.W1p volume P.Omega 2) - (v : TauCeti.W1p volume P.Omega 2) := rfl

private theorem step4_diffBilin_split
    (i : Fin G.numCoarse) {r : ℕ} (η w_ξ : H10 P.Omega)
    (hw_inner0 : ∀ m ∈ G.oversampleCells i (r - 1),
      ∀ᵐ x ∂volume.restrict (G.cell m),
        TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2) x = 0)
    (hw_outer_eq : ∀ m ∉ G.oversampleCells i r,
      ∀ᵐ x ∂volume.restrict (G.cell m),
        TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2) x =
          TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2) x) :
    P.diffBilin η w_ξ =
      S.remEnergy i r η +
      ∑ m ∈ G.oversampleCells i r \ G.oversampleCells i (r - 1),
        S.localABilin m (η : TauCeti.W1p volume P.Omega 2)
          (w_ξ : TauCeti.W1p volume P.Omega 2) := by
  have hsub_cells : G.oversampleCells i (r - 1) ⊆ G.oversampleCells i r :=
    (G.hoversample_mono i (Nat.sub_le r 1)).2
  have hsplit := sum_coarse_split (G.oversampleCells i (r - 1)) (G.oversampleCells i r) hsub_cells
    fun m ↦ S.localABilin m (η : TauCeti.W1p volume P.Omega 2) (w_ξ : TauCeti.W1p volume P.Omega 2)
  have hinner_zero : (∑ m ∈ G.oversampleCells i (r - 1),
      S.localABilin m (η : TauCeti.W1p volume P.Omega 2)
        (w_ξ : TauCeti.W1p volume P.Omega 2)) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hg0 := TauCeti.W1p.gradient_ae_eq_zero_of_value_ae_eq_zero (G.hcell_le m)
      (hw_inner0 m hm)
    rw [S.localABilin_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hg0] with x hx
    simp [hx]
  have houter_sum : (∑ m ∈ Finset.univ \ G.oversampleCells i r,
      S.localABilin m (η : TauCeti.W1p volume P.Omega 2)
        (w_ξ : TauCeti.W1p volume P.Omega 2)) =
      ∑ m ∈ Finset.univ \ G.oversampleCells i r,
        S.localABilin m (η : TauCeti.W1p volume P.Omega 2)
          (η : TauCeti.W1p volume P.Omega 2) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_not : m ∉ G.oversampleCells i r := (Finset.mem_sdiff.mp hm).2
    have hval0 : ∀ᵐ x ∂volume.restrict (G.cell m),
        TauCeti.W1p.value ((w_ξ : TauCeti.W1p volume P.Omega 2) -
          (η : TauCeti.W1p volume P.Omega 2)) x = 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
          (TauCeti.W1p.value_sub_ae (w_ξ : TauCeti.W1p volume P.Omega 2)
            (η : TauCeti.W1p volume P.Omega 2)),
        hw_outer_eq m hm_not] with x hsub hwx
      rw [hsub, Pi.sub_apply, hwx, sub_self]
    have hge := TauCeti.W1p.gradient_ae_eq_zero_of_value_ae_eq_zero (G.hcell_le m) hval0
    rw [S.localABilin_def, S.localABilin_def]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
        (gradient_sub_ae' (P := P) (w_ξ : TauCeti.W1p volume P.Omega 2)
          (η : TauCeti.W1p volume P.Omega 2)),
      hge] with x hsub hgx
    rw [sub_eq_zero.mp (hsub.symm.trans hgx)]
  have houter_eq : (∑ m ∈ Finset.univ \ G.oversampleCells i r,
      S.localABilin m (η : TauCeti.W1p volume P.Omega 2)
        (w_ξ : TauCeti.W1p volume P.Omega 2)) = S.remEnergy i r η :=
    houter_sum.trans (S.remEnergy_def i r η).symm
  have hcomb :
      (∑ m ∈ Finset.univ \ G.oversampleCells i r,
          S.localABilin m (η : TauCeti.W1p volume P.Omega 2)
            (w_ξ : TauCeti.W1p volume P.Omega 2)) +
        (∑ m ∈ G.oversampleCells i r \ G.oversampleCells i (r - 1),
          S.localABilin m (η : TauCeti.W1p volume P.Omega 2)
            (w_ξ : TauCeti.W1p volume P.Omega 2)) +
        (∑ m ∈ G.oversampleCells i (r - 1),
          S.localABilin m (η : TauCeti.W1p volume P.Omega 2)
            (w_ξ : TauCeti.W1p volume P.Omega 2)) =
      S.remEnergy i r η +
        ∑ m ∈ G.oversampleCells i r \ G.oversampleCells i (r - 1),
          S.localABilin m (η : TauCeti.W1p volume P.Omega 2)
            (w_ξ : TauCeti.W1p volume P.Omega 2) :=
    (congrArg₂ (· + ·) (congrArg (· + _) houter_eq) hinner_zero).trans (add_zero _)
  exact (S.diffBilin_eq_sum_localABilin η w_ξ).trans (hsplit.trans hcomb)

private theorem cutoff_twice_localSBilin_le
    (i : Fin G.numCoarse) {r : ℕ} (hr_lt : r - 1 < r)
    (η w_ξ : H10 P.Omega)
    (hw_val_ae : ∀ᵐ x ∂volume.restrict P.Omega,
      TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2) x =
        (1 - G.cutoff i r (r - 1) hr_lt x) ^ 2 *
          TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2) x)
    (m : Fin G.numCoarse) :
    S.localSBilin m (TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2))
        (TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2)) ≤
      S.localSBilin m (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2))
        (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2)) := by
  rw [S.localSBilin_def, S.localSBilin_def]
  refine integral_mono_ae
    (integrable_localSBilin (P := P) (G := G) m _ _)
    (integrable_localSBilin (P := P) (G := G) m _ _) ?_
  filter_upwards [ae_restrict_mem (G.cell m).isOpen.measurableSet,
    ae_restrict_of_ae_restrict_of_subset (G.hcell_le m) hw_val_ae] with x hxm hwx
  have hk := P.hkappa_bounds x (G.hcell_le m hxm)
  have hk_nonneg : 0 ≤ P.kappa x := le_trans P.kappa0_pos.le hk.1
  have hH_nonneg : 0 ≤ G.meshSize ^ (-2 : ℝ) := Real.rpow_nonneg G.hmeshSize.le _
  have hcb := G.hcutoff_bounds i r (r - 1) hr_lt x
  have h4_le : ((1 - G.cutoff i r (r - 1) hr_lt x) ^ 2) ^ 2 ≤ 1 := by
    have h1 : 0 ≤ 1 - G.cutoff i r (r - 1) hr_lt x := by linarith [hcb.2]
    have h2 : 1 - G.cutoff i r (r - 1) hr_lt x ≤ 1 := by linarith [hcb.1]
    have h3 : (1 - G.cutoff i r (r - 1) hr_lt x) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (1 - G.cutoff i r (r - 1) hr_lt x)]
  rw [hwx]
  calc
    G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
        ((1 - G.cutoff i r (r - 1) hr_lt x) ^ 2 *
          TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2) x) *
        ((1 - G.cutoff i r (r - 1) hr_lt x) ^ 2 *
          TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2) x) =
        (G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
          TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2) x ^ 2) *
          ((1 - G.cutoff i r (r - 1) hr_lt x) ^ 2) ^ 2 := by ring
    _ ≤ (G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
          TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2) x ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left h4_le (by positivity)
    _ = G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
          TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2) x *
          TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2) x := by ring

private theorem hw_proj_inner_aux
    (i : Fin G.numCoarse) (r : ℕ) (w_ξ : H10 P.Omega)
    (hw_inner0 : ∀ m ∈ G.oversampleCells i (r - 1),
      ∀ᵐ x ∂volume.restrict (G.cell m),
        TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2) x = 0) :
    ∀ m ∈ G.oversampleCells i (r - 1),
      S.localProj m (TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2)) = 0 := by
  intro m hm
  have hz : ∀ᵐ x ∂volume.restrict (G.cell m),
      (TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2) : Domain2D → ℝ) x =
        (0 : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) x := by
    filter_upwards [hw_inner0 m hm,
      ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
        (Lp.coeFn_zero ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))] with x hx h0
    rw [hx, h0, Pi.zero_apply]
  rw [S.localProj_eq_of_ae_eq_cell m _ _ hz, S.localProj_zero]

private theorem hw_outer_eq_aux
    (i : Fin G.numCoarse) (r : ℕ) (hr_lt : r - 1 < r) (η w_ξ : H10 P.Omega)
    (hw_val_ae : ∀ᵐ x ∂volume.restrict P.Omega,
      TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2) x =
        (1 - G.cutoff i r (r - 1) hr_lt x) ^ 2 *
          TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2) x) :
    ∀ m ∉ G.oversampleCells i r,
      ∀ᵐ x ∂volume.restrict (G.cell m),
        TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2) x =
          TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2) x := by
  intro m hm
  have hdisj : Disjoint (G.cell m : Set Domain2D)
      (⋃ r' ∈ G.oversampleCells i r, (G.cell r' : Set Domain2D)) := by
    rw [Set.disjoint_iUnion₂_right]
    intro r' hr'
    exact G.hcell_disjoint (fun hEq ↦ hm (hEq ▸ hr'))
  have hnull : volume ((G.cell m : Set Domain2D) ∩ (G.oversample i r : Set Domain2D)) = 0 := by
    refine measure_mono_null (fun x ⟨hxm, hxr⟩ ↦ ?_) (G.hoversample_union i r).1
    exact ⟨hxr, fun hxu ↦ Set.disjoint_left.mp hdisj hxm hxu⟩
  have hnotR : ∀ᵐ x ∂volume.restrict (G.cell m), x ∉ (G.oversample i r : Set Domain2D) := by
    rw [ae_restrict_iff' (G.cell m).isOpen.measurableSet, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hnull
    simp only [Set.mem_ofPred_eq, not_imp, not_not] at hx
    exact hx
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le m) hw_val_ae,
    hnotR, ae_restrict_mem (G.cell m).isOpen.measurableSet] with x hwx hxr hxm
  rw [hwx, G.hcutoff_zero i r (r - 1) hr_lt x (G.hcell_le m hxm) hxr, sub_zero, one_pow,
    one_mul]

private theorem w_sub_gamma_auxKernel
    (w_ξ γ : H10 P.Omega)
    (hγ_proj : S.globalProj (TauCeti.W1p.value (γ : TauCeti.W1p volume P.Omega 2)) =
      S.globalProj (TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2))) :
    w_ξ - γ ∈ S.auxKernel := by
  rw [S.mem_auxKernel_iff, S.globalProj_def]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [S.localProj_def]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  have hcoeff : S.localSBilin m
      (TauCeti.W1p.value ((w_ξ - γ : H10 P.Omega) : TauCeti.W1p volume P.Omega 2))
      (S.eigenfunL2 m t) =
      S.localSBilin m (TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2))
        (S.eigenfunL2 m t) -
      S.localSBilin m (TauCeti.W1p.value (γ : TauCeti.W1p volume P.Omega 2))
        (S.eigenfunL2 m t) := by
    rw [value_h10_sub_exp, S.localSBilin_sub_left]
  have hm_eq : S.localSBilin m (TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2))
        (S.eigenfunL2 m t) =
      S.localSBilin m (TauCeti.W1p.value (γ : TauCeti.W1p volume P.Omega 2))
        (S.eigenfunL2 m t) := by
    have hloc :
        S.localProj m (S.globalProj (TauCeti.W1p.value (γ : TauCeti.W1p volume P.Omega 2))) =
          S.localProj m (S.globalProj (TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2))) :=
      congrArg (S.localProj m) hγ_proj
    have h1 :=
      (localProj_globalProj S m (TauCeti.W1p.value (γ : TauCeti.W1p volume P.Omega 2))).symm.trans
        (hloc.trans
          (localProj_globalProj S m (TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2))))
    have h2 := congrArg (fun z ↦ S.localSBilin m z (S.eigenfunL2 m t)) h1.symm
    rw [localSBilin_localProj_eq, localSBilin_localProj_eq] at h2
    exact h2
  rw [hcoeff, hm_eq, sub_self, zero_div, zero_smul]

private lemma step4_caccioppoli_alg
    {a_ηγ a_ηw rem_r rem_prev ann_r sum_ann Λ D : ℝ}
    (ha_eq : a_ηw = a_ηγ)
    (hγ_le : a_ηγ ≤ (Real.sqrt D / Real.sqrt Λ) * ann_r)
    (hsplit : a_ηw = rem_r + sum_ann)
    (hneg : -sum_ann ≤ (Real.sqrt D / Real.sqrt Λ) * ann_r)
    (hpred : rem_prev = rem_r + ann_r)
    (hΛ : 0 < Λ) (hD : 0 < D) :
    (1 + Real.sqrt Λ / (2 * Real.sqrt D)) * rem_r ≤ rem_prev := by
  have hrem_le_ann : rem_r ≤ (2 * Real.sqrt D / Real.sqrt Λ) * ann_r := by
    have h1 : rem_r ≤ 2 * (Real.sqrt D / Real.sqrt Λ * ann_r) := by
      linarith only [ha_eq, hγ_le, hsplit, hneg]
    exact h1.trans_eq (by ring)
  have hpos : 0 < 2 * Real.sqrt D / Real.sqrt Λ :=
    div_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr hD)) (Real.sqrt_pos.mpr hΛ)
  have hinv : Real.sqrt Λ / (2 * Real.sqrt D) = (2 * Real.sqrt D / Real.sqrt Λ)⁻¹ := by
    rw [inv_div]
  have hfactor : (Real.sqrt Λ / (2 * Real.sqrt D)) * rem_r ≤ ann_r := by
    rw [hinv, inv_mul_le_iff₀ hpos]
    exact hrem_le_ann
  calc
    (1 + Real.sqrt Λ / (2 * Real.sqrt D)) * rem_r =
        rem_r + (Real.sqrt Λ / (2 * Real.sqrt D)) * rem_r := by ring
    _ ≤ rem_prev := by linarith only [hfactor, hpred]

private theorem step4_caccioppoli_aux
    (i : Fin G.numCoarse) (j : Fin (S.numModes i))
    {φ_tilde : H10 P.Omega} (hφ_cell : φ_tilde ∈ P.zeroTraceSubmodule (G.cell i))
    (hφ_orth : S.IsPhiOrthogonal i j φ_tilde)
    {r : ℕ} (hr : 1 ≤ r) (hr_lt : r - 1 < r)
    (ψ η c₁ c₂ w_ξ : H10 P.Omega)
    (hψ_spec : S.IsGlobalMultiscaleBasis i j ψ)
    (hη_def : η = ψ - φ_tilde)
    (hc1 : c₁ = G.cutoffMul i r (r - 1) hr_lt η)
    (hc2 : c₂ = G.cutoffMul i r (r - 1) hr_lt c₁)
    (hw_def : w_ξ = η - (2 : ℝ) • c₁ + c₂) :
    (1 + Real.sqrt S.spectralGap / (2 * Real.sqrt S.rightInverseConst)) *
      S.remEnergy i r η ≤ S.remEnergy i (r - 1) η := by
  have hη : η ∈ S.auxKernel := by
    rw [hη_def]
    exact S.sub_mem_auxKernel_of_isPhiOrthogonal
      ((S.isGlobalMultiscaleBasis_iff.mp hψ_spec).1) hφ_orth
  have hw_val_ae := cutoff_twice_value_ae (G := G) i r (r - 1) hr_lt η c₁ c₂ w_ξ hc1 hc2 hw_def
  have hw_grad_ae :=
    cutoff_twice_gradient_ae (G := G) i r (r - 1) hr_lt η c₁ c₂ w_ξ hc1 hc2 hw_def
  have hw_inner0 : ∀ m ∈ G.oversampleCells i (r - 1),
      ∀ᵐ x ∂volume.restrict (G.cell m),
        TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2) x = 0 := by
    intro m hm
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le m) hw_val_ae,
      ae_restrict_mem (G.cell m).isOpen.measurableSet] with x hwx hxm
    have hxin : x ∈ (G.oversample i (r - 1) : Set Domain2D) :=
      (G.hoversample_union i (r - 1)).2 m hm hxm
    rw [hwx, G.hcutoff_one i r (r - 1) hr_lt x hxin, sub_self, zero_pow two_ne_zero, zero_mul]
  have hw_outer_eq := hw_outer_eq_aux i r hr_lt η w_ξ hw_val_ae
  have hw_proj_inner := S.hw_proj_inner_aux i r w_ξ hw_inner0
  have hw_proj_outer : ∀ m ∉ G.oversampleCells i r,
      S.localProj m (TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2)) = 0 := by
    intro m hm
    rw [S.localProj_eq_of_ae_eq_cell m _ _ (hw_outer_eq m hm)]
    exact S.localProj_mem_auxKernel_eq_zero hη m
  have hw_le_η : ∀ m : Fin G.numCoarse,
      S.localSBilin m (TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2))
          (TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2)) ≤
        S.localSBilin m (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2))
          (TauCeti.W1p.value (η : TauCeti.W1p volume P.Omega 2)) :=
    fun m ↦ cutoff_twice_localSBilin_le S i hr_lt η w_ξ hw_val_ae m
  obtain ⟨γ, hγ_proj, hγ_energy, hγ_zero⟩ :=
    S.exists_rightInverse_globalProj (TauCeti.W1p.value (w_ξ : TauCeti.W1p volume P.Omega 2))
  have hwγ_ker := S.w_sub_gamma_auxKernel w_ξ γ hγ_proj
  have hi_inner : i ∈ G.oversampleCells i (r - 1) :=
    cell_mem_oversampleCells_self (G := G) i (r - 1)
  have hwγ_cell_i : ∀ᵐ x ∂volume.restrict (G.cell i),
      TauCeti.W1p.value ((w_ξ - γ : H10 P.Omega) : TauCeti.W1p volume P.Omega 2) x = 0 := by
    have hsub_ae := ae_restrict_of_ae_restrict_of_subset (G.hcell_le i)
      (TauCeti.W1p.value_sub_ae (w_ξ : TauCeti.W1p volume P.Omega 2)
        (γ : TauCeti.W1p volume P.Omega 2))
    filter_upwards [hsub_ae, hw_inner0 i hi_inner, hγ_zero i (hw_proj_inner i hi_inner)] with
      x hsub hwx hγx
    rw [h10_coe_sub', hsub, Pi.sub_apply, hwx, hγx, sub_self]
  have ha_η_wγ : P.diffBilin η (w_ξ - γ) = 0 := by
    have h1 : P.diffBilin ψ (w_ξ - γ) = 0 :=
      S.diffBilin_eq_zero_of_isGlobalMultiscaleBasis hψ_spec hwγ_ker
    have h2 : P.diffBilin φ_tilde (w_ξ - γ) = 0 :=
      diffBilin_eq_zero_of_cell_disjoint S hφ_cell hwγ_cell_i
    have hsub := P.diffBilin_sub_left ψ φ_tilde (w_ξ - γ)
    exact (congrArg (fun z ↦ P.diffBilin z (w_ξ - γ)) hη_def).trans
      (hsub.trans (by rw [h1, h2, sub_self]))
  have ha_η_eq : P.diffBilin η w_ξ = P.diffBilin η γ :=
    sub_eq_zero.mp ((P.diffBilin_sub_right η w_ξ γ).symm.trans ha_η_wγ)
  have hγ_ann_le := step4_diffBilin_ann_bound S i η w_ξ γ hη hγ_energy hγ_zero
    hw_proj_inner hw_proj_outer hw_le_η
  have hdiff_split := step4_diffBilin_split S i η w_ξ hw_inner0 hw_outer_eq
  have hann_neg_le := step4_ann_neg_bound S i hr_lt hη hw_grad_ae
  have hpred := S.remEnergy_pred_eq_add i hr η
  exact step4_caccioppoli_alg ha_η_eq hγ_ann_le hdiff_split hann_neg_le hpred
    S.hspectralGap_pos S.rightInverseConst_pos

/-- Step 4 of Lemma 4.3 (, eq. `\eqref{eq:recursive}`):
Caccioppoli recursive decay `(1 + Λ^{1/2}/(2 D^{1/2})) E_rem(r) ≤ E_rem(r - 1)` for `r ≥ 1`. -/
private theorem step4_caccioppoli_recursive
    (i : Fin G.numCoarse) (j : Fin (S.numModes i))
    {φ_tilde : H10 P.Omega} (hφ_cell : φ_tilde ∈ P.zeroTraceSubmodule (G.cell i))
    (hφ_orth : S.IsPhiOrthogonal i j φ_tilde)
    {r : ℕ} (hr : 1 ≤ r) :
    (1 + Real.sqrt S.spectralGap / (2 * Real.sqrt S.rightInverseConst)) *
      S.remEnergy i r (S.globalMultiscaleBasis i j - φ_tilde) ≤
      S.remEnergy i (r - 1) (S.globalMultiscaleBasis i j - φ_tilde) := by
  have hr_lt : r - 1 < r := by omega
  exact S.step4_caccioppoli_aux i j hφ_cell hφ_orth hr hr_lt
    (S.globalMultiscaleBasis i j) (S.globalMultiscaleBasis i j - φ_tilde)
    (G.cutoffMul i r (r - 1) hr_lt (S.globalMultiscaleBasis i j - φ_tilde))
    (G.cutoffMul i r (r - 1) hr_lt
      (G.cutoffMul i r (r - 1) hr_lt (S.globalMultiscaleBasis i j - φ_tilde)))
    _ (S.globalMultiscaleBasis_spec i j) rfl rfl rfl rfl

private theorem energyNorm_le_of_orth_add {x y z : H10 P.Omega}
    (hxyz : x = y + z) (horth : P.diffBilin x z = 0) :
    P.energyNorm x ≤ P.energyNorm y := by
  have hsq : P.energyNorm x ^ 2 ≤ P.energyNorm x * P.energyNorm y := by
    rw [P.energyNorm_sq]
    conv_lhs => rhs; rw [hxyz]
    rw [P.diffBilin_add_right, horth, add_zero]
    exact (le_abs_self _).trans (P.abs_diffBilin_le_energyNorm x y)
  by_cases h0 : P.energyNorm x = 0
  · rw [h0]; exact P.energyNorm_nonneg y
  · have hpos : 0 < P.energyNorm x := lt_of_le_of_ne (P.energyNorm_nonneg x) (Ne.symm h0)
    exact le_of_mul_le_mul_left (by simpa only [sq] using hsq) hpos

private theorem diffBilin_sub_orth_step12
    (i : Fin G.numCoarse) (j : Fin (S.numModes i)) {k : ℕ}
    (ψ ψ_ms φ_tilde v : H10 P.Omega)
    (hψ_spec : S.IsGlobalMultiscaleBasis i j ψ)
    (hψ_ms_spec : S.IsLocalMultiscaleBasis i j k ψ_ms)
    (hv_over : v ∈ P.zeroTraceSubmodule (G.oversample i k))
    (hv_ker : v ∈ S.auxKernel)
    (hφ_cell : φ_tilde ∈ P.zeroTraceSubmodule (G.cell i))
    (hφ_orth : S.IsPhiOrthogonal i j φ_tilde) :
    P.diffBilin (ψ - ψ_ms) (v + (φ_tilde - ψ_ms)) = 0 := by
  have hψ_ms_parts := S.isLocalMultiscaleBasis_iff.mp hψ_ms_spec
  have hφ_over : φ_tilde ∈ P.zeroTraceSubmodule (G.oversample i k) :=
    zeroTraceSubmodule_cell_le_oversample (cell_mem_oversampleCells_self (G := G) i k) hφ_cell
  have hw_over : v + (φ_tilde - ψ_ms) ∈ P.zeroTraceSubmodule (G.oversample i k) :=
    add_mem hv_over (sub_mem hφ_over hψ_ms_parts.1)
  have hw_ker : v + (φ_tilde - ψ_ms) ∈ S.auxKernel :=
    add_mem hv_ker (S.sub_mem_auxKernel_of_isPhiOrthogonal hφ_orth hψ_ms_parts.2.1)
  have h1 : P.diffBilin ψ (v + (φ_tilde - ψ_ms)) = 0 :=
    S.diffBilin_eq_zero_of_isGlobalMultiscaleBasis hψ_spec hw_ker
  have h2 : P.diffBilin ψ_ms (v + (φ_tilde - ψ_ms)) = 0 :=
    S.diffBilin_eq_zero_of_isLocalMultiscaleBasis hψ_ms_spec hw_over hw_ker
  have hsub := P.diffBilin_sub_left ψ ψ_ms (v + (φ_tilde - ψ_ms))
  rw [hsub, h1, h2, sub_self]

private theorem energyNorm_sub_localMultiscale_le_step12
    (i : Fin G.numCoarse) (j : Fin (S.numModes i)) {k : ℕ} (hk_lt : k - 1 < k)
    (φ_tilde ψ ψ_ms η : H10 P.Omega)
    (hψ_spec : S.IsGlobalMultiscaleBasis i j ψ)
    (hψ_ms_spec : S.IsLocalMultiscaleBasis i j k ψ_ms)
    (hη_def : η = ψ - φ_tilde) (hη : η ∈ S.auxKernel)
    (hφ_cell : φ_tilde ∈ P.zeroTraceSubmodule (G.cell i))
    (hφ_orth : S.IsPhiOrthogonal i j φ_tilde) :
    P.energyNorm (ψ - ψ_ms) ^ 2 ≤
      3 * S.rightInverseConst * (1 + S.spectralGap⁻¹) * S.remEnergy i (k - 1) η := by
  let χ₁ : H10 P.Omega := G.cutoffMul i k (k - 1) hk_lt η
  obtain ⟨μ, _, hv_over, hv_ker, hμ_bound⟩ := S.step2_rightInverse_exists i hk_lt hη
  let v : H10 P.Omega := -μ + χ₁
  have hv_orth_diff :=
    diffBilin_sub_orth_step12 S i j ψ ψ_ms φ_tilde v hψ_spec hψ_ms_spec hv_over hv_ker
      hφ_cell hφ_orth
  have hnorm_le_ηv : P.energyNorm (ψ - ψ_ms) ≤ P.energyNorm (η - v) := by
    refine energyNorm_le_of_orth_add (P := P) ?_ hv_orth_diff
    rw [hη_def]; abel
  have hsplit_v : η - v = (η - χ₁) + μ := by dsimp only [v]; abel
  have htri : P.energyNorm (η - v) ≤ P.energyNorm (η - χ₁) + P.energyNorm μ := by
    rw [hsplit_v]; exact P.energyNorm_add_le _ _
  have hsq1 : P.energyNorm (ψ - ψ_ms) ^ 2 ≤
      2 * P.energyNorm (η - χ₁) ^ 2 + 2 * P.energyNorm μ ^ 2 := by
    have h2 : P.energyNorm (ψ - ψ_ms) ^ 2 ≤ (P.energyNorm (η - χ₁) + P.energyNorm μ) ^ 2 :=
      pow_le_pow_left₀ (P.energyNorm_nonneg _) (hnorm_le_ηv.trans htri) 2
    have h3 := sq_nonneg (P.energyNorm (η - χ₁) - P.energyNorm μ)
    linarith
  have hs1 := S.step1_cutoff_residual_energy_le i hk_lt hη
  change 2 * P.energyNorm (η - χ₁) ^ 2 ≤
    S.rightInverseConst * (1 + S.spectralGap⁻¹) * S.remEnergy i (k - 1) η at hs1
  linarith

private theorem caccioppoli_iter_bound
    (i : Fin G.numCoarse) (j : Fin (S.numModes i))
    {φ_tilde : H10 P.Omega} (hφ_cell : φ_tilde ∈ P.zeroTraceSubmodule (G.cell i))
    (hφ_orth : S.IsPhiOrthogonal i j φ_tilde)
    (k t : ℕ) (ht : t ≤ k - 1) :
    (1 + Real.sqrt S.spectralGap / (2 * Real.sqrt S.rightInverseConst)) ^ t *
      S.remEnergy i (k - 1) (S.globalMultiscaleBasis i j - φ_tilde) ≤
      S.remEnergy i (k - 1 - t) (S.globalMultiscaleBasis i j - φ_tilde) := by
  let qBase : ℝ := 1 + Real.sqrt S.spectralGap / (2 * Real.sqrt S.rightInverseConst)
  have hqBase_pos : 0 < qBase := by
    dsimp only [qBase]
    have := S.hspectralGap_pos; have := S.rightInverseConst_pos; positivity
  induction t with
  | zero => simp
  | succ t iht =>
    have ht' : t ≤ k - 1 := Nat.le_of_succ_le ht
    have hr : 1 ≤ k - 1 - t := by omega
    have hrec := S.step4_caccioppoli_recursive i j hφ_cell hφ_orth hr
    have hidx : k - 1 - t - 1 = k - 1 - (t + 1) := by omega
    rw [hidx] at hrec
    calc
      qBase ^ (t + 1) * S.remEnergy i (k - 1) (S.globalMultiscaleBasis i j - φ_tilde) =
          qBase * (qBase ^ t *
            S.remEnergy i (k - 1) (S.globalMultiscaleBasis i j - φ_tilde)) := by ring
      _ ≤ qBase *
            S.remEnergy i (k - 1 - t) (S.globalMultiscaleBasis i j - φ_tilde) :=
          mul_le_mul_of_nonneg_left (iht ht') hqBase_pos.le
      _ ≤ S.remEnergy i (k - 1 - (t + 1)) (S.globalMultiscaleBasis i j - φ_tilde) := hrec

/-- **Lemma 4.3**: exponential decay in oversampling layers `k ≥ 2`
between the global multiscale basis function `ψ_j^{(i)}` and its local oversampled
approximation `ψ_{j,ms}^{(i)} ∈ V_0(K_{i,k})`. -/
theorem energyNorm_globalMultiscaleBasis_sub_local_sq_le
    (i : Fin G.numCoarse) (j : Fin (S.numModes i)) {k : ℕ} (hk : 2 ≤ k) :
    P.energyNorm (S.globalMultiscaleBasis i j - S.localMultiscaleBasis i j k) ^ 2 ≤
      S.decayFactor k * (S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j))⁻¹ := by
  obtain ⟨φ_tilde, hφ_cell, hφ_orth, hφ_energy⟩ := exists_phiTilde_witness S i j
  let ψ : H10 P.Omega := S.globalMultiscaleBasis i j
  let ψ_ms : H10 P.Omega := S.localMultiscaleBasis i j k
  let η : H10 P.Omega := ψ - φ_tilde
  have hψ_spec : S.IsGlobalMultiscaleBasis i j ψ := S.globalMultiscaleBasis_spec i j
  have hψ_ms_spec : S.IsLocalMultiscaleBasis i j k ψ_ms := S.localMultiscaleBasis_spec i j k
  have hη : η ∈ S.auxKernel :=
    S.sub_mem_auxKernel_of_isPhiOrthogonal
      ((S.isGlobalMultiscaleBasis_iff.mp hψ_spec).1) hφ_orth
  have hk_lt : k - 1 < k := by omega
  have hstep12 := energyNorm_sub_localMultiscale_le_step12 S i j hk_lt φ_tilde ψ ψ_ms η
    hψ_spec hψ_ms_spec rfl hη hφ_cell hφ_orth
  let qBase : ℝ := 1 + Real.sqrt S.spectralGap / (2 * Real.sqrt S.rightInverseConst)
  have hqBase_pos : 0 < qBase := by
    dsimp only [qBase]
    have := S.hspectralGap_pos; have := S.rightInverseConst_pos; positivity
  have h0 := S.caccioppoli_iter_bound i j hφ_cell hφ_orth k (k - 1) le_rfl
  rw [Nat.sub_self] at h0
  have hη_norm : P.energyNorm η ≤ 2 * P.energyNorm φ_tilde := by
    have hmin : P.diffBilin ψ ψ ≤ P.diffBilin φ_tilde φ_tilde :=
      (S.isGlobalMultiscaleBasis_iff.mp hψ_spec).2 φ_tilde hφ_orth
    have hψ_le : P.energyNorm ψ ≤ P.energyNorm φ_tilde := by
      rw [P.energyNorm_def, P.energyNorm_def]
      exact Real.sqrt_le_sqrt hmin
    exact (P.energyNorm_sub_le ψ φ_tilde).trans (by linarith)
  have hη_sq : P.diffBilin η η ≤
      4 * S.rightInverseConst *
        (S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j))⁻¹ := by
    rw [← P.energyNorm_sq]
    calc
      P.energyNorm η ^ 2 ≤ (2 * P.energyNorm φ_tilde) ^ 2 :=
        pow_le_pow_left₀ (P.energyNorm_nonneg _) hη_norm 2
      _ = 4 * P.energyNorm φ_tilde ^ 2 := by ring
      _ ≤ 4 * (S.rightInverseConst *
            (S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j))⁻¹) :=
          mul_le_mul_of_nonneg_left hφ_energy zero_le_four
      _ = 4 * S.rightInverseConst *
            (S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j))⁻¹ := by ring
  have hpow_eq : (qBase ^ (k - 1 : ℕ))⁻¹ = qBase ^ (1 - (k : ℤ)) := by
    have hexp : (1 - (k : ℤ)) = -((k - 1 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_neg, zpow_natCast]
  have hrem_le : qBase ^ (k - 1) * S.remEnergy i (k - 1) η ≤
      4 * S.rightInverseConst *
        (S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j))⁻¹ :=
    h0.trans ((S.remEnergy_zero_le i η).trans hη_sq)
  have hpow_pos : 0 < qBase ^ (k - 1) := pow_pos hqBase_pos _
  have hrem_k1 : S.remEnergy i (k - 1) η ≤
      4 * S.rightInverseConst * (qBase ^ (1 - (k : ℤ))) *
        (S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j))⁻¹ := by
    calc
      S.remEnergy i (k - 1) η =
          (qBase ^ (k - 1))⁻¹ * (qBase ^ (k - 1) * S.remEnergy i (k - 1) η) := by
        rw [← mul_assoc, inv_mul_cancel₀ hpow_pos.ne', one_mul]
      _ ≤ (qBase ^ (k - 1))⁻¹ *
            (4 * S.rightInverseConst *
              (S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j))⁻¹) :=
          mul_le_mul_of_nonneg_left hrem_le (inv_nonneg.mpr hpow_pos.le)
      _ = 4 * S.rightInverseConst * (qBase ^ (1 - (k : ℤ))) *
            (S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j))⁻¹ := by
          rw [hpow_eq]; ring
  have hpref_nonneg : 0 ≤ 3 * S.rightInverseConst * (1 + S.spectralGap⁻¹) := by
    have := S.rightInverseConst_pos.le
    have : 0 ≤ S.spectralGap⁻¹ := inv_nonneg.mpr S.hspectralGap_pos.le
    positivity
  calc
    P.energyNorm (ψ - ψ_ms) ^ 2 ≤
        3 * S.rightInverseConst * (1 + S.spectralGap⁻¹) * S.remEnergy i (k - 1) η := hstep12
    _ ≤ 3 * S.rightInverseConst * (1 + S.spectralGap⁻¹) *
          (4 * S.rightInverseConst * (qBase ^ (1 - (k : ℤ))) *
            (S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j))⁻¹) :=
        mul_le_mul_of_nonneg_left hrem_k1 hpref_nonneg
    _ = S.decayFactor k *
          (S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j))⁻¹ := by
        rw [S.decayFactor_def]; dsimp only [qBase]; ring

end LocalSpectralSystem

end Papers.arxiv_2203_16035
