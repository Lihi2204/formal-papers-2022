module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Benfenati, Alessio Marta, "A
   singular Riemannian geometry approach to Deep Neural Networks I. Theoretical foundations",
   arXiv:2201.09656 (v2), https://arxiv.org/abs/2201.09656. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.GodementQuotient
public import PaperLib.Topology.FiberBundle.IntervalTrivial
public import Mathlib.Topology.FiberBundle.IsHomeomorphicTrivialBundle
public import Papers.arxiv_2201_09656.ChainFramework
public import Papers.arxiv_2201_09656.QuotientGeometry
public import Papers.arxiv_2201_09656.SmoothLayer
public import Papers.arxiv_2201_09656.SubmersionQuotient

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Geometry.Manifold.Immersion
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.Submersion.Basic

/-!
# Fiber-Bundle Triviality for Smooth Layers and Punctured-Disk Counterexample

This module formalizes the fiber-bundle part of Lemma 1 (`\label{prop:vertical_integrable}`) in
Section 4 of Alessandro Benfenati and Alessio Marta, *A singular Riemannian geometry approach to
Deep Neural Networks I. Theoretical foundations* (`arXiv:2201.09656v2`), under standard Lean
axioms.

## Main declarations

* `SmoothLayer.trivialSmoothFiberBundle_of_hasFullRank`: global smooth product triviality for
  full-rank submersive smooth layers on $\mathbb{R}^{d_{\mathrm{in}}}$.
* `puncturedUpperDomain`, `puncturedChainOpens`, `puncturedDiskSubmersionChain`: smooth
  submersion chain $\{(x, y) \mid (0 < x^2 + y^2 < 4) \lor y > 0\} \to (0, \infty)$ given by
  $(x, y) \mapsto x^2 + y^2$.
* `puncturedDiskSubmersionChain_not_isLocallyTrivialFiberBundle`: counterexample proving that a
  smooth submersion chain with surjective tail map, path-connected fibers, and a smooth Hausdorff
  quotient manifold need not make $\pi_0 : M_0 \to M_0 / {\sim_0}$ a locally trivial topological
  fiber bundle.

## Source correspondence

* `\label{prop:vertical_integrable}` (Lemma 1, fiber-bundle half):
  `SmoothLayer.trivialSmoothFiberBundle_of_hasFullRank`,
  `puncturedDiskSubmersionChain_satisfiesAssumption2`,
  `puncturedDiskSubmersionChain_surjective_tailMap`,
  `puncturedDiskSubmersionChain_preconnected_fibers`,
  `puncturedDiskSubmersionChain_not_isLocallyTrivialFiberBundle`.
-/

public noncomputable section

open Bundle Filter Function Manifold Set Topology
open scoped ContDiff ENNReal Manifold Topology

namespace Papers.arxiv_2201_09656

/-! ### Lemma 1: Triviality for Full-Rank Smooth Layers and Counterexample for Submersion Chains -/

namespace SmoothLayer

/-- Positive fiber-bundle theorem for full-rank smooth layers: when $d_{\mathrm{out}} \le
d_{\mathrm{in}}$ and $\mathrm{rank}(A) = d_{\mathrm{out}}$, $\Lambda : \mathbb{R}^{d_{\mathrm{in}}}
\to M_{\mathrm{out}}$ is globally $C^\infty$ diffeomorphic to the trivial bundle projection
$M_{\mathrm{out}} \times \mathbb{R}^{d_{\mathrm{in}} - d_{\mathrm{out}}} \to M_{\mathrm{out}}$,
hence a trivial topological fiber bundle. -/
theorem trivialSmoothFiberBundle_of_hasFullRank {d_in d_out : ℕ} (L : SmoothLayer d_in d_out)
    (hd : d_out ≤ d_in) (hrank : L.HasFullRank) :
    (∃ e : univOpen d_in ≃ₘ^∞⟮eucModel d_in,
          (eucModel d_out).prod (eucModel (d_in - d_out))⟯
        L.targetOpen × EuclideanSpace ℝ (Fin (d_in - d_out)),
      ∀ x : univOpen d_in, (e x).1 = L.evalOn (univOpen d_in) x) ∧
    IsHomeomorphicTrivialFiberBundle (EuclideanSpace ℝ (Fin (d_in - d_out)))
      (L.evalOn (univOpen d_in)) ∧
    Topology.IsTrivialFiberBundle (L.evalOn (univOpen d_in))
      (EuclideanSpace ℝ (Fin (d_in - d_out))) := by
  let T := L.linearMap
  have hsurj : Surjective T :=
    L.linearMap_surjective_iff.mpr ((L.hasFullRank_iff_surjective hd).mp hrank)
  obtain ⟨S, hTS⟩ :=
    LinearMap.exists_rightInverse_of_surjective T (LinearMap.range_eq_top.mpr hsurj)
  have hker_dim : Module.finrank ℝ (LinearMap.ker T) = d_in - d_out := by
    have hrk := LinearMap.finrank_range_add_finrank_ker T
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin] at hrk
    omega
  let eK : LinearMap.ker T ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (d_in - d_out)) :=
    LinearEquiv.ofFinrankEq (LinearMap.ker T) (EuclideanSpace ℝ (Fin (d_in - d_out)))
      (by rw [hker_dim, finrank_euclideanSpace_fin])
  let Kproj : EuclideanSpace ℝ (Fin d_in) →L[ℝ] EuclideanSpace ℝ (Fin (d_in - d_out)) :=
    (eK.toLinearMap.comp ((LinearMap.id - S.comp T).codRestrict (LinearMap.ker T) fun x ↦ by
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
        map_sub, sub_eq_zero]
      exact (LinearMap.congr_fun hTS (T x)).symm)).toContinuousLinearMap
  let Kemb : EuclideanSpace ℝ (Fin (d_in - d_out)) →L[ℝ] EuclideanSpace ℝ (Fin d_in) :=
    ((LinearMap.ker T).subtype.comp eK.symm.toLinearMap).toContinuousLinearMap
  let Sclm : EuclideanSpace ℝ (Fin d_out) →L[ℝ] EuclideanSpace ℝ (Fin d_in) :=
    S.toContinuousLinearMap
  let e : univOpen d_in ≃ₘ^∞⟮eucModel d_in,
      (eucModel d_out).prod (eucModel (d_in - d_out))⟯
      L.targetOpen × EuclideanSpace ℝ (Fin (d_in - d_out)) :=
    { toFun := fun x ↦ (L.evalOn (univOpen d_in) x, Kproj x.1)
      invFun := fun p ↦ ⟨Sclm (L.activation.symm p.1 - L.bias) + Kemb p.2, mem_univOpen _⟩
      left_inv := fun x ↦ Subtype.ext <| by
        have hact : L.activation.symm (L.evalOn (univOpen d_in) x) - L.bias = T x.1 := by
          rw [L.evalOn_apply, L.eval_apply, L.activation.symm_apply_apply,
            L.affineMap_eq_linearMap_add, add_sub_cancel_right]
          rfl
        have hK : Kemb (Kproj x.1) = x.1 - Sclm (T x.1) := by
          change (eK.symm (eK ⟨x.1 - S (T x.1), _⟩) : EuclideanSpace ℝ (Fin d_in)) = _
          rw [eK.symm_apply_apply]; rfl
        dsimp only; rw [hact, hK, add_sub_cancel]
      right_inv := fun ⟨w, z⟩ ↦ Prod.ext (by
        have hTK : T (Kemb z) = 0 := LinearMap.mem_ker.mp (eK.symm z).2
        have hTS' : T (Sclm (L.activation.symm w - L.bias)) = L.activation.symm w - L.bias :=
          LinearMap.congr_fun hTS _
        dsimp only
        rw [L.evalOn_apply, L.eval_apply, L.affineMap_eq_linearMap_add]
        have hTadd : L.linearMap.toContinuousLinearMap
            (Sclm (L.activation.symm w - L.bias) + Kemb z) = L.activation.symm w - L.bias := by
          change T (Sclm (L.activation.symm w - L.bias) + Kemb z) = _
          rw [map_add, hTS', hTK, add_zero]
        rw [hTadd, sub_add_cancel, L.activation.apply_symm_apply]) (by
        have hTK : T (Kemb z) = 0 := LinearMap.mem_ker.mp (eK.symm z).2
        have hTS' : T (Sclm (L.activation.symm w - L.bias)) = L.activation.symm w - L.bias :=
          LinearMap.congr_fun hTS _
        change eK ⟨(Sclm (L.activation.symm w - L.bias) + Kemb z) -
            S (T (Sclm (L.activation.symm w - L.bias) + Kemb z)), _⟩ = z
        have hsub : (Sclm (L.activation.symm w - L.bias) + Kemb z) -
            S (T (Sclm (L.activation.symm w - L.bias) + Kemb z)) = (eK.symm z).1 := by
          rw [map_add, hTS', hTK, add_zero]; change (Sclm _ + (eK.symm z).1) - Sclm _ = _; abel
        exact (congrArg eK (Subtype.ext hsub)).trans (eK.apply_symm_apply z))
      contMDiff_toFun :=
        (L.contMDiff_evalOn (univOpen d_in)).prodMk
          ((Kproj.contDiff.of_le le_top).contMDiff.comp contMDiff_subtype_val)
      contMDiff_invFun := by
        rw [← TauCeti.ContMDiff.subtypeVal_comp_iff (univOpen d_in)]
        have h1 : ContMDiff ((eucModel d_out).prod (eucModel (d_in - d_out)))
            (eucModel d_out) ∞
            (fun p : L.targetOpen × EuclideanSpace ℝ (Fin (d_in - d_out)) ↦
              L.activation.symm p.1 - L.bias) :=
          (L.activation.symm.contMDiff.comp contMDiff_fst).sub contMDiff_const
        have hS : ContMDiff (eucModel d_out) (eucModel d_in) ∞ Sclm :=
          (Sclm.contDiff.of_le le_top).contMDiff
        have hK : ContMDiff (eucModel (d_in - d_out)) (eucModel d_in) ∞ Kemb :=
          (Kemb.contDiff.of_le le_top).contMDiff
        exact (hS.comp h1).add (hK.comp contMDiff_snd) }
  exact ⟨⟨e, fun _ ↦ rfl⟩, ⟨e.toHomeomorph, fun _ ↦ rfl⟩, ⟨e.toHomeomorph, fun _ ↦ rfl⟩⟩

end SmoothLayer

/-- The punctured-disk-plus-upper-half-plane domain
$M_0 = \{(x, y) \in \mathbb{R}^2 \mid (0 < x^2 + y^2 < 4) \lor y > 0\}$ used to refute local
triviality of connected-fiber submersions between non-compact manifolds. -/
@[expose] def puncturedUpperDomain : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := { p : EuclideanSpace ℝ (Fin 2) |
    (0 < p 0 ^ 2 + p 1 ^ 2 ∧ p 0 ^ 2 + p 1 ^ 2 < 4) ∨ 0 < p 1 }
  is_open' :=
    (isOpen_Ioo.preimage (((PiLp.continuous_apply 2 _ 0).pow 2).add
      ((PiLp.continuous_apply 2 _ 1).pow 2))).union
      (isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ 1))

private theorem puncturedUpperDomain_sq_pos (p : puncturedUpperDomain) :
    0 < p.1 0 ^ 2 + p.1 1 ^ 2 := by
  rcases p.2 with ⟨hpos, _⟩ | hy
  · exact hpos
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy)

private theorem joined_segment_puncturedUpperDomain (a b : puncturedUpperDomain)
    (h : ∀ t ∈ Icc (0 : ℝ) 1,
      WithLp.toLp 2 ![(1 - t) * a.1 0 + t * b.1 0, (1 - t) * a.1 1 + t * b.1 1] ∈
        (puncturedUpperDomain : Set (EuclideanSpace ℝ (Fin 2)))) :
    Joined a b := by
  let f : unitInterval → puncturedUpperDomain := fun t ↦
    ⟨WithLp.toLp 2 ![(1 - (t : ℝ)) * a.1 0 + (t : ℝ) * b.1 0,
      (1 - (t : ℝ)) * a.1 1 + (t : ℝ) * b.1 1], h t.1 t.2⟩
  have hf : Continuous f :=
    continuous_induced_rng.mpr ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      fin_cases i <;>
        exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)))
  refine ⟨⟨⟨f, hf⟩, Subtype.ext ?_, Subtype.ext ?_⟩⟩ <;>
    (ext i; fin_cases i <;> simp [f])

instance instNonemptyPuncturedUpperDomain : Nonempty puncturedUpperDomain :=
  ⟨⟨WithLp.toLp 2 ![0, 1], Or.inr (by norm_num)⟩⟩

instance instConnectedSpacePuncturedUpperDomain : ConnectedSpace puncturedUpperDomain := by
  let p0 : puncturedUpperDomain := ⟨WithLp.toLp 2 ![0, 1], Or.inr (by norm_num)⟩
  have hp0_1 : p0.1 1 = 1 := by simp [p0]
  have hjoin_top : ∀ x : ℝ, (hx : (WithLp.toLp 2 ![x, 1]) ∈
      (puncturedUpperDomain : Set (EuclideanSpace ℝ (Fin 2)))) →
      Joined ⟨WithLp.toLp 2 ![x, 1], hx⟩ p0 := fun x hx ↦
    joined_segment_puncturedUpperDomain ⟨WithLp.toLp 2 ![x, 1], hx⟩ p0 fun t _ ↦ Or.inr (by
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hp0_1]; linarith)
  have hjoin : ∀ p : puncturedUpperDomain, Joined p p0 := fun p ↦ by
    by_cases hy : 0 < p.1 1
    · exact joined_segment_puncturedUpperDomain p p0 fun t ht ↦ Or.inr <| by
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; rw [hp0_1]
        rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · linarith
        · simpa only [mul_one] using add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht1) hy) ht.1
    · have hp_disk : 0 < p.1 0 ^ 2 + p.1 1 ^ 2 ∧ p.1 0 ^ 2 + p.1 1 ^ 2 < 4 :=
        p.2.resolve_right hy
      have hjoin_nonzero : ∀ q : puncturedUpperDomain, q.1 0 ≠ 0 →
          q.1 0 ^ 2 + q.1 1 ^ 2 < 4 → q.1 1 ≤ 0 → Joined q p0 := fun q hqx hq4 hqy ↦ by
        let qtop : puncturedUpperDomain := ⟨WithLp.toLp 2 ![q.1 0, 1], Or.inr (by norm_num)⟩
        refine Joined.trans (joined_segment_puncturedUpperDomain q qtop fun t ht ↦ ?_)
          (hjoin_top (q.1 0) qtop.2)
        change ((0 < _ ∧ _ < 4) ∨ 0 < _)
        set yt := (1 - t) * q.1 1 + t * (1 : ℝ)
        have hxt : (WithLp.toLp 2 ![(1 - t) * q.1 0 + t * qtop.1 0,
            (1 - t) * q.1 1 + t * qtop.1 1]) 0 = q.1 0 := by
          simp only [qtop, Matrix.cons_val_zero]; ring
        have hyt : (WithLp.toLp 2 ![(1 - t) * q.1 0 + t * qtop.1 0,
            (1 - t) * q.1 1 + t * qtop.1 1]) 1 = yt := by
          simp only [qtop, Matrix.cons_val_one, Matrix.cons_val_zero]; rfl
        rw [hxt, hyt]
        by_cases hyt_pos : 0 < yt
        · exact Or.inr hyt_pos
        · refine Or.inl ⟨add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hqx) (sq_nonneg _), ?_⟩
          have hyt_le : yt ≤ 0 := le_of_not_gt hyt_pos
          have hyt_ge : q.1 1 ≤ yt := by nlinarith [ht.1, ht.2, hqy]
          have hsq : yt ^ 2 ≤ q.1 1 ^ 2 := by nlinarith
          linarith
      by_cases hx0 : p.1 0 = 0
      · have hy_neg : p.1 1 < 0 := lt_of_le_of_ne (le_of_not_gt hy) fun hy0 ↦ by
          rw [hx0, hy0] at hp_disk; norm_num at hp_disk
        have hy2_lt : p.1 1 ^ 2 < 4 := by simpa [hx0] using hp_disk.2
        let qmid : puncturedUpperDomain :=
          ⟨WithLp.toLp 2 ![-p.1 1 / 2, 0], Or.inl <| by
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            exact ⟨by nlinarith [sq_pos_of_neg hy_neg], by nlinarith [hy2_lt]⟩⟩
        have h1 : Joined p qmid :=
          joined_segment_puncturedUpperDomain p qmid fun t ht ↦ Or.inl <| by
            simp only [qmid, Matrix.cons_val_zero, Matrix.cons_val_one, hx0]
            have hc_lo : (1 / 5 : ℝ) ≤ t ^ 2 / 4 + (1 - t) ^ 2 := by
              nlinarith [sq_nonneg (t - 4 / 5)]
            have hc_hi : t ^ 2 / 4 + (1 - t) ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
            have hval : ((1 - t) * 0 + t * (-p.1 1 / 2)) ^ 2 +
                ((1 - t) * p.1 1 + t * 0) ^ 2 =
                (t ^ 2 / 4 + (1 - t) ^ 2) * p.1 1 ^ 2 := by ring
            rw [hval]
            exact ⟨mul_pos (by linarith) (sq_pos_of_neg hy_neg),
              by nlinarith [sq_pos_of_neg hy_neg]⟩
        exact h1.trans (hjoin_nonzero qmid (by simp [qmid]; linarith)
          (by simp [qmid]; nlinarith [hy2_lt]) (by simp [qmid]))
      · exact hjoin_nonzero p hx0 hp_disk.2 (le_of_not_gt hy)
  have : PathConnectedSpace puncturedUpperDomain :=
    ⟨⟨p0⟩, fun x y ↦ (hjoin x).trans (hjoin y).symm⟩
  exact inferInstance

/-- Squared-radius submersion $(x, y) \mapsto x^2 + y^2$ from `puncturedUpperDomain` to
$(0, \infty)$. -/
def puncturedDiskSqMap (p : puncturedUpperDomain) : openPositiveOrthant 1 :=
  ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ p.1 0 ^ 2 + p.1 1 ^ 2),
    fun _ ↦ puncturedUpperDomain_sq_pos p⟩

theorem contMDiff_puncturedDiskSqMap :
    ContMDiff (eucModel 2) (eucModel 1) ∞ puncturedDiskSqMap := by
  rw [← TauCeti.ContMDiff.subtypeVal_comp_iff (openPositiveOrthant 1)]
  change ContMDiff (eucModel 2) (eucModel 1) ∞
    ((fun v : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 (fun _ : Fin 1 ↦ v 0 ^ 2 + v 1 ^ 2)) ∘ Subtype.val)
  have hcd : ContDiff ℝ ∞
      (fun v : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ v 0 ^ 2 + v 1 ^ 2)) := by
    rw [contDiff_piLp]
    intro _
    exact ((contDiff_piLp_apply (p := 2) (i := (0 : Fin 2))).pow 2).add
      ((contDiff_piLp_apply (p := 2) (i := (1 : Fin 2))).pow 2)
  exact hcd.contMDiff.comp contMDiff_subtype_val

theorem isSubmersion_puncturedDiskSqMap :
    Manifold.IsSubmersion (eucModel 2) (eucModel 1) ∞ puncturedDiskSqMap := by
  rw [isSubmersion_eucModel_iff_surjective_mfderiv contMDiff_puncturedDiskSqMap]
  intro p
  let sqAmbient : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
    fun v ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ v 0 ^ 2 + v 1 ^ 2)
  let proj : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun j ↦ EuclideanSpace.proj j
  have h0 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0 ^ 2)
      ((2 * p.1 0) • proj 0) p.1 := by
    simpa [proj, mul_comm] using ((proj 0).hasFDerivAt (x := p.1)).pow 2
  have h1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1 ^ 2)
      ((2 * p.1 1) • proj 1) p.1 := by
    simpa [proj, mul_comm] using ((proj 1).hasFDerivAt (x := p.1)).pow 2
  have hpi : HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin 2) ↦ fun _ : Fin 1 ↦ v 0 ^ 2 + v 1 ^ 2)
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦
        (2 * p.1 0) • proj 0 + (2 * p.1 1) • proj 1) p.1 :=
    hasFDerivAt_pi.mpr fun _ ↦ h0.add h1
  have hL_fderiv : HasFDerivAt sqAmbient
      ((EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun _ : Fin 1 ↦
          (2 * p.1 0) • proj 0 + (2 * p.1 1) • proj 1)) p.1 :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.hasFDerivAt.comp p.1 hpi
  have hL_surj : Surjective (mfderiv (eucModel 2) (eucModel 1) sqAmbient p.1) := by
    rw [mfderiv_eq_fderiv, hL_fderiv.fderiv]
    intro w
    let w' : EuclideanSpace ℝ (Fin 1) := NormedSpace.fromTangentSpace (sqAmbient p.1) w
    have hpos := puncturedUpperDomain_sq_pos p
    by_cases hx : p.1 0 = 0
    · have hy : p.1 1 ≠ 0 := fun hy0 ↦ by rw [hx, hy0] at hpos; norm_num at hpos
      refine ⟨(NormedSpace.fromTangentSpace p.1).symm
        (WithLp.toLp 2 ![0, w' 0 / (2 * p.1 1)]), ?_⟩
      apply (NormedSpace.fromTangentSpace (sqAmbient p.1)).injective
      ext i; fin_cases i
      change _ = w' 0
      simp [proj]
      field_simp
    · refine ⟨(NormedSpace.fromTangentSpace p.1).symm
        (WithLp.toLp 2 ![w' 0 / (2 * p.1 0), 0]), ?_⟩
      apply (NormedSpace.fromTangentSpace (sqAmbient p.1)).injective
      ext i; fin_cases i
      change _ = w' 0
      simp [proj]
      field_simp
  have hinj_cod : Injective (mfderiv (eucModel 1) (eucModel 1)
      (Subtype.val : openPositiveOrthant 1 → EuclideanSpace ℝ (Fin 1))
      (puncturedDiskSqMap p)) :=
    (Manifold.IsImmersion.of_opens (n := ∞) (openPositiveOrthant 1)).mfderiv_injective (by simp) _
  have hsurj_dom : Surjective (mfderiv (eucModel 2) (eucModel 2)
      (Subtype.val : puncturedUpperDomain → EuclideanSpace ℝ (Fin 2)) p) :=
    ((TauCeti.isLocalDiffeomorph_subtype_val (I := eucModel 2) (n := ∞)
      (U := puncturedUpperDomain) p).isInvertible_mfderiv (by simp)).surjective
  have hval1 : ContMDiff (eucModel 1) (eucModel 1) ∞
      (Subtype.val : openPositiveOrthant 1 → EuclideanSpace ℝ (Fin 1)) := contMDiff_subtype_val
  have hval2 : ContMDiff (eucModel 2) (eucModel 2) ∞
      (Subtype.val : puncturedUpperDomain → EuclideanSpace ℝ (Fin 2)) := contMDiff_subtype_val
  have hcomp_eq :
      (mfderiv (eucModel 1) (eucModel 1)
        (Subtype.val : openPositiveOrthant 1 → EuclideanSpace ℝ (Fin 1))
        (puncturedDiskSqMap p)).comp
        (mfderiv (eucModel 2) (eucModel 1) puncturedDiskSqMap p) =
      (mfderiv (eucModel 2) (eucModel 1) sqAmbient p.1).comp
        (mfderiv (eucModel 2) (eucModel 2)
          (Subtype.val : puncturedUpperDomain → EuclideanSpace ℝ (Fin 2)) p) := by
    have hfun : (Subtype.val : openPositiveOrthant 1 → EuclideanSpace ℝ (Fin 1)) ∘
        puncturedDiskSqMap = sqAmbient ∘ Subtype.val := rfl
    rw [← mfderiv_comp p ((hval1 _).mdifferentiableAt (by simp))
      ((contMDiff_puncturedDiskSqMap p).mdifferentiableAt (by simp)), hfun,
      mfderiv_comp p hL_fderiv.differentiableAt.mdifferentiableAt
        ((hval2 p).mdifferentiableAt (by simp))]
  intro u
  obtain ⟨v, hv⟩ := (hL_surj.comp hsurj_dom)
    (mfderiv (eucModel 1) (eucModel 1)
      (Subtype.val : openPositiveOrthant 1 → EuclideanSpace ℝ (Fin 1))
      (puncturedDiskSqMap p) u)
  exact ⟨v, hinj_cod (by simpa only [ContinuousLinearMap.coe_comp, comp_apply] using
    (DFunLike.congr_fun hcomp_eq v).trans hv)⟩

/-- Dimension function `0 ↦ 2`, `1 ↦ 1` for `puncturedDiskSubmersionChain`. -/
@[expose] def puncturedDim (k : Fin 2) : ℕ :=
  match k.1 with
  | 0 => 2
  | _ => 1

/-- Open-subset family for `puncturedDiskSubmersionChain`. -/
@[expose] def puncturedChainOpens (k : Fin 2) :
    TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (puncturedDim k))) :=
  match k with
  | ⟨0, _⟩ => puncturedUpperDomain
  | ⟨1, _⟩ => openPositiveOrthant 1

instance instConnectedPuncturedChainOpens (k : Fin 2) :
    ConnectedSpace (puncturedChainOpens k) :=
  match k with
  | ⟨0, _⟩ => instConnectedSpacePuncturedUpperDomain
  | ⟨1, _⟩ => instConnectedOpenPositiveOrthant 1

/-- Counterexample chain $M_0 \xrightarrow{\Lambda_1} M_1$ with
$M_0 = \{(x, y) \mid (0 < x^2 + y^2 < 4) \lor y > 0\}$, $M_1 = (0, \infty)$, and
$\Lambda_1(x, y) = x^2 + y^2$. -/
@[expose] def puncturedDiskSubmersionChain : ManifoldChain 1 where
  dim := puncturedDim
  manifold k := puncturedChainOpens k
  layer
    | ⟨0, _⟩ => puncturedDiskSqMap
  contMDiff_layer
    | ⟨0, _⟩ => contMDiff_puncturedDiskSqMap
  outputMetric := opensEuclideanMetric (openPositiveOrthant 1)

private theorem puncturedDiskSubmersionChain_tailMap_zero :
    ∀ x : puncturedUpperDomain,
      (puncturedDiskSubmersionChain.tailMap 0 x : openPositiveOrthant 1) =
        puncturedDiskSqMap x := by
  intro x
  have heq : (puncturedDiskSubmersionChain.tailMap 0 :
      puncturedUpperDomain → openPositiveOrthant 1) =
      puncturedDiskSubmersionChain.layer 0 := by
    change puncturedDiskSubmersionChain.tailMap (0 : Fin 1).castSucc = _
    rw [ManifoldChain.tailMap_castSucc, ← puncturedDiskSubmersionChain.tailMap_succ_comp_layer 0]
    change (puncturedDiskSubmersionChain.tailMap (Fin.last 1) ∘
      puncturedDiskSubmersionChain.layer 0) = puncturedDiskSubmersionChain.layer 0
    rw [ManifoldChain.tailMap_last, Function.id_comp]
  exact congrFun heq x

/-- `puncturedDiskSubmersionChain` satisfies Assumption 2. -/
theorem puncturedDiskSubmersionChain_satisfiesAssumption2 :
    puncturedDiskSubmersionChain.SatisfiesAssumption2 := by
  rw [ManifoldChain.satisfiesAssumption2_iff]
  intro i; fin_cases i
  exact ⟨fun h ↦ absurd h (by decide), fun _ ↦ isSubmersion_puncturedDiskSqMap⟩

/-- The tail map $\mathcal{N}_0$ of `puncturedDiskSubmersionChain` is surjective onto $(0, \infty)$.
-/
theorem puncturedDiskSubmersionChain_surjective_tailMap :
    Surjective (puncturedDiskSubmersionChain.tailMap 0) := by
  intro y
  let y₁ : openPositiveOrthant 1 := y
  have hy : 0 < y₁.1 0 := y₁.2 0
  have hr : 0 < √(y₁.1 0) := Real.sqrt_pos.mpr hy
  refine ⟨(⟨WithLp.toLp 2 ![0, √(y₁.1 0)], Or.inr (by simpa using hr)⟩ : puncturedUpperDomain), ?_⟩
  change (puncturedDiskSubmersionChain.tailMap 0
    (⟨WithLp.toLp 2 ![0, √(y₁.1 0)], _⟩ : puncturedUpperDomain) : openPositiveOrthant 1) = y₁
  rw [puncturedDiskSubmersionChain_tailMap_zero]
  apply Subtype.ext; ext i; fin_cases i
  change 0 ^ 2 + (√(y₁.1 0)) ^ 2 = y₁.1 0
  rw [sq_eq_zero_iff.mpr rfl, zero_add, Real.sq_sqrt hy.le]

/-- Every fiber of `puncturedDiskSubmersionChain.tailMap 0` is preconnected. -/
theorem puncturedDiskSubmersionChain_preconnected_fibers
    (a : puncturedDiskSubmersionChain.manifold (Fin.last 1)) :
    IsPreconnected (puncturedDiskSubmersionChain.tailMap 0 ⁻¹' {a}) := by
  let a₁ : openPositiveOrthant 1 := a
  have hfun : (puncturedDiskSubmersionChain.tailMap 0 :
      puncturedUpperDomain → openPositiveOrthant 1) = puncturedDiskSqMap :=
    funext puncturedDiskSubmersionChain_tailMap_zero
  change IsPreconnected
    ((puncturedDiskSubmersionChain.tailMap 0 : puncturedUpperDomain → openPositiveOrthant 1) ⁻¹'
      {a₁})
  rw [hfun]
  let c : ℝ := a₁.1 0
  have hc : 0 < c := a₁.2 0
  let r : ℝ := √c
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hc
  have hr_sq : r ^ 2 = c := Real.sq_sqrt hc.le
  have hmem_fib : ∀ (p : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ puncturedUpperDomain)
      (hsq : p 0 ^ 2 + p 1 ^ 2 = c),
      (⟨p, hp⟩ : puncturedUpperDomain) ∈ puncturedDiskSqMap ⁻¹' {a₁} := fun p hp hsq ↦ by
    rw [mem_preimage, mem_singleton_iff]; ext i; fin_cases i; exact hsq
  have hfib_eq : ∀ p : puncturedUpperDomain, p ∈ puncturedDiskSqMap ⁻¹' {a₁} →
      p.1 0 ^ 2 + p.1 1 ^ 2 = c := fun p hp ↦
    congrArg (fun z : openPositiveOrthant 1 ↦ z.1 0) hp
  have hpc : IsPathConnected (puncturedDiskSqMap ⁻¹' {a₁}) := by
    by_cases hc4 : c < 4
    · let pbase : puncturedUpperDomain :=
        ⟨WithLp.toLp 2 ![r, 0], Or.inl ⟨by simpa [hr_sq] using hc, by simpa [hr_sq] using hc4⟩⟩
      refine ⟨pbase, hmem_fib _ pbase.2 (by simp [pbase, hr_sq]), fun {p} hp ↦ ?_⟩
      have hp_sq : p.1 0 ^ 2 + p.1 1 ^ 2 = c := hfib_eq p hp
      have hx_le : |p.1 0| ≤ r := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (p.1 1)])
      let sgn : ℝ := if 0 ≤ p.1 1 then 1 else -1
      have hsgn2 : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
      have hu_sq_le : ∀ t : unitInterval, ((1 - (t : ℝ)) * p.1 0 + (t : ℝ) * r) ^ 2 ≤ c :=
        fun t ↦ by
          have h1 : |(1 - (t : ℝ)) * p.1 0 + (t : ℝ) * r| ≤
              (1 - (t : ℝ)) * |p.1 0| + (t : ℝ) * |r| :=
            (abs_add_le _ _).trans (by
              rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr t.2.2), abs_of_nonneg t.2.1])
          have h2 : |(1 - (t : ℝ)) * p.1 0 + (t : ℝ) * r| ≤ r := by
            nlinarith [abs_of_pos hr_pos, t.2.1, t.2.2]
          have h3 : ((1 - (t : ℝ)) * p.1 0 + (t : ℝ) * r) ^ 2 ≤ r ^ 2 :=
            sq_le_sq.mpr (by rwa [abs_of_pos hr_pos])
          linarith [hr_sq]
      let γ : unitInterval → puncturedUpperDomain := fun t ↦
        let u := (1 - (t : ℝ)) * p.1 0 + (t : ℝ) * r
        ⟨WithLp.toLp 2 ![u, sgn * √(c - u ^ 2)], Or.inl <| by
          have hsum : u ^ 2 + (sgn * √(c - u ^ 2)) ^ 2 = c := by
            rw [mul_pow, hsgn2, one_mul, Real.sq_sqrt (sub_nonneg.mpr (hu_sq_le t))]; ring
          simpa [hsum] using ⟨hc, hc4⟩⟩
      have hγ_cont : Continuous γ :=
        continuous_induced_rng.mpr ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
          have hu : Continuous fun t : unitInterval ↦ (1 - (t : ℝ)) * p.1 0 + (t : ℝ) * r :=
            ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
              (continuous_subtype_val.mul continuous_const)
          fin_cases i
          · exact hu
          · exact continuous_const.mul (continuous_const.sub (hu.pow 2)).sqrt))
      refine JoinedIn.symm ⟨⟨⟨γ, hγ_cont⟩, Subtype.ext ?_, Subtype.ext ?_⟩, fun t ↦ hmem_fib _ _ ?_⟩
      · ext i; fin_cases i
        · simp [γ]
        · simp only [γ, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
          rw [show c - p.1 0 ^ 2 = p.1 1 ^ 2 by linarith, Real.sqrt_sq_eq_abs]
          dsimp [sgn]; split_ifs with hy0
          · rw [one_mul, abs_of_nonneg hy0]
          · rw [abs_of_neg (lt_of_not_ge hy0)]; ring
      · ext i; fin_cases i
        · simp [γ, pbase]
        · simp [γ, pbase, hr_sq]
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [mul_pow, hsgn2, one_mul, Real.sq_sqrt (sub_nonneg.mpr (hu_sq_le t))]; ring
    · have hc_ge4 : 4 ≤ c := le_of_not_gt hc4
      let pbase : puncturedUpperDomain := ⟨WithLp.toLp 2 ![0, r], Or.inr hr_pos⟩
      refine ⟨pbase, hmem_fib _ pbase.2 (by simp [pbase, hr_sq]), fun {p} hp ↦ ?_⟩
      have hp_sq : p.1 0 ^ 2 + p.1 1 ^ 2 = c := hfib_eq p hp
      have hp_y_pos : 0 < p.1 1 := p.2.resolve_left (fun h ↦ by linarith)
      have hx_lt : |p.1 0| < r := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [sq_pos_of_pos hp_y_pos])
      have hu_sq_lt : ∀ t : unitInterval, ((1 - (t : ℝ)) * p.1 0) ^ 2 < c := fun t ↦ by
        have h1 : |(1 - (t : ℝ)) * p.1 0| < r := by
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr t.2.2)]
          nlinarith [t.2.1, t.2.2, abs_nonneg (p.1 0)]
        have h2 : ((1 - (t : ℝ)) * p.1 0) ^ 2 < r ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hr_pos])
        linarith [hr_sq]
      let γ : unitInterval → puncturedUpperDomain := fun t ↦
        let u := (1 - (t : ℝ)) * p.1 0
        ⟨WithLp.toLp 2 ![u, √(c - u ^ 2)], Or.inr (Real.sqrt_pos.mpr (sub_pos.mpr (hu_sq_lt t)))⟩
      have hγ_cont : Continuous γ :=
        continuous_induced_rng.mpr ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
          have hu : Continuous fun t : unitInterval ↦ (1 - (t : ℝ)) * p.1 0 :=
            (continuous_const.sub continuous_subtype_val).mul continuous_const
          fin_cases i
          · exact hu
          · exact (continuous_const.sub (hu.pow 2)).sqrt))
      refine JoinedIn.symm ⟨⟨⟨γ, hγ_cont⟩, Subtype.ext ?_, Subtype.ext ?_⟩, fun t ↦ hmem_fib _ _ ?_⟩
      · ext i; fin_cases i
        · simp [γ]
        · simp only [γ, Set.Icc.coe_zero, sub_zero, one_mul]
          rw [show c - p.1 0 ^ 2 = p.1 1 ^ 2 by linarith, Real.sqrt_sq hp_y_pos.le]; rfl
      · ext i; fin_cases i
        · simp [γ, pbase]
        · simp [γ, pbase, r]
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [Real.sq_sqrt (sub_pos.mpr (hu_sq_lt t)).le]; ring
  exact hpc.isConnected.isPreconnected

private def fiberHomeomorphOfTrivial {E B F : Type*} [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace F] {p : E → B} {U : Set B}
    (htriv : Topology.IsTrivialFiberBundle (fun x : p ⁻¹' U ↦ (⟨p x.1, x.2⟩ : U)) F)
    {b : B} (hb : b ∈ U) :
    (p ⁻¹' {b}) ≃ₜ F :=
  let e := htriv.choose
  have he : ∀ x : p ⁻¹' U, (e x).1 = ⟨p x.1, x.2⟩ := htriv.choose_spec
  have hmemU : ∀ x : p ⁻¹' {b}, p x.1 ∈ U := fun x ↦ by
    have hx : p x.1 = b := x.2
    rw [hx]
    exact hb
  { toFun := fun x ↦ (e ⟨x.1, hmemU x⟩).2
    invFun := fun f ↦ ⟨(e.symm (⟨b, hb⟩, f)).1, by
      rw [mem_preimage, mem_singleton_iff]
      have h1 := he (e.symm (⟨b, hb⟩, f))
      rw [e.apply_symm_apply] at h1
      exact congrArg Subtype.val h1.symm⟩
    left_inv := fun x ↦ Subtype.ext <| by
      have h1 : (e ⟨x.1, hmemU x⟩).1 = ⟨b, hb⟩ :=
        (he ⟨x.1, hmemU x⟩).trans (Subtype.ext x.2)
      have h2 : (⟨b, hb⟩, (e ⟨x.1, hmemU x⟩).2) = e ⟨x.1, hmemU x⟩ :=
        Prod.ext h1.symm rfl
      dsimp only
      rw [h2, e.symm_apply_apply]
    right_inv := fun f ↦ by
      change (e ⟨(e.symm (⟨b, hb⟩, f)).1, _⟩).2 = f
      have hsub : (⟨(e.symm (⟨b, hb⟩, f)).1, _⟩ : p ⁻¹' U) = e.symm (⟨b, hb⟩, f) :=
        Subtype.ext rfl
      rw [hsub, e.apply_symm_apply]
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

/-- **Sharpness counterexample to Lemma 1** (`\label{prop:vertical_integrable}`): even for a
`ManifoldChain 1` satisfying Assumption 2 whose tail map $\mathcal{N}_0 : M_0 \to M_1$ is a
surjective $C^\infty$ submersion with path-connected fibers (so $M_0 / {\sim_0} \simeq M_1$ is a
Hausdorff $C^\infty$ quotient manifold), $\pi_0 : M_0 \to M_0 / {\sim_0}$ need **not** be a
locally trivial topological fiber bundle for any typical fiber $F$. -/
theorem puncturedDiskSubmersionChain_not_isLocallyTrivialFiberBundle :
    puncturedDiskSubmersionChain.SatisfiesAssumption2 ∧
    Manifold.IsSubmersion
      (eucModel (puncturedDiskSubmersionChain.dim 0))
      (eucModel (puncturedDiskSubmersionChain.dim (Fin.last 1))) ∞
      (puncturedDiskSubmersionChain.tailMap 0) ∧
    Surjective (puncturedDiskSubmersionChain.tailMap 0) ∧
    (∀ a : puncturedDiskSubmersionChain.manifold (Fin.last 1),
      IsPreconnected (puncturedDiskSubmersionChain.tailMap 0 ⁻¹' {a})) ∧
    Manifold.HasQuotientManifoldStructure (eucModel (puncturedDiskSubmersionChain.dim 0)) ∞
      (puncturedDiskSubmersionChain.indistinguishableSetoid 0)
      (puncturedDiskSubmersionChain.dim (Fin.last 1)) ∧
    ∀ F : Type*, [TopologicalSpace F] →
      ¬ Topology.IsLocallyTrivialFiberBundle
        (puncturedDiskSubmersionChain.metricQuotientMk 0) F := by
  have hsub : Manifold.IsSubmersion
      (eucModel (puncturedDiskSubmersionChain.dim 0))
      (eucModel (puncturedDiskSubmersionChain.dim (Fin.last 1))) ∞
      (puncturedDiskSubmersionChain.tailMap 0) :=
    puncturedDiskSubmersionChain.isSubmersion_tailMap
      puncturedDiskSubmersionChain_satisfiesAssumption2
      (fun m ↦ by fin_cases m; decide) 0
  have hsurj := puncturedDiskSubmersionChain_surjective_tailMap
  have hconn := puncturedDiskSubmersionChain_preconnected_fibers
  have hgod :=
    puncturedDiskSubmersionChain.hasQuotientManifoldStructure_metricQuotient_of_isSubmersion
      0 hsub hconn
  refine ⟨puncturedDiskSubmersionChain_satisfiesAssumption2, hsub, hsurj, hconn, hgod,
    fun F _ hloc ↦ ?_⟩
  let eQ := puncturedDiskSubmersionChain.metricQuotientHomeomorph_of_isSubmersion 0 hsub hconn hsurj
  have hloc_tail : Topology.IsLocallyTrivialFiberBundle
      (puncturedDiskSubmersionChain.tailMap 0) F := by
    have hcomp : (eQ ∘ puncturedDiskSubmersionChain.metricQuotientMk 0) =
        puncturedDiskSubmersionChain.tailMap 0 := by
      ext x
      change eQ (puncturedDiskSubmersionChain.metricQuotientMk 0 x) = _
      rw [puncturedDiskSubmersionChain.metricQuotientHomeomorph_of_isSubmersion_apply,
        puncturedDiskSubmersionChain.tailDescentMetricQuotient_mk]
    rw [← hcomp]
    exact hloc.homeomorph_comp eQ
  have hloc_sq : Topology.IsLocallyTrivialFiberBundle puncturedDiskSqMap F := by
    have hfn : (puncturedDiskSubmersionChain.tailMap 0 :
        puncturedUpperDomain → openPositiveOrthant 1) = puncturedDiskSqMap :=
      funext puncturedDiskSubmersionChain_tailMap_zero
    change Topology.IsLocallyTrivialFiberBundle
      (puncturedDiskSubmersionChain.tailMap 0 : puncturedUpperDomain → openPositiveOrthant 1) F
      at hloc_tail
    rwa [hfn] at hloc_tail
  let b4 : openPositiveOrthant 1 := ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (4 : ℝ)),
    fun _ ↦ by change (0 : ℝ) < 4; norm_num⟩
  obtain ⟨U, hUo, hb4U, htriv⟩ := hloc_sq.2 b4
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo b4 hb4U
  let δ : ℝ := min (ε / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hε) zero_lt_one
  have hδ_le : δ ≤ 1 := min_le_right _ _
  have hδ_lt : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  let c : ℝ := 4 - δ
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hc_lt4 : c < 4 := by dsimp [c]; linarith
  let bc : openPositiveOrthant 1 := ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ c),
    fun _ ↦ by change 0 < c; exact hc_pos⟩
  have hbcU : bc ∈ U := by
    apply hball
    change ‖bc.1 - b4.1‖ < ε
    rw [← Real.sqrt_sq (norm_nonneg (bc.1 - b4.1)), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, bc, b4]
    rw [Real.sqrt_sq_eq_abs, abs_of_neg (by dsimp [c]; linarith)]
    linarith
  let φ : (puncturedDiskSqMap ⁻¹' {b4}) ≃ₜ (puncturedDiskSqMap ⁻¹' {bc}) :=
    (fiberHomeomorphOfTrivial htriv hb4U).trans (fiberHomeomorphOfTrivial htriv hbcU).symm
  have hcomp_c : CompactSpace (puncturedDiskSqMap ⁻¹' {bc}) := by
    let incl : (puncturedDiskSqMap ⁻¹' {bc}) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x.1.1
    have himb : Topology.IsEmbedding incl :=
      Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
    have hrange : Set.range incl =
        { v : EuclideanSpace ℝ (Fin 2) | v 0 ^ 2 + v 1 ^ 2 = c } := by
      ext v; constructor
      · rintro ⟨⟨⟨v, hv⟩, hmem⟩, rfl⟩
        exact congrArg (fun z : openPositiveOrthant 1 ↦ z.1 0) hmem
      · intro hv
        refine ⟨⟨⟨v, Or.inl ⟨hv ▸ hc_pos, hv ▸ hc_lt4⟩⟩, ?_⟩, rfl⟩
        rw [mem_preimage, mem_singleton_iff]; ext i; fin_cases i; exact hv
    have hclosed : IsClosed (Set.range incl) := by
      rw [hrange]
      exact isClosed_eq (((PiLp.continuous_apply 2 _ 0).pow 2).add
        ((PiLp.continuous_apply 2 _ 1).pow 2)) continuous_const
    have hsub_ball : Set.range incl ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) √c := by
      intro v hv
      rw [hrange, Set.mem_ofPred_eq] at hv
      rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg v),
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, hv, le_rfl]
    rw [← isCompact_univ_iff, himb.isCompact_iff, Set.image_univ]
    exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) √c).of_isClosed_subset
      hclosed hsub_ball
  have hcomp_4 : CompactSpace (puncturedDiskSqMap ⁻¹' {b4}) := φ.symm.compactSpace
  let coord0 : (puncturedDiskSqMap ⁻¹' {b4}) → ℝ := fun x ↦ x.1.1 0
  have hcoord_cont : Continuous coord0 :=
    (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_subtype_val)
  have hcoord_range : Set.range coord0 = Set.Ioo (-2 : ℝ) 2 := by
    ext t; constructor
    · rintro ⟨⟨⟨v, hv⟩, hmem⟩, rfl⟩
      have hsq : v 0 ^ 2 + v 1 ^ 2 = 4 :=
        congrArg (fun z : openPositiveOrthant 1 ↦ z.1 0) hmem
      have hy_pos : 0 < v 1 := hv.resolve_left (fun h ↦ by linarith)
      have hx2 : v 0 ^ 2 < 4 := by linarith [sq_pos_of_pos hy_pos]
      exact ⟨by nlinarith, by nlinarith⟩
    · intro ht
      have hy_pos : 0 < √(4 - t ^ 2) := Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])
      refine ⟨⟨⟨WithLp.toLp 2 ![t, √(4 - t ^ 2)], Or.inr (by simpa using hy_pos)⟩, ?_⟩, rfl⟩
      rw [mem_preimage, mem_singleton_iff]; ext i; fin_cases i
      change t ^ 2 + (√(4 - t ^ 2)) ^ 2 = 4
      rw [Real.sq_sqrt (by nlinarith [ht.1, ht.2])]; ring
  have hclosed_Ioo : IsClosed (Set.Ioo (-2 : ℝ) 2) := by
    rw [← hcoord_range]; exact (isCompact_range hcoord_cont).isClosed
  have h2_mem : (2 : ℝ) ∈ Set.Ioo (-2 : ℝ) 2 := by
    rw [← hclosed_Ioo.closure_eq, closure_Ioo (by norm_num : (-2 : ℝ) ≠ 2)]
    exact ⟨by norm_num, le_rfl⟩
  linarith [h2_mem.2]

end Papers.arxiv_2201_09656
