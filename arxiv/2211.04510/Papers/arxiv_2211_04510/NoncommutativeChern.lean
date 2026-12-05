module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruihua Fan, Pengfei Zhang, Yingfei Gu,
   "Generalized Real-space Chern Number Formula and Entanglement Hamiltonian", arXiv:2211.04510
   (v1), https://arxiv.org/abs/2211.04510, DOI: https://doi.org/10.21468/SciPostPhys.15.6.249.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04510.SmoothRampChern
public import Papers.arxiv_2211_04510.PolarStokes
import Papers.arxiv_2211_04510.ExpDecayOperators
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Lattice Translation Invariance and Shifted Smooth Ramp Commutators (Appendix B)

Formalizes lattice translation operators $T_v$, translation invariance of Kitaev's real-space
Chern number $\nu(T_{-v} P T_v) = \nu(P)$, and translation invariance of smooth ramp commutators
(Eqs. B.4–B.5) of Fan, Zhang, and Gu (`arXiv:2211.04510v1`). These form the foundation for the
patch-grid expansion and smooth noncommutative Chern limits in `SmoothChernLimit`.

## Main declarations

- `latticeShiftOp`, `latticeShiftOp_siteBasis`: unitary lattice shift operators $T_v$ on
  $\ell^2(\mathbb{Z}^2 \times \sigma, \mathbb{C})$.
- `GappedProjector.translate`, `realSpaceChern_translate`: lattice translation invariance of
  Kitaev's real-space Chern number.
- `shiftedSmoothRamp_commutator_eq_chern`: shifted smooth ramp commutator identity
  (Eqs. B.4–B.5).

## Source correspondence

`main.tex`, Section 2.2 & Appendix B
(, Eqs. B.4–B.5).
-/

public section

noncomputable section

open Complex Filter Topology InnerProductSpace MeasureTheory
open scoped ENNReal NNReal InnerProductSpace lp

namespace Papers.arxiv_2211_04510

/-! ### Section 1: Lattice translation invariance and shifted smooth ramps (Eqs. B.4–B.5) -/

section LatticeTranslation

private def shiftSite {σ : Type*} (v : ℤ × ℤ) (j : LatticeSite σ) : LatticeSite σ :=
  ((j.1.1 + v.1, j.1.2 + v.2), j.2)

private def shiftSiteEquiv {σ : Type*} (v : ℤ × ℤ) : LatticeSite σ ≃ LatticeSite σ where
  toFun := shiftSite v
  invFun := shiftSite (-v)
  left_inv j := by ext <;> simp [shiftSite]
  right_inv j := by ext <;> simp [shiftSite]

private lemma memℓp_shift {σ : Type*} (v : ℤ × ℤ) (ψ : lp (fun _ : LatticeSite σ ↦ ℂ) 2) :
    Memℓp (fun j : LatticeSite σ ↦ ψ (shiftSite (-v) j)) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have h := (shiftSiteEquiv (-v)).summable_iff.mpr (ψ.2.summable (by norm_num))
  simpa [shiftSiteEquiv, Function.comp_def] using h

private def shiftLpOp {σ : Type*} (v : ℤ × ℤ) :
    lp (fun _ : LatticeSite σ ↦ ℂ) 2 →L[ℂ] lp (fun _ : LatticeSite σ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ⟨fun j ↦ ψ (shiftSite (-v) j), memℓp_shift v ψ⟩
      map_add' := fun _ _ ↦ by ext j; simp only [lp.coeFn_add, Pi.add_apply]
      map_smul' := fun _ _ ↦ by ext j; simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply] }
    1 fun ψ ↦ by
      rw [one_mul, lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
      have hts := (shiftSiteEquiv (-v)).tsum_eq fun j : LatticeSite σ ↦ ‖ψ j‖ ^ (2 : ℝ)
      simp only [ENNReal.toReal_ofNat]
      change (∑' j : LatticeSite σ, ‖ψ (shiftSiteEquiv (-v) j)‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) ≤ _
      rw [hts]

/-- Unitary lattice translation operator $T_v$ on $\ell^2(\mathbb{Z}^2 \times \sigma, \mathbb{C})$
mapping $|(x, y), a\rangle \mapsto |(x + v_x, y + v_y), a\rangle$. -/
def latticeShiftOp {σ : Type*} (v : ℤ × ℤ) :
    SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
  ((siteHilbertBasis σ).repr.symm.toLinearIsometry.toContinuousLinearMap).comp
    ((shiftLpOp v).comp (siteHilbertBasis σ).repr.toLinearIsometry.toContinuousLinearMap)

theorem latticeShiftOp_siteBasis {σ : Type*} (v : ℤ × ℤ) (j : LatticeSite σ) :
    latticeShiftOp v (siteBasis j) = siteBasis ((j.1.1 + v.1, j.1.2 + v.2), j.2) := by
  classical
  refine (siteHilbertBasis σ).repr.injective ?_
  have hL : (siteHilbertBasis σ).repr (latticeShiftOp v (siteBasis j)) =
      shiftLpOp v ((siteHilbertBasis σ).repr (siteBasis j)) := by
    rw [latticeShiftOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    exact (siteHilbertBasis σ).repr.apply_symm_apply _
  rw [hL]
  ext k
  change ((siteHilbertBasis σ).repr (siteBasis j)) (shiftSite (-v) k) =
    ((siteHilbertBasis σ).repr (siteBasis ((j.1.1 + v.1, j.1.2 + v.2), j.2))) k
  rw [(siteHilbertBasis σ).repr_apply_apply, (siteHilbertBasis σ).repr_apply_apply]
  simp only [siteHilbertBasis_apply, inner_siteBasis]
  have heq : shiftSite (-v) k = j ↔ k = ((j.1.1 + v.1, j.1.2 + v.2), j.2) := by
    rcases j with ⟨⟨jx, jy⟩, js⟩
    rcases k with ⟨⟨kx, ky⟩, ks⟩
    simp only [shiftSite, Prod.mk.injEq, Prod.fst_neg, Prod.snd_neg]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> refine ⟨⟨by omega, by omega⟩, h3⟩
  simp [heq]

private lemma latticeShiftOp_mul {σ : Type*} (u v : ℤ × ℤ) :
    (latticeShiftOp u : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) * latticeShiftOp v =
      latticeShiftOp (u + v) := by
  refine eq_of_inner_siteBasis_eq fun j k ↦ ?_
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, latticeShiftOp_siteBasis]
  congr 2
  ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring

private lemma latticeShiftOp_zero {σ : Type*} :
    (latticeShiftOp (0 : ℤ × ℤ) : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) = 1 := by
  refine eq_of_inner_siteBasis_eq fun j k ↦ ?_
  simp only [one_apply_eq_self, latticeShiftOp_siteBasis, Prod.fst_zero, add_zero, Prod.snd_zero]

private lemma latticeShiftOp_adjoint {σ : Type*} (v : ℤ × ℤ) :
    ContinuousLinearMap.adjoint
      (latticeShiftOp v : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) =
      latticeShiftOp (-v) := by
  classical
  refine eq_of_inner_siteBasis_eq fun j k ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, latticeShiftOp_siteBasis, latticeShiftOp_siteBasis,
    inner_siteBasis, inner_siteBasis]
  have heq : ((j.1.1 + v.1, j.1.2 + v.2), j.2) = k ↔
      j = ((k.1.1 + (-v).1, k.1.2 + (-v).2), k.2) := by
    rcases j with ⟨⟨jx, jy⟩, js⟩
    rcases k with ⟨⟨kx, ky⟩, ks⟩
    simp only [Prod.mk.injEq, Prod.fst_neg, Prod.snd_neg]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> refine ⟨⟨by omega, by omega⟩, h3⟩
  simp [heq]

/-- Lattice-translated gapped spectral projector $T_{-v} P T_v$. -/
def GappedProjector.translate {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (v : ℤ × ℤ) : GappedProjector σ where
  op := latticeShiftOp (-v) * P.op * latticeShiftOp v
  isIdempotent := by
    have hmul : (latticeShiftOp v : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) *
        latticeShiftOp (-v) = 1 := by
      rw [latticeShiftOp_mul, add_neg_cancel, latticeShiftOp_zero]
    calc (latticeShiftOp (-v) * P.op * latticeShiftOp v) *
          (latticeShiftOp (-v) * P.op * latticeShiftOp v)
        = latticeShiftOp (-v) * P.op * (latticeShiftOp v * latticeShiftOp (-v)) * P.op *
            latticeShiftOp v := by simp only [mul_assoc]
      _ = latticeShiftOp (-v) * (P.op * P.op) * latticeShiftOp v := by
            rw [hmul, mul_one]; simp only [mul_assoc]
      _ = latticeShiftOp (-v) * P.op * latticeShiftOp v := by rw [P.isIdempotent]
  isSelfAdjoint := by
    refine ContinuousLinearMap.isSelfAdjoint_iff'.mpr ?_
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.comp_assoc, latticeShiftOp_adjoint, neg_neg,
      P.isSelfAdjoint.adjoint_eq]
  decayConst := P.decayConst
  corrLength := P.corrLength
  decayConst_pos := P.decayConst_pos
  corrLength_pos := P.corrLength_pos
  decay j k := by
    have hadj : ⟪siteBasis j,
        ((latticeShiftOp (-v) * P.op * latticeShiftOp v :
            SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) (siteBasis k))⟫_ℂ =
        ⟪siteBasis (shiftSite v j), P.op (siteBasis (shiftSite v k))⟫_ℂ := by
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      rw [← ContinuousLinearMap.adjoint_inner_left (latticeShiftOp (-v)),
        latticeShiftOp_adjoint, neg_neg, latticeShiftOp_siteBasis, latticeShiftOp_siteBasis]
      rfl
    rw [hadj]
    refine (P.decay (shiftSite v j) (shiftSite v k)).trans_eq ?_
    simp [shiftSite, latDist_def]

private lemma latticeShiftOp_conj_spatialProj {σ : Type*} (v : ℤ × ℤ) (S : Set (ℤ × ℤ)) :
    (latticeShiftOp (-v) : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) *
        spatialProj S * latticeShiftOp v =
      spatialProj {p | (p.1 + v.1, p.2 + v.2) ∈ S} := by
  classical
  refine eq_of_inner_siteBasis_eq fun j k ↦ ?_
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    latticeShiftOp_siteBasis, spatialProj_siteBasis, Set.mem_ofPred_eq]
  split_ifs with hk
  · rw [latticeShiftOp_siteBasis]
    have hshift : (((k.1.1 + v.1) + (-v).1, (k.1.2 + v.2) + (-v).2), k.2) = k := by
      ext <;> simp
    rw [hshift]
  · simp

private lemma latticeShiftOp_conj_diagMulOp {σ : Type*} (v : ℤ × ℤ) (f : ℝ × ℝ → ℝ)
    (hf : ∃ M : ℝ, ∀ p : ℝ × ℝ, |f p| ≤ M) :
    (latticeShiftOp v : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) *
        diagMulOp f * latticeShiftOp (-v) =
      diagMulOp fun p ↦ f (p.1 - v.1, p.2 - v.2) := by
  obtain ⟨M, hM⟩ := hf
  have hfs : ∃ M : ℝ, ∀ p : ℝ × ℝ, |f (p.1 - v.1, p.2 - v.2)| ≤ M := ⟨M, fun _ ↦ hM _⟩
  refine eq_of_inner_siteBasis_eq fun j k ↦ ?_
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    latticeShiftOp_siteBasis, diagMulOp_siteBasis ⟨M, hM⟩, diagMulOp_siteBasis hfs, map_smul,
    inner_smul_right, latticeShiftOp_siteBasis]
  have hshift : (((k.1.1 + (-v).1) + v.1, (k.1.2 + (-v).2) + v.2), k.2) = k := by
    ext <;> simp
  have hx : ((k.1.1 + (-v).1 : ℤ) : ℝ) = (k.1.1 : ℝ) - v.1 := by
    simp only [Prod.fst_neg, Int.cast_add, Int.cast_neg]; ring
  have hy : ((k.1.2 + (-v).2 : ℤ) : ℝ) = (k.1.2 : ℝ) - v.2 := by
    simp only [Prod.snd_neg, Int.cast_add, Int.cast_neg]; ring
  rw [hshift, hx, hy]

private lemma operatorTrace_conj_latticeShiftOp {σ : Type*} (v : ℤ × ℤ)
    {T : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ} (hT : IsTraceClassOp T) :
    (latticeShiftOp (-v) * T * latticeShiftOp v).operatorTrace = T.operatorTrace := by
  have hmul : (latticeShiftOp v : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) *
      latticeShiftOp (-v) = 1 := by
    rw [latticeShiftOp_mul, add_neg_cancel, latticeShiftOp_zero]
  rw [← operatorTrace_mul_comm (hT.mul_left _) (latticeShiftOp v), ← mul_assoc, hmul, one_mul]

private lemma conj_shift_triple_op {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) (v : ℤ × ℤ) (U V W : Set (ℤ × ℤ)) :
    (P.translate v).op * spatialProj U * (P.translate v).op * spatialProj V *
        (P.translate v).op * spatialProj W =
      latticeShiftOp (-v) *
        (P.op * spatialProj {p | (p.1 - v.1, p.2 - v.2) ∈ U} * P.op *
          spatialProj {p | (p.1 - v.1, p.2 - v.2) ∈ V} * P.op *
          spatialProj {p | (p.1 - v.1, p.2 - v.2) ∈ W}) *
        latticeShiftOp v := by
  have hmul : (latticeShiftOp (-v) : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) *
      latticeShiftOp v = 1 := by
    rw [latticeShiftOp_mul, neg_add_cancel, latticeShiftOp_zero]
  have conjS : ∀ S : Set (ℤ × ℤ),
      (spatialProj {p : ℤ × ℤ | (p.1 - v.1, p.2 - v.2) ∈ S} :
          SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) =
        latticeShiftOp v * spatialProj S * latticeShiftOp (-v) := fun S ↦ by
    have h := (@latticeShiftOp_conj_spatialProj σ (-v) S).symm
    simpa [neg_neg, sub_eq_add_neg] using h
  rw [conjS U, conjS V, conjS W]
  dsimp only [GappedProjector.translate]
  simp only [mul_assoc, hmul, mul_one]

private lemma realSpaceChern_translate_conj_sectors {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) (v : ℤ × ℤ) (S' : SectorPartition)
    (hA : {p : ℤ × ℤ | (p.1 - v.1, p.2 - v.2) ∈ standardKitaevPartition.A} = S'.A)
    (hB : {p : ℤ × ℤ | (p.1 - v.1, p.2 - v.2) ∈ standardKitaevPartition.B} = S'.B)
    (hC : {p : ℤ × ℤ | (p.1 - v.1, p.2 - v.2) ∈ standardKitaevPartition.C} = S'.C) :
    realSpaceChern (P.translate v) standardKitaevPartition = realSpaceChern P S' := by
  let S := standardKitaevPartition
  rw [realSpaceChern_def (P.translate v) standardKitaevPartition, realSpaceChern_def P S']
  have ht1 : (P.translate v).op * spatialProj S.A * (P.translate v).op *
      spatialProj S.B * (P.translate v).op * spatialProj S.C =
      latticeShiftOp (-v) *
        (P.op * spatialProj S'.A * P.op * spatialProj S'.B * P.op * spatialProj S'.C) *
        latticeShiftOp v := by
    rw [conj_shift_triple_op P v S.A S.B S.C, hA, hB, hC]
  have ht2 : (P.translate v).op * spatialProj S.C * (P.translate v).op *
      spatialProj S.B * (P.translate v).op * spatialProj S.A =
      latticeShiftOp (-v) *
        (P.op * spatialProj S'.C * P.op * spatialProj S'.B * P.op * spatialProj S'.A) *
        latticeShiftOp v := by
    rw [conj_shift_triple_op P v S.C S.B S.A, hA, hB, hC]
  have htc1 : IsTraceClassOp (P.op * spatialProj S'.A * P.op * spatialProj S'.B * P.op *
      spatialProj S'.C) := isTraceClassOp_triple_sector P S'
  have htc2 : IsTraceClassOp (P.op * spatialProj S'.C * P.op * spatialProj S'.B * P.op *
      spatialProj S'.A) := by
    simpa only [SectorPartition.reflect_A, SectorPartition.reflect_B,
      SectorPartition.reflect_C] using isTraceClassOp_triple_sector P S'.reflect
  rw [ht1, ht2, operatorTrace_sub ((htc1.mul_left _).mul_right _) ((htc2.mul_left _).mul_right _),
    operatorTrace_sub htc1 htc2, operatorTrace_conj_latticeShiftOp v htc1,
    operatorTrace_conj_latticeShiftOp v htc2]

private lemma realSpaceChern_congr_op {σ : Type*} [Fintype σ] {P Q : GappedProjector σ}
    (hop : P.op = Q.op) (S : SectorPartition) :
    realSpaceChern P S = realSpaceChern Q S := by
  rw [realSpaceChern_def P S, realSpaceChern_def Q S, hop]

private lemma translate_op_add {σ : Type*} [Fintype σ] (P : GappedProjector σ) (u v : ℤ × ℤ) :
    ((P.translate u).translate v).op = (P.translate (u + v)).op := by
  dsimp only [GappedProjector.translate]
  have hneg : -v + -u = -(u + v) := by ext <;> simp
  calc latticeShiftOp (-v) * (latticeShiftOp (-u) * P.op * latticeShiftOp u) * latticeShiftOp v
      = (latticeShiftOp (-v) * latticeShiftOp (-u)) * P.op *
          (latticeShiftOp u * latticeShiftOp v) := by simp only [mul_assoc]
    _ = latticeShiftOp (-(u + v)) * P.op * latticeShiftOp (u + v) := by
          rw [latticeShiftOp_mul, latticeShiftOp_mul, hneg]

private lemma realSpaceChern_translate_step_x {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) :
    realSpaceChern (P.translate (1, 0)) standardKitaevPartition =
      realSpaceChern P standardKitaevPartition := by
  let S := standardKitaevPartition
  let D : Set (ℤ × ℤ) := {p | p.1 = -1 ∧ 0 ≤ p.2}
  let S' : SectorPartition :=
    { A := S.A ∪ D
      B := S.B \ D
      C := S.C
      disjoint_AB := Set.disjoint_left.mpr fun p hpA hpB ↦ by
        rcases hpA with hpA | hpD
        · exact Set.disjoint_left.mp S.disjoint_AB hpA hpB.1
        · exact hpB.2 hpD
      disjoint_BC := S.disjoint_BC.mono_left Set.sdiff_subset
      disjoint_CA := Disjoint.union_right S.disjoint_CA (Set.disjoint_left.mpr fun p hpC hpD ↦ by
        simp only [S, standardKitaevPartition_C, Set.mem_ofPred_eq] at hpC
        exact not_le.mpr hpC hpD.2)
      union_eq_univ := by
        ext p
        simp only [Set.mem_union, Set.mem_sdiff, S, D, standardKitaevPartition_A,
          standardKitaevPartition_B, standardKitaevPartition_C, Set.mem_ofPred_eq,
          Set.mem_univ, iff_true]
        omega
      sepConst := min S.sepConst (1 / 4)
      sepConst_pos := lt_min S.sepConst_pos (by norm_num)
      triple_sep := fun a ha b hb d hd ↦ by
        have hb' : b ∈ S.B := hb.1
        rcases ha with ha | ha
        · exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
            (by positivity [latNorm_nonneg a, latNorm_nonneg b, latNorm_nonneg d])).trans
            (S.triple_sep a ha b hb' d hd)
        · refine (mul_le_mul_of_nonneg_right (min_le_right _ _)
            (by positivity [latNorm_nonneg a, latNorm_nonneg b, latNorm_nonneg d])).trans ?_
          simp only [S, D, standardKitaevPartition_B, standardKitaevPartition_C,
            Set.mem_sdiff, Set.mem_ofPred_eq] at ha hb hb' hd
          have hbx : b.1 ≤ -2 := by
            by_contra hlt; push Not at hlt
            exact hb.2 ⟨by omega, hb'.2⟩
          have hax : (a.1 : ℝ) = -1 := by exact_mod_cast ha.1
          have hay : (0 : ℝ) ≤ a.2 := by exact_mod_cast ha.2
          have hbx' : (b.1 : ℝ) ≤ -2 := by exact_mod_cast hbx
          have hby : (0 : ℝ) ≤ b.2 := by exact_mod_cast hb'.2
          have hdy : (d.2 : ℝ) ≤ -1 := by exact_mod_cast (by omega : d.2 ≤ -1)
          simp only [latNorm_def, latDist_def]
          rw [hax, show |(-1 : ℝ)| = 1 from by norm_num, abs_of_nonneg hay,
            abs_of_neg (by linarith : (b.1 : ℝ) < 0), abs_of_neg (by linarith : (d.2 : ℝ) < 0),
            abs_of_nonneg hby]
          have h1 : -1 - (b.1 : ℝ) ≤ |(-1 : ℝ) - b.1| := le_abs_self _
          have h2 : (b.2 : ℝ) - d.2 ≤ |(b.2 : ℝ) - d.2| := le_abs_self _
          have h3 : (a.2 : ℝ) - d.2 ≤ |(d.2 : ℝ) - a.2| := by
            rw [abs_sub_comm]; exact le_abs_self _
          have h4 : |(d.1 : ℝ)| ≤ |(d.1 : ℝ) - (-1)| + 1 := by
            simpa [sub_eq_add_neg] using abs_add_le ((d.1 : ℝ) - (-1)) (-1) |>.trans_eq (by ring_nf)
          linarith [abs_nonneg ((a.2 : ℝ) - b.2), abs_nonneg ((b.1 : ℝ) - d.1),
            abs_nonneg ((d.1 : ℝ) - (-1)), abs_nonneg (d.1 : ℝ)] }
  have hneg : ∀ Q : GappedProjector σ,
      realSpaceChern (Q.translate (-1, 0)) S = realSpaceChern Q S := by
    intro Q
    have htr : realSpaceChern (Q.translate (-1, 0)) S = realSpaceChern Q S' :=
      realSpaceChern_translate_conj_sectors Q (-1, 0) S'
        (by ext p; simp only [S, S', D, standardKitaevPartition_A, Set.mem_union,
          Set.mem_ofPred_eq]; omega)
        (by ext p; simp only [S, S', D, standardKitaevPartition_B, Set.mem_sdiff,
          Set.mem_ofPred_eq]; omega)
        (by ext p; simp only [S, S', standardKitaevPartition_C, Set.mem_ofPred_eq]; omega)
    rw [htr]
    refine realSpaceChern_sector_reassignment Q S S' (fun _ h ↦ by
      simp only [D, S, standardKitaevPartition_B, Set.mem_ofPred_eq] at h ⊢; omega)
      rfl rfl rfl ?_
    refine isTraceClassOp_spatialProj_mul_of_sep Q (C₀ := 2) fun a ha b hb ↦ ?_
    simp only [D, S, standardKitaevPartition_C, Set.mem_ofPred_eq] at ha hb
    have hax : (a.1 : ℝ) = -1 := by exact_mod_cast ha.1
    have hay : (0 : ℝ) ≤ a.2 := by exact_mod_cast ha.2
    have hby : (b.2 : ℝ) < 0 := by exact_mod_cast hb
    simp only [latNorm_def, latDist_def]
    rw [hax, show |(-1 : ℝ)| = 1 from by norm_num, abs_of_nonneg hay, abs_of_neg hby,
      abs_of_pos (show (0 : ℝ) < a.2 - b.2 by linarith)]
    have hbx : |(b.1 : ℝ)| ≤ |(-1 : ℝ) - b.1| + 1 := by
      simpa [sub_eq_add_neg] using abs_add_le ((-1 : ℝ) - b.1) 1 |>.trans_eq (by ring_nf)
    linarith [abs_nonneg ((b.1 : ℝ)), abs_nonneg ((-1 : ℝ) - b.1)]
  have hop : ((P.translate (1, 0)).translate (-1, 0)).op = P.op := by
    rw [translate_op_add]
    have hz : ((1 : ℤ), (0 : ℤ)) + (-1, 0) = (0 : ℤ × ℤ) := by ext <;> simp
    rw [hz]; dsimp only [GappedProjector.translate]; rw [neg_zero, latticeShiftOp_zero,
      one_mul, mul_one]
  exact (hneg (P.translate (1, 0))).symm.trans (realSpaceChern_congr_op hop S)

private lemma realSpaceChern_translate_step_y {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) :
    realSpaceChern (P.translate (0, 1)) standardKitaevPartition =
      realSpaceChern P standardKitaevPartition := by
  let S := standardKitaevPartition
  let D₁ : Set (ℤ × ℤ) := {p | 0 ≤ p.1 ∧ p.2 = -1}
  let D₂ : Set (ℤ × ℤ) := {p | p.1 < 0 ∧ p.2 = -1}
  let S₁ : SectorPartition :=
    { A := S.A ∪ D₁
      B := S.B
      C := S.C \ D₁
      disjoint_AB := Disjoint.union_left S.disjoint_AB (Set.disjoint_left.mpr fun p hpD hpB ↦ by
        simp only [S, D₁, standardKitaevPartition_B, Set.mem_ofPred_eq] at hpD hpB
        omega)
      disjoint_BC := S.disjoint_BC.mono_right Set.sdiff_subset
      disjoint_CA := Disjoint.union_right (S.disjoint_CA.mono_left Set.sdiff_subset)
        Set.disjoint_sdiff_left
      union_eq_univ := by
        ext p; simp only [Set.mem_union, Set.mem_sdiff, S, D₁, standardKitaevPartition_A,
          standardKitaevPartition_B, standardKitaevPartition_C, Set.mem_ofPred_eq,
          Set.mem_univ, iff_true]; omega
      sepConst := min S.sepConst (1 / 4)
      sepConst_pos := lt_min S.sepConst_pos (by norm_num)
      triple_sep := fun a ha b hb d hd ↦ by
        have hd' : d ∈ S.C := hd.1
        rcases ha with ha | ha
        · exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
            (by positivity [latNorm_nonneg a, latNorm_nonneg b, latNorm_nonneg d])).trans
            (S.triple_sep a ha b hb d hd')
        · refine (mul_le_mul_of_nonneg_right (min_le_right _ _)
            (by positivity [latNorm_nonneg a, latNorm_nonneg b, latNorm_nonneg d])).trans ?_
          simp only [S, D₁, standardKitaevPartition_B, standardKitaevPartition_C,
            Set.mem_sdiff, Set.mem_ofPred_eq] at ha hb hd hd'
          have hdy : (d.2 : ℝ) ≤ -1 := by exact_mod_cast (by omega : d.2 ≤ -1)
          have hax : (0 : ℝ) ≤ a.1 := by exact_mod_cast ha.1
          have hay : (a.2 : ℝ) = -1 := by exact_mod_cast ha.2
          have hbx : (b.1 : ℝ) ≤ -1 := by exact_mod_cast (by omega : b.1 ≤ -1)
          have hby : (0 : ℝ) ≤ b.2 := by exact_mod_cast hb.2
          simp only [latNorm_def, latDist_def]
          rw [abs_of_nonneg hax, hay, show |(-1 : ℝ)| = 1 from by norm_num,
            abs_of_neg (by linarith : (b.1 : ℝ) < 0), abs_of_nonneg hby,
            abs_of_neg (by linarith : (d.2 : ℝ) < 0)]
          have h1 : (a.1 : ℝ) - b.1 ≤ |(a.1 : ℝ) - b.1| := le_abs_self _
          have h2 : (b.2 : ℝ) - d.2 ≤ |(b.2 : ℝ) - d.2| := le_abs_self _
          have h3 : (b.2 : ℝ) + 1 ≤ |(-1 : ℝ) - b.2| := by
            rw [abs_sub_comm]; simpa [sub_eq_add_neg] using le_abs_self ((b.2 : ℝ) - (-1))
          have h4 : |(d.1 : ℝ)| ≤ |(b.1 : ℝ) - d.1| + |(d.1 : ℝ) - a.1| := by
            rcases le_or_gt (d.1 : ℝ) 0 with hdx | hdx
            · rw [abs_of_nonpos hdx]
              have : (a.1 : ℝ) - d.1 ≤ |(d.1 : ℝ) - a.1| := by
                rw [abs_sub_comm]; exact le_abs_self _
              linarith [abs_nonneg ((b.1 : ℝ) - d.1)]
            · rw [abs_of_pos hdx]
              have : (d.1 : ℝ) - b.1 ≤ |(b.1 : ℝ) - d.1| := by
                rw [abs_sub_comm]; exact le_abs_self _
              linarith [abs_nonneg ((d.1 : ℝ) - a.1)]
          linarith [abs_nonneg ((d.2 : ℝ) - (-1)), abs_nonneg ((a.2 : ℝ) - b.2),
            abs_nonneg ((b.1 : ℝ) - d.1), abs_nonneg ((d.1 : ℝ) - a.1), abs_nonneg (d.1 : ℝ)] }
  let S₂ : SectorPartition :=
    { A := S₁.A
      B := S₁.B ∪ D₂
      C := S₁.C \ D₂
      disjoint_AB := Disjoint.union_right S₁.disjoint_AB (Set.disjoint_left.mpr fun p hpA hpD ↦ by
        simp only [S₁, S, D₁, D₂, standardKitaevPartition_A, Set.mem_union,
          Set.mem_ofPred_eq] at hpA hpD; omega)
      disjoint_BC := Disjoint.union_left (S₁.disjoint_BC.mono_right Set.sdiff_subset)
        Set.disjoint_sdiff_right
      disjoint_CA := S₁.disjoint_CA.mono_left Set.sdiff_subset
      union_eq_univ := by
        ext p; simp only [Set.mem_union, Set.mem_sdiff, S₁, S, D₁, D₂,
          standardKitaevPartition_A, standardKitaevPartition_B, standardKitaevPartition_C,
          Set.mem_ofPred_eq, Set.mem_univ, iff_true]; omega
      sepConst := 1 / 4
      sepConst_pos := by norm_num
      triple_sep := fun a ha b hb d hd ↦ by
        simp only [S₁, S, D₁, D₂, standardKitaevPartition_A, standardKitaevPartition_B,
          standardKitaevPartition_C, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq] at ha hb hd
        have hdy : d.2 ≤ -2 := by
          by_contra hlt; push Not at hlt
          rcases lt_or_ge d.1 0 with hdx | hdx
          · exact hd.2 ⟨hdx, by omega⟩
          · exact hd.1.2 ⟨hdx, by omega⟩
        have hax : (0 : ℝ) ≤ a.1 := by
          rcases ha with ha | ha <;> exact_mod_cast ha.1
        have hay_ge : (-1 : ℝ) ≤ a.2 := by
          rcases ha with ha | ha <;> exact_mod_cast (by omega : -1 ≤ a.2)
        have hbx : (b.1 : ℝ) ≤ -1 := by
          rcases hb with hb | hb <;> exact_mod_cast (by omega : b.1 ≤ -1)
        have hby_ge : (-1 : ℝ) ≤ b.2 := by
          rcases hb with hb | hb <;> exact_mod_cast (by omega : -1 ≤ b.2)
        have hdy' : (d.2 : ℝ) ≤ -2 := by exact_mod_cast hdy
        simp only [latNorm_def, latDist_def]
        rw [abs_of_nonneg hax, abs_of_neg (by linarith : (b.1 : ℝ) < 0),
          abs_of_neg (by linarith : (d.2 : ℝ) < 0)]
        have h1 : (a.1 : ℝ) - b.1 ≤ |(a.1 : ℝ) - b.1| := le_abs_self _
        have h2 : (b.2 : ℝ) - d.2 ≤ |(b.2 : ℝ) - d.2| := le_abs_self _
        have h3 : (a.2 : ℝ) - d.2 ≤ |(d.2 : ℝ) - a.2| := by
          rw [abs_sub_comm]; exact le_abs_self _
        have h4 : |(d.1 : ℝ)| ≤ |(b.1 : ℝ) - d.1| + |(d.1 : ℝ) - a.1| := by
          rcases le_or_gt (d.1 : ℝ) 0 with hdx | hdx
          · rw [abs_of_nonpos hdx]
            have : (a.1 : ℝ) - d.1 ≤ |(d.1 : ℝ) - a.1| := by
              rw [abs_sub_comm]; exact le_abs_self _
            linarith [abs_nonneg ((b.1 : ℝ) - d.1)]
          · rw [abs_of_pos hdx]
            have : (d.1 : ℝ) - b.1 ≤ |(b.1 : ℝ) - d.1| := by
              rw [abs_sub_comm]; exact le_abs_self _
            linarith [abs_nonneg ((d.1 : ℝ) - a.1)]
        have ha2 : |(a.2 : ℝ)| ≤ a.2 + 2 := by
          rcases le_or_gt (0 : ℝ) a.2 with h | h
          · rw [abs_of_nonneg h]; linarith
          · rw [abs_of_neg h]; linarith
        have hb2 : |(b.2 : ℝ)| ≤ b.2 + 2 := by
          rcases le_or_gt (0 : ℝ) b.2 with h | h
          · rw [abs_of_nonneg h]; linarith
          · rw [abs_of_neg h]; linarith
        linarith [abs_nonneg ((a.2 : ℝ) - b.2), abs_nonneg ((b.1 : ℝ) - d.1),
          abs_nonneg ((d.1 : ℝ) - a.1), abs_nonneg (d.1 : ℝ),
          abs_nonneg (a.2 : ℝ), abs_nonneg (b.2 : ℝ)] }
  have hneg : ∀ Q : GappedProjector σ,
      realSpaceChern (Q.translate (0, -1)) S = realSpaceChern Q S := by
    intro Q
    have htr : realSpaceChern (Q.translate (0, -1)) S = realSpaceChern Q S₂ :=
      realSpaceChern_translate_conj_sectors Q (0, -1) S₂
        (by ext p; simp only [S₂, S₁, S, D₁, standardKitaevPartition_A, Set.mem_union,
          Set.mem_ofPred_eq]; omega)
        (by ext p; simp only [S₂, S₁, S, D₂, standardKitaevPartition_B, Set.mem_union,
          Set.mem_ofPred_eq]; omega)
        (by ext p; simp only [S₂, S₁, S, D₁, D₂, standardKitaevPartition_C, Set.mem_sdiff,
          Set.mem_ofPred_eq]; omega)
    have hstep1 : realSpaceChern Q S₁ = realSpaceChern Q S := by
      rw [← neg_inj, ← realSpaceChern_reflect Q S₁, ← realSpaceChern_reflect Q S,
        ← realSpaceChern_cyclic Q S₁.reflect, ← realSpaceChern_cyclic Q S.reflect,
        ← realSpaceChern_cyclic Q S₁.reflect.rotate, ← realSpaceChern_cyclic Q S.reflect.rotate]
      refine realSpaceChern_sector_reassignment Q S.reflect.rotate.rotate S₁.reflect.rotate.rotate
        (D := D₁)
        (fun _ h ↦ by
          simp only [SectorPartition.rotate_B, SectorPartition.rotate_C, SectorPartition.reflect_A,
            D₁, S, standardKitaevPartition_C, Set.mem_ofPred_eq] at h ⊢; omega)
        (by simp only [SectorPartition.rotate_A, SectorPartition.rotate_B,
          SectorPartition.reflect_C]; rfl)
        (by simp only [SectorPartition.rotate_B, SectorPartition.rotate_C,
          SectorPartition.reflect_A]; rfl)
        (by simp only [SectorPartition.rotate_C, SectorPartition.rotate_A,
          SectorPartition.reflect_B]; rfl) ?_
      refine isTraceClassOp_spatialProj_mul_of_sep Q (C₀ := 2) fun a ha b hb ↦ ?_
      simp only [SectorPartition.rotate_C, SectorPartition.rotate_A, SectorPartition.reflect_B,
        D₁, S, standardKitaevPartition_B, Set.mem_ofPred_eq] at ha hb
      have hax : (0 : ℝ) ≤ a.1 := by exact_mod_cast ha.1
      have hay : (a.2 : ℝ) = -1 := by exact_mod_cast ha.2
      have hbx : (b.1 : ℝ) < 0 := by exact_mod_cast hb.1
      have hby : (0 : ℝ) ≤ b.2 := by exact_mod_cast hb.2
      simp only [latNorm_def, latDist_def]
      rw [abs_of_nonneg hax, hay, show |(-1 : ℝ)| = 1 from by norm_num, abs_of_neg hbx,
        abs_of_nonneg hby, abs_of_pos (by linarith : (0 : ℝ) < a.1 - b.1),
        abs_of_neg (by linarith : (-1 : ℝ) - b.2 < 0)]
      linarith
    have hstep2 : realSpaceChern Q S₂ = realSpaceChern Q S₁ := by
      rw [← realSpaceChern_cyclic Q S₂, ← realSpaceChern_cyclic Q S₁]
      refine realSpaceChern_sector_reassignment Q S₁.rotate S₂.rotate (D := D₂)
        (fun _ h ↦ by
          simp only [SectorPartition.rotate_B, S₁, D₁, D₂, S, standardKitaevPartition_C,
            Set.mem_sdiff, Set.mem_ofPred_eq] at h ⊢; omega)
        (by simp only [SectorPartition.rotate_A]; rfl)
        (by simp only [SectorPartition.rotate_B]; rfl)
        (by simp only [SectorPartition.rotate_C]; rfl) ?_
      refine isTraceClassOp_spatialProj_mul_of_sep Q (C₀ := 2) fun a ha b hb ↦ ?_
      simp only [SectorPartition.rotate_C, D₂, S₁, S, D₁, standardKitaevPartition_A,
        Set.mem_union, Set.mem_ofPred_eq] at ha hb
      have hax : (a.1 : ℝ) < 0 := by exact_mod_cast ha.1
      have hay : (a.2 : ℝ) = -1 := by exact_mod_cast ha.2
      have hbx : (0 : ℝ) ≤ b.1 := by rcases hb with hb | hb <;> exact_mod_cast hb.1
      have hby : (-1 : ℝ) ≤ b.2 := by
        rcases hb with hb | hb <;> exact_mod_cast (by omega : -1 ≤ b.2)
      simp only [latNorm_def, latDist_def]
      rw [abs_of_neg hax, hay, show |(-1 : ℝ)| = 1 from by norm_num, abs_of_nonneg hbx,
        abs_of_neg (by linarith : (a.1 : ℝ) - b.1 < 0),
        abs_of_nonpos (by linarith : (-1 : ℝ) - b.2 ≤ 0)]
      have hb2 : |(b.2 : ℝ)| ≤ b.2 + 2 := by
        rcases le_or_gt (0 : ℝ) b.2 with h | h
        · rw [abs_of_nonneg h]; linarith
        · rw [abs_of_neg h]; linarith
      linarith
    rw [htr, hstep2, hstep1]
  have hop : ((P.translate (0, 1)).translate (0, -1)).op = P.op := by
    rw [translate_op_add]
    have hz : ((0 : ℤ), (1 : ℤ)) + (0, -1) = (0 : ℤ × ℤ) := by ext <;> simp
    rw [hz]; dsimp only [GappedProjector.translate]; rw [neg_zero, latticeShiftOp_zero,
      one_mul, mul_one]
  exact (hneg (P.translate (0, 1))).symm.trans (realSpaceChern_congr_op hop S)

/-- Translation invariance of Kitaev's real-space Chern number $\nu(T_{-v} P T_v) = \nu(P)$ for
all lattice vectors $v \in \mathbb{Z}^2$. -/
theorem realSpaceChern_translate {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (v : ℤ × ℤ) :
    realSpaceChern (P.translate v) standardKitaevPartition =
      realSpaceChern P standardKitaevPartition := by
  have hx_nat : ∀ (n : ℕ) (Q : GappedProjector σ),
      realSpaceChern (Q.translate (n, 0)) standardKitaevPartition =
        realSpaceChern Q standardKitaevPartition := by
    intro n
    induction n with
    | zero =>
      intro Q
      refine realSpaceChern_congr_op ?_ _
      dsimp only [GappedProjector.translate]
      have hz : (((0 : ℕ) : ℤ), (0 : ℤ)) = (0 : ℤ × ℤ) := by ext <;> simp
      rw [hz, neg_zero, latticeShiftOp_zero, one_mul, mul_one]
    | succ n ih =>
      intro Q
      have hop : (Q.translate (((n + 1 : ℕ) : ℤ), 0)).op =
          ((Q.translate (n, 0)).translate (1, 0)).op := by
        rw [translate_op_add]
        rw [show ((n : ℤ), (0 : ℤ)) + (1, 0) = (((n + 1 : ℕ) : ℤ), 0) from by ext <;> simp]
      rw [realSpaceChern_congr_op hop, realSpaceChern_translate_step_x, ih]
  have hx_int : ∀ (x : ℤ) (Q : GappedProjector σ),
      realSpaceChern (Q.translate (x, 0)) standardKitaevPartition =
        realSpaceChern Q standardKitaevPartition := by
    intro x Q
    rcases Int.eq_nat_or_neg x with ⟨n, rfl | rfl⟩
    · exact hx_nat n Q
    · have hop : ((Q.translate (-(n : ℤ), 0)).translate ((n : ℤ), 0)).op = Q.op := by
        rw [translate_op_add]
        have hz : (-(n : ℤ), (0 : ℤ)) + ((n : ℤ), (0 : ℤ)) = (0 : ℤ × ℤ) := by ext <;> simp
        rw [hz]; dsimp only [GappedProjector.translate]; rw [neg_zero, latticeShiftOp_zero,
          one_mul, mul_one]
      calc realSpaceChern (Q.translate (-n, 0)) standardKitaevPartition
          = realSpaceChern ((Q.translate (-n, 0)).translate (n, 0)) standardKitaevPartition :=
            (hx_nat n _).symm
        _ = realSpaceChern Q standardKitaevPartition := realSpaceChern_congr_op hop _
  have hy_nat : ∀ (n : ℕ) (Q : GappedProjector σ),
      realSpaceChern (Q.translate (0, n)) standardKitaevPartition =
        realSpaceChern Q standardKitaevPartition := by
    intro n
    induction n with
    | zero =>
      intro Q
      refine realSpaceChern_congr_op ?_ _
      dsimp only [GappedProjector.translate]
      have hz : ((0 : ℤ), ((0 : ℕ) : ℤ)) = (0 : ℤ × ℤ) := by ext <;> simp
      rw [hz, neg_zero, latticeShiftOp_zero, one_mul, mul_one]
    | succ n ih =>
      intro Q
      have hop : (Q.translate (0, ((n + 1 : ℕ) : ℤ))).op =
          ((Q.translate (0, n)).translate (0, 1)).op := by
        rw [translate_op_add]
        rw [show ((0 : ℤ), (n : ℤ)) + (0, 1) = (0, ((n + 1 : ℕ) : ℤ)) from by ext <;> simp]
      rw [realSpaceChern_congr_op hop, realSpaceChern_translate_step_y, ih]
  have hy_int : ∀ (y : ℤ) (Q : GappedProjector σ),
      realSpaceChern (Q.translate (0, y)) standardKitaevPartition =
        realSpaceChern Q standardKitaevPartition := by
    intro y Q
    rcases Int.eq_nat_or_neg y with ⟨n, rfl | rfl⟩
    · exact hy_nat n Q
    · have hop : ((Q.translate (0, -(n : ℤ))).translate (0, (n : ℤ))).op = Q.op := by
        rw [translate_op_add]
        have hz : ((0 : ℤ), -(n : ℤ)) + ((0 : ℤ), (n : ℤ)) = (0 : ℤ × ℤ) := by ext <;> simp
        rw [hz]; dsimp only [GappedProjector.translate]; rw [neg_zero, latticeShiftOp_zero,
          one_mul, mul_one]
      calc realSpaceChern (Q.translate (0, -n)) standardKitaevPartition
          = realSpaceChern ((Q.translate (0, -n)).translate (0, n)) standardKitaevPartition :=
            (hy_nat n _).symm
        _ = realSpaceChern Q standardKitaevPartition := realSpaceChern_congr_op hop _
  have hop : (P.translate v).op = ((P.translate (v.1, 0)).translate (0, v.2)).op := by
    rw [translate_op_add, show (v.1, (0 : ℤ)) + (0, v.2) = v from by ext <;> simp]
  rw [realSpaceChern_congr_op hop, hy_int, hx_int]

private lemma inner_mul_siteBasis {σ : Type*}
    (A B : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) (j k : LatticeSite σ) :
    ⟪siteBasis j, (A * B) (siteBasis k)⟫_ℂ =
      ∑' a : LatticeSite σ,
        ⟪siteBasis j, A (siteBasis a)⟫_ℂ * ⟪siteBasis a, B (siteBasis k)⟫_ℂ := by
  let f : SingleParticleHilbert σ →L[ℂ] ℂ := (innerSL ℂ (siteBasis j)).comp A
  have hsum := (siteHilbertBasis σ).hasSum_repr (B (siteBasis k))
  have hmap := hsum.map f f.continuous
  have hval : f (B (siteBasis k)) = ⟪siteBasis j, (A * B) (siteBasis k)⟫_ℂ := by
    simp [f, ContinuousLinearMap.mul_def]
  rw [← hval, ← hmap.tsum_eq]
  refine tsum_congr fun a ↦ ?_
  dsimp only [Function.comp_apply, f]
  rw [map_smul, smul_eq_mul, (siteHilbertBasis σ).repr_apply_apply, siteHilbertBasis_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, mul_comm]

private lemma inner_comm_diagMulOp {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    {f : ℝ × ℝ → ℝ} (hf : ∃ M : ℝ, ∀ p : ℝ × ℝ, |f p| ≤ M) (j k : LatticeSite σ) :
    ⟪siteBasis j,
        ((P.op * diagMulOp f - diagMulOp f * P.op :
            SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) (siteBasis k))⟫_ℂ =
      ((f (k.1.1, k.1.2) - f (j.1.1, j.1.2) : ℝ) : ℂ) * ⟪siteBasis j, P.op (siteBasis k)⟫_ℂ := by
  rw [sub_apply, inner_sub_right, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    diagMulOp_siteBasis hf k, map_smul, inner_smul_right,
    ← ContinuousLinearMap.adjoint_inner_left (diagMulOp f),
    (diagMulOp_isSelfAdjoint f).adjoint_eq, diagMulOp_siteBasis hf j, inner_smul_left,
    Complex.conj_ofReal]
  push_cast
  ring

private lemma comm_P_diagMul_comm_eq {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (f g : ℝ × ℝ → ℝ) (hf : ∃ M : ℝ, ∀ p : ℝ × ℝ, |f p| ≤ M)
    (hg : ∃ M : ℝ, ∀ p : ℝ × ℝ, |g p| ≤ M) :
    P.op * diagMulOp f * P.op * diagMulOp g * P.op -
        P.op * diagMulOp g * P.op * diagMulOp f * P.op =
      P.op * ((P.op * diagMulOp f - diagMulOp f * P.op) *
          (P.op * diagMulOp g - diagMulOp g * P.op) -
        (P.op * diagMulOp g - diagMulOp g * P.op) *
          (P.op * diagMulOp f - diagMulOp f * P.op)) * P.op := by
  have hfg : (diagMulOp f : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) *
      diagMulOp g = diagMulOp g * diagMulOp f := by
    ext ψ j
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, diagMulOp_apply hf,
      diagMulOp_apply hg, smul_eq_mul]
    ring
  have hp : ∀ X : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ,
      P.op * (P.op * X) = P.op * X := fun X ↦ by rw [← mul_assoc, P.isIdempotent]
  have hid : ∀ A B : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ,
      P.op * ((P.op * A - A * P.op) * (P.op * B - B * P.op)) * P.op =
        P.op * A * P.op * B * P.op - P.op * A * B * P.op := fun A B ↦ by
    simp only [mul_sub, sub_mul, mul_assoc, hp, P.isIdempotent]
    abel
  rw [mul_sub, sub_mul, hid, hid]
  simp only [mul_assoc, hfg]
  abel

private def distIcc0 (Δ x : ℝ) : ℝ := max 0 (max (-x) (x - Δ))

private lemma distIcc0_le_of_smoothRampX_ne {Δ a b : ℝ} (hΔ : 0 < Δ)
    (hne : smoothRampX Δ b ≠ smoothRampX Δ a) :
    distIcc0 Δ a ≤ |b - a| := by
  rw [distIcc0, max_le_iff]
  refine ⟨abs_nonneg _, max_le_iff.mpr ⟨?_, ?_⟩⟩
  · by_cases ha : a < 0
    · by_cases hb : b < 0
      · exact absurd (by rw [smoothRampX_of_lt_zero hb, smoothRampX_of_lt_zero ha]) hne
      · have hb0 : 0 ≤ b := not_lt.mp hb
        exact le_trans (by linarith) (le_abs_self (b - a))
    · linarith [abs_nonneg (b - a)]
  · by_cases ha : Δ < a
    · by_cases hb : Δ < b
      · exact absurd (by rw [smoothRampX_of_gt hΔ hb, smoothRampX_of_gt hΔ ha]) hne
      · have hbΔ : b ≤ Δ := not_lt.mp hb
        exact le_trans (by linarith) (neg_le_abs (b - a))
    · linarith [abs_nonneg (b - a)]

private lemma smoothRampX_sub_le_div {Δ a b : ℝ} (hΔ : 0 < Δ) :
    |smoothRampX Δ a - smoothRampX Δ b| ≤ |a - b| / Δ := by
  have hclamp : ∀ x : ℝ, smoothRampX Δ x = max 0 (min x Δ) / Δ := fun x ↦ by
    rw [smoothRampX_def]
    split_ifs with h1 h2
    · rw [min_eq_left (le_trans h1.le hΔ.le), max_eq_left h1.le, zero_div]
    · rw [min_eq_left h2, max_eq_right (not_lt.mp h1)]
    · have hlt : Δ < x := not_le.mp h2
      rw [min_eq_right hlt.le, max_eq_right hΔ.le, div_self hΔ.ne']
  rw [hclamp a, hclamp b, ← sub_div, abs_div, abs_of_pos hΔ]
  refine div_le_div_of_nonneg_right ?_ hΔ.le
  have hmin : |min a Δ - min b Δ| ≤ |a - b| := by
    rcases le_total a Δ with ha | ha <;> rcases le_total b Δ with hb | hb
    · rw [min_eq_left ha, min_eq_left hb]
    · rw [min_eq_left ha, min_eq_right hb, abs_le]
      exact ⟨by linarith [neg_le_abs (a - b)], by linarith [abs_nonneg (a - b)]⟩
    · rw [min_eq_right ha, min_eq_left hb, abs_le]
      exact ⟨by linarith [abs_nonneg (a - b)], by linarith [le_abs_self (a - b)]⟩
    · rw [min_eq_right ha, min_eq_right hb, sub_self, abs_zero]; exact abs_nonneg _
  rw [max_comm 0 (min a Δ), max_comm 0 (min b Δ)]
  exact (abs_max_sub_max_le_abs (min a Δ) (min b Δ) 0).trans hmin

private lemma isTraceClassOp_smoothRamp_comm {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) {Δx Δy : ℝ} (hΔx : 0 < Δx) (hΔy : 0 < Δy) :
    IsTraceClassOp
      (P.op * diagMulOp (fun p ↦ smoothRampX Δx p.1) * P.op *
          diagMulOp (fun p ↦ smoothRampY Δy p.2) * P.op -
        P.op * diagMulOp (fun p ↦ smoothRampY Δy p.2) * P.op *
          diagMulOp (fun p ↦ smoothRampX Δx p.1) * P.op) := by
  let rx : ℝ × ℝ → ℝ := fun p ↦ smoothRampX Δx p.1
  let ry : ℝ × ℝ → ℝ := fun p ↦ smoothRampY Δy p.2
  rw [comm_P_diagMul_comm_eq P rx ry (smoothRampX_bdd hΔx) (smoothRampY_bdd hΔy)]
  set Cx : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
    P.op * diagMulOp rx - diagMulOp rx * P.op
  set Cy : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
    P.op * diagMulOp ry - diagMulOp ry * P.op
  have hprod_tc : IsTraceClassOp (Cx * Cy) ∧ IsTraceClassOp (Cy * Cx) := by
    let r : ℝ := 1 / (5 * P.corrLength)
    have hr : 0 < r := div_pos zero_lt_one (mul_pos (by norm_num) P.corrLength_pos)
    set Z : ℝ := ∑' c : LatticeSite σ, Real.exp (-r * latNorm c.1)
    have hZ_sum : Summable fun c : LatticeSite σ ↦ Real.exp (-r * latNorm c.1) :=
      summable_exp_neg_latNorm_site hr
    have hZ_nonneg : 0 ≤ Z := tsum_nonneg fun _ ↦ Real.exp_nonneg _
    have hCx_bd : ∀ a c : LatticeSite σ,
        ‖⟪siteBasis a, Cx (siteBasis c)⟫_ℂ‖ ≤
          2 * P.decayConst * Real.exp (-latDist a.1 c.1 / P.corrLength) := fun a c ↦ by
      rw [show Cx = P.op * diagMulOp rx - diagMulOp rx * P.op from rfl,
        inner_comm_diagMulOp P (smoothRampX_bdd hΔx) a c, norm_mul, Complex.norm_real,
        Real.norm_eq_abs]
      have hdiff : |rx (c.1.1, c.1.2) - rx (a.1.1, a.1.2)| ≤ 2 := by
        have hrc : |rx (c.1.1, c.1.2)| ≤ 1 := abs_le.mpr
          ⟨by linarith [smoothRampX_nonneg (x := (c.1.1 : ℝ)) hΔx], smoothRampX_le_one hΔx⟩
        have hra : |rx (a.1.1, a.1.2)| ≤ 1 := abs_le.mpr
          ⟨by linarith [smoothRampX_nonneg (x := (a.1.1 : ℝ)) hΔx], smoothRampX_le_one hΔx⟩
        linarith [abs_sub (rx (c.1.1, c.1.2)) (rx (a.1.1, a.1.2))]
      calc |rx (c.1.1, c.1.2) - rx (a.1.1, a.1.2)| * ‖⟪siteBasis a, P.op (siteBasis c)⟫_ℂ‖
          ≤ 2 * (P.decayConst * Real.exp (-latDist a.1 c.1 / P.corrLength)) :=
            mul_le_mul hdiff (P.decay a c) (norm_nonneg _) zero_le_two
        _ = 2 * P.decayConst * Real.exp (-latDist a.1 c.1 / P.corrLength) := by ring
    have hCy_bd : ∀ a c : LatticeSite σ,
        ‖⟪siteBasis a, Cy (siteBasis c)⟫_ℂ‖ ≤
          2 * P.decayConst * Real.exp (-latDist a.1 c.1 / P.corrLength) := fun a c ↦ by
      rw [show Cy = P.op * diagMulOp ry - diagMulOp ry * P.op from rfl,
        inner_comm_diagMulOp P (smoothRampY_bdd hΔy) a c, norm_mul, Complex.norm_real,
        Real.norm_eq_abs]
      have hdiff : |ry (c.1.1, c.1.2) - ry (a.1.1, a.1.2)| ≤ 2 := by
        have hrc : |ry (c.1.1, c.1.2)| ≤ 1 := by
          dsimp only [ry]; rw [smoothRampY_def]
          exact abs_le.mpr ⟨by linarith [smoothRampX_nonneg (x := (c.1.2 : ℝ)) hΔy],
            smoothRampX_le_one hΔy⟩
        have hra : |ry (a.1.1, a.1.2)| ≤ 1 := by
          dsimp only [ry]; rw [smoothRampY_def]
          exact abs_le.mpr ⟨by linarith [smoothRampX_nonneg (x := (a.1.2 : ℝ)) hΔy],
            smoothRampX_le_one hΔy⟩
        linarith [abs_sub (ry (c.1.1, c.1.2)) (ry (a.1.1, a.1.2))]
      calc |ry (c.1.1, c.1.2) - ry (a.1.1, a.1.2)| * ‖⟪siteBasis a, P.op (siteBasis c)⟫_ℂ‖
          ≤ 2 * (P.decayConst * Real.exp (-latDist a.1 c.1 / P.corrLength)) :=
            mul_le_mul hdiff (P.decay a c) (norm_nonneg _) zero_le_two
        _ = 2 * P.decayConst * Real.exp (-latDist a.1 c.1 / P.corrLength) := by ring
    have hgeo : ∀ a c b : LatticeSite σ,
        rx (c.1.1, c.1.2) ≠ rx (a.1.1, a.1.2) →
        ry (b.1.1, b.1.2) ≠ ry (c.1.1, c.1.2) →
        latNorm a.1 + latNorm b.1 + latNorm c.1 ≤
          3 * (Δx + Δy) + 4 * (latDist a.1 c.1 + latDist c.1 b.1) := fun a c b hrx hry ↦ by
      dsimp only [rx] at hrx
      have hx : |(c.1.1 : ℝ)| ≤ Δx + |(a.1.1 : ℝ) - c.1.1| := by
        have h := distIcc0_le_of_smoothRampX_ne hΔx hrx.symm
        rw [distIcc0] at h
        have h1 : -(c.1.1 : ℝ) ≤ |((a.1.1 : ℝ) - c.1.1)| :=
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _) h)
        have h2 : (c.1.1 : ℝ) - Δx ≤ |((a.1.1 : ℝ) - c.1.1)| :=
          le_trans (le_max_right _ _) (le_trans (le_max_right _ _) h)
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
      dsimp only [ry] at hry; rw [smoothRampY_def, smoothRampY_def] at hry
      have hy : |(c.1.2 : ℝ)| ≤ Δy + |(c.1.2 : ℝ) - b.1.2| := by
        have h := distIcc0_le_of_smoothRampX_ne hΔy hry
        rw [distIcc0, abs_sub_comm (b.1.2 : ℝ) (c.1.2 : ℝ)] at h
        have h1 : -(c.1.2 : ℝ) ≤ |((c.1.2 : ℝ) - b.1.2)| :=
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _) h)
        have h2 : (c.1.2 : ℝ) - Δy ≤ |((c.1.2 : ℝ) - b.1.2)| :=
          le_trans (le_max_right _ _) (le_trans (le_max_right _ _) h)
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
      have ha1 : |(a.1.1 : ℝ)| ≤ |(c.1.1 : ℝ)| + |(a.1.1 : ℝ) - c.1.1| := by
        simpa [sub_eq_add_neg] using abs_add_le (c.1.1 : ℝ) ((a.1.1 : ℝ) - c.1.1)
      have ha2 : |(a.1.2 : ℝ)| ≤ |(c.1.2 : ℝ)| + |(a.1.2 : ℝ) - c.1.2| := by
        simpa [sub_eq_add_neg] using abs_add_le (c.1.2 : ℝ) ((a.1.2 : ℝ) - c.1.2)
      have hb1 : |(b.1.1 : ℝ)| ≤ |(c.1.1 : ℝ)| + |(c.1.1 : ℝ) - b.1.1| := by
        rw [abs_sub_comm (c.1.1 : ℝ) (b.1.1 : ℝ)]
        simpa [sub_eq_add_neg] using abs_add_le (c.1.1 : ℝ) ((b.1.1 : ℝ) - c.1.1)
      have hb2 : |(b.1.2 : ℝ)| ≤ |(c.1.2 : ℝ)| + |(c.1.2 : ℝ) - b.1.2| := by
        rw [abs_sub_comm (c.1.2 : ℝ) (b.1.2 : ℝ)]
        simpa [sub_eq_add_neg] using abs_add_le (c.1.2 : ℝ) ((b.1.2 : ℝ) - c.1.2)
      simp only [latNorm_def, latDist_def]
      have hd1 : 0 ≤ |(a.1.1 : ℝ) - c.1.1| := abs_nonneg _
      have hd2 : 0 ≤ |(a.1.2 : ℝ) - c.1.2| := abs_nonneg _
      have hd3 : 0 ≤ |(c.1.1 : ℝ) - b.1.1| := abs_nonneg _
      have hd4 : 0 ≤ |(c.1.2 : ℝ) - b.1.2| := abs_nonneg _
      linarith
    have hstep_gen : ∀ (A B : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ),
        (∀ a c : LatticeSite σ,
          ‖⟪siteBasis a, A (siteBasis c)⟫_ℂ‖ ≤
            2 * P.decayConst * Real.exp (-latDist a.1 c.1 / P.corrLength)) →
        (∀ a c : LatticeSite σ,
          ‖⟪siteBasis a, B (siteBasis c)⟫_ℂ‖ ≤
            2 * P.decayConst * Real.exp (-latDist a.1 c.1 / P.corrLength)) →
        (∀ j c k : LatticeSite σ,
          ⟪siteBasis j, A (siteBasis c)⟫_ℂ * ⟪siteBasis c, B (siteBasis k)⟫_ℂ ≠ 0 →
          latNorm j.1 + latNorm k.1 + latNorm c.1 ≤
            3 * (Δx + Δy) + 4 * (latDist j.1 c.1 + latDist c.1 k.1)) →
        ∀ j k : LatticeSite σ,
          ‖⟪siteBasis j, (A * B) (siteBasis k)⟫_ℂ‖ ≤
            (4 * P.decayConst ^ 2 * Z * Real.exp (r * (3 * (Δx + Δy)))) *
              Real.exp (-r * (latNorm j.1 + latNorm k.1)) := by
      intro A B hA hB hsupp j k
      have hterm : ∀ c : LatticeSite σ,
          ‖⟪siteBasis j, A (siteBasis c)⟫_ℂ * ⟪siteBasis c, B (siteBasis k)⟫_ℂ‖ ≤
            (4 * P.decayConst ^ 2 * Real.exp (r * (3 * (Δx + Δy))) *
              Real.exp (-r * (latNorm j.1 + latNorm k.1))) * Real.exp (-r * latNorm c.1) := by
        intro c
        by_cases h0 : ⟪siteBasis j, A (siteBasis c)⟫_ℂ * ⟪siteBasis c, B (siteBasis k)⟫_ℂ = 0
        · rw [h0, norm_zero]
          exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
            (Real.exp_nonneg _)) (Real.exp_nonneg _)) (Real.exp_nonneg _)
        · rw [norm_mul]
          refine (mul_le_mul (hA j c) (hB c k) (norm_nonneg _)
            (mul_nonneg (mul_nonneg zero_le_two P.decayConst_pos.le) (Real.exp_nonneg _))).trans ?_
          have hg := hsupp j c k h0
          have hr_eq : 1 / P.corrLength = 5 * r := by dsimp only [r]; ring
          have hlat : 0 ≤ latDist j.1 c.1 := latDist_nonneg _ _
          have hlat2 : 0 ≤ latDist c.1 k.1 := latDist_nonneg _ _
          have hexp_le : -(latDist j.1 c.1 + latDist c.1 k.1) / P.corrLength ≤
              r * (3 * (Δx + Δy)) + -r * (latNorm j.1 + latNorm k.1) + -r * latNorm c.1 := by
            rw [neg_div, div_eq_mul_inv, show (latDist j.1 c.1 + latDist c.1 k.1) * P.corrLength⁻¹ =
              (5 * r) * (latDist j.1 c.1 + latDist c.1 k.1) by rw [← hr_eq]; ring]
            nlinarith
          calc 2 * P.decayConst * Real.exp (-latDist j.1 c.1 / P.corrLength) *
                (2 * P.decayConst * Real.exp (-latDist c.1 k.1 / P.corrLength))
              = 4 * P.decayConst ^ 2 *
                  Real.exp (-(latDist j.1 c.1 + latDist c.1 k.1) / P.corrLength) := by
                rw [mul_mul_mul_comm, ← Real.exp_add]; ring_nf
            _ ≤ 4 * P.decayConst ^ 2 *
                  Real.exp (r * (3 * (Δx + Δy)) + -r * (latNorm j.1 + latNorm k.1) +
                    -r * latNorm c.1) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
            _ = _ := by rw [Real.exp_add, Real.exp_add]; ring
      rw [inner_mul_siteBasis]
      have hsum : Summable fun c : LatticeSite σ ↦
          ‖⟪siteBasis j, A (siteBasis c)⟫_ℂ * ⟪siteBasis c, B (siteBasis k)⟫_ℂ‖ :=
        (hZ_sum.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
      refine (norm_tsum_le_tsum_norm hsum).trans ?_
      refine (hsum.tsum_le_tsum hterm (hZ_sum.mul_left _)).trans_eq ?_
      rw [tsum_mul_left]
      dsimp only [Z]
      ring
    have hsupp_xy : ∀ j c k : LatticeSite σ,
        ⟪siteBasis j, Cx (siteBasis c)⟫_ℂ * ⟪siteBasis c, Cy (siteBasis k)⟫_ℂ ≠ 0 →
        latNorm j.1 + latNorm k.1 + latNorm c.1 ≤
          3 * (Δx + Δy) + 4 * (latDist j.1 c.1 + latDist c.1 k.1) := by
      intro j c k h0
      refine hgeo j c k (fun h ↦ h0 ?_) (fun h ↦ h0 ?_)
      · dsimp only [Cx]; dsimp only [rx] at h
        rw [inner_comm_diagMulOp P (smoothRampX_bdd hΔx), h, sub_self]; simp
      · dsimp only [Cy]; dsimp only [ry] at h
        rw [inner_comm_diagMulOp P (smoothRampY_bdd hΔy), h, sub_self]; simp
    have hsupp_yx : ∀ j c k : LatticeSite σ,
        ⟪siteBasis j, Cy (siteBasis c)⟫_ℂ * ⟪siteBasis c, Cx (siteBasis k)⟫_ℂ ≠ 0 →
        latNorm j.1 + latNorm k.1 + latNorm c.1 ≤
          3 * (Δx + Δy) + 4 * (latDist j.1 c.1 + latDist c.1 k.1) := by
      intro j c k h0
      have hg := hgeo k c j (fun h ↦ h0 (by
        dsimp only [Cx]; dsimp only [rx] at h
        rw [inner_comm_diagMulOp P (smoothRampX_bdd hΔx), h.symm, sub_self]; simp))
        (fun h ↦ h0 (by
        dsimp only [Cy]; dsimp only [ry] at h
        rw [inner_comm_diagMulOp P (smoothRampY_bdd hΔy), h.symm, sub_self]; simp))
      rw [add_comm (latNorm k.1) (latNorm j.1), latDist_comm k.1 c.1, latDist_comm c.1 j.1,
        add_comm (latDist c.1 k.1) (latDist j.1 c.1)] at hg
      exact hg
    exact ⟨isTraceClassOp_of_matrix_exp_decay
        (M := 4 * P.decayConst ^ 2 * Z * Real.exp (r * (3 * (Δx + Δy))))
        hr (hstep_gen Cx Cy hCx_bd hCy_bd hsupp_xy),
      isTraceClassOp_of_matrix_exp_decay
        (M := 4 * P.decayConst ^ 2 * Z * Real.exp (r * (3 * (Δx + Δy))))
        hr (hstep_gen Cy Cx hCy_bd hCx_bd hsupp_yx)⟩
  exact (((hprod_tc.1.sub hprod_tc.2).mul_left P.op).mul_right P.op)

/-- **Shifted smooth ramp commutator formula (Appendix B, Eqs. B.4–B.5)**:
Shifting the smooth half-space ramps $\Pi_x^{\Delta x}, \Pi_y^{\Delta y}$ to any lattice center
$v = (x_0, y_0) \in \mathbb{Z}^2$ preserves the global commutator trace $\nu(P)$. -/
theorem shiftedSmoothRamp_commutator_eq_chern {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) (v : ℤ × ℤ) {Δx Δy : ℝ} (hΔx : 0 < Δx) (hΔy : 0 < Δy) :
    (2 * Real.pi * Complex.I) *
        (P.op * diagMulOp (fun p ↦ smoothRampX Δx (p.1 - v.1)) * P.op *
            diagMulOp (fun p ↦ smoothRampY Δy (p.2 - v.2)) * P.op -
          P.op * diagMulOp (fun p ↦ smoothRampY Δy (p.2 - v.2)) * P.op *
            diagMulOp (fun p ↦ smoothRampX Δx (p.1 - v.1)) * P.op).operatorTrace =
      realSpaceChern P standardKitaevPartition := by
  let rx0 : ℝ × ℝ → ℝ := fun p ↦ smoothRampX Δx p.1
  let ry0 : ℝ × ℝ → ℝ := fun p ↦ smoothRampY Δy p.2
  let T₀ : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
    (P.translate v).op * diagMulOp rx0 * (P.translate v).op * diagMulOp ry0 *
      (P.translate v).op -
    (P.translate v).op * diagMulOp ry0 * (P.translate v).op * diagMulOp rx0 *
      (P.translate v).op
  have hT₀_tc : IsTraceClassOp T₀ := isTraceClassOp_smoothRamp_comm (P.translate v) hΔx hΔy
  have cX : (diagMulOp (fun p ↦ smoothRampX Δx (p.1 - v.1)) :
      SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) =
      latticeShiftOp v * diagMulOp rx0 * latticeShiftOp (-v) :=
    (@latticeShiftOp_conj_diagMulOp σ v rx0 (smoothRampX_bdd hΔx)).symm
  have cY : (diagMulOp (fun p ↦ smoothRampY Δy (p.2 - v.2)) :
      SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) =
      latticeShiftOp v * diagMulOp ry0 * latticeShiftOp (-v) :=
    (@latticeShiftOp_conj_diagMulOp σ v ry0 (smoothRampY_bdd hΔy)).symm
  have hmul : (latticeShiftOp v : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) *
      latticeShiftOp (-v) = 1 := by
    rw [latticeShiftOp_mul, add_neg_cancel, latticeShiftOp_zero]
  have h1 : ∀ X : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ,
      latticeShiftOp v * (latticeShiftOp (-v) * X) = X := fun X ↦ by
    rw [← mul_assoc, hmul, one_mul]
  have h2 : ∀ X : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ,
      (X * latticeShiftOp v) * latticeShiftOp (-v) = X := fun X ↦ by
    rw [mul_assoc, hmul, mul_one]
  have hr1 : P.op * diagMulOp (fun p ↦ smoothRampX Δx (p.1 - v.1)) * P.op *
      diagMulOp (fun p ↦ smoothRampY Δy (p.2 - v.2)) * P.op =
      latticeShiftOp v *
        ((P.translate v).op * diagMulOp rx0 * (P.translate v).op * diagMulOp ry0 *
          (P.translate v).op) * latticeShiftOp (-v) := by
    rw [cX, cY]
    dsimp only [GappedProjector.translate]
    calc P.op * (latticeShiftOp v * diagMulOp rx0 * latticeShiftOp (-v)) * P.op *
          (latticeShiftOp v * diagMulOp ry0 * latticeShiftOp (-v)) * P.op
        = (latticeShiftOp v * (latticeShiftOp (-v) * P.op)) *
            (latticeShiftOp v * diagMulOp rx0 * latticeShiftOp (-v)) * P.op *
            (latticeShiftOp v * diagMulOp ry0 * latticeShiftOp (-v)) *
            ((P.op * latticeShiftOp v) * latticeShiftOp (-v)) := by rw [h1, h2]
      _ = _ := by simp only [mul_assoc]
  have hr2 : P.op * diagMulOp (fun p ↦ smoothRampY Δy (p.2 - v.2)) * P.op *
      diagMulOp (fun p ↦ smoothRampX Δx (p.1 - v.1)) * P.op =
      latticeShiftOp v *
        ((P.translate v).op * diagMulOp ry0 * (P.translate v).op * diagMulOp rx0 *
          (P.translate v).op) * latticeShiftOp (-v) := by
    rw [cX, cY]
    dsimp only [GappedProjector.translate]
    calc P.op * (latticeShiftOp v * diagMulOp ry0 * latticeShiftOp (-v)) * P.op *
          (latticeShiftOp v * diagMulOp rx0 * latticeShiftOp (-v)) * P.op
        = (latticeShiftOp v * (latticeShiftOp (-v) * P.op)) *
            (latticeShiftOp v * diagMulOp ry0 * latticeShiftOp (-v)) * P.op *
            (latticeShiftOp v * diagMulOp rx0 * latticeShiftOp (-v)) *
            ((P.op * latticeShiftOp v) * latticeShiftOp (-v)) := by rw [h1, h2]
      _ = _ := by simp only [mul_assoc]
  have hconj : P.op * diagMulOp (fun p ↦ smoothRampX Δx (p.1 - v.1)) * P.op *
      diagMulOp (fun p ↦ smoothRampY Δy (p.2 - v.2)) * P.op -
      P.op * diagMulOp (fun p ↦ smoothRampY Δy (p.2 - v.2)) * P.op *
      diagMulOp (fun p ↦ smoothRampX Δx (p.1 - v.1)) * P.op =
      latticeShiftOp (-(-v)) * T₀ * latticeShiftOp (-v) := by
    rw [hr1, hr2, neg_neg]
    dsimp only [T₀]
    simp only [mul_sub, sub_mul, mul_assoc]
  rw [hconj, operatorTrace_conj_latticeShiftOp (-v) hT₀_tc]
  have ha2 : (4 * Real.pi * Complex.I) *
      ((P.translate v).op * spatialProj standardKitaevPartition.A * (P.translate v).op *
          spatialProj standardKitaevPartition.B * (P.translate v).op -
        (P.translate v).op * spatialProj standardKitaevPartition.B * (P.translate v).op *
          spatialProj standardKitaevPartition.A * (P.translate v).op).operatorTrace =
      alphaTwo (P.translate v) standardKitaevPartition 1 1 := by
    rw [alphaTwo_def, pow_one, pow_one]
    have hPP_mid : ∀ X Y : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ,
        ((P.translate v).op * X * (P.translate v).op) *
          ((P.translate v).op * Y * (P.translate v).op) =
          (P.translate v).op * X * (P.translate v).op * Y * (P.translate v).op := fun X Y ↦ by
      calc ((P.translate v).op * X * (P.translate v).op) *
            ((P.translate v).op * Y * (P.translate v).op)
          = (P.translate v).op * X * ((P.translate v).op * (P.translate v).op) *
              Y * (P.translate v).op := by simp only [mul_assoc]
        _ = _ := by rw [(P.translate v).isIdempotent]
    rw [hPP_mid, hPP_mid]
  exact (smoothRamp_commutator_eq_chern (P.translate v) hΔx hΔy).trans
    (ha2.trans ((alphaTwo_one_one (P.translate v) standardKitaevPartition).trans
      (realSpaceChern_translate P v)))

end LatticeTranslation

end Papers.arxiv_2211_04510
