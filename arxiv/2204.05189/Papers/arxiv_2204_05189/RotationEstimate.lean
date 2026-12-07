module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad A. Nazari, Gonzalo Seco-Granados,
   Pontus Johannisson, Henk Wymeersch, "MmWave 6D Radio Localization with a Snapshot Observation
   from a Single BS", arXiv:2204.05189 (v2), https://arxiv.org/abs/2204.05189. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_05189.GeometryModel
public import Papers.arxiv_2204_05189.HalfLineDistance
public import PaperLib.Geometry.Euclidean.Rodrigues
public import PaperLib.Dynamics.RigidBody.FrameMotion
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import Mathlib.Analysis.Complex.Trigonometric

/-!
# Step 1 UE Rotation Estimation from LoS and NLoS Directions

Formalizes Section IV-A (, Eqs. (18)–(25),
Lemmas 1–2) of Mohammad A. Nazari, Gonzalo Seco-Granados, Pontus Johannisson, and Henk Wymeersch,
*MmWave 6D Radio Localization with a Snapshot Observation from a Single BS* (`arXiv:2204.05189v2`),
proved in Lean with standard Lean axioms.

## Main declarations

* `baseLoSMatrix`, `baseLoSMatrix_mem_specialOrthogonalGroup`, `baseLoSMatrix_mulVec`,
  `baseLoSRotation`, `actSO3_baseLoSRotation`: explicit LoS rotation `R̃ ∈ SO(3)` solving
  `R̃ d_{A,0} = -R_{BS} d_{D,0}` (Eq. (18)) under the antiparallel guard `d_{A,0} ≠ R_{BS} d_{D,0}`
  (Lemma 1, Eqs. (19)–(20)), plus `baseLoSMatrix_antiparallel_singularity`,
  `baseLoSMatrix_unit_orth_approach`, `tendsto_baseLoSMatrix_of_unit_orth`, and
  `antiparallel_limit_mulVec_ne` characterizing the `0/0` singularity at `d_{A,0} = R_{BS} d_{D,0}`
  and its approach-dependent `180°` rotation limits.
* `axisAngleMatrix`, `axisAngleMatrix_eq_exp`, `axisAngleRotation`, `axisAngleRotation_add`,
  `axisAngleMatrix_injOn`: Rodrigues axis-angle rotation `Q_u(ψ)` around unit axis `u` and
  injectivity on `[0, 2π)` (Lemma 2).
* `losCompatibleRotation`, `losCompatibleRotation_mem_iff`,
  `inner_losCompatibleRotation_const`: complete parameterization `R(ψ) = R̃ Q_{d_{A,0}}(ψ)` of all
  `R ∈ SO(3)` satisfying Eq. (18) (Eq. (21)), and cone invariance of rotated NLoS arrival vectors.
* `scaledPos`, `scaledUENormOne`, `scaledPos_one_intersect_of_intersect`,
  `nlosHalfLineDistances`, `rotationSearchObjective`: BS-invariant coordinate scaling (`r = 1`,
  Eqs. (22)–(23)) and the Step 1 half-line distance search objective `‖δ(ψ)‖^2` (Eqs. (24)–(25)).
* `rotationSearchObjective_noiseless_eq_zero`, `noiseless_rotation_recovery_unique`: noiseless
  exact recovery at `ψ₀` and global uniqueness on `[0, 2π)` given at least one non-collinear
  NLoS incidence point.

## Source correspondence

* `main.tex` (,
  Lemmas 1–2, Eqs. (18)–(25)).

## Formalization notes

* Lemma 1 (`main.tex:448–462`, Eq. (19)) omits the antiparallel exclusion
  `d_{A,0} ≠ R_{BS} d_{D,0}`, where `1 - d_{A,0}ᵀ R_{BS} d_{D,0} = 0` and `d = 0`; see
  `baseLoSMatrix_antiparallel_singularity` and `tendsto_baseLoSMatrix_of_unit_orth`.
-/

@[expose] public section

namespace Papers.arxiv_2204_05189

open scoped Real Matrix InnerProductSpace

noncomputable section

/-! ### 1. Euclidean, Cross-Product, and `SO(3)` Bridges -/

section Bridges

private theorem inner_eq_dotProduct (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private theorem norm_sq_eq_dotProduct_self (u : EuclideanSpace ℝ (Fin 3)) :
    ‖u‖ ^ 2 = u.ofLp ⬝ᵥ u.ofLp := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_dotProduct]

private theorem dotProduct_self_eq_one_iff (u : EuclideanSpace ℝ (Fin 3)) :
    u.ofLp ⬝ᵥ u.ofLp = 1 ↔ ‖u‖ = 1 := by
  rw [← norm_sq_eq_dotProduct_self]
  exact ⟨fun h ↦ (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [h, one_pow]),
    fun h ↦ by rw [h, one_pow]⟩

private theorem one_sub_inner_pos_iff {u v : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    0 < 1 - ⟪u, v⟫_ℝ ↔ u ≠ v := by
  have hnorm : ‖u - v‖ ^ 2 = 2 * (1 - ⟪u, v⟫_ℝ) := by rw [norm_sub_sq_real, hu, hv]; ring
  constructor
  · intro hpos heq
    subst heq
    rw [real_inner_self_eq_norm_sq, hv, one_pow, sub_self] at hpos
    exact lt_irrefl 0 hpos
  · intro hne
    have hsq : 0 < ‖u - v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    linarith

private theorem one_sub_inner_ne_zero_iff {u v : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    1 - ⟪u, v⟫_ℝ ≠ 0 ↔ u ≠ v := by
  refine ⟨fun hne heq ↦ hne ?_, fun hne ↦ ((one_sub_inner_pos_iff hu hv).mpr hne).ne'⟩
  rw [heq, real_inner_self_eq_norm_sq, hv, one_pow, sub_self]

/-- `actSO3 R 0 = 0`. -/
@[simp]
theorem actSO3_zero (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : actSO3 R 0 = 0 := by
  ext i; simp [actSO3_apply]

/-- `crossVec` negates under negation in the left argument. -/
@[simp]
theorem crossVec_neg_left (u v : EuclideanSpace ℝ (Fin 3)) :
    crossVec (-u) v = -crossVec u v := by
  ext i
  change (crossProduct (-u.ofLp) v.ofLp) i = -(crossProduct u.ofLp v.ofLp) i
  rw [map_neg, LinearMap.neg_apply, Pi.neg_apply]

/-- `crossVec` negates under negation in the right argument. -/
@[simp]
theorem crossVec_neg_right (u v : EuclideanSpace ℝ (Fin 3)) :
    crossVec u (-v) = -crossVec u v := by
  ext i
  change (crossProduct u.ofLp (-v.ofLp)) i = -(crossProduct u.ofLp v.ofLp) i
  rw [map_neg, Pi.neg_apply]

/-- `actSO3 R` preserves `crossVec`. -/
@[simp]
theorem crossVec_actSO3 (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    crossVec (actSO3 R u) (actSO3 R v) = actSO3 R (crossVec u v) := by
  ext i
  change (((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u.ofLp) ⨯₃
      ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v.ofLp)) i =
    ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (u.ofLp ⨯₃ v.ofLp)) i
  rw [Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup R.2]

private theorem cross_norm_sq_smul_eq' (u v x : Fin 3 → ℝ) :
    (u ⨯₃ v ⬝ᵥ u ⨯₃ v) • x =
      (u ⨯₃ v ⬝ᵥ x) • (u ⨯₃ v) +
        (v ⬝ᵥ v * (u ⬝ᵥ x) - u ⬝ᵥ v * (v ⬝ᵥ x)) • u +
        (u ⬝ᵥ u * (v ⬝ᵥ x) - u ⬝ᵥ v * (u ⬝ᵥ x)) • v := by
  have h1 := cross_cross_eq_smul_sub_smul (u ⨯₃ v) x (u ⨯₃ v)
  rw [cross_cross_eq_smul_sub_smul u v x, map_sub, LinearMap.sub_apply, map_smul,
    LinearMap.smul_apply, map_smul, LinearMap.smul_apply, cross_cross_eq_smul_sub_smul' v u v,
    cross_cross_eq_smul_sub_smul' u u v, dotProduct_comm x (u ⨯₃ v)] at h1
  ext i
  have h2i := congrArg (fun f : Fin 3 → ℝ ↦ f i) h1
  dsimp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h2i ⊢
  linarith

/-- Any `R ∈ SO(3)` fixing two non-collinear vectors `u, v` is the identity `1`. -/
theorem eq_one_of_mem_specialOrthogonalGroup_of_fix_noncollinear
    {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ} {u v : EuclideanSpace ℝ (Fin 3)}
    (hcr : crossVec u v ≠ 0) (hu : actSO3 R u = u) (hv : actSO3 R v = v) :
    R = 1 := by
  have hRu : (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u.ofLp = u.ofLp := congrArg WithLp.ofLp hu
  have hRv : (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v.ofLp = v.ofLp := congrArg WithLp.ofLp hv
  have hRuv : (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (u.ofLp ⨯₃ v.ofLp) = u.ofLp ⨯₃ v.ofLp :=
    congrArg WithLp.ofLp
      (show actSO3 R (crossVec u v) = crossVec u v by rw [← crossVec_actSO3, hu, hv])
  have hdot : u.ofLp ⨯₃ v.ofLp ⬝ᵥ u.ofLp ⨯₃ v.ofLp ≠ 0 := fun h0 ↦ hcr <| by
    ext i; exact congrFun (dotProduct_self_eq_zero.mp h0) i
  refine Subtype.ext (Matrix.ext_of_mulVec_single fun k ↦ ?_)
  let x : Fin 3 → ℝ := Pi.single k 1
  have hmul : (u.ofLp ⨯₃ v.ofLp ⬝ᵥ u.ofLp ⨯₃ v.ofLp) •
      ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) =
      (u.ofLp ⨯₃ v.ofLp ⬝ᵥ u.ofLp ⨯₃ v.ofLp) • x := by
    rw [← Matrix.mulVec_smul, cross_norm_sq_smul_eq' u.ofLp v.ofLp x, Matrix.mulVec_add,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hRuv, hRu, hRv]
  change (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x = (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x
  rw [Matrix.one_mulVec]
  exact smul_right_injective (Fin 3 → ℝ) hdot hmul

end Bridges

/-! ### 2. Lemma 1: LoS Base Rotation `R̃` (Eqs. (18)–(20)) -/

section BaseLoSRotation

open scoped Topology

/-- Explicit base LoS rotation matrix formula (Lemma 1, Eqs. (19)–(20), `main.tex:451–460`):
`R̃ = I + [d]_× + (1 / (1 - d_{A,0}ᵀ target)) [d]_×²` where `d = -d_{A,0} × target`. -/
def baseLoSMatrix (dA0 target : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  let d := crossVec (-dA0) target
  1 + TauCeti.crossProductMatrix ℝ d.ofLp +
    (1 / (1 - ⟪dA0, target⟫_ℝ)) • (TauCeti.crossProductMatrix ℝ d.ofLp) ^ 2

/-- Definitional unfolding of `baseLoSMatrix`. -/
theorem baseLoSMatrix_def (dA0 target : EuclideanSpace ℝ (Fin 3)) :
    baseLoSMatrix dA0 target =
      let d := crossVec (-dA0) target
      1 + TauCeti.crossProductMatrix ℝ d.ofLp +
        (1 / (1 - ⟪dA0, target⟫_ℝ)) • (TauCeti.crossProductMatrix ℝ d.ofLp) ^ 2 :=
  rfl

/-- Antiparallel singularity of Lemma 1 (, Eq. (19)
, `main.tex:448–462`): at `target = u` on `S²`, both the denominator
`1 - ⟪u, u⟫_ℝ` and the axis `d = -u × u` vanish identically, forming a `0/0` indeterminate
expression. -/
theorem baseLoSMatrix_antiparallel_singularity {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    1 - ⟪u, u⟫_ℝ = 0 ∧ crossVec (-u) u = 0 := by
  refine ⟨?_, ?_⟩
  · rw [real_inner_self_eq_norm_sq, hu, one_pow, sub_self]
  · rw [crossVec_neg_left, crossVec_self, neg_zero]

/-- Division-free expansion of `baseLoSMatrix` along a unit-speed orthonormal approach arc
`target(θ) = cos θ • u + sin θ • w` for `θ ∈ (0, π)`, where `0 < 1 - cos θ`:
`baseLoSMatrix u target = 1 + sin θ • [k]_× + (1 + cos θ) • [k]_×²` with `k = -(u × w)`. -/
theorem baseLoSMatrix_unit_orth_approach {u w : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1) (_hw : ‖w‖ = 1) (huw : ⟪u, w⟫_ℝ = 0)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    let target := Real.cos θ • u + Real.sin θ • w
    let k := -crossVec u w
    baseLoSMatrix u target =
      1 + Real.sin θ • TauCeti.crossProductMatrix ℝ k.ofLp +
        (1 + Real.cos θ) • (TauCeti.crossProductMatrix ℝ k.ofLp) ^ 2 := by
  intro target k
  have hd : crossVec (-u) target = Real.sin θ • k := by
    ext i
    change (crossProduct (-u.ofLp) (Real.cos θ • u.ofLp + Real.sin θ • w.ofLp)) i =
      Real.sin θ * (-(u.ofLp ⨯₃ w.ofLp) i)
    rw [map_neg, LinearMap.neg_apply, map_add, map_smul, map_smul, Pi.neg_apply, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, cross_self, Pi.zero_apply, smul_zero, zero_add, smul_eq_mul]
    ring
  have hinner : ⟪u, target⟫_ℝ = Real.cos θ := by
    dsimp [target]
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hu,
      one_pow, mul_one, huw, mul_zero, add_zero]
  have hcos_lt : Real.cos θ < 1 := by
    simpa using Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
      ⟨hθ.1.le, hθ.2.le⟩ hθ.1
  have hden_ne : 1 - Real.cos θ ≠ 0 := sub_ne_zero.mpr hcos_lt.ne'
  have hd_ofLp : (crossVec (-u) target).ofLp = Real.sin θ • k.ofLp := by
    rw [hd]; rfl
  have hN : TauCeti.crossProductMatrix ℝ (crossVec (-u) target).ofLp =
      Real.sin θ • TauCeti.crossProductMatrix ℝ k.ofLp := by
    rw [hd_ofLp, map_smul]
  have hN2 : (TauCeti.crossProductMatrix ℝ (crossVec (-u) target).ofLp) ^ 2 =
      Real.sin θ ^ 2 • (TauCeti.crossProductMatrix ℝ k.ofLp) ^ 2 := by
    rw [hN, pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, ← pow_two]
  have hcoeff : (1 / (1 - Real.cos θ)) * Real.sin θ ^ 2 = 1 + Real.cos θ := by
    have hsq : Real.sin θ ^ 2 = (1 - Real.cos θ) * (1 + Real.cos θ) := by
      have hsc := Real.sin_sq_add_cos_sq θ
      linarith
    rw [hsq, one_div, inv_mul_cancel_left₀ hden_ne]
  rw [baseLoSMatrix_def]
  change 1 + TauCeti.crossProductMatrix ℝ (crossVec (-u) target).ofLp +
      (1 / (1 - ⟪u, target⟫_ℝ)) •
        (TauCeti.crossProductMatrix ℝ (crossVec (-u) target).ofLp) ^ 2 = _
  rw [hinner, hN2, hN, smul_smul, hcoeff]

/-- Approach-dependent limit at the antiparallel `0/0` singularity of Lemma 1 (Eq. (19),
`main.tex:448–462`): along `θ ↦ cos θ • u + sin θ • w` as `θ → 0⁺`, `baseLoSMatrix` converges to
the `180°` rotation `1 + 2 • [-(u × w)]_×²`. -/
theorem tendsto_baseLoSMatrix_of_unit_orth {u w : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (huw : ⟪u, w⟫_ℝ = 0) :
    Filter.Tendsto (fun θ : ℝ ↦ baseLoSMatrix u (Real.cos θ • u + Real.sin θ • w)) (𝓝[>] 0)
      (nhds (1 + (2 : ℝ) • (TauCeti.crossProductMatrix ℝ (-crossVec u w).ofLp) ^ 2)) := by
  let K : Matrix (Fin 3) (Fin 3) ℝ := TauCeti.crossProductMatrix ℝ (-crossVec u w).ofLp
  let g : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun θ ↦ 1 + Real.sin θ • K + (1 + Real.cos θ) • K ^ 2
  have hg_cont : Continuous g :=
    (continuous_const.add (Real.continuous_sin.smul continuous_const)).add
      ((continuous_const.add Real.continuous_cos).smul continuous_const)
  have hg_lim : Filter.Tendsto g (𝓝[>] 0) (nhds (1 + (2 : ℝ) • K ^ 2)) := by
    have hg0 : g 0 = 1 + (2 : ℝ) • K ^ 2 := by
      simp only [g, Real.sin_zero, Real.cos_zero, zero_smul, add_zero, one_add_one_eq_two]
    rw [← hg0]
    exact hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : g =ᶠ[𝓝[>] (0 : ℝ)] fun θ ↦ baseLoSMatrix u (Real.cos θ • u + Real.sin θ • w) := by
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
    exact (baseLoSMatrix_unit_orth_approach hu hw huw hθ).symm
  exact hg_lim.congr' hev

/-- Every orthonormal approach limit `1 + 2 • [-(u × w)]_×²` maps `u` to `-u` (and hence never
equals `u` or `I`), showing why the `0/0` singularity of Eq. (19) has approach-dependent `180°`
rotation limits rather than `I`. -/
theorem antiparallel_limit_mulVec_ne {u w : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (huw : ⟪u, w⟫_ℝ = 0) :
    (1 + (2 : ℝ) • (TauCeti.crossProductMatrix ℝ (-crossVec u w).ofLp) ^ 2) *ᵥ u.ofLp =
        (-u).ofLp ∧
      (1 + (2 : ℝ) • (TauCeti.crossProductMatrix ℝ (-crossVec u w).ofLp) ^ 2) *ᵥ u.ofLp ≠
        u.ofLp := by
  let k : EuclideanSpace ℝ (Fin 3) := -crossVec u w
  have hk_dot : k.ofLp ⬝ᵥ k.ofLp = 1 := by
    rw [← norm_sq_eq_dotProduct_self]
    dsimp [k]
    rw [norm_neg, norm_sq_crossVec_of_unit hu hw, huw]
    ring
  have hku : k.ofLp ⬝ᵥ u.ofLp = 0 := by
    rw [← inner_eq_dotProduct]
    dsimp [k]
    rw [inner_neg_left, inner_crossVec_left, neg_zero]
  have hK2u : ((TauCeti.crossProductMatrix ℝ k.ofLp) ^ 2) *ᵥ u.ofLp = -u.ofLp := by
    rw [Matrix.crossProductMatrix_sq_mulVec, hku, hk_dot, zero_smul, one_smul, zero_sub]
  have hmul :
      (1 + (2 : ℝ) • (TauCeti.crossProductMatrix ℝ k.ofLp) ^ 2) *ᵥ u.ofLp = (-u).ofLp := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hK2u]
    ext i
    change u.ofLp i + 2 * (-u.ofLp i) = -u.ofLp i
    ring
  refine ⟨hmul, fun heq ↦ ?_⟩
  rw [hmul] at heq
  have hu0 : u = 0 := by
    ext i
    have hi := congrFun heq i
    change -u.ofLp i = u.ofLp i at hi
    change u.ofLp i = 0
    linarith
  rw [hu0, norm_zero] at hu
  norm_num at hu

/-- When `target = -dA0`, `d = 0` and `baseLoSMatrix dA0 (-dA0) = 1`. -/
theorem baseLoSMatrix_neg_self (u : EuclideanSpace ℝ (Fin 3)) : baseLoSMatrix u (-u) = 1 := by
  simp [baseLoSMatrix_def]

/-- Pure hat-algebra orthogonality: `(baseLoSMatrix dA0 target)ᵀ * baseLoSMatrix dA0 target = 1`
whenever `‖dA0‖ = 1`, `‖target‖ = 1`, and `dA0 ≠ target`. -/
theorem baseLoSMatrix_transpose_mul_self {dA0 target : EuclideanSpace ℝ (Fin 3)}
    (hA : ‖dA0‖ = 1) (hT : ‖target‖ = 1) (hne : dA0 ≠ target) :
    (baseLoSMatrix dA0 target)ᵀ * baseLoSMatrix dA0 target = 1 := by
  set d := crossVec (-dA0) target
  set N := TauCeti.crossProductMatrix ℝ d.ofLp
  set c := ⟪dA0, target⟫_ℝ
  set α := 1 / (1 - c)
  have h1c_ne : 1 - c ≠ 0 := (one_sub_inner_ne_zero_iff hA hT).mpr hne
  have hd_dot : d.ofLp ⬝ᵥ d.ofLp = 1 - c ^ 2 := by
    rw [← norm_sq_eq_dotProduct_self,
      norm_sq_crossVec_of_unit (d₁ := -dA0) (by simpa using hA) hT, inner_neg_left, neg_sq]
  have hN3 : N ^ 3 = -((1 - c ^ 2) • N) := by
    simpa [N, hd_dot] using Matrix.crossProductMatrix_cube (R := ℝ) d.ofLp
  have hN3_l : N * N ^ 2 = -((1 - c ^ 2) • N) := by rw [← pow_succ' N 2, hN3]
  have hN3_r : N ^ 2 * N = -((1 - c ^ 2) • N) := by rw [← pow_succ N 2, hN3]
  have hN2_N2 : N ^ 2 * N ^ 2 = -((1 - c ^ 2) • N ^ 2) := by
    calc N ^ 2 * N ^ 2
        = (N ^ 2 * N) * N := by nth_rw 2 [pow_two N]; rw [← mul_assoc]
      _ = -((1 - c ^ 2) • N) * N := by rw [hN3_r]
      _ = -((1 - c ^ 2) • N ^ 2) := by rw [Matrix.neg_mul, Matrix.smul_mul, ← pow_two N]
  have hNt : Nᵀ = -N := TauCeti.transpose_crossProductMatrix d.ofLp
  have hN2t : (N ^ 2)ᵀ = N ^ 2 := by
    rw [pow_two, Matrix.transpose_mul, hNt, neg_mul_neg, ← pow_two]
  have hMt : (baseLoSMatrix dA0 target)ᵀ = 1 - N + α • N ^ 2 := by
    rw [baseLoSMatrix_def]
    change (1 + N + α • N ^ 2)ᵀ = 1 - N + α • N ^ 2
    rw [Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_one,
      Matrix.transpose_smul, hNt, hN2t, sub_eq_add_neg]
  have hcoeff : 2 * α - 1 - α ^ 2 * (1 - c ^ 2) = 0 := by
    dsimp [α]; field_simp [h1c_ne]; ring
  have hM : baseLoSMatrix dA0 target = 1 + N + α • N ^ 2 := rfl
  rw [hMt, hM]
  calc (1 - N + α • N ^ 2) * (1 + N + α • N ^ 2)
      = 1 + (2 * α - 1 - α ^ 2 * (1 - c ^ 2)) • N ^ 2 := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
          Matrix.smul_mul, Matrix.mul_smul]
        rw [← pow_two N, hN3_l, hN3_r, hN2_N2]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
          smul_eq_mul]
        ring
    _ = 1 := by rw [hcoeff, zero_smul, add_zero]

/-- When `crossVec (-dA0) target ≠ 0` (i.e. `|⟪dA0, target⟫_ℝ| < 1`), `baseLoSMatrix` coincides
with `NormedSpace.exp (θ • (unitNormalize d)̂)` for `θ = arccos (-⟪dA0, target⟫_ℝ)`. -/
theorem baseLoSMatrix_eq_exp_of_cross_ne_zero {dA0 target : EuclideanSpace ℝ (Fin 3)}
    (hA : ‖dA0‖ = 1) (hT : ‖target‖ = 1) (hcr : crossVec (-dA0) target ≠ 0) :
    baseLoSMatrix dA0 target =
      NormedSpace.exp
        (Real.arccos (-⟪dA0, target⟫_ℝ) •
          TauCeti.crossProductMatrix ℝ (unitNormalize (crossVec (-dA0) target)).ofLp) := by
  set d := crossVec (-dA0) target
  set n := unitNormalize d
  set c := ⟪dA0, target⟫_ℝ
  have hcr0 : crossVec dA0 target ≠ 0 := fun h0 ↦
    hcr (by change crossVec (-dA0) target = 0; rw [crossVec_neg_left, h0, neg_zero])
  have h1c_ne : 1 - c ≠ 0 := by
    have hlt := (crossVec_ne_zero_iff_abs_inner_lt_one hA hT).mp hcr0
    linarith [(abs_lt.mp hlt).2]
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hcr
  have hd_sq : ‖d‖ ^ 2 = 1 - c ^ 2 := by
    dsimp [d, c]
    rw [norm_sq_crossVec_of_unit (d₁ := -dA0) (by simpa using hA) hT, inner_neg_left, neg_sq]
  have hn_dot : n.ofLp ⬝ᵥ n.ofLp = 1 :=
    (dotProduct_self_eq_one_iff n).mpr (norm_unitNormalize hcr)
  have hsin : Real.sin (Real.arccos (-c)) = ‖d‖ := by
    rw [Real.sin_arccos, show 1 - (-c) ^ 2 = ‖d‖ ^ 2 by rw [hd_sq]; ring,
      Real.sqrt_sq hd_pos.le]
  have hcos : Real.cos (Real.arccos (-c)) = -c := by
    have hcs : |c| ≤ 1 := by
      dsimp [c]
      calc |⟪dA0, target⟫_ℝ| ≤ ‖dA0‖ * ‖target‖ := abs_real_inner_le_norm dA0 target
        _ = 1 := by rw [hA, hT, mul_one]
    rcases abs_le.mp hcs with ⟨hc1, hc2⟩
    exact Real.cos_arccos (by linarith) (by linarith)
  have hd_eq : d.ofLp = ‖d‖ • n.ofLp := by
    ext i
    change d.ofLp i = ‖d‖ * (‖d‖⁻¹ * d.ofLp i)
    rw [← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul]
  have hN_eq : TauCeti.crossProductMatrix ℝ d.ofLp =
      ‖d‖ • TauCeti.crossProductMatrix ℝ n.ofLp := by rw [hd_eq, map_smul]
  have hN2_eq : TauCeti.crossProductMatrix ℝ d.ofLp ^ 2 =
      (1 - c ^ 2) • TauCeti.crossProductMatrix ℝ n.ofLp ^ 2 := by
    rw [hN_eq, pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hd_sq, ← pow_two]
  have hcoeff : (1 / (1 - c)) * (1 - c ^ 2) = 1 - Real.cos (Real.arccos (-c)) := by
    rw [hcos]; field_simp [h1c_ne]; ring
  rw [Matrix.exp_smul_crossProductMatrix_of_unit hn_dot, baseLoSMatrix_def]
  change 1 + TauCeti.crossProductMatrix ℝ d.ofLp +
      (1 / (1 - c)) • TauCeti.crossProductMatrix ℝ d.ofLp ^ 2 = _
  rw [hN2_eq, hN_eq, smul_smul, hsin, hcoeff]

/-- **Lemma 1 (SO(3) membership)**: `baseLoSMatrix dA0 target ∈ SO(3)` whenever `‖dA0‖ = 1`,
`‖target‖ = 1`, and `dA0 ≠ target`. -/
theorem baseLoSMatrix_mem_specialOrthogonalGroup {dA0 target : EuclideanSpace ℝ (Fin 3)}
    (hA : ‖dA0‖ = 1) (hT : ‖target‖ = 1) (hne : dA0 ≠ target) :
    baseLoSMatrix dA0 target ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  by_cases hcr : crossVec (-dA0) target = 0
  · have hsq : 1 - ⟪dA0, target⟫_ℝ ^ 2 = 0 := by
      have h1 := norm_sq_crossVec_of_unit (d₁ := -dA0) (by simpa using hA) hT
      rw [hcr, norm_zero, zero_pow two_ne_zero, inner_neg_left, neg_sq] at h1
      exact h1.symm
    have h1c_ne : 1 - ⟪dA0, target⟫_ℝ ≠ 0 := (one_sub_inner_ne_zero_iff hA hT).mpr hne
    have hc_neg1 : ⟪dA0, target⟫_ℝ = -1 :=
      (sq_eq_one_iff.mp (by linarith : ⟪dA0, target⟫_ℝ ^ 2 = 1)).resolve_left
        fun hc ↦ h1c_ne (by linarith)
    have ht_eq : target = -dA0 := by
      have hnorm_sq : ‖target + dA0‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, hT, hA, real_inner_comm, hc_neg1]; ring
      exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq))
    rw [ht_eq, baseLoSMatrix_neg_self]
    exact (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ).2
  · rw [baseLoSMatrix_eq_exp_of_cross_ne_zero hA hT hcr]
    exact Dynamics.exp_crossProductMatrix_mem_specialOrthogonalGroup _ _

/-- **Lemma 1 (LoS alignment)**: `baseLoSMatrix dA0 target *ᵥ dA0.ofLp = (-target).ofLp`
whenever `‖dA0‖ = 1`, `‖target‖ = 1`, and `dA0 ≠ target`. -/
theorem baseLoSMatrix_mulVec {dA0 target : EuclideanSpace ℝ (Fin 3)}
    (hA : ‖dA0‖ = 1) (hT : ‖target‖ = 1) (hne : dA0 ≠ target) :
    baseLoSMatrix dA0 target *ᵥ dA0.ofLp = (-target).ofLp := by
  set d := crossVec (-dA0) target
  set N := TauCeti.crossProductMatrix ℝ d.ofLp
  set c := ⟪dA0, target⟫_ℝ
  have h1c_ne : 1 - c ≠ 0 := (one_sub_inner_ne_zero_iff hA hT).mpr hne
  have hd_dot : d.ofLp ⬝ᵥ d.ofLp = 1 - c ^ 2 := by
    rw [← norm_sq_eq_dotProduct_self,
      norm_sq_crossVec_of_unit (d₁ := -dA0) (by simpa using hA) hT, inner_neg_left, neg_sq]
  have hdu : d.ofLp ⬝ᵥ dA0.ofLp = 0 := by
    rw [← inner_eq_dotProduct]
    change ⟪crossVec (-dA0) target, dA0⟫_ℝ = 0
    simp
  have hNu : N *ᵥ dA0.ofLp = c • dA0.ofLp - target.ofLp := by
    rw [TauCeti.crossProductMatrix_mulVec]
    change ((-dA0.ofLp) ⨯₃ target.ofLp) ⨯₃ dA0.ofLp = _
    rw [cross_cross_eq_smul_sub_smul, neg_dotProduct,
      (dotProduct_self_eq_one_iff dA0).mpr hA, dotProduct_comm target.ofLp dA0.ofLp,
      ← inner_eq_dotProduct]
    change ((-1 : ℝ) • target.ofLp - c • (-dA0.ofLp)) = c • dA0.ofLp - target.ofLp
    module
  have hN2u : (N ^ 2) *ᵥ dA0.ofLp = -(1 - c ^ 2) • dA0.ofLp := by
    rw [Matrix.crossProductMatrix_sq_mulVec, hdu, hd_dot, zero_smul, zero_sub, neg_smul]
  rw [baseLoSMatrix_def]
  change (1 + N + (1 / (1 - c)) • N ^ 2) *ᵥ dA0.ofLp = (-target).ofLp
  rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    hNu, hN2u, smul_smul]
  have hcoeff : 1 + c + (1 / (1 - c)) * (-(1 - c ^ 2)) = 0 := by
    field_simp [h1c_ne]; ring
  ext i
  have hi : (dA0.ofLp + (c • dA0.ofLp - target.ofLp) +
      ((1 / (1 - c)) * -(1 - c ^ 2)) • dA0.ofLp) i =
      ((1 + c + (1 / (1 - c)) * (-(1 - c ^ 2))) • dA0.ofLp - target.ofLp) i := by
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hi, hcoeff, zero_smul, zero_sub]; rfl

/-- Explicit `SO(3)` element `R̃` solving `R̃ d_{A,0} = -R_{BS} d_{D,0}` (Eqs. (18)–(19)) under
the antiparallel guard `d_{A,0} ≠ R_{BS} d_{D,0}`. -/
def baseLoSRotation (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (dA0 dD0 : EuclideanSpace ℝ (Fin 3)) (hA : ‖dA0‖ = 1) (hD : ‖dD0‖ = 1)
    (hne : dA0 ≠ actSO3 RBS dD0) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨baseLoSMatrix dA0 (actSO3 RBS dD0),
    baseLoSMatrix_mem_specialOrthogonalGroup hA (by simpa [norm_actSO3] using hD) hne⟩

/-- Underlying `3 × 3` matrix of `baseLoSRotation`. -/
theorem baseLoSRotation_coe (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (dA0 dD0 : EuclideanSpace ℝ (Fin 3)) (hA : ‖dA0‖ = 1) (hD : ‖dD0‖ = 1)
    (hne : dA0 ≠ actSO3 RBS dD0) :
    (baseLoSRotation RBS dA0 dD0 hA hD hne : Matrix (Fin 3) (Fin 3) ℝ) =
      baseLoSMatrix dA0 (actSO3 RBS dD0) :=
  rfl

/-- **Lemma 1 (Eq. (18) solved)**: `actSO3 (baseLoSRotation ...) dA0 = -actSO3 RBS dD0`. -/
@[simp]
theorem actSO3_baseLoSRotation (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (dA0 dD0 : EuclideanSpace ℝ (Fin 3)) (hA : ‖dA0‖ = 1) (hD : ‖dD0‖ = 1)
    (hne : dA0 ≠ actSO3 RBS dD0) :
    actSO3 (baseLoSRotation RBS dA0 dD0 hA hD hne) dA0 = -actSO3 RBS dD0 := by
  ext i
  rw [actSO3_apply, baseLoSRotation_coe,
    baseLoSMatrix_mulVec hA (by simpa [norm_actSO3] using hD) hne]

end BaseLoSRotation

/-! ### 3. Lemma 2: Rodrigues Axis-Angle Matrix `Q_u(ψ)` -/

section AxisAngleRotation

/-- Rodrigues axis-angle rotation matrix `Q_u(ψ)` around `u` by angle `ψ` (`main.tex:470`):
`Q_u(ψ) = (sin ψ) [u]_× + (cos ψ)(I - u uᵀ) + u uᵀ`. -/
def axisAngleMatrix (u : EuclideanSpace ℝ (Fin 3)) (ψ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Real.sin ψ • TauCeti.crossProductMatrix ℝ u.ofLp +
    Real.cos ψ • (1 - Matrix.vecMulVec u.ofLp u.ofLp) +
    Matrix.vecMulVec u.ofLp u.ofLp

/-- Definitional unfolding of `axisAngleMatrix`. -/
theorem axisAngleMatrix_def (u : EuclideanSpace ℝ (Fin 3)) (ψ : ℝ) :
    axisAngleMatrix u ψ =
      Real.sin ψ • TauCeti.crossProductMatrix ℝ u.ofLp +
        Real.cos ψ • (1 - Matrix.vecMulVec u.ofLp u.ofLp) +
        Matrix.vecMulVec u.ofLp u.ofLp :=
  rfl

/-- `axisAngleMatrix u 0 = 1`. -/
@[simp]
theorem axisAngleMatrix_zero (u : EuclideanSpace ℝ (Fin 3)) : axisAngleMatrix u 0 = 1 := by
  simp [axisAngleMatrix_def]

/-- **Lemma 2 (exponential identification)**: for a unit vector `u` (`‖u‖ = 1`),
`axisAngleMatrix u ψ = NormedSpace.exp (ψ • TauCeti.crossProductMatrix ℝ u.ofLp)`. -/
theorem axisAngleMatrix_eq_exp {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) (ψ : ℝ) :
    axisAngleMatrix u ψ = NormedSpace.exp (ψ • TauCeti.crossProductMatrix ℝ u.ofLp) := by
  have hu_dot : u.ofLp ⬝ᵥ u.ofLp = 1 := (dotProduct_self_eq_one_iff u).mpr hu
  rw [Matrix.exp_smul_crossProductMatrix_of_unit hu_dot ψ, Matrix.crossProductMatrix_sq,
    hu_dot, one_smul, axisAngleMatrix_def]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  ring

/-- `axisAngleMatrix u ψ ∈ SO(3)` whenever `‖u‖ = 1`. -/
theorem axisAngleMatrix_mem_specialOrthogonalGroup {u : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1) (ψ : ℝ) :
    axisAngleMatrix u ψ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [axisAngleMatrix_eq_exp hu]
  exact Dynamics.exp_crossProductMatrix_mem_specialOrthogonalGroup _ _

/-- Axis-angle rotation `Q_u(ψ)` packaged as an element of `SO(3)`. -/
def axisAngleRotation (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) (ψ : ℝ) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨axisAngleMatrix u ψ, axisAngleMatrix_mem_specialOrthogonalGroup hu ψ⟩

/-- Underlying `3 × 3` matrix of `axisAngleRotation`. -/
theorem axisAngleRotation_coe (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) (ψ : ℝ) :
    (axisAngleRotation u hu ψ : Matrix (Fin 3) (Fin 3) ℝ) = axisAngleMatrix u ψ :=
  rfl

/-- `axisAngleRotation u hu 0 = 1`. -/
@[simp]
theorem axisAngleRotation_zero (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) :
    axisAngleRotation u hu 0 = 1 := by
  ext i j; simp [axisAngleRotation_coe]

/-- `axisAngleMatrix u ψ` fixes `u` when `‖u‖ = 1`. -/
theorem axisAngleMatrix_mulVec_self {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) (ψ : ℝ) :
    axisAngleMatrix u ψ *ᵥ u.ofLp = u.ofLp := by
  have hu_dot : u.ofLp ⬝ᵥ u.ofLp = 1 := (dotProduct_self_eq_one_iff u).mpr hu
  rw [axisAngleMatrix_eq_exp hu, Matrix.exp_smul_crossProductMatrix_mulVec_of_unit hu_dot,
    cross_self, smul_zero, add_zero, hu_dot, mul_one, ← add_smul,
    show Real.cos ψ + (1 - Real.cos ψ) = 1 by ring, one_smul]

/-- `axisAngleRotation u hu ψ` leaves the axis `u` invariant (`main.tex:481`). -/
@[simp]
theorem actSO3_axisAngleRotation_self (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) (ψ : ℝ) :
    actSO3 (axisAngleRotation u hu ψ) u = u := by
  ext i; rw [actSO3_apply, axisAngleRotation_coe, axisAngleMatrix_mulVec_self hu ψ]

/-- Group homomorphism law for `axisAngleMatrix`:
`axisAngleMatrix u (ψ₁ + ψ₂) = axisAngleMatrix u ψ₁ * axisAngleMatrix u ψ₂`. -/
theorem axisAngleMatrix_add {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) (ψ₁ ψ₂ : ℝ) :
    axisAngleMatrix u (ψ₁ + ψ₂) = axisAngleMatrix u ψ₁ * axisAngleMatrix u ψ₂ := by
  set A := TauCeti.crossProductMatrix ℝ u.ofLp
  have hcomm : Commute (ψ₁ • A) (ψ₂ • A) := (Commute.refl A).smul_left ψ₁ |>.smul_right ψ₂
  rw [axisAngleMatrix_eq_exp hu, axisAngleMatrix_eq_exp hu, axisAngleMatrix_eq_exp hu, add_smul]
  exact Matrix.exp_add_of_commute (ψ₁ • A) (ψ₂ • A) hcomm

/-- Group homomorphism law for `axisAngleRotation`. -/
theorem axisAngleRotation_add (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) (ψ₁ ψ₂ : ℝ) :
    axisAngleRotation u hu (ψ₁ + ψ₂) =
      axisAngleRotation u hu ψ₁ * axisAngleRotation u hu ψ₂ := by
  ext i j; exact congrFun₂ (axisAngleMatrix_add hu ψ₁ ψ₂) i j

/-- Inverse law: `axisAngleRotation u hu (-ψ) = (axisAngleRotation u hu ψ)⁻¹`. -/
theorem axisAngleRotation_neg (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) (ψ : ℝ) :
    axisAngleRotation u hu (-ψ) = (axisAngleRotation u hu ψ)⁻¹ :=
  eq_inv_of_mul_eq_one_left
    (by rw [← axisAngleRotation_add, neg_add_cancel, axisAngleRotation_zero])

/-- `2π`-periodicity of `axisAngleMatrix`. -/
theorem axisAngleMatrix_add_two_pi (u : EuclideanSpace ℝ (Fin 3)) (ψ : ℝ) :
    axisAngleMatrix u (ψ + 2 * Real.pi) = axisAngleMatrix u ψ := by
  simp [axisAngleMatrix_def, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- `2π`-periodicity of `axisAngleRotation`. -/
theorem axisAngleRotation_add_two_pi (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) (ψ : ℝ) :
    axisAngleRotation u hu (ψ + 2 * Real.pi) = axisAngleRotation u hu ψ := by
  ext i j; exact congrFun₂ (axisAngleMatrix_add_two_pi u ψ) i j

/-- Injectivity of `axisAngleMatrix u` on `[0, 2π)` whenever `‖u‖ = 1`. -/
theorem axisAngleMatrix_injOn {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    Set.InjOn (axisAngleMatrix u) (Set.Ico 0 (2 * Real.pi)) := by
  intro ψ₁ hψ₁ ψ₂ hψ₂ heq
  have hu_dot : u.ofLp ⬝ᵥ u.ofLp = 1 := (dotProduct_self_eq_one_iff u).mpr hu
  have htr : (axisAngleMatrix u ψ₁).trace = (axisAngleMatrix u ψ₂).trace :=
    congrArg Matrix.trace heq
  rw [axisAngleMatrix_eq_exp hu, axisAngleMatrix_eq_exp hu,
    Matrix.trace_exp_smul_crossProductMatrix_of_unit hu_dot,
    Matrix.trace_exp_smul_crossProductMatrix_of_unit hu_dot] at htr
  have hcos : Real.cos ψ₁ = Real.cos ψ₂ := by linarith
  have hskew (ψ : ℝ) :
      (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ ![M 2 1, M 0 2, M 1 0])
          (axisAngleMatrix u ψ - (axisAngleMatrix u ψ)ᵀ) =
        (2 * Real.sin ψ) • u.ofLp := by
    have hdiff : axisAngleMatrix u ψ - (axisAngleMatrix u ψ)ᵀ =
        (2 * Real.sin ψ) • TauCeti.crossProductMatrix ℝ u.ofLp := by
      have hsym : (Matrix.vecMulVec u.ofLp u.ofLp)ᵀ = Matrix.vecMulVec u.ofLp u.ofLp := by
        ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
      simp only [axisAngleMatrix_def, Matrix.transpose_add, Matrix.transpose_sub,
        Matrix.transpose_one, Matrix.transpose_smul, TauCeti.transpose_crossProductMatrix, hsym]
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
        smul_eq_mul]; ring
    rw [hdiff]
    ext i; fin_cases i <;> simp [TauCeti.crossProductMatrix_apply]
  have hsk : (2 * Real.sin ψ₁) • u.ofLp = (2 * Real.sin ψ₂) • u.ofLp := by
    rw [← hskew ψ₁, ← hskew ψ₂, heq]
  have hu_ne : u.ofLp ≠ 0 := fun h0 ↦ by rw [h0, zero_dotProduct] at hu_dot; norm_num at hu_dot
  have hsin : Real.sin ψ₁ = Real.sin ψ₂ := by
    have := smul_left_injective ℝ hu_ne hsk; linarith
  have hexp : Complex.exp ((ψ₁ : ℂ) * Complex.I) = Complex.exp ((ψ₂ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hk_real : ψ₁ = ψ₂ + k * (2 * Real.pi) := by
    simpa [Complex.mul_im, mul_assoc, mul_comm, mul_left_comm] using congrArg Complex.im hk
  have hpi : 0 < 2 * Real.pi := by positivity
  have hk_lt : (k : ℝ) < 1 := lt_of_not_ge fun hge ↦ by
    have hmul : 2 * Real.pi ≤ (k : ℝ) * (2 * Real.pi) := by
      simpa using mul_le_mul_of_nonneg_right hge hpi.le
    linarith [hψ₁.2, hψ₂.1, hmul]
  have hk_gt : -1 < (k : ℝ) := lt_of_not_ge fun hle ↦ by
    have hmul : (k : ℝ) * (2 * Real.pi) ≤ -(2 * Real.pi) := by
      simpa using mul_le_mul_of_nonneg_right hle hpi.le
    linarith [hψ₁.1, hψ₂.2, hmul]
  have hk0 : k = 0 := by
    have hk_le : k < 1 := by exact_mod_cast hk_lt
    have hk_ge : -1 < k := by exact_mod_cast hk_gt
    omega
  rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk_real
  exact hk_real

/-- Injectivity of `axisAngleRotation u hu` on `[0, 2π)`. -/
theorem axisAngleRotation_injOn {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    Set.InjOn (axisAngleRotation u hu) (Set.Ico 0 (2 * Real.pi)) :=
  fun _ h₁ _ h₂ heq ↦ axisAngleMatrix_injOn hu h₁ h₂ (congrArg Subtype.val heq)

/-- Every `Q ∈ SO(3)` fixing a unit vector `u` is of the form `axisAngleMatrix u ψ` for some
`ψ ∈ [0, 2π)`. -/
theorem exists_axisAngleMatrix_eq_of_mulVec_eq {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hfix : Q *ᵥ u.ofLp = u.ofLp) :
    ∃ ψ ∈ Set.Ico 0 (2 * Real.pi), Q = axisAngleMatrix u ψ := by
  have hu_dot : u.ofLp ⬝ᵥ u.ofLp = 1 := (dotProduct_self_eq_one_iff u).mpr hu
  obtain ⟨n, θ, hn_dot, hθ0, hθpi, hexp⟩ :=
    Matrix.exists_exp_crossProductMatrix_eq_of_mem_specialOrthogonalGroup hQ
  rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
  · exact ⟨0, ⟨le_rfl, by positivity⟩,
      by rw [axisAngleMatrix_zero, ← hexp, zero_smul, NormedSpace.exp_zero]⟩
  · have hmul : NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ n) *ᵥ u.ofLp = u.ofLp := by
      rw [hexp, hfix]
    rw [Matrix.exp_smul_crossProductMatrix_mulVec_of_unit hn_dot] at hmul
    have hdot_u := congrArg (u.ofLp ⬝ᵥ ·) hmul
    simp only [dotProduct_add, dotProduct_smul, dot_cross_self, smul_eq_mul,
      mul_zero, add_zero, hu_dot, mul_one, dotProduct_comm u.ofLp n] at hdot_u
    have hfactor : (1 - Real.cos θ) * (1 - (n ⬝ᵥ u.ofLp) ^ 2) = 0 := by linarith
    have hcos_lt : Real.cos θ < 1 := by
      simpa using Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hθ0, hθpi⟩ hθ_pos
    have hnu_sq : (n ⬝ᵥ u.ofLp) ^ 2 = 1 := by
      rcases mul_eq_zero.mp hfactor with h1c | hsq <;> linarith
    have hcross : n ⨯₃ u.ofLp = 0 := dotProduct_self_eq_zero.mp <| by
      rw [cross_dot_cross, hn_dot, hu_dot, mul_one, dotProduct_comm u.ofLp n, ← sq, hnu_sq,
        sub_self]
    have hn_eq := Dynamics.eq_dotProduct_smul_of_cross_eq_zero hu_dot hcross
    rcases sq_eq_one_iff.mp hnu_sq with hnu1 | hnu_neg1
    · refine ⟨θ, ⟨hθ0, lt_of_le_of_lt hθpi (by linarith [Real.pi_pos])⟩, ?_⟩
      rw [axisAngleMatrix_eq_exp hu, ← hexp, show n = u.ofLp by rw [hn_eq, hnu1, one_smul]]
    · refine ⟨2 * Real.pi - θ, ⟨by linarith, by linarith⟩, ?_⟩
      rw [show 2 * Real.pi - θ = -θ + 2 * Real.pi by ring, axisAngleMatrix_add_two_pi,
        axisAngleMatrix_eq_exp hu, ← hexp, show n = -u.ofLp by rw [hn_eq, hnu_neg1, neg_one_smul],
        map_neg, smul_neg, neg_smul]

end AxisAngleRotation

/-! ### 4. Eq. (21): Complete Solution Set Characterization and Cone Invariance -/

section SolutionCharacterization

/-- Complete parameterized family of `SO(3)` rotations satisfying Eq. (18) (`main.tex:479`,
Eq. (21)): `R(ψ) = R̃ Q_{d_{A,0}}(ψ)`. -/
def losCompatibleRotation (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (dA0 dD0 : EuclideanSpace ℝ (Fin 3)) (hA : ‖dA0‖ = 1) (hD : ‖dD0‖ = 1)
    (hne : dA0 ≠ actSO3 RBS dD0) (ψ : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  baseLoSRotation RBS dA0 dD0 hA hD hne * axisAngleRotation dA0 hA ψ

/-- Definitional unfolding of `losCompatibleRotation`. -/
theorem losCompatibleRotation_def (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (dA0 dD0 : EuclideanSpace ℝ (Fin 3)) (hA : ‖dA0‖ = 1) (hD : ‖dD0‖ = 1)
    (hne : dA0 ≠ actSO3 RBS dD0) (ψ : ℝ) :
    losCompatibleRotation RBS dA0 dD0 hA hD hne ψ =
      baseLoSRotation RBS dA0 dD0 hA hD hne * axisAngleRotation dA0 hA ψ :=
  rfl

/-- Every `losCompatibleRotation ... ψ` satisfies Eq. (18): `R(ψ) d_{A,0} = -R_{BS} d_{D,0}`. -/
@[simp]
theorem actSO3_losCompatibleRotation_self (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (dA0 dD0 : EuclideanSpace ℝ (Fin 3)) (hA : ‖dA0‖ = 1) (hD : ‖dD0‖ = 1)
    (hne : dA0 ≠ actSO3 RBS dD0) (ψ : ℝ) :
    actSO3 (losCompatibleRotation RBS dA0 dD0 hA hD hne ψ) dA0 = -actSO3 RBS dD0 := by
  rw [losCompatibleRotation_def, actSO3_mul, actSO3_axisAngleRotation_self,
    actSO3_baseLoSRotation]

/-- `2π`-periodicity of `losCompatibleRotation`. -/
theorem losCompatibleRotation_add_two_pi (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (dA0 dD0 : EuclideanSpace ℝ (Fin 3)) (hA : ‖dA0‖ = 1) (hD : ‖dD0‖ = 1)
    (hne : dA0 ≠ actSO3 RBS dD0) (ψ : ℝ) :
    losCompatibleRotation RBS dA0 dD0 hA hD hne (ψ + 2 * Real.pi) =
      losCompatibleRotation RBS dA0 dD0 hA hD hne ψ := by
  simp [losCompatibleRotation_def, axisAngleRotation_add_two_pi]

/-- Injectivity of `losCompatibleRotation` on `[0, 2π)`. -/
theorem losCompatibleRotation_injOn (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (dA0 dD0 : EuclideanSpace ℝ (Fin 3)) (hA : ‖dA0‖ = 1) (hD : ‖dD0‖ = 1)
    (hne : dA0 ≠ actSO3 RBS dD0) :
    Set.InjOn (losCompatibleRotation RBS dA0 dD0 hA hD hne) (Set.Ico 0 (2 * Real.pi)) :=
  fun _ h₁ _ h₂ heq ↦ axisAngleRotation_injOn hA h₁ h₂ (mul_left_cancel heq)

/-- **Eq. (21) complete solution characterization** (`main.tex:476–483`): a rotation `R ∈ SO(3)`
satisfies `R d_{A,0} = -R_{BS} d_{D,0}` iff there exists a unique `ψ ∈ [0, 2π)` such that
`R = R̃ Q_{d_{A,0}}(ψ)`. -/
theorem losCompatibleRotation_mem_iff (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (dA0 dD0 : EuclideanSpace ℝ (Fin 3)) (hA : ‖dA0‖ = 1) (hD : ‖dD0‖ = 1)
    (hne : dA0 ≠ actSO3 RBS dD0) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    actSO3 R dA0 = -actSO3 RBS dD0 ↔
      ∃! ψ : ℝ, ψ ∈ Set.Ico 0 (2 * Real.pi) ∧
        R = losCompatibleRotation RBS dA0 dD0 hA hD hne ψ := by
  constructor
  · intro hR
    let B := baseLoSRotation RBS dA0 dD0 hA hD hne
    let Q := B⁻¹ * R
    have hQfix : actSO3 Q dA0 = dA0 := by
      dsimp [Q]
      rw [actSO3_mul, hR, ← actSO3_baseLoSRotation RBS dA0 dD0 hA hD hne, actSO3_inv_actSO3]
    obtain ⟨ψ, hψ_mem, hQeq⟩ :=
      exists_axisAngleMatrix_eq_of_mulVec_eq hA Q.2 (congrArg WithLp.ofLp hQfix)
    have hQ_rot : axisAngleRotation dA0 hA ψ = Q := Subtype.ext hQeq.symm
    have hR_eq : R = losCompatibleRotation RBS dA0 dD0 hA hD hne ψ := by
      rw [losCompatibleRotation_def, hQ_rot]
      dsimp [Q, B]
      simp
    refine ⟨ψ, ⟨hψ_mem, hR_eq⟩, fun ψ' ⟨hψ'_mem, hR'⟩ ↦ ?_⟩
    exact (losCompatibleRotation_injOn RBS dA0 dD0 hA hD hne hψ_mem hψ'_mem
      (hR_eq.symm.trans hR')).symm
  · rintro ⟨ψ, ⟨_, rfl⟩, _⟩
    exact actSO3_losCompatibleRotation_self RBS dA0 dD0 hA hD hne ψ

/-- **Cone invariance (`Fig. 3b`, `main.tex:532`)**: for any `ψ`, the rotated NLoS arrival
direction `R(ψ) d_{A,m}` maintains the same inner product (and hence angle) with the global LoS
direction `R_{BS} d_{D,0}`. -/
theorem inner_losCompatibleRotation_const (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (dA0 dD0 : EuclideanSpace ℝ (Fin 3)) (hA : ‖dA0‖ = 1) (hD : ‖dD0‖ = 1)
    (hne : dA0 ≠ actSO3 RBS dD0) (dAm : EuclideanSpace ℝ (Fin 3)) (ψ : ℝ) :
    ⟪actSO3 RBS dD0, actSO3 (losCompatibleRotation RBS dA0 dD0 hA hD hne ψ) dAm⟫_ℝ =
      -⟪dA0, dAm⟫_ℝ := by
  have h1 : actSO3 RBS dD0 = -actSO3 (losCompatibleRotation RBS dA0 dD0 hA hD hne ψ) dA0 := by
    rw [actSO3_losCompatibleRotation_self, neg_neg]
  rw [h1, inner_neg_left, inner_actSO3]

end SolutionCharacterization

/-! ### 5. Scaled Coordinate System and Step 1 Rotation Objective (Eqs. (22)–(25)) -/

section ScaledGeometryAndObjective

/-- BS-invariant global scaling (`main.tex:606`, Eq. (22)):
`p(r) = p_{BS} + (r / ρ₀) (p - p_{BS})`. -/
def scaledPos (pBS : EuclideanSpace ℝ (Fin 3)) (r : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) (rho0 : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  pBS + (r / rho0) • (p - pBS)

/-- Definitional unfolding of `scaledPos`. -/
theorem scaledPos_def (pBS : EuclideanSpace ℝ (Fin 3)) (r : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) (rho0 : ℝ) :
    scaledPos pBS r p rho0 = pBS + (r / rho0) • (p - pBS) :=
  rfl

/-- BS location is invariant under `scaledPos`. -/
@[simp]
theorem scaledPos_self (pBS : EuclideanSpace ℝ (Fin 3)) (r rho0 : ℝ) :
    scaledPos pBS r pBS rho0 = pBS := by
  simp [scaledPos_def]

/-- Known unit-distance scaled UE position `p_{UE}(1) = p_{BS} + R_{BS} d_{D,0}`
(`main.tex:610–612`, Eq. (23)). -/
def scaledUENormOne (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (dD0 : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  pBS + actSO3 RBS dD0

/-- Definitional unfolding of `scaledUENormOne`. -/
theorem scaledUENormOne_def (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (dD0 : EuclideanSpace ℝ (Fin 3)) :
    scaledUENormOne pBS RBS dD0 = pBS + actSO3 RBS dD0 :=
  rfl

/-- At `r = 1`, `scaledPos pBS 1 pUE rho0 = scaledUENormOne pBS RBS dD0` whenever `rho0 ≠ 0` and
`pUE = pBS + rho0 • R_{BS} d_{D,0}`. -/
theorem scaledPos_one_of_eq {pBS pUE : EuclideanSpace ℝ (Fin 3)}
    {RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ} {dD0 : EuclideanSpace ℝ (Fin 3)}
    {rho0 : ℝ} (hrho : rho0 ≠ 0) (hpUE : pUE = pBS + rho0 • actSO3 RBS dD0) :
    scaledPos pBS 1 pUE rho0 = scaledUENormOne pBS RBS dD0 := by
  rw [scaledPos_def, hpUE, add_sub_cancel_left, smul_smul, one_div, inv_mul_cancel₀ hrho,
    one_smul, scaledUENormOne_def]

/-- Scaling invariance of rays: if `pIP = pBS + tD • uD` and `pIP = pUE + tA • uA`, then
`scaledPos pBS r pIP rho0` lies at parameters `r * tD / rho0` and `r * tA / rho0` from `pBS`
and `scaledPos pBS r pUE rho0`. -/
theorem scaledPos_ray_invariance {pBS pUE pIP uD uA : EuclideanSpace ℝ (Fin 3)}
    {r rho0 tD tA : ℝ} (hD : pIP = pBS + tD • uD) (hA : pIP = pUE + tA • uA) :
    scaledPos pBS r pIP rho0 = pBS + (r * tD / rho0) • uD ∧
      scaledPos pBS r pIP rho0 = scaledPos pBS r pUE rho0 + (r * tA / rho0) • uA := by
  constructor
  · rw [scaledPos_def, hD, add_sub_cancel_left, smul_smul, div_mul_eq_mul_div]
  · have hdiff : pIP - pBS = (pUE - pBS) + tA • uA := by rw [hA]; abel
    rw [scaledPos_def, scaledPos_def, hdiff, smul_add, smul_smul, div_mul_eq_mul_div, add_assoc]

/-- Exact `r = 1` scaling invariance of half-line intersections (`main.tex:625`): every
intersecting NLoS ray pair `(tD ≥ 0, tA ≥ 0)` in the physical frame scales to `(tD / rho0,
tA / rho0)` in the `r = 1` normalized frame. -/
theorem scaledPos_one_intersect_of_intersect
    {pBS pUE pIP : EuclideanSpace ℝ (Fin 3)}
    {RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {dD0 uD uA : EuclideanSpace ℝ (Fin 3)} {rho0 tD tA : ℝ}
    (hrho : 0 < rho0) (htD : 0 ≤ tD) (htA : 0 ≤ tA)
    (hpUE : pUE = pBS + rho0 • actSO3 RBS dD0)
    (hD : pIP = pBS + tD • uD) (hA : pIP = pUE + tA • uA) :
    0 ≤ tD / rho0 ∧ 0 ≤ tA / rho0 ∧
      pBS + (tD / rho0) • uD = scaledUENormOne pBS RBS dD0 + (tA / rho0) • uA := by
  obtain ⟨h1, h2⟩ := scaledPos_ray_invariance (r := 1) (rho0 := rho0) hD hA
  rw [scaledPos_one_of_eq hrho.ne' hpUE] at h2
  rw [one_mul] at h1 h2
  exact ⟨div_nonneg htD hrho.le, div_nonneg htA hrho.le, h1.symm.trans h2⟩

/-- Converse scaling invariance at `r = 1`: an intersection in the `r = 1` frame lifts back to
the physical frame when `rho0 > 0`. -/
theorem intersect_of_scaledPos_one_intersect
    {pBS pUE : EuclideanSpace ℝ (Fin 3)}
    {RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {dD0 uD uA : EuclideanSpace ℝ (Fin 3)} {rho0 sD sA : ℝ}
    (hrho : 0 < rho0) (hsD : 0 ≤ sD) (hsA : 0 ≤ sA)
    (hpUE : pUE = pBS + rho0 • actSO3 RBS dD0)
    (hint : pBS + sD • uD = scaledUENormOne pBS RBS dD0 + sA • uA) :
    0 ≤ rho0 * sD ∧ 0 ≤ rho0 * sA ∧
      pBS + (rho0 * sD) • uD = pUE + (rho0 * sA) • uA := by
  refine ⟨mul_nonneg hrho.le hsD, mul_nonneg hrho.le hsA, ?_⟩
  rw [scaledUENormOne_def, add_assoc] at hint
  have hscaled := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ pBS + rho0 • v)
    (add_left_cancel hint)
  simpa [smul_smul, smul_add, ← add_assoc, ← hpUE] using hscaled

/-- Position decomposition along `departureDir ... 0`. -/
theorem eq_add_norm_smul_actSO3_departureDir_zero {M : ℕ}
    (pBS pUE : EuclideanSpace ℝ (Fin 3)) (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) :
    pUE = pBS + ‖pUE - pBS‖ • actSO3 RBS (departureDir pBS pUE RBS pIP 0) := by
  rw [departureDir_zero, actSO3_actSO3_inv, unitNormalize_def, smul_smul]
  by_cases h : pUE - pBS = 0
  · simp [sub_eq_zero.mp h]
  · rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul, add_sub_cancel]

/-- Position decomposition along `departureDir ... m.succ`. -/
theorem eq_add_norm_smul_actSO3_departureDir_succ {M : ℕ}
    (pBS pUE : EuclideanSpace ℝ (Fin 3)) (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (m : Fin M) :
    pIP m = pBS + ‖pIP m - pBS‖ • actSO3 RBS (departureDir pBS pUE RBS pIP m.succ) := by
  rw [departureDir_succ, actSO3_actSO3_inv, unitNormalize_def, smul_smul]
  by_cases h : pIP m - pBS = 0
  · simp [sub_eq_zero.mp h]
  · rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul, add_sub_cancel]

/-- Position decomposition along `arrivalDir ... m.succ`. -/
theorem eq_add_norm_smul_actSO3_arrivalDir_succ {M : ℕ}
    (pBS pUE : EuclideanSpace ℝ (Fin 3)) (RUE : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (m : Fin M) :
    pIP m = pUE + ‖pIP m - pUE‖ • actSO3 RUE (arrivalDir pBS pUE RUE pIP m.succ) := by
  rw [arrivalDir_succ, actSO3_actSO3_inv, unitNormalize_def, smul_smul]
  by_cases h : pIP m - pUE = 0
  · simp [sub_eq_zero.mp h]
  · rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul, add_sub_cancel]

/-- Vector of NLoS half-line distances `δ(ψ) = [δ₁(ψ), ..., δ_M(ψ)]ᵀ` in the `r = 1` scaled
coordinate system (`main.tex:628–636`, Eqs. (24)–(25)). -/
def nlosHalfLineDistances {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (dA0 dD0 : EuclideanSpace ℝ (Fin 3)) (hA : ‖dA0‖ = 1) (hD : ‖dD0‖ = 1)
    (hne : dA0 ≠ actSO3 RBS dD0)
    (dA dD : Fin M → EuclideanSpace ℝ (Fin 3)) (ψ : ℝ) : EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2 fun m ↦
    halfLineDist pBS (scaledUENormOne pBS RBS dD0)
      (actSO3 RBS (dD m))
      (actSO3 (losCompatibleRotation RBS dA0 dD0 hA hD hne ψ) (dA m))

/-- Definitional unfolding of `nlosHalfLineDistances`. -/
theorem nlosHalfLineDistances_def {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (dA0 dD0 : EuclideanSpace ℝ (Fin 3)) (hA : ‖dA0‖ = 1) (hD : ‖dD0‖ = 1)
    (hne : dA0 ≠ actSO3 RBS dD0)
    (dA dD : Fin M → EuclideanSpace ℝ (Fin 3)) (ψ : ℝ) :
    nlosHalfLineDistances pBS RBS dA0 dD0 hA hD hne dA dD ψ =
      WithLp.toLp 2 fun m ↦
        halfLineDist pBS (scaledUENormOne pBS RBS dD0)
          (actSO3 RBS (dD m))
          (actSO3 (losCompatibleRotation RBS dA0 dD0 hA hD hne ψ) (dA m)) :=
  rfl

/-- Coordinate evaluation of `nlosHalfLineDistances`. -/
@[simp, grind =]
theorem nlosHalfLineDistances_apply {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (dA0 dD0 : EuclideanSpace ℝ (Fin 3)) (hA : ‖dA0‖ = 1) (hD : ‖dD0‖ = 1)
    (hne : dA0 ≠ actSO3 RBS dD0)
    (dA dD : Fin M → EuclideanSpace ℝ (Fin 3)) (ψ : ℝ) (m : Fin M) :
    nlosHalfLineDistances pBS RBS dA0 dD0 hA hD hne dA dD ψ m =
      halfLineDist pBS (scaledUENormOne pBS RBS dD0)
        (actSO3 RBS (dD m))
        (actSO3 (losCompatibleRotation RBS dA0 dD0 hA hD hne ψ) (dA m)) :=
  rfl

/-- Squared-norm Step 1 rotation objective `∑ m, δ_m(ψ)² = ‖δ(ψ)‖²` (`main.tex:634`, Eq. (25)). -/
def rotationSearchObjective {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (dA0 dD0 : EuclideanSpace ℝ (Fin 3)) (hA : ‖dA0‖ = 1) (hD : ‖dD0‖ = 1)
    (hne : dA0 ≠ actSO3 RBS dD0)
    (dA dD : Fin M → EuclideanSpace ℝ (Fin 3)) (ψ : ℝ) : ℝ :=
  ∑ m : Fin M, (nlosHalfLineDistances pBS RBS dA0 dD0 hA hD hne dA dD ψ m) ^ 2

/-- Definitional unfolding of `rotationSearchObjective`. -/
theorem rotationSearchObjective_def {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (dA0 dD0 : EuclideanSpace ℝ (Fin 3)) (hA : ‖dA0‖ = 1) (hD : ‖dD0‖ = 1)
    (hne : dA0 ≠ actSO3 RBS dD0)
    (dA dD : Fin M → EuclideanSpace ℝ (Fin 3)) (ψ : ℝ) :
    rotationSearchObjective pBS RBS dA0 dD0 hA hD hne dA dD ψ =
      ∑ m : Fin M, (nlosHalfLineDistances pBS RBS dA0 dD0 hA hD hne dA dD ψ m) ^ 2 :=
  rfl

/-- `rotationSearchObjective` equals `‖nlosHalfLineDistances ... ψ‖ ^ 2`. -/
theorem rotationSearchObjective_eq_norm_sq {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (dA0 dD0 : EuclideanSpace ℝ (Fin 3)) (hA : ‖dA0‖ = 1) (hD : ‖dD0‖ = 1)
    (hne : dA0 ≠ actSO3 RBS dD0)
    (dA dD : Fin M → EuclideanSpace ℝ (Fin 3)) (ψ : ℝ) :
    rotationSearchObjective pBS RBS dA0 dD0 hA hD hne dA dD ψ =
      ‖nlosHalfLineDistances pBS RBS dA0 dD0 hA hD hne dA dD ψ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, rotationSearchObjective_def]
  simp only [Real.norm_eq_abs, sq_abs]

/-- For unit NLoS directions, `rotationSearchObjective` equals the sum of `halfLineDistSq`. -/
theorem rotationSearchObjective_eq_sum_halfLineDistSq {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (dA0 dD0 : EuclideanSpace ℝ (Fin 3)) (hA : ‖dA0‖ = 1) (hD : ‖dD0‖ = 1)
    (hne : dA0 ≠ actSO3 RBS dD0)
    {dA dD : Fin M → EuclideanSpace ℝ (Fin 3)}
    (hdA : ∀ m, ‖dA m‖ = 1) (hdD : ∀ m, ‖dD m‖ = 1) (ψ : ℝ) :
    rotationSearchObjective pBS RBS dA0 dD0 hA hD hne dA dD ψ =
      ∑ m : Fin M,
        halfLineDistSq pBS (scaledUENormOne pBS RBS dD0)
          (actSO3 RBS (dD m))
          (actSO3 (losCompatibleRotation RBS dA0 dD0 hA hD hne ψ) (dA m)) := by
  rw [rotationSearchObjective_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [nlosHalfLineDistances_apply, halfLineDist_def]
  exact Real.sq_sqrt (halfLineDistSq_nonneg
    (by simpa [norm_actSO3] using hdD m) (by simpa [norm_actSO3] using hdA m) _ _)

/-- `rotationSearchObjective` is always non-negative. -/
theorem rotationSearchObjective_nonneg {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (dA0 dD0 : EuclideanSpace ℝ (Fin 3)) (hA : ‖dA0‖ = 1) (hD : ‖dD0‖ = 1)
    (hne : dA0 ≠ actSO3 RBS dD0)
    (dA dD : Fin M → EuclideanSpace ℝ (Fin 3)) (ψ : ℝ) :
    0 ≤ rotationSearchObjective pBS RBS dA0 dD0 hA hD hne dA dD ψ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Monotonic equivalence between `‖δ(ψ)‖` (Eq. (25)) and `rotationSearchObjective`. -/
theorem norm_nlosHalfLineDistances_le_iff {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (dA0 dD0 : EuclideanSpace ℝ (Fin 3)) (hA : ‖dA0‖ = 1) (hD : ‖dD0‖ = 1)
    (hne : dA0 ≠ actSO3 RBS dD0)
    (dA dD : Fin M → EuclideanSpace ℝ (Fin 3)) (ψ₁ ψ₂ : ℝ) :
    ‖nlosHalfLineDistances pBS RBS dA0 dD0 hA hD hne dA dD ψ₁‖ ≤
        ‖nlosHalfLineDistances pBS RBS dA0 dD0 hA hD hne dA dD ψ₂‖ ↔
      rotationSearchObjective pBS RBS dA0 dD0 hA hD hne dA dD ψ₁ ≤
        rotationSearchObjective pBS RBS dA0 dD0 hA hD hne dA dD ψ₂ := by
  rw [rotationSearchObjective_eq_norm_sq, rotationSearchObjective_eq_norm_sq]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).symm

/-- `rotationSearchObjective ... ψ = 0` iff all half-line distances vanish. -/
theorem rotationSearchObjective_eq_zero_iff {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (dA0 dD0 : EuclideanSpace ℝ (Fin 3)) (hA : ‖dA0‖ = 1) (hD : ‖dD0‖ = 1)
    (hne : dA0 ≠ actSO3 RBS dD0)
    (dA dD : Fin M → EuclideanSpace ℝ (Fin 3)) (ψ : ℝ) :
    rotationSearchObjective pBS RBS dA0 dD0 hA hD hne dA dD ψ = 0 ↔
      ∀ m : Fin M, nlosHalfLineDistances pBS RBS dA0 dD0 hA hD hne dA dD ψ m = 0 := by
  rw [rotationSearchObjective_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp

end ScaledGeometryAndObjective

/-! ### 6. Noiseless Exact Recovery and Global Uniqueness of Step 1 -/

section NoiselessRecovery

private theorem norm_departureDir_succ {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) {m : Fin M} (h : pIP m ≠ pBS) :
    ‖departureDir pBS pUE RBS pIP m.succ‖ = 1 :=
  norm_departureDir (pBS := pBS) (pUE := pUE) (RBS := RBS) (pIP := pIP) (m := m.succ)
    (by simpa using h)

private theorem norm_arrivalDir_succ {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (RUE : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) {m : Fin M} (h : pIP m ≠ pUE) :
    ‖arrivalDir pBS pUE RUE pIP m.succ‖ = 1 :=
  norm_arrivalDir (pBS := pBS) (pUE := pUE) (RUE := RUE) (pIP := pIP) (m := m.succ)
    (by simpa using h)

/-- Equivalence of non-collinearity of the `m₀`-th incidence point with `(pBS, pUE)` across
global positions, global directions, BS frame directions, and UE frame directions. -/
theorem noncollinear_nlos_equivalences {M : ℕ} {pBS pUE : EuclideanSpace ℝ (Fin 3)}
    {RBS RUE : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {pIP : Fin M → EuclideanSpace ℝ (Fin 3)} (hUE : pUE ≠ pBS) {m₀ : Fin M}
    (hIP_BS : pIP m₀ ≠ pBS) (hIP_UE : pIP m₀ ≠ pUE) :
    crossVec (pUE - pBS) (pIP m₀ - pBS) ≠ 0 ↔
      crossVec (actSO3 RBS (departureDir pBS pUE RBS pIP 0))
        (actSO3 RBS (departureDir pBS pUE RBS pIP m₀.succ)) ≠ 0 ∧
      crossVec (departureDir pBS pUE RBS pIP 0)
        (departureDir pBS pUE RBS pIP m₀.succ) ≠ 0 ∧
      crossVec (arrivalDir pBS pUE RUE pIP 0)
        (arrivalDir pBS pUE RUE pIP m₀.succ) ≠ 0 := by
  have hdD0 : actSO3 RBS (departureDir pBS pUE RBS pIP 0) =
      ‖pUE - pBS‖⁻¹ • (pUE - pBS) := by
    rw [departureDir_zero, actSO3_actSO3_inv, unitNormalize_def]
  have hdDm : actSO3 RBS (departureDir pBS pUE RBS pIP m₀.succ) =
      ‖pIP m₀ - pBS‖⁻¹ • (pIP m₀ - pBS) := by
    rw [departureDir_succ, actSO3_actSO3_inv, unitNormalize_def]
  have h1 : crossVec (actSO3 RBS (departureDir pBS pUE RBS pIP 0))
      (actSO3 RBS (departureDir pBS pUE RBS pIP m₀.succ)) =
      (‖pUE - pBS‖⁻¹ * ‖pIP m₀ - pBS‖⁻¹) • crossVec (pUE - pBS) (pIP m₀ - pBS) := by
    rw [hdD0, hdDm]
    ext i
    change (crossProduct (‖pUE - pBS‖⁻¹ • (pUE - pBS).ofLp)
        (‖pIP m₀ - pBS‖⁻¹ • (pIP m₀ - pBS).ofLp)) i =
      (‖pUE - pBS‖⁻¹ * ‖pIP m₀ - pBS‖⁻¹) *
        (crossProduct (pUE - pBS).ofLp (pIP m₀ - pBS).ofLp) i
    simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h3 : crossVec (pUE - pBS) (pIP m₀ - pBS) = crossVec (pUE - pBS) (pIP m₀ - pUE) := by
    rw [show pIP m₀ - pBS = (pUE - pBS) + (pIP m₀ - pUE) by abel]
    ext i
    change (crossProduct (pUE - pBS).ofLp ((pUE - pBS).ofLp + (pIP m₀ - pUE).ofLp)) i =
      (crossProduct (pUE - pBS).ofLp (pIP m₀ - pUE).ofLp) i
    rw [map_add, Pi.add_apply, cross_self, Pi.zero_apply, zero_add]
  have ha0 : actSO3 RUE (arrivalDir pBS pUE RUE pIP 0) =
      -(‖pUE - pBS‖⁻¹ • (pUE - pBS)) := by
    have hlos := los_direction_condition pBS pUE RBS RUE pIP
    rw [hdD0] at hlos
    rw [← neg_neg (actSO3 RUE (arrivalDir pBS pUE RUE pIP 0)), ← hlos]
  have ham : actSO3 RUE (arrivalDir pBS pUE RUE pIP m₀.succ) =
      ‖pIP m₀ - pUE‖⁻¹ • (pIP m₀ - pUE) := by
    rw [arrivalDir_succ, actSO3_actSO3_inv, unitNormalize_def]
  have h4 : actSO3 RUE (crossVec (arrivalDir pBS pUE RUE pIP 0)
      (arrivalDir pBS pUE RUE pIP m₀.succ)) =
      -(‖pUE - pBS‖⁻¹ * ‖pIP m₀ - pUE‖⁻¹) • crossVec (pUE - pBS) (pIP m₀ - pBS) := by
    rw [← crossVec_actSO3, ha0, ham, h3, crossVec_neg_left]
    ext i
    change (-(crossProduct (‖pUE - pBS‖⁻¹ • (pUE - pBS).ofLp)
        (‖pIP m₀ - pUE‖⁻¹ • (pIP m₀ - pUE).ofLp))) i =
      -(‖pUE - pBS‖⁻¹ * ‖pIP m₀ - pUE‖⁻¹) *
        (crossProduct (pUE - pBS).ofLp (pIP m₀ - pUE).ofLp) i
    simp only [map_smul, LinearMap.smul_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hc1 : ‖pUE - pBS‖⁻¹ * ‖pIP m₀ - pBS‖⁻¹ ≠ 0 := mul_ne_zero
    (inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hUE)))
    (inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hIP_BS)))
  have hc2 : -(‖pUE - pBS‖⁻¹ * ‖pIP m₀ - pUE‖⁻¹) ≠ 0 := neg_ne_zero.mpr <| mul_ne_zero
    (inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hUE)))
    (inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hIP_UE)))
  refine ⟨fun hne ↦ ⟨?_, fun h0 ↦ ?_, fun h0 ↦ ?_⟩, fun ⟨hne, _, _⟩ ↦ ?_⟩
  · rw [h1, smul_ne_zero_iff]; exact ⟨hc1, hne⟩
  · have := congrArg (actSO3 RBS) h0
    rw [← crossVec_actSO3, actSO3_zero, h1, smul_eq_zero] at this
    exact hne (this.resolve_left hc1)
  · have := congrArg (actSO3 RUE) h0
    rw [actSO3_zero, h4, smul_eq_zero] at this
    exact hne (this.resolve_left hc2)
  · rw [h1, smul_ne_zero_iff] at hne; exact hne.2

/-- Core scalar uniqueness of positive cone-ray intersections: if `(sD, sA)` and `(tD, tA)` with
`sD > 0, sA ≥ 0, tD > 0, tA > 0` both solve `x c - 1 = y a` and `y² = x² - 2 c x + 1` with
`|c| < 1` and `|a| < 1`, then `sD = tD` and `sA = tA`. -/
private theorem cone_ray_scalar_unique {c a sD sA tD tA : ℝ}
    (hc : c ^ 2 < 1) (ha : a ^ 2 < 1)
    (hsD : 0 < sD) (hsA : 0 ≤ sA) (htD : 0 < tD) (htA : 0 < tA)
    (h1s : sD * c - 1 = sA * a) (h2s : sA ^ 2 = sD ^ 2 - 2 * c * sD + 1)
    (h1t : tD * c - 1 = tA * a) (h2t : tA ^ 2 = tD ^ 2 - 2 * c * tD + 1) :
    sD = tD ∧ sA = tA := by
  have hfs : (c ^ 2 - a ^ 2) * sD ^ 2 - 2 * c * (1 - a ^ 2) * sD + (1 - a ^ 2) = 0 := by
    have hs := congrArg (· ^ 2) h1s; rw [mul_pow, h2s] at hs; linarith
  have hft : (c ^ 2 - a ^ 2) * tD ^ 2 - 2 * c * (1 - a ^ 2) * tD + (1 - a ^ 2) = 0 := by
    have ht := congrArg (· ^ 2) h1t; rw [mul_pow, h2t] at ht; linarith
  have hsD_eq : sD = tD := by
    by_contra hne
    have hdiff : (sD - tD) * ((c ^ 2 - a ^ 2) * (sD + tD) - 2 * c * (1 - a ^ 2)) = 0 := by
      linarith
    have hsum : (c ^ 2 - a ^ 2) * (sD + tD) = 2 * c * (1 - a ^ 2) := by
      have h0 := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne); linarith
    have hcross : (sD - tD) * ((c ^ 2 - a ^ 2) * (sD * tD) - (1 - a ^ 2)) = 0 := by
      have h0 : tD * ((c ^ 2 - a ^ 2) * sD ^ 2 - 2 * c * (1 - a ^ 2) * sD + (1 - a ^ 2)) -
          sD * ((c ^ 2 - a ^ 2) * tD ^ 2 - 2 * c * (1 - a ^ 2) * tD + (1 - a ^ 2)) = 0 := by
        rw [hfs, hft]; ring
      linarith
    have hprod : (c ^ 2 - a ^ 2) * (sD * tD) = 1 - a ^ 2 := by
      have h0 := (mul_eq_zero.mp hcross).resolve_left (sub_ne_zero.mpr hne); linarith
    have hca_pos : 0 < c ^ 2 - a ^ 2 := by
      rcases lt_trichotomy (c ^ 2 - a ^ 2) 0 with hlt | heq | hgt
      · have : (c ^ 2 - a ^ 2) * (sD * tD) < 0 := mul_neg_of_neg_of_pos hlt (mul_pos hsD htD)
        linarith
      · rw [heq, zero_mul] at hprod; linarith
      · exact hgt
    have hident : (c ^ 2 - a ^ 2) * ((sD * c - 1) * (tD * c - 1)) = -(a ^ 2 * (1 - c ^ 2)) := by
      have h1 : (c ^ 2 - a ^ 2) * ((sD * c - 1) * (tD * c - 1)) =
          c ^ 2 * ((c ^ 2 - a ^ 2) * (sD * tD)) -
            c * ((c ^ 2 - a ^ 2) * (sD + tD)) + (c ^ 2 - a ^ 2) := by ring
      rw [hprod, hsum] at h1; linarith
    rw [h1s, h1t] at hident
    have ha0 : a = 0 := by
      have hlhs : 0 ≤ (c ^ 2 - a ^ 2) * ((sA * a) * (tA * a)) := by
        rw [show (c ^ 2 - a ^ 2) * ((sA * a) * (tA * a)) =
            (c ^ 2 - a ^ 2) * (sA * tA * a ^ 2) by ring]
        exact mul_nonneg hca_pos.le (mul_nonneg (mul_nonneg hsA htA.le) (sq_nonneg a))
      have hrhs : -(a ^ 2 * (1 - c ^ 2)) ≤ 0 :=
        neg_nonpos.mpr (mul_nonneg (sq_nonneg a) (by linarith))
      have heq0 : a ^ 2 * (1 - c ^ 2) = 0 := by linarith
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp heq0).resolve_right (by linarith))
    rw [ha0, mul_zero] at h1s h1t
    have hc_ne : c ≠ 0 := fun hc0 ↦ by rw [hc0, mul_zero, zero_sub] at h1s; norm_num at h1s
    exact hne (mul_right_cancel₀ hc_ne (by linarith))
  refine ⟨hsD_eq, ?_⟩
  rw [← hsD_eq, ← h2s] at h2t
  exact (sq_eq_sq₀ hsA htA.le).mp h2t.symm

/-- **Noiseless exact recovery (`main.tex:625`)**: at the true angle `ψ₀ ∈ [0, 2π)` satisfying
`losCompatibleRotation ... ψ₀ = RUE`, the Step 1 objective vanishes and achieves its global
minimum `0`. -/
theorem rotationSearchObjective_noiseless_eq_zero {M : ℕ}
    {pBS pUE : EuclideanSpace ℝ (Fin 3)} {RBS RUE : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {pIP : Fin M → EuclideanSpace ℝ (Fin 3)}
    (hUE : pUE ≠ pBS) (hIP_BS : ∀ m, pIP m ≠ pBS) (hIP_UE : ∀ m, pIP m ≠ pUE)
    (hne : arrivalDir pBS pUE RUE pIP 0 ≠
      actSO3 RBS (departureDir pBS pUE RBS pIP 0))
    {ψ₀ : ℝ}
    (hψ₀ : losCompatibleRotation RBS (arrivalDir pBS pUE RUE pIP 0)
        (departureDir pBS pUE RBS pIP 0)
        (norm_arrivalDir hUE.symm) (norm_departureDir hUE) hne ψ₀ = RUE) :
    rotationSearchObjective pBS RBS (arrivalDir pBS pUE RUE pIP 0)
        (departureDir pBS pUE RBS pIP 0)
        (norm_arrivalDir hUE.symm) (norm_departureDir hUE) hne
        (fun m ↦ arrivalDir pBS pUE RUE pIP m.succ)
        (fun m ↦ departureDir pBS pUE RBS pIP m.succ) ψ₀ = 0 := by
  rw [rotationSearchObjective_eq_zero_iff]
  intro m
  have hD_norm : ‖actSO3 RBS (departureDir pBS pUE RBS pIP m.succ)‖ = 1 := by
    rw [norm_actSO3]; exact norm_departureDir_succ pBS pUE RBS pIP (hIP_BS m)
  have hA_norm : ‖actSO3 RUE (arrivalDir pBS pUE RUE pIP m.succ)‖ = 1 := by
    rw [norm_actSO3]; exact norm_arrivalDir_succ pBS pUE RUE pIP (hIP_UE m)
  rw [nlosHalfLineDistances_apply, hψ₀, halfLineDist_eq_zero_iff_intersect hD_norm hA_norm]
  obtain ⟨hsD, hsA, hint⟩ := scaledPos_one_intersect_of_intersect
    (norm_pos_iff.mpr (sub_ne_zero.mpr hUE)) (norm_nonneg _) (norm_nonneg _)
    (eq_add_norm_smul_actSO3_departureDir_zero pBS pUE RBS pIP)
    (eq_add_norm_smul_actSO3_departureDir_succ pBS pUE RBS pIP m)
    (eq_add_norm_smul_actSO3_arrivalDir_succ pBS pUE RUE pIP m)
  exact ⟨_, hsD, _, hsA, hint⟩

/-- **Main Step 1 Theorem — Noiseless Exact Recovery and Global Uniqueness (`main.tex:625, 1345`)**:
whenever `pUE ≠ pBS`, the antiparallel guard `d_{A,0} ≠ R_{BS} d_{D,0}` holds, every `p_m` is
distinct from `p_{BS}` and `p_{UE}`, and at least one NLoS incidence point `p_{m₀}` is not
collinear with `p_{BS}` and `p_{UE}`, then:
1. There exists a unique `ψ₀ ∈ [0, 2π)` with `R(ψ₀) = R_{UE}`, and `ψ₀` achieves the global
   minimum `0` of `rotationSearchObjective` (and hence of `‖nlosHalfLineDistances‖`);
2. Every `ψ ∈ [0, 2π)` satisfying `rotationSearchObjective ... ψ = 0` equals `ψ₀` (hence
   `R(ψ) = R_{UE}`). -/
theorem noiseless_rotation_recovery_unique {M : ℕ}
    {pBS pUE : EuclideanSpace ℝ (Fin 3)} {RBS RUE : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {pIP : Fin M → EuclideanSpace ℝ (Fin 3)}
    (hUE : pUE ≠ pBS) (hIP_BS : ∀ m, pIP m ≠ pBS) (hIP_UE : ∀ m, pIP m ≠ pUE)
    (hne : arrivalDir pBS pUE RUE pIP 0 ≠
      actSO3 RBS (departureDir pBS pUE RBS pIP 0))
    {m₀ : Fin M} (hnoncoll : crossVec (pUE - pBS) (pIP m₀ - pBS) ≠ 0) :
    let dA0 := arrivalDir pBS pUE RUE pIP 0
    let dD0 := departureDir pBS pUE RBS pIP 0
    let hA : ‖dA0‖ = 1 := norm_arrivalDir hUE.symm
    let hD : ‖dD0‖ = 1 := norm_departureDir hUE
    let dA := fun m : Fin M ↦ arrivalDir pBS pUE RUE pIP m.succ
    let dD := fun m : Fin M ↦ departureDir pBS pUE RBS pIP m.succ
    ∃! ψ₀ : ℝ, ψ₀ ∈ Set.Ico 0 (2 * Real.pi) ∧
      losCompatibleRotation RBS dA0 dD0 hA hD hne ψ₀ = RUE ∧
      rotationSearchObjective pBS RBS dA0 dD0 hA hD hne dA dD ψ₀ = 0 ∧
      IsLeast {r : ℝ | ∃ ψ ∈ Set.Ico 0 (2 * Real.pi),
        r = rotationSearchObjective pBS RBS dA0 dD0 hA hD hne dA dD ψ} 0 ∧
      (∀ ψ ∈ Set.Ico 0 (2 * Real.pi),
        rotationSearchObjective pBS RBS dA0 dD0 hA hD hne dA dD ψ = 0 → ψ = ψ₀) := by
  intro dA0 dD0 hA hD dA dD
  have hlos : actSO3 RUE dA0 = -actSO3 RBS dD0 := by
    rw [los_direction_condition pBS pUE RBS RUE pIP, neg_neg]
  obtain ⟨ψ₀, ⟨hψ₀_mem, hψ₀_eq⟩, hψ₀_uniq⟩ :=
    (losCompatibleRotation_mem_iff RBS dA0 dD0 hA hD hne RUE).mp hlos
  have hR₀ : losCompatibleRotation RBS dA0 dD0 hA hD hne ψ₀ = RUE := hψ₀_eq.symm
  have hobj₀ := rotationSearchObjective_noiseless_eq_zero hUE hIP_BS hIP_UE hne hR₀
  have hleast : IsLeast {r : ℝ | ∃ ψ ∈ Set.Ico 0 (2 * Real.pi),
      r = rotationSearchObjective pBS RBS dA0 dD0 hA hD hne dA dD ψ} 0 :=
    ⟨⟨ψ₀, hψ₀_mem, hobj₀.symm⟩,
      fun _ ⟨_, _, hr⟩ ↦ hr ▸ rotationSearchObjective_nonneg _ _ _ _ _ _ _ _ _ _⟩
  have hzero_eq : ∀ ψ ∈ Set.Ico 0 (2 * Real.pi),
      rotationSearchObjective pBS RBS dA0 dD0 hA hD hne dA dD ψ = 0 → ψ = ψ₀ := by
    intro ψ hψ_mem hobj_ψ
    set Rψ := losCompatibleRotation RBS dA0 dD0 hA hD hne ψ
    set u₀ := actSO3 RBS dD0
    set v := actSO3 RBS (dD m₀)
    set wψ := actSO3 Rψ (dA m₀)
    set w₀ := actSO3 RUE (dA m₀)
    have hu₀_norm : ‖u₀‖ = 1 := by simp [u₀, hD]
    have hv_norm : ‖v‖ = 1 := by
      dsimp [v, dD]; rw [norm_actSO3]; exact norm_departureDir_succ pBS pUE RBS pIP (hIP_BS m₀)
    have hdAm₀_norm : ‖dA m₀‖ = 1 := by
      dsimp [dA]; exact norm_arrivalDir_succ pBS pUE RUE pIP (hIP_UE m₀)
    have hwψ_norm : ‖wψ‖ = 1 := by simp [wψ, hdAm₀_norm]
    have hw₀_norm : ‖w₀‖ = 1 := by simp [w₀, hdAm₀_norm]
    have hm₀_zero := (rotationSearchObjective_eq_zero_iff pBS RBS dA0 dD0 hA hD hne dA dD ψ).mp
      hobj_ψ m₀
    rw [nlosHalfLineDistances_apply, halfLineDist_eq_zero_iff_intersect hv_norm hwψ_norm,
      scaledUENormOne_def] at hm₀_zero
    obtain ⟨sD, hsD, sA, hsA, hs_eq⟩ := hm₀_zero
    have hs_vec : sD • v - u₀ = sA • wψ := by
      have hs1 : sD • v = u₀ + sA • wψ := add_left_cancel (by
        calc pBS + sD • v = pBS + u₀ + sA • wψ := hs_eq
          _ = pBS + (u₀ + sA • wψ) := by abel)
      rw [hs1]; abel
    have hrho : 0 < ‖pUE - pBS‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hUE)
    set tD := ‖pIP m₀ - pBS‖ / ‖pUE - pBS‖
    set tA := ‖pIP m₀ - pUE‖ / ‖pUE - pBS‖
    have htD_pos : 0 < tD := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hIP_BS m₀))) hrho
    have htA_pos : 0 < tA := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hIP_UE m₀))) hrho
    have ht_vec : tD • v - u₀ = tA • w₀ := by
      obtain ⟨_, _, ht_eq⟩ := scaledPos_one_intersect_of_intersect hrho (norm_nonneg _)
        (norm_nonneg _) (eq_add_norm_smul_actSO3_departureDir_zero pBS pUE RBS pIP)
        (eq_add_norm_smul_actSO3_departureDir_succ pBS pUE RBS pIP m₀)
        (eq_add_norm_smul_actSO3_arrivalDir_succ pBS pUE RUE pIP m₀)
      rw [scaledUENormOne_def] at ht_eq
      have ht1 : tD • v = u₀ + tA • w₀ := add_left_cancel (by
        calc pBS + tD • v = pBS + u₀ + tA • w₀ := ht_eq
          _ = pBS + (u₀ + tA • w₀) := by abel)
      rw [ht1]; abel
    obtain ⟨hcr_v, _, hcr_a⟩ := (noncollinear_nlos_equivalences (RBS := RBS) (RUE := RUE)
      hUE (hIP_BS m₀) (hIP_UE m₀)).mp hnoncoll
    have hsA_pos : 0 < sA := lt_of_le_of_ne hsA (Ne.symm fun hsA0 ↦ by
      rw [hsA0, zero_smul, sub_eq_zero] at hs_vec
      have hcr0 : crossVec (sD • v) v = 0 := by
        ext i; change ((sD • v.ofLp) ⨯₃ v.ofLp) i = 0
        rw [map_smul, LinearMap.smul_apply, cross_self, smul_zero, Pi.zero_apply]
      rw [hs_vec] at hcr0
      exact hcr_v hcr0)
    have hsD_pos : 0 < sD := lt_of_le_of_ne hsD (Ne.symm fun hsD0 ↦ by
      rw [hsD0, zero_smul, zero_sub] at hs_vec
      have hnorm1 : 1 = sA := by
        calc 1 = ‖-u₀‖ := by rw [norm_neg, hu₀_norm]
          _ = ‖sA • wψ‖ := by rw [hs_vec]
          _ = sA := by rw [norm_smul, Real.norm_of_nonneg hsA, hwψ_norm, mul_one]
      have hwψ_neg : wψ = -u₀ := by rw [← hnorm1, one_smul] at hs_vec; exact hs_vec.symm
      have hd_eq : dA m₀ = dA0 := by
        have hact : actSO3 Rψ (dA m₀) = actSO3 Rψ dA0 := by
          change wψ = actSO3 Rψ dA0
          rw [hwψ_neg, actSO3_losCompatibleRotation_self]
        simpa using congrArg (actSO3 Rψ⁻¹) hact
      apply hcr_a
      change crossVec dA0 (dA m₀) = 0
      rw [hd_eq, crossVec_self])
    set c := ⟪u₀, v⟫_ℝ
    set a := -⟪dA0, dA m₀⟫_ℝ
    have ha_wψ : ⟪u₀, wψ⟫_ℝ = a :=
      inner_losCompatibleRotation_const RBS dA0 dD0 hA hD hne (dA m₀) ψ
    have ha_w₀ : ⟪u₀, w₀⟫_ℝ = a := by
      have hu₀_rue : u₀ = -actSO3 RUE dA0 := by rw [← hR₀]; simp [u₀]
      rw [hu₀_rue, inner_neg_left, inner_actSO3]
    have h1s : sD * c - 1 = sA * a := by
      have hin := congrArg (⟪u₀, ·⟫_ℝ) hs_vec
      rwa [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu₀_norm, one_pow,
        inner_smul_right, ha_wψ] at hin
    have h1t : tD * c - 1 = tA * a := by
      have hin := congrArg (⟪u₀, ·⟫_ℝ) ht_vec
      rwa [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu₀_norm, one_pow,
        inner_smul_right, ha_w₀] at hin
    have h2s : sA ^ 2 = sD ^ 2 - 2 * c * sD + 1 := by
      have hsq := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2) hs_vec
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hsD,
        Real.norm_of_nonneg hsA, hv_norm, hu₀_norm, hwψ_norm, mul_one, mul_one,
        inner_smul_left, RCLike.conj_to_real, real_inner_comm u₀ v] at hsq
      linarith
    have h2t : tA ^ 2 = tD ^ 2 - 2 * c * tD + 1 := by
      have hsq := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2) ht_vec
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg htD_pos.le,
        Real.norm_of_nonneg htA_pos.le, hv_norm, hu₀_norm, hw₀_norm, mul_one, mul_one,
        inner_smul_left, RCLike.conj_to_real, real_inner_comm u₀ v] at hsq
      linarith
    have hc_lt : c ^ 2 < 1 := by
      have hlt := (crossVec_ne_zero_iff_abs_inner_lt_one hu₀_norm hv_norm).mp hcr_v
      rw [← sq_abs]; nlinarith [abs_nonneg c]
    have ha_lt : a ^ 2 < 1 := by
      have hlt := (crossVec_ne_zero_iff_abs_inner_lt_one hA hdAm₀_norm).mp hcr_a
      rw [neg_sq, ← sq_abs]; nlinarith [abs_nonneg ⟪dA0, dA m₀⟫_ℝ]
    obtain ⟨hsD_eq, hsA_eq⟩ := cone_ray_scalar_unique hc_lt ha_lt hsD_pos hsA
      htD_pos htA_pos h1s h2s h1t h2t
    have hw_eq : wψ = w₀ := smul_right_injective (EuclideanSpace ℝ (Fin 3)) hsA_pos.ne' (by
      dsimp only; rw [← hs_vec, hsD_eq, ht_vec, ← hsA_eq])
    have hQ_one : RUE⁻¹ * Rψ = 1 := eq_one_of_mem_specialOrthogonalGroup_of_fix_noncollinear hcr_a
      (by rw [actSO3_mul, actSO3_losCompatibleRotation_self, ← hlos, actSO3_inv_actSO3])
      (by rw [actSO3_mul]; change actSO3 RUE⁻¹ wψ = dA m₀; rw [hw_eq, actSO3_inv_actSO3])
    exact hψ₀_uniq ψ ⟨hψ_mem, (inv_mul_eq_one.mp hQ_one)⟩
  exact ⟨ψ₀, ⟨hψ₀_mem, hR₀, hobj₀, hleast, hzero_eq⟩,
    fun ψ ⟨hψ_mem, hRψ_eq, _⟩ ↦ hψ₀_uniq ψ ⟨hψ_mem, hRψ_eq.symm⟩⟩

end NoiselessRecovery

end

end Papers.arxiv_2204_05189
