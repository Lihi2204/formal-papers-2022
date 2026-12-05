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

public import Papers.arxiv_2211_04510.TraceClassDecay

/-!
# Exponentially Decaying Operators and Offset Separation Criteria

Provides the `HasExpDecay` closure algebra (sums, negatives, products, and powers of exponentially
localized operators on `SingleParticleHilbert σ`) together with trace-class membership criteria
under linear and offset spatial separation.

## Main declarations

- `HasExpDecay`: exponential decay bound $|\langle j | T | k \rangle| \le M e^{-r \|j-k\|_1}$.
- `hasExpDecay_gappedProjector`, `hasExpDecay_spatialProj`, `HasExpDecay.zero`,
  `HasExpDecay.add`, `HasExpDecay.neg`, `HasExpDecay.sub`, `HasExpDecay.mul`,
  `HasExpDecay.pow`: ideal-style closure of `HasExpDecay`.
- `isTraceClassOp_spatialProj_expDecay_sep`, `isTraceClassOp_spatialProj_mul_of_sep`:
  trace-class criteria under linear and constant-offset spatial separation.
-/

public section

noncomputable section

open Complex Filter Topology InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace lp

namespace Papers.arxiv_2211_04510

/-- Operator with exponentially decaying matrix elements in the site basis. -/
def HasExpDecay {σ : Type*} (T : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) :
    Prop :=
  ∃ M r : ℝ, 0 ≤ M ∧ 0 < r ∧ ∀ j k : LatticeSite σ,
    ‖⟪siteBasis j, T (siteBasis k)⟫_ℂ‖ ≤ M * Real.exp (-r * latDist j.1 k.1)

theorem hasExpDecay_gappedProjector {σ : Type*} [Fintype σ] (P : GappedProjector σ) :
    HasExpDecay P.op := by
  refine ⟨P.decayConst, 1 / P.corrLength, P.decayConst_pos.le,
    div_pos zero_lt_one P.corrLength_pos, fun j k ↦ ?_⟩
  refine (P.decay j k).trans_eq ?_
  ring_nf

theorem hasExpDecay_spatialProj {σ : Type*} (S : Set (ℤ × ℤ)) :
    HasExpDecay (spatialProj S : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) := by
  classical
  refine ⟨1, 1, zero_le_one, zero_lt_one, fun j k ↦ ?_⟩
  rw [spatialProj_siteBasis S k]
  split_ifs with hk
  · by_cases hjk : j = k
    · subst hjk
      rw [latDist_self, mul_zero, Real.exp_zero, mul_one, inner_self_eq_norm_sq_to_K,
        siteBasis_norm]
      simp
    · rw [inner_siteBasis, ite_eq_right_iff.mpr (fun h ↦ absurd h hjk), norm_zero]
      exact mul_nonneg zero_le_one (Real.exp_nonneg _)
  · rw [inner_zero_right, norm_zero]
    positivity

theorem HasExpDecay.zero {σ : Type*} :
    HasExpDecay (0 : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) :=
  ⟨0, 1, le_rfl, zero_lt_one, fun _ _ ↦ by simp⟩

theorem HasExpDecay.add {σ : Type*}
    {A B : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ}
    (hA : HasExpDecay A) (hB : HasExpDecay B) : HasExpDecay (A + B) := by
  obtain ⟨M₁, r₁, hM₁, hr₁, dA⟩ := hA
  obtain ⟨M₂, r₂, hM₂, hr₂, dB⟩ := hB
  refine ⟨M₁ + M₂, min r₁ r₂, by linarith, lt_min hr₁ hr₂, fun j k ↦ ?_⟩
  rw [add_apply, inner_add_right]
  refine (norm_add_le _ _).trans ?_
  have h1 : M₁ * Real.exp (-r₁ * latDist j.1 k.1) ≤
      M₁ * Real.exp (-min r₁ r₂ * latDist j.1 k.1) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM₁
    have := latDist_nonneg j.1 k.1
    nlinarith [min_le_left r₁ r₂]
  have h2 : M₂ * Real.exp (-r₂ * latDist j.1 k.1) ≤
      M₂ * Real.exp (-min r₁ r₂ * latDist j.1 k.1) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM₂
    have := latDist_nonneg j.1 k.1
    nlinarith [min_le_right r₁ r₂]
  linarith [dA j k, dB j k]

theorem HasExpDecay.neg {σ : Type*}
    {A : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ}
    (hA : HasExpDecay A) : HasExpDecay (-A) := by
  obtain ⟨M, r, hM, hr, dA⟩ := hA
  refine ⟨M, r, hM, hr, fun j k ↦ ?_⟩
  rw [neg_apply, inner_neg_right, norm_neg]
  exact dA j k

theorem HasExpDecay.sub {σ : Type*}
    {A B : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ}
    (hA : HasExpDecay A) (hB : HasExpDecay B) : HasExpDecay (A - B) := by
  rw [sub_eq_add_neg]
  exact hA.add hB.neg

theorem HasExpDecay.mul {σ : Type*} [Finite σ]
    {A B : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ}
    (hA : HasExpDecay A) (hB : HasExpDecay B) : HasExpDecay (A * B) := by
  obtain ⟨M₁, r₁, hM₁, hr₁, dA⟩ := hA
  obtain ⟨M₂, r₂, hM₂, hr₂, dB⟩ := hB
  set r : ℝ := min r₁ r₂ / 2
  have hr : 0 < r := half_pos (lt_min hr₁ hr₂)
  set Z : ℝ := ∑' l : LatticeSite σ, Real.exp (-r * latNorm l.1)
  have hZ_sum : Summable fun l : LatticeSite σ ↦ Real.exp (-r * latNorm l.1) :=
    summable_exp_neg_latNorm_site hr
  have hZ_nonneg : 0 ≤ Z := tsum_nonneg fun _ ↦ Real.exp_nonneg _
  refine ⟨M₁ * M₂ * Z, r, by positivity, hr, fun j k ↦ ?_⟩
  let f : SingleParticleHilbert σ →L[ℂ] ℂ := (innerSL ℂ (siteBasis j)).comp A
  have hsum := (siteHilbertBasis σ).hasSum_repr (B (siteBasis k))
  have hmap := hsum.map f f.continuous
  have hval : f (B (siteBasis k)) = ⟪siteBasis j, (A * B) (siteBasis k)⟫_ℂ := by
    simp [f, ContinuousLinearMap.mul_def]
  rw [← hval, ← hmap.tsum_eq]
  have hshift_eq : (∑' l : LatticeSite σ, Real.exp (-r * latDist l.1 j.1)) = Z := by
    let e : LatticeSite σ ≃ LatticeSite σ :=
      ⟨fun l ↦ ((l.1.1 + j.1.1, l.1.2 + j.1.2), l.2),
       fun l ↦ ((l.1.1 - j.1.1, l.1.2 - j.1.2), l.2),
       fun l ↦ by ext <;> simp,
       fun l ↦ by ext <;> simp⟩
    rw [← e.tsum_eq]
    refine tsum_congr fun l ↦ ?_
    simp [e, latDist_def, latNorm_def]
  have hterm : ∀ l : LatticeSite σ,
      ‖f (((siteHilbertBasis σ).repr (B (siteBasis k))) l • siteHilbertBasis σ l)‖ ≤
        (M₁ * M₂ * Real.exp (-r * latDist j.1 k.1)) * Real.exp (-r * latDist l.1 j.1) := by
    intro l
    dsimp only [f]
    rw [map_smul, smul_eq_mul, (siteHilbertBasis σ).repr_apply_apply, siteHilbertBasis_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, norm_mul, mul_comm]
    refine (mul_le_mul (dA j l) (dB l k) (norm_nonneg _) (by positivity)).trans ?_
    have htri := latDist_triangle j.1 l.1 k.1
    have hdlj : latDist j.1 l.1 = latDist l.1 j.1 := latDist_comm j.1 l.1
    have hdlk : 0 ≤ latDist l.1 k.1 := latDist_nonneg l.1 k.1
    have hr1 : 2 * r ≤ r₁ := by dsimp only [r]; linarith [min_le_left r₁ r₂]
    have hr2 : 2 * r ≤ r₂ := by dsimp only [r]; linarith [min_le_right r₁ r₂]
    calc M₁ * Real.exp (-r₁ * latDist j.1 l.1) * (M₂ * Real.exp (-r₂ * latDist l.1 k.1))
        = M₁ * M₂ * Real.exp (-(r₁ * latDist j.1 l.1 + r₂ * latDist l.1 k.1)) := by
          rw [mul_mul_mul_comm, ← Real.exp_add]; ring_nf
      _ ≤ M₁ * M₂ * Real.exp (-(r * latDist j.1 k.1 + r * latDist l.1 j.1)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          nlinarith [latDist_nonneg j.1 l.1]
      _ = (M₁ * M₂ * Real.exp (-r * latDist j.1 k.1)) * Real.exp (-r * latDist l.1 j.1) := by
          have hrearr : -(r * latDist j.1 k.1 + r * latDist l.1 j.1) =
              -r * latDist j.1 k.1 + -r * latDist l.1 j.1 := by ring
          rw [hrearr, Real.exp_add]
          ring
  have hshift_sum : Summable fun l : LatticeSite σ ↦ Real.exp (-r * latDist l.1 j.1) := by
    let e : LatticeSite σ ≃ LatticeSite σ :=
      ⟨fun l ↦ ((l.1.1 + j.1.1, l.1.2 + j.1.2), l.2),
       fun l ↦ ((l.1.1 - j.1.1, l.1.2 - j.1.2), l.2),
       fun l ↦ by ext <;> simp,
       fun l ↦ by ext <;> simp⟩
    rw [← e.summable_iff]
    refine hZ_sum.congr fun l ↦ ?_
    simp [e, latDist_def, latNorm_def]
  have hsum_norm : Summable fun l : LatticeSite σ ↦
      ‖f (((siteHilbertBasis σ).repr (B (siteBasis k))) l • siteHilbertBasis σ l)‖ :=
    (hshift_sum.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  refine (norm_tsum_le_tsum_norm hsum_norm).trans ?_
  refine (hsum_norm.tsum_le_tsum hterm (hshift_sum.mul_left _)).trans_eq ?_
  rw [tsum_mul_left, hshift_eq]
  ring

theorem HasExpDecay.pow {σ : Type*} [Finite σ]
    {A : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ}
    (hA : HasExpDecay A) (n : ℕ) : HasExpDecay (A ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, ← spatialProj_univ]
    exact hasExpDecay_spatialProj Set.univ
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hA

theorem isTraceClassOp_spatialProj_expDecay_sep {σ : Type*} [Finite σ]
    {T : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ} (hT : HasExpDecay T)
    {U V : Set (ℤ × ℤ)} {c : ℝ} (hc : 0 < c)
    (hsep : ∀ a ∈ U, ∀ b ∈ V, c * (latNorm a + latNorm b) ≤ latDist a b) :
    IsTraceClassOp (spatialProj U * T * spatialProj V) := by
  obtain ⟨M, r, hM, hr, dT⟩ := hT
  refine isTraceClassOp_of_matrix_exp_decay (M := M) (mul_pos hr hc) fun j k ↦ ?_
  have hinner : ⟪siteBasis j,
      ((spatialProj U * T * spatialProj V :
          SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) (siteBasis k))⟫_ℂ =
      ⟪spatialProj U (siteBasis j), T (spatialProj V (siteBasis k))⟫_ℂ := by
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    exact (inner_spatialProj_left U (siteBasis j) _).symm
  rw [hinner, spatialProj_siteBasis U j, spatialProj_siteBasis V k]
  split_ifs with hj hk
  · refine (dT j k).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM
    have h1 := hsep j.1 hj k.1 hk
    nlinarith
  · simp only [map_zero, inner_zero_right, norm_zero]
    positivity
  · simp only [inner_zero_left, norm_zero]
    positivity
  · simp only [inner_zero_left, norm_zero]
    positivity

theorem hasExpDecay_def {σ : Type*}
    (T : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) :
    HasExpDecay T ↔ ∃ M r : ℝ, 0 ≤ M ∧ 0 < r ∧ ∀ j k : LatticeSite σ,
      ‖⟪siteBasis j, T (siteBasis k)⟫_ℂ‖ ≤ M * Real.exp (-r * latDist j.1 k.1) := by
  rw [HasExpDecay]

theorem eq_of_inner_siteBasis_eq {σ : Type*}
    {S T : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ}
    (h : ∀ j k : LatticeSite σ,
      ⟪siteBasis j, S (siteBasis k)⟫_ℂ = ⟪siteBasis j, T (siteBasis k)⟫_ℂ) :
    S = T := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  refine (siteHilbertBasis σ).repr.injective ?_
  ext j
  rw [(siteHilbertBasis σ).repr_apply_apply, (siteHilbertBasis σ).repr_apply_apply,
    siteHilbertBasis_apply]
  have hrep := (siteHilbertBasis σ).hasSum_repr ψ
  have hS : HasSum (fun k : LatticeSite σ ↦
      (siteHilbertBasis σ).repr ψ k * ⟪siteBasis j, S (siteBasis k)⟫_ℂ)
      ⟪siteBasis j, S ψ⟫_ℂ := by
    simpa [siteBasis_def, inner_smul_right] using ((hrep.mapL S).mapL (innerSL ℂ (siteBasis j)))
  have hT : HasSum (fun k : LatticeSite σ ↦
      (siteHilbertBasis σ).repr ψ k * ⟪siteBasis j, T (siteBasis k)⟫_ℂ)
      ⟪siteBasis j, T ψ⟫_ℂ := by
    simpa [siteBasis_def, inner_smul_right] using ((hrep.mapL T).mapL (innerSL ℂ (siteBasis j)))
  exact hS.unique (hT.congr_fun fun k ↦ by rw [h j k])

theorem inner_spatialProj_mul_siteBasis {σ : Type*} (U V : Set (ℤ × ℤ))
    (A : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) (j k : LatticeSite σ) :
    ⟪siteBasis j,
        ((spatialProj U * A * spatialProj V :
            SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) (siteBasis k))⟫_ℂ =
      @ite _ (j.1 ∈ U ∧ k.1 ∈ V) (Classical.propDecidable _)
        ⟪siteBasis j, A (siteBasis k)⟫_ℂ 0 := by
  classical
  have hadj : ⟪siteBasis j, spatialProj U (A (spatialProj V (siteBasis k)))⟫_ℂ =
      ⟪spatialProj U (siteBasis j), A (spatialProj V (siteBasis k))⟫_ℂ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (spatialProj_isSelfAdjoint U) _ _).symm
  change ⟪siteBasis j, spatialProj U (A (spatialProj V (siteBasis k)))⟫_ℂ = _
  rw [hadj, spatialProj_siteBasis U j, spatialProj_siteBasis V k]
  split_ifs with h1 h2 h3 <;> simp_all

theorem summable_matrix_spatialProj_mul_of_sep {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) {U V : Set (ℤ × ℤ)} {C₀ : ℝ}
    (hsep : ∀ a ∈ U, ∀ b ∈ V, latNorm a + latNorm b - C₀ ≤ latDist a b) :
    Summable fun p : LatticeSite σ × LatticeSite σ ↦
      ‖⟪siteBasis p.1,
        ((spatialProj U * P.op * spatialProj V :
            SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) (siteBasis p.2))⟫_ℂ‖ := by
  classical
  set C₁ : ℝ := P.decayConst * Real.exp (C₀ / P.corrLength)
  let g : LatticeSite σ × LatticeSite σ → ℝ := fun p ↦
    C₁ * (Real.exp (-(1 / P.corrLength) * latNorm p.1.1) *
      Real.exp (-(1 / P.corrLength) * latNorm p.2.1))
  have hr : 0 < 1 / P.corrLength := div_pos zero_lt_one P.corrLength_pos
  have hg_sum : Summable g :=
    ((summable_exp_neg_latNorm_site hr).mul_of_nonneg
      (summable_exp_neg_latNorm_site hr)
      (fun _ ↦ Real.exp_nonneg _) (fun _ ↦ Real.exp_nonneg _)).mul_left C₁
  refine hg_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨j, k⟩ ↦ ?_
  rw [inner_spatialProj_mul_siteBasis]
  split_ifs with hjk
  · calc ‖⟪siteBasis j, P.op (siteBasis k)⟫_ℂ‖
        ≤ P.decayConst * Real.exp (-latDist j.1 k.1 / P.corrLength) := P.decay j k
      _ ≤ P.decayConst * Real.exp (-(latNorm j.1 + latNorm k.1 - C₀) / P.corrLength) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (div_le_div_of_nonneg_right (neg_le_neg (hsep j.1 hjk.1 k.1 hjk.2))
              P.corrLength_pos.le)) P.decayConst_pos.le
      _ = g (j, k) := by
          dsimp only [g, C₁]; rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
  · rw [norm_zero]
    dsimp only [g, C₁]
    exact mul_nonneg (mul_nonneg P.decayConst_pos.le (Real.exp_nonneg _))
      (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))

theorem isTraceClassOp_spatialProj_mul_of_sep {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) {U V : Set (ℤ × ℤ)} {C₀ : ℝ}
    (hsep : ∀ a ∈ U, ∀ b ∈ V, latNorm a + latNorm b - C₀ ≤ latDist a b) :
    IsTraceClassOp
      ((spatialProj U : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) *
        P.op * spatialProj V) := by
  classical
  refine isTraceClassOp_of_matrix_exp_decay (M := P.decayConst * Real.exp (C₀ / P.corrLength))
    (r := 1 / P.corrLength) (div_pos zero_lt_one P.corrLength_pos) fun j k ↦ ?_
  rw [inner_spatialProj_mul_siteBasis]
  split_ifs with hjk
  · refine (P.decay j k).trans ?_
    have h1 : latNorm j.1 + latNorm k.1 - C₀ ≤ latDist j.1 k.1 := hsep j.1 hjk.1 k.1 hjk.2
    have hξ : 0 < P.corrLength := P.corrLength_pos
    calc P.decayConst * Real.exp (-latDist j.1 k.1 / P.corrLength)
        ≤ P.decayConst * Real.exp (-(latNorm j.1 + latNorm k.1 - C₀) / P.corrLength) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (div_le_div_of_nonneg_right (neg_le_neg h1) hξ.le)) P.decayConst_pos.le
      _ = P.decayConst * Real.exp (C₀ / P.corrLength) *
            Real.exp (-(1 / P.corrLength) * (latNorm j.1 + latNorm k.1)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  · rw [norm_zero]
    exact mul_nonneg (mul_nonneg P.decayConst_pos.le (Real.exp_nonneg _)) (Real.exp_nonneg _)

end Papers.arxiv_2211_04510
