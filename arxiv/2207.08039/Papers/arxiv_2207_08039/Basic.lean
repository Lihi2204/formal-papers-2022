module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shusen Ding, Dylan Helliwell, Gavin Pandya,
   Arya Yae, "Further Study on Domains and Quasihyperbolic Distances", arXiv:2207.08039v1,
   https://arxiv.org/abs/2207.08039. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GromovHyperbolicDomains.AveragingDomains.Basic
public import PaperLib.Analysis.GromovHyperbolicDomains.AveragingDomains.ConnectedUnions
public import PaperLib.Analysis.GromovHyperbolicDomains.AveragingDomains.ConvexDomains
public import PaperLib.Analysis.GromovHyperbolicDomains.AveragingDomains.Sufficiency
public import PaperLib.Analysis.Sobolev.StarShapedPoincare

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Standing Setup and Euclidean Geometry Helpers for `arXiv:2207.08039v1`

Foundational Euclidean geometry, volume-splitting, affine-isometry invariance, coordinate-box, and
quasihyperbolic path-chaining lemmas on `EuclideanSpace ℝ (Fin n)` (`n ≥ 2`) supporting the
formalization of Ding, Helliwell, Pandya, and Yae (*Further Study on Domains and Quasihyperbolic
Distances*, `arXiv:2207.08039v1`).

## Main declarations

* `Papers.arxiv_2207_08039.splitFirstLIE`,
  `Papers.arxiv_2207_08039.splitFirstEquiv`,
  `Papers.arxiv_2207_08039.measurePreserving_splitFirstEquiv`: isometric and volume-preserving
  splitting of `EuclideanSpace ℝ (Fin (m + 1))` into `ℝ × EuclideanSpace ℝ (Fin m)`.
* `Papers.arxiv_2207_08039.unitBallVol`, `Papers.arxiv_2207_08039.volume_real_closedBall`:
  unit-ball Lebesgue volume in `EuclideanSpace ℝ (Fin k)` and scaling of closed balls.
* `Papers.arxiv_2207_08039.isLsAveraging_affine_isometry`: invariance of
  `MeasureTheory.IsLsAveraging` under Euclidean rigid motions `z ↦ b + Q z`.
* `Papers.arxiv_2207_08039.openBox`, `Papers.arxiv_2207_08039.closedBox`,
  `Papers.arxiv_2207_08039.volume_openBox`, `Papers.arxiv_2207_08039.volume_closedBox`,
  `Papers.arxiv_2207_08039.dist_le_of_mem_closedBox`: coordinate boxes, volumes, and diameter
  bounds.
* `Papers.arxiv_2207_08039.quasihyperbolicDist_segment_le`,
  `Papers.arxiv_2207_08039.quasihyperbolicDist_chain_le`: segment and finite-chain upper
  bounds for `Metric.quasihyperbolicDist`.

## Source correspondence

* Section 2 ( of `domains.tex`): standing
  bounded connected open domain conventions, $L^s$-averaging domains
  (`MeasureTheory.IsLsAveraging`), quasihyperbolic distance (`Metric.quasihyperbolicDist`), and
  $p$-Poincaré domains (`MeasureTheory.IsPoincareDomain`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set TauCeti Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2207_08039

/-! ### 1. Euclidean Coordinate Splitting and Volume Preservation -/

section CoordinateSplit

/-- Linear isometric equivalence splitting `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))` into
`EuclideanSpace ℝ (Fin (m + 1))` by prepending the first coordinate via `Fin.cons`. -/
noncomputable def splitFirstLIE (m : ℕ) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) where
  toFun p := WithLp.toLp 2 (Fin.cons p.ofLp.1 (WithLp.ofLp p.ofLp.2))
  invFun x := WithLp.toLp 2 (x 0, WithLp.toLp 2 (Fin.tail x))
  map_add' p q := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  map_smul' c p := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  left_inv p := by
    apply (WithLp.equiv 2 (ℝ × EuclideanSpace ℝ (Fin m))).injective
    ext
    · rfl
    · simp
  right_inv x := by
    apply (WithLp.equiv 2 (Fin (m + 1) → ℝ)).injective
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  norm_map' p := by
    rw [EuclideanSpace.norm_eq, WithLp.prod_norm_eq_of_L2]
    congr 1
    rw [Fin.sum_univ_succ]
    simp [EuclideanSpace.norm_sq_eq]

@[simp, grind =]
theorem splitFirstLIE_apply (m : ℕ) (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))
    (i : Fin (m + 1)) :
    splitFirstLIE m p i = Fin.cons (α := fun _ ↦ ℝ) p.ofLp.1 (WithLp.ofLp p.ofLp.2) i :=
  rfl

@[simp, grind =]
theorem splitFirstLIE_symm_fst (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ((splitFirstLIE m).symm x).fst = x 0 := by
  simp [splitFirstLIE]; rfl

@[simp, grind =]
theorem splitFirstLIE_symm_snd (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) (j : Fin m) :
    ((splitFirstLIE m).symm x).snd j = x j.succ := by
  simp [splitFirstLIE]; rfl

/-- Measurable equivalence splitting `ℝ × EuclideanSpace ℝ (Fin m)` into
`EuclideanSpace ℝ (Fin (m + 1))`. -/
noncomputable def splitFirstEquiv (m : ℕ) :
    ℝ × EuclideanSpace ℝ (Fin m) ≃ᵐ EuclideanSpace ℝ (Fin (m + 1)) :=
  (MeasurableEquiv.toLp 2 (ℝ × EuclideanSpace ℝ (Fin m))).trans
    (splitFirstLIE m).toHomeomorph.toMeasurableEquiv

@[simp, grind =]
theorem splitFirstEquiv_apply (m : ℕ) (a : ℝ) (y : EuclideanSpace ℝ (Fin m)) (i : Fin (m + 1)) :
    splitFirstEquiv m (a, y) i = Fin.cons (α := fun _ ↦ ℝ) a (WithLp.ofLp y) i :=
  rfl

@[simp, grind =]
theorem splitFirstEquiv_symm_fst (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ((splitFirstEquiv m).symm x).1 = x 0 := by
  simp [splitFirstEquiv, splitFirstLIE]; rfl

@[simp, grind =]
theorem splitFirstEquiv_symm_snd (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) (j : Fin m) :
    ((splitFirstEquiv m).symm x).2 j = x j.succ := by
  simp [splitFirstEquiv, splitFirstLIE]; rfl

/-- `splitFirstEquiv m` preserves Lebesgue volume. -/
theorem measurePreserving_splitFirstEquiv (m : ℕ) :
    MeasurePreserving (splitFirstEquiv m) volume volume :=
  (splitFirstLIE m).measurePreserving.comp (WithLp.volume_preserving_toLp ℝ _)

/-- Isometric equivalence identifying `EuclideanSpace ℝ (Fin n)` with
`EuclideanSpace ℝ (Fin m)` when `n = m`. -/
noncomputable def finCongrLIE {n m : ℕ} (h : n = m) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr h)

@[simp, grind =]
theorem finCongrLIE_apply {n m : ℕ} (h : n = m) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    finCongrLIE h x i = x ((finCongr h).symm i) :=
  rfl

end CoordinateSplit

/-! ### 2. Unit-Ball Volume and Rigid-Motion Invariance -/

section BallVolumeAndIsometry

/-- The Lebesgue volume of the unit open ball in `EuclideanSpace ℝ (Fin k)`. -/
noncomputable def unitBallVol (k : ℕ) : ℝ :=
  (volume : Measure (EuclideanSpace ℝ (Fin k))).real (ball 0 1)

theorem unitBallVol_def (k : ℕ) :
    unitBallVol k = (volume : Measure (EuclideanSpace ℝ (Fin k))).real (ball 0 1) :=
  rfl

/-- Positivity of `unitBallVol k` for every `k : ℕ`. -/
theorem unitBallVol_pos (k : ℕ) : 0 < unitBallVol k :=
  ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' isBounded_ball.measure_lt_top.ne

/-- Real volume of a closed ball of radius `r ≥ 0` in `EuclideanSpace ℝ (Fin k)`. -/
theorem volume_real_closedBall (k : ℕ) (c : EuclideanSpace ℝ (Fin k)) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (EuclideanSpace ℝ (Fin k))).real (closedBall c r) =
      unitBallVol k * r ^ k := by
  rw [unitBallVol_def, Measure.real, Measure.addHaar_closedBall (μ := volume) c hr]
  simp only [Measure.real, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr k)]
  ring

/-- `MeasureTheory.IsLsAveraging` for Lebesgue volume is invariant under any rigid motion
`z ↦ b + Q z` in a finite-dimensional real inner product space. -/
theorem isLsAveraging_affine_isometry {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (b : E) (Q : E ≃ₗᵢ[ℝ] E)
    {Ω : Set E} {s : ℝ} (havg : IsLsAveraging volume Ω s) :
    IsLsAveraging volume ((fun z ↦ b + Q z) '' Ω) s := by
  rcases havg with ⟨hs, hΩ_top, C, hC_pos, hC⟩
  let T : E → E := fun z ↦ b + Q z
  let eh : E ≃ₜ E := Q.toHomeomorph.trans (Homeomorph.addLeft b)
  let e : E ≃ᵐ E := eh.toMeasurableEquiv
  have he_eq : ∀ z, e z = T z := fun _ ↦ rfl
  have hT_mp : MeasurePreserving e volume volume :=
    (measurePreserving_add_left volume b).comp Q.measurePreserving
  let Ω' : Set E := T '' Ω
  have hpre : e ⁻¹' Ω' = Ω := by
    ext z
    simp only [mem_preimage, he_eq, Ω', mem_image, T]
    constructor
    · rintro ⟨w, hw, hweq⟩
      have : Q w = Q z := add_left_cancel hweq
      simpa [Q.injective this] using hw
    · intro hz
      exact ⟨z, hz, rfl⟩
  have hΩ'_top : volume Ω' ≠ ∞ := by
    rw [← hT_mp.measure_preimage_emb e.measurableEmbedding, hpre]
    exact hΩ_top
  refine ⟨hs, hΩ'_top, C, hC_pos, fun u hu_loc ↦ ?_⟩
  let v : E → ℝ := u ∘ T
  have hv_loc : LocallyIntegrableOn v Ω volume := by
    intro x hx
    obtain ⟨t, ht, hint⟩ := hu_loc (e x) ⟨x, hx, rfl⟩
    refine ⟨e ⁻¹' t, ?_, (hT_mp.integrableOn_comp_preimage e.measurableEmbedding).mpr hint⟩
    have hmaps : MapsTo e Ω Ω' := fun z hz ↦ ⟨z, hz, rfl⟩
    exact (eh.continuous.continuousWithinAt.tendsto_nhdsWithin hmaps) ht
  have h_eq_Ω :
      (⨍⁻ z in Ω', ‖u z - ⨍ y in Ω', u y ∂volume‖ₑ ^ s ∂volume) ^ (1 / s) =
        (⨍⁻ z in Ω, ‖v z - ⨍ y in Ω, v y ∂volume‖ₑ ^ s ∂volume) ^ (1 / s) := by
    have himg : e '' Ω = Ω' := by rw [← hpre, e.image_preimage]
    have havg_eq : ⨍ y in Ω', u y ∂volume = ⨍ y in Ω, v y ∂volume := by
      rw [setAverage_eq, setAverage_eq, ← hpre]
      simp only [Measure.real, hT_mp.measure_preimage_emb e.measurableEmbedding]
      congr 1
      rw [hpre, ← himg]
      exact hT_mp.setIntegral_image_emb e.measurableEmbedding u Ω
    rw [havg_eq]
    congr 1
    rw [setLAverage_eq, setLAverage_eq, ← hpre, hT_mp.measure_preimage_emb e.measurableEmbedding]
    congr 1
    simpa only [hpre, he_eq, v, Function.comp_apply] using
      (hT_mp.setLIntegral_comp_preimage_emb e.measurableEmbedding
        (fun z ↦ ‖u z - ⨍ y in Ω, v y ∂volume‖ₑ ^ s) Ω').symm
  rw [h_eq_Ω]
  refine (hC v hv_loc).trans (mul_le_mul_right (iSup₂_le fun c r ↦ iSup₂_le fun hr hB ↦ ?_) _)
  have hB' : ball (T c) r ⊆ Ω' := by
    intro y hy
    rw [mem_ball, dist_eq_norm] at hy
    let x : E := Q.symm (y - b)
    have hxB : x ∈ ball c r := by
      rw [mem_ball, dist_eq_norm]
      have : Q (x - c) = y - T c := by
        simp only [x, T, map_sub, LinearIsometryEquiv.apply_symm_apply]; abel
      rw [← Q.norm_map (x - c), this]
      exact hy
    exact ⟨x, hB hxB, by simp [T, x]⟩
  have h_eq_B :
      (⨍⁻ z in ball c r, ‖v z - ⨍ y in ball c r, v y ∂volume‖ₑ ^ s ∂volume) ^ (1 / s) =
        (⨍⁻ z in ball (T c) r,
          ‖u z - ⨍ y in ball (T c) r, u y ∂volume‖ₑ ^ s ∂volume) ^ (1 / s) := by
    have hpreB : e ⁻¹' ball (T c) r = ball c r := by
      ext z
      simp only [mem_preimage, he_eq, mem_ball, dist_eq_norm, T, add_sub_add_left_eq_sub,
        ← map_sub Q z c, Q.norm_map]
    have himgB : e '' ball c r = ball (T c) r := by rw [← hpreB, e.image_preimage]
    have havgB : ⨍ y in ball (T c) r, u y ∂volume = ⨍ y in ball c r, v y ∂volume := by
      rw [setAverage_eq, setAverage_eq, ← hpreB]
      simp only [Measure.real, hT_mp.measure_preimage_emb e.measurableEmbedding]
      congr 1
      rw [hpreB, ← himgB]
      exact hT_mp.setIntegral_image_emb e.measurableEmbedding u (ball c r)
    rw [havgB]
    congr 1
    rw [setLAverage_eq, setLAverage_eq, ← hpreB, hT_mp.measure_preimage_emb e.measurableEmbedding]
    congr 1
    simpa only [hpreB, he_eq, v, Function.comp_apply] using
      (hT_mp.setLIntegral_comp_preimage_emb e.measurableEmbedding
        (fun z ↦ ‖u z - ⨍ y in ball c r, v y ∂volume‖ₑ ^ s) (ball (T c) r))
  rw [h_eq_B]
  exact le_iSup_of_le (T c) (le_iSup_of_le r (le_iSup_of_le hr (le_iSup_of_le hB' le_rfl)))

end BallVolumeAndIsometry

/-! ### 3. Coordinate Boxes and Diameter Bounds -/

section CoordinateBoxes

variable {n : ℕ}

/-- Open coordinate box `∏ i, (a i, b i)` inside `EuclideanSpace ℝ (Fin n)`. -/
def openBox (a b : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∀ i, a i < z i ∧ z i < b i}

/-- Closed coordinate box `∏ i, [a i, b i]` inside `EuclideanSpace ℝ (Fin n)`. -/
def closedBox (a b : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∀ i, a i ≤ z i ∧ z i ≤ b i}

@[simp, grind =]
theorem mem_openBox {a b : Fin n → ℝ} {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ openBox a b ↔ ∀ i, a i < z i ∧ z i < b i :=
  Iff.rfl

@[simp, grind =]
theorem mem_closedBox {a b : Fin n → ℝ} {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ closedBox a b ↔ ∀ i, a i ≤ z i ∧ z i ≤ b i :=
  Iff.rfl

theorem isOpen_openBox (a b : Fin n → ℝ) : IsOpen (openBox a b) := by
  have heq : openBox a b = ⋂ i : Fin n, {z : EuclideanSpace ℝ (Fin n) | a i < z i ∧ z i < b i} := by
    ext z; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) i).continuous continuous_const)

theorem isClosed_closedBox (a b : Fin n → ℝ) : IsClosed (closedBox a b) := by
  have heq :
      closedBox a b = ⋂ i : Fin n, {z : EuclideanSpace ℝ (Fin n) | a i ≤ z i ∧ z i ≤ b i} := by
    ext z; simp
  rw [heq]
  exact isClosed_iInter fun i ↦
    (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).inter
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) i).continuous continuous_const)

theorem openBox_subset_closedBox (a b : Fin n → ℝ) : openBox a b ⊆ closedBox a b :=
  fun _ hz i ↦ ⟨(hz i).1.le, (hz i).2.le⟩

theorem volume_openBox {a b : Fin n → ℝ} :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) (openBox a b) =
      ∏ i : Fin n, ENNReal.ofReal (b i - a i) := by
  have hpre : (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' (Set.univ.pi fun i ↦ Ioo (a i) (b i)) =
      openBox a b := by
    ext z; simp [openBox]
  rw [← hpre, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet, Real.volume_pi_Ioo]

theorem volume_closedBox {a b : Fin n → ℝ} :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) (closedBox a b) =
      ∏ i : Fin n, ENNReal.ofReal (b i - a i) := by
  have hpre : (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' (Set.univ.pi fun i ↦ Icc (a i) (b i)) =
      closedBox a b := by
    ext z
    simp [closedBox, Pi.le_def, forall_and]
  rw [← hpre, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet]
  change (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ))
      (Set.univ.pi fun i ↦ Icc (a i) (b i)) = _
  rw [Measure.pi_pi (fun _ : Fin n ↦ (volume : Measure ℝ)) (fun i ↦ Icc (a i) (b i))]
  simp only [Real.volume_Icc]

/-- Diameter upper bound for a closed coordinate box with uniform coordinate span `L ≥ 0`. -/
theorem dist_le_of_mem_closedBox {a b : Fin n → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hspan : ∀ i, b i - a i ≤ L) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedBox a b)
    (hy : y ∈ closedBox a b) :
    dist x y ≤ √n * L := by
  rw [EuclideanSpace.dist_eq]
  have hsum : ∑ i : Fin n, dist (x i) (y i) ^ 2 ≤ n * L ^ 2 := by
    calc ∑ i : Fin n, dist (x i) (y i) ^ 2
      _ ≤ ∑ _i : Fin n, L ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.dist_eq]
          have hxi := hx i
          have hyi := hy i
          have habs : |x i - y i| ≤ L := abs_le.mpr
            ⟨by linarith [hspan i], by linarith [hspan i]⟩
          exact sq_le_sq' (by linarith [abs_nonneg (x i - y i)]) habs
      _ = n * L ^ 2 := by simp
  calc √(∑ i : Fin n, dist (x i) (y i) ^ 2)
    _ ≤ √(n * L ^ 2) := Real.sqrt_le_sqrt hsum
    _ = √n * √(L ^ 2) := Real.sqrt_mul (Nat.cast_nonneg n) _
    _ = √n * L := by rw [Real.sqrt_sq hL]

end CoordinateBoxes

/-! ### 4. Segment and Chain Upper Bounds for `Metric.quasihyperbolicDist` -/

section QuasihyperbolicPaths

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Segment upper bound for `Metric.quasihyperbolicDist`: if the straight segment from `x` to `y`
stays in `Ω` and has boundary distance at least `δ > 0` everywhere, then
`quasihyperbolicDist Ω x y ≤ dist x y / δ`. -/
theorem quasihyperbolicDist_segment_le {Ω : Set E} (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty)
    {x y : E} {δ : ℝ} (hδ : 0 < δ)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • x + t • y ∈ Ω)
    (hbd : ∀ t ∈ Icc (0 : ℝ) 1, δ ≤ boundaryDist Ω ((1 - t) • x + t • y)) :
    quasihyperbolicDist Ω x y ≤ dist x y / δ := by
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
  have hγ_pc1 : TauCeti.IsPiecewiseC1On γ 0 1 := TauCeti.IsPiecewiseC1On.of_contDiffOn
    (((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const)).contDiffOn
  have hderiv : ∀ t : ℝ, deriv γ t = y - x := fun t ↦ by
    have hd := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const x).add
      ((hasDerivAt_id t).smul_const y)
    change HasDerivAt γ ((0 - 1) • x + 1 • y) t at hd
    rw [hd.deriv]; module
  have hint := (intervalIntegrable_quasihyperbolicSpeed_of_isPiecewiseC1On hΩ hΩc hγ_pc1
    (uIcc_of_le (zero_le_one' ℝ) ▸ hseg)).1
  refine (quasihyperbolicDist_le_quasihyperbolicLength (by simp [γ]) (by simp [γ])
    hγ_pc1 hseg).trans ?_
  rw [quasihyperbolicLength_def, TauCeti.densityLength_def, uIcc_of_le (zero_le_one' ℝ),
    ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hpt : ∀ t ∈ Ioc (0 : ℝ) 1, quasihyperbolicDensity Ω (γ t) * ‖deriv γ t‖ ≤ dist x y / δ :=
    fun t ht ↦ by
      rw [quasihyperbolicDensity_def, hderiv t, ← norm_neg (y - x), neg_sub, ← dist_eq_norm,
        div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ hδ (hbd t (Ioc_subset_Icc_self ht))) dist_nonneg
  refine (setIntegral_mono_on hint (integrableOn_const (hs := by simp))
    measurableSet_Ioc hpt).trans ?_
  rw [setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one, sub_zero, one_smul]

/-- Triangle inequality along a finite sequence of points `p : Fin (m + 1) → E` in a connected open
proper domain `Ω`. -/
theorem quasihyperbolicDist_chain_le {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hΩc : Ωᶜ.Nonempty) :
    ∀ {m : ℕ} (p : Fin (m + 1) → E), (∀ i, p i ∈ Ω) →
      quasihyperbolicDist Ω (p 0) (p (Fin.last m)) ≤
        ∑ i : Fin m, quasihyperbolicDist Ω (p i.castSucc) (p i.succ)
  | 0, _, _ => by simp
  | m + 1, p, hp => by
    have hprev := quasihyperbolicDist_chain_le hΩ_open hΩ_conn hΩc
      (fun i : Fin (m + 1) ↦ p i.castSucc) (fun i ↦ hp i.castSucc)
    have htri := quasihyperbolicDist_triangle hΩ_open hΩ_conn hΩc
      (hp 0) (hp (Fin.last m).castSucc) (hp (Fin.last (m + 1)))
    rw [Fin.sum_univ_castSucc]
    have hsu : ∀ i : Fin m, (i.succ.castSucc : Fin (m + 2)) = i.castSucc.succ := fun _ ↦ rfl
    have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
    change quasihyperbolicDist Ω (p 0) (p (Fin.last m).castSucc) ≤ _ at hprev
    simp_rw [hsu] at hprev
    rw [hlast]
    linarith

end QuasihyperbolicPaths

end Papers.arxiv_2207_08039

end
