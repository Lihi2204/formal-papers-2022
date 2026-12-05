module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Illanes, Benjamin Vejnar, "The
   hyperspace of non-blockers of singletons, all the possible examples", arXiv:2212.07077,
   https://arxiv.org/abs/2212.07077. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Connected.PseudoArc
public import PaperLib.Topology.Metrizable.HilbertCube

/-!
# Geometric Coordinates for Embedded Pseudo-Arc Chains

This module builds the ambient product space `Ambient` and the explicit radial-angular coordinate
parametrization `chainPieceEmbed` used to embed countably many one-ended and two-ended chains of
pseudo-arcs into a compactum over the Hilbert cube:

1. **Ambient coordinates and Hilbert cube interpolation**: `Ambient`, the zero-height slice map
   `qEmbed`, linear coordinatewise interpolation `hilbertCubeLerp`, uniform radial scaling
   `scaleCube`, and the inverse-limit coordinate embedding `pseudoArcVal`.
2. **Pseudo-arc base points and endpoint parametrization**: canonical points `pseudoArcLeftBase` and
   `pseudoArcRightBase` in distinct disjoint composants of `TopologicalSpace.PseudoArc`, together
   with the normalized distance parameter `arcParam : PseudoArc → unitInterval` separating them
   (`arcParam y = 0 ↔ y = pseudoArcLeftBase`, `arcParam y = 1 ↔ y = pseudoArcRightBase`) and
   vanishing-at-endpoints factor `chainWeight`.
3. **Radial-angular separation and chain-piece embeddings**: the decaying radius `radial m t`,
   strictly monotone disjoint-band angle `ang m t`, the piece embedding `chainPieceEmbed m seq n`,
   adjacent endpoint gluing (`chainPieceEmbed_right_eq_succ_left`), trichotomy of collisions
   (`chainPieceEmbed_eq_iff`), and open sector/strip neighborhoods (`openChainStrip`,
   `openPieceStrip`, `openLeftRay`, `openBand`).

## Main declarations

- `Ambient`, `qEmbed`, `hilbertCubeLerp`, `scaleCube`, `pseudoArcVal`.
- `pseudoArcLeftBase`, `pseudoArcRightBase`, `arcParam`, `chainWeight`.
- `radial`, `angLow`, `angHigh`, `ang`, `chainPieceEmbed`, `chainPieceEmbed_right_eq_succ_left`,
  `chainPieceEmbed_eq_iff`, `isEmbedding_chainPieceEmbed`.
- `openChainStrip`, `openPieceStrip`, `openLeftRay`, `openBand`.

## Source correspondence

- Specification file: `main.tex`
- Section 2 (Hilbert cube base, distinct composants $p, q \in P$, glued copies
  $P \times \{n\}$ in $A$ and $B$, and open isolation neighborhoods of $P^*$ and $A_C, B_{U,V}$):
  `Ambient`, `qEmbed`, `pseudoArcLeftBase`, `pseudoArcRightBase`, `chainPieceEmbed`,
  `openChainStrip`, `openPieceStrip`, `openLeftRay`, `openBand`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_07077

open Set Topology TopologicalSpace

section AmbientCoordinates

/-- The ambient compact Hausdorff second-countable product space containing the Hilbert cube base
and all countably many attached chains of pseudo-arcs. -/
abbrev Ambient : Type :=
  HilbertCube × unitInterval × unitInterval × HilbertCube

/-- Canonical embedding of `HilbertCube` into `Ambient` at zero radial and angular coordinates. -/
@[expose]
def qEmbed (x : HilbertCube) : Ambient :=
  (x, 0, 0, hilbertCubeZero)

/-- Definitional unfolding of `qEmbed`. -/
lemma qEmbed_def (x : HilbertCube) : qEmbed x = (x, 0, 0, hilbertCubeZero) :=
  rfl

/-- First coordinate of `qEmbed x`. -/
@[simp]
lemma qEmbed_fst (x : HilbertCube) : (qEmbed x).1 = x :=
  rfl

/-- Radial coordinate of `qEmbed x`. -/
@[simp]
lemma qEmbed_r (x : HilbertCube) : (qEmbed x).2.1 = 0 :=
  rfl

/-- Angular coordinate of `qEmbed x`. -/
@[simp]
lemma qEmbed_w (x : HilbertCube) : (qEmbed x).2.2.1 = 0 :=
  rfl

/-- Fourth-block coordinate of `qEmbed x`. -/
@[simp]
lemma qEmbed_p (x : HilbertCube) : (qEmbed x).2.2.2 = hilbertCubeZero :=
  rfl

/-- `qEmbed` is continuous. -/
@[continuity, fun_prop]
lemma continuous_qEmbed : Continuous qEmbed :=
  continuous_id.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_const))

/-- `qEmbed` is injective. -/
lemma qEmbed_injective : Function.Injective qEmbed := by
  intro x y h
  exact congrArg Prod.fst h

/-- `qEmbed` is a topological embedding. -/
theorem isEmbedding_qEmbed : IsEmbedding qEmbed :=
  (continuous_qEmbed.isClosedEmbedding qEmbed_injective).isEmbedding

/-- Linear coordinatewise interpolation in `HilbertCube`. -/
@[expose]
def hilbertCubeLerp (x y : HilbertCube) (t : unitInterval) : HilbertCube :=
  fun i ↦ ⟨(1 - (t : ℝ)) * (x i : ℝ) + (t : ℝ) * (y i : ℝ), by
    have ht1 : 0 ≤ 1 - (t : ℝ) := unitInterval.one_sub_nonneg t
    have ht0 : 0 ≤ (t : ℝ) := unitInterval.nonneg t
    have hx0 : 0 ≤ (x i : ℝ) := unitInterval.nonneg (x i)
    have hy0 : 0 ≤ (y i : ℝ) := unitInterval.nonneg (y i)
    have hx1 : (x i : ℝ) ≤ 1 := unitInterval.le_one (x i)
    have hy1 : (y i : ℝ) ≤ 1 := unitInterval.le_one (y i)
    refine ⟨by positivity, ?_⟩
    calc (1 - (t : ℝ)) * (x i : ℝ) + (t : ℝ) * (y i : ℝ)
        ≤ (1 - (t : ℝ)) * 1 + (t : ℝ) * 1 := by gcongr
      _ = 1 := by ring⟩

/-- Definitional unfolding of `hilbertCubeLerp`. -/
lemma hilbertCubeLerp_def (x y : HilbertCube) (t : unitInterval) :
    hilbertCubeLerp x y t = fun i ↦ ⟨(1 - (t : ℝ)) * (x i : ℝ) + (t : ℝ) * (y i : ℝ), by
      have ht1 : 0 ≤ 1 - (t : ℝ) := unitInterval.one_sub_nonneg t
      have ht0 : 0 ≤ (t : ℝ) := unitInterval.nonneg t
      have hx0 : 0 ≤ (x i : ℝ) := unitInterval.nonneg (x i)
      have hy0 : 0 ≤ (y i : ℝ) := unitInterval.nonneg (y i)
      have hx1 : (x i : ℝ) ≤ 1 := unitInterval.le_one (x i)
      have hy1 : (y i : ℝ) ≤ 1 := unitInterval.le_one (y i)
      refine ⟨by positivity, ?_⟩
      calc (1 - (t : ℝ)) * (x i : ℝ) + (t : ℝ) * (y i : ℝ)
          ≤ (1 - (t : ℝ)) * 1 + (t : ℝ) * 1 := by gcongr
        _ = 1 := by ring⟩ :=
  rfl

/-- Real value of a coordinate of `hilbertCubeLerp`. -/
@[simp, grind =]
lemma coe_hilbertCubeLerp_apply (x y : HilbertCube) (t : unitInterval) (i : ℕ) :
    (hilbertCubeLerp x y t i : ℝ) = (1 - (t : ℝ)) * (x i : ℝ) + (t : ℝ) * (y i : ℝ) :=
  rfl

/-- Evaluating `hilbertCubeLerp` at `0` returns the left endpoint. -/
@[simp]
lemma hilbertCubeLerp_zero (x y : HilbertCube) : hilbertCubeLerp x y 0 = x := by
  funext i
  ext
  simp

/-- Evaluating `hilbertCubeLerp` at `1` returns the right endpoint. -/
@[simp]
lemma hilbertCubeLerp_one (x y : HilbertCube) : hilbertCubeLerp x y 1 = y := by
  funext i
  ext
  simp

/-- `hilbertCubeLerp x y` is continuous in its interval parameter. -/
@[continuity, fun_prop]
lemma continuous_hilbertCubeLerp (x y : HilbertCube) : Continuous (hilbertCubeLerp x y) :=
  continuous_pi fun _ ↦ Continuous.subtype_mk (by fun_prop) _

/-- Coordinatewise distance from `hilbertCubeLerp x y t` to `x` is bounded by `|y i - x i|`. -/
lemma abs_hilbertCubeLerp_sub_left (x y : HilbertCube) (t : unitInterval) (i : ℕ) :
    |(hilbertCubeLerp x y t i : ℝ) - (x i : ℝ)| ≤ |(y i : ℝ) - (x i : ℝ)| := by
  have hdiff : (hilbertCubeLerp x y t i : ℝ) - (x i : ℝ) = (t : ℝ) * ((y i : ℝ) - (x i : ℝ)) := by
    simp [coe_hilbertCubeLerp_apply]
    ring
  rw [hdiff, abs_mul, abs_of_nonneg (unitInterval.nonneg t)]
  exact mul_le_of_le_one_left (abs_nonneg _) (unitInterval.le_one t)

/-- Coordinatewise scaling of a `HilbertCube` point by a scalar in `unitInterval`. -/
@[expose]
def scaleCube (r : unitInterval) (z : HilbertCube) : HilbertCube :=
  fun i ↦ r * z i

/-- Definitional unfolding of `scaleCube`. -/
lemma scaleCube_def (r : unitInterval) (z : HilbertCube) : scaleCube r z = fun i ↦ r * z i :=
  rfl

/-- Real value of a coordinate of `scaleCube`. -/
@[simp, grind =]
lemma coe_scaleCube_apply (r : unitInterval) (z : HilbertCube) (i : ℕ) :
    (scaleCube r z i : ℝ) = (r : ℝ) * (z i : ℝ) :=
  rfl

/-- Scaling by `0` gives `hilbertCubeZero`. -/
@[simp]
lemma scaleCube_zero (z : HilbertCube) : scaleCube 0 z = hilbertCubeZero := by
  funext i
  ext
  simp

/-- Every coordinate of `scaleCube r z` is at most `(r : ℝ)`. -/
lemma scaleCube_le (r : unitInterval) (z : HilbertCube) (i : ℕ) :
    (scaleCube r z i : ℝ) ≤ (r : ℝ) := by
  rw [coe_scaleCube_apply]
  exact mul_le_of_le_one_right (unitInterval.nonneg r) (unitInterval.le_one (z i))

/-- Joint continuity of `scaleCube`. -/
@[continuity, fun_prop]
lemma continuous_scaleCube : Continuous (fun p : unitInterval × HilbertCube ↦ scaleCube p.1 p.2) :=
  continuous_pi fun i ↦ continuous_fst.mul ((continuous_apply i).comp continuous_snd)

/-- Scaling by a strictly positive scalar is injective on `HilbertCube`. -/
lemma scaleCube_inj {r : unitInterval} (hr : 0 < (r : ℝ)) {z₁ z₂ : HilbertCube}
    (h : scaleCube r z₁ = scaleCube r z₂) : z₁ = z₂ := by
  funext i
  ext
  have hi := congrArg (fun f : HilbertCube ↦ (f i : ℝ)) h
  simp only [coe_scaleCube_apply] at hi
  exact mul_left_cancel₀ hr.ne' hi

/-- Underlying Hilbert cube sequence of a point of `TopologicalSpace.PseudoArc`. -/
@[expose]
def pseudoArcVal (y : PseudoArc) : HilbertCube :=
  fun n ↦ y n

/-- Definitional unfolding of `pseudoArcVal`. -/
lemma pseudoArcVal_def (y : PseudoArc) : pseudoArcVal y = fun n ↦ y n :=
  rfl

/-- `pseudoArcVal` is continuous. -/
@[continuity, fun_prop]
lemma continuous_pseudoArcVal : Continuous pseudoArcVal :=
  continuous_pi continuous_pseudoArcProj

/-- `pseudoArcVal` is injective. -/
lemma pseudoArcVal_injective : Function.Injective pseudoArcVal := by
  intro x y h
  exact PseudoArc.ext fun n ↦ congrFun h n

end AmbientCoordinates

section PseudoArcParametrization

/-- Chosen left gluing point `p` in `TopologicalSpace.PseudoArc`. -/
@[expose]
noncomputable def pseudoArcLeftBase : PseudoArc :=
  exists_composant_ne_pseudoArc.choose

/-- Chosen right gluing point `q` in `TopologicalSpace.PseudoArc`. -/
@[expose]
noncomputable def pseudoArcRightBase : PseudoArc :=
  exists_composant_ne_pseudoArc.choose_spec.choose

/-- The composants of `pseudoArcLeftBase` and `pseudoArcRightBase` in `PseudoArc` are disjoint. -/
theorem pseudoArcBase_disjoint_composant :
    Disjoint (composant pseudoArcLeftBase) (composant pseudoArcRightBase) :=
  exists_composant_ne_pseudoArc.choose_spec.choose_spec.2

/-- The left and right gluing points of `PseudoArc` are distinct. -/
theorem pseudoArcLeftBase_ne_rightBase : pseudoArcLeftBase ≠ pseudoArcRightBase := by
  intro h
  have hmem : pseudoArcLeftBase ∈ composant pseudoArcRightBase := by
    rw [← h]
    exact mem_composant_self pseudoArcLeftBase
  exact Set.disjoint_left.mp pseudoArcBase_disjoint_composant
    (mem_composant_self pseudoArcLeftBase) hmem

private lemma arcParam_denom_pos (y : PseudoArc) :
    0 < dist y pseudoArcLeftBase + dist y pseudoArcRightBase := by
  have htri : dist pseudoArcLeftBase pseudoArcRightBase ≤
      dist y pseudoArcLeftBase + dist y pseudoArcRightBase := by
    simpa [dist_comm] using dist_triangle pseudoArcLeftBase y pseudoArcRightBase
  have hpos : 0 < dist pseudoArcLeftBase pseudoArcRightBase :=
    dist_pos.mpr pseudoArcLeftBase_ne_rightBase
  exact hpos.trans_le htri

/-- Continuous normalized parameter mapping `pseudoArcLeftBase` to `0` and `pseudoArcRightBase` to
`1`. -/
@[expose]
noncomputable def arcParam (y : PseudoArc) : unitInterval :=
  ⟨dist y pseudoArcLeftBase / (dist y pseudoArcLeftBase + dist y pseudoArcRightBase), by
    have hden : 0 < dist y pseudoArcLeftBase + dist y pseudoArcRightBase := arcParam_denom_pos y
    have hnum : 0 ≤ dist y pseudoArcLeftBase := dist_nonneg
    have hle : dist y pseudoArcLeftBase ≤ dist y pseudoArcLeftBase + dist y pseudoArcRightBase :=
      le_add_of_nonneg_right dist_nonneg
    exact ⟨div_nonneg hnum hden.le, (div_le_one hden).mpr hle⟩⟩

/-- Definitional unfolding of `arcParam`. -/
lemma arcParam_def (y : PseudoArc) :
    (arcParam y : ℝ) =
      dist y pseudoArcLeftBase / (dist y pseudoArcLeftBase + dist y pseudoArcRightBase) :=
  rfl

/-- `arcParam` is continuous. -/
@[continuity, fun_prop]
lemma continuous_arcParam : Continuous arcParam := by
  refine Continuous.subtype_mk ?_ _
  refine Continuous.div (continuous_id.dist continuous_const)
    ((continuous_id.dist continuous_const).add (continuous_id.dist continuous_const)) ?_
  intro y
  exact (arcParam_denom_pos y).ne'

/-- `arcParam` equals `0` if and only if `y = pseudoArcLeftBase`. -/
@[simp]
lemma arcParam_eq_zero_iff {y : PseudoArc} : arcParam y = 0 ↔ y = pseudoArcLeftBase := by
  constructor
  · intro h
    have hreal : (arcParam y : ℝ) = 0 := congrArg Subtype.val h
    rw [arcParam_def, div_eq_zero_iff] at hreal
    rcases hreal with hdist | hden
    · exact dist_eq_zero.mp hdist
    · exact False.elim ((arcParam_denom_pos y).ne' hden)
  · rintro rfl
    ext
    simp [arcParam_def, dist_self]

/-- `arcParam` equals `1` if and only if `y = pseudoArcRightBase`. -/
@[simp]
lemma arcParam_eq_one_iff {y : PseudoArc} : arcParam y = 1 ↔ y = pseudoArcRightBase := by
  constructor
  · intro h
    have hreal : (arcParam y : ℝ) = 1 := congrArg Subtype.val h
    rw [arcParam_def, div_eq_one_iff_eq (arcParam_denom_pos y).ne'] at hreal
    have hdist : dist y pseudoArcRightBase = 0 := by linarith
    exact dist_eq_zero.mp hdist
  · rintro rfl
    ext
    have hne : dist pseudoArcRightBase pseudoArcLeftBase ≠ 0 :=
      (dist_pos.mpr pseudoArcLeftBase_ne_rightBase.symm).ne'
    change (arcParam pseudoArcRightBase : ℝ) = 1
    rw [arcParam_def, dist_self, add_zero, div_self hne]

/-- Value of `arcParam` at `pseudoArcLeftBase`. -/
lemma arcParam_left : arcParam pseudoArcLeftBase = 0 :=
  arcParam_eq_zero_iff.mpr rfl

/-- Value of `arcParam` at `pseudoArcRightBase`. -/
lemma arcParam_right : arcParam pseudoArcRightBase = 1 :=
  arcParam_eq_one_iff.mpr rfl

/-- Auxiliary factor vanishing precisely at `pseudoArcLeftBase` and `pseudoArcRightBase`. -/
@[expose]
noncomputable def chainWeight (y : PseudoArc) : unitInterval :=
  min (arcParam y) ⟨1 - (arcParam y : ℝ),
    unitInterval.one_sub_nonneg _, sub_le_self 1 (unitInterval.nonneg _)⟩

/-- `chainWeight` is continuous. -/
@[continuity, fun_prop]
lemma continuous_chainWeight : Continuous chainWeight :=
  continuous_arcParam.min
    ((continuous_const.sub (continuous_subtype_val.comp continuous_arcParam)).subtype_mk _)

/-- Real value of `chainWeight`. -/
lemma coe_chainWeight (y : PseudoArc) :
    (chainWeight y : ℝ) = min (arcParam y : ℝ) (1 - (arcParam y : ℝ)) :=
  rfl

/-- `chainWeight` vanishes at `pseudoArcLeftBase`. -/
@[simp]
lemma chainWeight_left : chainWeight pseudoArcLeftBase = 0 := by
  ext
  simp [coe_chainWeight, arcParam_left]

/-- `chainWeight` vanishes at `pseudoArcRightBase`. -/
@[simp]
lemma chainWeight_right : chainWeight pseudoArcRightBase = 0 := by
  ext
  simp [coe_chainWeight, arcParam_right]

/-- `chainWeight y` is strictly positive whenever `y` is neither base point. -/
lemma chainWeight_pos_of_ne {y : PseudoArc} (hp : y ≠ pseudoArcLeftBase)
    (hq : y ≠ pseudoArcRightBase) : 0 < (chainWeight y : ℝ) := by
  rw [coe_chainWeight, lt_min_iff]
  have h0 : 0 < (arcParam y : ℝ) :=
    lt_of_le_of_ne (unitInterval.nonneg _) fun h ↦ hp (arcParam_eq_zero_iff.mp (Subtype.ext h.symm))
  have h1 : (arcParam y : ℝ) < 1 :=
    lt_of_le_of_ne (unitInterval.le_one _) fun h ↦ hq (arcParam_eq_one_iff.mp (Subtype.ext h))
  exact ⟨h0, sub_pos.mpr h1⟩

end PseudoArcParametrization

section RadialAngularCoordinates

/-- Decaying radial height `1 / (m + 1 + |t|)` in `unitInterval`. -/
@[expose]
noncomputable def radial (m : ℕ) (t : ℝ) : unitInterval :=
  ⟨1 / ((m : ℝ) + 1 + |t|), by
    have hden : 1 ≤ (m : ℝ) + 1 + |t| := by
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have ht : 0 ≤ |t| := abs_nonneg t
      linarith
    exact ⟨by positivity, div_le_one_of_le₀ hden (by positivity)⟩⟩

/-- Real coercion of `radial m t`. -/
lemma coe_radial (m : ℕ) (t : ℝ) : (radial m t : ℝ) = 1 / ((m : ℝ) + 1 + |t|) :=
  rfl

/-- Continuity of `radial m`. -/
@[continuity, fun_prop]
lemma continuous_radial (m : ℕ) : Continuous (radial m) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_const.div (continuous_const.add continuous_abs) fun t ↦ ?_
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have ht : 0 ≤ |t| := abs_nonneg t
  linarith

/-- `radial m t` is strictly positive for all `m` and `t`. -/
lemma radial_pos (m : ℕ) (t : ℝ) : 0 < (radial m t : ℝ) := by
  rw [coe_radial]
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have ht : 0 ≤ |t| := abs_nonneg t
  positivity

/-- Lower bound of the angular band reserved for chain index `m`. -/
@[expose]
noncomputable def angLow (m : ℕ) : ℝ :=
  1 / (2 * (m : ℝ) + 3)

/-- Upper bound of the angular band reserved for chain index `m`. -/
@[expose]
noncomputable def angHigh (m : ℕ) : ℝ :=
  1 / (2 * (m : ℝ) + 2)

/-- Strict band inequality `angLow m < angHigh m`. -/
lemma angLow_lt_angHigh (m : ℕ) : angLow m < angHigh m := by
  unfold angLow angHigh
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- Adjacent band separation: the band for `m₂` lies strictly below the band for `m₁` whenever
`m₁ < m₂`. -/
lemma angHigh_lt_angLow_of_lt {m₁ m₂ : ℕ} (h : m₁ < m₂) : angHigh m₂ < angLow m₁ := by
  unfold angHigh angLow
  have hm1 : (0 : ℝ) ≤ m₁ := Nat.cast_nonneg m₁
  have hm12 : (m₁ : ℝ) + 1 ≤ m₂ := by exact_mod_cast h
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- Strictly increasing angle parameter mapping `ℝ` onto `(angLow m, angHigh m)`. -/
@[expose]
noncomputable def ang (m : ℕ) (t : ℝ) : ℝ :=
  angLow m + (angHigh m - angLow m) * ((t / (1 + |t|) + 1) / 2)

private lemma sigmoid_pos (t : ℝ) : 0 < (t / (1 + |t|) + 1) / 2 := by
  have hden : 0 < 1 + |t| := by positivity
  have hlt : -1 < t / (1 + |t|) := by
    rw [lt_div_iff₀ hden]
    linarith [neg_abs_le t]
  linarith

private lemma sigmoid_lt_one (t : ℝ) : (t / (1 + |t|) + 1) / 2 < 1 := by
  have hden : 0 < 1 + |t| := by positivity
  have hlt : t / (1 + |t|) < 1 := by
    rw [div_lt_one hden]
    linarith [le_abs_self t]
  linarith

private lemma sigmoid_strictMono : StrictMono (fun t : ℝ ↦ (t / (1 + |t|) + 1) / 2) := by
  intro a b hab
  have ha : 0 < 1 + |a| := by positivity
  have hb : 0 < 1 + |b| := by positivity
  have hfrac : a / (1 + |a|) < b / (1 + |b|) := by
    rw [div_lt_div_iff₀ ha hb]
    rcases le_total a 0 with ha0 | ha0 <;> rcases le_total b 0 with hb0 | hb0
    · rw [abs_of_nonpos ha0, abs_of_nonpos hb0]
      nlinarith
    · rw [abs_of_nonpos ha0, abs_of_nonneg hb0]
      nlinarith
    · linarith
    · rw [abs_of_nonneg ha0, abs_of_nonneg hb0]
      nlinarith
  linarith

/-- `ang m` maps `ℝ` into the open interval `(angLow m, angHigh m)`. -/
lemma ang_mem_Ioo (m : ℕ) (t : ℝ) : ang m t ∈ Ioo (angLow m) (angHigh m) := by
  have hdiff : 0 < angHigh m - angLow m := sub_pos.mpr (angLow_lt_angHigh m)
  have hs0 : 0 < (t / (1 + |t|) + 1) / 2 := sigmoid_pos t
  have hs1 : (t / (1 + |t|) + 1) / 2 < 1 := sigmoid_lt_one t
  refine ⟨?_, ?_⟩
  · unfold ang
    nlinarith
  · unfold ang
    nlinarith

/-- `ang m` is strictly increasing on `ℝ`. -/
lemma ang_strictMono (m : ℕ) : StrictMono (ang m) := by
  intro a b hab
  have hdiff : 0 < angHigh m - angLow m := sub_pos.mpr (angLow_lt_angHigh m)
  unfold ang
  have hs := sigmoid_strictMono hab
  nlinarith

/-- Cross-band ordering: `ang m₂ t₂ < ang m₁ t₁` whenever `m₁ < m₂`. -/
lemma ang_lt_of_lt {m₁ m₂ : ℕ} (h : m₁ < m₂) (t₁ t₂ : ℝ) : ang m₂ t₂ < ang m₁ t₁ :=
  ((ang_mem_Ioo m₂ t₂).2.trans (angHigh_lt_angLow_of_lt h)).trans (ang_mem_Ioo m₁ t₁).1

/-- Equality of `ang` values uniquely determines both `m : ℕ` and `t : ℝ`. -/
lemma ang_eq_iff {m₁ m₂ : ℕ} {t₁ t₂ : ℝ} : ang m₁ t₁ = ang m₂ t₂ ↔ m₁ = m₂ ∧ t₁ = t₂ := by
  constructor
  · intro heq
    have hm : m₁ = m₂ := by
      rcases lt_trichotomy m₁ m₂ with h | rfl | h
      · exact False.elim ((ang_lt_of_lt h t₁ t₂).ne' heq)
      · rfl
      · exact False.elim ((ang_lt_of_lt h t₂ t₁).ne heq)
    subst hm
    exact ⟨rfl, (ang_strictMono m₁).injective heq⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Every `ang m t` lies strictly between `0` and `1`. -/
lemma ang_pos_and_lt_one (m : ℕ) (t : ℝ) : 0 < ang m t ∧ ang m t < 1 := by
  have hmem := ang_mem_Ioo m t
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hden1 : (0 : ℝ) < 2 * (m : ℝ) + 3 := by linarith
  have hlow : 0 < angLow m := by unfold angLow; positivity
  have hhigh : angHigh m < 1 := by
    unfold angHigh
    exact div_lt_one (by linarith) |>.mpr (by linarith)
  exact ⟨hlow.trans hmem.1, hmem.2.trans hhigh⟩

/-- Continuity of `ang m`. -/
@[continuity, fun_prop]
lemma continuous_ang (m : ℕ) : Continuous (ang m) := by
  unfold ang
  refine continuous_const.add (continuous_const.mul ?_)
  refine ((continuous_id.div (continuous_const.add continuous_abs) fun t ↦ ?_).add
    continuous_const).div_const 2
  have hden : 0 < 1 + |t| := add_pos_of_pos_of_nonneg one_pos (abs_nonneg t)
  exact hden.ne'

end RadialAngularCoordinates

section PieceEmbedding

/-- Product angular-radial coordinate `ang m t * radial m t` in `unitInterval`. -/
@[expose]
noncomputable def angRadial (m : ℕ) (t : ℝ) : unitInterval :=
  ⟨ang m t * (radial m t : ℝ), by
    have ha := ang_pos_and_lt_one m t
    have hr := radial_pos m t
    exact ⟨mul_nonneg ha.1.le hr.le,
      (mul_le_of_le_one_left hr.le ha.2.le).trans (unitInterval.le_one _)⟩⟩

/-- Real coercion of `angRadial m t`. -/
lemma coe_angRadial (m : ℕ) (t : ℝ) :
    (angRadial m t : ℝ) = ang m t * (radial m t : ℝ) :=
  rfl

/-- Continuity of `angRadial m`. -/
@[continuity, fun_prop]
lemma continuous_angRadial (m : ℕ) : Continuous (angRadial m) :=
  Continuous.subtype_mk
    ((continuous_ang m).mul (continuous_subtype_val.comp (continuous_radial m))) _

/-- Embedding of the `n`-th pseudo-arc piece (`n : ℤ`) in chain `m : ℕ` with endpoint sequence
`seq : ℤ → HilbertCube` into `Ambient`. -/
@[expose]
noncomputable def chainPieceEmbed (m : ℕ) (seq : ℤ → HilbertCube) (n : ℤ) (y : PseudoArc) :
    Ambient :=
  let t : ℝ := (n : ℝ) + (arcParam y : ℝ)
  (hilbertCubeLerp (seq n) (seq (n + 1)) (arcParam y), radial m t, angRadial m t,
    scaleCube (radial m t * chainWeight y) (pseudoArcVal y))

/-- Definitional unfolding of `chainPieceEmbed`. -/
lemma chainPieceEmbed_def (m : ℕ) (seq : ℤ → HilbertCube) (n : ℤ) (y : PseudoArc) :
    chainPieceEmbed m seq n y =
      let t : ℝ := (n : ℝ) + (arcParam y : ℝ)
      (hilbertCubeLerp (seq n) (seq (n + 1)) (arcParam y), radial m t, angRadial m t,
        scaleCube (radial m t * chainWeight y) (pseudoArcVal y)) :=
  rfl

/-- First coordinate of `chainPieceEmbed`. -/
@[simp]
lemma chainPieceEmbed_fst (m : ℕ) (seq : ℤ → HilbertCube) (n : ℤ) (y : PseudoArc) :
    (chainPieceEmbed m seq n y).1 = hilbertCubeLerp (seq n) (seq (n + 1)) (arcParam y) :=
  rfl

/-- Radial coordinate of `chainPieceEmbed`. -/
@[simp]
lemma chainPieceEmbed_r (m : ℕ) (seq : ℤ → HilbertCube) (n : ℤ) (y : PseudoArc) :
    (chainPieceEmbed m seq n y).2.1 = radial m ((n : ℝ) + (arcParam y : ℝ)) :=
  rfl

/-- Angular coordinate of `chainPieceEmbed`. -/
@[simp]
lemma chainPieceEmbed_w (m : ℕ) (seq : ℤ → HilbertCube) (n : ℤ) (y : PseudoArc) :
    (chainPieceEmbed m seq n y).2.2.1 = angRadial m ((n : ℝ) + (arcParam y : ℝ)) :=
  rfl

/-- Fourth-block coordinate of `chainPieceEmbed`. -/
@[simp]
lemma chainPieceEmbed_p (m : ℕ) (seq : ℤ → HilbertCube) (n : ℤ) (y : PseudoArc) :
    (chainPieceEmbed m seq n y).2.2.2 =
      scaleCube (radial m ((n : ℝ) + (arcParam y : ℝ)) * chainWeight y) (pseudoArcVal y) :=
  rfl

/-- Continuity of `chainPieceEmbed m seq n`. -/
@[continuity, fun_prop]
lemma continuous_chainPieceEmbed (m : ℕ) (seq : ℤ → HilbertCube) (n : ℤ) :
    Continuous (chainPieceEmbed m seq n) := by
  have ht : Continuous (fun y : PseudoArc ↦ (n : ℝ) + (arcParam y : ℝ)) :=
    continuous_const.add (continuous_subtype_val.comp continuous_arcParam)
  have hr : Continuous (fun y : PseudoArc ↦ radial m ((n : ℝ) + (arcParam y : ℝ))) :=
    (continuous_radial m).comp ht
  have hw : Continuous (fun y : PseudoArc ↦ angRadial m ((n : ℝ) + (arcParam y : ℝ))) :=
    (continuous_angRadial m).comp ht
  have h1 : Continuous (fun y : PseudoArc ↦ hilbertCubeLerp (seq n) (seq (n + 1)) (arcParam y)) :=
    (continuous_hilbertCubeLerp (seq n) (seq (n + 1))).comp continuous_arcParam
  have h4 : Continuous (fun y : PseudoArc ↦
      scaleCube (radial m ((n : ℝ) + (arcParam y : ℝ)) * chainWeight y) (pseudoArcVal y)) :=
    continuous_scaleCube.comp ((hr.mul continuous_chainWeight).prodMk continuous_pseudoArcVal)
  exact h1.prodMk (hr.prodMk (hw.prodMk h4))

/-- Gluing identity: the right endpoint of piece `n` agrees with the left endpoint of piece
`n + 1`. -/
lemma chainPieceEmbed_right_eq_succ_left (m : ℕ) (seq : ℤ → HilbertCube) (n : ℤ) :
    chainPieceEmbed m seq n pseudoArcRightBase =
      chainPieceEmbed m seq (n + 1) pseudoArcLeftBase := by
  have ht : (n : ℝ) + (arcParam pseudoArcRightBase : ℝ) =
      ((n + 1 : ℤ) : ℝ) + (arcParam pseudoArcLeftBase : ℝ) := by
    simp [arcParam_right, arcParam_left]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp [chainPieceEmbed, arcParam_right, arcParam_left]
  · simp only [chainPieceEmbed]
    rw [ht]
  · simp only [chainPieceEmbed]
    rw [ht]
  · simp [chainPieceEmbed]

/-- Angular coordinate is bounded above by the radial coordinate on `chainPieceEmbed`. -/
lemma chainPieceEmbed_w_le_r (m : ℕ) (seq : ℤ → HilbertCube) (n : ℤ) (y : PseudoArc) :
    ((chainPieceEmbed m seq n y).2.2.1 : ℝ) ≤ ((chainPieceEmbed m seq n y).2.1 : ℝ) := by
  change (angRadial m ((n : ℝ) + (arcParam y : ℝ)) : ℝ) ≤
    (radial m ((n : ℝ) + (arcParam y : ℝ)) : ℝ)
  rw [coe_angRadial]
  have ha := (ang_pos_and_lt_one m ((n : ℝ) + (arcParam y : ℝ))).2
  exact mul_le_of_le_one_left (radial_pos m _).le ha.le

/-- Every fourth-block coordinate is bounded above by the radial coordinate on `chainPieceEmbed`. -/
lemma chainPieceEmbed_p_le_r (m : ℕ) (seq : ℤ → HilbertCube) (n : ℤ) (y : PseudoArc) (i : ℕ) :
    ((chainPieceEmbed m seq n y).2.2.2 i : ℝ) ≤ ((chainPieceEmbed m seq n y).2.1 : ℝ) := by
  dsimp only [chainPieceEmbed]
  have hr : 0 ≤ (radial m ((n : ℝ) + (arcParam y : ℝ)) : ℝ) :=
    (radial_pos m _).le
  calc (scaleCube (radial m _ * chainWeight y) (pseudoArcVal y) i : ℝ)
      ≤ ((radial m ((n : ℝ) + (arcParam y : ℝ)) * chainWeight y : unitInterval) : ℝ) :=
        scaleCube_le _ _ _
    _ = (radial m _ : ℝ) * (chainWeight y : ℝ) := rfl
    _ ≤ (radial m _ : ℝ) * 1 := mul_le_mul_of_nonneg_left (unitInterval.le_one _) hr
    _ = (radial m _ : ℝ) := mul_one _

/-- The radial coordinate of `chainPieceEmbed` is strictly positive. -/
lemma chainPieceEmbed_r_pos (m : ℕ) (seq : ℤ → HilbertCube) (n : ℤ) (y : PseudoArc) :
    0 < ((chainPieceEmbed m seq n y).2.1 : ℝ) :=
  radial_pos m _

private lemma chainPieceEmbed_same_index_aux {m : ℕ} {seq₁ seq₂ : ℤ → HilbertCube}
    {n₁ n₂ : ℤ} {y₁ y₂ : PseudoArc}
    (h : chainPieceEmbed m seq₁ n₁ y₁ = chainPieceEmbed m seq₂ n₂ y₂)
    (ht : (n₁ : ℝ) + (arcParam y₁ : ℝ) = (n₂ : ℝ) + (arcParam y₂ : ℝ)) :
    (n₁ = n₂ ∧ y₁ = y₂) ∨
      (n₂ = n₁ + 1 ∧ y₁ = pseudoArcRightBase ∧ y₂ = pseudoArcLeftBase) ∨
      (n₁ = n₂ + 1 ∧ y₂ = pseudoArcRightBase ∧ y₁ = pseudoArcLeftBase) := by
  have hu₁0 : 0 ≤ (arcParam y₁ : ℝ) := unitInterval.nonneg _
  have hu₁1 : (arcParam y₁ : ℝ) ≤ 1 := unitInterval.le_one _
  have hu₂0 : 0 ≤ (arcParam y₂ : ℝ) := unitInterval.nonneg _
  have hu₂1 : (arcParam y₂ : ℝ) ≤ 1 := unitInterval.le_one _
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · have hn_le : (n₁ : ℝ) + 1 ≤ n₂ := by exact_mod_cast hlt
    have hn_eq : (n₁ : ℝ) + 1 = n₂ := by linarith
    have hn2 : n₂ = n₁ + 1 := by exact_mod_cast hn_eq.symm
    have hy1_val : (arcParam y₁ : ℝ) = 1 := by linarith
    have hy2_val : (arcParam y₂ : ℝ) = 0 := by linarith
    have hy1 : y₁ = pseudoArcRightBase := arcParam_eq_one_iff.mp (Subtype.ext hy1_val)
    have hy2 : y₂ = pseudoArcLeftBase := arcParam_eq_zero_iff.mp (Subtype.ext hy2_val)
    exact Or.inr (Or.inl ⟨hn2, hy1, hy2⟩)
  · left
    refine ⟨rfl, ?_⟩
    have hu_eq : (arcParam y₁ : ℝ) = (arcParam y₂ : ℝ) := by linarith
    by_cases h0 : (arcParam y₁ : ℝ) = 0
    · have hy1 : y₁ = pseudoArcLeftBase := arcParam_eq_zero_iff.mp (Subtype.ext h0)
      have hy2 : y₂ = pseudoArcLeftBase :=
        arcParam_eq_zero_iff.mp (Subtype.ext (hu_eq.symm.trans h0))
      exact hy1.trans hy2.symm
    · by_cases h1 : (arcParam y₁ : ℝ) = 1
      · have hy1 : y₁ = pseudoArcRightBase := arcParam_eq_one_iff.mp (Subtype.ext h1)
        have hy2 : y₂ = pseudoArcRightBase :=
          arcParam_eq_one_iff.mp (Subtype.ext (hu_eq.symm.trans h1))
        exact hy1.trans hy2.symm
      · have hne1p : y₁ ≠ pseudoArcLeftBase := fun hp ↦ h0 (by simp [hp, arcParam_left])
        have hne1q : y₁ ≠ pseudoArcRightBase := fun hq ↦ h1 (by simp [hq, arcParam_right])
        have hw_pos : 0 < ((radial m ((n₁ : ℝ) + (arcParam y₁ : ℝ)) * chainWeight y₁ :
            unitInterval) : ℝ) :=
          mul_pos (radial_pos m _) (chainWeight_pos_of_ne hne1p hne1q)
        have h4 : scaleCube (radial m ((n₁ : ℝ) + (arcParam y₁ : ℝ)) * chainWeight y₁)
            (pseudoArcVal y₁) =
            scaleCube (radial m ((n₁ : ℝ) + (arcParam y₂ : ℝ)) * chainWeight y₂)
              (pseudoArcVal y₂) := congrArg (fun p ↦ p.2.2.2) h
        have hc_eq : chainWeight y₁ = chainWeight y₂ := by
          ext
          simp only [coe_chainWeight, hu_eq]
        have hr_eq : radial m ((n₁ : ℝ) + (arcParam y₁ : ℝ)) * chainWeight y₁ =
            radial m ((n₁ : ℝ) + (arcParam y₂ : ℝ)) * chainWeight y₂ := by
          rw [hu_eq, hc_eq]
        rw [← hr_eq] at h4
        exact pseudoArcVal_injective (scaleCube_inj hw_pos h4)
  · have hn_le : (n₂ : ℝ) + 1 ≤ n₁ := by exact_mod_cast hgt
    have hn_eq : (n₂ : ℝ) + 1 = n₁ := by linarith
    have hn1 : n₁ = n₂ + 1 := by exact_mod_cast hn_eq.symm
    have hy2_val : (arcParam y₂ : ℝ) = 1 := by linarith
    have hy1_val : (arcParam y₁ : ℝ) = 0 := by linarith
    have hy2 : y₂ = pseudoArcRightBase := arcParam_eq_one_iff.mp (Subtype.ext hy2_val)
    have hy1 : y₁ = pseudoArcLeftBase := arcParam_eq_zero_iff.mp (Subtype.ext hy1_val)
    exact Or.inr (Or.inr ⟨hn1, hy2, hy1⟩)

/-- Collision classification for `chainPieceEmbed`: equal points must share `m` and either coincide
at the same piece index `(n, y)` or meet at a glued adjacent endpoint. -/
theorem chainPieceEmbed_eq_iff {m₁ m₂ : ℕ} {seq₁ seq₂ : ℤ → HilbertCube}
    {n₁ n₂ : ℤ} {y₁ y₂ : PseudoArc}
    (h : chainPieceEmbed m₁ seq₁ n₁ y₁ = chainPieceEmbed m₂ seq₂ n₂ y₂) :
    m₁ = m₂ ∧ ((n₁ = n₂ ∧ y₁ = y₂) ∨
      (n₂ = n₁ + 1 ∧ y₁ = pseudoArcRightBase ∧ y₂ = pseudoArcLeftBase) ∨
      (n₁ = n₂ + 1 ∧ y₂ = pseudoArcRightBase ∧ y₁ = pseudoArcLeftBase)) := by
  have hr : (radial m₁ ((n₁ : ℝ) + (arcParam y₁ : ℝ)) : ℝ) =
      (radial m₂ ((n₂ : ℝ) + (arcParam y₂ : ℝ)) : ℝ) :=
    congrArg (fun p : Ambient ↦ (p.2.1 : ℝ)) h
  have hw_raw : (angRadial m₁ ((n₁ : ℝ) + (arcParam y₁ : ℝ)) : ℝ) =
      (angRadial m₂ ((n₂ : ℝ) + (arcParam y₂ : ℝ)) : ℝ) :=
    congrArg (fun p : Ambient ↦ (p.2.2.1 : ℝ)) h
  rw [coe_angRadial, coe_angRadial, ← hr] at hw_raw
  have hang : ang m₁ ((n₁ : ℝ) + (arcParam y₁ : ℝ)) =
      ang m₂ ((n₂ : ℝ) + (arcParam y₂ : ℝ)) :=
    mul_right_cancel₀ (radial_pos m₁ _).ne' hw_raw
  obtain ⟨rfl, ht⟩ := ang_eq_iff.mp hang
  exact ⟨rfl, chainPieceEmbed_same_index_aux h ht⟩

/-- On a fixed piece `(m, n)`, `chainPieceEmbed m seq n` is injective. -/
lemma chainPieceEmbed_injective (m : ℕ) (seq : ℤ → HilbertCube) (n : ℤ) :
    Function.Injective (chainPieceEmbed m seq n) := by
  intro y₁ y₂ h
  obtain ⟨_, hcase⟩ := chainPieceEmbed_eq_iff h
  rcases hcase with ⟨_, hy⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩
  · exact hy
  · omega
  · omega

/-- On every piece `(m, n)`, `chainPieceEmbed m seq n` is a topological embedding. -/
theorem isEmbedding_chainPieceEmbed (m : ℕ) (seq : ℤ → HilbertCube) (n : ℤ) :
    IsEmbedding (chainPieceEmbed m seq n) :=
  (continuous_chainPieceEmbed m seq n).isClosedEmbedding
    (chainPieceEmbed_injective m seq n) |>.isEmbedding

end PieceEmbedding

section IsolationStrips

private def angularSector (a b : ℝ) : Set Ambient :=
  {z : Ambient |
    0 < (z.2.1 : ℝ) ∧ a * (z.2.1 : ℝ) < (z.2.2.1 : ℝ) ∧ (z.2.2.1 : ℝ) < b * (z.2.1 : ℝ)}

private lemma isOpen_angularSector (a b : ℝ) : IsOpen (angularSector a b) := by
  have h1 : IsOpen {z : Ambient | 0 < (z.2.1 : ℝ)} :=
    isOpen_lt continuous_const (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
  have h2 : IsOpen {z : Ambient | a * (z.2.1 : ℝ) < (z.2.2.1 : ℝ)} :=
    isOpen_lt (continuous_const.mul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))
      (continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))
  have h3 : IsOpen {z : Ambient | (z.2.2.1 : ℝ) < b * (z.2.1 : ℝ)} :=
    isOpen_lt
      (continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))
      (continuous_const.mul (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))
  exact h1.inter (h2.inter h3)

private lemma chainPieceEmbed_mem_angularSector_iff {m m' : ℕ} {seq : ℤ → HilbertCube}
    {n' : ℤ} {y : PseudoArc} {a b : ℝ} (ha : angLow m ≤ a) (hb : b ≤ angHigh m) :
    chainPieceEmbed m' seq n' y ∈ angularSector a b ↔
      m' = m ∧ a < ang m ((n' : ℝ) + (arcParam y : ℝ)) ∧
        ang m ((n' : ℝ) + (arcParam y : ℝ)) < b := by
  have hr : 0 < ((chainPieceEmbed m' seq n' y).2.1 : ℝ) := radial_pos m' _
  have hw : ((chainPieceEmbed m' seq n' y).2.2.1 : ℝ) =
      ang m' ((n' : ℝ) + (arcParam y : ℝ)) * ((chainPieceEmbed m' seq n' y).2.1 : ℝ) :=
    coe_angRadial m' _
  constructor
  · rintro ⟨_, hlo, hhi⟩
    rw [hw, mul_lt_mul_iff_left₀ hr] at hlo hhi
    have hm : m' = m := by
      rcases lt_trichotomy m' m with hlt | rfl | hgt
      · exact False.elim (lt_asymm
          ((angHigh_lt_angLow_of_lt hlt).trans (ang_mem_Ioo m' _).1) (hhi.trans_le hb))
      · rfl
      · exact False.elim (lt_asymm
          ((ang_mem_Ioo m' _).2.trans (angHigh_lt_angLow_of_lt hgt)) (ha.trans_lt hlo))
    subst hm
    exact ⟨rfl, hlo, hhi⟩
  · rintro ⟨rfl, hlo, hhi⟩
    refine ⟨hr, ?_, ?_⟩ <;> rw [hw, mul_lt_mul_iff_left₀ hr]
    · exact hlo
    · exact hhi

/-- Open angular sector isolating the `m`-th chain away from `Q` (`r > 0`, `angLow m < w / r <
angHigh m`). -/
@[expose]
noncomputable def openChainStrip (m : ℕ) : Set Ambient :=
  {z : Ambient | 0 < (z.2.1 : ℝ) ∧
    angLow m * (z.2.1 : ℝ) < (z.2.2.1 : ℝ) ∧ (z.2.2.1 : ℝ) < angHigh m * (z.2.1 : ℝ)}

/-- `openChainStrip m` is open in `Ambient`. -/
lemma isOpen_openChainStrip (m : ℕ) : IsOpen (openChainStrip m) :=
  isOpen_angularSector (angLow m) (angHigh m)

/-- Every point in `openChainStrip m` has strictly positive radial coordinate. -/
lemma r_pos_of_mem_openChainStrip {m : ℕ} {z : Ambient} (hz : z ∈ openChainStrip m) :
    0 < (z.2.1 : ℝ) :=
  hz.1

/-- Membership criterion for `chainPieceEmbed` inside `openChainStrip`. -/
lemma chainPieceEmbed_mem_openChainStrip_iff {m m' : ℕ} {seq : ℤ → HilbertCube}
    {n : ℤ} {y : PseudoArc} :
    chainPieceEmbed m' seq n y ∈ openChainStrip m ↔ m' = m := by
  change chainPieceEmbed m' seq n y ∈ angularSector (angLow m) (angHigh m) ↔ m' = m
  rw [chainPieceEmbed_mem_angularSector_iff le_rfl le_rfl]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (ang_mem_Ioo m _).1, (ang_mem_Ioo m _).2⟩⟩

/-- Open angular sector isolating the interior of the `n`-th piece of chain `m`. -/
@[expose]
noncomputable def openPieceStrip (m : ℕ) (n : ℤ) : Set Ambient :=
  {z : Ambient | 0 < (z.2.1 : ℝ) ∧
    ang m (n : ℝ) * (z.2.1 : ℝ) < (z.2.2.1 : ℝ) ∧
    (z.2.2.1 : ℝ) < ang m ((n : ℝ) + 1) * (z.2.1 : ℝ)}

/-- `openPieceStrip m n` is open in `Ambient`. -/
lemma isOpen_openPieceStrip (m : ℕ) (n : ℤ) : IsOpen (openPieceStrip m n) :=
  isOpen_angularSector (ang m (n : ℝ)) (ang m ((n : ℝ) + 1))

/-- Every point in `openPieceStrip m n` has strictly positive radial coordinate. -/
lemma r_pos_of_mem_openPieceStrip {m : ℕ} {n : ℤ} {z : Ambient} (hz : z ∈ openPieceStrip m n) :
    0 < (z.2.1 : ℝ) :=
  hz.1

/-- `chainPieceEmbed m' seq n' y` belongs to `openPieceStrip m n` if and only if `m' = m`,
`n' = n`, and `y ∉ {pseudoArcLeftBase, pseudoArcRightBase}`. -/
lemma chainPieceEmbed_mem_openPieceStrip_iff {m m' : ℕ} {seq : ℤ → HilbertCube}
    {n n' : ℤ} {y : PseudoArc} :
    chainPieceEmbed m' seq n' y ∈ openPieceStrip m n ↔
      m' = m ∧ n' = n ∧ y ≠ pseudoArcLeftBase ∧ y ≠ pseudoArcRightBase := by
  change chainPieceEmbed m' seq n' y ∈
      angularSector (ang m (n : ℝ)) (ang m ((n : ℝ) + 1)) ↔ _
  rw [chainPieceEmbed_mem_angularSector_iff
    (ang_mem_Ioo m _).1.le (ang_mem_Ioo m _).2.le]
  simp_rw [(ang_strictMono m).lt_iff_lt]
  have hu0 : 0 ≤ (arcParam y : ℝ) := unitInterval.nonneg _
  have hu1 : (arcParam y : ℝ) ≤ 1 := unitInterval.le_one _
  constructor
  · rintro ⟨rfl, hlo, hhi⟩
    have hn_ge : n ≤ n' := by
      by_contra hlt
      have hle : (n' : ℝ) + 1 ≤ n := by exact_mod_cast Int.lt_iff_add_one_le.mp (not_le.mp hlt)
      linarith
    have hn_le : n' ≤ n := by
      by_contra hlt
      have hge : (n : ℝ) + 1 ≤ n' := by exact_mod_cast Int.lt_iff_add_one_le.mp (not_le.mp hlt)
      linarith
    obtain rfl : n' = n := le_antisymm hn_le hn_ge
    refine ⟨rfl, rfl, fun hp ↦ ?_, fun hq ↦ ?_⟩
    · simp [hp, arcParam_left] at hlo
    · simp [hq, arcParam_right] at hhi
  · rintro ⟨rfl, rfl, hp, hq⟩
    have h0 : 0 < (arcParam y : ℝ) :=
      lt_of_le_of_ne hu0 fun h ↦ hp (arcParam_eq_zero_iff.mp (Subtype.ext h.symm))
    have h1 : (arcParam y : ℝ) < 1 :=
      lt_of_le_of_ne hu1 fun h ↦ hq (arcParam_eq_one_iff.mp (Subtype.ext h))
    exact ⟨rfl, by linarith, by linarith⟩

/-- Open left angular slice isolating indices `< N` within chain `m`. -/
@[expose]
noncomputable def openLeftRay (m : ℕ) (N : ℤ) : Set Ambient :=
  {z : Ambient | 0 < (z.2.1 : ℝ) ∧
    angLow m * (z.2.1 : ℝ) < (z.2.2.1 : ℝ) ∧
    (z.2.2.1 : ℝ) < ang m (N : ℝ) * (z.2.1 : ℝ)}

/-- `openLeftRay m N` is open in `Ambient`. -/
lemma isOpen_openLeftRay (m : ℕ) (N : ℤ) : IsOpen (openLeftRay m N) :=
  isOpen_angularSector (angLow m) (ang m (N : ℝ))

/-- Every point in `openLeftRay m N` has strictly positive radial coordinate. -/
lemma r_pos_of_mem_openLeftRay {m : ℕ} {N : ℤ} {z : Ambient} (hz : z ∈ openLeftRay m N) :
    0 < (z.2.1 : ℝ) :=
  hz.1

/-- Open bounded angular band isolating indices in `[M, N)` within chain `m`. -/
@[expose]
noncomputable def openBand (m : ℕ) (M N : ℤ) : Set Ambient :=
  {z : Ambient | 0 < (z.2.1 : ℝ) ∧
    ang m (M : ℝ) * (z.2.1 : ℝ) < (z.2.2.1 : ℝ) ∧
    (z.2.2.1 : ℝ) < ang m (N : ℝ) * (z.2.1 : ℝ)}

/-- `openBand m M N` is open in `Ambient`. -/
lemma isOpen_openBand (m : ℕ) (M N : ℤ) : IsOpen (openBand m M N) :=
  isOpen_angularSector (ang m (M : ℝ)) (ang m (N : ℝ))

/-- Every point in `openBand m M N` has strictly positive radial coordinate. -/
lemma r_pos_of_mem_openBand {m : ℕ} {M N : ℤ} {z : Ambient} (hz : z ∈ openBand m M N) :
    0 < (z.2.1 : ℝ) :=
  hz.1

/-- Membership criterion for `openLeftRay m N` on `chainPieceEmbed`. -/
lemma chainPieceEmbed_mem_openLeftRay_iff {m m' : ℕ} {seq : ℤ → HilbertCube}
    {N n' : ℤ} {y : PseudoArc} :
    chainPieceEmbed m' seq n' y ∈ openLeftRay m N ↔
      m' = m ∧ (n' : ℝ) + (arcParam y : ℝ) < (N : ℝ) := by
  change chainPieceEmbed m' seq n' y ∈ angularSector (angLow m) (ang m (N : ℝ)) ↔ _
  rw [chainPieceEmbed_mem_angularSector_iff le_rfl (ang_mem_Ioo m _).2.le,
    (ang_strictMono m).lt_iff_lt]
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, (ang_mem_Ioo m _).1, h.2⟩⟩

/-- Membership criterion for `openBand m M N` on `chainPieceEmbed`. -/
lemma chainPieceEmbed_mem_openBand_iff {m m' : ℕ} {seq : ℤ → HilbertCube}
    {M N n' : ℤ} {y : PseudoArc} :
    chainPieceEmbed m' seq n' y ∈ openBand m M N ↔
      m' = m ∧ (M : ℝ) < (n' : ℝ) + (arcParam y : ℝ) ∧
        (n' : ℝ) + (arcParam y : ℝ) < (N : ℝ) := by
  change chainPieceEmbed m' seq n' y ∈ angularSector (ang m (M : ℝ)) (ang m (N : ℝ)) ↔ _
  rw [chainPieceEmbed_mem_angularSector_iff (ang_mem_Ioo m _).1.le (ang_mem_Ioo m _).2.le,
    (ang_strictMono m).lt_iff_lt, (ang_strictMono m).lt_iff_lt]

end IsolationStrips

end Papers.arxiv_2212_07077
