module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Landysh N. Bakirova, Marina A. Shurygina,
   Vadim V. Shurygin,, "Symmetries of the Black-Scholes-Merton equation for European options",
   arXiv:2212.12476, https://arxiv.org/abs/2212.12476. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_12476.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Directional Calculus and Jet Helpers for Black-Scholes-Merton Reductions

Shared coordinate-directional derivative lemmas on `Fin 3 → ℝ`, product-composition jet
expansions, quadratic `(ln x, y)` potential differentiation formulas, and open-domain helpers
used across the Lie bracket commutator tables and invariant subalgebra reductions.

## Main declarations

- `HasSpatialDerivAt`, `HasSpatialDerivAt.spatialPartial_eq`, `indepPartial_of_hasSpatialDerivAt`,
  `hasSpatialDerivAt_const`, `hasSpatialDerivAt_coord_self`, `hasSpatialDerivAt_coord_ne`,
  `spatialPartial_eq_of_forall_mem`, `spatialPartials_mul_comp`.
- `bsmReciprocalPde_jet3Ext_mul_comp`: direct evaluation of `bsmReciprocalPde` on an invariant
  ansatz `A(x, y, t) * w(H(x, y, t))`.
- `quadLogY`, `quadLogY_contDiffAt`, `quadLogY_partials`, `spatialPartial_exp_mul_time`,
  `bsmPde_exp_mul_time_of_partials`, `actionBase_sub_graph`, `actionBase_sub_graph_congr_nhds`,
  `actionBase_Y2_exp_mul_time`, `actionBase_X4k_exp_mul_time`.

## Source correspondence

`main.tex` (`arXiv:2212.12476v1`, Section 2, lines 181–665):
- Calculational infrastructure for Lie brackets and similarity reductions in Subsections 2.1–2.3.

## Formalization Notes

None in this module.
-/

public section

open Filter Topology
open scoped ContDiff

namespace Papers.arxiv_2212_12476

open Manifold
open ScalarPdeVectorField (actionBase_eq_coord_sum)

/-! ### 1. Basic line-derivative and jet helpers -/

lemma indepPartial_fst (g : (Fin 3 → ℝ) → ℝ) (i : Fin 3) (z : Fin 3 → ℝ) (u : ℝ) :
    indepPartial i (fun q : (Fin 3 → ℝ) × ℝ ↦ g q.1) z u = spatialPartial i g z :=
  indepPartial_fst_only i g z u

lemma depPartial_fst (g : (Fin 3 → ℝ) → ℝ) (z : Fin 3 → ℝ) (u : ℝ) :
    depPartial (fun q : (Fin 3 → ℝ) × ℝ ↦ g q.1) z u = 0 :=
  depPartial_fst_only g z u

lemma hasDerivAt_coord_line (i : Fin 3) (z : Fin 3 → ℝ) (j : Fin 3) :
    HasDerivAt (fun τ : ℝ ↦ ((z + τ • Pi.single i (1 : ℝ)) : Fin 3 → ℝ) j)
      (if j = i then 1 else 0) 0 := by
  have hv : ((Pi.single i (1 : ℝ) : Fin 3 → ℝ) j) = if j = i then 1 else 0 := by
    simp [Pi.single_apply]
  rw [← hv]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((Pi.single i (1 : ℝ) : Fin 3 → ℝ) j)).const_add
    (z j)

lemma spatialPartial_of_hasDerivAt {i : Fin 3} {u : (Fin 3 → ℝ) → ℝ} {z : Fin 3 → ℝ}
    {d : ℝ} (h : HasDerivAt (fun τ : ℝ ↦ u (z + τ • Pi.single i (1 : ℝ))) d 0) :
    spatialPartial i u z = d :=
  (spatialPartial_def i u z).trans h.deriv

lemma indepPartial_of_hasDerivAt {i : Fin 3} {F : (Fin 3 → ℝ) × ℝ → ℝ}
    {z : Fin 3 → ℝ} {u d : ℝ}
    (h : HasDerivAt (fun τ : ℝ ↦ F (z + τ • Pi.single i (1 : ℝ), u)) d 0) :
    indepPartial i F z u = d :=
  (indepPartial_def i F z u).trans h.deriv

lemma depPartial_of_hasDerivAt {F : (Fin 3 → ℝ) × ℝ → ℝ} {z : Fin 3 → ℝ} {u d : ℝ}
    (h : HasDerivAt (fun τ : ℝ ↦ F (z, u + τ)) d 0) :
    depPartial F z u = d :=
  (depPartial_def F z u).trans h.deriv

lemma contDiffAt_coord (j : Fin 3) (z : Fin 3 → ℝ) :
    ContDiffAt ℝ ∞ (fun y : Fin 3 → ℝ ↦ y j) z :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).contDiff.contDiffAt

lemma diffAt_coord (j : Fin 3) (z : Fin 3 → ℝ) :
    DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ y j) z :=
  (contDiffAt_coord j z).differentiableAt (by simp)

lemma diffAt_indep_coord (j : Fin 3) (p : (Fin 3 → ℝ) × ℝ) :
    DifferentiableAt ℝ (fun q : (Fin 3 → ℝ) × ℝ ↦ q.1 j) p :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).comp
    (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ)).differentiableAt

lemma diffAt_dep_snd (p : (Fin 3 → ℝ) × ℝ) :
    DifferentiableAt ℝ (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2) p :=
  (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).differentiableAt

lemma eventually_pos_coord0 {z : Fin 3 → ℝ} (hz : 0 < z 0) :
    ∀ᶠ y : Fin 3 → ℝ in 𝓝 z, 0 < y 0 :=
  (diffAt_coord 0 z).continuousAt.eventually (lt_mem_nhds hz)

lemma jet3Ext_congr_nhds {u v : (Fin 3 → ℝ) → ℝ} {z : Fin 3 → ℝ} (h : u =ᶠ[𝓝 z] v) :
    jet3Ext u z = jet3Ext v z := by
  have hd1 : ∀ j : Fin 3, spatialPartial j u =ᶠ[𝓝 z] spatialPartial j v := fun j ↦
    (eventually_eventually_nhds.mpr h).mono fun y hy ↦ spatialPartial_congr_nhds j hy
  have hd2 : ∀ j k : Fin 3,
      spatialPartial j (spatialPartial k u) =ᶠ[𝓝 z] spatialPartial j (spatialPartial k v) :=
    fun j k ↦ (eventually_eventually_nhds.mpr (hd1 k)).mono fun y hy ↦
      spatialPartial_congr_nhds j hy
  simp only [jet3Ext_def, h.eq_of_nhds, Prod.mk.injEq, true_and]
  refine ⟨funext fun i ↦ (hd1 i).eq_of_nhds, funext fun i ↦ funext fun j ↦ (hd2 i j).eq_of_nhds,
    funext fun i ↦ funext fun j ↦ funext fun k ↦ spatialPartial_congr_nhds i (hd2 j k)⟩

lemma iff_zero_of_mul_eq_mul {a b c d : ℝ} (ha : a ≠ 0) (hc : c ≠ 0)
    (h : a * b = c * d) : b = 0 ↔ d = 0 :=
  ⟨fun hb ↦ (mul_eq_zero.mp (by rw [← h, hb, mul_zero])).resolve_left hc,
   fun hd ↦ (mul_eq_zero.mp (by rw [h, hd, mul_zero])).resolve_left ha⟩

/-- Open half-space quadrant `{z : Fin 3 → ℝ | 0 < z 0 ∧ m < z 1}`. -/
def posXgtYSet (m : ℝ) : Set (Fin 3 → ℝ) := {z | 0 < z 0 ∧ m < z 1}

lemma isOpen_posXgtYSet (m : ℝ) : IsOpen (posXgtYSet m) :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter
    (isOpen_lt continuous_const (continuous_apply 1))

/-- Open positive-time quadrant `{z : Fin 3 → ℝ | 0 < z 0 ∧ m < z 1 ∧ 0 < z 2}`. -/
def posXYTSet (m : ℝ) : Set (Fin 3 → ℝ) := {z | 0 < z 0 ∧ m < z 1 ∧ 0 < z 2}

lemma isOpen_posXYTSet (m : ℝ) : IsOpen (posXYTSet m) :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter
    ((isOpen_lt continuous_const (continuous_apply 1)).inter
      (isOpen_lt continuous_const (continuous_apply 2)))

/-! ### 2. Directional-derivative calculus on `Fin 3 → ℝ` -/

/-- Directional derivative along the `i`-th coordinate axis on `Fin 3 → ℝ`. -/
abbrev HasSpatialDerivAt (i : Fin 3) (u : (Fin 3 → ℝ) → ℝ) (u' : ℝ)
    (z : Fin 3 → ℝ) : Prop :=
  HasDerivAt (fun τ : ℝ ↦ u (z + τ • Pi.single i 1)) u' 0

lemma HasSpatialDerivAt.spatialPartial_eq {i : Fin 3} {u : (Fin 3 → ℝ) → ℝ} {u' : ℝ}
    {z : Fin 3 → ℝ} (h : HasSpatialDerivAt i u u' z) :
    spatialPartial i u z = u' :=
  (spatialPartial_def i u z).trans h.deriv

lemma indepPartial_of_hasSpatialDerivAt {i : Fin 3} {F : (Fin 3 → ℝ) × ℝ → ℝ}
    {F' : ℝ} {z : Fin 3 → ℝ} {u : ℝ}
    (h : HasSpatialDerivAt i (fun w : Fin 3 → ℝ ↦ F (w, u)) F' z) :
    indepPartial i F z u = F' :=
  (indepPartial_def i F z u).trans h.deriv

lemma HasSpatialDerivAt.congr_deriv {i : Fin 3} {u : (Fin 3 → ℝ) → ℝ} {u' v' : ℝ}
    {z : Fin 3 → ℝ} (hu : HasSpatialDerivAt i u u' z) (h : u' = v') :
    HasSpatialDerivAt i u v' z :=
  HasDerivAt.congr_deriv hu h

lemma hasSpatialDerivAt_const (i : Fin 3) (c : ℝ) (z : Fin 3 → ℝ) :
    HasSpatialDerivAt i (fun _ ↦ c) 0 z :=
  hasDerivAt_const 0 c

lemma hasSpatialDerivAt_coord_self (i : Fin 3) (z : Fin 3 → ℝ) :
    HasSpatialDerivAt i (fun w : Fin 3 → ℝ ↦ w i) 1 z := by
  have h : (fun τ : ℝ ↦ (z + τ • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)) i) =
      fun τ : ℝ ↦ z i + τ := by
    ext τ; simp
  rw [HasSpatialDerivAt, h]
  simpa using (hasDerivAt_id' (0 : ℝ)).const_add (z i)

lemma hasSpatialDerivAt_coord_ne {i : Fin 3} (j : Fin 3) (hij : j ≠ i) (z : Fin 3 → ℝ) :
    HasSpatialDerivAt i (fun w : Fin 3 → ℝ ↦ w j) 0 z := by
  have h : (fun τ : ℝ ↦ (z + τ • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)) j) =
      fun _ : ℝ ↦ z j := by
    ext τ; simp [hij]
  rw [HasSpatialDerivAt, h]
  exact hasDerivAt_const 0 (z j)

lemma HasSpatialDerivAt.add {i : Fin 3} {u v : (Fin 3 → ℝ) → ℝ} {u' v' : ℝ}
    {z : Fin 3 → ℝ} (hu : HasSpatialDerivAt i u u' z) (hv : HasSpatialDerivAt i v v' z) :
    HasSpatialDerivAt i (fun w ↦ u w + v w) (u' + v') z :=
  HasDerivAt.add hu hv

lemma HasSpatialDerivAt.sub {i : Fin 3} {u v : (Fin 3 → ℝ) → ℝ} {u' v' : ℝ}
    {z : Fin 3 → ℝ} (hu : HasSpatialDerivAt i u u' z) (hv : HasSpatialDerivAt i v v' z) :
    HasSpatialDerivAt i (fun w ↦ u w - v w) (u' - v') z :=
  HasDerivAt.sub hu hv

lemma HasSpatialDerivAt.mul {i : Fin 3} {u v : (Fin 3 → ℝ) → ℝ} {u' v' : ℝ}
    {z : Fin 3 → ℝ} (hu : HasSpatialDerivAt i u u' z) (hv : HasSpatialDerivAt i v v' z) :
    HasSpatialDerivAt i (fun w ↦ u w * v w) (u' * v z + u z * v') z :=
  (HasDerivAt.mul hu hv).congr_deriv (by simp)

lemma HasSpatialDerivAt.div {i : Fin 3} {u v : (Fin 3 → ℝ) → ℝ} {u' v' : ℝ}
    {z : Fin 3 → ℝ} (hu : HasSpatialDerivAt i u u' z) (hv : HasSpatialDerivAt i v v' z)
    (hvz : v z ≠ 0) :
    HasSpatialDerivAt i (fun w ↦ u w / v w) ((u' * v z - u z * v') / v z ^ 2) z := by
  have hv0 : v (z + (0 : ℝ) • Pi.single i 1) ≠ 0 := by simpa using hvz
  exact (HasDerivAt.div hu hv hv0).congr_deriv (by simp)

lemma HasSpatialDerivAt.const_mul {i : Fin 3} (c : ℝ) {u : (Fin 3 → ℝ) → ℝ} {u' : ℝ}
    {z : Fin 3 → ℝ} (hu : HasSpatialDerivAt i u u' z) :
    HasSpatialDerivAt i (fun w ↦ c * u w) (c * u') z :=
  HasDerivAt.const_mul c hu

lemma HasSpatialDerivAt.div_const {i : Fin 3} {u : (Fin 3 → ℝ) → ℝ} {u' : ℝ}
    {z : Fin 3 → ℝ} (hu : HasSpatialDerivAt i u u' z) (c : ℝ) :
    HasSpatialDerivAt i (fun w ↦ u w / c) (u' / c) z :=
  HasDerivAt.div_const hu c

lemma HasSpatialDerivAt.pow {i : Fin 3} {u : (Fin 3 → ℝ) → ℝ} {u' : ℝ}
    {z : Fin 3 → ℝ} (hu : HasSpatialDerivAt i u u' z) (n : ℕ) :
    HasSpatialDerivAt i (fun w ↦ u w ^ n) ((n : ℝ) * u z ^ (n - 1) * u') z :=
  (HasDerivAt.pow hu n).congr_deriv (by simp)

lemma HasSpatialDerivAt.comp_real {i : Fin 3} {f : ℝ → ℝ} {f' : ℝ}
    {u : (Fin 3 → ℝ) → ℝ} {u' : ℝ} {z : Fin 3 → ℝ}
    (hf : HasDerivAt f f' (u z)) (hu : HasSpatialDerivAt i u u' z) :
    HasSpatialDerivAt i (fun w ↦ f (u w)) (f' * u') z := by
  have hf0 : HasDerivAt f f' (u (z + (0 : ℝ) • Pi.single i 1)) := by simpa using hf
  exact HasDerivAt.comp 0 hf0 hu

lemma HasSpatialDerivAt.exp {i : Fin 3} {u : (Fin 3 → ℝ) → ℝ} {u' : ℝ}
    {z : Fin 3 → ℝ} (hu : HasSpatialDerivAt i u u' z) :
    HasSpatialDerivAt i (fun w ↦ Real.exp (u w)) (Real.exp (u z) * u') z :=
  hu.comp_real (Real.hasDerivAt_exp (u z))

lemma HasSpatialDerivAt.log {i : Fin 3} {u : (Fin 3 → ℝ) → ℝ} {u' : ℝ}
    {z : Fin 3 → ℝ} (hu : HasSpatialDerivAt i u u' z) (huz : u z ≠ 0) :
    HasSpatialDerivAt i (fun w ↦ Real.log (u w)) (u' / u z) z :=
  (hu.comp_real (Real.hasDerivAt_log huz)).congr_deriv (by ring)

lemma HasSpatialDerivAt.sqrt {i : Fin 3} {u : (Fin 3 → ℝ) → ℝ} {u' : ℝ}
    {z : Fin 3 → ℝ} (hu : HasSpatialDerivAt i u u' z) (huz : u z ≠ 0) :
    HasSpatialDerivAt i (fun w ↦ Real.sqrt (u w)) (u' / (2 * Real.sqrt (u z))) z :=
  (hu.comp_real (Real.hasDerivAt_sqrt huz)).congr_deriv (by ring)

lemma HasSpatialDerivAt.rpow_const {i : Fin 3} {u : (Fin 3 → ℝ) → ℝ} {u' : ℝ}
    {z : Fin 3 → ℝ} (hu : HasSpatialDerivAt i u u' z) (p : ℝ) (huz : 0 < u z) :
    HasSpatialDerivAt i (fun w ↦ u w ^ p) (p * u z ^ (p - 1) * u') z :=
  hu.comp_real (Real.hasDerivAt_rpow_const (Or.inl huz.ne'))

lemma HasSpatialDerivAt.deriv_comp {i : Fin 3} {w : ℝ → ℝ}
    {u : (Fin 3 → ℝ) → ℝ} {u' : ℝ} {z : Fin 3 → ℝ}
    (hw : DifferentiableAt ℝ w (u z)) (hu : HasSpatialDerivAt i u u' z) :
    HasSpatialDerivAt i (fun q ↦ w (u q)) (deriv w (u z) * u') z :=
  hu.comp_real hw.hasDerivAt

lemma hasSpatialDerivAt_of_eq {i : Fin 3} {u v : (Fin 3 → ℝ) → ℝ} {u' : ℝ}
    {z : Fin 3 → ℝ} (h : ∀ τ : ℝ, u (z + τ • Pi.single i 1) = v (z + τ • Pi.single i 1))
    (hv : HasSpatialDerivAt i v u' z) :
    HasSpatialDerivAt i u u' z := by
  have heq : (fun τ : ℝ ↦ u (z + τ • Pi.single i 1)) = fun τ : ℝ ↦ v (z + τ • Pi.single i 1) :=
    funext h
  rw [HasSpatialDerivAt, heq]
  exact hv

lemma hasSpatialDerivAt_const_of_indep {i : Fin 3} {u : (Fin 3 → ℝ) → ℝ} {z : Fin 3 → ℝ}
    (h : ∀ τ : ℝ, u (z + τ • Pi.single i 1) = u z) :
    HasSpatialDerivAt i u 0 z :=
  hasSpatialDerivAt_of_eq h (hasSpatialDerivAt_const i (u z) z)

lemma spatialPartial_eq_of_forall_mem {U : Set (Fin 3 → ℝ)} (hU : IsOpen U)
    {i j : Fin 3} {u u₁ : (Fin 3 → ℝ) → ℝ} {u₁₂ : ℝ} {z : Fin 3 → ℝ} (hz : z ∈ U)
    (hu₁ : ∀ q ∈ U, HasSpatialDerivAt i u (u₁ q) q)
    (hu₁₂ : HasSpatialDerivAt j u₁ u₁₂ z) :
    spatialPartial j (spatialPartial i u) z = u₁₂ := by
  have hev : spatialPartial i u =ᶠ[𝓝 z] u₁ :=
    Filter.Eventually.mono (IsOpen.mem_nhds hU hz) fun q hq ↦ (hu₁ q hq).spatialPartial_eq
  rw [spatialPartial_congr_nhds j hev]
  exact hu₁₂.spatialPartial_eq

/-! ### 3. Product-composition jet formulas for similarity ansätze -/

lemma spatialPartials_mul_comp {U : Set (Fin 3 → ℝ)} (hU : IsOpen U) {z : Fin 3 → ℝ}
    (hz : z ∈ U) {A H A0 A1 H0 H1 : (Fin 3 → ℝ) → ℝ}
    {A2 A00 A10 A11 H2 H00 H10 H11 : ℝ} {w : ℝ → ℝ}
    (hw1 : ∀ q ∈ U, DifferentiableAt ℝ w (H q)) (hw2 : DifferentiableAt ℝ (deriv w) (H z))
    (hA0 : ∀ q ∈ U, HasSpatialDerivAt 0 A (A0 q) q)
    (hA1 : ∀ q ∈ U, HasSpatialDerivAt 1 A (A1 q) q)
    (hA2 : HasSpatialDerivAt 2 A A2 z)
    (hA00 : HasSpatialDerivAt 0 A0 A00 z)
    (hA10 : HasSpatialDerivAt 0 A1 A10 z)
    (hA11 : HasSpatialDerivAt 1 A1 A11 z)
    (hH0 : ∀ q ∈ U, HasSpatialDerivAt 0 H (H0 q) q)
    (hH1 : ∀ q ∈ U, HasSpatialDerivAt 1 H (H1 q) q)
    (hH2 : HasSpatialDerivAt 2 H H2 z)
    (hH00 : HasSpatialDerivAt 0 H0 H00 z)
    (hH10 : HasSpatialDerivAt 0 H1 H10 z)
    (hH11 : HasSpatialDerivAt 1 H1 H11 z) :
    let u : (Fin 3 → ℝ) → ℝ := fun q ↦ A q * w (H q)
    spatialPartial 0 u z = A0 z * w (H z) + A z * deriv w (H z) * H0 z ∧
    spatialPartial 1 u z = A1 z * w (H z) + A z * deriv w (H z) * H1 z ∧
    spatialPartial 2 u z = A2 * w (H z) + A z * deriv w (H z) * H2 ∧
    spatialPartial 0 (spatialPartial 0 u) z =
      A00 * w (H z) + (2 * A0 z * H0 z + A z * H00) * deriv w (H z) +
        A z * H0 z ^ 2 * deriv (deriv w) (H z) ∧
    spatialPartial 0 (spatialPartial 1 u) z =
      A10 * w (H z) + (A1 z * H0 z + A0 z * H1 z + A z * H10) * deriv w (H z) +
        A z * H0 z * H1 z * deriv (deriv w) (H z) ∧
    spatialPartial 1 (spatialPartial 1 u) z =
      A11 * w (H z) + (2 * A1 z * H1 z + A z * H11) * deriv w (H z) +
        A z * H1 z ^ 2 * deriv (deriv w) (H z) := by
  intro u
  let u0 : (Fin 3 → ℝ) → ℝ := fun q ↦ A0 q * w (H q) + A q * deriv w (H q) * H0 q
  let u1 : (Fin 3 → ℝ) → ℝ := fun q ↦ A1 q * w (H q) + A q * deriv w (H q) * H1 q
  have du0 : ∀ q ∈ U, HasSpatialDerivAt 0 u (u0 q) q := fun q hq ↦
    ((hA0 q hq).mul ((hH0 q hq).deriv_comp (hw1 q hq))).congr_deriv (by dsimp only [u0]; ring)
  have du1 : ∀ q ∈ U, HasSpatialDerivAt 1 u (u1 q) q := fun q hq ↦
    ((hA1 q hq).mul ((hH1 q hq).deriv_comp (hw1 q hq))).congr_deriv (by dsimp only [u1]; ring)
  have du2 : HasSpatialDerivAt 2 u (A2 * w (H z) + A z * deriv w (H z) * H2) z :=
    (hA2.mul (hH2.deriv_comp (hw1 z hz))).congr_deriv (by ring)
  have du00 : HasSpatialDerivAt 0 u0
      (A00 * w (H z) + (2 * A0 z * H0 z + A z * H00) * deriv w (H z) +
        A z * H0 z ^ 2 * deriv (deriv w) (H z)) z :=
    ((hA00.mul ((hH0 z hz).deriv_comp (hw1 z hz))).add
      (((hA0 z hz).mul ((hH0 z hz).deriv_comp hw2)).mul hH00)).congr_deriv (by ring)
  have du10 : HasSpatialDerivAt 0 u1
      (A10 * w (H z) + (A1 z * H0 z + A0 z * H1 z + A z * H10) * deriv w (H z) +
        A z * H0 z * H1 z * deriv (deriv w) (H z)) z :=
    ((hA10.mul ((hH0 z hz).deriv_comp (hw1 z hz))).add
      (((hA0 z hz).mul ((hH0 z hz).deriv_comp hw2)).mul hH10)).congr_deriv (by ring)
  have du11 : HasSpatialDerivAt 1 u1
      (A11 * w (H z) + (2 * A1 z * H1 z + A z * H11) * deriv w (H z) +
        A z * H1 z ^ 2 * deriv (deriv w) (H z)) z :=
    ((hA11.mul ((hH1 z hz).deriv_comp (hw1 z hz))).add
      (((hA1 z hz).mul ((hH1 z hz).deriv_comp hw2)).mul hH11)).congr_deriv (by ring)
  exact ⟨(du0 z hz).spatialPartial_eq, (du1 z hz).spatialPartial_eq, du2.spatialPartial_eq,
    spatialPartial_eq_of_forall_mem hU hz du0 du00,
    spatialPartial_eq_of_forall_mem hU hz du1 du10,
    spatialPartial_eq_of_forall_mem hU hz du1 du11⟩

/-- Direct evaluation of `bsmReciprocalPde` on a product-composition ansatz
`u(q) = A(q) * w(H(q))` from the directional partial derivatives of `A` and `H`. -/
lemma bsmReciprocalPde_jet3Ext_mul_comp (r ρ m beta k g : ℝ)
    {U : Set (Fin 3 → ℝ)} (hU : IsOpen U) {z : Fin 3 → ℝ} (hz : z ∈ U)
    {A H A0 A1 H0 H1 : (Fin 3 → ℝ) → ℝ}
    {A2 A00 A10 A11 H2 H00 H10 H11 : ℝ} {w : ℝ → ℝ}
    (hw1 : ∀ q ∈ U, DifferentiableAt ℝ w (H q)) (hw2 : DifferentiableAt ℝ (deriv w) (H z))
    (hA0 : ∀ q ∈ U, HasSpatialDerivAt 0 A (A0 q) q)
    (hA1 : ∀ q ∈ U, HasSpatialDerivAt 1 A (A1 q) q)
    (hA2 : HasSpatialDerivAt 2 A A2 z)
    (hA00 : HasSpatialDerivAt 0 A0 A00 z)
    (hA10 : HasSpatialDerivAt 0 A1 A10 z)
    (hA11 : HasSpatialDerivAt 1 A1 A11 z)
    (hH0 : ∀ q ∈ U, HasSpatialDerivAt 0 H (H0 q) q)
    (hH1 : ∀ q ∈ U, HasSpatialDerivAt 1 H (H1 q) q)
    (hH2 : HasSpatialDerivAt 2 H H2 z)
    (hH00 : HasSpatialDerivAt 0 H0 H00 z)
    (hH10 : HasSpatialDerivAt 0 H1 H10 z)
    (hH11 : HasSpatialDerivAt 1 H1 H11 z) :
    let u0 := A0 z * w (H z) + A z * deriv w (H z) * H0 z
    let u1 := A1 z * w (H z) + A z * deriv w (H z) * H1 z
    let u2 := A2 * w (H z) + A z * deriv w (H z) * H2
    let u00 := A00 * w (H z) + (2 * A0 z * H0 z + A z * H00) * deriv w (H z) +
      A z * H0 z ^ 2 * deriv (deriv w) (H z)
    let u10 := A10 * w (H z) + (A1 z * H0 z + A0 z * H1 z + A z * H10) * deriv w (H z) +
      A z * H0 z * H1 z * deriv (deriv w) (H z)
    let u11 := A11 * w (H z) + (2 * A1 z * H1 z + A z * H11) * deriv w (H z) +
      A z * H1 z ^ 2 * deriv (deriv w) (H z)
    bsmReciprocalPde r ρ m beta k g (jet3Ext (fun q ↦ A q * w (H q)) z) =
      (1 / 2 : ℝ) * (k / (z 1 - m)) ^ 2 * (z 0) ^ 2 * u00 +
        ρ * beta * z 0 * (k / (z 1 - m)) * u10 +
        (1 / 2 : ℝ) * beta ^ 2 * u11 +
        r * z 0 * u0 +
        (1 / 2 : ℝ) * g * (m - z 1) * u1 -
        r * (A z * w (H z)) +
        u2 := by
  obtain ⟨h0, h1, h2, h00, h10, h11⟩ := spatialPartials_mul_comp hU hz hw1 hw2
    hA0 hA1 hA2 hA00 hA10 hA11 hH0 hH1 hH2 hH00 hH10 hH11
  simp only [bsmReciprocalPde_def, jet3Ext_def, h0, h1, h2, h00, h10, h11]

/-! ### 4. Graph invariance and quadratic `(ln x, y)` potential helpers -/

lemma actionBase_sub_graph {Y : ScalarPdeVectorField 3} {Φ : (Fin 3 → ℝ) → ℝ}
    {z : Fin 3 → ℝ} (hΦ : DifferentiableAt ℝ Φ z) :
    Y.actionBase (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - Φ q.1) z (Φ z) =
      Y.eta z (Φ z) -
        (Y.xi z (Φ z) 0 * spatialPartial 0 Φ z +
          Y.xi z (Φ z) 1 * spatialPartial 1 Φ z +
          Y.xi z (Φ z) 2 * spatialPartial 2 Φ z) := by
  have hΦ' : DifferentiableAt ℝ (fun q : (Fin 3 → ℝ) × ℝ ↦ Φ q.1) (z, Φ z) :=
    hΦ.comp (z, Φ z) (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ).differentiableAt
  have hF : DifferentiableAt ℝ (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - Φ q.1) (z, Φ z) :=
    (diffAt_dep_snd (z, Φ z)).sub hΦ'
  rw [actionBase_eq_coord_sum Y hF, Fin.sum_univ_three]
  have h0 : indepPartial 0 (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - Φ q.1) z (Φ z) =
      -spatialPartial 0 Φ z := by
    rw [indepPartial_sub 0 (diffAt_dep_snd _) hΦ', indepPartial_snd_id, indepPartial_fst]; simp
  have h1 : indepPartial 1 (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - Φ q.1) z (Φ z) =
      -spatialPartial 1 Φ z := by
    rw [indepPartial_sub 1 (diffAt_dep_snd _) hΦ', indepPartial_snd_id, indepPartial_fst]; simp
  have h2 : indepPartial 2 (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - Φ q.1) z (Φ z) =
      -spatialPartial 2 Φ z := by
    rw [indepPartial_sub 2 (diffAt_dep_snd _) hΦ', indepPartial_snd_id, indepPartial_fst]; simp
  have hd : depPartial (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - Φ q.1) z (Φ z) = 1 := by
    rw [depPartial_sub (diffAt_dep_snd _) hΦ', depPartial_snd_id, depPartial_fst]; simp
  rw [h0, h1, h2, hd]; ring

lemma actionBase_sub_graph_congr_nhds {Y : ScalarPdeVectorField 3}
    {Φ Ψ : (Fin 3 → ℝ) → ℝ} {z : Fin 3 → ℝ} (h : Φ =ᶠ[𝓝 z] Ψ)
    (hΨ : DifferentiableAt ℝ Ψ z) :
    Y.actionBase (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - Φ q.1) z (Φ z) =
      Y.actionBase (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - Ψ q.1) z (Ψ z) := by
  have hΦ : DifferentiableAt ℝ Φ z := hΨ.congr_of_eventuallyEq h
  rw [actionBase_sub_graph hΦ, actionBase_sub_graph hΨ, h.eq_of_nhds,
    spatialPartial_congr_nhds 0 h, spatialPartial_congr_nhds 1 h, spatialPartial_congr_nhds 2 h]

lemma spatialPartial_exp_mul_time {P : (Fin 3 → ℝ) → ℝ} {w : ℝ → ℝ} {z : Fin 3 → ℝ}
    (hP : ContDiffAt ℝ 2 P z) (hw : DifferentiableAt ℝ w (z 2)) :
    let u : (Fin 3 → ℝ) → ℝ := fun y ↦ Real.exp (P y) * w (y 2)
    spatialPartial 0 u z = Real.exp (P z) * spatialPartial 0 P z * w (z 2) ∧
      spatialPartial 0 (spatialPartial 0 u) z =
        Real.exp (P z) * (spatialPartial 0 (spatialPartial 0 P) z +
          (spatialPartial 0 P z) ^ 2) * w (z 2) ∧
      spatialPartial 1 u z = Real.exp (P z) * spatialPartial 1 P z * w (z 2) ∧
      spatialPartial 0 (spatialPartial 1 u) z =
        Real.exp (P z) * (spatialPartial 0 (spatialPartial 1 P) z +
          spatialPartial 0 P z * spatialPartial 1 P z) * w (z 2) ∧
      spatialPartial 1 (spatialPartial 1 u) z =
        Real.exp (P z) * (spatialPartial 1 (spatialPartial 1 P) z +
          (spatialPartial 1 P z) ^ 2) * w (z 2) ∧
      spatialPartial 2 u z =
        Real.exp (P z) * (spatialPartial 2 P z * w (z 2) + deriv w (z 2)) := by
  intro u
  have hP1 : DifferentiableAt ℝ P z := hP.differentiableAt (by norm_num)
  have hP0 : DifferentiableAt ℝ (spatialPartial 0 P) z :=
    (contDiffAt_spatialPartial (n := 1) 0 hP).differentiableAt (by norm_num)
  have hP1' : DifferentiableAt ℝ (spatialPartial 1 P) z :=
    (contDiffAt_spatialPartial (n := 1) 1 hP).differentiableAt (by norm_num)
  have hevP : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ P y :=
    (hP.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hasDerivP : ∀ {f : (Fin 3 → ℝ) → ℝ} (i : Fin 3) {y : Fin 3 → ℝ},
      DifferentiableAt ℝ f y → HasSpatialDerivAt i f (spatialPartial i f y) y := by
    intro f i y hfy
    rw [spatialPartial_eq_fderiv i hfy]
    exact hfy.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_spatialLine i y) (by simp)
  have hw_indep0 : ∀ {y : Fin 3 → ℝ}, HasSpatialDerivAt 0 (fun v ↦ w (v 2)) 0 y := fun {y} ↦
    hasSpatialDerivAt_const_of_indep fun τ ↦ by simp
  have hw_indep1 : ∀ {y : Fin 3 → ℝ}, HasSpatialDerivAt 1 (fun v ↦ w (v 2)) 0 y := fun {y} ↦
    hasSpatialDerivAt_const_of_indep fun τ ↦ by simp
  have hu0_nhds : spatialPartial 0 u =ᶠ[𝓝 z]
      fun y ↦ Real.exp (P y) * spatialPartial 0 P y * w (y 2) := by
    refine hevP.mono fun y hy ↦ ?_
    exact (((hasDerivP 0 hy).exp.mul hw_indep0).congr_deriv (by ring)).spatialPartial_eq
  have hu1_nhds : spatialPartial 1 u =ᶠ[𝓝 z]
      fun y ↦ Real.exp (P y) * spatialPartial 1 P y * w (y 2) := by
    refine hevP.mono fun y hy ↦ ?_
    exact (((hasDerivP 1 hy).exp.mul hw_indep1).congr_deriv (by ring)).spatialPartial_eq
  refine ⟨hu0_nhds.eq_of_nhds, ?_, hu1_nhds.eq_of_nhds, ?_, ?_, ?_⟩
  · rw [spatialPartial_congr_nhds 0 hu0_nhds]
    exact ((((hasDerivP 0 hP1).exp.mul (hasDerivP 0 hP0)).mul hw_indep0).congr_deriv
      (by ring)).spatialPartial_eq
  · rw [spatialPartial_congr_nhds 0 hu1_nhds]
    exact ((((hasDerivP 0 hP1).exp.mul (hasDerivP 0 hP1')).mul hw_indep0).congr_deriv
      (by ring)).spatialPartial_eq
  · rw [spatialPartial_congr_nhds 1 hu1_nhds]
    exact ((((hasDerivP 1 hP1).exp.mul (hasDerivP 1 hP1')).mul hw_indep1).congr_deriv
      (by ring)).spatialPartial_eq
  · have hw2 : HasSpatialDerivAt 2 (fun y : Fin 3 → ℝ ↦ w (y 2)) (deriv w (z 2)) z := by
      simpa only [mul_one] using (hasSpatialDerivAt_coord_self 2 z).deriv_comp hw
    exact (((hasDerivP 2 hP1).exp.mul hw2).congr_deriv (by ring)).spatialPartial_eq

lemma bsmPde_exp_mul_time_of_partials (r ρ m mu alpha beta f₀ : ℝ)
    {P : (Fin 3 → ℝ) → ℝ} {w : ℝ → ℝ} {z : Fin 3 → ℝ}
    (hP : ContDiffAt ℝ 2 P z) (hw : DifferentiableAt ℝ w (z 2))
    {px pxx py pxy pyy pt : ℝ}
    (h0 : spatialPartial 0 P z = px) (h00 : spatialPartial 0 (spatialPartial 0 P) z = pxx)
    (h1 : spatialPartial 1 P z = py) (h01 : spatialPartial 0 (spatialPartial 1 P) z = pxy)
    (h11 : spatialPartial 1 (spatialPartial 1 P) z = pyy) (h2 : spatialPartial 2 P z = pt) :
    bsmPde r ρ m mu alpha beta (fun _ ↦ f₀)
        (jet3Ext (fun y ↦ Real.exp (P y) * w (y 2)) z) =
      Real.exp (P z) * (deriv w (z 2) +
        ((1 / 2 : ℝ) * f₀ ^ 2 * (z 0) ^ 2 * (pxx + px ^ 2) +
          ρ * beta * z 0 * f₀ * (pxy + px * py) +
          (1 / 2 : ℝ) * beta ^ 2 * (pyy + py ^ 2) +
          r * z 0 * px +
          (alpha * (m - z 1) - beta * ρ * (mu - r) / f₀) * py -
          r + pt) * w (z 2)) := by
  obtain ⟨u0, u00, u1, u01, u11, u2⟩ := spatialPartial_exp_mul_time hP hw
  simp only [bsmPde_def, jet3Ext_def, u0, u00, u1, u01, u11, u2, h0, h00, h1, h01, h11, h2]
  ring

lemma actionBase_Y2_exp_mul_time {P : (Fin 3 → ℝ) → ℝ} {w : ℝ → ℝ} {z : Fin 3 → ℝ}
    (k₂ : ℝ) (hx : 0 < z 0) (hP : ContDiffAt ℝ 2 P z) (hw : DifferentiableAt ℝ w (z 2))
    (hP0 : spatialPartial 0 P z = k₂ * (z 0)⁻¹) :
    (bsmX2 + k₂ • bsmX3).actionBase
      (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - Real.exp (P q.1) * w (q.1 2)) z
      (Real.exp (P z) * w (z 2)) = 0 := by
  obtain ⟨h0, _, _, _, _, _⟩ := spatialPartial_exp_mul_time hP hw
  have hΨ : DifferentiableAt ℝ (fun y ↦ Real.exp (P y) * w (y 2)) z :=
    ((hP.differentiableAt (by norm_num)).exp).mul (hw.comp z (diffAt_coord 2 z))
  rw [actionBase_sub_graph hΨ]
  simp [h0, hP0]; field_simp [hx.ne']; ring

lemma actionBase_X4k_exp_mul_time {P : (Fin 3 → ℝ) → ℝ} {w : ℝ → ℝ} {z : Fin 3 → ℝ}
    (alpha k : ℝ) (hP : ContDiffAt ℝ 2 P z) (hw : DifferentiableAt ℝ w (z 2))
    (hP1 : spatialPartial 1 P z = k * Real.exp (alpha * z 2)) :
    (bsmConstX4 alpha + k • bsmX3).actionBase
      (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - Real.exp (P q.1) * w (q.1 2)) z
      (Real.exp (P z) * w (z 2)) = 0 := by
  obtain ⟨_, _, h1, _, _, _⟩ := spatialPartial_exp_mul_time hP hw
  have hΨ : DifferentiableAt ℝ (fun y ↦ Real.exp (P y) * w (y 2)) z :=
    ((hP.differentiableAt (by norm_num)).exp).mul (hw.comp z (diffAt_coord 2 z))
  rw [actionBase_sub_graph hΨ]
  simp only [bsmConstX4_eta, bsmX3_eta, ScalarPdeVectorField.add_eta, ScalarPdeVectorField.smul_eta,
    bsmConstX4_xi, bsmX3_xi, ScalarPdeVectorField.add_xi, ScalarPdeVectorField.smul_xi,
    Pi.add_apply, Pi.zero_apply, smul_zero, add_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    h1, hP1, zero_mul, zero_add]
  have hexp : Real.exp (-alpha * z 2) * Real.exp (alpha * z 2) = 1 := by
    rw [← Real.exp_add]; simp
  calc k * (Real.exp (P z) * w (z 2)) -
        Real.exp (-alpha * z 2) * (Real.exp (P z) * (k * Real.exp (alpha * z 2)) * w (z 2))
      = k * (Real.exp (P z) * w (z 2)) -
          (Real.exp (-alpha * z 2) * Real.exp (alpha * z 2)) *
            (k * (Real.exp (P z) * w (z 2))) := by
        ring
    _ = 0 := by rw [hexp]; ring

/-- Quadratic polynomial in `(ln x, y)` with `t`-dependent coefficients. -/
noncomputable def quadLogY (a b c d e : ℝ → ℝ) (z : Fin 3 → ℝ) : ℝ :=
  a (z 2) * (Real.log (z 0)) ^ 2 + b (z 2) * Real.log (z 0) * z 1 +
    c (z 2) * (z 1) ^ 2 + d (z 2) * Real.log (z 0) + e (z 2) * z 1

lemma quadLogY_contDiffAt {a b c d e : ℝ → ℝ} {z : Fin 3 → ℝ} (hx : 0 < z 0)
    (ha : ContDiffAt ℝ 2 a (z 2)) (hb : ContDiffAt ℝ 2 b (z 2)) (hc : ContDiffAt ℝ 2 c (z 2))
    (hd : ContDiffAt ℝ 2 d (z 2)) (he : ContDiffAt ℝ 2 e (z 2)) :
    ContDiffAt ℝ 2 (quadLogY a b c d e) z := by
  have hle : (2 : ℕ∞ω) ≤ ∞ := by norm_num
  have hlog : ContDiffAt ℝ 2 (fun y : Fin 3 → ℝ ↦ Real.log (y 0)) z :=
    ((contDiffAt_coord 0 z).of_le hle).log hx.ne'
  have hy1 := (contDiffAt_coord 1 z).of_le hle
  have hy2 := (contDiffAt_coord 2 z).of_le hle
  exact (((((ha.comp z hy2).mul (hlog.pow 2)).add (((hb.comp z hy2).mul hlog).mul hy1)).add
    ((hc.comp z hy2).mul (hy1.pow 2))).add ((hd.comp z hy2).mul hlog)).add
    ((he.comp z hy2).mul hy1)

lemma quadLogY_partials {a b c d e : ℝ → ℝ} {z : Fin 3 → ℝ} (hx : 0 < z 0)
    {a' b' c' d' e' : ℝ}
    (ha : HasDerivAt a a' (z 2)) (hb : HasDerivAt b b' (z 2)) (hc : HasDerivAt c c' (z 2))
    (hd : HasDerivAt d d' (z 2)) (he : HasDerivAt e e' (z 2)) :
    let P := quadLogY a b c d e
    spatialPartial 0 P z =
        (2 * a (z 2) * Real.log (z 0) + b (z 2) * z 1 + d (z 2)) * (z 0)⁻¹ ∧
      spatialPartial 0 (spatialPartial 0 P) z =
        (2 * a (z 2) - (2 * a (z 2) * Real.log (z 0) + b (z 2) * z 1 + d (z 2))) *
          ((z 0) ^ 2)⁻¹ ∧
      spatialPartial 1 P z = b (z 2) * Real.log (z 0) + 2 * c (z 2) * z 1 + e (z 2) ∧
      spatialPartial 0 (spatialPartial 1 P) z = b (z 2) * (z 0)⁻¹ ∧
      spatialPartial 1 (spatialPartial 1 P) z = 2 * c (z 2) ∧
      spatialPartial 2 P z = a' * (Real.log (z 0)) ^ 2 + b' * Real.log (z 0) * z 1 +
        c' * (z 1) ^ 2 + d' * Real.log (z 0) + e' * z 1 := by
  intro P
  have hlog0 : ∀ {y : Fin 3 → ℝ}, 0 < y 0 →
      HasSpatialDerivAt 0 (fun q ↦ Real.log (q 0)) (1 / y 0) y := fun {y} hy ↦
    (hasSpatialDerivAt_coord_self 0 y).log hy.ne'
  have hindep : ∀ {i : Fin 3} (hi : i ≠ 2) (f : ℝ → ℝ) {y : Fin 3 → ℝ},
      HasSpatialDerivAt i (fun q ↦ f (q 2)) 0 y := fun {i} hi f {y} ↦
    hasSpatialDerivAt_const_of_indep fun τ ↦ by simp [Ne.symm hi]
  have hu0_nhds : spatialPartial 0 P =ᶠ[𝓝 z] fun y ↦
      (2 * a (y 2) * Real.log (y 0) + b (y 2) * y 1 + d (y 2)) * (y 0)⁻¹ := by
    refine (eventually_pos_coord0 hx).mono fun y hy ↦ ?_
    have hl := hlog0 hy
    have h1 := (((((hindep (by decide) a).mul (hl.pow 2)).add
      (((hindep (by decide) b).mul hl).mul (hasSpatialDerivAt_coord_ne 1 (by decide) y))).add
      ((hindep (by decide) c).mul ((hasSpatialDerivAt_coord_ne 1 (by decide) y).pow 2))).add
      ((hindep (by decide) d).mul hl)).add
      ((hindep (by decide) e).mul (hasSpatialDerivAt_coord_ne 1 (by decide) y))
    rw [show P = fun q ↦ a (q 2) * (Real.log (q 0)) ^ 2 + b (q 2) * Real.log (q 0) * q 1 +
      c (q 2) * (q 1) ^ 2 + d (q 2) * Real.log (q 0) + e (q 2) * q 1 from rfl,
      h1.spatialPartial_eq]
    ring
  have h00 : spatialPartial 0 (spatialPartial 0 P) z =
      (2 * a (z 2) - (2 * a (z 2) * Real.log (z 0) + b (z 2) * z 1 + d (z 2))) *
        ((z 0) ^ 2)⁻¹ := by
    rw [spatialPartial_congr_nhds 0 hu0_nhds]
    have hl := hlog0 hx
    have hnum := (((((hindep (by decide) a).const_mul 2).mul hl).add
      ((hindep (by decide) b).mul (hasSpatialDerivAt_coord_ne 1 (by decide) z))).add
      (hindep (by decide) d))
    have hinv : HasSpatialDerivAt 0 (fun q ↦ (q 0)⁻¹) (-(z 0 ^ 2)⁻¹ * 1) z :=
      (hasSpatialDerivAt_coord_self 0 z).comp_real (hasDerivAt_inv hx.ne')
    have hfull := (hnum.congr_deriv (by
      simp) : HasSpatialDerivAt 0
        (fun q ↦ 2 * a (q 2) * Real.log (q 0) + b (q 2) * q 1 + d (q 2))
        (2 * a (z 2) * (1 / z 0)) z).mul hinv
    have hfull' : HasSpatialDerivAt 0
        (fun q ↦ (2 * a (q 2) * Real.log (q 0) + b (q 2) * q 1 + d (q 2)) * (q 0)⁻¹)
        ((2 * a (z 2) - (2 * a (z 2) * Real.log (z 0) + b (z 2) * z 1 + d (z 2))) *
          ((z 0) ^ 2)⁻¹) z := by
      refine hfull.congr_deriv ?_
      field_simp [hx.ne']; ring
    exact hfull'.spatialPartial_eq
  have hu1_nhds : spatialPartial 1 P =ᶠ[𝓝 z] fun y ↦
      b (y 2) * Real.log (y 0) + 2 * c (y 2) * y 1 + e (y 2) := by
    refine Eventually.of_forall fun y ↦ ?_
    have hl1 := hasSpatialDerivAt_coord_self 1 y
    have hlog1 : HasSpatialDerivAt 1 (fun q ↦ Real.log (q 0)) 0 y :=
      hasSpatialDerivAt_const_of_indep fun τ ↦ by simp
    have h1 := (((((hindep (by decide) a).mul (hlog1.pow 2)).add
      (((hindep (by decide) b).mul hlog1).mul hl1)).add
      ((hindep (by decide) c).mul (hl1.pow 2))).add
      ((hindep (by decide) d).mul hlog1)).add
      ((hindep (by decide) e).mul hl1)
    rw [show P = fun q ↦ a (q 2) * (Real.log (q 0)) ^ 2 + b (q 2) * Real.log (q 0) * q 1 +
      c (q 2) * (q 1) ^ 2 + d (q 2) * Real.log (q 0) + e (q 2) * q 1 from rfl,
      h1.spatialPartial_eq]
    ring
  have h01 : spatialPartial 0 (spatialPartial 1 P) z = b (z 2) * (z 0)⁻¹ := by
    rw [spatialPartial_congr_nhds 0 hu1_nhds]
    have h1 := (((hindep (by decide) b).mul (hlog0 hx)).add
      (((hindep (by decide) c).const_mul 2).mul
        (hasSpatialDerivAt_coord_ne 1 (by decide) z))).add (hindep (by decide) e)
    rw [h1.spatialPartial_eq]; ring
  have h11 : spatialPartial 1 (spatialPartial 1 P) z = 2 * c (z 2) := by
    rw [spatialPartial_congr_nhds 1 hu1_nhds]
    have hlog1 : HasSpatialDerivAt 1 (fun q ↦ Real.log (q 0)) 0 z :=
      hasSpatialDerivAt_const_of_indep fun τ ↦ by simp
    have h1 := (((hindep (by decide) b).mul hlog1).add
      (((hindep (by decide) c).const_mul 2).mul (hasSpatialDerivAt_coord_self 1 z))).add
      (hindep (by decide) e)
    rw [h1.spatialPartial_eq]; ring
  have h2 : spatialPartial 2 P z = a' * (Real.log (z 0)) ^ 2 + b' * Real.log (z 0) * z 1 +
      c' * (z 1) ^ 2 + d' * Real.log (z 0) + e' * z 1 := by
    have ht := hasSpatialDerivAt_coord_self 2 z
    have hx2 : HasSpatialDerivAt 2 (fun q ↦ Real.log (q 0)) 0 z :=
      hasSpatialDerivAt_const_of_indep fun τ ↦ by simp
    have hy2 := hasSpatialDerivAt_coord_ne (i := 2) 1 (by decide) z
    have h1 := (((((ht.comp_real ha).mul (hx2.pow 2)).add
      (((ht.comp_real hb).mul hx2).mul hy2)).add
      ((ht.comp_real hc).mul (hy2.pow 2))).add
      ((ht.comp_real hd).mul hx2)).add
      ((ht.comp_real he).mul hy2)
    rw [show P = fun q ↦ a (q 2) * (Real.log (q 0)) ^ 2 + b (q 2) * Real.log (q 0) * q 1 +
      c (q 2) * (q 1) ^ 2 + d (q 2) * Real.log (q 0) + e (q 2) * q 1 from rfl,
      h1.spatialPartial_eq]
    ring
  exact ⟨hu0_nhds.eq_of_nhds, h00, hu1_nhds.eq_of_nhds, h01, h11, h2⟩

end Papers.arxiv_2212_12476
