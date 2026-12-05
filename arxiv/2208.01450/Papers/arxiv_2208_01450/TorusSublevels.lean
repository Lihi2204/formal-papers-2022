module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saugata Basu, Negin Karisani, Laxmi Parida,
   "Sequents, barcodes, and homology", arXiv:2208.01450, https://arxiv.org/abs/2208.01450.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.Equiv
public import TauCeti.AlgebraicTopology.Singular.Torus.Basic
public import PaperLib.AlgebraicTopology.PersistentHomology.SublevelStability

import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.Empty
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic
import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Reduced
import TauCeti.AlgebraicTopology.Singular.Reduced
import TauCeti.AlgebraicTopology.Singular.Sphere

/-!
# Height-Filtered Embedded 2-Torus Sublevel Topology and Homology

This module formalizes the height-filtered 2-dimensional torus sublevel spaces and their rational
singular homology across all five height regimes of `arXiv:2208.01450v1` under standard Lean
axioms on the genuine 2-torus embedded vertically in $\mathbb{R}^3$.

## Main declarations

- `Circle1`, `torusEmbeddingR3`, `isClosedEmbedding_torusEmbeddingR3`, `torusHeight`,
  `torusT0`, `torusT2`, `torusT4`, `torusT5`, `TorusSublevel`, `torusHeightPersistence`
- `isEmpty_torusSublevel_of_lt_torusT0`, `contractibleSpace_torusSublevel`,
  `torusSublevelHomotopyEquivCircle`, `TorusWedge`, `torusSublevelHomotopyEquivWedge`,
  `torusSublevelHomeomorphTorus`, `pathConnectedSpace_torusSublevel`,
  `instFiniteDimensionalTorusHeightPersistence`

## Source correspondence

- Example A.1 (`main.tex` lines 1678–1732), Figure 7(a).
-/

@[expose] public section

open CategoryTheory Limits AlgebraicTopology Metric Set
open scoped unitInterval

namespace Papers.arxiv_2208_01450

/-! ### 1. Embedded 2-torus in $\mathbb{R}^3$, height function, and persistence module -/

/-- The unit circle $S^1 = \{u \in \mathbb{R}^2 \mid \|u\| = 1\}$. -/
abbrev Circle1 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- The north pole $(0, 1) \in S^1$. -/
noncomputable def northPole : Circle1 := ⟨!₂[(0 : ℝ), 1], by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]; simp [Fin.sum_univ_two]⟩

/-- The south pole $(0, -1) \in S^1$. -/
noncomputable def southPole : Circle1 := ⟨!₂[(0 : ℝ), -1], by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]; simp [Fin.sum_univ_two]⟩
@[simp] theorem northPole_coord_zero : (northPole : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
@[simp] theorem northPole_coord_one : (northPole : EuclideanSpace ℝ (Fin 2)) 1 = 1 := rfl
@[simp] theorem southPole_coord_zero : (southPole : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
@[simp] theorem southPole_coord_one : (southPole : EuclideanSpace ℝ (Fin 2)) 1 = -1 := rfl
theorem southPole_ne_northPole : southPole ≠ northPole := fun h ↦ by
  have h1 := congrArg (fun u : Circle1 ↦ (u : EuclideanSpace ℝ (Fin 2)) 1) h; norm_num at h1
theorem circle1_coord_sq_add (u : Circle1) : (u.1 0) ^ 2 + (u.1 1) ^ 2 = 1 := by
  have h := mem_sphere_zero_iff_norm.mp u.2
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h; simpa [Fin.sum_univ_two] using h
private theorem circle1_ext {u v : Circle1} (h0 : u.1 0 = v.1 0) (h1 : u.1 1 = v.1 1) : u = v := by
  apply Subtype.ext; ext i; fin_cases i
  · exact h0
  · exact h1
theorem neg_one_le_coord_one (u : Circle1) : -1 ≤ u.1 1 := by
  nlinarith [circle1_coord_sq_add u, sq_nonneg (u.1 0)]
theorem coord_one_le_one (u : Circle1) : u.1 1 ≤ 1 := by
  nlinarith [circle1_coord_sq_add u, sq_nonneg (u.1 0)]
@[scoped simp] theorem coord_one_eq_one_iff (u : Circle1) : u.1 1 = 1 ↔ u = northPole :=
  ⟨fun h1 ↦ circle1_ext (by rw [northPole_coord_zero]; nlinarith [circle1_coord_sq_add u]) h1,
   fun h ↦ h ▸ rfl⟩
@[scoped simp] theorem coord_one_eq_neg_one_iff (u : Circle1) : u.1 1 = -1 ↔ u = southPole :=
  ⟨fun h1 ↦ circle1_ext (by rw [southPole_coord_zero]; nlinarith [circle1_coord_sq_add u]) h1,
   fun h ↦ h ▸ rfl⟩
theorem coord_one_lt_one_iff_ne_northPole (u : Circle1) : u.1 1 < 1 ↔ u ≠ northPole := by
  rw [ne_eq, ← coord_one_eq_one_iff u]
  exact ⟨ne_of_lt, fun hne ↦ lt_of_le_of_ne (coord_one_le_one u) hne⟩

/-- Homeomorphism between `Circle1` and the `TopCat.{0}` unit circle `TopCat.sphere 1`. -/
noncomputable def circleHomeomorphTopCatSphere : Circle1 ≃ₜ TopCat.sphere.{0} 1 :=
  Homeomorph.ulift.symm
/-- Homeomorphism between `Circle1 × Circle1` and `Fin 2 → TopCat.sphere 1`. -/
noncomputable def torusHomeomorphPiSphere : Circle1 × Circle1 ≃ₜ (Fin 2 → TopCat.sphere.{0} 1) :=
  (circleHomeomorphTopCatSphere.prodCongr circleHomeomorphTopCatSphere).trans
    Homeomorph.finTwoArrow.symm

/-- Explicit vertical embedding of $S^1 \times S^1$ into $\mathbb{R}^3$ with major radius $2$ and
minor radius $1$, given by $((2 + u_1) v_0,\; u_0,\; (2 + u_1) v_1)$. -/
noncomputable def torusEmbeddingR3 (p : Circle1 × Circle1) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(2 + p.1.1 1) * p.2.1 0, p.1.1 0, (2 + p.1.1 1) * p.2.1 1]
@[simp] theorem torusEmbeddingR3_coord_zero (p : Circle1 × Circle1) :
    torusEmbeddingR3 p 0 = (2 + p.1.1 1) * p.2.1 0 := rfl
@[simp] theorem torusEmbeddingR3_coord_one (p : Circle1 × Circle1) :
    torusEmbeddingR3 p 1 = p.1.1 0 := rfl
@[simp] theorem torusEmbeddingR3_coord_two (p : Circle1 × Circle1) :
    torusEmbeddingR3 p 2 = (2 + p.1.1 1) * p.2.1 1 := rfl
theorem continuous_torusEmbeddingR3 : Continuous torusEmbeddingR3 := by
  have hc (f : Circle1 × Circle1 → Circle1) (hf : Continuous f) (j : Fin 2) :=
    (PiLp.continuous_apply 2 _ j).comp (continuous_subtype_val.comp hf)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact (continuous_const.add (hc Prod.fst continuous_fst 1)).mul (hc Prod.snd continuous_snd 0)
  · exact hc Prod.fst continuous_fst 0
  · exact (continuous_const.add (hc Prod.fst continuous_fst 1)).mul (hc Prod.snd continuous_snd 1)
theorem injective_torusEmbeddingR3 : Function.Injective torusEmbeddingR3 := by
  intro p q hpq
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) hpq
  have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) hpq
  have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) hpq
  simp only [torusEmbeddingR3_coord_zero, torusEmbeddingR3_coord_one,
    torusEmbeddingR3_coord_two] at h0 h1 h2
  have hrp : 0 < 2 + p.1.1 1 := by linarith [neg_one_le_coord_one p.1]
  have hrq : 0 < 2 + q.1.1 1 := by linarith [neg_one_le_coord_one q.1]
  have hrad_sq : (2 + p.1.1 1) ^ 2 = (2 + q.1.1 1) ^ 2 := by
    nlinarith [circle1_coord_sq_add p.2, circle1_coord_sq_add q.2,
      show ((2 + p.1.1 1) * p.2.1 0) ^ 2 + ((2 + p.1.1 1) * p.2.1 1) ^ 2 =
        ((2 + q.1.1 1) * q.2.1 0) ^ 2 + ((2 + q.1.1 1) * q.2.1 1) ^ 2 by rw [h0, h2]]
  have hu1 : p.1.1 1 = q.1.1 1 := by nlinarith
  exact Prod.ext (circle1_ext h1 hu1)
    (circle1_ext (mul_left_cancel₀ hrq.ne' (hu1 ▸ h0)) (mul_left_cancel₀ hrq.ne' (hu1 ▸ h2)))
theorem isClosedEmbedding_torusEmbeddingR3 : Topology.IsClosedEmbedding torusEmbeddingR3 :=
  continuous_torusEmbeddingR3.isClosedEmbedding injective_torusEmbeddingR3

/-- The vertical height function $h(u, v) = (2 + u_1) v_1$ on the embedded 2-torus. -/
def torusHeight (p : Circle1 × Circle1) : ℝ := (2 + p.1.1 1) * p.2.1 1
theorem torusHeight_def (p : Circle1 × Circle1) : torusHeight p = (2 + p.1.1 1) * p.2.1 1 := rfl
theorem torusHeight_eq_embedding_coord_two (p : Circle1 × Circle1) :
    torusHeight p = torusEmbeddingR3 p 2 := rfl
theorem continuous_torusHeight : Continuous torusHeight :=
  (PiLp.continuous_apply 2 _ 2).comp continuous_torusEmbeddingR3
/-- First critical value $t_0 = -3$ (global minimum) of `torusHeight`. -/
def torusT0 : ℝ := -3
/-- Second critical value $t_2 = -1$ (lower saddle) of `torusHeight`. -/
def torusT2 : ℝ := -1
/-- Third critical value $t_4 = 1$ (upper saddle) of `torusHeight`. -/
def torusT4 : ℝ := 1
/-- Fourth critical value $t_5 = 3$ (global maximum) of `torusHeight`. -/
def torusT5 : ℝ := 3
theorem torusT0_lt_torusT2 : torusT0 < torusT2 := by norm_num [torusT0, torusT2]
theorem torusT2_lt_torusT4 : torusT2 < torusT4 := by norm_num [torusT2, torusT4]
theorem torusT4_lt_torusT5 : torusT4 < torusT5 := by norm_num [torusT4, torusT5]
/-- Global minimum point $(\mathrm{northPole}, \mathrm{southPole})$ of `torusHeight`. -/
noncomputable def torusMinPoint : Circle1 × Circle1 := (northPole, southPole)
/-- Global maximum point $(\mathrm{northPole}, \mathrm{northPole})$ of `torusHeight`. -/
noncomputable def torusMaxPoint : Circle1 × Circle1 := (northPole, northPole)
@[simp] theorem torusHeight_torusMinPoint : torusHeight torusMinPoint = torusT0 := by
  norm_num [torusHeight, torusMinPoint, torusT0]
@[simp] theorem torusHeight_southPole_southPole :
    torusHeight (southPole, southPole) = torusT2 := by norm_num [torusHeight, torusT2]
@[simp] theorem torusHeight_southPole_northPole :
    torusHeight (southPole, northPole) = torusT4 := by norm_num [torusHeight, torusT4]
@[simp] theorem torusHeight_torusMaxPoint : torusHeight torusMaxPoint = torusT5 := by
  norm_num [torusHeight, torusMaxPoint, torusT5]
theorem torusT0_le_torusHeight (p : Circle1 × Circle1) : torusT0 ≤ torusHeight p := by
  rw [torusHeight_def, torusT0]
  nlinarith [coord_one_le_one p.1, neg_one_le_coord_one p.1, neg_one_le_coord_one p.2]
theorem torusHeight_le_torusT5 (p : Circle1 × Circle1) : torusHeight p ≤ torusT5 := by
  rw [torusHeight_def, torusT5]
  nlinarith [coord_one_le_one p.1, neg_one_le_coord_one p.1, coord_one_le_one p.2]

/-- The sublevel set $S_{\le t} = \{p \in S^1 \times S^1 \mid \mathrm{torusHeight}(p) \le t\}$. -/
abbrev TorusSublevel (t : ℝ) : Set (Circle1 × Circle1) :=
  {p : Circle1 × Circle1 | torusHeight p ≤ t}
/-- Rational singular homology functor $\mathrm{H}_p(-; \mathbb{Q})$ on `TopCat.{0}`. -/
noncomputable abbrev singularHomologyQ (p : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℚ :=
  (singularHomologyFunctor (ModuleCat.{0} ℚ) p).obj (ModuleCat.of ℚ ℚ)
/-- Sublevel-set filtration functor `ℝ ⥤ TopCat.{0}` of `torusHeight`. -/
def torusSublevelFunctor : ℝ ⥤ TopCat.{0} where
  obj t := TopCat.of (TorusSublevel t)
  map h := (TauCeti.sublevelPair torusHeight (leOfHom h)).map
  map_id _ := by ext _; rfl
  map_comp _ _ := by ext _; rfl

/-- Degree-`p` singular homology persistence module over $\mathbb{Q}$ of the height-filtered
2-torus, sending $t \in \mathbb{R}$ to $\mathrm{H}_p(S_{\le t}; \mathbb{Q})$. -/
noncomputable def torusHeightPersistence (p : ℕ) : ℝ ⥤ ModuleCat.{0} ℚ :=
  torusSublevelFunctor ⋙ singularHomologyQ p
theorem torusHeightPersistence_def (p : ℕ) :
    torusHeightPersistence p = torusSublevelFunctor ⋙ singularHomologyQ p := rfl
@[simp, grind =] theorem torusHeightPersistence_obj (p : ℕ) (t : ℝ) :
    (torusHeightPersistence p).obj t =
      (singularHomologyQ p).obj (TopCat.of (TorusSublevel t)) := rfl
@[simp] theorem torusHeightPersistence_map (p : ℕ) {s t : ℝ} (h : s ⟶ t) :
    (torusHeightPersistence p).map h = (singularHomologyQ p).map
        ((TauCeti.sublevelPair torusHeight (leOfHom h)).map) := rfl
/-- Explicit action of `torusHeightPersistence p` on `homOfLE hst` via sublevel inclusion. -/
theorem torusHeightPersistence_map_eq (p : ℕ) {s t : ℝ} (hst : s ≤ t) :
    (torusHeightPersistence p).map (homOfLE hst) = (singularHomologyQ p).map
        (TopCat.ofHom (ContinuousMap.inclusion (TauCeti.sublevel_mono torusHeight hst))) := rfl

/-! ### 2. Empty regime ($t < -3$) and stereographic regimes ($-3 \le t < 1$) -/

theorem isEmpty_torusSublevel_of_lt_torusT0 {t : ℝ} (ht : t < torusT0) :
    IsEmpty (TorusSublevel t) :=
  ⟨fun ⟨p, hp⟩ ↦ (not_lt_of_ge ((torusT0_le_torusHeight p).trans hp)) ht⟩
theorem subsingleton_torusHeightPersistence_of_lt_torusT0 {t : ℝ} (ht : t < torusT0) (p : ℕ) :
    Subsingleton ((torusHeightPersistence p).obj t) := by
  have : IsEmpty (TopCat.of (TorusSublevel t)) := isEmpty_torusSublevel_of_lt_torusT0 ht
  cases p with
  | zero =>
    exact ModuleCat.isZero_iff_subsingleton.mp
      (TauCeti.isZero_singularHomologyFunctor_zero_of_isEmpty (ModuleCat.of ℚ ℚ)
        (TopCat.of (TorusSublevel t)))
  | succ p =>
    exact ModuleCat.isZero_iff_subsingleton.mp
      (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
        (ModuleCat.{0} ℚ) (p + 1) (ModuleCat.of ℚ ℚ) (TopCat.of (TorusSublevel t))
        (Nat.succ_ne_zero p))
/-- Below $t_0 = -3$, the rational singular homology of `TorusSublevel t` has rank $0$. -/
theorem finrank_torusHeightPersistence_of_lt_torusT0 {t : ℝ} (ht : t < torusT0) (p : ℕ) :
    Module.finrank ℚ ((torusHeightPersistence p).obj t) = 0 := by
  have := subsingleton_torusHeightPersistence_of_lt_torusT0 ht p
  exact Module.finrank_zero_of_subsingleton

private noncomputable def circleFlip (u : Circle1) : Circle1 := ⟨!₂[u.1 0, -u.1 1], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one]; nlinarith [circle1_coord_sq_add u]⟩
private theorem continuous_circleFlip : Continuous circleFlip := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) _
  fin_cases i
  · exact (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
  · exact ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).neg
private noncomputable def stereoFromNorth (y : ℝ) : Circle1 :=
  ⟨!₂[(2 * y) / (1 + y ^ 2), (y ^ 2 - 1) / (1 + y ^ 2)], by
    have : 0 < 1 + y ^ 2 := by positivity
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one]; field_simp; ring⟩
private noncomputable def stereoFromSouth (x : ℝ) : Circle1 := circleFlip (stereoFromNorth x)
private theorem continuous_stereoFromNorth : Continuous stereoFromNorth := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) _
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact (continuous_const.mul continuous_id).div (by fun_prop) (fun _ ↦ by positivity)
  · exact ((continuous_id.pow 2).sub continuous_const).div (by fun_prop) (fun _ ↦ by positivity)
@[simp] private theorem stereoFromNorth_zero : stereoFromNorth 0 = southPole := by
  apply circle1_ext <;> simp [stereoFromNorth]
@[simp] private theorem stereoFromSouth_zero : stereoFromSouth 0 = northPole := by
  apply circle1_ext <;> simp [stereoFromSouth, circleFlip, stereoFromNorth]
private theorem stereoFromNorth_ne_northPole (y : ℝ) : stereoFromNorth y ≠ northPole := by
  rw [← coord_one_lt_one_iff_ne_northPole]
  change (y ^ 2 - 1) / (1 + y ^ 2) < 1; rw [div_lt_one (by positivity)]; linarith
private noncomputable def stereoFromNorthInv (v : Circle1) : ℝ := v.1 0 / (1 - v.1 1)
private noncomputable def stereoFromSouthInv (u : Circle1) : ℝ := stereoFromNorthInv (circleFlip u)
@[simp] private theorem stereoFromNorthInv_southPole : stereoFromNorthInv southPole = 0 := by
  simp [stereoFromNorthInv]
private noncomputable def northShrink : C(ℝ × {v : Circle1 // v.1 1 < 1}, Circle1) :=
  ⟨fun z ↦ stereoFromNorth (z.1 * stereoFromNorthInv z.2.1),
   continuous_stereoFromNorth.comp <| continuous_fst.mul <|
     (((PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp
       (continuous_subtype_val.comp continuous_snd))).div
       (continuous_const.sub ((PiLp.continuous_apply 2 _ 1).comp
         (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))))
       fun z ↦ by linarith [z.2.2])⟩
private theorem stereoFromNorth_inv {v : Circle1} (hv : v.1 1 < 1) :
    stereoFromNorth (stereoFromNorthInv v) = v := by
  have hne : 1 - v.1 1 ≠ 0 := by linarith
  have hden : 1 + (v.1 0 / (1 - v.1 1)) ^ 2 = 2 / (1 - v.1 1) := by
    field_simp; nlinarith [circle1_coord_sq_add v]
  apply circle1_ext
  · change (2 * (v.1 0 / (1 - v.1 1))) / (1 + (v.1 0 / (1 - v.1 1)) ^ 2) = v.1 0
    rw [hden]; field_simp
  · change ((v.1 0 / (1 - v.1 1)) ^ 2 - 1) / (1 + (v.1 0 / (1 - v.1 1)) ^ 2) = v.1 1
    rw [hden]; field_simp; nlinarith [circle1_coord_sq_add v]
private theorem stereoFromSouth_inv {u : Circle1} (hu : -1 < u.1 1) :
    stereoFromSouth (stereoFromSouthInv u) = u := by
  have h := stereoFromNorth_inv (v := circleFlip u) (by change -u.1 1 < 1; linarith)
  have hflip (w : Circle1) : circleFlip (circleFlip w) = w := circle1_ext rfl (neg_neg (w.1 1))
  simpa [stereoFromSouth, stereoFromSouthInv, hflip] using congrArg circleFlip h
private theorem stereoFromNorth_coord_one_le_of_mul {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (y : ℝ) :
    (stereoFromNorth (c * y)).1 1 ≤ (stereoFromNorth y).1 1 := by
  change ((c * y) ^ 2 - 1) / (1 + (c * y) ^ 2) ≤ (y ^ 2 - 1) / (1 + y ^ 2)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : c ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg y]
private theorem stereoFromSouth_coord_one_ge_of_mul {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (x : ℝ) :
    (stereoFromSouth x).1 1 ≤ (stereoFromSouth (c * x)).1 1 :=
  neg_le_neg (stereoFromNorth_coord_one_le_of_mul hc0 hc1 x)

/-- For $-3 \le t < -1$, the sublevel set `TorusSublevel t` is contractible. -/
theorem contractibleSpace_torusSublevel {t : ℝ} (ht0 : torusT0 ≤ t) (ht2 : t < torusT2) :
    ContractibleSpace (TorusSublevel t) := by
  refine (contractible_iff_id_nullhomotopic _).mpr ?_
  let base : TorusSublevel t :=
    ⟨torusMinPoint, by rw [mem_ofPred_eq, torusHeight_torusMinPoint]; exact ht0⟩
  have hu_gt : ∀ q : TorusSublevel t, -1 < q.1.1.1 1 := fun ⟨⟨u, v⟩, huv⟩ ↦ by
    have huv' : (2 + u.1 1) * v.1 1 ≤ t := huv; rw [torusT2] at ht2; by_contra! hle
    linarith [neg_one_le_coord_one v, (le_antisymm hle (neg_one_le_coord_one u)) ▸ huv']
  have hv_neg : ∀ q : TorusSublevel t, q.1.2.1 1 < 0 := fun ⟨⟨u, v⟩, huv⟩ ↦ by
    have huv' : (2 + u.1 1) * v.1 1 ≤ t := huv; rw [torusT2] at ht2
    by_contra! hnn; nlinarith [neg_one_le_coord_one u]
  have hH_mem : ∀ z : I × TorusSublevel t,
      (stereoFromSouth ((1 - (z.1 : ℝ)) * stereoFromSouthInv z.2.1.1),
        stereoFromNorth ((1 - (z.1 : ℝ)) * stereoFromNorthInv z.2.1.2)) ∈ TorusSublevel t := by
    rintro ⟨τ, q⟩
    have hc0 : 0 ≤ 1 - (τ : ℝ) := by linarith [τ.2.2]
    have hc1 : 1 - (τ : ℝ) ≤ 1 := by linarith [τ.2.1]
    have hu_ge := stereoFromSouth_coord_one_ge_of_mul hc0 hc1 (stereoFromSouthInv q.1.1)
    rw [stereoFromSouth_inv (hu_gt q)] at hu_ge
    have hv_le := stereoFromNorth_coord_one_le_of_mul hc0 hc1 (stereoFromNorthInv q.1.2)
    rw [stereoFromNorth_inv ((hv_neg q).trans zero_lt_one)] at hv_le
    have hq : (2 + q.1.1.1 1) * q.1.2.1 1 ≤ t := q.2
    change (2 + _) * _ ≤ t; nlinarith [neg_one_le_coord_one q.1.1, hv_neg q]
  have hc : Continuous fun z : I × TorusSublevel t ↦ 1 - (z.1 : ℝ) :=
    continuous_const.sub (continuous_subtype_val.comp continuous_fst)
  refine ⟨base, ⟨{
    toFun := fun z ↦ ⟨(_, _), hH_mem z⟩
    continuous_toFun := (((continuous_circleFlip.comp (northShrink.continuous.comp (hc.prodMk
      ((continuous_circleFlip.comp (continuous_fst.comp
        (continuous_subtype_val.comp continuous_snd))).subtype_mk fun z ↦ by
          change -z.2.1.1.1 1 < 1; linarith [hu_gt z.2])))).prodMk
      (northShrink.continuous.comp (hc.prodMk ((continuous_snd.comp
        (continuous_subtype_val.comp continuous_snd)).subtype_mk fun z ↦
          (hv_neg z.2).trans zero_lt_one)))).subtype_mk _)
    map_zero_left := fun q ↦ Subtype.ext <| by
      simp [stereoFromSouth_inv (hu_gt q), stereoFromNorth_inv ((hv_neg q).trans zero_lt_one)]
    map_one_left := fun _ ↦ Subtype.ext <| by
      simp [base, torusMinPoint, ContinuousMap.const_apply] }⟩⟩

theorem subsingleton_torusHeightPersistence_succ_of_lt_torusT2 {t : ℝ} (ht : t < torusT2)
    (p : ℕ) : Subsingleton ((torusHeightPersistence (p + 1)).obj t) := by
  rcases lt_or_ge t torusT0 with ht0 | ht0
  · exact subsingleton_torusHeightPersistence_of_lt_torusT0 ht0 (p + 1)
  · have : ContractibleSpace (TopCat.of (TorusSublevel t)) := contractibleSpace_torusSublevel ht0 ht
    exact ModuleCat.subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of ℚ ℚ)
      (TopCat.of (TorusSublevel t)) p

/-- Below $t_2 = -1$, all positive-degree rational homology groups of `TorusSublevel t` vanish. -/
theorem finrank_torusHeightPersistence_succ_of_lt_torusT2 {t : ℝ} (ht : t < torusT2)
    (p : ℕ) : Module.finrank ℚ ((torusHeightPersistence (p + 1)).obj t) = 0 := by
  have := subsingleton_torusHeightPersistence_succ_of_lt_torusT2 ht p
  exact Module.finrank_zero_of_subsingleton
/-- Horizontal meridian loop $u \mapsto (u, \mathrm{southPole})$ into `TorusSublevel t` for
$t_2 \le t$. -/
noncomputable def horizLoopContinuousMap {t : ℝ} (ht : torusT2 ≤ t) : C(Circle1, TorusSublevel t) :=
  ⟨fun u ↦ ⟨(u, southPole), by
    change (2 + u.1 1) * southPole.1 1 ≤ t
    rw [southPole_coord_one]; rw [torusT2] at ht; linarith [neg_one_le_coord_one u]⟩,
   (continuous_id.prodMk continuous_const).subtype_mk _⟩
/-- Vertical longitude loop $v \mapsto (\mathrm{southPole}, v)$ into `TorusSublevel t` for
$t_4 \le t$. -/
noncomputable def vertLoopContinuousMap {t : ℝ} (ht : torusT4 ≤ t) : C(Circle1, TorusSublevel t) :=
  ⟨fun v ↦ ⟨(southPole, v), by
    change (2 + southPole.1 1) * v.1 1 ≤ t
    rw [southPole_coord_one]; rw [torusT4] at ht; linarith [coord_one_le_one v]⟩,
   (continuous_const.prodMk continuous_id).subtype_mk _⟩
/-- First-coordinate projection `TorusSublevel t → Circle1`. -/
def projFstSublevelContinuousMap (t : ℝ) : C(TorusSublevel t, Circle1) :=
  ⟨fun q ↦ q.1.1, continuous_fst.comp continuous_subtype_val⟩
/-- Second-coordinate projection `TorusSublevel t → Circle1`. -/
def projSndSublevelContinuousMap (t : ℝ) : C(TorusSublevel t, Circle1) :=
  ⟨fun q ↦ q.1.2, continuous_snd.comp continuous_subtype_val⟩
@[simp] theorem projFst_comp_horizLoop {t : ℝ} (ht : torusT2 ≤ t) :
    (projFstSublevelContinuousMap t).comp (horizLoopContinuousMap ht) = .id Circle1 := by
  ext1 _; rfl
@[simp] theorem projSnd_comp_vertLoop {t : ℝ} (ht : torusT4 ≤ t) :
    (projSndSublevelContinuousMap t).comp (vertLoopContinuousMap ht) = .id Circle1 := by ext1 _; rfl

/-- Homotopy equivalence between `TorusSublevel t` and `Circle1` for $-1 \le t < 1$. -/
noncomputable def torusSublevelHomotopyEquivCircle {t : ℝ} (ht2 : torusT2 ≤ t)
    (ht4 : t < torusT4) : ContinuousMap.HomotopyEquiv (TorusSublevel t) Circle1 where
  toFun := projFstSublevelContinuousMap t
  invFun := horizLoopContinuousMap ht2
  left_inv := by
    have hv_lt : ∀ q : TorusSublevel t, q.1.2.1 1 < 1 := fun ⟨⟨u, v⟩, huv⟩ ↦ by
      have huv' : (2 + u.1 1) * v.1 1 ≤ t := huv
      rw [torusT4] at ht4; by_contra! hge; nlinarith [neg_one_le_coord_one u]
    have hH_mem : ∀ z : I × TorusSublevel t,
        (z.2.1.1, stereoFromNorth ((z.1 : ℝ) * stereoFromNorthInv z.2.1.2)) ∈ TorusSublevel t := by
      rintro ⟨τ, q⟩
      have hv_le := stereoFromNorth_coord_one_le_of_mul τ.2.1 τ.2.2 (stereoFromNorthInv q.1.2)
      rw [stereoFromNorth_inv (hv_lt q)] at hv_le
      have hq : (2 + q.1.1.1 1) * q.1.2.1 1 ≤ t := q.2
      change (2 + _) * _ ≤ t; nlinarith [neg_one_le_coord_one q.1.1]
    exact ⟨{
      toFun := fun z ↦ ⟨(_, _), hH_mem z⟩
      continuous_toFun := (((continuous_fst.comp (continuous_subtype_val.comp
        continuous_snd)).prodMk (northShrink.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk ((continuous_snd.comp
            (continuous_subtype_val.comp continuous_snd)).subtype_mk fun z ↦ hv_lt z.2)))
        ).subtype_mk _)
      map_zero_left := fun _ ↦ Subtype.ext <| by
        simp [horizLoopContinuousMap, projFstSublevelContinuousMap]
      map_one_left := fun q ↦ Subtype.ext <| by
        dsimp; rw [one_mul, stereoFromNorth_inv (hv_lt q)] }⟩
  right_inv := by simpa only [projFst_comp_horizLoop] using ContinuousMap.Homotopic.refl _

/-- Linear equivalence between rational singular homology of `Circle1` and `TopCat.sphere 1`. -/
noncomputable def circleSingularHomologyLinearEquiv (p : ℕ) : (singularHomologyQ p).obj
      (TopCat.of Circle1) ≃ₗ[ℚ] (singularHomologyQ p).obj (TopCat.sphere.{0} 1) :=
  ((singularHomologyQ p).mapIso (TopCat.isoOfHomeo circleHomeomorphTopCatSphere)).toLinearEquiv
/-- Rational singular homology of `Circle1` is finite-dimensional in every degree. -/
scoped instance instFiniteDimensionalCircleSingularHomology (p : ℕ) :
    FiniteDimensional ℚ ((singularHomologyQ p).obj (TopCat.of Circle1)) :=
  Module.Finite.equiv (circleSingularHomologyLinearEquiv p).symm
@[scoped simp] theorem finrank_circleSingularHomology_one :
    Module.finrank ℚ ((singularHomologyQ 1).obj (TopCat.of Circle1)) = 1 := by
  rw [(circleSingularHomologyLinearEquiv 1).finrank_eq, ModuleCat.finrank_singularHomology_sphere]
  simp
theorem isZero_circleSingularHomology_add_two (p : ℕ) : IsZero ((singularHomologyQ (p + 2)).obj
      (TopCat.of Circle1)) :=
  ((TauCeti.isZero_reducedSingularHomologyFunctor_topCatSphere_of_ne (ModuleCat.of ℚ ℚ)
    (n := 1) (k := p + 2) (by omega)).of_iso
    ((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of ℚ ℚ) (p + 1)).app _).symm).of_iso
    ((singularHomologyQ (p + 2)).mapIso (TopCat.isoOfHomeo circleHomeomorphTopCatSphere))
/-- For $t_2 \le t < t_4$, $\dim_{\mathbb{Q}} \mathrm{H}_1(S_{\le t}; \mathbb{Q}) = 1$. -/
theorem finrank_torusHeightPersistence_one_of_torusT2_le_lt_torusT4 {t : ℝ}
    (ht2 : torusT2 ≤ t) (ht4 : t < torusT4) :
    Module.finrank ℚ ((torusHeightPersistence 1).obj t) = 1 := by
  let e := ((torusSublevelHomotopyEquivCircle ht2 ht4).singularHomologyIso
    (ModuleCat.of ℚ ℚ) 1).toLinearEquiv
  rw [torusHeightPersistence_obj, e.finrank_eq, finrank_circleSingularHomology_one]
theorem subsingleton_torusHeightPersistence_add_two_of_lt_torusT4 {t : ℝ} (ht4 : t < torusT4)
    (p : ℕ) : Subsingleton ((torusHeightPersistence (p + 2)).obj t) := by
  rcases lt_or_ge t torusT2 with ht2 | ht2
  · exact subsingleton_torusHeightPersistence_succ_of_lt_torusT2 ht2 (p + 1)
  · exact ModuleCat.isZero_iff_subsingleton.mp ((isZero_circleSingularHomology_add_two p).of_iso
      ((torusSublevelHomotopyEquivCircle ht2 ht4).singularHomologyIso (ModuleCat.of ℚ ℚ) (p + 2)))

/-! ### 3. Figure-eight wedge ($1 \le t < 3$), full torus ($3 \le t$), and global homology -/

/-- The figure-eight wedge $W = (S^1 \times \{\mathrm{southPole}\}) \cup
(\{\mathrm{southPole}\} \times S^1) \subset S^1 \times S^1$. -/
def TorusWedge : Set (Circle1 × Circle1) :=
  {p : Circle1 × Circle1 | p.1 = southPole ∨ p.2 = southPole}
/-- Continuous inclusion of the figure-eight wedge `TorusWedge` into `TorusSublevel t` for
$t_4 \le t$. -/
def wedgeSublevelInclusion {t : ℝ} (ht4 : torusT4 ≤ t) : C(TorusWedge, TorusSublevel t) :=
  ContinuousMap.inclusion fun p hp ↦ by
    rcases hp with h1 | h2 <;> change (2 + p.1.1 1) * p.2.1 1 ≤ t <;> rw [torusT4] at ht4
    · rw [h1, southPole_coord_one]; linarith [coord_one_le_one p.2]
    · rw [h2, southPole_coord_one]; linarith [neg_one_le_coord_one p.1]

section WedgeDeformationRetraction

private abbrev I1 : Type := Icc (-1 : ℝ) 1
private noncomputable def circleParam (s : I1) : Circle1 :=
  ⟨!₂[2 * (s : ℝ) * √(1 - (s : ℝ) ^ 2), 1 - 2 * (s : ℝ) ^ 2], by
    have hsq : √(1 - (s : ℝ) ^ 2) ^ 2 = 1 - (s : ℝ) ^ 2 :=
      Real.sq_sqrt (by nlinarith [s.2.1, s.2.2])
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one]; nlinarith⟩
private theorem continuous_circleParam : Continuous circleParam := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) _
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    <;> fun_prop
private theorem circleParam_coord_zero (s : I1) :
    (circleParam s).1 0 = 2 * (s : ℝ) * √(1 - (s : ℝ) ^ 2) := rfl
private theorem circleParam_coord_one (s : I1) : (circleParam s).1 1 = 1 - 2 * (s : ℝ) ^ 2 := rfl
private theorem circleParam_zero : circleParam ⟨0, by norm_num, by norm_num⟩ = northPole := by
  apply circle1_ext <;> simp [circleParam_coord_zero, circleParam_coord_one]
private theorem circleParam_eq_southPole_of_abs_eq_one {s : I1} (hs : |(s : ℝ)| = 1) :
    circleParam s = southPole := by
  have hsq : (s : ℝ) ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
  apply circle1_ext <;> simp only [circleParam_coord_zero, circleParam_coord_one,
    southPole_coord_zero, southPole_coord_one, hsq] <;> norm_num
private noncomputable def circleParamSec (u : Circle1) : I1 := by
  classical
  refine ⟨if 0 ≤ u.1 0 then √((1 - u.1 1) / 2) else -√((1 - u.1 1) / 2), ?_, ?_⟩ <;>
    (have := Real.sqrt_le_one.mpr (show (1 - u.1 1) / 2 ≤ 1 by linarith [neg_one_le_coord_one u])
     split_ifs <;> linarith [Real.sqrt_nonneg ((1 - u.1 1) / 2)])
private theorem abs_circleParamSec (u : Circle1) :
    |(circleParamSec u : ℝ)| = √((1 - u.1 1) / 2) := by
  dsimp [circleParamSec]; split_ifs
  · exact abs_of_nonneg (Real.sqrt_nonneg _)
  · rw [abs_neg]; exact abs_of_nonneg (Real.sqrt_nonneg _)
private theorem circleParam_circleParamSec (u : Circle1) : circleParam (circleParamSec u) = u := by
  have hsq : (circleParamSec u : ℝ) ^ 2 = (1 - u.1 1) / 2 := by
    rw [← sq_abs, abs_circleParamSec, Real.sq_sqrt (by linarith [coord_one_le_one u])]
  have h1 : (circleParam (circleParamSec u)).1 1 = u.1 1 := by rw [circleParam_coord_one, hsq]; ring
  have h1sq : ((circleParam (circleParamSec u)).1 1) ^ 2 = (u.1 1) ^ 2 := by rw [h1]
  have h0sq : ((circleParam (circleParamSec u)).1 0) ^ 2 = (u.1 0) ^ 2 := by
    linarith [circle1_coord_sq_add (circleParam (circleParamSec u)), circle1_coord_sq_add u, h1sq]
  have hsign : 0 ≤ (circleParamSec u : ℝ) * u.1 0 := by
    dsimp [circleParamSec]; split_ifs with hu0
    · exact mul_nonneg (Real.sqrt_nonneg _) hu0
    · push Not at hu0; nlinarith [Real.sqrt_nonneg ((1 - u.1 1) / 2)]
  have hsame : 0 ≤ (circleParam (circleParamSec u)).1 0 * u.1 0 := by
    rw [circleParam_coord_zero]
    have : 2 * (circleParamSec u : ℝ) * √(1 - (circleParamSec u : ℝ) ^ 2) * u.1 0 =
        2 * √(1 - (circleParamSec u : ℝ) ^ 2) * ((circleParamSec u : ℝ) * u.1 0) := by ring
    rw [this]; exact mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) hsign
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h0sq with h | h
  · exact circle1_ext h h1
  · exact circle1_ext (by nlinarith) h1
private theorem abs_circleParamSec_circleParam (s : I1) :
    |(circleParamSec (circleParam s) : ℝ)| = |(s : ℝ)| := by
  rw [abs_circleParamSec, circleParam_coord_one]
  have h : (1 - (1 - 2 * (s : ℝ) ^ 2)) / 2 = (s : ℝ) ^ 2 := by ring
  rw [h, Real.sqrt_sq_eq_abs]
private theorem circleParamSec_circleParam_of_abs_lt {s : I1} (hs : |(s : ℝ)| < 1) :
    circleParamSec (circleParam s) = s := by
  have : (s : ℝ) ^ 2 < 1 := by rwa [← sq_abs, sq_lt_one_iff₀ (abs_nonneg _)]
  have hpos : 0 < √(1 - (s : ℝ) ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hrad : √((1 - (circleParam s).1 1) / 2) = |(s : ℝ)| := by
    rw [← abs_circleParamSec, abs_circleParamSec_circleParam]
  apply Subtype.ext; dsimp [circleParamSec]; split_ifs with h0
  · rw [hrad]; rw [circleParam_coord_zero] at h0; exact abs_of_nonneg (by nlinarith)
  · push Not at h0; rw [hrad]; rw [circleParam_coord_zero] at h0
    linarith [abs_of_neg (show (s : ℝ) < 0 by nlinarith)]
private instance instPathConnectedSpaceCircle1 : PathConnectedSpace Circle1 := by
  have hjoin (u : Circle1) : Joined u northPole := by
    let su := circleParamSec u
    exact ⟨{
      toFun := fun τ ↦ circleParam ⟨(1 - (τ : ℝ)) * (su : ℝ),
        ⟨by nlinarith [τ.2.1, τ.2.2, su.2.1], by nlinarith [τ.2.1, τ.2.2, su.2.2]⟩⟩
      continuous_toFun := continuous_circleParam.comp (Continuous.subtype_mk (by fun_prop) _)
      source' := by simpa [su] using circleParam_circleParamSec u
      target' := by simpa using circleParam_zero }⟩
  exact PathConnectedSpace.mk ⟨northPole⟩ fun u v ↦ (hjoin u).trans (hjoin v).symm
private noncomputable def sqParam (s : I1 × I1) : Circle1 × Circle1 :=
  (circleParam s.1, circleParam s.2)
private noncomputable def sqParamPreimage (t : ℝ) : Set (I1 × I1) := sqParam ⁻¹' TorusSublevel t
private noncomputable def sqParamSublevel (t : ℝ) (s : sqParamPreimage t) : TorusSublevel t :=
  ⟨sqParam s.1, s.2⟩
private noncomputable def secSublevel (t : ℝ) (q : TorusSublevel t) : sqParamPreimage t :=
  ⟨(circleParamSec q.1.1, circleParamSec q.1.2), by
    have hsec : sqParam (circleParamSec q.1.1, circleParamSec q.1.2) = q.1 :=
      Prod.ext (circleParam_circleParamSec _) (circleParam_circleParamSec _)
    change torusHeight (sqParam (circleParamSec q.1.1, circleParamSec q.1.2)) ≤ t
    rw [hsec]; exact q.2⟩
private theorem continuous_sqParamSublevel (t : ℝ) : Continuous (sqParamSublevel t) :=
  (((continuous_circleParam.comp continuous_fst).prodMk
    (continuous_circleParam.comp continuous_snd)).comp continuous_subtype_val).subtype_mk _
private theorem surjective_sqParamSublevel (t : ℝ) : Function.Surjective (sqParamSublevel t) :=
  fun q ↦ ⟨secSublevel t q,
    Subtype.ext (Prod.ext (circleParam_circleParamSec _) (circleParam_circleParamSec _))⟩
private theorem max_abs_pos_of_mem_sqParamPreimage {t : ℝ} (ht5 : t < torusT5)
    {s : I1 × I1} (hs : s ∈ sqParamPreimage t) : 0 < max |(s.1 : ℝ)| |(s.2 : ℝ)| := by
  by_contra! hle
  have hs1 : s.1 = ⟨0, by norm_num, by norm_num⟩ :=
    Subtype.ext (abs_nonpos_iff.mp ((le_max_left _ _).trans hle))
  have hs2 : s.2 = ⟨0, by norm_num, by norm_num⟩ :=
    Subtype.ext (abs_nonpos_iff.mp ((le_max_right _ _).trans hle))
  have hht : torusHeight (sqParam s) ≤ t := hs
  rw [show sqParam s = torusMaxPoint by simp [sqParam, hs1, hs2, circleParam_zero, torusMaxPoint],
    torusHeight_torusMaxPoint] at hht
  exact (not_lt_of_ge hht) ht5
private noncomputable def wedgePushScale (τ : ℝ) (s : I1 × I1) : ℝ :=
  τ + (1 - τ) / max |(s.1 : ℝ)| |(s.2 : ℝ)|
private theorem one_le_wedgePushScale {τ : ℝ} (hτ1 : τ ≤ 1) {s : I1 × I1}
    (hm : 0 < max |(s.1 : ℝ)| |(s.2 : ℝ)|) : 1 ≤ wedgePushScale τ s := by
  have hm_le : max |(s.1 : ℝ)| |(s.2 : ℝ)| ≤ 1 :=
    max_le (abs_le.mpr ⟨s.1.2.1, s.1.2.2⟩) (abs_le.mpr ⟨s.2.2.1, s.2.2.2⟩)
  have hdiv : 1 ≤ 1 / max |(s.1 : ℝ)| |(s.2 : ℝ)| := (one_le_div hm).mpr hm_le
  rw [wedgePushScale, div_eq_mul_one_div]; nlinarith
private theorem wedgePushScale_mul_mem_Icc {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) {s : I1 × I1}
    (hm : 0 < max |(s.1 : ℝ)| |(s.2 : ℝ)|) : wedgePushScale τ s * (s.1 : ℝ) ∈ Icc (-1 : ℝ) 1 ∧
      wedgePushScale τ s * (s.2 : ℝ) ∈ Icc (-1 : ℝ) 1 := by
  set m := max |(s.1 : ℝ)| |(s.2 : ℝ)|
  have hm_le : m ≤ 1 := max_le (abs_le.mpr ⟨s.1.2.1, s.1.2.2⟩) (abs_le.mpr ⟨s.2.2.1, s.2.2.2⟩)
  have hlam_pos : 0 ≤ wedgePushScale τ s := zero_le_one.trans (one_le_wedgePushScale hτ1 hm)
  have hlam_m : wedgePushScale τ s * m ≤ 1 := by
    have : wedgePushScale τ s * m = τ * m + (1 - τ) := by
      change (τ + (1 - τ) / m) * m = τ * m + (1 - τ); field_simp [hm.ne']
    nlinarith
  exact ⟨abs_le.mp (by rw [abs_mul, abs_of_nonneg hlam_pos]
                       exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hlam_pos).trans hlam_m),
    abs_le.mp (by rw [abs_mul, abs_of_nonneg hlam_pos]
                  exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hlam_pos).trans hlam_m)⟩
private noncomputable def wedgePushUpstairs {t : ℝ} (ht4 : torusT4 ≤ t) (ht5 : t < torusT5)
    (τ : I) (s : sqParamPreimage t) : TorusSublevel t := by
  have hm := max_abs_pos_of_mem_sqParamPreimage ht5 s.2
  have hmem := wedgePushScale_mul_mem_Icc τ.2.1 τ.2.2 hm
  refine ⟨(circleParam ⟨wedgePushScale (τ : ℝ) s.1 * (s.1.1 : ℝ), hmem.1⟩,
    circleParam ⟨wedgePushScale (τ : ℝ) s.1 * (s.1.2 : ℝ), hmem.2⟩), ?_⟩
  have hlam : 1 ≤ wedgePushScale (τ : ℝ) s.1 := one_le_wedgePushScale τ.2.2 hm
  have hlam_sq : 1 ≤ wedgePushScale (τ : ℝ) s.1 ^ 2 := by nlinarith
  set u' := circleParam ⟨wedgePushScale (τ : ℝ) s.1 * (s.1.1 : ℝ), hmem.1⟩
  set v' := circleParam ⟨wedgePushScale (τ : ℝ) s.1 * (s.1.2 : ℝ), hmem.2⟩
  have hu' : u'.1 1 ≤ (circleParam s.1.1).1 1 := by
    simp only [u', circleParam_coord_one]; nlinarith [sq_nonneg (s.1.1 : ℝ)]
  have hv' : v'.1 1 ≤ (circleParam s.1.2).1 1 := by
    simp only [v', circleParam_coord_one]; nlinarith [sq_nonneg (s.1.2 : ℝ)]
  have h2u' : 0 < 2 + u'.1 1 := by linarith [neg_one_le_coord_one u']
  have hs_ht : (2 + (circleParam s.1.1).1 1) * (circleParam s.1.2).1 1 ≤ t := s.2
  change (2 + u'.1 1) * v'.1 1 ≤ t
  rcases le_or_gt (v'.1 1) 0 with hv_np | hv_pos <;> [rw [torusT4] at ht4; skip] <;> nlinarith
private theorem wedgePushUpstairs_eq_sqParam_of_scale_one {t : ℝ} (ht4 : torusT4 ≤ t)
    (ht5 : t < torusT5) {τ : I} {s : sqParamPreimage t} (h1 : wedgePushScale (τ : ℝ) s.1 = 1) :
    (wedgePushUpstairs ht4 ht5 τ s).1 = sqParam s.1 :=
  Prod.ext (congrArg circleParam (Subtype.ext (by dsimp; rw [h1, one_mul])))
    (congrArg circleParam (Subtype.ext (by dsimp; rw [h1, one_mul])))
private theorem wedgePushUpstairs_zero_mem_wedge {t : ℝ} (ht4 : torusT4 ≤ t) (ht5 : t < torusT5)
    (s : sqParamPreimage t) : (wedgePushUpstairs ht4 ht5 0 s).1 ∈ TorusWedge := by
  have hm := max_abs_pos_of_mem_sqParamPreimage ht5 s.2
  have hscale : wedgePushScale ((0 : I) : ℝ) s.1 = 1 / max |(s.1.1 : ℝ)| |(s.1.2 : ℝ)| := by
    simp [wedgePushScale]
  rcases max_choice |(s.1.1 : ℝ)| |(s.1.2 : ℝ)| with hmax | hmax
  · left; apply circleParam_eq_southPole_of_abs_eq_one
    rw [hmax] at hm; change |wedgePushScale ((0 : I) : ℝ) s.1 * (s.1.1 : ℝ)| = 1
    rw [hscale, hmax, abs_mul, abs_div, abs_one, abs_abs, one_div_mul_cancel hm.ne']
  · right; apply circleParam_eq_southPole_of_abs_eq_one
    rw [hmax] at hm; change |wedgePushScale ((0 : I) : ℝ) s.1 * (s.1.2 : ℝ)| = 1
    rw [hscale, hmax, abs_mul, abs_div, abs_one, abs_abs, one_div_mul_cancel hm.ne']
private theorem wedgePushUpstairs_fiber_eq {t : ℝ} (ht4 : torusT4 ≤ t) (ht5 : t < torusT5)
    (τ : I) (s : sqParamPreimage t) :
    wedgePushUpstairs ht4 ht5 τ (secSublevel t (sqParamSublevel t s)) =
      wedgePushUpstairs ht4 ht5 τ s := by
  have hscale : wedgePushScale (τ : ℝ)
      (circleParamSec (circleParam s.1.1), circleParamSec (circleParam s.1.2)) =
      wedgePushScale (τ : ℝ) s.1 := by simp [wedgePushScale, abs_circleParamSec_circleParam]
  have hcoord (x : I1) (hx_bound : |(x : ℝ)| ≤ max |(s.1.1 : ℝ)| |(s.1.2 : ℝ)|) (hm1) (hm2) :
      circleParam ⟨wedgePushScale (τ : ℝ) s.1 * (circleParamSec (circleParam x) : ℝ), hm1⟩ =
        circleParam ⟨wedgePushScale (τ : ℝ) s.1 * (x : ℝ), hm2⟩ := by
    rcases lt_or_eq_of_le (abs_le.mpr ⟨x.2.1, x.2.2⟩) with hx_lt | hx_eq
    · exact congrArg circleParam
        (Subtype.ext (by simp [circleParamSec_circleParam_of_abs_lt hx_lt]))
    · have hm_eq1 : max |(s.1.1 : ℝ)| |(s.1.2 : ℝ)| = 1 :=
        le_antisymm (max_le (abs_le.mpr ⟨s.1.1.2.1, s.1.1.2.2⟩)
          (abs_le.mpr ⟨s.1.2.2.1, s.1.2.2.2⟩)) (by linarith)
      have hlam1 : wedgePushScale (τ : ℝ) s.1 = 1 := by simp [wedgePushScale, hm_eq1]
      have h1 : (⟨wedgePushScale (τ : ℝ) s.1 * (circleParamSec (circleParam x) : ℝ), hm1⟩ : I1) =
          circleParamSec (circleParam x) := Subtype.ext (by dsimp; rw [hlam1, one_mul])
      have h2 : (⟨wedgePushScale (τ : ℝ) s.1 * (x : ℝ), hm2⟩ : I1) = x :=
        Subtype.ext (by dsimp; rw [hlam1, one_mul])
      exact (congrArg circleParam h1).trans
        ((circleParam_circleParamSec (circleParam x)).trans (congrArg circleParam h2.symm))
  apply Subtype.ext; dsimp only [wedgePushUpstairs, secSublevel, sqParamSublevel, sqParam]
  simp only [hscale]
  exact Prod.ext (hcoord s.1.1 (le_max_left _ _) _ _) (hcoord s.1.2 (le_max_right _ _) _ _)

/-- Homotopy equivalence between `TorusSublevel t` and `TorusWedge` for $1 \le t < 3$. -/
@[no_expose]
noncomputable def torusSublevelHomotopyEquivWedge {t : ℝ} (ht4 : torusT4 ≤ t)
    (ht5 : t < torusT5) : ContinuousMap.HomotopyEquiv (TorusSublevel t) TorusWedge := by
  have : CompactSpace (sqParamPreimage t) := isCompact_iff_compactSpace.mp <|
    ((isClosed_Iic.preimage continuous_torusHeight).preimage
      ((continuous_circleParam.comp continuous_fst).prodMk
        (continuous_circleParam.comp continuous_snd))).isCompact
  have hcont_up : Continuous fun z : I × sqParamPreimage t ↦ wedgePushUpstairs ht4 ht5 z.1 z.2 := by
    have h1 := continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp
        (continuous_snd (X := I) (Y := sqParamPreimage t))))
    have h2 := continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp
        (continuous_snd (X := I) (Y := sqParamPreimage t))))
    have hτ : Continuous fun z : I × sqParamPreimage t ↦ (z.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have hsc : Continuous fun z : I × sqParamPreimage t ↦ wedgePushScale (z.1 : ℝ) z.2.1 :=
      hτ.add ((continuous_const.sub hτ).div ((continuous_abs.comp h1).max (continuous_abs.comp h2))
        fun z ↦ (max_abs_pos_of_mem_sqParamPreimage ht5 z.2.2).ne')
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact continuous_circleParam.comp ((hsc.mul h1).subtype_mk _)
    · exact continuous_circleParam.comp ((hsc.mul h2).subtype_mk _)
  let retFun : TorusSublevel t → TorusWedge := fun q ↦
    ⟨(wedgePushUpstairs ht4 ht5 0 (secSublevel t q)).1,
      wedgePushUpstairs_zero_mem_wedge ht4 ht5 (secSublevel t q)⟩
  have hcont_ret : Continuous retFun := by
    rw [((continuous_sqParamSublevel t).isClosedMap.isQuotientMap (continuous_sqParamSublevel t)
      (surjective_sqParamSublevel t)).continuous_iff]
    have hcomp : retFun ∘ sqParamSublevel t = fun s ↦
        ⟨(wedgePushUpstairs ht4 ht5 0 s).1, wedgePushUpstairs_zero_mem_wedge ht4 ht5 s⟩ := by
      funext s; apply Subtype.ext; dsimp only [Function.comp_apply, retFun]
      exact congrArg (Subtype.val : TorusSublevel t → _) (wedgePushUpstairs_fiber_eq ht4 ht5 0 s)
    rw [hcomp]
    exact (continuous_subtype_val.comp (hcont_up.comp
      ((continuous_const : Continuous fun _ ↦ (0 : I)).prodMk continuous_id))).subtype_mk _
  let prodQ : I × sqParamPreimage t → I × TorusSublevel t := fun z ↦ (z.1, sqParamSublevel t z.2)
  have hcont_prodQ : Continuous prodQ :=
    continuous_fst.prodMk ((continuous_sqParamSublevel t).comp continuous_snd)
  let homFun : I × TorusSublevel t → TorusSublevel t :=
    fun z ↦ wedgePushUpstairs ht4 ht5 z.1 (secSublevel t z.2)
  have hcont_hom : Continuous homFun := by
    rw [(hcont_prodQ.isClosedMap.isQuotientMap hcont_prodQ fun ⟨τ, q⟩ ↦ by
      obtain ⟨s, rfl⟩ := surjective_sqParamSublevel t q; exact ⟨(τ, s), rfl⟩).continuous_iff]
    have hcomp : homFun ∘ prodQ = fun z ↦ wedgePushUpstairs ht4 ht5 z.1 z.2 := by
      funext ⟨τ, s⟩; exact wedgePushUpstairs_fiber_eq ht4 ht5 τ s
    rwa [hcomp]
  have hright : (⟨retFun, hcont_ret⟩ : C(TorusSublevel t, TorusWedge)).comp
      (wedgeSublevelInclusion ht4) = .id TorusWedge := by
    ext1 w; apply Subtype.ext
    have hm1 : max |(circleParamSec w.1.1 : ℝ)| |(circleParamSec w.1.2 : ℝ)| = 1 := by
      refine le_antisymm
        (max_le (abs_le.mpr ⟨(circleParamSec w.1.1).2.1, (circleParamSec w.1.1).2.2⟩)
          (abs_le.mpr ⟨(circleParamSec w.1.2).2.1, (circleParamSec w.1.2).2.2⟩)) ?_
      rcases w.2 with hw1 | hw2
      · refine le_trans ?_ (le_max_left _ _)
        rw [hw1, abs_circleParamSec, southPole_coord_one]; norm_num
      · refine le_trans ?_ (le_max_right _ _)
        rw [hw2, abs_circleParamSec, southPole_coord_one]; norm_num
    have h1 : wedgePushScale ((0 : I) : ℝ) (circleParamSec w.1.1, circleParamSec w.1.2) = 1 := by
      simp [wedgePushScale, hm1]
    exact (wedgePushUpstairs_eq_sqParam_of_scale_one ht4 ht5 h1).trans
      (Prod.ext (circleParam_circleParamSec w.1.1) (circleParam_circleParamSec w.1.2))
  exact
    { toFun := ⟨retFun, hcont_ret⟩
      invFun := wedgeSublevelInclusion ht4
      left_inv := ⟨{
        toFun := homFun
        continuous_toFun := hcont_hom
        map_zero_left := fun _ ↦ rfl
        map_one_left := fun q ↦ Subtype.ext <|
          (wedgePushUpstairs_eq_sqParam_of_scale_one ht4 ht5 (by simp [wedgePushScale])).trans
            (Prod.ext (circleParam_circleParamSec q.1.1) (circleParam_circleParamSec q.1.2)) }⟩
      right_inv := by simpa only [hright] using ContinuousMap.Homotopic.refl _ }

end WedgeDeformationRetraction

section WedgeMayerVietoris

private def wedgeOpenU : Set (TopCat.of TorusWedge) := {w : TorusWedge | w.1.2 ≠ northPole}
private def wedgeOpenV : Set (TopCat.of TorusWedge) := {w : TorusWedge | w.1.1 ≠ northPole}
private theorem isOpen_wedgeOpenU : IsOpen wedgeOpenU :=
  isOpen_compl_singleton.preimage (continuous_snd.comp continuous_subtype_val)
private theorem isOpen_wedgeOpenV : IsOpen wedgeOpenV :=
  isOpen_compl_singleton.preimage (continuous_fst.comp continuous_subtype_val)
private theorem wedgeOpenU_union_wedgeOpenV : wedgeOpenU ∪ wedgeOpenV = Set.univ :=
  eq_univ_of_forall fun w ↦ by
    rcases w.2 with h1 | h2
    · exact Or.inr (by change w.1.1 ≠ northPole; rw [h1]; exact southPole_ne_northPole)
    · exact Or.inl (by change w.1.2 ≠ northPole; rw [h2]; exact southPole_ne_northPole)
private noncomputable def wedgeOpenUHomotopyEquivCircle :
    ContinuousMap.HomotopyEquiv wedgeOpenU Circle1 where
  toFun := ⟨fun x ↦ x.1.1.1,
    continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)⟩
  invFun := ⟨fun u ↦ ⟨⟨(u, southPole), Or.inr rfl⟩, southPole_ne_northPole⟩,
    ((continuous_id.prodMk continuous_const).subtype_mk _).subtype_mk _⟩
  left_inv := by
    have hv_lt (x : wedgeOpenU) : x.1.1.2.1 1 < 1 :=
      (coord_one_lt_one_iff_ne_northPole x.1.1.2).mpr x.2
    have hwedge (z : I × wedgeOpenU) :
        (z.2.1.1.1, northShrink ((z.1 : ℝ), ⟨z.2.1.1.2, hv_lt z.2⟩)) ∈ TorusWedge := by
      rcases z.2.1.2 with h1 | h2
      · exact Or.inl h1
      · right; simp [northShrink, h2]
    exact ⟨{
      toFun := fun z ↦ ⟨⟨(_, _), hwedge z⟩, stereoFromNorth_ne_northPole _⟩
      continuous_toFun := (((continuous_fst.comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_snd))).prodMk (northShrink.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk ((continuous_snd.comp
            (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk
              _)))).subtype_mk _).subtype_mk _
      map_zero_left := fun _ ↦ Subtype.ext <| Subtype.ext <| by simp [northShrink]
      map_one_left := fun x ↦ Subtype.ext <| Subtype.ext <| by
        dsimp [northShrink]; rw [one_mul, stereoFromNorth_inv (hv_lt x)] }⟩
  right_inv := ContinuousMap.Homotopic.refl _
private def wedgeOpenVHomeomorphU : wedgeOpenV ≃ₜ wedgeOpenU where
  toFun x := ⟨⟨(x.1.1.2, x.1.1.1), x.1.2.symm⟩, x.2⟩
  invFun x := ⟨⟨(x.1.1.2, x.1.1.1), x.1.2.symm⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (((continuous_snd.comp (continuous_subtype_val.comp
    continuous_subtype_val)).prodMk (continuous_fst.comp (continuous_subtype_val.comp
      continuous_subtype_val))).subtype_mk _).subtype_mk _
  continuous_invFun := (((continuous_snd.comp (continuous_subtype_val.comp
    continuous_subtype_val)).prodMk (continuous_fst.comp (continuous_subtype_val.comp
      continuous_subtype_val))).subtype_mk _).subtype_mk _
private theorem contractibleSpace_wedgeOpenInter :
    ContractibleSpace ↥(wedgeOpenU ∩ wedgeOpenV) := by
  refine (contractible_iff_id_nullhomotopic _).mpr ?_
  let base : ↥(wedgeOpenU ∩ wedgeOpenV) :=
    ⟨⟨(southPole, southPole), Or.inl rfl⟩, ⟨southPole_ne_northPole, southPole_ne_northPole⟩⟩
  have hu_lt (z : ↥(wedgeOpenU ∩ wedgeOpenV)) : z.1.1.1.1 1 < 1 :=
    (coord_one_lt_one_iff_ne_northPole z.1.1.1).mpr z.2.2
  have hv_lt (z : ↥(wedgeOpenU ∩ wedgeOpenV)) : z.1.1.2.1 1 < 1 :=
    (coord_one_lt_one_iff_ne_northPole z.1.1.2).mpr z.2.1
  have hwedge (w : I × ↥(wedgeOpenU ∩ wedgeOpenV)) :
      (northShrink (1 - (w.1 : ℝ), ⟨w.2.1.1.1, hu_lt w.2⟩),
       northShrink (1 - (w.1 : ℝ), ⟨w.2.1.1.2, hv_lt w.2⟩)) ∈ TorusWedge := by
    rcases w.2.1.2 with h1 | h2
    · left; simp [northShrink, h1]
    · right; simp [northShrink, h2]
  have hc : Continuous fun w : I × ↥(wedgeOpenU ∩ wedgeOpenV) ↦ 1 - (w.1 : ℝ) :=
    continuous_const.sub (continuous_subtype_val.comp continuous_fst)
  refine ⟨base, ⟨{
    toFun := fun w ↦ ⟨⟨(_, _), hwedge w⟩, ⟨stereoFromNorth_ne_northPole _,
      stereoFromNorth_ne_northPole _⟩⟩
    continuous_toFun := (((northShrink.continuous.comp (hc.prodMk ((continuous_fst.comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk
        _))).prodMk (northShrink.continuous.comp (hc.prodMk ((continuous_snd.comp
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk
            _)))).subtype_mk _).subtype_mk _
    map_zero_left := fun z ↦ Subtype.ext <| Subtype.ext <| by
      dsimp [northShrink]
      rw [sub_zero, one_mul, one_mul, stereoFromNorth_inv (hu_lt z), stereoFromNorth_inv (hv_lt z)]
    map_one_left := fun _ ↦ Subtype.ext <| Subtype.ext <| by
      simp [northShrink, base, ContinuousMap.const_apply] }⟩⟩
theorem finiteDimensional_and_finrank_wedge_one :
    FiniteDimensional ℚ ((singularHomologyQ 1).obj (TopCat.of TorusWedge)) ∧
    Module.finrank ℚ ((singularHomologyQ 1).obj (TopCat.of TorusWedge)) = 2 := by
  let R := ModuleCat.of ℚ ℚ
  have : ContractibleSpace (TopCat.of ↥(wedgeOpenU ∩ wedgeOpenV)) :=
    contractibleSpace_wedgeOpenInter
  have hI1 : IsZero ((TopCat.toSSet.obj (TopCat.of ↥(wedgeOpenU ∩ wedgeOpenV))).homology R 1) :=
    TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace R
      (TopCat.of ↥(wedgeOpenU ∩ wedgeOpenV)) (by omega)
  have hI0_red : IsZero ((TauCeti.reducedSingularHomologyFunctor R 0).obj
      (TopCat.of ↥(wedgeOpenU ∩ wedgeOpenV))) :=
    TauCeti.isZero_reducedSingularHomologyFunctor_of_contractibleSpace R
      (TopCat.of ↥(wedgeOpenU ∩ wedgeOpenV)) 0
  have hδ0 := (TopCat.reducedMayerVietorisδ_comp_ι R isOpen_wedgeOpenU isOpen_wedgeOpenV
    wedgeOpenU_union_wedgeOpenV 0).symm
  rw [hI0_red.eq_of_tgt (TopCat.reducedMayerVietorisδ R isOpen_wedgeOpenU isOpen_wedgeOpenV
    wedgeOpenU_union_wedgeOpenV 0) 0, zero_comp] at hδ0
  let fromBip := SSet.mayerVietorisFromBiprod R
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal wedgeOpenU)))
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal wedgeOpenV))) 1
  have : Mono fromBip := (TopCat.mayerVietoris_exact₂ R isOpen_wedgeOpenU isOpen_wedgeOpenV
    wedgeOpenU_union_wedgeOpenV 1).mono_g (hI1.eq_of_src _ _)
  have : Epi fromBip := (TopCat.mayerVietoris_exact₃ R isOpen_wedgeOpenU isOpen_wedgeOpenV
    wedgeOpenU_union_wedgeOpenV (0 + 1) 0).epi_f hδ0
  have : IsIso fromBip := isIso_of_mono_of_epi fromBip
  let HU : ModuleCat.{0} ℚ := (TopCat.toSSet.obj (TopCat.of wedgeOpenU)).homology R 1
  let HV : ModuleCat.{0} ℚ := (TopCat.toSSet.obj (TopCat.of wedgeOpenV)).homology R 1
  let eU : HU ≃ₗ[ℚ] (singularHomologyQ 1).obj (TopCat.of Circle1) :=
    (wedgeOpenUHomotopyEquivCircle.singularHomologyIso (C := ModuleCat.{0} ℚ) R 1).toLinearEquiv
  let eV : HV ≃ₗ[ℚ] (singularHomologyQ 1).obj (TopCat.of Circle1) :=
    ((singularHomologyQ 1).mapIso (TopCat.isoOfHomeo (X := TopCat.of wedgeOpenV)
      (Y := TopCat.of wedgeOpenU) wedgeOpenVHomeomorphU) ≪≫
      wedgeOpenUHomotopyEquivCircle.singularHomologyIso (C := ModuleCat.{0} ℚ) R 1).toLinearEquiv
  have : FiniteDimensional ℚ HU := Module.Finite.equiv eU.symm
  have : FiniteDimensional ℚ HV := Module.Finite.equiv eV.symm
  let eW : ((TopCat.toSSet.obj (TopCat.of TorusWedge)).homology R 1 : ModuleCat.{0} ℚ) ≃ₗ[ℚ]
      (HU × HV) := ((asIso fromBip).symm ≪≫ ModuleCat.biprodIsoProd HU HV).toLinearEquiv
  refine ⟨Module.Finite.equiv eW.symm, ?_⟩
  change Module.finrank ℚ
    ((TopCat.toSSet.obj (TopCat.of TorusWedge)).homology R 1 : ModuleCat.{0} ℚ) = 2
  rw [eW.finrank_eq, Module.finrank_prod, eU.finrank_eq, eV.finrank_eq,
    finrank_circleSingularHomology_one]
theorem isZero_wedge_singularHomology_add_two (p : ℕ) :
    IsZero ((singularHomologyQ (p + 2)).obj (TopCat.of TorusWedge)) := by
  let R := ModuleCat.of ℚ ℚ; let Xuv := TopCat.of ↥(wedgeOpenU ∩ wedgeOpenV)
  have : ContractibleSpace Xuv := contractibleSpace_wedgeOpenInter
  have hI : IsZero ((TopCat.toSSet.obj Xuv).homology R (p + 1)) :=
    TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace R Xuv (Nat.succ_ne_zero p)
  have hU : IsZero ((TopCat.toSSet.obj (TopCat.of wedgeOpenU)).homology R (p + 2)) :=
    (isZero_circleSingularHomology_add_two p).of_iso
      (wedgeOpenUHomotopyEquivCircle.singularHomologyIso R (p + 2))
  have hV : IsZero ((TopCat.toSSet.obj (TopCat.of wedgeOpenV)).homology R (p + 2)) :=
    hU.of_iso ((singularHomologyQ (p + 2)).mapIso (TopCat.isoOfHomeo wedgeOpenVHomeomorphU))
  have hB : IsZero (((TopCat.toSSet.obj (TopCat.of wedgeOpenU)).homology R (p + 2)) ⊞
      ((TopCat.toSSet.obj (TopCat.of wedgeOpenV)).homology R (p + 2))) :=
    (biprod_isZero_iff _ _).mpr ⟨hU, hV⟩
  let δ := TopCat.mayerVietorisδ R isOpen_wedgeOpenU isOpen_wedgeOpenV
    wedgeOpenU_union_wedgeOpenV (p + 2) (p + 1)
  have : Mono δ := (TopCat.mayerVietoris_exact₃ R isOpen_wedgeOpenU isOpen_wedgeOpenV
    wedgeOpenU_union_wedgeOpenV (p + 2) (p + 1)).mono_g (hB.eq_of_src _ _)
  rw [IsZero.iff_id_eq_zero]
  change 𝟙 ((TopCat.toSSet.obj (TopCat.of TorusWedge)).homology R (p + 2)) = 0
  rw [← cancel_mono δ, Category.id_comp, zero_comp, hI.eq_of_tgt δ 0]

end WedgeMayerVietoris

/-- For $t_4 \le t < t_5$, $\dim_{\mathbb{Q}} \mathrm{H}_1(S_{\le t}; \mathbb{Q}) = 2$. -/
theorem finrank_torusHeightPersistence_one_of_torusT4_le_lt_torusT5 {t : ℝ}
    (ht4 : torusT4 ≤ t) (ht5 : t < torusT5) :
    Module.finrank ℚ ((torusHeightPersistence 1).obj t) = 2 := by
  let e := ((torusSublevelHomotopyEquivWedge ht4 ht5).singularHomologyIso
    (ModuleCat.of ℚ ℚ) 1).toLinearEquiv
  rw [torusHeightPersistence_obj, e.finrank_eq, finiteDimensional_and_finrank_wedge_one.2]
theorem subsingleton_torusHeightPersistence_add_two_of_lt_torusT5 {t : ℝ} (ht5 : t < torusT5)
    (p : ℕ) : Subsingleton ((torusHeightPersistence (p + 2)).obj t) := by
  rcases lt_or_ge t torusT4 with ht4 | ht4
  · exact subsingleton_torusHeightPersistence_add_two_of_lt_torusT4 ht4 p
  · exact ModuleCat.isZero_iff_subsingleton.mp ((isZero_wedge_singularHomology_add_two p).of_iso
      ((torusSublevelHomotopyEquivWedge ht4 ht5).singularHomologyIso (ModuleCat.of ℚ ℚ) (p + 2)))
theorem torusSublevel_eq_univ {t : ℝ} (ht5 : torusT5 ≤ t) : TorusSublevel t = Set.univ :=
  eq_univ_of_forall fun p ↦ (torusHeight_le_torusT5 p).trans ht5
/-- Homeomorphism between `TorusSublevel t` and `Fin 2 → TopCat.sphere 1` for $t_5 \le t$. -/
noncomputable def torusSublevelHomeomorphTorus {t : ℝ} (ht5 : torusT5 ≤ t) :
    TorusSublevel t ≃ₜ (Fin 2 → TopCat.sphere.{0} 1) :=
  (Homeomorph.setCongr (torusSublevel_eq_univ ht5)).trans
    ((Homeomorph.Set.univ (Circle1 × Circle1)).trans torusHomeomorphPiSphere)
/-- Linear equivalence between `(torusHeightPersistence p).obj t` and torus singular homology for
$t_5 \le t$. -/
noncomputable def torusHeightPersistenceLinearEquivTorus {t : ℝ} (ht5 : torusT5 ≤ t) (p : ℕ) :
    (torusHeightPersistence p).obj t ≃ₗ[ℚ] (singularHomologyQ p).obj
        (TopCat.of (Fin 2 → TopCat.sphere.{0} 1)) :=
  ((singularHomologyQ p).mapIso
    (TopCat.isoOfHomeo (X := TopCat.of (TorusSublevel t))
      (Y := TopCat.of (Fin 2 → TopCat.sphere.{0} 1))
      (torusSublevelHomeomorphTorus ht5))).toLinearEquiv
theorem finrank_torusHeightPersistence_of_torusT5_le {t : ℝ} (ht5 : torusT5 ≤ t) (p : ℕ) :
    Module.finrank ℚ ((torusHeightPersistence p).obj t) = Nat.choose 2 p := by
  rw [(torusHeightPersistenceLinearEquivTorus ht5 p).finrank_eq,
    ModuleCat.finrank_singularHomology_torus]
  have hcard : Nat.card (Fin 2) = 2 := by simp
  rw [hcard, Module.finrank_self ℚ, mul_one]
/-- For $t_5 \le t$, $\dim_{\mathbb{Q}} \mathrm{H}_1(S_{\le t}; \mathbb{Q}) = 2$. -/
theorem finrank_torusHeightPersistence_one_of_torusT5_le {t : ℝ} (ht5 : torusT5 ≤ t) :
    Module.finrank ℚ ((torusHeightPersistence 1).obj t) = 2 := by
  simpa using finrank_torusHeightPersistence_of_torusT5_le ht5 1
/-- For $t_5 \le t$, $\dim_{\mathbb{Q}} \mathrm{H}_2(S_{\le t}; \mathbb{Q}) = 1$. -/
theorem finrank_torusHeightPersistence_two_of_torusT5_le {t : ℝ} (ht5 : torusT5 ≤ t) :
    Module.finrank ℚ ((torusHeightPersistence 2).obj t) = 1 := by
  simpa using finrank_torusHeightPersistence_of_torusT5_le ht5 2

private theorem pathConnectedSpace_of_homotopyEquiv {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [PathConnectedSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) :
    PathConnectedSpace X := by
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Y); obtain ⟨H⟩ := e.left_inv
  have hpt (x : X) : Joined (e.invFun (e.toFun x)) x :=
    ⟨{ toFun := fun τ ↦ H (τ, x)
       continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
       source' := H.map_zero_left x
       target' := H.map_one_left x }⟩
  exact PathConnectedSpace.mk ⟨e.invFun y₀⟩ fun x₁ x₂ ↦
    (hpt x₁).symm.trans (((PathConnectedSpace.joined (e.toFun x₁) (e.toFun x₂)).map
      e.invFun.continuous).trans (hpt x₂))
private instance instPathConnectedSpaceTorusWedge : PathConnectedSpace TorusWedge := by
  let w₀ : TorusWedge := ⟨(southPole, southPole), Or.inl rfl⟩
  have hjoin (w : TorusWedge) : Joined w w₀ := by
    rcases w.2 with h1 | h2
    · obtain ⟨p⟩ := PathConnectedSpace.joined w.1.2 southPole
      exact ⟨{ toFun := fun τ ↦ ⟨(southPole, p τ), Or.inl rfl⟩,
               continuous_toFun := (continuous_const.prodMk p.continuous).subtype_mk _,
               source' := Subtype.ext (Prod.ext h1.symm p.source),
               target' := Subtype.ext (Prod.ext rfl p.target) }⟩
    · obtain ⟨p⟩ := PathConnectedSpace.joined w.1.1 southPole
      exact ⟨{ toFun := fun τ ↦ ⟨(p τ, southPole), Or.inr rfl⟩,
               continuous_toFun := (p.continuous.prodMk continuous_const).subtype_mk _,
               source' := Subtype.ext (Prod.ext p.source h2.symm),
               target' := Subtype.ext (Prod.ext p.target rfl) }⟩
  exact PathConnectedSpace.mk ⟨w₀⟩ fun u v ↦ (hjoin u).trans (hjoin v).symm

/-- For every $t \ge t_0 = -3$, `TorusSublevel t` is nonempty and path-connected. -/
theorem pathConnectedSpace_torusSublevel {t : ℝ} (ht0 : torusT0 ≤ t) :
    PathConnectedSpace (TorusSublevel t) := by
  rcases lt_or_ge t torusT2 with ht2 | ht2
  · have := contractibleSpace_torusSublevel ht0 ht2; infer_instance
  · rcases lt_or_ge t torusT4 with ht4 | ht4
    · exact pathConnectedSpace_of_homotopyEquiv (torusSublevelHomotopyEquivCircle ht2 ht4)
    · rcases lt_or_ge t torusT5 with ht5 | ht5
      · exact pathConnectedSpace_of_homotopyEquiv (torusSublevelHomotopyEquivWedge ht4 ht5)
      · exact pathConnectedSpace_of_homotopyEquiv ((Homeomorph.setCongr
          (torusSublevel_eq_univ ht5)).trans (Homeomorph.Set.univ _)).toHomotopyEquiv
theorem finrank_torusHeightPersistence_zero {t : ℝ} (ht : torusT0 ≤ t) :
    Module.finrank ℚ ((torusHeightPersistence 0).obj t) = 1 := by
  have : PathConnectedSpace (TopCat.of (TorusSublevel t)) := pathConnectedSpace_torusSublevel ht
  let e :=
    (asIso ((TopCat.of (TorusSublevel t)).singularHomology₀ε (ModuleCat.of ℚ ℚ))).toLinearEquiv
  rw [torusHeightPersistence_obj, e.finrank_eq]; exact Module.finrank_self ℚ
theorem isIso_torusHeightPersistence_zero_map {s t : ℝ} (hs : torusT0 ≤ s) (hst : s ≤ t) :
    IsIso ((torusHeightPersistence 0).map (homOfLE hst)) := by
  let R := ModuleCat.of ℚ ℚ
  let Xs := TopCat.of (TorusSublevel s); let Xt := TopCat.of (TorusSublevel t)
  have : PathConnectedSpace Xs := pathConnectedSpace_torusSublevel hs
  have : PathConnectedSpace Xt := pathConnectedSpace_torusSublevel (hs.trans hst)
  let φ : Xs ⟶ Xt := (TauCeti.sublevelPair torusHeight hst).map
  have hε : (singularHomologyQ 0).map φ ≫ Xt.singularHomology₀ε R = Xs.singularHomology₀ε R :=
    TauCeti.singularHomologyMap_singularHomology₀ε R φ
  have : IsIso ((singularHomologyQ 0).map φ ≫ Xt.singularHomology₀ε R) := by rw [hε]; infer_instance
  exact IsIso.of_isIso_comp_right ((singularHomologyQ 0).map φ) (Xt.singularHomology₀ε R)

/-- Every object `(torusHeightPersistence p).obj t` is finite-dimensional over $\mathbb{Q}$. -/
instance instFiniteDimensionalTorusHeightPersistence (p : ℕ) (t : ℝ) :
    FiniteDimensional ℚ ((torusHeightPersistence p).obj t) := by
  rcases p with _ | p
  · rcases lt_or_ge t torusT0 with ht0 | ht0
    · have := subsingleton_torusHeightPersistence_of_lt_torusT0 ht0 0; exact Module.Finite.of_finite
    · have : PathConnectedSpace (TopCat.of (TorusSublevel t)) :=
        pathConnectedSpace_torusSublevel ht0
      exact Module.Finite.equiv (asIso ((TopCat.of (TorusSublevel t)).singularHomology₀ε
        (ModuleCat.of ℚ ℚ))).symm.toLinearEquiv
  · rcases lt_or_ge t torusT2 with ht2 | ht2
    · have := subsingleton_torusHeightPersistence_succ_of_lt_torusT2 ht2 p
      exact Module.Finite.of_finite
    · rcases lt_or_ge t torusT4 with ht4 | ht4
      · change FiniteDimensional ℚ ((singularHomologyQ (p + 1)).obj (TopCat.of (TorusSublevel t)))
        exact Module.Finite.equiv ((torusSublevelHomotopyEquivCircle ht2 ht4).singularHomologyIso
          (ModuleCat.of ℚ ℚ) (p + 1)).symm.toLinearEquiv
      · rcases lt_or_ge t torusT5 with ht5 | ht5
        · rcases p with _ | p
          · have := finiteDimensional_and_finrank_wedge_one.1
            change FiniteDimensional ℚ ((singularHomologyQ 1).obj (TopCat.of (TorusSublevel t)))
            exact Module.Finite.equiv ((torusSublevelHomotopyEquivWedge ht4 ht5).singularHomologyIso
              (ModuleCat.of ℚ ℚ) 1).symm.toLinearEquiv
          · have := subsingleton_torusHeightPersistence_add_two_of_lt_torusT5 ht5 p
            exact Module.Finite.of_finite
        · exact Module.Finite.equiv (torusHeightPersistenceLinearEquivTorus ht5 (p + 1)).symm
theorem subsingleton_torusHeightPersistence_add_three (t : ℝ) (p : ℕ) :
    Subsingleton ((torusHeightPersistence (p + 3)).obj t) := by
  rcases lt_or_ge t torusT5 with ht5 | ht5
  · exact subsingleton_torusHeightPersistence_add_two_of_lt_torusT5 ht5 (p + 1)
  · rw [← Module.finrank_zero_iff (R := ℚ),
      finrank_torusHeightPersistence_of_torusT5_le ht5 (p + 3)]
    exact Nat.choose_eq_zero_of_lt (by omega)
theorem isIso_torusHeightPersistence_map_of_torusT5_le {s t : ℝ} (hs5 : torusT5 ≤ s)
    (hst : s ≤ t) (p : ℕ) : IsIso ((torusHeightPersistence p).map (homOfLE hst)) := by
  let e : TorusSublevel s ≃ₜ TorusSublevel t :=
    { toFun := ContinuousMap.inclusion (TauCeti.sublevel_mono torusHeight hst)
      invFun := fun q ↦ ⟨q.1, (torusHeight_le_torusT5 q.1).trans hs5⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        (ContinuousMap.inclusion (TauCeti.sublevel_mono torusHeight hst)).continuous
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  have hmap : (torusHeightPersistence p).map (homOfLE hst) =
      ((singularHomologyQ p).mapIso (TopCat.isoOfHomeo (X := TopCat.of (TorusSublevel s))
        (Y := TopCat.of (TorusSublevel t)) e)).hom := rfl
  rw [hmap]
  exact Iso.isIso_hom _

end Papers.arxiv_2208_01450
