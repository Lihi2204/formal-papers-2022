module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Richard Evan Schwartz, "Trisecting the 9-vertex complex projective plane", arXiv:2205.00595 (v1),
https://arxiv.org/abs/2205.00595v1. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2205_00595.SmoothTrisection
public import Papers.arxiv_2205_00595.ComplexSubdivision

/-!
# Affine Hexagonal Torus Map $|T^2_7| \simeq_t \overline{H}$ and $h_{147}$

Extraction of the hexagonal plane symmetries, the coherent affine lift of the $7$-vertex torus
$T^2_7$, the piecewise-linear homeomorphism `torus7HomeomorphHexTorus : |T²₇| ≃ₜ HexTorus`,
and the composite identification `h147 : B₁₄₇ ≃ₜ β₁₄₇` from Sections 5–6 of Richard Evan Schwartz,
*Trisecting the 9-vertex complex projective plane* (`arXiv:2205.00595v1`, lines 569–581, 612–614,
688–699).

## Main definitions

* `sigmaHex`, `sigmaHexTorus`: cyclic coordinate-shift symmetries on `hexPlane` and `HexTorus`.
* `p2Hex`, `w2Hex`, `u1Hex`, `u2Hex`, `fromU1U2`: lattice basis `(p₂, w₂)` and dual coordinates.
* `torus7Facet`, `torus7Lift`, `torus7ToHexTorus`, `hexPlaneToTorus7`, `hexTorusToTorus7`:
  coherent affine barycentric lift and explicit piecewise-linear inverse maps on `|T²₇|`.
* `torus7HomeomorphHexTorus`, `b147HomeomorphHexTorus`, `h147`: affine torus homeomorphisms
  `|T²₇| ≃ₜ HexTorus`, `B₁₄₇ ≃ₜ HexTorus`, and `h₁₄₇ : B₁₄₇ ≃ₜ β₁₄₇`.

## Main results

* `torus7ToHexTorus_hexTorusToTorus7`, `hexTorusToTorus7_torus7ToHexTorus`: two-sided inverse
  identities establishing `torus7HomeomorphHexTorus`.
* `torus7Lift_diff_eucl_norm_sq`: Euclidean squared norm of affine differences on each facet of
  `torus7` equals `(3 / 7) * ∑ k, (x'.1 k - y'.1 k) ^ 2`.
* `hexLattice_eucl_norm_sq_ge_six`: nonzero vectors in `hexLattice` have Euclidean norm squared
  at least `6`.
-/

public section

namespace Papers.arxiv_2205_00595.FlatTorusIsometry

open Metric Set Function Topology TauCeti TauCeti.ComplexProjectiveSpace
open Papers.arxiv_2205_00595.ComplexProjectiveTrisection
open Papers.arxiv_2205_00595.CP2Nine

noncomputable section

/-! ### 1. Hexagonal Plane Symmetries and the Lattice Coordinate `p₂` -/

instance instModuleHexPlane : Module ℝ hexPlane :=
  inferInstanceAs (Module ℝ hexPlaneSubmodule)

theorem coe_hexPlane_smul (c : ℝ) (x : hexPlane) :
    ((c • x : hexPlane) : Fin 3 → ℝ) = c • x.1 := rfl

/-- Cyclic coordinate-shift automorphism `Σ : ℝ³₀ →+ ℝ³₀`, `(x₀, x₁, x₂) ↦ (x₂, x₀, x₁)`. -/
@[expose] def sigmaHex : hexPlane →+ hexPlane where
  toFun x := ⟨fun i ↦ x.1 (i - 1), by
    have hx : x.1 0 + x.1 1 + x.1 2 = 0 := x.2
    change x.1 2 + x.1 0 + x.1 1 = 0; linarith⟩
  map_zero' := Subtype.ext (funext fun _ ↦ rfl)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ rfl)
@[simp] theorem sigmaHex_apply (x : hexPlane) (i : Fin 3) : (sigmaHex x).1 i = x.1 (i - 1) := rfl
theorem sigmaHex_smul (c : ℝ) (x : hexPlane) : sigmaHex (c • x) = c • sigmaHex x :=
  Subtype.ext (funext fun _ ↦ rfl)
theorem sigmaHex_hexGen1 : sigmaHex hexGen1 = hexGen2 := by
  rw [hexGen1_def, hexGen2_def]; ext i; fin_cases i <;> simp [sigmaHex]
theorem sigmaHex_hexGen2 : sigmaHex hexGen2 = hexGen3 := by
  rw [hexGen2_def, hexGen3_def]; ext i; fin_cases i <;> simp [sigmaHex]
theorem sigmaHex_mem_hexLattice {v : hexPlane} (hv : v ∈ hexLattice) :
    sigmaHex v ∈ hexLattice := by
  obtain ⟨a, b, rfl⟩ := (mem_hexLattice_iff v).1 hv
  rw [map_add, map_zsmul, map_zsmul, sigmaHex_hexGen1, sigmaHex_hexGen2]
  exact add_mem (zsmul_mem hexGen2_mem_hexLattice a) (zsmul_mem hexGen3_mem_hexLattice b)
/-- Induced cyclic shift `Σ : HexTorus →+ HexTorus`. -/
@[expose] def sigmaHexTorus : HexTorus →+ HexTorus :=
  QuotientAddGroup.map hexLattice hexLattice sigmaHex fun _ hv ↦ sigmaHex_mem_hexLattice hv

@[simp] theorem sigmaHexTorus_mk (x : hexPlane) :
    sigmaHexTorus (QuotientAddGroup.mk x) = QuotientAddGroup.mk (sigmaHex x) := rfl

theorem hexTorusHomeomorphBeta147_sigmaHexTorus (q : HexTorus) :
    (hexTorusHomeomorphBeta147 (sigmaHexTorus q) : ComplexProjectiveSpace 2) =
      sigmaComplex (hexTorusHomeomorphBeta147 q) := by
  induction q using QuotientAddGroup.induction_on with | _ x => ?_
  rw [sigmaHexTorus_mk, coe_hexTorusHomeomorphBeta147_mk, coe_hexTorusHomeomorphBeta147_mk]
  exact (hexMap_shift x).symm

theorem hexTorusHomeomorphBeta147_neg (q : HexTorus) :
    (hexTorusHomeomorphBeta147 (-q) : ComplexProjectiveSpace 2) =
      tauComplex (hexTorusHomeomorphBeta147 q) := by
  induction q using QuotientAddGroup.induction_on with | _ x => ?_
  rw [← QuotientAddGroup.mk_neg, coe_hexTorusHomeomorphBeta147_mk,
    coe_hexTorusHomeomorphBeta147_mk]
  exact (hexMap_neg x).symm

/-- Lattice coordinate `p₂ = (-1, 5, -4)/7 ∈ ℝ³₀` corresponding to vertex `2` (`CP2paper.tex`
line 697). -/
@[expose] def p2Hex : hexPlane := ⟨![-1 / 7, 5 / 7, -4 / 7], by norm_num [mem_hexPlane_iff]⟩

/-- Companion basis vector `w₂ = 2 p₂ - (-1, 2, -1) = (5, -4, -1)/7 ∈ ℝ³₀`. -/
@[expose] def w2Hex : hexPlane := ⟨![5 / 7, -4 / 7, -1 / 7], by norm_num [mem_hexPlane_iff]⟩

/-- Verification of `2 p₂ - Σ²(p₂) = (-1, 2, -1)` (`CP2paper.tex` line 699). -/
theorem two_smul_p2Hex_sub_sigmaHex_sq :
    (2 : ℤ) • p2Hex - sigmaHex (sigmaHex p2Hex) =
      ⟨![-1, 2, -1], by norm_num [mem_hexPlane_iff]⟩ := by
  ext i; fin_cases i <;>
    dsimp [p2Hex, sigmaHex, coe_hexPlane_sub, coe_hexPlane_zsmul] <;> norm_num

theorem four_smul_p2Hex_sub_sigmaHex :
    (4 : ℤ) • p2Hex - sigmaHex p2Hex = hexGen1 + (2 : ℤ) • hexGen2 := by
  rw [hexGen1_def, hexGen2_def]; ext i; fin_cases i <;>
    simp [p2Hex, sigmaHex, coe_hexPlane_add, coe_hexPlane_sub, coe_hexPlane_zsmul] <;> norm_num

theorem seven_smul_p2Hex_eq : (7 : ℤ) • p2Hex = hexGen1 + (3 : ℤ) • hexGen2 := by
  rw [hexGen1_def, hexGen2_def]; ext i; fin_cases i <;> norm_num [p2Hex]

theorem seven_smul_p2Hex_mem_hexLattice : (7 : ℤ) • p2Hex ∈ hexLattice := by
  rw [seven_smul_p2Hex_eq]
  exact add_mem hexGen1_mem_hexLattice (zsmul_mem hexGen2_mem_hexLattice 3)

theorem w2Hex_sub_two_smul_p2Hex : w2Hex - (2 : ℤ) • p2Hex = -hexGen2 := by
  rw [hexGen2_def]; ext i; fin_cases i <;> norm_num [w2Hex, p2Hex]

theorem w2Hex_sub_two_smul_p2Hex_mem_hexLattice : w2Hex - (2 : ℤ) • p2Hex ∈ hexLattice := by
  rw [w2Hex_sub_two_smul_p2Hex]; exact neg_mem hexGen2_mem_hexLattice

theorem p2Hex_eucl_norm_sq : ‖WithLp.toLp 2 p2Hex.1‖ ^ 2 = 6 / 7 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; norm_num [p2Hex]

theorem w2Hex_eucl_norm_sq : ‖WithLp.toLp 2 w2Hex.1‖ ^ 2 = 6 / 7 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; norm_num [w2Hex]

theorem p2Hex_add_w2Hex_eucl_norm_sq : ‖WithLp.toLp 2 (p2Hex + w2Hex).1‖ ^ 2 = 6 / 7 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [p2Hex, w2Hex]; norm_num

/-! ### 2. Affine Barycentric Homeomorphism `|T²₇| ≃ₜ HexTorus` and `h₁₄₇ : B₁₄₇ ≃ₜ β₁₄₇` -/

/-- Canonical projection `ℤ → Fin 7` via Euclidean remainder mod `7`. -/
@[expose] def intToFin7 (z : ℤ) : Fin 7 := ⟨(z % 7).toNat, by omega⟩

theorem intToFin7_add (a b : ℤ) : intToFin7 (a + b) = intToFin7 a + intToFin7 b := by
  ext; simp only [intToFin7, Fin.val_add]; omega
theorem intToFin7_sub (a b : ℤ) : intToFin7 (a - b) = intToFin7 a - intToFin7 b := by
  ext; simp only [intToFin7, Fin.val_sub]; omega
theorem intToFin7_two_mul (a : ℤ) : intToFin7 (2 * a) = 2 * intToFin7 a := by
  ext; simp only [intToFin7, Fin.val_mul]; omega
theorem intToFin7_val (k : Fin 7) : intToFin7 (k.val : ℤ) = k := by
  ext; simp only [intToFin7]; omega
theorem intToFin7_add_seven_mul (a k : ℤ) : intToFin7 (a + 7 * k) = intToFin7 a := by
  ext; simp only [intToFin7]; omega
theorem intToFin7_eq_zero_iff (z : ℤ) : intToFin7 z = 0 ↔ z % 7 = 0 := by
  simp only [intToFin7, Fin.ext_iff, Fin.val_zero]; omega

theorem fin7_ne_add_one (k : Fin 7) : k ≠ k + 1 := by revert k; decide
theorem fin7_ne_add_two (k : Fin 7) : k ≠ k + 2 := by revert k; decide
theorem fin7_ne_add_three (k : Fin 7) : k ≠ k + 3 := by revert k; decide
theorem fin7_add_one_ne_add_three (k : Fin 7) : k + 1 ≠ k + 3 := by revert k; decide
theorem fin7_add_two_ne_add_three (k : Fin 7) : k + 2 ≠ k + 3 := by revert k; decide
private lemma fin7_add_three_eq_one_two (k : Fin 7) : k + 3 = k + 1 + 2 := by revert k; decide
private lemma fin7_add_three_eq_two_one (k : Fin 7) : k + 3 = k + 2 + 1 := by revert k; decide

/-- First coordinate `u₁` in the `(p₂, w₂)` basis of `hexPlane`. -/
@[expose] def u1Hex (x : hexPlane) : ℝ := (4 * x.1 0 + 5 * x.1 1) / 3

/-- Second coordinate `u₂` in the `(p₂, w₂)` basis of `hexPlane`. -/
@[expose] def u2Hex (x : hexPlane) : ℝ := (5 * x.1 0 + x.1 1) / 3

/-- Linear parameterization `ℝ × ℝ → hexPlane` in the `(p₂, w₂)` basis. -/
@[expose] def fromU1U2 (u₁ u₂ : ℝ) : hexPlane := u₁ • p2Hex + u₂ • w2Hex

/-- Additivity of the basis coordinate `u1Hex`. -/
theorem u1Hex_add (x y : hexPlane) : u1Hex (x + y) = u1Hex x + u1Hex y := by
  simp [u1Hex]; ring

/-- Scalar homogeneity of the basis coordinate `u1Hex`. -/
theorem u1Hex_smul (c : ℝ) (x : hexPlane) : u1Hex (c • x) = c * u1Hex x := by
  simp [u1Hex, coe_hexPlane_smul]; ring

/-- Additivity of the basis coordinate `u2Hex`. -/
theorem u2Hex_add (x y : hexPlane) : u2Hex (x + y) = u2Hex x + u2Hex y := by
  simp [u2Hex]; ring

/-- Scalar homogeneity of the basis coordinate `u2Hex`. -/
theorem u2Hex_smul (c : ℝ) (x : hexPlane) : u2Hex (c • x) = c * u2Hex x := by
  simp [u2Hex, coe_hexPlane_smul]; ring

theorem fromU1U2_u1Hex_u2Hex (x : hexPlane) : fromU1U2 (u1Hex x) (u2Hex x) = x := by
  have hx : x.1 0 + x.1 1 + x.1 2 = 0 := x.2
  ext i; fin_cases i <;>
    simp [fromU1U2, u1Hex, u2Hex, p2Hex, w2Hex, coe_hexPlane_add, coe_hexPlane_smul,
      Pi.add_apply, smul_eq_mul] <;> linarith

theorem u1Hex_fromU1U2 (u₁ u₂ : ℝ) : u1Hex (fromU1U2 u₁ u₂) = u₁ := by
  simp [u1Hex, fromU1U2, p2Hex, w2Hex, coe_hexPlane_add, coe_hexPlane_smul,
    Pi.add_apply, smul_eq_mul]; ring

theorem u2Hex_fromU1U2 (u₁ u₂ : ℝ) : u2Hex (fromU1U2 u₁ u₂) = u₂ := by
  simp [u2Hex, fromU1U2, p2Hex, w2Hex, coe_hexPlane_add, coe_hexPlane_smul,
    Pi.add_apply, smul_eq_mul]; ring

theorem sigmaHex_fromU1U2 (u₁ u₂ : ℝ) :
    sigmaHex (fromU1U2 u₁ u₂) = fromU1U2 (-u₁ + u₂) (-u₁) := by
  ext i; fin_cases i <;>
    simp [sigmaHex_apply, fromU1U2, p2Hex, w2Hex, coe_hexPlane_add, coe_hexPlane_smul,
      Pi.add_apply, smul_eq_mul] <;> ring

theorem fromU1U2_int_mem_hexLattice {m n : ℤ}
    (h : intToFin7 m + 2 * intToFin7 n = 0) : fromU1U2 m n ∈ hexLattice := by
  have hmod : (m + 2 * n) % 7 = 0 := by
    rw [← intToFin7_eq_zero_iff, intToFin7_add, intToFin7_two_mul]; exact h
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hmod
  have hkR : (m : ℝ) + 2 * (n : ℝ) = 7 * (k : ℝ) := by exact_mod_cast hk
  have heq : fromU1U2 m n = k • ((7 : ℤ) • p2Hex) + n • (w2Hex - (2 : ℤ) • p2Hex) := by
    ext i; fin_cases i
    · simp [fromU1U2, p2Hex, w2Hex, coe_hexPlane_add, coe_hexPlane_sub, coe_hexPlane_smul,
        coe_hexPlane_zsmul]; linear_combination (-1 / 7 : ℝ) * hkR
    · simp [fromU1U2, p2Hex, w2Hex, coe_hexPlane_add, coe_hexPlane_sub, coe_hexPlane_smul,
        coe_hexPlane_zsmul]; linear_combination (5 / 7 : ℝ) * hkR
    · simp [fromU1U2, p2Hex, w2Hex, coe_hexPlane_add, coe_hexPlane_sub, coe_hexPlane_smul,
        coe_hexPlane_zsmul]; linear_combination (-4 / 7 : ℝ) * hkR
  rw [heq]
  exact add_mem (zsmul_mem seven_smul_p2Hex_mem_hexLattice k)
    (zsmul_mem w2Hex_sub_two_smul_p2Hex_mem_hexLattice n)

/-- The `14` triangles of `torus7` indexed by `Fin 7 × Bool`:
`(i, false) ↦ {i, i + 1, i + 3}` and `(i, true) ↦ {i, i + 2, i + 3}`. -/
@[expose] def torus7Facet (p : Fin 7 × Bool) : Finset (Fin 7) :=
  if p.2 then {p.1, p.1 + 2, p.1 + 3} else {p.1, p.1 + 1, p.1 + 3}

theorem torus7Facet_mem (p : Fin 7 × Bool) : torus7Facet p ∈ torus7 := by
  rcases p with ⟨i, b⟩
  cases b <;> refine ⟨by simp [torus7Facet], _, Finset.mem_biUnion.mpr
    ⟨i, Finset.mem_univ i, ?_⟩, Finset.Subset.rfl⟩ <;> simp [torus7Facet]

/-- Every simplex of `torus7` is contained in some facet `torus7Facet p` anchored at `p.1`. -/
theorem exists_torus7Facet_anchor {σ : Finset (Fin 7)} (hσ : σ ∈ torus7) :
    ∃ p : Fin 7 × Bool, σ ⊆ torus7Facet p ∧ p.1 ∈ σ := by
  obtain ⟨hne, t, ht, hsub⟩ := mem_torus7_iff.1 hσ
  rcases Finset.mem_biUnion.1 ht with ⟨i, -, ht_i⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht_i
  rcases ht_i with rfl | rfl
  · by_cases hi : i ∈ σ
    · exact ⟨(i, false), hsub, hi⟩
    · by_cases hi1 : i + 1 ∈ σ
      · refine ⟨(i + 1, true), fun x hx ↦ ?_, hi1⟩
        have hx' := hsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with rfl | rfl | rfl
        · exact absurd hx hi
        · simp [torus7Facet]
        · have heq : i + 3 = (i + 1) + 2 := (add_assoc i 1 2).symm
          rw [heq]; simp [torus7Facet]
      · obtain ⟨x, hx⟩ := hne
        have hx' := hsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with rfl | rfl | rfl
        · exact absurd hx hi
        · exact absurd hx hi1
        · refine ⟨(i + 3, false), fun y hy ↦ ?_, hx⟩
          have hy' := hsub hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
          rcases hy' with rfl | rfl | rfl
          · exact absurd hy hi
          · exact absurd hy hi1
          · simp [torus7Facet]
  · by_cases hi : i ∈ σ
    · exact ⟨(i, true), hsub, hi⟩
    · by_cases hi2 : i + 2 ∈ σ
      · refine ⟨(i + 2, false), fun x hx ↦ ?_, hi2⟩
        have hx' := hsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with rfl | rfl | rfl
        · exact absurd hx hi
        · simp [torus7Facet]
        · have heq : i + 3 = (i + 2) + 1 := (add_assoc i 2 1).symm
          rw [heq]; simp [torus7Facet]
      · obtain ⟨x, hx⟩ := hne
        have hx' := hsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with rfl | rfl | rfl
        · exact absurd hx hi
        · exact absurd hx hi2
        · refine ⟨(i + 3, false), fun y hy ↦ ?_, hx⟩
          have hy' := hsub hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
          rcases hy' with rfl | rfl | rfl
          · exact absurd hy hi
          · exact absurd hy hi2
          · simp [torus7Facet]

/-- Integer `p₂`-coordinate of the coherent lift of `v` in facet `p`. -/
@[expose] def u1Lift (p : Fin 7 × Bool) (v : Fin 7) : ℤ :=
  if p.2 then
    if v = p.1 then p.1.val else if v = p.1 + 2 then p.1.val
    else if v = p.1 + 3 then p.1.val + 1 else v.val
  else
    if v = p.1 then p.1.val else if v = p.1 + 1 then p.1.val + 1
    else if v = p.1 + 3 then p.1.val + 1 else v.val

/-- Integer `w₂`-coordinate of the coherent lift of `v` in facet `p`. -/
@[expose] def u2Lift (p : Fin 7 × Bool) (v : Fin 7) : ℤ :=
  if p.2 then
    if v = p.1 then 0 else if v = p.1 + 2 then 1 else if v = p.1 + 3 then 1 else 0
  else
    if v = p.1 then 0 else if v = p.1 + 1 then 0 else if v = p.1 + 3 then 1 else 0

/-- Coherent affine lift of the vertices of facet `p : Fin 7 × Bool` into `hexPlane`. -/
@[expose] def torus7Lift (p : Fin 7 × Bool) (v : Fin 7) : hexPlane :=
  fromU1U2 (u1Lift p v) (u2Lift p v)

private lemma u1Lift_add_two_u2Lift (p : Fin 7 × Bool) {v : Fin 7} (hv : v ∈ torus7Facet p) :
    intToFin7 (u1Lift p v) + 2 * intToFin7 (u2Lift p v) = v := by
  revert p v hv; decide

private lemma uLift_sub_const (p₁ p₂ : Fin 7 × Bool) {v w : Fin 7}
    (hv1 : v ∈ torus7Facet p₁) (hv2 : v ∈ torus7Facet p₂)
    (hw1 : w ∈ torus7Facet p₁) (hw2 : w ∈ torus7Facet p₂) :
    (u1Lift p₁ v - u1Lift p₂ v) - (u1Lift p₁ w - u1Lift p₂ w) = 0 ∧
      (u2Lift p₁ v - u2Lift p₂ v) - (u2Lift p₁ w - u2Lift p₂ w) = 0 := by
  revert p₁ p₂ v w hv1 hv2 hw1 hw2; decide

theorem torus7Lift_mk_eq (p : Fin 7 × Bool) {v : Fin 7} (hv : v ∈ torus7Facet p) :
    (QuotientAddGroup.mk (torus7Lift p v) : HexTorus) =
      QuotientAddGroup.mk ((v.val : ℤ) • p2Hex) := by
  rw [QuotientAddGroup.eq, neg_add_eq_sub, ← neg_sub, hexLattice.neg_mem_iff]
  have hmod : intToFin7 (u1Lift p v - (v.val : ℤ)) + 2 * intToFin7 (u2Lift p v) = 0 := by
    rw [intToFin7_sub, intToFin7_val]
    calc intToFin7 (u1Lift p v) - v + 2 * intToFin7 (u2Lift p v)
        = (intToFin7 (u1Lift p v) + 2 * intToFin7 (u2Lift p v)) - v := by abel
      _ = 0 := sub_eq_zero.2 (u1Lift_add_two_u2Lift p hv)
  have hlat := fromU1U2_int_mem_hexLattice hmod
  have heq : torus7Lift p v - (v.val : ℤ) • p2Hex =
      fromU1U2 ((u1Lift p v - (v.val : ℤ) : ℤ) : ℝ) ((u2Lift p v : ℤ) : ℝ) := by
    simp only [torus7Lift, fromU1U2, Int.cast_sub, Int.cast_natCast, sub_smul]; module
  rwa [heq]

theorem torus7Lift_sub_const (p₁ p₂ : Fin 7 × Bool) {v w : Fin 7}
    (hv1 : v ∈ torus7Facet p₁) (hv2 : v ∈ torus7Facet p₂)
    (hw1 : w ∈ torus7Facet p₁) (hw2 : w ∈ torus7Facet p₂) :
    (torus7Lift p₁ v - torus7Lift p₂ v) - (torus7Lift p₁ w - torus7Lift p₂ w) = 0 ∧
      torus7Lift p₁ v - torus7Lift p₂ v ∈ hexLattice := by
  refine ⟨?_, ?_⟩
  · obtain ⟨h1, h2⟩ := uLift_sub_const p₁ p₂ hv1 hv2 hw1 hw2
    have h1' : ((u1Lift p₁ v - u1Lift p₂ v : ℤ) : ℝ) = (u1Lift p₁ w - u1Lift p₂ w : ℤ) := by
      exact_mod_cast sub_eq_zero.1 h1
    have h2' : ((u2Lift p₁ v - u2Lift p₂ v : ℤ) : ℝ) = (u2Lift p₁ w - u2Lift p₂ w : ℤ) := by
      exact_mod_cast sub_eq_zero.1 h2
    simp only [Int.cast_sub] at h1' h2'
    calc (torus7Lift p₁ v - torus7Lift p₂ v) - (torus7Lift p₁ w - torus7Lift p₂ w)
        = ((u1Lift p₁ v : ℝ) - u1Lift p₂ v) • p2Hex +
            ((u2Lift p₁ v : ℝ) - u2Lift p₂ v) • w2Hex -
            (((u1Lift p₁ w : ℝ) - u1Lift p₂ w) • p2Hex +
            ((u2Lift p₁ w : ℝ) - u2Lift p₂ w) • w2Hex) := by
          simp only [torus7Lift, fromU1U2, sub_smul]; abel
      _ = 0 := by rw [h1', h2', sub_self]
  · have hmk : (QuotientAddGroup.mk (torus7Lift p₁ v) : HexTorus) =
        QuotientAddGroup.mk (torus7Lift p₂ v) := by
      rw [torus7Lift_mk_eq p₁ hv1, torus7Lift_mk_eq p₂ hv2]
    have h := QuotientAddGroup.eq.1 hmk
    rwa [neg_add_eq_sub, ← neg_sub, hexLattice.neg_mem_iff] at h

theorem realization_support_nonempty (x : AbstractSimplicialComplex.Realization torus7) :
    x.1.support.Nonempty :=
  Finsupp.support_nonempty_iff.2 fun h0 ↦ by
    have hs : ∑ i ∈ x.1.support, x.1 i = 1 :=
      AbstractSimplicialComplex.Realization.sum_eq_one torus7 x
    rw [h0] at hs; simp at hs

theorem sum_facet_eq_sum_support {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (x : AbstractSimplicialComplex.Realization torus7) {p : Fin 7 × Bool}
    (hp : x.1.support ⊆ torus7Facet p) (f : Fin 7 → M) :
    ∑ v ∈ torus7Facet p, x.1 v • f v = ∑ v ∈ x.1.support, x.1 v • f v :=
  (Finset.sum_subset hp fun v _ hvn ↦ by simp [Finsupp.notMem_support_iff.1 hvn]).symm

private lemma affineLift_mk_eq_of_subset
    {x : AbstractSimplicialComplex.Realization torus7} {p₁ p₂ : Fin 7 × Bool}
    (h1 : x.1.support ⊆ torus7Facet p₁) (h2 : x.1.support ⊆ torus7Facet p₂) :
    (QuotientAddGroup.mk (∑ v ∈ torus7Facet p₁, x.1 v • torus7Lift p₁ v) : HexTorus) =
      QuotientAddGroup.mk (∑ v ∈ torus7Facet p₂, x.1 v • torus7Lift p₂ v) := by
  obtain ⟨v₀, hv₀⟩ := realization_support_nonempty x
  let d : hexPlane := torus7Lift p₁ v₀ - torus7Lift p₂ v₀
  have hd_mem : d ∈ hexLattice :=
    (torus7Lift_sub_const p₁ p₂ (h1 hv₀) (h2 hv₀) (h1 hv₀) (h2 hv₀)).2
  have hsum1 : ∑ i ∈ x.1.support, x.1 i = 1 :=
    AbstractSimplicialComplex.Realization.sum_eq_one torus7 x
  have hdiff : ∑ v ∈ x.1.support, x.1 v • torus7Lift p₁ v -
      ∑ v ∈ x.1.support, x.1 v • torus7Lift p₂ v = d := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ v ∈ x.1.support,
        x.1 v • torus7Lift p₁ v - x.1 v • torus7Lift p₂ v = x.1 v • d := fun v hv ↦ by
      rw [← smul_sub, sub_eq_zero.1
        (torus7Lift_sub_const p₁ p₂ (h1 hv) (h2 hv) (h1 hv₀) (h2 hv₀)).1]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, hsum1, one_smul]
  rw [sum_facet_eq_sum_support x h1, sum_facet_eq_sum_support x h2, QuotientAddGroup.eq,
    neg_add_eq_sub, ← neg_sub, hexLattice.neg_mem_iff, hdiff]
  exact hd_mem

/-- Canonical facet choice containing the support of `x : Realization torus7`. -/
@[expose] def chooseTorus7Facet (x : AbstractSimplicialComplex.Realization torus7) : Fin 7 × Bool :=
  (exists_torus7Facet_anchor (AbstractSimplicialComplex.support_mem torus7 x)).choose

private lemma chooseTorus7Facet_spec (x : AbstractSimplicialComplex.Realization torus7) :
    x.1.support ⊆ torus7Facet (chooseTorus7Facet x) ∧ (chooseTorus7Facet x).1 ∈ x.1.support :=
  (exists_torus7Facet_anchor (AbstractSimplicialComplex.support_mem torus7 x)).choose_spec

/-- Forward affine barycentric map `|T²₇| → HexTorus` sending vertex `k` to `[k · p₂]`. -/
@[expose] def torus7ToHexTorus (x : AbstractSimplicialComplex.Realization torus7) : HexTorus :=
  QuotientAddGroup.mk
    (∑ v ∈ torus7Facet (chooseTorus7Facet x), x.1 v • torus7Lift (chooseTorus7Facet x) v)

theorem torus7ToHexTorus_apply_of_subset
    {x : AbstractSimplicialComplex.Realization torus7} {p : Fin 7 × Bool}
    (hp : x.1.support ⊆ torus7Facet p) :
    torus7ToHexTorus x = QuotientAddGroup.mk (∑ v ∈ torus7Facet p, x.1 v • torus7Lift p v) :=
  affineLift_mk_eq_of_subset (chooseTorus7Facet_spec x).1 hp

theorem coe_sum_hexPlane (s : Finset (Fin 7)) (f : Fin 7 → hexPlane) :
    ((∑ v ∈ s, f v : hexPlane) : Fin 3 → ℝ) = ∑ v ∈ s, (f v).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, coe_hexPlane_add, ih]

theorem continuous_torus7ToHexTorus : Continuous torus7ToHexTorus := by
  rw [AbstractSimplicialComplex.continuous_iff_faceInclusion]
  intro σ
  obtain ⟨p, hp, -⟩ := exists_torus7Facet_anchor σ.2
  have heq : torus7ToHexTorus ∘ AbstractSimplicialComplex.faceInclusion torus7 σ =
      fun y : AbstractSimplicialComplex.StandardSimplex σ.1 ↦
        QuotientAddGroup.mk (∑ v ∈ torus7Facet p, y.1 v • torus7Lift p v) := by
    funext y
    have hy : (AbstractSimplicialComplex.faceInclusion torus7 σ y).1.support ⊆ torus7Facet p := by
      rw [AbstractSimplicialComplex.faceInclusion_val]
      exact (AbstractSimplicialComplex.StandardSimplex.support_subset y).trans hp
    rw [comp_apply, torus7ToHexTorus_apply_of_subset hy,
      AbstractSimplicialComplex.faceInclusion_val]
  rw [heq]
  have hcoe : (fun y : AbstractSimplicialComplex.StandardSimplex σ.1 ↦
      ((∑ v ∈ torus7Facet p, y.1 v • torus7Lift p v : hexPlane) : Fin 3 → ℝ)) =
      fun y ↦ ∑ v ∈ torus7Facet p, y.1 v • (torus7Lift p v).1 := by
    funext y; rw [coe_sum_hexPlane]; rfl
  have hsum_cont : ∀ s : Finset (Fin 7),
      Continuous (fun y : AbstractSimplicialComplex.StandardSimplex σ.1 ↦
        ∑ v ∈ s, y.1 v • (torus7Lift p v).1) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (((continuous_apply a).comp continuous_induced_dom).smul continuous_const).add ih
  have hcont_sub : Continuous (fun y : AbstractSimplicialComplex.StandardSimplex σ.1 ↦
      (∑ v ∈ torus7Facet p, y.1 v • torus7Lift p v : hexPlane)) := by
    rw [continuous_induced_rng]
    change Continuous (fun y : AbstractSimplicialComplex.StandardSimplex σ.1 ↦
      ((∑ v ∈ torus7Facet p, y.1 v • torus7Lift p v : hexPlane) : Fin 3 → ℝ))
    rw [hcoe]
    exact hsum_cont (torus7Facet p)
  exact QuotientAddGroup.continuous_mk.comp hcont_sub

theorem torus7ToHexTorus_vertex (k : Fin 7) :
    torus7ToHexTorus (AbstractSimplicialComplex.vertex torus7 k) =
      QuotientAddGroup.mk ((k.val : ℤ) • p2Hex) := by
  rw [torus7ToHexTorus_apply_of_subset (by simp [torus7Facet] :
    (AbstractSimplicialComplex.vertex torus7 k).1.support ⊆ torus7Facet (k, false))]
  have hsum : ∑ v ∈ torus7Facet (k, false),
      (AbstractSimplicialComplex.vertex torus7 k).1 v • torus7Lift (k, false) v =
      torus7Lift (k, false) k := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro v _ hvk; simp [hvk]
    · intro hk; exact absurd (by simp [torus7Facet]) hk
  rw [hsum]
  exact torus7Lift_mk_eq (k, false) (by simp [torus7Facet])

/-- Barycentric coordinates in `Fin 7 →₀ ℝ` of `x ∈ hexPlane` in the `(p₂, w₂)` triangulation. -/
@[expose] def hexPlaneToTorus7Finsupp (x : hexPlane) : Fin 7 →₀ ℝ :=
  let u₁ := u1Hex x; let u₂ := u2Hex x
  let m₁ := ⌊u₁⌋; let m₂ := ⌊u₂⌋
  let f₁ := u₁ - m₁; let f₂ := u₂ - m₂
  let i : Fin 7 := intToFin7 (m₁ + 2 * m₂)
  if f₂ ≤ f₁ then
    (1 - f₁) • Finsupp.single i 1 + (f₁ - f₂) • Finsupp.single (i + 1) 1 +
      f₂ • Finsupp.single (i + 3) 1
  else
    (1 - f₂) • Finsupp.single i 1 + (f₂ - f₁) • Finsupp.single (i + 2) 1 +
      f₁ • Finsupp.single (i + 3) 1

theorem hexPlaneToTorus7Finsupp_of_le {x : hexPlane}
    (hle : Int.fract (u2Hex x) ≤ Int.fract (u1Hex x)) :
    hexPlaneToTorus7Finsupp x =
      (1 - Int.fract (u1Hex x)) • Finsupp.single
        (intToFin7 (⌊u1Hex x⌋ + 2 * ⌊u2Hex x⌋)) 1 +
      (Int.fract (u1Hex x) - Int.fract (u2Hex x)) • Finsupp.single
        (intToFin7 (⌊u1Hex x⌋ + 2 * ⌊u2Hex x⌋) + 1) 1 +
      Int.fract (u2Hex x) • Finsupp.single
        (intToFin7 (⌊u1Hex x⌋ + 2 * ⌊u2Hex x⌋) + 3) 1 := by
  dsimp only [hexPlaneToTorus7Finsupp]; rw [← Int.fract, ← Int.fract]; split_ifs; rfl

theorem hexPlaneToTorus7Finsupp_of_not_le {x : hexPlane}
    (hle : ¬Int.fract (u2Hex x) ≤ Int.fract (u1Hex x)) :
    hexPlaneToTorus7Finsupp x =
      (1 - Int.fract (u2Hex x)) • Finsupp.single
        (intToFin7 (⌊u1Hex x⌋ + 2 * ⌊u2Hex x⌋)) 1 +
      (Int.fract (u2Hex x) - Int.fract (u1Hex x)) • Finsupp.single
        (intToFin7 (⌊u1Hex x⌋ + 2 * ⌊u2Hex x⌋) + 2) 1 +
      Int.fract (u1Hex x) • Finsupp.single
        (intToFin7 (⌊u1Hex x⌋ + 2 * ⌊u2Hex x⌋) + 3) 1 := by
  dsimp only [hexPlaneToTorus7Finsupp]; rw [← Int.fract, ← Int.fract]; split_ifs; rfl

theorem triple_finsupp_mem_convexHull {s : Finset (Fin 7)}
    {dec : DecidableEq (Fin 7 →₀ ℝ)} (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = 1)
    {u v w : Fin 7} (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s) :
    a • Finsupp.single u (1 : ℝ) + b • Finsupp.single v (1 : ℝ) +
      c • Finsupp.single w (1 : ℝ) ∈
      convexHull ℝ
        ((@Finset.image _ _ dec (fun z : Fin 7 ↦ Finsupp.single z (1 : ℝ)) s :
          Finset (Fin 7 →₀ ℝ)) : Set (Fin 7 →₀ ℝ)) := by
  let S : Set (Fin 7 →₀ ℝ) :=
    ((@Finset.image _ _ dec (fun z : Fin 7 ↦ Finsupp.single z (1 : ℝ)) s :
      Finset (Fin 7 →₀ ℝ)) : Set (Fin 7 →₀ ℝ))
  have hconv := convex_convexHull ℝ S
  have hu' := subset_convexHull ℝ S (Finset.mem_coe.2 (@Finset.mem_image_of_mem _ _ dec _ _ _ hu))
  have hv' := subset_convexHull ℝ S (Finset.mem_coe.2 (@Finset.mem_image_of_mem _ _ dec _ _ _ hv))
  have hw' := subset_convexHull ℝ S (Finset.mem_coe.2 (@Finset.mem_image_of_mem _ _ dec _ _ _ hw))
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    have hc1 : c = 1 := by linarith
    rw [ha0, hb0, hc1, zero_smul, zero_smul, one_smul, zero_add, zero_add]
    exact hw'
  · have hab_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
    have hxy : (a / (a + b)) • Finsupp.single u (1 : ℝ) +
        (b / (a + b)) • Finsupp.single v (1 : ℝ) ∈ convexHull ℝ S :=
      hconv hu' hv' (div_nonneg ha hab_pos.le) (div_nonneg hb hab_pos.le)
        (by rw [← add_div, div_self hab])
    have hxyz := hconv hxy hw' hab_pos.le hc habc
    have heq : (a + b) • ((a / (a + b)) • Finsupp.single u (1 : ℝ) +
        (b / (a + b)) • Finsupp.single v (1 : ℝ)) + c • Finsupp.single w (1 : ℝ) =
        a • Finsupp.single u (1 : ℝ) + b • Finsupp.single v (1 : ℝ) +
        c • Finsupp.single w (1 : ℝ) := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hab, mul_div_cancel₀ _ hab]
    rwa [heq] at hxyz

/-- Membership of `hexPlaneToTorus7Finsupp x` in the geometric realization space of `torus7`. -/
theorem hexPlaneToTorus7Finsupp_mem (x : hexPlane) :
    hexPlaneToTorus7Finsupp x ∈
      (AbstractSimplicialComplex.standardGeometricComplex torus7).space := by
  let f₁ := Int.fract (u1Hex x); let f₂ := Int.fract (u2Hex x)
  let i : Fin 7 := intToFin7 (⌊u1Hex x⌋ + 2 * ⌊u2Hex x⌋)
  have hf1_0 : 0 ≤ f₁ := Int.fract_nonneg _
  have hf1_1 : f₁ < 1 := Int.fract_lt_one _
  have hf2_0 : 0 ≤ f₂ := Int.fract_nonneg _
  have hf2_1 : f₂ < 1 := Int.fract_lt_one _
  rw [AbstractSimplicialComplex.mem_realization_iff]
  by_cases hle : f₂ ≤ f₁
  · refine ⟨torus7Facet (i, false), torus7Facet_mem (i, false), ?_⟩
    rw [hexPlaneToTorus7Finsupp_of_le hle]
    exact triple_finsupp_mem_convexHull (1 - f₁) (f₁ - f₂) f₂
      (sub_nonneg.2 hf1_1.le) (sub_nonneg.2 hle) hf2_0 (by ring)
      (by dsimp [i]; simp [torus7Facet]) (by dsimp [i]; simp [torus7Facet])
      (by dsimp [i]; simp [torus7Facet])
  · refine ⟨torus7Facet (i, true), torus7Facet_mem (i, true), ?_⟩
    rw [hexPlaneToTorus7Finsupp_of_not_le hle]
    exact triple_finsupp_mem_convexHull (1 - f₂) (f₂ - f₁) f₁
      (sub_nonneg.2 hf2_1.le) (sub_nonneg.2 (not_le.1 hle).le) hf1_0 (by ring)
      (by dsimp [i]; simp [torus7Facet]) (by dsimp [i]; simp [torus7Facet])
      (by dsimp [i]; simp [torus7Facet])

/-- Pointwise inverse lift `hexPlane → |T²₇|`. -/
@[expose] def hexPlaneToTorus7 (x : hexPlane) : AbstractSimplicialComplex.Realization torus7 :=
  ⟨hexPlaneToTorus7Finsupp x, hexPlaneToTorus7Finsupp_mem x⟩

theorem hexPlaneToTorus7_add_mem {x v : hexPlane} (hv : v ∈ hexLattice) :
    hexPlaneToTorus7 (x + v) = hexPlaneToTorus7 x := by
  obtain ⟨a, b, rfl⟩ := (mem_hexLattice_iff v).1 hv
  have hu1 : u1Hex (x + (a • hexGen1 + b • hexGen2)) = u1Hex x + ((a + 2 * b : ℤ) : ℝ) := by
    rw [hexGen1_def, hexGen2_def]; simp [u1Hex]; ring
  have hu2 : u2Hex (x + (a • hexGen1 + b • hexGen2)) = u2Hex x + ((3 * a - b : ℤ) : ℝ) := by
    rw [hexGen1_def, hexGen2_def]; simp [u2Hex]; ring
  have hm1 : ⌊u1Hex (x + (a • hexGen1 + b • hexGen2))⌋ = ⌊u1Hex x⌋ + (a + 2 * b) := by
    rw [hu1, Int.floor_add_intCast]
  have hm2 : ⌊u2Hex (x + (a • hexGen1 + b • hexGen2))⌋ = ⌊u2Hex x⌋ + (3 * a - b) := by
    rw [hu2, Int.floor_add_intCast]
  have hf1 : Int.fract (u1Hex (x + (a • hexGen1 + b • hexGen2))) = Int.fract (u1Hex x) := by
    rw [hu1, Int.fract_add_intCast]
  have hf2 : Int.fract (u2Hex (x + (a • hexGen1 + b • hexGen2))) = Int.fract (u2Hex x) := by
    rw [hu2, Int.fract_add_intCast]
  have hi : intToFin7 (⌊u1Hex (x + (a • hexGen1 + b • hexGen2))⌋ +
      2 * ⌊u2Hex (x + (a • hexGen1 + b • hexGen2))⌋) =
      intToFin7 (⌊u1Hex x⌋ + 2 * ⌊u2Hex x⌋) := by
    rw [hm1, hm2]
    have heq : (⌊u1Hex x⌋ + (a + 2 * b)) + 2 * (⌊u2Hex x⌋ + (3 * a - b)) =
        (⌊u1Hex x⌋ + 2 * ⌊u2Hex x⌋) + 7 * a := by ring
    rw [heq, intToFin7_add_seven_mul]
  apply Subtype.ext
  change hexPlaneToTorus7Finsupp (x + (a • hexGen1 + b • hexGen2)) = hexPlaneToTorus7Finsupp x
  by_cases hle : Int.fract (u2Hex x) ≤ Int.fract (u1Hex x)
  · have hle' : Int.fract (u2Hex (x + (a • hexGen1 + b • hexGen2))) ≤
        Int.fract (u1Hex (x + (a • hexGen1 + b • hexGen2))) := by rwa [hf1, hf2]
    rw [hexPlaneToTorus7Finsupp_of_le hle', hexPlaneToTorus7Finsupp_of_le hle, hf1, hf2, hi]
  · have hle' : ¬Int.fract (u2Hex (x + (a • hexGen1 + b • hexGen2))) ≤
        Int.fract (u1Hex (x + (a • hexGen1 + b • hexGen2))) := by rwa [hf1, hf2]
    rw [hexPlaneToTorus7Finsupp_of_not_le hle', hexPlaneToTorus7Finsupp_of_not_le hle,
      hf1, hf2, hi]

/-- Inverse map `HexTorus → |T²₇|` descended from `hexPlaneToTorus7`. -/
@[expose] def hexTorusToTorus7 : HexTorus → AbstractSimplicialComplex.Realization torus7 :=
  Quotient.lift hexPlaneToTorus7 fun x y hxy ↦ by
    have hlat : y - x ∈ hexLattice := by
      have h : -x + y ∈ hexLattice := QuotientAddGroup.leftRel_apply.1 hxy
      rwa [neg_add_eq_sub] at h
    simpa [add_sub_cancel] using (hexPlaneToTorus7_add_mem (x := x) hlat).symm

/-- Right-inverse property `torus7ToHexTorus (hexTorusToTorus7 q) = q`. -/
theorem torus7ToHexTorus_hexTorusToTorus7 (q : HexTorus) :
    torus7ToHexTorus (hexTorusToTorus7 q) = q := by
  induction q using QuotientAddGroup.induction_on with | _ x => ?_
  change torus7ToHexTorus (hexPlaneToTorus7 x) = QuotientAddGroup.mk x
  let m₁ := ⌊u1Hex x⌋; let m₂ := ⌊u2Hex x⌋
  let f₁ := Int.fract (u1Hex x); let f₂ := Int.fract (u2Hex x)
  let i : Fin 7 := intToFin7 (m₁ + 2 * m₂)
  have hi_def : intToFin7 (⌊u1Hex x⌋ + 2 * ⌊u2Hex x⌋) = i := rfl
  have hf1_def : Int.fract (u1Hex x) = f₁ := rfl
  have hf2_def : Int.fract (u2Hex x) = f₂ := rfl
  have hmod : intToFin7 ((i.val : ℤ) - m₁) + 2 * intToFin7 (-m₂) = 0 := by
    have hi : i = intToFin7 (m₁ + 2 * m₂) := rfl
    calc intToFin7 ((i.val : ℤ) - m₁) + 2 * intToFin7 (-m₂)
        = intToFin7 (((i.val : ℤ) - m₁) + 2 * (-m₂)) := by rw [intToFin7_add, intToFin7_two_mul]
      _ = intToFin7 ((i.val : ℤ) - (m₁ + 2 * m₂)) := by ring_nf
      _ = intToFin7 (i.val : ℤ) - intToFin7 (m₁ + 2 * m₂) := intToFin7_sub _ _
      _ = 0 := by rw [intToFin7_val, ← hi, sub_self]
  have hlat : fromU1U2 ((i.val : ℤ) - m₁) (-m₂) ∈ hexLattice := by
    simpa [fromU1U2, Int.cast_sub, Int.cast_neg] using fromU1U2_int_mem_hexLattice hmod
  by_cases hle : f₂ ≤ f₁
  · have hsub : (hexPlaneToTorus7 x).1.support ⊆ torus7Facet (i, false) := by
      intro v hv
      change v ∈ (hexPlaneToTorus7Finsupp x).support at hv
      rw [hexPlaneToTorus7Finsupp_of_le hle, hi_def] at hv
      simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.single_apply, smul_eq_mul] at hv
      simp only [torus7Facet, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
        Finset.mem_singleton]
      by_contra! hne; rcases hne with ⟨h0, h1, h3⟩
      simp [Ne.symm h0, Ne.symm h1, Ne.symm h3] at hv
    rw [torus7ToHexTorus_apply_of_subset hsub]
    have hsum : ∑ v ∈ torus7Facet (i, false),
        (hexPlaneToTorus7 x).1 v • torus7Lift (i, false) v =
        x + fromU1U2 ((i.val : ℤ) - m₁) (-m₂) := by
      have hi1 := fin7_ne_add_one i; have hi3 := fin7_ne_add_three i
      have h13 := fin7_add_one_ne_add_three i
      rw [show torus7Facet (i, false) = insert i (insert (i + 1) {i + 3}) from rfl,
        Finset.sum_insert (by simp [hi1, hi3]), Finset.sum_insert (by simp [h13]),
        Finset.sum_singleton]
      have hw0 : (hexPlaneToTorus7 x).1 i = 1 - f₁ := by
        change (hexPlaneToTorus7Finsupp x) i = _
        rw [hexPlaneToTorus7Finsupp_of_le hle, hi_def, hf1_def, hf2_def]
        simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
          hi1.symm, hi3.symm, ↓reduceIte]; ring
      have hw1 : (hexPlaneToTorus7 x).1 (i + 1) = f₁ - f₂ := by
        change (hexPlaneToTorus7Finsupp x) (i + 1) = _
        rw [hexPlaneToTorus7Finsupp_of_le hle, hi_def, hf1_def, hf2_def]
        simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
          hi1, h13.symm, ↓reduceIte]; ring
      have hw3 : (hexPlaneToTorus7 x).1 (i + 3) = f₂ := by
        change (hexPlaneToTorus7Finsupp x) (i + 3) = _
        rw [hexPlaneToTorus7Finsupp_of_le hle, hi_def, hf1_def, hf2_def]
        simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
          hi3, h13, ↓reduceIte]; ring
      rw [hw0, hw1, hw3, (fromU1U2_u1Hex_u2Hex x).symm]
      ext k; fin_cases k <;>
        (simp only [torus7Lift, u1Lift, u2Lift, fromU1U2, hi1.symm, hi3.symm, h13.symm, p2Hex,
          w2Hex, coe_hexPlane_add, coe_hexPlane_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one];
         dsimp only [f₁, f₂, m₁, m₂, Int.fract]; push_cast; ring)
    rw [hsum, QuotientAddGroup.eq, neg_add_rev, add_assoc, neg_add_cancel, add_zero,
      hexLattice.neg_mem_iff]; exact hlat
  · have hsub : (hexPlaneToTorus7 x).1.support ⊆ torus7Facet (i, true) := by
      intro v hv; change v ∈ (hexPlaneToTorus7Finsupp x).support at hv
      rw [hexPlaneToTorus7Finsupp_of_not_le hle, hi_def] at hv
      simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.single_apply, smul_eq_mul] at hv
      simp only [torus7Facet, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
      by_contra! hne; rcases hne with ⟨h0, h2, h3⟩
      simp [Ne.symm h0, Ne.symm h2, Ne.symm h3] at hv
    rw [torus7ToHexTorus_apply_of_subset hsub]
    have hsum : ∑ v ∈ torus7Facet (i, true),
        (hexPlaneToTorus7 x).1 v • torus7Lift (i, true) v =
        x + fromU1U2 ((i.val : ℤ) - m₁) (-m₂) := by
      have hi2 := fin7_ne_add_two i; have hi3 := fin7_ne_add_three i
      have h23 := fin7_add_two_ne_add_three i
      rw [show torus7Facet (i, true) = insert i (insert (i + 2) {i + 3}) from rfl,
        Finset.sum_insert (by simp [hi2, hi3]), Finset.sum_insert (by simp [h23]),
        Finset.sum_singleton]
      have hw0 : (hexPlaneToTorus7 x).1 i = 1 - f₂ := by
        change (hexPlaneToTorus7Finsupp x) i = _
        rw [hexPlaneToTorus7Finsupp_of_not_le hle, hi_def, hf1_def, hf2_def]
        simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
          hi2.symm, hi3.symm, ↓reduceIte]; ring
      have hw2 : (hexPlaneToTorus7 x).1 (i + 2) = f₂ - f₁ := by
        change (hexPlaneToTorus7Finsupp x) (i + 2) = _
        rw [hexPlaneToTorus7Finsupp_of_not_le hle, hi_def, hf1_def, hf2_def]
        simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
          hi2, h23.symm, ↓reduceIte]; ring
      have hw3 : (hexPlaneToTorus7 x).1 (i + 3) = f₁ := by
        change (hexPlaneToTorus7Finsupp x) (i + 3) = _
        rw [hexPlaneToTorus7Finsupp_of_not_le hle, hi_def, hf1_def, hf2_def]
        simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
          hi3, h23, ↓reduceIte]; ring
      rw [hw0, hw2, hw3, (fromU1U2_u1Hex_u2Hex x).symm]
      ext k; fin_cases k <;>
        (simp only [torus7Lift, u1Lift, u2Lift, fromU1U2, hi2.symm, hi3.symm, h23.symm, p2Hex,
          w2Hex, coe_hexPlane_add, coe_hexPlane_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one];
         dsimp only [f₁, f₂, m₁, m₂, Int.fract]; push_cast; ring)
    rw [hsum, QuotientAddGroup.eq, neg_add_rev, add_assoc, neg_add_cancel, add_zero,
      hexLattice.neg_mem_iff]
    exact hlat

/-- Left-inverse property `hexTorusToTorus7 (torus7ToHexTorus x) = x`. -/
theorem hexTorusToTorus7_torus7ToHexTorus
    (x : AbstractSimplicialComplex.Realization torus7) :
    hexTorusToTorus7 (torus7ToHexTorus x) = x := by
  obtain ⟨⟨i, b⟩, hsub, hi_supp⟩ :=
    exists_torus7Facet_anchor (AbstractSimplicialComplex.support_mem torus7 x)
  rw [torus7ToHexTorus_apply_of_subset hsub]
  change hexPlaneToTorus7 (∑ v ∈ torus7Facet (i, b), x.1 v • torus7Lift (i, b) v) = x
  have hi_pos : 0 < x.1 i := lt_of_le_of_ne
    (AbstractSimplicialComplex.Realization.nonneg torus7 x i)
    (Ne.symm (Finsupp.mem_support_iff.1 hi_supp))
  have hsum1 : ∑ v ∈ x.1.support, x.1 v = 1 :=
    AbstractSimplicialComplex.Realization.sum_eq_one torus7 x
  have hi_cast : intToFin7 ((i.val : ℤ) + 2 * 0) = i := by rw [mul_zero, add_zero, intToFin7_val]
  cases b
  · have hi1 := fin7_ne_add_one i; have hi3 := fin7_ne_add_three i
    have h13 := fin7_add_one_ne_add_three i
    have hfac : torus7Facet (i, false) = insert i (insert (i + 1) {i + 3}) := rfl
    have htot : x.1 i + x.1 (i + 1) + x.1 (i + 3) = 1 := by
      have heq := Finset.sum_subset hsub fun v _ hvn ↦ Finsupp.notMem_support_iff.1 hvn
      rw [hfac, Finset.sum_insert (by simp [hi1, hi3]), Finset.sum_insert (by simp [h13]),
        Finset.sum_singleton] at heq; linarith
    have hw1 : 0 ≤ x.1 (i + 1) := AbstractSimplicialComplex.Realization.nonneg torus7 x (i + 1)
    have hw3 : 0 ≤ x.1 (i + 3) := AbstractSimplicialComplex.Realization.nonneg torus7 x (i + 3)
    have hlift : ∑ v ∈ torus7Facet (i, false), x.1 v • torus7Lift (i, false) v =
        fromU1U2 ((i.val : ℝ) + x.1 (i + 1) + x.1 (i + 3)) (x.1 (i + 3)) := by
      rw [hfac, Finset.sum_insert (by simp [hi1, hi3]), Finset.sum_insert (by simp [h13]),
        Finset.sum_singleton]
      have hxi : x.1 i = 1 - x.1 (i + 1) - x.1 (i + 3) := by linarith
      ext k; fin_cases k <;>
        simp [torus7Lift, u1Lift, u2Lift, fromU1U2, hi1.symm, hi3.symm, h13.symm, p2Hex, w2Hex,
          coe_hexPlane_add, coe_hexPlane_smul, hxi] <;> ring
    have hm1 : ⌊u1Hex (∑ v ∈ torus7Facet (i, false), x.1 v • torus7Lift (i, false) v)⌋ =
        (i.val : ℤ) := by
      rw [hlift, u1Hex_fromU1U2]
      exact Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hm2 : ⌊u2Hex (∑ v ∈ torus7Facet (i, false), x.1 v • torus7Lift (i, false) v)⌋ = 0 := by
      rw [hlift, u2Hex_fromU1U2]
      exact Int.floor_eq_iff.2 ⟨by simpa using hw3, by push_cast; linarith⟩
    have hf1 : Int.fract (u1Hex (∑ v ∈ torus7Facet (i, false), x.1 v • torus7Lift (i, false) v)) =
        x.1 (i + 1) + x.1 (i + 3) := by
      rw [Int.fract, hm1, hlift, u1Hex_fromU1U2]; push_cast; ring
    have hf2 : Int.fract (u2Hex (∑ v ∈ torus7Facet (i, false), x.1 v • torus7Lift (i, false) v)) =
        x.1 (i + 3) := by
      rw [Int.fract, hm2, hlift, u2Hex_fromU1U2]; push_cast; ring
    have hcond : Int.fract (u2Hex (∑ v ∈ torus7Facet (i, false),
        x.1 v • torus7Lift (i, false) v)) ≤
        Int.fract (u1Hex (∑ v ∈ torus7Facet (i, false), x.1 v • torus7Lift (i, false) v)) := by
      rw [hf1, hf2]; linarith
    apply Subtype.ext; ext v; change (hexPlaneToTorus7Finsupp _) v = x.1 v
    rw [hexPlaneToTorus7Finsupp_of_le hcond, hf1, hf2, hm1, hm2, hi_cast]
    by_cases hv0 : v = i
    · subst hv0; simp [hi1, hi3]; linarith
    · by_cases hv1 : v = i + 1
      · subst hv1; simp [hi1.symm, h13]
      · by_cases hv3 : v = i + 3
        · subst hv3; simp [hi3.symm, h13.symm]
        · have hvn : v ∉ x.1.support := fun hvs ↦ by
            have hmem := hsub hvs; simp [torus7Facet, hv0, hv1, hv3] at hmem
          simp [hv0, hv1, hv3, Finsupp.notMem_support_iff.1 hvn]
  · have hi2 := fin7_ne_add_two i; have hi3 := fin7_ne_add_three i
    have h23 := fin7_add_two_ne_add_three i
    have hfac : torus7Facet (i, true) = insert i (insert (i + 2) {i + 3}) := rfl
    have htot : x.1 i + x.1 (i + 2) + x.1 (i + 3) = 1 := by
      have heq := Finset.sum_subset hsub fun v _ hvn ↦ Finsupp.notMem_support_iff.1 hvn
      rw [hfac, Finset.sum_insert (by simp [hi2, hi3]), Finset.sum_insert (by simp [h23]),
        Finset.sum_singleton] at heq; linarith
    have hw2 : 0 ≤ x.1 (i + 2) := AbstractSimplicialComplex.Realization.nonneg torus7 x (i + 2)
    have hw3 : 0 ≤ x.1 (i + 3) := AbstractSimplicialComplex.Realization.nonneg torus7 x (i + 3)
    have hlift : ∑ v ∈ torus7Facet (i, true), x.1 v • torus7Lift (i, true) v =
        fromU1U2 ((i.val : ℝ) + x.1 (i + 3)) (x.1 (i + 2) + x.1 (i + 3)) := by
      rw [hfac, Finset.sum_insert (by simp [hi2, hi3]), Finset.sum_insert (by simp [h23]),
        Finset.sum_singleton]
      have hxi : x.1 i = 1 - x.1 (i + 2) - x.1 (i + 3) := by linarith
      ext k; fin_cases k <;>
        simp [torus7Lift, u1Lift, u2Lift, fromU1U2, hi2.symm, hi3.symm, h23.symm, p2Hex, w2Hex,
          coe_hexPlane_add, coe_hexPlane_smul, hxi] <;> ring
    have hm1 : ⌊u1Hex (∑ v ∈ torus7Facet (i, true), x.1 v • torus7Lift (i, true) v)⌋ =
        (i.val : ℤ) := by
      rw [hlift, u1Hex_fromU1U2]
      exact Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hm2 : ⌊u2Hex (∑ v ∈ torus7Facet (i, true), x.1 v • torus7Lift (i, true) v)⌋ = 0 := by
      rw [hlift, u2Hex_fromU1U2]
      exact Int.floor_eq_iff.2 ⟨by simpa using add_nonneg hw2 hw3, by push_cast; linarith⟩
    have hf1 : Int.fract (u1Hex (∑ v ∈ torus7Facet (i, true), x.1 v • torus7Lift (i, true) v)) =
        x.1 (i + 3) := by rw [Int.fract, hm1, hlift, u1Hex_fromU1U2]; push_cast; ring
    have hf2 : Int.fract (u2Hex (∑ v ∈ torus7Facet (i, true), x.1 v • torus7Lift (i, true) v)) =
        x.1 (i + 2) + x.1 (i + 3) := by
      rw [Int.fract, hm2, hlift, u2Hex_fromU1U2]; push_cast; ring
    apply Subtype.ext; ext v; change (hexPlaneToTorus7Finsupp _) v = x.1 v
    by_cases hcond : x.1 (i + 2) + x.1 (i + 3) ≤ x.1 (i + 3)
    · have hw2_zero : x.1 (i + 2) = 0 := by linarith
      have hcond_fract : Int.fract (u2Hex (∑ v ∈ torus7Facet (i, true),
          x.1 v • torus7Lift (i, true) v)) ≤
          Int.fract (u1Hex (∑ v ∈ torus7Facet (i, true), x.1 v • torus7Lift (i, true) v)) := by
        rwa [hf1, hf2]
      rw [hexPlaneToTorus7Finsupp_of_le hcond_fract, hf1, hf2, hm1, hm2, hi_cast]
      by_cases hv0 : v = i
      · subst hv0; simp [hi3]; linarith
      · by_cases hv1 : v = i + 1
        · subst hv1
          have hvn : i + 1 ∉ x.1.support := fun hvs ↦ by
            have hmem := hsub hvs; simp [torus7Facet] at hmem
          have hzero : x.1 (i + 1) = 0 := Finsupp.notMem_support_iff.1 hvn
          simp [hzero]; linarith
        · by_cases hv3 : v = i + 3
          · subst hv3; simp [hi3.symm]; linarith
          · have hvn : v ∉ x.1.support := fun hvs ↦ by
              have hmem := hsub hvs
              simp only [torus7Facet, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton,
                hv0, hv3, or_false, false_or] at hmem
              subst hmem; exact absurd hvs (Finsupp.notMem_support_iff.2 hw2_zero)
            have hzero : x.1 v = 0 := Finsupp.notMem_support_iff.1 hvn
            simp [hv0, hv1, hv3, hzero]
    · have hcond_fract : ¬Int.fract (u2Hex (∑ v ∈ torus7Facet (i, true),
          x.1 v • torus7Lift (i, true) v)) ≤
          Int.fract (u1Hex (∑ v ∈ torus7Facet (i, true), x.1 v • torus7Lift (i, true) v)) := by
        rwa [hf1, hf2]
      rw [hexPlaneToTorus7Finsupp_of_not_le hcond_fract, hf1, hf2, hm1, hm2, hi_cast]
      by_cases hv0 : v = i
      · subst hv0; simp [hi2, hi3]; linarith
      · by_cases hv2 : v = i + 2
        · subst hv2; simp [hi2.symm, h23]
        · by_cases hv3 : v = i + 3
          · subst hv3; simp [hi3.symm, h23.symm]
          · have hvn : v ∉ x.1.support := fun hvs ↦ by
              have hmem := hsub hvs; simp [torus7Facet, hv0, hv2, hv3] at hmem
            simp [hv0, hv2, hv3, Finsupp.notMem_support_iff.1 hvn]

/-- Affine barycentric homeomorphism `|T²₇| ≃ₜ HexTorus` sending vertex `k` to `[k · p₂]`. -/
@[expose] def torus7HomeomorphHexTorus : AbstractSimplicialComplex.Realization torus7 ≃ₜ HexTorus :=
  continuous_torus7ToHexTorus.homeoOfEquivCompactToT2
    (f := { toFun := torus7ToHexTorus, invFun := hexTorusToTorus7,
            left_inv := hexTorusToTorus7_torus7ToHexTorus,
            right_inv := torus7ToHexTorus_hexTorusToTorus7 })

@[simp] theorem torus7HomeomorphHexTorus_apply
    (x : AbstractSimplicialComplex.Realization torus7) :
    torus7HomeomorphHexTorus x = torus7ToHexTorus x := rfl

theorem torus7HomeomorphHexTorus_vertex (k : Fin 7) :
    torus7HomeomorphHexTorus (AbstractSimplicialComplex.vertex torus7 k) =
      QuotientAddGroup.mk ((k.val : ℤ) • p2Hex) := torus7ToHexTorus_vertex k

/-- Flat hexagonal torus homeomorphism `B₁₄₇ ≃ₜ HexTorus`. -/
@[expose] def b147HomeomorphHexTorus : B147Set ≃ₜ HexTorus :=
  torus7RealizationHomeomorphB147.symm.trans torus7HomeomorphHexTorus

/-- Flat hexagonal torus homeomorphism `h₁₄₇ : B₁₄₇ ≃ₜ β₁₄₇` (`CP2paper.tex` line 571). -/
@[expose] def h147 : B147Set ≃ₜ beta147 := b147HomeomorphHexTorus.trans hexTorusHomeomorphBeta147

private lemma hexPlaneToEucl_norm_sq (x : hexPlane) :
    ‖hexPlaneToEucl x‖ ^ 2 = x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 := by
  change ‖WithLp.toLp 2 x.1‖ ^ 2 = _
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

/-- Euclidean squared norm of the difference between two coherent facet lifts equals `(3 / 7)`
times the squared `ℓ²` barycentric coordinate difference on `torus7`. -/
theorem torus7Lift_diff_eucl_norm_sq (p : Fin 7 × Bool)
    (x' y' : AbstractSimplicialComplex.Realization torus7)
    (hx : x'.1.support ⊆ torus7Facet p) (hy : y'.1.support ⊆ torus7Facet p) :
    ‖hexPlaneToEucl (∑ v ∈ torus7Facet p, x'.1 v • torus7Lift p v -
      ∑ v ∈ torus7Facet p, y'.1 v • torus7Lift p v)‖ ^ 2 =
      (3 / 7 : ℝ) * ∑ k : Fin 7, (x'.1 k - y'.1 k) ^ 2 := by
  let d : Fin 7 → ℝ := fun k ↦ x'.1 k - y'.1 k
  have hdiff_sum : ∑ v ∈ torus7Facet p, x'.1 v • torus7Lift p v -
      ∑ v ∈ torus7Facet p, y'.1 v • torus7Lift p v =
      ∑ v ∈ torus7Facet p, d v • torus7Lift p v := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ (sub_smul (x'.1 v) (y'.1 v) (torus7Lift p v)).symm
  have hd_sum : ∑ k ∈ torus7Facet p, d k = 0 := by
    have hx1 : ∑ k ∈ torus7Facet p, x'.1 k = 1 := by
      rw [← Finset.sum_subset hx fun v _ hvn ↦ Finsupp.notMem_support_iff.1 hvn]
      exact AbstractSimplicialComplex.Realization.sum_eq_one torus7 x'
    have hy1 : ∑ k ∈ torus7Facet p, y'.1 k = 1 := by
      rw [← Finset.sum_subset hy fun v _ hvn ↦ Finsupp.notMem_support_iff.1 hvn]
      exact AbstractSimplicialComplex.Realization.sum_eq_one torus7 y'
    simp only [d, Finset.sum_sub_distrib, hx1, hy1, sub_self]
  have hd_sq_sum : ∑ k : Fin 7, (x'.1 k - y'.1 k) ^ 2 = ∑ k ∈ torus7Facet p, d k ^ 2 := by
    symm
    change ∑ k ∈ torus7Facet p, d k ^ 2 = ∑ k ∈ Finset.univ, d k ^ 2
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hkn ↦ ?_
    have hxk : x'.1 k = 0 := Finsupp.notMem_support_iff.1 fun h ↦ hkn (hx h)
    have hyk : y'.1 k = 0 := Finsupp.notMem_support_iff.1 fun h ↦ hkn (hy h)
    simp [d, hxk, hyk]
  rw [hdiff_sum, hd_sq_sum, hexPlaneToEucl_norm_sq]
  rcases p with ⟨i, b⟩
  cases b
  · have hi1 := fin7_ne_add_one i; have hi3 := fin7_ne_add_three i
    have h13 := fin7_add_one_ne_add_three i
    have hfac : torus7Facet (i, false) = insert i (insert (i + 1) {i + 3}) := rfl
    have hsd : ∑ k ∈ torus7Facet (i, false), d k = d i + (d (i + 1) + d (i + 3)) := by
      rw [hfac, Finset.sum_insert (by simp [hi1, hi3]), Finset.sum_insert (by simp [h13]),
        Finset.sum_singleton]
    have hsq : ∑ k ∈ torus7Facet (i, false), d k ^ 2 =
        d i ^ 2 + (d (i + 1) ^ 2 + d (i + 3) ^ 2) := by
      rw [hfac, Finset.sum_insert (by simp [hi1, hi3]), Finset.sum_insert (by simp [h13]),
        Finset.sum_singleton]
    have hsv : ∑ v ∈ torus7Facet (i, false), d v • torus7Lift (i, false) v =
        d i • torus7Lift (i, false) i +
          (d (i + 1) • torus7Lift (i, false) (i + 1) +
            d (i + 3) • torus7Lift (i, false) (i + 3)) := by
      rw [hfac, Finset.sum_insert (by simp [hi1, hi3]), Finset.sum_insert (by simp [h13]),
        Finset.sum_singleton]
    have hdi : d i = -d (i + 1) - d (i + 3) := by linarith [hsd]
    rw [hsv, hsq]
    simp only [torus7Lift, u1Lift, u2Lift, fromU1U2, Bool.false_eq_true, ↓reduceIte,
      hi1.symm, hi3.symm, h13.symm, p2Hex, w2Hex, coe_hexPlane_add, coe_hexPlane_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdi]
    push_cast
    ring
  · have hi2 := fin7_ne_add_two i; have hi3 := fin7_ne_add_three i
    have h23 := fin7_add_two_ne_add_three i
    have hfac : torus7Facet (i, true) = insert i (insert (i + 2) {i + 3}) := rfl
    have hsd : ∑ k ∈ torus7Facet (i, true), d k = d i + (d (i + 2) + d (i + 3)) := by
      rw [hfac, Finset.sum_insert (by simp [hi2, hi3]), Finset.sum_insert (by simp [h23]),
        Finset.sum_singleton]
    have hsq : ∑ k ∈ torus7Facet (i, true), d k ^ 2 =
        d i ^ 2 + (d (i + 2) ^ 2 + d (i + 3) ^ 2) := by
      rw [hfac, Finset.sum_insert (by simp [hi2, hi3]), Finset.sum_insert (by simp [h23]),
        Finset.sum_singleton]
    have hsv : ∑ v ∈ torus7Facet (i, true), d v • torus7Lift (i, true) v =
        d i • torus7Lift (i, true) i +
          (d (i + 2) • torus7Lift (i, true) (i + 2) +
            d (i + 3) • torus7Lift (i, true) (i + 3)) := by
      rw [hfac, Finset.sum_insert (by simp [hi2, hi3]), Finset.sum_insert (by simp [h23]),
        Finset.sum_singleton]
    have hdi : d i = -d (i + 2) - d (i + 3) := by linarith [hsd]
    rw [hsv, hsq]
    simp only [torus7Lift, u1Lift, u2Lift, fromU1U2, ↓reduceIte,
      hi2.symm, hi3.symm, h23.symm, p2Hex, w2Hex, coe_hexPlane_add, coe_hexPlane_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdi]
    push_cast
    ring

/-- Any nonzero vector in `hexLattice` has Euclidean squared norm at least `6`. -/
theorem hexLattice_eucl_norm_sq_ge_six {v : hexPlane} (hv : v ∈ hexLattice) (hv0 : v ≠ 0) :
    6 ≤ ‖hexPlaneToEucl v‖ ^ 2 := by
  obtain ⟨a, b, rfl⟩ := (mem_hexLattice_iff v).1 hv
  have hab : ¬(a = 0 ∧ b = 0) := by
    rintro ⟨rfl, rfl⟩; simp at hv0
  have hpos : (0 : ℤ) < a ^ 2 - a * b + b ^ 2 := by
    by_contra! hle
    have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a - b)]
    have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a - b)]
    exact hab ⟨ha0, hb0⟩
  have hquad : (1 : ℝ) ≤ (a : ℝ) ^ 2 - (a : ℝ) * b + (b : ℝ) ^ 2 := by
    exact_mod_cast (by omega : (1 : ℤ) ≤ a ^ 2 - a * b + b ^ 2)
  rw [hexPlaneToEucl_norm_sq]
  simp [hexGen1_def, hexGen2_def]
  nlinarith

end

end Papers.arxiv_2205_00595.FlatTorusIsometry
