module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Livschitz, Weiqing Gu, "The LG
   Fibration", arXiv:2212.02029, https://arxiv.org/abs/2212.02029. Original paper copyright (c)
   2022 Daniel Livschitz, Weiqing Gu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Multicomplex.Rotation
public import PaperLib.Geometry.Sphere.Polyspherical

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Shared Definitions and API for the LG Fibration

This module establishes the shared definitions, domain boxes, coordinate parametrizations,
invariant projection formulas, partial torus maps, and inner-product difference functions used
throughout the formalization of Livschitz and Gu's *The LG Fibration* (arXiv:2212.02029),
verified under standard Lean axioms.

## Main declarations

- `realModPi`, `s1Sign`: modular remainder modulo `π` and half-period sign `(-1) ^ ⌊θ / π⌋`.
- `simpleRotGroup`, `rotAngleOf`: simple multicomplex rotation group `rotProd n ''
  fundamentalDomain n` and canonical fundamental-domain angle extractor.
- `spPlusVec`, `spFullVec`, `spPlusBox`, `spFullBox`, `spPlusSphere`, `spFullSphere`: recursive
  particular orientation on `S^(2^n - 1)` and its positive/full angle boxes.
- `thetaSet1Based`, `contractionAngles`, `contractionGen`: dyadic index-partition family and
  contraction from `S^(2^n - 1)` to `simpleRotGroup n`.
- `projAngles`, `projAnglesSphere`, `projGen`, `lgGen`, `singularLocus`: general LG projection,
  invariance under `rotProd` equality, composite LG map, and singular locus `B_n`.
- `partialTorusParam`, `partialTorus`, `torusMap`, `diffFn`: generalized partial torus
  parametrization, map from `simpleRotGroup n`, and inner-product difference function.
-/

public section

namespace Papers.arxiv_2212_02029

open scoped InnerProductSpace

/-! ### Modular Sign and Remainder Modulo Pi -/

/-- Principal remainder of `θ : ℝ` modulo `π`, lying in `[0, π)`. -/
noncomputable def realModPi (θ : ℝ) : ℝ :=
  θ - (⌊θ / Real.pi⌋ : ℝ) * Real.pi

/-- Explicit formula for `realModPi`. -/
theorem realModPi_def (θ : ℝ) :
    realModPi θ = θ - (⌊θ / Real.pi⌋ : ℝ) * Real.pi := by rfl

/-- Half-period sign factor `(-1) ^ ⌊θ / π⌋`. -/
noncomputable def s1Sign (θ : ℝ) : ℝ :=
  (-1 : ℝ) ^ ⌊θ / Real.pi⌋

/-- Explicit formula for `s1Sign`. -/
theorem s1Sign_def (θ : ℝ) : s1Sign θ = (-1 : ℝ) ^ ⌊θ / Real.pi⌋ := by rfl

/-- Every value of `s1Sign` is either `1` or `-1`. -/
theorem s1Sign_eq_one_or_neg_one (θ : ℝ) : s1Sign θ = 1 ∨ s1Sign θ = -1 := by
  rw [s1Sign_def]
  rcases Int.even_or_odd ⌊θ / Real.pi⌋ with ⟨k, hk⟩ | ⟨k, hk⟩
  · left; rw [hk, ← two_mul, zpow_mul]; norm_num
  · right; rw [hk, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul]; norm_num

@[simp]
theorem s1Sign_sq (θ : ℝ) : s1Sign θ ^ 2 = 1 := by
  rcases s1Sign_eq_one_or_neg_one θ with h | h <;> rw [h] <;> norm_num

@[simp]
theorem s1Sign_mul_self (θ : ℝ) : s1Sign θ * s1Sign θ = 1 := by
  rw [← sq, s1Sign_sq]

@[simp]
theorem s1Sign_ne_zero (θ : ℝ) : s1Sign θ ≠ 0 := by
  rcases s1Sign_eq_one_or_neg_one θ with h | h <;> rw [h] <;> norm_num

/-- Shifting `θ` by an integer multiple of `π` multiplies `s1Sign θ` by `(-1) ^ k`. -/
theorem s1Sign_add_int_mul_pi (θ : ℝ) (k : ℤ) :
    s1Sign (θ + (k : ℝ) * Real.pi) = (-1 : ℝ) ^ k * s1Sign θ := by
  rw [s1Sign_def, s1Sign_def]
  have hdiv : (θ + (k : ℝ) * Real.pi) / Real.pi = θ / Real.pi + (k : ℝ) := by
    field_simp [Real.pi_ne_zero]
  rw [hdiv, Int.floor_add_intCast, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), mul_comm]

@[simp]
theorem s1Sign_add_pi (θ : ℝ) : s1Sign (θ + Real.pi) = -s1Sign θ := by
  simpa using s1Sign_add_int_mul_pi θ 1

@[simp]
theorem s1Sign_sub_pi (θ : ℝ) : s1Sign (θ - Real.pi) = -s1Sign θ := by
  have h := s1Sign_add_int_mul_pi θ (-1)
  simpa [sub_eq_add_neg] using h

@[simp]
theorem s1Sign_add_two_pi (θ : ℝ) : s1Sign (θ + 2 * Real.pi) = s1Sign θ := by
  have h := s1Sign_add_int_mul_pi θ 2
  simpa [show (2 : ℝ) * Real.pi = ((2 : ℤ) : ℝ) * Real.pi by norm_num] using h

/-- For `θ ∈ [0, π)`, `s1Sign θ = 1`. -/
theorem s1Sign_eq_one_of_mem_Ico {θ : ℝ} (hθ : θ ∈ Set.Ico 0 Real.pi) : s1Sign θ = 1 := by
  have hfl : ⌊θ / Real.pi⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨div_nonneg hθ.1 Real.pi_pos.le, (div_lt_one Real.pi_pos).mpr hθ.2⟩
  rw [s1Sign_def, hfl, zpow_zero]

/-- For `θ ∈ [π, 2π)`, `s1Sign θ = -1`. -/
theorem s1Sign_eq_neg_one_of_mem_Ico {θ : ℝ} (hθ : θ ∈ Set.Ico Real.pi (2 * Real.pi)) :
    s1Sign θ = -1 := by
  have hsub : θ - Real.pi ∈ Set.Ico 0 Real.pi := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have h := s1Sign_add_pi (θ - Real.pi)
  rw [sub_add_cancel, s1Sign_eq_one_of_mem_Ico hsub] at h
  exact h

@[simp]
theorem s1Sign_zero : s1Sign 0 = 1 :=
  s1Sign_eq_one_of_mem_Ico ⟨le_rfl, Real.pi_pos⟩

/-- Every remainder `realModPi θ` belongs to `[0, π)`. -/
theorem realModPi_mem_Ico (θ : ℝ) : realModPi θ ∈ Set.Ico 0 Real.pi := by
  rw [realModPi_def]
  exact ⟨sub_nonneg.mpr ((le_div_iff₀ Real.pi_pos).mp (Int.floor_le (θ / Real.pi))),
    by linarith [(div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one (θ / Real.pi))]⟩

/-- Normalized quotient `(θ - realModPi θ) / π` equals `⌊θ / π⌋`. -/
theorem sub_realModPi_div_pi (θ : ℝ) : (θ - realModPi θ) / Real.pi = (⌊θ / Real.pi⌋ : ℝ) := by
  rw [realModPi_def]; field_simp [Real.pi_ne_zero]; ring

/-- Expression of `s1Sign θ` as `(-1) ^ ⌊(θ - realModPi θ) / π⌋`. -/
theorem s1Sign_eq_neg_one_zpow_mod (θ : ℝ) :
    s1Sign θ = (-1 : ℝ) ^ ⌊(θ - realModPi θ) / Real.pi⌋ := by
  rw [sub_realModPi_div_pi, Int.floor_intCast, s1Sign_def]

@[simp]
theorem s1Sign_realModPi (θ : ℝ) : s1Sign (realModPi θ) = 1 :=
  s1Sign_eq_one_of_mem_Ico (realModPi_mem_Ico θ)

private lemma neg_one_zpow_neg (θ : ℝ) :
    (-1 : ℝ) ^ (-⌊θ / Real.pi⌋) = s1Sign θ := by
  rw [zpow_neg, ← s1Sign_def]
  rcases s1Sign_eq_one_or_neg_one θ with h | h <;> rw [h] <;> norm_num

/-- Cosine of `realModPi θ` equals `s1Sign θ * Real.cos θ`. -/
theorem cos_realModPi (θ : ℝ) : Real.cos (realModPi θ) = s1Sign θ * Real.cos θ := by
  rw [realModPi_def, sub_eq_add_neg, ← neg_mul, ← Int.cast_neg,
    Real.cos_add_int_mul_pi, neg_one_zpow_neg]

/-- Sine of `realModPi θ` equals `s1Sign θ * Real.sin θ`. -/
theorem sin_realModPi (θ : ℝ) : Real.sin (realModPi θ) = s1Sign θ * Real.sin θ := by
  rw [realModPi_def, sub_eq_add_neg, ← neg_mul, ← Int.cast_neg,
    Real.sin_add_int_mul_pi, neg_one_zpow_neg]

/-! ### Simple Multicomplex Rotation Group and Angle Extraction -/

/-- Simple multicomplex rotation group `S^(2^n - 1)_{G_n}` inside `Multicomplex ℝ n`. -/
noncomputable def simpleRotGroup (n : ℕ) : Set (Multicomplex ℝ n) :=
  Multicomplex.rotProd n '' Multicomplex.fundamentalDomain n

/-- Definitional unfolding of `simpleRotGroup`. -/
theorem simpleRotGroup_def (n : ℕ) :
    simpleRotGroup n = Multicomplex.rotProd n '' Multicomplex.fundamentalDomain n := by rfl

@[simp]
theorem mem_simpleRotGroup_iff (n : ℕ) (w : Multicomplex ℝ n) :
    w ∈ simpleRotGroup n ↔
      ∃ θ ∈ Multicomplex.fundamentalDomain n, Multicomplex.rotProd n θ = w := by
  rw [simpleRotGroup_def]; rfl

/-- `simpleRotGroup n` coincides with the full range of `Multicomplex.rotProd n`. -/
theorem simpleRotGroup_eq_range (n : ℕ) :
    simpleRotGroup n = Set.range (Multicomplex.rotProd n) := by
  ext w; rw [mem_simpleRotGroup_iff]
  refine ⟨fun ⟨θ, _, hθ⟩ ↦ ⟨θ, hθ⟩, fun ⟨θ, hθ⟩ ↦ ?_⟩
  obtain ⟨θ', hmem, heq⟩ := Multicomplex.exists_fundamental_rotProd n θ
  exact ⟨θ', hmem, heq.trans hθ⟩

/-- Every `Multicomplex.rotProd n θ` belongs to `simpleRotGroup n`. -/
theorem rotProd_mem_simpleRotGroup {n : ℕ} (θ : Fin n → ℝ) :
    Multicomplex.rotProd n θ ∈ simpleRotGroup n := by
  rw [simpleRotGroup_eq_range]; exact Set.mem_range_self θ

/-- Every element of `simpleRotGroup n` has Euclidean norm `1`. -/
theorem norm_toEuclidean_eq_one_of_mem_simpleRotGroup {n : ℕ} {w : Multicomplex ℝ n}
    (hw : w ∈ simpleRotGroup n) : ‖Multicomplex.toEuclidean n w‖ = 1 := by
  rw [mem_simpleRotGroup_iff] at hw
  obtain ⟨θ, _, rfl⟩ := hw
  exact Multicomplex.norm_toEuclidean_rotProd n θ

/-- Canonical angle tuple in `Multicomplex.fundamentalDomain n` representing `w`. -/
noncomputable def rotAngleOf {n : ℕ} (w : simpleRotGroup n) : Fin n → ℝ :=
  Classical.choose ((mem_simpleRotGroup_iff n w.1).mp w.2)

/-- Explicit choice definition of `rotAngleOf`. -/
theorem rotAngleOf_def {n : ℕ} (w : simpleRotGroup n) :
    rotAngleOf w = Classical.choose ((mem_simpleRotGroup_iff n w.1).mp w.2) := by rfl

/-- The angle tuple `rotAngleOf w` always belongs to `Multicomplex.fundamentalDomain n`. -/
theorem rotAngleOf_mem {n : ℕ} (w : simpleRotGroup n) :
    rotAngleOf w ∈ Multicomplex.fundamentalDomain n := by
  rw [rotAngleOf_def]
  exact (Classical.choose_spec ((mem_simpleRotGroup_iff n w.1).mp w.2)).1

@[simp]
theorem rotProd_rotAngleOf {n : ℕ} (w : simpleRotGroup n) :
    Multicomplex.rotProd n (rotAngleOf w) = w.1 := by
  rw [rotAngleOf_def]
  exact (Classical.choose_spec ((mem_simpleRotGroup_iff n w.1).mp w.2)).2

/-- On `Multicomplex.fundamentalDomain n`, `rotAngleOf` inverts `Multicomplex.rotProd n`. -/
theorem rotAngleOf_rotProd {n : ℕ} {θ : Fin n → ℝ}
    (hθ : θ ∈ Multicomplex.fundamentalDomain n) :
    rotAngleOf ⟨Multicomplex.rotProd n θ, rotProd_mem_simpleRotGroup θ⟩ = θ :=
  Multicomplex.rotProd_injOn n (rotAngleOf_mem _) hθ (rotProd_rotAngleOf _)

/-- Characterization of `rotAngleOf w = θ` for `θ ∈ Multicomplex.fundamentalDomain n`. -/
theorem rotAngleOf_eq_iff {n : ℕ} (w : simpleRotGroup n) {θ : Fin n → ℝ}
    (hθ : θ ∈ Multicomplex.fundamentalDomain n) :
    rotAngleOf w = θ ↔ Multicomplex.rotProd n θ = w.1 :=
  ⟨fun h ↦ h ▸ rotProd_rotAngleOf w,
    fun h ↦ Multicomplex.rotProd_injOn n (rotAngleOf_mem w) hθ
      ((rotProd_rotAngleOf w).trans h.symm)⟩

/-! ### Recursive Particular Sphere Orientation and Angle Boxes -/

/-- Left-half angle subtuple `θ₁, ..., θ_(2^n - 1)` of a `(2^(n+1) - 1)`-angle tuple. -/
def spLeftAngles {n : ℕ} (θ : Fin (2 ^ (n + 1) - 1) → ℝ) : Fin (2 ^ n - 1) → ℝ :=
  fun i ↦ θ ⟨i.val, by
    have := Nat.one_le_two_pow (n := n)
    have := Nat.pow_succ 2 n
    omega⟩

/-- Explicit formula for `spLeftAngles`. -/
theorem spLeftAngles_def {n : ℕ} (θ : Fin (2 ^ (n + 1) - 1) → ℝ) :
    spLeftAngles θ = fun i : Fin (2 ^ n - 1) ↦ θ ⟨i.val, by
      have := Nat.one_le_two_pow (n := n); have := Nat.pow_succ 2 n; omega⟩ := by rfl

@[simp]
theorem spLeftAngles_apply {n : ℕ} (θ : Fin (2 ^ (n + 1) - 1) → ℝ) (i : Fin (2 ^ n - 1)) :
    spLeftAngles θ i = θ ⟨i.val, by
      have := Nat.one_le_two_pow (n := n); have := Nat.pow_succ 2 n; omega⟩ := by rfl

/-- Right-half angle subtuple `θ_(2^n), ..., θ_(2^(n+1) - 2)` of a `(2^(n+1) - 1)`-tuple. -/
def spRightAngles {n : ℕ} (θ : Fin (2 ^ (n + 1) - 1) → ℝ) : Fin (2 ^ n - 1) → ℝ :=
  fun i ↦ θ ⟨(2 ^ n - 1) + i.val, by
    have := Nat.one_le_two_pow (n := n)
    have := Nat.pow_succ 2 n
    omega⟩

/-- Explicit formula for `spRightAngles`. -/
theorem spRightAngles_def {n : ℕ} (θ : Fin (2 ^ (n + 1) - 1) → ℝ) :
    spRightAngles θ = fun i : Fin (2 ^ n - 1) ↦ θ ⟨(2 ^ n - 1) + i.val, by
      have := Nat.one_le_two_pow (n := n); have := Nat.pow_succ 2 n; omega⟩ := by rfl

@[simp]
theorem spRightAngles_apply {n : ℕ} (θ : Fin (2 ^ (n + 1) - 1) → ℝ) (i : Fin (2 ^ n - 1)) :
    spRightAngles θ i = θ ⟨(2 ^ n - 1) + i.val, by
      have := Nat.one_le_two_pow (n := n); have := Nat.pow_succ 2 n; omega⟩ := by rfl

/-- Final join angle `θ_(2^(n+1) - 1)` of a `(2^(n+1) - 1)`-angle tuple. -/
def spLastAngle {n : ℕ} (θ : Fin (2 ^ (n + 1) - 1) → ℝ) : ℝ :=
  θ ⟨2 ^ (n + 1) - 2, by
    have := Nat.one_le_two_pow (n := n)
    have := Nat.pow_succ 2 n
    omega⟩

/-- Explicit formula for `spLastAngle`. -/
theorem spLastAngle_def {n : ℕ} (θ : Fin (2 ^ (n + 1) - 1) → ℝ) :
    spLastAngle θ = θ ⟨2 ^ (n + 1) - 2, by
      have := Nat.one_le_two_pow (n := n); have := Nat.pow_succ 2 n; omega⟩ := by rfl

/-- Recursive positive-hemisphere polyspherical vector in `ℝ^(2^n)`. -/
noncomputable def spPlusVec : (n : ℕ) → (Fin (2 ^ n - 1) → ℝ) → EuclideanSpace ℝ (Fin (2 ^ n))
  | 0, _ => EuclideanSpace.single 0 1
  | n + 1, θ =>
    (EuclideanSpace.equiv (Fin (2 ^ (n + 1))) ℝ).symm fun i ↦
      Geometry.Sphere.polysphericalJoinVec
        (spPlusVec n (spLeftAngles θ))
        (spPlusVec n (spRightAngles θ))
        (spLastAngle θ)
        (Fin.cast (by rw [Nat.pow_succ]; omega) i)

@[simp]
theorem spPlusVec_zero_dim (θ : Fin (2 ^ 0 - 1) → ℝ) :
    spPlusVec 0 θ = EuclideanSpace.single 0 1 := by rfl

/-- Inductive join relation for `spPlusVec (n + 1)`. -/
theorem spPlusVec_succ (n : ℕ) (θ : Fin (2 ^ (n + 1) - 1) → ℝ) (i : Fin (2 ^ (n + 1))) :
    spPlusVec (n + 1) θ i =
      Geometry.Sphere.polysphericalJoinVec
        (spPlusVec n (spLeftAngles θ))
        (spPlusVec n (spRightAngles θ))
        (spLastAngle θ)
        (Fin.cast (by rw [Nat.pow_succ]; omega) i) := by rfl

/-- Left-block coordinate evaluation of `spPlusVec (n + 1)`. -/
@[simp]
theorem spPlusVec_succ_left (n : ℕ) (θ : Fin (2 ^ (n + 1) - 1) → ℝ) (i : Fin (2 ^ n)) :
    spPlusVec (n + 1) θ ⟨i.val, by have := Nat.pow_succ 2 n; have := i.isLt; omega⟩ =
      Real.cos (spLastAngle θ) * spPlusVec n (spLeftAngles θ) i := by
  rw [spPlusVec_succ]
  have hcast : Fin.cast (by rw [Nat.pow_succ]; omega : 2 ^ (n + 1) = 2 ^ n + 2 ^ n)
      ⟨i.val, by have := Nat.pow_succ 2 n; have := i.isLt; omega⟩ =
      Fin.castAdd (2 ^ n) i := Fin.ext rfl
  rw [hcast, Geometry.Sphere.polysphericalJoinVec_castAdd]

/-- Right-block coordinate evaluation of `spPlusVec (n + 1)`. -/
@[simp]
theorem spPlusVec_succ_right (n : ℕ) (θ : Fin (2 ^ (n + 1) - 1) → ℝ) (i : Fin (2 ^ n)) :
    spPlusVec (n + 1) θ ⟨2 ^ n + i.val, by have := Nat.pow_succ 2 n; have := i.isLt; omega⟩ =
      Real.sin (spLastAngle θ) * spPlusVec n (spRightAngles θ) i := by
  rw [spPlusVec_succ]
  have hcast : Fin.cast (by rw [Nat.pow_succ]; omega : 2 ^ (n + 1) = 2 ^ n + 2 ^ n)
      ⟨2 ^ n + i.val, by have := Nat.pow_succ 2 n; have := i.isLt; omega⟩ =
      Fin.natAdd (2 ^ n) i := Fin.ext rfl
  rw [hcast, Geometry.Sphere.polysphericalJoinVec_natAdd]

/-- Recursive particular orientation vector `S^(2^n - 1)_p` in `ℝ^(2^n)`. -/
noncomputable def spFullVec : (n : ℕ) → (Fin (2 ^ n - 1) → ℝ) → EuclideanSpace ℝ (Fin (2 ^ n))
  | 0, _ => EuclideanSpace.single 0 1
  | n + 1, θ =>
    (EuclideanSpace.equiv (Fin (2 ^ (n + 1))) ℝ).symm fun i ↦
      Geometry.Sphere.polysphericalJoinVec
        (spPlusVec n (spLeftAngles θ))
        (spFullVec n (spRightAngles θ))
        (spLastAngle θ)
        (Fin.cast (by rw [Nat.pow_succ]; omega) i)

@[simp]
theorem spFullVec_zero_dim (θ : Fin (2 ^ 0 - 1) → ℝ) :
    spFullVec 0 θ = EuclideanSpace.single 0 1 := by rfl

/-- Inductive join relation for `spFullVec (n + 1)`. -/
theorem spFullVec_succ (n : ℕ) (θ : Fin (2 ^ (n + 1) - 1) → ℝ) (i : Fin (2 ^ (n + 1))) :
    spFullVec (n + 1) θ i =
      Geometry.Sphere.polysphericalJoinVec
        (spPlusVec n (spLeftAngles θ))
        (spFullVec n (spRightAngles θ))
        (spLastAngle θ)
        (Fin.cast (by rw [Nat.pow_succ]; omega) i) := by rfl

/-- Left-block coordinate evaluation of `spFullVec (n + 1)`. -/
@[simp]
theorem spFullVec_succ_left (n : ℕ) (θ : Fin (2 ^ (n + 1) - 1) → ℝ) (i : Fin (2 ^ n)) :
    spFullVec (n + 1) θ ⟨i.val, by have := Nat.pow_succ 2 n; have := i.isLt; omega⟩ =
      Real.cos (spLastAngle θ) * spPlusVec n (spLeftAngles θ) i := by
  rw [spFullVec_succ]
  have hcast : Fin.cast (by rw [Nat.pow_succ]; omega : 2 ^ (n + 1) = 2 ^ n + 2 ^ n)
      ⟨i.val, by have := Nat.pow_succ 2 n; have := i.isLt; omega⟩ =
      Fin.castAdd (2 ^ n) i := Fin.ext rfl
  rw [hcast, Geometry.Sphere.polysphericalJoinVec_castAdd]

/-- Right-block coordinate evaluation of `spFullVec (n + 1)`. -/
@[simp]
theorem spFullVec_succ_right (n : ℕ) (θ : Fin (2 ^ (n + 1) - 1) → ℝ) (i : Fin (2 ^ n)) :
    spFullVec (n + 1) θ ⟨2 ^ n + i.val, by have := Nat.pow_succ 2 n; have := i.isLt; omega⟩ =
      Real.sin (spLastAngle θ) * spFullVec n (spRightAngles θ) i := by
  rw [spFullVec_succ]
  have hcast : Fin.cast (by rw [Nat.pow_succ]; omega : 2 ^ (n + 1) = 2 ^ n + 2 ^ n)
      ⟨2 ^ n + i.val, by have := Nat.pow_succ 2 n; have := i.isLt; omega⟩ =
      Fin.natAdd (2 ^ n) i := Fin.ext rfl
  rw [hcast, Geometry.Sphere.polysphericalJoinVec_natAdd]

private lemma norm_eq_join_cast {m k : ℕ} (e : m + m = k) (v : EuclideanSpace ℝ (Fin k))
    (u : EuclideanSpace ℝ (Fin (m + m))) (hv : ∀ i : Fin k, v i = u (Fin.cast e.symm i)) :
    ‖v‖ = ‖u‖ := by
  have hsq : ‖v‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hsum : ∑ i : Fin k, ‖v i‖ ^ 2 = ∑ i : Fin k, ‖u (Fin.cast e.symm i)‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hv i]
    rw [hsum]
    exact Fintype.sum_equiv (Fin.castOrderIso e.symm).toEquiv _ _ fun _ ↦ rfl
  have h1 : ‖v‖ ^ 2 - ‖u‖ ^ 2 = 0 := sub_eq_zero.mpr hsq
  nlinarith [norm_nonneg v, norm_nonneg u]

/-- Every vector `spPlusVec n θ` has unit Euclidean norm. -/
theorem norm_spPlusVec (n : ℕ) (θ : Fin (2 ^ n - 1) → ℝ) : ‖spPlusVec n θ‖ = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [norm_eq_join_cast (by rw [Nat.pow_succ]; omega : 2 ^ n + 2 ^ n = 2 ^ (n + 1))
      (spPlusVec (n + 1) θ) _ (spPlusVec_succ n θ)]
    exact Geometry.Sphere.norm_polysphericalJoinVec
      (ih (spLeftAngles θ)) (ih (spRightAngles θ)) (spLastAngle θ)

/-- Every vector `spFullVec n θ` has unit Euclidean norm. -/
theorem norm_spFullVec (n : ℕ) (θ : Fin (2 ^ n - 1) → ℝ) : ‖spFullVec n θ‖ = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [norm_eq_join_cast (by rw [Nat.pow_succ]; omega : 2 ^ n + 2 ^ n = 2 ^ (n + 1))
      (spFullVec (n + 1) θ) _ (spFullVec_succ n θ)]
    exact Geometry.Sphere.norm_polysphericalJoinVec
      (norm_spPlusVec n (spLeftAngles θ)) (ih (spRightAngles θ)) (spLastAngle θ)

/-- Every vector `spPlusVec n θ` lies on the unit sphere in `ℝ^(2^n)`. -/
theorem spPlusVec_mem_sphere (n : ℕ) (θ : Fin (2 ^ n - 1) → ℝ) :
    spPlusVec n θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 ^ n))) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]; exact norm_spPlusVec n θ

/-- Every vector `spFullVec n θ` lies on the unit sphere in `ℝ^(2^n)`. -/
theorem spFullVec_mem_sphere (n : ℕ) (θ : Fin (2 ^ n - 1) → ℝ) :
    spFullVec n θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 ^ n))) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]; exact norm_spFullVec n θ

/-- Sphere-valued positive-hemisphere map `spPlusVec` into `S^(2^n - 1)`. -/
noncomputable def spPlusSphere (n : ℕ) (θ : Fin (2 ^ n - 1) → ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 ^ n))) 1 :=
  ⟨spPlusVec n θ, spPlusVec_mem_sphere n θ⟩

/-- Definitional unfolding of `spPlusSphere`. -/
theorem spPlusSphere_def (n : ℕ) (θ : Fin (2 ^ n - 1) → ℝ) :
    spPlusSphere n θ = ⟨spPlusVec n θ, spPlusVec_mem_sphere n θ⟩ := by rfl

@[simp, grind =]
theorem coe_spPlusSphere (n : ℕ) (θ : Fin (2 ^ n - 1) → ℝ) :
    (spPlusSphere n θ : EuclideanSpace ℝ (Fin (2 ^ n))) = spPlusVec n θ := by rfl

/-- Sphere-valued particular orientation map `spFullVec` into `S^(2^n - 1)`. -/
noncomputable def spFullSphere (n : ℕ) (θ : Fin (2 ^ n - 1) → ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 ^ n))) 1 :=
  ⟨spFullVec n θ, spFullVec_mem_sphere n θ⟩

/-- Definitional unfolding of `spFullSphere`. -/
theorem spFullSphere_def (n : ℕ) (θ : Fin (2 ^ n - 1) → ℝ) :
    spFullSphere n θ = ⟨spFullVec n θ, spFullVec_mem_sphere n θ⟩ := by rfl

@[simp, grind =]
theorem coe_spFullSphere (n : ℕ) (θ : Fin (2 ^ n - 1) → ℝ) :
    (spFullSphere n θ : EuclideanSpace ℝ (Fin (2 ^ n))) = spFullVec n θ := by rfl

/-- Positive-hemisphere angle box `[0, π)^(2^n - 1)` for `spPlusVec n`. -/
def spPlusBox (n : ℕ) : Set (Fin (2 ^ n - 1) → ℝ) :=
  {θ | ∀ i, θ i ∈ Set.Ico 0 Real.pi}

/-- Definitional unfolding of `spPlusBox`. -/
theorem spPlusBox_def (n : ℕ) :
    spPlusBox n = {θ : Fin (2 ^ n - 1) → ℝ | ∀ i, θ i ∈ Set.Ico 0 Real.pi} := by rfl

@[simp, grind =]
theorem mem_spPlusBox_iff {n : ℕ} {θ : Fin (2 ^ n - 1) → ℝ} :
    θ ∈ spPlusBox n ↔ ∀ i, θ i ∈ Set.Ico 0 Real.pi := by
  rw [spPlusBox_def]; rfl

/-- Splitting characterization of `spPlusBox (n + 1)`. -/
theorem mem_spPlusBox_succ_iff {n : ℕ} {θ : Fin (2 ^ (n + 1) - 1) → ℝ} :
    θ ∈ spPlusBox (n + 1) ↔
      spLeftAngles θ ∈ spPlusBox n ∧ spRightAngles θ ∈ spPlusBox n ∧
        spLastAngle θ ∈ Set.Ico 0 Real.pi := by
  rw [mem_spPlusBox_iff, mem_spPlusBox_iff, mem_spPlusBox_iff]
  refine ⟨fun h ↦ ⟨fun i ↦ h _, fun i ↦ h _, h _⟩, fun ⟨hL, hR, hlast⟩ k ↦ ?_⟩
  have hpow := Nat.one_le_two_pow (n := n)
  have hpow2 : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
  have hk_lt : k.val < 2 ^ (n + 1) - 1 := k.isLt
  by_cases h1 : k.val < 2 ^ n - 1
  · exact hL ⟨k.val, h1⟩
  · by_cases h2 : k.val < 2 ^ (n + 1) - 2
    · have hR' := hR ⟨k.val - (2 ^ n - 1), by omega⟩
      simpa [spRightAngles_apply, Nat.add_sub_cancel' (not_lt.mp h1)] using hR'
    · have hlast' : k = ⟨2 ^ (n + 1) - 2, by omega⟩ := by ext; dsimp only; omega
      simpa [hlast', spLastAngle_def] using hlast

/-- Full-sphere particular angle box for `spFullVec n`. -/
def spFullBox : (n : ℕ) → Set (Fin (2 ^ n - 1) → ℝ)
  | 0 => Set.univ
  | 1 => {θ | θ ⟨0, by decide⟩ ∈ Set.Ico 0 (2 * Real.pi)}
  | n + 2 =>
    {θ | spLeftAngles θ ∈ spPlusBox (n + 1) ∧
         spRightAngles θ ∈ spFullBox (n + 1) ∧
         spLastAngle θ ∈ Set.Icc 0 Real.pi}

@[simp]
theorem mem_spFullBox_zero (θ : Fin (2 ^ 0 - 1) → ℝ) : θ ∈ spFullBox 0 := by
  rw [spFullBox]; trivial

@[simp]
theorem mem_spFullBox_one_iff (θ : Fin (2 ^ 1 - 1) → ℝ) :
    θ ∈ spFullBox 1 ↔ θ ⟨0, by decide⟩ ∈ Set.Ico 0 (2 * Real.pi) := by
  rw [spFullBox]; rfl

@[simp]
theorem mem_spFullBox_succ_succ_iff {n : ℕ} (θ : Fin (2 ^ (n + 2) - 1) → ℝ) :
    θ ∈ spFullBox (n + 2) ↔
      spLeftAngles θ ∈ spPlusBox (n + 1) ∧
        spRightAngles θ ∈ spFullBox (n + 1) ∧
        spLastAngle θ ∈ Set.Icc 0 Real.pi := by
  rw [spFullBox]; rfl

/-- Characterization of membership in `spFullBox n`. -/
theorem mem_spFullBox_iff {n : ℕ} (θ : Fin (2 ^ n - 1) → ℝ) :
    θ ∈ spFullBox n ↔
      match n, θ with
      | 0, _ => True
      | 1, θ => θ ⟨0, by decide⟩ ∈ Set.Ico 0 (2 * Real.pi)
      | n + 2, θ =>
        spLeftAngles θ ∈ spPlusBox (n + 1) ∧
          spRightAngles θ ∈ spFullBox (n + 1) ∧
          spLastAngle θ ∈ Set.Icc 0 Real.pi := by
  cases n with
  | zero => exact iff_true_intro (mem_spFullBox_zero θ)
  | succ m =>
    cases m with
    | zero => exact mem_spFullBox_one_iff θ
    | succ p => exact mem_spFullBox_succ_succ_iff θ

/-- Every tuple in `spPlusBox n` lies in `spFullBox n`. -/
theorem spPlusBox_subset_spFullBox (n : ℕ) : spPlusBox n ⊆ spFullBox n := by
  induction n with
  | zero => intro θ _; exact mem_spFullBox_zero θ
  | succ m ih =>
    cases m with
    | zero =>
      intro θ hθ
      rw [mem_spFullBox_one_iff]
      rw [mem_spPlusBox_iff] at hθ
      exact ⟨(hθ ⟨0, by decide⟩).1, (hθ ⟨0, by decide⟩).2.trans (by linarith [Real.pi_pos])⟩
    | succ p =>
      intro θ hθ
      rw [mem_spPlusBox_succ_iff] at hθ
      rw [mem_spFullBox_succ_succ_iff]
      exact ⟨hθ.1, ih hθ.2.1, ⟨hθ.2.2.1, hθ.2.2.2.le⟩⟩

/-- Every coordinate of `θ ∈ spFullBox n` lies in `[0, 2π)`. -/
theorem spFullBox_coord_mem_Ico {n : ℕ} {θ : Fin (2 ^ n - 1) → ℝ}
    (hθ : θ ∈ spFullBox n) (k : Fin (2 ^ n - 1)) : θ k ∈ Set.Ico 0 (2 * Real.pi) := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    cases m with
    | zero =>
      rw [mem_spFullBox_one_iff] at hθ
      have hk0 : k = ⟨0, by decide⟩ := by ext; have := k.isLt; simp at this; omega
      exact hk0 ▸ hθ
    | succ p =>
      rw [mem_spFullBox_succ_succ_iff, mem_spPlusBox_iff, spLastAngle_def] at hθ
      have hpow := Nat.one_le_two_pow (n := p + 1)
      have hpow2 : 2 ^ (p + 2) = 2 ^ (p + 1) * 2 := Nat.pow_succ 2 (p + 1)
      have hk_lt : k.val < 2 ^ (p + 2) - 1 := k.isLt
      by_cases h1 : k.val < 2 ^ (p + 1) - 1
      · have hk1 := hθ.1 ⟨k.val, h1⟩
        exact ⟨hk1.1, hk1.2.trans (by linarith [Real.pi_pos])⟩
      · by_cases h2 : k.val < 2 ^ (p + 2) - 2
        · have hR := ih hθ.2.1 ⟨k.val - (2 ^ (p + 1) - 1), by omega⟩
          simpa [spRightAngles_apply, Nat.add_sub_cancel' (not_lt.mp h1)] using hR
        · have hlast : k = ⟨2 ^ (p + 2) - 2, by omega⟩ := by ext; dsimp only; omega
          have hcc := hlast ▸ hθ.2.2
          exact ⟨hcc.1, hcc.2.trans_lt (by linarith [Real.pi_pos])⟩

/-- Every left-half coordinate (`k < 2^(n+1) - 1`) of `θ ∈ spFullBox (n + 2)` lies in `[0, π)`.
-/
theorem spFullBox_left_coord_mem_Ico {n : ℕ} {θ : Fin (2 ^ (n + 2) - 1) → ℝ}
    (hθ : θ ∈ spFullBox (n + 2)) {k : Fin (2 ^ (n + 2) - 1)}
    (hk : k.val < 2 ^ (n + 1) - 1) : θ k ∈ Set.Ico 0 Real.pi :=
  (mem_spPlusBox_iff.mp ((mem_spFullBox_succ_succ_iff θ).mp hθ).1) ⟨k.val, hk⟩

/-- The pivot coordinate `2^n - n - 1` of `θ ∈ spFullBox n` lies in `[0, 2π)`. -/
theorem spFullBox_pivot_coord_mem_Ico {n : ℕ} (hn : 1 ≤ n) {θ : Fin (2 ^ n - 1) → ℝ}
    (hθ : θ ∈ spFullBox n) :
    θ ⟨2 ^ n - n - 1, Nat.lt_sub_of_add_lt (by
      have := Nat.lt_two_pow_self (n := n); omega)⟩ ∈ Set.Ico 0 (2 * Real.pi) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => exact (mem_spFullBox_one_iff θ).mp hθ
    | succ p =>
      have hR := ih (by omega) ((mem_spFullBox_succ_succ_iff θ).mp hθ).2.1
      have h1 := Nat.lt_two_pow_self (n := p + 1)
      have hpow : 2 ^ (p + 2) = 2 ^ (p + 1) * 2 := Nat.pow_succ 2 (p + 1)
      have heq : (2 ^ (p + 1) - 1) + (2 ^ (p + 1) - (p + 1) - 1) =
          2 ^ (p + 2) - (p + 2) - 1 := by omega
      simpa [spRightAngles_apply, heq] using hR

/-- For `2 ≤ n`, the final coordinate `2^n - 2` of `θ ∈ spFullBox n` lies in `[0, π]`. -/
theorem spFullBox_coord_last_mem {n : ℕ} (hn : 2 ≤ n) {θ : Fin (2 ^ n - 1) → ℝ}
    (hθ : θ ∈ spFullBox n) :
    θ ⟨2 ^ n - 2, by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hn; omega⟩ ∈
      Set.Icc 0 Real.pi := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h := ((mem_spFullBox_succ_succ_iff θ).mp hθ).2.2
  rwa [spLastAngle_def] at h

/-! ### Dyadic Index Partition and Contraction Map -/

/-- Recursive `1`-based dyadic index partition `Θ^(2^m - 1)_ℓ`. -/
def thetaSet1Based (m : ℕ) : ℕ → Finset ℕ
  | 0 => {2 ^ m - 1}
  | ℓ + 1 => (thetaSet1Based m ℓ).image (· + 2 ^ (m + ℓ) - 1) ∪ thetaSet1Based m ℓ

@[simp]
theorem thetaSet1Based_zero (m : ℕ) : thetaSet1Based m 0 = {2 ^ m - 1} := by rfl

@[simp]
theorem thetaSet1Based_succ (m ℓ : ℕ) :
    thetaSet1Based m (ℓ + 1) =
      (thetaSet1Based m ℓ).image (· + 2 ^ (m + ℓ) - 1) ∪ thetaSet1Based m ℓ := by rfl

/-- Extracted `n`-tuple of rotation angles induced by the contraction on `Fin (2^n - 1) → ℝ`. -/
noncomputable def contractionAngles (n : ℕ) (hn : 1 ≤ n)
    (θ : Fin (2 ^ n - 1) → ℝ) : Fin n → ℝ :=
  fun k ↦
    if k.val = 0 then
      let θ₀ := θ ⟨2 ^ n - n - 1, Nat.lt_sub_of_add_lt (by
        have := Nat.lt_two_pow_self (n := n); omega)⟩
      if 2 ≤ n ∧ θ ⟨2 ^ n - 2, by
          have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hn; omega⟩ = Real.pi then
        if θ₀ < Real.pi then θ₀ + Real.pi else θ₀ - Real.pi
      else θ₀
    else if k.val + 1 = n ∧ θ ⟨2 ^ n - 2, by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hn; omega⟩ = Real.pi then 0
    else θ ⟨2 ^ (k.val + 1) - 2, by
      have h1 : 2 ^ (k.val + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) k.isLt
      have h2 : 2 ≤ 2 ^ (k.val + 1) := Nat.le_self_pow (Nat.succ_ne_zero k.val) 2
      omega⟩

/-- Definitional unfolding of `contractionAngles`. -/
theorem contractionAngles_def (n : ℕ) (hn : 1 ≤ n) (θ : Fin (2 ^ n - 1) → ℝ) (k : Fin n) :
    contractionAngles n hn θ k =
      if k.val = 0 then
        let θ₀ := θ ⟨2 ^ n - n - 1, Nat.lt_sub_of_add_lt (by
          have := Nat.lt_two_pow_self (n := n); omega)⟩
        if 2 ≤ n ∧ θ ⟨2 ^ n - 2, by
            have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hn; omega⟩ = Real.pi then
          if θ₀ < Real.pi then θ₀ + Real.pi else θ₀ - Real.pi
        else θ₀
      else if k.val + 1 = n ∧ θ ⟨2 ^ n - 2, by
          have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hn; omega⟩ = Real.pi then 0
      else θ ⟨2 ^ (k.val + 1) - 2, by
        have h1 : 2 ^ (k.val + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) k.isLt
        have h2 : 2 ≤ 2 ^ (k.val + 1) := Nat.le_self_pow (Nat.succ_ne_zero k.val) 2
        omega⟩ := by rfl

@[simp]
theorem contractionAngles_one (θ : Fin (2 ^ 1 - 1) → ℝ) :
    contractionAngles 1 le_rfl θ 0 = θ ⟨0, by decide⟩ := by
  rw [contractionAngles_def]
  simp

/-- Zero-th coordinate evaluation of `contractionAngles` when `2 ≤ n`. -/
theorem contractionAngles_apply_zero {n : ℕ} (hn : 2 ≤ n) (θ : Fin (2 ^ n - 1) → ℝ) :
    contractionAngles n (by omega) θ ⟨0, by omega⟩ =
      let θ₀ := θ ⟨2 ^ n - n - 1, Nat.lt_sub_of_add_lt (by
        have := Nat.lt_two_pow_self (n := n); omega)⟩
      if θ ⟨2 ^ n - 2, by
          have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ n); omega⟩ =
          Real.pi then
        if θ₀ < Real.pi then θ₀ + Real.pi else θ₀ - Real.pi
      else θ₀ := by
  rw [contractionAngles_def]
  simp [hn]

/-- Positive-index coordinate evaluation of `contractionAngles`. -/
theorem contractionAngles_apply_pos {n : ℕ} (hn : 1 ≤ n) (θ : Fin (2 ^ n - 1) → ℝ)
    {k : Fin n} (hk : 0 < k.val) :
    contractionAngles n hn θ k =
      if k.val + 1 = n ∧ θ ⟨2 ^ n - 2, by
          have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hn; omega⟩ = Real.pi then 0
      else θ ⟨2 ^ (k.val + 1) - 2, by
        have h1 : 2 ^ (k.val + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) k.isLt
        have h2 : 2 ≤ 2 ^ (k.val + 1) := Nat.le_self_pow (Nat.succ_ne_zero k.val) 2
        omega⟩ := by
  rw [contractionAngles_def]
  simp [Nat.ne_of_gt hk]

/-- For `θ ∈ spFullBox n`, `contractionAngles n hn θ` lies in `Multicomplex.fundamentalDomain n`.
-/
theorem contractionAngles_mem_fundamentalDomain {n : ℕ} (hn : 1 ≤ n)
    {θ : Fin (2 ^ n - 1) → ℝ} (hθ : θ ∈ spFullBox n) :
    contractionAngles n hn θ ∈ Multicomplex.fundamentalDomain n := by
  rw [Multicomplex.mem_fundamentalDomain_iff]
  refine ⟨fun _ ↦ ?_, fun k hk ↦ ?_⟩
  · by_cases hn2 : 2 ≤ n
    · rw [show (⟨0, hn⟩ : Fin n) = ⟨0, by omega⟩ from rfl, contractionAngles_apply_zero hn2]
      have hpiv := spFullBox_pivot_coord_mem_Ico hn hθ
      dsimp only
      split_ifs with hpi hlt
      · exact ⟨by linarith [hpiv.1, Real.pi_pos], by linarith⟩
      · exact ⟨by linarith [not_lt.mp hlt], by linarith [hpiv.2, Real.pi_pos]⟩
      · exact hpiv
    · obtain rfl : n = 1 := by omega
      simpa using (mem_spFullBox_one_iff θ).mp hθ
  · rw [contractionAngles_apply_pos hn θ hk]
    have hn2 : 2 ≤ n := by omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    split_ifs with hlast
    · exact ⟨le_rfl, Real.pi_pos⟩
    · by_cases hkn : k.val + 1 = m + 2
      · have hne : θ ⟨2 ^ (m + 2) - 2, by
            have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hn; omega⟩ ≠ Real.pi :=
          fun heq ↦ hlast ⟨hkn, heq⟩
        have hcc := spFullBox_coord_last_mem hn2 hθ
        have heqIdx : (⟨2 ^ (k.val + 1) - 2, by
            have h1 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) k.isLt
            have h2 := Nat.le_self_pow (Nat.succ_ne_zero k.val) 2
            omega⟩ : Fin (2 ^ (m + 2) - 1)) =
            ⟨2 ^ (m + 2) - 2, by
              have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hn; omega⟩ := by
          ext; simp [hkn]
        rw [heqIdx]
        exact ⟨hcc.1, lt_of_le_of_ne hcc.2 hne⟩
      · have hlt : k.val + 1 ≤ m + 1 := by omega
        have hpow : 2 ^ (k.val + 1) ≤ 2 ^ (m + 1) :=
          Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hlt
        have hpow1 : 2 ≤ 2 ^ (k.val + 1) := Nat.le_self_pow (Nat.succ_ne_zero k.val) 2
        exact spFullBox_left_coord_mem_Ico hθ (by dsimp only; omega)

/-- Contraction map from `S^(2^n - 1)_p` angle parameters into `simpleRotGroup n`. -/
noncomputable def contractionGen (n : ℕ) (hn : 1 ≤ n)
    (θ : Fin (2 ^ n - 1) → ℝ) : simpleRotGroup n :=
  ⟨Multicomplex.rotProd n (contractionAngles n hn θ), rotProd_mem_simpleRotGroup _⟩

/-- Definitional unfolding of `contractionGen`. -/
theorem contractionGen_def (n : ℕ) (hn : 1 ≤ n) (θ : Fin (2 ^ n - 1) → ℝ) :
    contractionGen n hn θ =
      ⟨Multicomplex.rotProd n (contractionAngles n hn θ), rotProd_mem_simpleRotGroup _⟩ := by
  rfl

@[simp]
theorem contractionGen_coe (n : ℕ) (hn : 1 ≤ n) (θ : Fin (2 ^ n - 1) → ℝ) :
    (contractionGen n hn θ : Multicomplex ℝ n) =
      Multicomplex.rotProd n (contractionAngles n hn θ) := by rfl

/-- Angle recovery for `contractionGen` on `spFullBox n`. -/
theorem rotAngleOf_contractionGen {n : ℕ} (hn : 1 ≤ n) {θ : Fin (2 ^ n - 1) → ℝ}
    (hθ : θ ∈ spFullBox n) :
    rotAngleOf (contractionGen n hn θ) = contractionAngles n hn θ :=
  rotAngleOf_rotProd (contractionAngles_mem_fundamentalDomain hn hθ)

/-! ### General LG Projection, Invariance, Composite Map, and Singular Locus -/

/-- General LG projection formula in `ℝ^(n + 1)` evaluated on an angle tuple `θ : Fin n → ℝ`. -/
noncomputable def projAngles (n : ℕ) (θ : Fin n → ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm <|
    Fin.cases (∏ k : Fin n, Real.cos (θ k)) fun k ↦
      Real.sin (θ k) * (∏ ℓ ∈ Finset.Ioi k, Real.cos (θ ℓ)) *
        (∏ m ∈ Finset.Iio k, s1Sign (θ m))

/-- Definitional unfolding of `projAngles`. -/
theorem projAngles_def (n : ℕ) (θ : Fin n → ℝ) :
    projAngles n θ = (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
      (Fin.cases (∏ k : Fin n, Real.cos (θ k)) fun k ↦
        Real.sin (θ k) * (∏ ℓ ∈ Finset.Ioi k, Real.cos (θ ℓ)) *
          (∏ m ∈ Finset.Iio k, s1Sign (θ m))) := by rfl

@[simp, grind =]
theorem projAngles_apply (n : ℕ) (θ : Fin n → ℝ) (i : Fin (n + 1)) :
    projAngles n θ i = Fin.cases (∏ k : Fin n, Real.cos (θ k)) (fun k ↦
      Real.sin (θ k) * (∏ ℓ ∈ Finset.Ioi k, Real.cos (θ ℓ)) *
        (∏ m ∈ Finset.Iio k, s1Sign (θ m))) i := by rfl

/-- Zero-th coordinate of `projAngles`. -/
theorem projAngles_zero (n : ℕ) (θ : Fin n → ℝ) :
    projAngles n θ 0 = ∏ k : Fin n, Real.cos (θ k) := by simp

/-- Successor coordinate of `projAngles`. -/
theorem projAngles_succ_index {n : ℕ} (θ : Fin n → ℝ) (k : Fin n) :
    projAngles n θ k.succ =
      Real.sin (θ k) * (∏ ℓ ∈ Finset.Ioi k, Real.cos (θ ℓ)) *
        (∏ m ∈ Finset.Iio k, s1Sign (θ m)) := by simp

/-- Every vector `projAngles n θ` has unit Euclidean norm. -/
theorem norm_projAngles (n : ℕ) (θ : Fin n → ℝ) : ‖projAngles n θ‖ = 1 := by
  have hsq : ‖projAngles n θ‖ ^ 2 = ‖Geometry.Sphere.polysphericalCoord n θ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · simp
    · have hsign : (∏ m ∈ Finset.Iio k, s1Sign (θ m)) ^ 2 = 1 := by
        rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun m _ ↦ s1Sign_sq (θ m)
      simp only [Real.norm_eq_abs, sq_abs, projAngles_succ_index,
        Geometry.Sphere.polysphericalCoord_succ_index, mul_pow, hsign, mul_one]
  rw [Geometry.Sphere.norm_polysphericalCoord, one_pow] at hsq
  have hdiff : ‖projAngles n θ‖ ^ 2 - 1 ^ 2 = 0 := by linarith
  nlinarith [norm_nonneg (projAngles n θ)]

/-- Every vector `projAngles n θ` lies on `S^n`. -/
theorem projAngles_mem_sphere (n : ℕ) (θ : Fin n → ℝ) :
    projAngles n θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]; exact norm_projAngles n θ

/-- Sphere-valued LG projection `projAngles` into `S^n`. -/
noncomputable def projAnglesSphere (n : ℕ) (θ : Fin n → ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  ⟨projAngles n θ, projAngles_mem_sphere n θ⟩

/-- Definitional unfolding of `projAnglesSphere`. -/
theorem projAnglesSphere_def (n : ℕ) (θ : Fin n → ℝ) :
    projAnglesSphere n θ = ⟨projAngles n θ, projAngles_mem_sphere n θ⟩ := by rfl

@[simp, grind =]
theorem coe_projAnglesSphere (n : ℕ) (θ : Fin n → ℝ) :
    (projAnglesSphere n θ : EuclideanSpace ℝ (Fin (n + 1))) = projAngles n θ := by rfl

private noncomputable def shiftToFundamental (n : ℕ) (θ : Fin n → ℝ) : Fin n → ℝ :=
  match n, θ with
  | 0, θ => θ
  | m + 1, θ =>
    let shift : Fin (m + 1) → ℤ := fun k ↦ ⌊θ k / Real.pi⌋
    let M : ℤ := ∑ k ∈ Finset.univ.erase 0, shift k
    let q : ℤ := ⌊(θ 0 + (M : ℝ) * Real.pi) / (2 * Real.pi)⌋
    fun k ↦
      if k = 0 then (θ 0 + (M : ℝ) * Real.pi) - (q : ℝ) * (2 * Real.pi)
      else realModPi (θ k)

private lemma mod_two_pi_mem (x : ℝ) :
    x - (⌊x / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) ∈ Set.Ico 0 (2 * Real.pi) :=
  ⟨sub_nonneg.mpr ((le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (x / (2 * Real.pi)))),
    by linarith [(div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (x / (2 * Real.pi)))]⟩

private lemma shiftToFundamental_mem (n : ℕ) (θ : Fin n → ℝ) :
    shiftToFundamental n θ ∈ Multicomplex.fundamentalDomain n := by
  cases n with
  | zero => simp [shiftToFundamental]
  | succ m =>
    rw [Multicomplex.mem_fundamentalDomain_iff]
    refine ⟨fun _ ↦ ?_, fun k hk ↦ ?_⟩
    · dsimp [shiftToFundamental]
      exact mod_two_pi_mem _
    · dsimp [shiftToFundamental]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.pos_iff_ne_zero.mp hk)]
      exact realModPi_mem_Ico (θ k)

private lemma prod_zpow_neg_one_smul {n : ℕ} {ι : Type*} (s : Finset ι) (e : ι → ℤ)
    (f : ι → Multicomplex ℝ n) :
    (∏ i ∈ s, ((-1 : ℝ) ^ e i) • f i) = ((-1 : ℝ) ^ ∑ i ∈ s, e i) • ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, ih,
      zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_smul]

private lemma rotProd_shiftToFundamental (n : ℕ) (θ : Fin n → ℝ) :
    Multicomplex.rotProd n (shiftToFundamental n θ) = Multicomplex.rotProd n θ := by
  cases n with
  | zero => rfl
  | succ m =>
    let M : ℤ := ∑ k ∈ Finset.univ.erase (0 : Fin (m + 1)), ⌊θ k / Real.pi⌋
    rw [Multicomplex.rotProd_def, Multicomplex.rotProd_def,
      ← Finset.mul_prod_erase Finset.univ (fun k ↦ Multicomplex.expUnit (m + 1) k
        (shiftToFundamental (m + 1) θ k)) (Finset.mem_univ 0),
      ← Finset.mul_prod_erase Finset.univ (fun k ↦ Multicomplex.expUnit (m + 1) k (θ k))
        (Finset.mem_univ 0)]
    have h0 : Multicomplex.expUnit (m + 1) 0 (shiftToFundamental (m + 1) θ 0) =
        ((-1 : ℝ) ^ M) • Multicomplex.expUnit (m + 1) 0 (θ 0) := by
      dsimp [shiftToFundamental]
      simp only [Multicomplex.expUnit_def, Real.cos_sub_int_mul_two_pi,
        Real.sin_sub_int_mul_two_pi, Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi,
        Algebra.algebraMap_eq_smul_one, smul_add, smul_smul, M]
    have hrest :
        (∏ k ∈ Finset.univ.erase (0 : Fin (m + 1)),
          Multicomplex.expUnit (m + 1) k (shiftToFundamental (m + 1) θ k)) =
        ((-1 : ℝ) ^ M) •
          ∏ k ∈ Finset.univ.erase (0 : Fin (m + 1)), Multicomplex.expUnit (m + 1) k (θ k) := by
      rw [← prod_zpow_neg_one_smul]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
      dsimp [shiftToFundamental]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk0]
      simp only [realModPi_def, Multicomplex.expUnit_def, Real.cos_sub_int_mul_pi,
        Real.sin_sub_int_mul_pi, Algebra.algebraMap_eq_smul_one, smul_add, smul_smul]
    rw [h0, hrest, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← mul_zpow]
    norm_num

private lemma prod_erase_cos_shift_eq {m : ℕ} (θ : Fin (m + 1) → ℝ)
    (hpos : ∀ {k : Fin (m + 1)}, k ≠ 0 →
      shiftToFundamental (m + 1) θ k = realModPi (θ k)) :
    (∏ k ∈ Finset.univ.erase (0 : Fin (m + 1)),
        Real.cos (shiftToFundamental (m + 1) θ k)) =
      (∏ k ∈ Finset.univ.erase (0 : Fin (m + 1)), s1Sign (θ k)) *
        ∏ k ∈ Finset.univ.erase (0 : Fin (m + 1)), Real.cos (θ k) := by
  have hprod :
      (∏ k ∈ Finset.univ.erase (0 : Fin (m + 1)),
        Real.cos (shiftToFundamental (m + 1) θ k)) =
      ∏ k ∈ Finset.univ.erase (0 : Fin (m + 1)), s1Sign (θ k) * Real.cos (θ k) :=
    Finset.prod_congr rfl fun k hk ↦ by rw [hpos (Finset.mem_erase.mp hk).1, cos_realModPi]
  rw [hprod, Finset.prod_mul_distrib]

private lemma zpow_sum_neg_one {ι : Type*} (s : Finset ι) (e : ι → ℤ) :
    (-1 : ℝ) ^ (∑ i ∈ s, e i) = ∏ i ∈ s, (-1 : ℝ) ^ e i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ih]

private lemma projAngles_shiftToFundamental (n : ℕ) (θ : Fin n → ℝ) :
    projAngles n (shiftToFundamental n θ) = projAngles n θ := by
  cases n with
  | zero => rfl
  | succ m =>
    let N := m + 1
    let θ' := shiftToFundamental N θ
    let M : ℤ := ∑ k ∈ Finset.univ.erase (0 : Fin N), ⌊θ k / Real.pi⌋
    have hM_sign : (-1 : ℝ) ^ M = ∏ k ∈ Finset.univ.erase (0 : Fin N), s1Sign (θ k) := by
      calc (-1 : ℝ) ^ M
          = (-1 : ℝ) ^ ∑ k ∈ Finset.univ.erase (0 : Fin N), ⌊θ k / Real.pi⌋ := rfl
        _ = ∏ k ∈ Finset.univ.erase (0 : Fin N), (-1 : ℝ) ^ ⌊θ k / Real.pi⌋ :=
          zpow_sum_neg_one _ _
        _ = ∏ k ∈ Finset.univ.erase (0 : Fin N), s1Sign (θ k) :=
          Finset.prod_congr rfl fun k _ ↦ (s1Sign_def (θ k)).symm
    have hθ'0 : θ' 0 = (θ 0 + (M : ℝ) * Real.pi) -
        (⌊(θ 0 + (M : ℝ) * Real.pi) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) := by
      dsimp [θ', shiftToFundamental]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have hcos0 : Real.cos (θ' 0) = (-1 : ℝ) ^ M * Real.cos (θ 0) := by
      rw [hθ'0, Real.cos_sub_int_mul_two_pi, Real.cos_add_int_mul_pi]
    have hsin0 : Real.sin (θ' 0) = (-1 : ℝ) ^ M * Real.sin (θ 0) := by
      rw [hθ'0, Real.sin_sub_int_mul_two_pi, Real.sin_add_int_mul_pi]
    have hsgn0 : s1Sign (θ' 0) = (-1 : ℝ) ^ M * s1Sign (θ 0) := by
      let q : ℤ := ⌊(θ 0 + (M : ℝ) * Real.pi) / (2 * Real.pi)⌋
      have hrewrite : θ' 0 = (θ 0 + (M : ℝ) * Real.pi) + ((-(2 * q) : ℤ) : ℝ) * Real.pi := by
        rw [hθ'0]; push_cast; ring
      rw [hrewrite, s1Sign_add_int_mul_pi, s1Sign_add_int_mul_pi]
      have heven : (-1 : ℝ) ^ (-(2 * q)) = 1 := by rw [zpow_neg, zpow_mul]; norm_num
      rw [heven, one_mul]
    have hθ'_pos : ∀ {k : Fin N}, k ≠ 0 → θ' k = realModPi (θ k) := fun hk ↦ by
      dsimp [θ', shiftToFundamental]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hk
    have hcos_rest := prod_erase_cos_shift_eq θ hθ'_pos
    have hsq_rest : (∏ x ∈ Finset.univ.erase (0 : Fin N), s1Sign (θ x)) *
        (∏ x ∈ Finset.univ.erase (0 : Fin N), s1Sign (θ x)) = 1 := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun x _ ↦ s1Sign_mul_self (θ x)
    have hIoi0 : Finset.Ioi (0 : Fin N) = Finset.univ.erase 0 := by ext k; simp
    have hIio0 : Finset.Iio (0 : Fin N) = ∅ := by ext x; simp
    ext i
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · simp only [projAngles_zero]
      rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ Real.cos (θ' k)) (Finset.mem_univ 0),
        ← Finset.mul_prod_erase Finset.univ (fun k ↦ Real.cos (θ k)) (Finset.mem_univ 0),
        hcos0, hM_sign, hcos_rest]
      linear_combination (Real.cos (θ 0) * ∏ x ∈ Finset.univ.erase 0, Real.cos (θ x)) * hsq_rest
    · simp only [projAngles_succ_index]
      by_cases hk0 : k = 0
      · subst hk0
        rw [hIio0, Finset.prod_empty, Finset.prod_empty, mul_one, mul_one, hIoi0, hsin0, hM_sign,
          hcos_rest]
        linear_combination (Real.sin (θ 0) * ∏ x ∈ Finset.univ.erase 0, Real.cos (θ x)) * hsq_rest
      · have h0_mem : (0 : Fin N) ∈ Finset.Iio k := Finset.mem_Iio.mpr (Fin.pos_iff_ne_zero.mpr hk0)
        have hsin : Real.sin (θ' k) = s1Sign (θ k) * Real.sin (θ k) := by
          rw [hθ'_pos hk0, sin_realModPi]
        have hcos : (∏ ℓ ∈ Finset.Ioi k, Real.cos (θ' ℓ)) =
            (∏ ℓ ∈ Finset.Ioi k, s1Sign (θ ℓ)) * ∏ ℓ ∈ Finset.Ioi k, Real.cos (θ ℓ) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
          have hℓ0 : ℓ ≠ 0 := Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le k) (Finset.mem_Ioi.mp hℓ))
          rw [hθ'_pos hℓ0, cos_realModPi]
        have hsgn : (∏ m ∈ Finset.Iio k, s1Sign (θ' m)) = ∏ j : Fin N, s1Sign (θ j) := by
          rw [← Finset.mul_prod_erase (Finset.Iio k) (fun m ↦ s1Sign (θ' m)) h0_mem]
          have hones : (∏ m ∈ (Finset.Iio k).erase 0, s1Sign (θ' m)) = 1 :=
            Finset.prod_eq_one fun m hm ↦ by
              rw [hθ'_pos (Finset.mem_erase.mp hm).1, s1Sign_realModPi]
          rw [hones, mul_one, hsgn0, hM_sign, mul_comm,
            Finset.mul_prod_erase Finset.univ (fun j ↦ s1Sign (θ j)) (Finset.mem_univ 0)]
        have huniv : (∏ j : Fin N, s1Sign (θ j)) =
            (∏ m ∈ Finset.Iio k, s1Sign (θ m)) * s1Sign (θ k) *
              ∏ ℓ ∈ Finset.Ioi k, s1Sign (θ ℓ) := by
          have hdisj : Finset.univ = Finset.Iio k ∪ {k} ∪ Finset.Ioi k := by
            ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_Iio,
              Finset.mem_singleton, Finset.mem_Ioi, true_iff, Fin.lt_def, Fin.ext_iff]; omega
          rw [hdisj, Finset.prod_union, Finset.prod_union, Finset.prod_singleton]
          · exact Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
              simp only [Finset.mem_Iio, Finset.mem_singleton, Fin.lt_def] at hx1 hx2
              omega
          · exact Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
              simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_singleton, Finset.mem_Ioi,
                Fin.lt_def, Fin.ext_iff] at hx1 hx2
              omega
        rw [hsin, hcos, hsgn, huniv]
        have hsqk : s1Sign (θ k) * s1Sign (θ k) = 1 := s1Sign_mul_self (θ k)
        have hsqIoi : (∏ ℓ ∈ Finset.Ioi k, s1Sign (θ ℓ)) *
            (∏ ℓ ∈ Finset.Ioi k, s1Sign (θ ℓ)) = 1 := by
          rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun ℓ _ ↦ s1Sign_mul_self (θ ℓ)
        linear_combination
          (Real.sin (θ k) * (∏ ℓ ∈ Finset.Ioi k, Real.cos (θ ℓ)) *
            ∏ m ∈ Finset.Iio k, s1Sign (θ m)) *
          ((s1Sign (θ k) * s1Sign (θ k)) * hsqIoi + hsqk)

/-- Key invariance lemma: `projAngles n` depends only on `Multicomplex.rotProd n θ`. -/
theorem projAngles_invariant_of_rotProd_eq {n : ℕ} {θ φ : Fin n → ℝ}
    (h : Multicomplex.rotProd n θ = Multicomplex.rotProd n φ) :
    projAngles n θ = projAngles n φ := by
  have heq : Multicomplex.rotProd n (shiftToFundamental n θ) =
      Multicomplex.rotProd n (shiftToFundamental n φ) := by
    rw [rotProd_shiftToFundamental, rotProd_shiftToFundamental, h]
  have hdom : shiftToFundamental n θ = shiftToFundamental n φ :=
    Multicomplex.rotProd_injOn n (shiftToFundamental_mem n θ) (shiftToFundamental_mem n φ) heq
  rw [← projAngles_shiftToFundamental n θ, ← projAngles_shiftToFundamental n φ, hdom]

/-- General LG projection from `simpleRotGroup n` onto `S^n`. -/
noncomputable def projGen (n : ℕ) (w : simpleRotGroup n) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  projAnglesSphere n (rotAngleOf w)

/-- Definitional unfolding of `projGen`. -/
theorem projGen_def (n : ℕ) (w : simpleRotGroup n) :
    projGen n w = projAnglesSphere n (rotAngleOf w) := by rfl

@[simp]
theorem coe_projGen (n : ℕ) (w : simpleRotGroup n) :
    (projGen n w : EuclideanSpace ℝ (Fin (n + 1))) = projAngles n (rotAngleOf w) := by
  rw [projGen_def, coe_projAnglesSphere]

/-- Euclidean evaluation of `projGen` on any `rotProd n θ`. -/
theorem projGen_rotProd (n : ℕ) (θ : Fin n → ℝ) :
    (projGen n ⟨Multicomplex.rotProd n θ, rotProd_mem_simpleRotGroup θ⟩ :
      EuclideanSpace ℝ (Fin (n + 1))) = projAngles n θ := by
  rw [coe_projGen]
  exact projAngles_invariant_of_rotProd_eq (rotProd_rotAngleOf _)

/-- Sphere-valued evaluation of `projGen` on any `rotProd n θ`. -/
theorem projGen_rotProd_sphere (n : ℕ) (θ : Fin n → ℝ) :
    projGen n ⟨Multicomplex.rotProd n θ, rotProd_mem_simpleRotGroup θ⟩ =
      projAnglesSphere n θ := by
  ext1; exact projGen_rotProd n θ

/-- Composite general LG fibration map from `Fin (2^n - 1) → ℝ` onto `S^n`. -/
noncomputable def lgGen (n : ℕ) (hn : 1 ≤ n) (θ : Fin (2 ^ n - 1) → ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  projGen n (contractionGen n hn θ)

/-- Definitional unfolding of `lgGen`. -/
theorem lgGen_def (n : ℕ) (hn : 1 ≤ n) (θ : Fin (2 ^ n - 1) → ℝ) :
    lgGen n hn θ = projGen n (contractionGen n hn θ) := by rfl

@[simp]
theorem coe_lgGen (n : ℕ) (hn : 1 ≤ n) (θ : Fin (2 ^ n - 1) → ℝ) :
    (lgGen n hn θ : EuclideanSpace ℝ (Fin (n + 1))) =
      projAngles n (contractionAngles n hn θ) := by
  rw [lgGen_def, contractionGen_def]
  exact projGen_rotProd n (contractionAngles n hn θ)

/-- Singular locus `B_n` in `simpleRotGroup n` where some coordinate `k > 0` equals `π / 2`. -/
def singularLocus (n : ℕ) : Set (simpleRotGroup n) :=
  {w | ∃ k : Fin n, 0 < k.val ∧ rotAngleOf w k = Real.pi / 2}

/-- Definitional unfolding of `singularLocus`. -/
theorem singularLocus_def (n : ℕ) :
    singularLocus n =
      {w : simpleRotGroup n | ∃ k : Fin n, 0 < k.val ∧ rotAngleOf w k = Real.pi / 2} := by
  rfl

@[simp, grind =]
theorem mem_singularLocus_iff {n : ℕ} {w : simpleRotGroup n} :
    w ∈ singularLocus n ↔ ∃ k : Fin n, 0 < k.val ∧ rotAngleOf w k = Real.pi / 2 := by
  rw [singularLocus_def]; rfl

/-! ### Partial Torus Parametrization and Inner-Product Difference Function -/

/-- Parametrization of the generalized partial torus `T^n_{2^(1-n)}` in `ℝ^(n + 1)`. -/
noncomputable def partialTorusParam :
    (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → EuclideanSpace ℝ (Fin (n + 1))
  | 0, _, _ => EuclideanSpace.single 0 1
  | m + 1, a, θ =>
    (EuclideanSpace.equiv (Fin (m + 2)) ℝ).symm <|
      Fin.cases
        (Real.cos (θ 0) * ∏ k ∈ Finset.Ioi (0 : Fin (m + 1)), (a k + Real.cos (θ k)))
        fun k ↦
          if k = 0 then
            Real.sin (θ 0) * ∏ ℓ ∈ Finset.Ioi (0 : Fin (m + 1)), (a ℓ + Real.cos (θ ℓ))
          else
            s1Sign (θ 0) * Real.sin (θ k) * ∏ ℓ ∈ Finset.Ioi k, (a ℓ + Real.cos (θ ℓ))

@[simp]
theorem partialTorusParam_zero_dim (a θ : Fin 0 → ℝ) :
    partialTorusParam 0 a θ = EuclideanSpace.single 0 1 := by rfl

/-- Coordinate formula for `partialTorusParam (m + 1)`. -/
theorem partialTorusParam_succ_apply {m : ℕ} (a θ : Fin (m + 1) → ℝ) (i : Fin (m + 2)) :
    partialTorusParam (m + 1) a θ i =
      Fin.cases
        (Real.cos (θ 0) * ∏ k ∈ Finset.Ioi (0 : Fin (m + 1)), (a k + Real.cos (θ k)))
        (fun k ↦
          if k = 0 then
            Real.sin (θ 0) * ∏ ℓ ∈ Finset.Ioi (0 : Fin (m + 1)), (a ℓ + Real.cos (θ ℓ))
          else
            s1Sign (θ 0) * Real.sin (θ k) * ∏ ℓ ∈ Finset.Ioi k, (a ℓ + Real.cos (θ ℓ)))
        i := by rfl

@[simp]
theorem partialTorusParam_succ_zero {m : ℕ} (a θ : Fin (m + 1) → ℝ) :
    partialTorusParam (m + 1) a θ 0 =
      Real.cos (θ 0) * ∏ k ∈ Finset.Ioi (0 : Fin (m + 1)), (a k + Real.cos (θ k)) := by
  rw [partialTorusParam_succ_apply]; rfl

/-- Coordinate `1` (`Fin.succ 0`) evaluation of `partialTorusParam (m + 1)`. -/
theorem partialTorusParam_succ_one {m : ℕ} (a θ : Fin (m + 1) → ℝ) :
    partialTorusParam (m + 1) a θ (Fin.succ 0) =
      Real.sin (θ 0) * ∏ ℓ ∈ Finset.Ioi (0 : Fin (m + 1)), (a ℓ + Real.cos (θ ℓ)) := by
  rw [partialTorusParam_succ_apply, Fin.cases_succ]; simp

@[simp]
theorem partialTorusParam_succ_succ {m : ℕ} (a θ : Fin (m + 1) → ℝ) (j : Fin m) :
    partialTorusParam (m + 1) a θ j.succ.succ =
      s1Sign (θ 0) * Real.sin (θ j.succ) * ∏ ℓ ∈ Finset.Ioi j.succ, (a ℓ + Real.cos (θ ℓ)) := by
  rw [partialTorusParam_succ_apply, Fin.cases_succ]; simp [Fin.succ_ne_zero]

/-- Positive-index coordinate evaluation of `partialTorusParam (m + 1)`. -/
theorem partialTorusParam_succ_of_ne_zero {m : ℕ} (a θ : Fin (m + 1) → ℝ)
    {k : Fin (m + 1)} (hk : k ≠ 0) :
    partialTorusParam (m + 1) a θ k.succ =
      s1Sign (θ 0) * Real.sin (θ k) * ∏ ℓ ∈ Finset.Ioi k, (a ℓ + Real.cos (θ ℓ)) := by
  rw [partialTorusParam_succ_apply, Fin.cases_succ]; simp [hk]

/-- Generalized partial torus `T^n_{2^(1-n)} ⊆ ℝ^(n + 1)` with radii parameters `a`. -/
noncomputable def partialTorus (n : ℕ) (a : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  partialTorusParam n a '' Multicomplex.fundamentalDomain n

/-- Definitional unfolding of `partialTorus`. -/
theorem partialTorus_def (n : ℕ) (a : Fin n → ℝ) :
    partialTorus n a = partialTorusParam n a '' Multicomplex.fundamentalDomain n := by rfl

@[simp, grind =]
theorem mem_partialTorus_iff (n : ℕ) (a : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    y ∈ partialTorus n a ↔
      ∃ θ ∈ Multicomplex.fundamentalDomain n, partialTorusParam n a θ = y := by
  rw [partialTorus_def]; rfl

/-- Map `h` from `simpleRotGroup n` onto `partialTorus n a`. -/
noncomputable def torusMap (n : ℕ) (a : Fin n → ℝ) (w : simpleRotGroup n) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  partialTorusParam n a (rotAngleOf w)

/-- Definitional unfolding of `torusMap`. -/
theorem torusMap_def (n : ℕ) (a : Fin n → ℝ) (w : simpleRotGroup n) :
    torusMap n a w = partialTorusParam n a (rotAngleOf w) := by rfl

/-- Evaluation of `torusMap` on `rotProd n θ` for `θ ∈ Multicomplex.fundamentalDomain n`. -/
theorem torusMap_rotProd (n : ℕ) (a : Fin n → ℝ) {θ : Fin n → ℝ}
    (hθ : θ ∈ Multicomplex.fundamentalDomain n) :
    torusMap n a ⟨Multicomplex.rotProd n θ, rotProd_mem_simpleRotGroup θ⟩ =
      partialTorusParam n a θ := by
  rw [torusMap_def, rotAngleOf_rotProd hθ]

/-- Inner-product difference function measuring distortion under the LG projection. -/
noncomputable def diffFn (n : ℕ) (α β : Fin n → ℝ) : ℝ :=
  |∏ k : Fin n, Real.cos (α k - β k) - ⟪projAngles n α, projAngles n β⟫_ℝ|

/-- Explicit formula for `diffFn`. -/
theorem diffFn_def (n : ℕ) (α β : Fin n → ℝ) :
    diffFn n α β =
      |∏ k : Fin n, Real.cos (α k - β k) - ⟪projAngles n α, projAngles n β⟫_ℝ| := by rfl

/-- `diffFn` is always nonnegative. -/
theorem diffFn_nonneg (n : ℕ) (α β : Fin n → ℝ) : 0 ≤ diffFn n α β :=
  abs_nonneg _

@[simp]
theorem diffFn_self (n : ℕ) (α : Fin n → ℝ) : diffFn n α α = 0 := by
  rw [diffFn_def, real_inner_self_eq_norm_sq, norm_projAngles]
  simp

/-- Symmetry of `diffFn`. -/
theorem diffFn_symm (n : ℕ) (α β : Fin n → ℝ) : diffFn n α β = diffFn n β α := by
  rw [diffFn_def, diffFn_def, real_inner_comm (projAngles n β) (projAngles n α)]
  congr 1
  rw [Finset.prod_congr rfl fun k _ ↦ show Real.cos (α k - β k) = Real.cos (β k - α k) by
    rw [← neg_sub (β k) (α k), Real.cos_neg]]

end Papers.arxiv_2212_02029
