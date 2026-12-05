module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gordon W. Semenoff, "Boundary
   ferromagnetism in zigzag edged graphene", arXiv:2211.09282, https://arxiv.org/abs/2211.09282,
   DOI: https://doi.org/10.1063/5.0135165. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.ZMod.Basic

/-!
# Honeycomb Lattice, Zigzag Cylinder, and Discrete Edge Modes

Honeycomb lattice geometry, $L$-periodic semi-infinite zigzag cylinder and finite $L \times W$
zigzag-bearded cylinder carriers, nearest-neighbour hopping matrix $T$ and injectivity of
$T^\dagger$, and discrete transverse and zero-energy edge-mode momentum sets for Gordon W.
Semenoff, *Boundary ferromagnetism in zigzag edged graphene*, *J. Math. Phys.* 64, 072301 (2023)
(`arXiv:2211.09282v1`).

## Main declarations

* `vec2`, `deltaVec`, `sublatticeVec`: 2D Euclidean vector constructor, nearest-neighbour vectors
  $\hat{\delta}_{1,2,3}$, and sublattice basis vectors $\vec{a}_{1,2,3}$.
* `siteA`, `siteB`: $A$ and $B$ sublattice embeddings in $\mathbb{R}^2$.
* `ZigzagCylinderA`, `ZigzagCylinderB`, `cylinderAPos`, `cylinderBPos`: $L$-periodic zigzag
  cylinder carriers and Euclidean positions.
* `ZigzagRibbonA`, `ZigzagRibbonB`, `zigzagRibbonHopping`: finite $L \times W$ zigzag-bearded
  cylinder carriers and hopping matrix $T$, with injectivity of $T^\dagger$.
* `bulkK2`, `edgeModeFinset`, `EdgeMode`, `edgeModeCount`, `edgeUpperFinset`: discrete transverse
  momenta and zero-energy edge-mode index sets.

## Source correspondence

* Figure 1  (lines 117–123) and boundary locus  (lines 157, 726–727):
  `siteB_zero_eq_zero_iff`, `siteB_zero_right`, `ZigzagRibbonA`, `ZigzagRibbonB`,
  `zigzagRibbonHopping`.
* Discrete momenta – and reflection pairing (lines 225–276, 595):
  `bulkK2`, `edgeModeFinset`, `EdgeMode`, `edgeModeCount`, `mem_edgeModeFinset_iff_cos`,
  `edgeModeCount_eq_two_mul_card_edgeUpperFinset`.
* Periodic cylinder  (lines 244–256): `ZigzagCylinderA`,
  `ZigzagCylinderB`, `siteA_add_period`, `siteB_add_period`, `exp_I_bulkK2_siteA_add_period`.
* Appendix A vectors and sublattices ,  (lines 698–727): `deltaVec`,
  `sublatticeVec`, `norm_deltaVec`, `inner_deltaVec_of_ne`, `sum_deltaVec`,
  `span_int_sublatticeVec_pair`, `siteA`, `siteB`, `siteA_eq_vec2`, `siteB_eq_vec2`,
  `siteB_reflect_x`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_09282

open scoped InnerProductSpace

/-! ### 1. Honeycomb nearest-neighbour and sublattice vectors -/

/-- Two-component vector `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[x, y]

lemma vec2_def (x y : ℝ) : vec2 x y = !₂[x, y] := by rfl
@[simp, grind =] lemma vec2_zero_apply (x y : ℝ) : vec2 x y 0 = x := by rfl
@[simp, grind =] lemma vec2_one_apply (x y : ℝ) : vec2 x y 1 = y := by rfl
@[simp] lemma vec2_eta (v : EuclideanSpace ℝ (Fin 2)) : vec2 (v 0) (v 1) = v := by
  ext i; fin_cases i <;> rfl

@[simp, grind =]
lemma vec2_eq_iff {x₁ y₁ x₂ y₂ : ℝ} : vec2 x₁ y₁ = vec2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h,
    by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h⟩,
    fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ rfl⟩

lemma vec2_zero : vec2 0 0 = 0 := by ext i; fin_cases i <;> rfl
lemma vec2_add (x₁ y₁ x₂ y₂ : ℝ) : vec2 x₁ y₁ + vec2 x₂ y₂ = vec2 (x₁ + x₂) (y₁ + y₂) := by
  ext i; fin_cases i <;> rfl
lemma vec2_sub (x₁ y₁ x₂ y₂ : ℝ) : vec2 x₁ y₁ - vec2 x₂ y₂ = vec2 (x₁ - x₂) (y₁ - y₂) := by
  ext i; fin_cases i <;> rfl
lemma vec2_neg (x y : ℝ) : -vec2 x y = vec2 (-x) (-y) := by ext i; fin_cases i <;> rfl
lemma vec2_smul (c x y : ℝ) : c • vec2 x y = vec2 (c * x) (c * y) := by ext i; fin_cases i <;> simp

private lemma real_inner_eq_coord (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

@[simp, grind =] lemma inner_vec2 (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪vec2 x₁ y₁, vec2 x₂ y₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ := by
  rw [real_inner_eq_coord, vec2_zero_apply, vec2_one_apply, vec2_zero_apply, vec2_one_apply]

private lemma norm_sq_eq_coord (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

@[simp, grind =] lemma norm_sq_vec2 (x y : ℝ) : ‖vec2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [norm_sq_eq_coord, vec2_zero_apply, vec2_one_apply]

/-- Nearest-neighbour unit vectors $\hat{\delta}_{1,2,3}$ from $A$ to $B$. -/
noncomputable def deltaVec : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => vec2 (-1) 0
  | 1 => vec2 (1 / 2) (Real.sqrt 3 / 2)
  | 2 => vec2 (1 / 2) (-Real.sqrt 3 / 2)

lemma deltaVec_zero : deltaVec 0 = vec2 (-1) 0 := by rfl
lemma deltaVec_one : deltaVec 1 = vec2 (1 / 2) (Real.sqrt 3 / 2) := by rfl
lemma deltaVec_two : deltaVec 2 = vec2 (1 / 2) (-Real.sqrt 3 / 2) := by rfl
@[simp, grind =] lemma deltaVec_zero_zero : deltaVec 0 0 = -1 := by rfl
@[simp, grind =] lemma deltaVec_zero_one : deltaVec 0 1 = 0 := by rfl
@[simp, grind =] lemma deltaVec_one_zero : deltaVec 1 0 = 1 / 2 := by rfl
@[simp, grind =] lemma deltaVec_one_one : deltaVec 1 1 = Real.sqrt 3 / 2 := by rfl
@[simp, grind =] lemma deltaVec_two_zero : deltaVec 2 0 = 1 / 2 := by rfl
@[simp, grind =] lemma deltaVec_two_one : deltaVec 2 1 = -Real.sqrt 3 / 2 := by rfl

/-- Each nearest-neighbour displacement $\hat{\delta}_i$ is a unit vector. -/
@[simp, grind =] theorem norm_deltaVec (i : Fin 3) : ‖deltaVec i‖ = 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : ‖deltaVec i‖ ^ 2 = 1 := by
    fin_cases i <;> rw [norm_sq_eq_coord] <;> dsimp
    · simp
    · rw [deltaVec_one_zero, deltaVec_one_one]; linarith
    · rw [deltaVec_two_zero, deltaVec_two_one]; linarith
  nlinarith [norm_nonneg (deltaVec i)]

/-- Each nearest-neighbour vector has unit Euclidean inner product with itself. -/
@[grind =] theorem inner_deltaVec_self (i : Fin 3) : ⟪deltaVec i, deltaVec i⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_deltaVec, one_pow]

/-- Distinct nearest-neighbour vectors have inner product $-1/2$. -/
theorem inner_deltaVec_of_ne {i j : Fin 3} (hij : i ≠ j) : ⟪deltaVec i, deltaVec j⟫_ℝ = -1 / 2 := by
  fin_cases i <;> fin_cases j <;> simp_all [real_inner_eq_coord] <;>
    nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- The three nearest-neighbour vectors satisfy $\sum_i \hat{\delta}_i = 0$. -/
@[simp] theorem sum_deltaVec : ∑ i : Fin 3, deltaVec i = 0 := by
  rw [Fin.sum_univ_three]; ext c; fin_cases c <;> simp <;> ring

/-- Triangular-sublattice basis vectors $\vec{a}_1 = \hat{\delta}_2 - \hat{\delta}_3$,
$\vec{a}_2 = \hat{\delta}_3 - \hat{\delta}_1$, $\vec{a}_3 = \hat{\delta}_1 - \hat{\delta}_2$. -/
noncomputable def sublatticeVec : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => deltaVec 1 - deltaVec 2
  | 1 => deltaVec 2 - deltaVec 0
  | 2 => deltaVec 0 - deltaVec 1

lemma sublatticeVec_zero_def : sublatticeVec 0 = deltaVec 1 - deltaVec 2 := by rfl
lemma sublatticeVec_one_def : sublatticeVec 1 = deltaVec 2 - deltaVec 0 := by rfl
lemma sublatticeVec_two_def : sublatticeVec 2 = deltaVec 0 - deltaVec 1 := by rfl

lemma sublatticeVec_zero : sublatticeVec 0 = vec2 0 (Real.sqrt 3) := by
  ext c; fin_cases c
  · simp [sublatticeVec_zero_def]
  · simp [sublatticeVec_zero_def]; ring

lemma sublatticeVec_one : sublatticeVec 1 = vec2 (3 / 2) (-Real.sqrt 3 / 2) := by
  ext c; fin_cases c
  · simp [sublatticeVec_one_def]; ring
  · simp [sublatticeVec_one_def]

lemma sublatticeVec_two : sublatticeVec 2 = vec2 (-3 / 2) (-Real.sqrt 3 / 2) := by
  ext c; fin_cases c <;> simp [sublatticeVec_two_def] <;> ring

@[simp, grind =] lemma sublatticeVec_zero_zero : sublatticeVec 0 0 = 0 := by
  simp [sublatticeVec_zero]
@[simp, grind =] lemma sublatticeVec_zero_one : sublatticeVec 0 1 = Real.sqrt 3 := by
  simp [sublatticeVec_zero]
@[simp, grind =] lemma sublatticeVec_one_zero : sublatticeVec 1 0 = 3 / 2 := by
  simp [sublatticeVec_one]
@[simp, grind =] lemma sublatticeVec_one_one : sublatticeVec 1 1 = -Real.sqrt 3 / 2 := by
  simp [sublatticeVec_one]
@[simp, grind =] lemma sublatticeVec_two_zero : sublatticeVec 2 0 = -3 / 2 := by
  simp [sublatticeVec_two]
@[simp, grind =] lemma sublatticeVec_two_one : sublatticeVec 2 1 = -Real.sqrt 3 / 2 := by
  simp [sublatticeVec_two]

/-- Every sublattice basis vector $\vec{a}_i$ has Euclidean norm $\sqrt{3}$. -/
@[simp, grind =] theorem norm_sublatticeVec (i : Fin 3) : ‖sublatticeVec i‖ = Real.sqrt 3 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : ‖sublatticeVec i‖ ^ 2 = Real.sqrt 3 ^ 2 := by
    fin_cases i <;> rw [norm_sq_eq_coord] <;> dsimp
    · rw [sublatticeVec_zero_zero, sublatticeVec_zero_one]; ring
    · rw [sublatticeVec_one_zero, sublatticeVec_one_one]; linarith
    · rw [sublatticeVec_two_zero, sublatticeVec_two_one]; linarith
  nlinarith [norm_nonneg (sublatticeVec i), Real.sqrt_nonneg 3]

/-- The three sublattice vectors sum to zero. -/
@[simp] theorem sum_sublatticeVec : ∑ i : Fin 3, sublatticeVec i = 0 := by
  rw [Fin.sum_univ_three, sublatticeVec_zero_def, sublatticeVec_one_def, sublatticeVec_two_def]
  abel

private lemma span_int_sublatticeVec_eq_range {i j : Fin 3} (hij : i ≠ j) :
    Submodule.span ℤ ({sublatticeVec i, sublatticeVec j} : Set (EuclideanSpace ℝ (Fin 2))) =
      Submodule.span ℤ (Set.range sublatticeVec) := by
  refine le_antisymm (Submodule.span_mono fun _ h ↦ by rcases h with rfl | rfl <;> exact ⟨_, rfl⟩)
    (Submodule.span_le.2 fun _ ⟨k, hk⟩ ↦ ?_)
  subst hk
  by_cases hki : k = i
  · subst hki; exact Submodule.subset_span (Set.mem_insert _ _)
  · by_cases hkj : k = j
    · subst hkj; exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
    · have h0 := sum_sublatticeVec
      rw [Fin.sum_univ_three] at h0
      have hsum : sublatticeVec k + (sublatticeVec i + sublatticeVec j) = 0 := by
        fin_cases i <;> fin_cases j <;> fin_cases k
        all_goals
          simp_all only [Fin.reduceFinMk, Fin.isValue, Fin.zero_eta, Fin.mk_one, ne_eq,
            not_true_eq_false]
        all_goals abel_nf at h0 ⊢; exact h0
      rw [eq_neg_of_add_eq_zero_left hsum]
      exact neg_mem (add_mem (Submodule.subset_span (Set.mem_insert _ _))
        (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))

/-- Any two distinct vectors among $\vec{a}_{1,2,3}$ span the same $\mathbb{Z}$-lattice. -/
theorem span_int_sublatticeVec_pair {i j : Fin 3} (hij : i ≠ j) :
    Submodule.span ℤ ({sublatticeVec 0, sublatticeVec 1} : Set (EuclideanSpace ℝ (Fin 2))) =
      Submodule.span ℤ {sublatticeVec i, sublatticeVec j} := by
  rw [span_int_sublatticeVec_eq_range (by decide : (0 : Fin 3) ≠ 1),
    span_int_sublatticeVec_eq_range hij]

/-! ### 2. $A$ and $B$ sublattices, nearest neighbours, half-plane, and $L$-periodic cylinder -/

/-- Position $A(m, n) = m \vec{a}_1 + n \vec{a}_2 - \hat{\delta}_1$ on the $A$ sublattice. -/
noncomputable def siteA (m n : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  (m : ℝ) • sublatticeVec 0 + (n : ℝ) • sublatticeVec 1 - deltaVec 0

/-- Position $B(m, n) = m \vec{a}_1 + n \vec{a}_2$ on the $B$ sublattice. -/
noncomputable def siteB (m n : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  (m : ℝ) • sublatticeVec 0 + (n : ℝ) • sublatticeVec 1

lemma siteA_def (m n : ℤ) :
    siteA m n = (m : ℝ) • sublatticeVec 0 + (n : ℝ) • sublatticeVec 1 - deltaVec 0 := by rfl
lemma siteB_def (m n : ℤ) :
    siteB m n = (m : ℝ) • sublatticeVec 0 + (n : ℝ) • sublatticeVec 1 := by rfl
lemma siteA_eq_siteB_sub_deltaVec_zero (m n : ℤ) : siteA m n = siteB m n - deltaVec 0 := by rfl

@[simp, grind =] lemma siteA_zero_apply (m n : ℤ) : siteA m n 0 = 3 / 2 * (n : ℝ) + 1 := by
  simp [siteA_def]; ring
@[simp, grind =] lemma siteA_one_apply (m n : ℤ) :
    siteA m n 1 = Real.sqrt 3 * (m : ℝ) - Real.sqrt 3 / 2 * (n : ℝ) := by simp [siteA_def]; ring
@[simp, grind =] lemma siteB_zero_apply (m n : ℤ) : siteB m n 0 = 3 / 2 * (n : ℝ) := by
  simp [siteB_def]; ring
@[simp, grind =] lemma siteB_one_apply (m n : ℤ) :
    siteB m n 1 = Real.sqrt 3 * (m : ℝ) - Real.sqrt 3 / 2 * (n : ℝ) := by simp [siteB_def]; ring

/-- Cartesian coordinates $A(m, n) = (\frac{3}{2} n + 1, \sqrt{3} m - \frac{\sqrt{3}}{2} n)$. -/
theorem siteA_eq_vec2 (m n : ℤ) :
    siteA m n =
      vec2 (3 / 2 * (n : ℝ) + 1) (Real.sqrt 3 * (m : ℝ) - Real.sqrt 3 / 2 * (n : ℝ)) := by
  rw [← vec2_eta (siteA m n), siteA_zero_apply, siteA_one_apply]

/-- Cartesian coordinates $B(m, n) = (\frac{3}{2} n, \sqrt{3} m - \frac{\sqrt{3}}{2} n)$. -/
theorem siteB_eq_vec2 (m n : ℤ) :
    siteB m n = vec2 (3 / 2 * (n : ℝ)) (Real.sqrt 3 * (m : ℝ) - Real.sqrt 3 / 2 * (n : ℝ)) := by
  rw [← vec2_eta (siteB m n), siteB_zero_apply, siteB_one_apply]

lemma siteB_zero_zero : siteB 0 0 = 0 := by simp [siteB_def]
lemma siteB_sub (m₁ n₁ m₂ n₂ : ℤ) : siteB (m₁ - m₂) (n₁ - n₂) = siteB m₁ n₁ - siteB m₂ n₂ := by
  ext c; fin_cases c <;> simp <;> ring
lemma siteA_sub_siteA (m₁ n₁ m₂ n₂ : ℤ) :
    siteA m₁ n₁ - siteA m₂ n₂ = siteB (m₁ - m₂) (n₁ - n₂) := by
  rw [siteA_eq_siteB_sub_deltaVec_zero, siteA_eq_siteB_sub_deltaVec_zero, sub_sub_sub_cancel_right,
    siteB_sub]

@[simp, grind =]
lemma siteB_eq_iff {m n m' n' : ℤ} : siteB m n = siteB m' n' ↔ m = m' ∧ n = n' := by
  refine ⟨fun h ↦ ?_, fun ⟨hm, hn⟩ ↦ hm ▸ hn ▸ rfl⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  simp only [siteB_zero_apply, siteB_one_apply] at h0 h1
  have hn : n = n' := Int.cast_injective (by linarith : (n : ℝ) = (n' : ℝ))
  subst hn
  have hsqrt : (Real.sqrt 3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  exact ⟨Int.cast_injective (mul_left_cancel₀ hsqrt (by linarith)), rfl⟩

@[simp, grind =]
lemma siteA_eq_iff {m n m' n' : ℤ} : siteA m n = siteA m' n' ↔ m = m' ∧ n = n' := by
  rw [← sub_eq_zero, siteA_sub_siteA, ← siteB_zero_zero, siteB_eq_iff]; omega

/-- Injectivity of the $A$-sublattice parameterization. -/
theorem siteA_injective : Function.Injective (Function.uncurry siteA) := by
  rintro ⟨m, n⟩ ⟨m', n'⟩ h; simpa [Function.uncurry, Prod.mk.injEq] using siteA_eq_iff.1 h

/-- Injectivity of the $B$-sublattice parameterization. -/
theorem siteB_injective : Function.Injective (Function.uncurry siteB) := by
  rintro ⟨m, n⟩ ⟨m', n'⟩ h; simpa [Function.uncurry, Prod.mk.injEq] using siteB_eq_iff.1 h

/-- The $A$ and $B$ sublattices are disjoint subsets of $\mathbb{R}^2$. -/
@[simp] theorem siteA_ne_siteB (m n m' n' : ℤ) : siteA m n ≠ siteB m' n' := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  simp only [siteA_zero_apply, siteB_zero_apply] at h0
  have hz : 3 * n + 2 = 3 * n' :=
    Int.cast_injective (by push_cast; linarith : ((3 * n + 2 : ℤ) : ℝ) = ((3 * n' : ℤ) : ℝ))
  omega

/-- No site of the $A$ sublattice equals $(0, 0)$. -/
@[simp] theorem siteA_ne_zero (m n : ℤ) : siteA m n ≠ 0 := by
  rw [← siteB_zero_zero]; exact siteA_ne_siteB m n 0 0

@[simp, grind =] lemma siteA_add_deltaVec_zero (m n : ℤ) : siteA m n + deltaVec 0 = siteB m n :=
  sub_add_cancel _ _
@[simp, grind =] lemma siteA_add_deltaVec_one (m n : ℤ) :
    siteA m n + deltaVec 1 = siteB (m + 1) (n + 1) := by ext c; fin_cases c <;> simp <;> ring
@[simp, grind =] lemma siteA_add_deltaVec_two (m n : ℤ) :
    siteA m n + deltaVec 2 = siteB m (n + 1) := by ext c; fin_cases c <;> simp <;> ring
@[simp, grind =] lemma siteB_sub_deltaVec_zero (m n : ℤ) : siteB m n - deltaVec 0 = siteA m n := by
  rfl
@[simp, grind =] lemma siteB_sub_deltaVec_one (m n : ℤ) :
    siteB m n - deltaVec 1 = siteA (m - 1) (n - 1) := by ext c; fin_cases c <;> simp <;> ring
@[simp, grind =] lemma siteB_sub_deltaVec_two (m n : ℤ) :
    siteB m n - deltaVec 2 = siteA m (n - 1) := by ext c; fin_cases c <;> simp <;> ring

/-- Reflection symmetry $B(m - n, -n) = (-B_1(m, n), B_2(m, n))$ of the $B$ sublattice. -/
theorem siteB_reflect_x (m n : ℤ) :
    siteB (m - n) (-n) = vec2 (-(siteB m n 0)) (siteB m n 1) := by
  ext c; fin_cases c
  · simp
  · simp; ring

/-- Minimum inter-sublattice separation: $\|A(m, n) - B(m', n')\| \ge 1$. -/
theorem one_le_norm_siteA_sub_siteB (m n m' n' : ℤ) : 1 ≤ ‖siteA m n - siteB m' n'‖ := by
  let dm : ℤ := m - m'
  let dn : ℤ := n - n'
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnorm_sq : 4 * ‖siteA m n - siteB m' n'‖ ^ 2 =
      (((3 * dn + 2) ^ 2 + 3 * (2 * dm - dn) ^ 2 : ℤ) : ℝ) := by
    rw [norm_sq_eq_coord]; simp only [PiLp.sub_apply, siteA_zero_apply, siteB_zero_apply,
      siteA_one_apply, siteB_one_apply]
    push_cast [dm, dn]; ring_nf; rw [h3]; ring
  have hint : (4 : ℤ) ≤ (3 * dn + 2) ^ 2 + 3 * (2 * dm - dn) ^ 2 := by
    by_cases h0 : dn = 0
    · rw [h0]; nlinarith [sq_nonneg (2 * dm)]
    · by_cases hm1 : dn = -1
      · rw [hm1]; rcases lt_or_gt_of_ne (by omega : 2 * dm - -1 ≠ 0) with h | h <;> nlinarith
      · rcases (by omega : dn ≤ -2 ∨ 1 ≤ dn) with h | h <;> nlinarith [sq_nonneg (2 * dm - dn)]
  have hreal : (4 : ℝ) ≤ 4 * ‖siteA m n - siteB m' n'‖ ^ 2 := by rw [hnorm_sq]; exact_mod_cast hint
  nlinarith [norm_nonneg (siteA m n - siteB m' n')]

/-- Distinct $B$-sublattice sites have Euclidean distance at least $\sqrt{3}$. -/
theorem sqrt_three_le_norm_siteB_sub {m n m' n' : ℤ} (hne : (m, n) ≠ (m', n')) :
    Real.sqrt 3 ≤ ‖siteB m n - siteB m' n'‖ := by
  let dm : ℤ := m - m'
  let dn : ℤ := n - n'
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnorm_sq : 4 * ‖siteB m n - siteB m' n'‖ ^ 2 =
      ((3 * (3 * dn ^ 2 + (2 * dm - dn) ^ 2) : ℤ) : ℝ) := by
    rw [← siteB_sub, norm_sq_eq_coord]
    change 4 * (siteB dm dn 0 ^ 2 + siteB dm dn 1 ^ 2) = _
    rw [siteB_zero_apply, siteB_one_apply]; push_cast; ring_nf; rw [h3]; ring
  have hint : (4 : ℤ) ≤ 3 * dn ^ 2 + (2 * dm - dn) ^ 2 := by
    by_cases hdn0 : dn = 0
    · rw [hdn0]
      rcases lt_or_gt_of_ne (fun hdm ↦ hne (by ext <;> omega) : dm ≠ 0) with h | h <;> nlinarith
    · by_cases hdn1 : dn = 1 ∨ dn = -1
      · rcases hdn1 with h1 | hm1
        · rw [h1]; rcases lt_or_gt_of_ne (by omega : 2 * dm - 1 ≠ 0) with h | h <;> nlinarith
        · rw [hm1]; rcases lt_or_gt_of_ne (by omega : 2 * dm - -1 ≠ 0) with h | h <;> nlinarith
      · rcases (by omega : dn ≤ -2 ∨ 2 ≤ dn) with h | h <;> nlinarith [sq_nonneg (2 * dm - dn)]
  have h12 : (12 : ℤ) ≤ 3 * (3 * dn ^ 2 + (2 * dm - dn) ^ 2) := by linarith
  have hreal : 4 * Real.sqrt 3 ^ 2 ≤ 4 * ‖siteB m n - siteB m' n'‖ ^ 2 := by
    rw [h3, hnorm_sq]; exact_mod_cast h12
  nlinarith [norm_nonneg (siteB m n - siteB m' n'), Real.sqrt_nonneg 3]

/-- Distinct $A$-sublattice sites have Euclidean distance at least $\sqrt{3}$. -/
theorem sqrt_three_le_norm_siteA_sub {m n m' n' : ℤ} (hne : (m, n) ≠ (m', n')) :
    Real.sqrt 3 ≤ ‖siteA m n - siteA m' n'‖ := by
  rw [siteA_sub_siteA, siteB_sub]; exact sqrt_three_le_norm_siteB_sub hne

@[grind =] lemma siteA_zero_pos_iff (m n : ℤ) : 0 < siteA m n 0 ↔ 0 ≤ n := by
  rw [siteA_zero_apply]
  refine ⟨fun h ↦ ?_, fun hn ↦ by linarith [Int.cast_nonneg (R := ℝ) hn]⟩
  have hzi : (-2 : ℤ) < 3 * n := by exact_mod_cast (by push_cast; linarith : (-2 : ℝ) < (3 * n : ℤ))
  omega

@[grind =] lemma siteA_zero_nonneg_iff (m n : ℤ) : 0 ≤ siteA m n 0 ↔ 0 ≤ n := by
  rw [siteA_zero_apply]
  refine ⟨fun h ↦ ?_, fun hn ↦ by linarith [Int.cast_nonneg (R := ℝ) hn]⟩
  have hzi : (-2 : ℤ) ≤ 3 * n := by exact_mod_cast (by push_cast; linarith : (-2 : ℝ) ≤ (3 * n : ℤ))
  omega

/-- Zigzag boundary $A$-sites at $n = 0$ lie at $(1, \sqrt{3} m)$. -/
theorem siteA_zero_right (m : ℤ) : siteA m 0 = vec2 1 (Real.sqrt 3 * (m : ℝ)) := by
  rw [siteA_eq_vec2]; simp

/-- Rescaled horizontal distance $\frac{2}{3}(A_1 - 1)$ recovers the column index $n$. -/
@[grind =] theorem two_thirds_siteA_zero_sub_one (m n : ℤ) :
    2 / 3 * (siteA m n 0 - 1) = (n : ℝ) := by rw [siteA_zero_apply]; ring

@[grind =] lemma siteB_zero_pos_iff (m n : ℤ) : 0 < siteB m n 0 ↔ 1 ≤ n := by
  rw [siteB_zero_apply]
  refine ⟨fun h ↦ ?_, fun hn ↦ by linarith [(by exact_mod_cast hn : (1 : ℝ) ≤ (n : ℝ))]⟩
  have hni : (0 : ℤ) < n := by exact_mod_cast (by linarith : (0 : ℝ) < (n : ℝ))
  omega

/-- Dirichlet boundary characterization on the $B$ sublattice: $B_1 = 0 \iff n = 0$. -/
@[grind =] theorem siteB_zero_eq_zero_iff (m n : ℤ) : siteB m n 0 = 0 ↔ n = 0 := by
  rw [siteB_zero_apply]; simp

/-- Dirichlet boundary $B$-sites at $n = 0$ lie at $(0, \sqrt{3} m)$. -/
theorem siteB_zero_right (m : ℤ) : siteB m 0 = vec2 0 (Real.sqrt 3 * (m : ℝ)) := by
  rw [siteB_eq_vec2]; simp

/-- Periodic shift $A(m + L, n) = A(m, n) + L \vec{a}_1$ along the zigzag edge. -/
theorem siteA_add_period (m n : ℤ) (L : ℕ) :
    siteA (m + L) n = siteA m n + (L : ℝ) • sublatticeVec 0 := by
  ext c; fin_cases c
  · simp
  · simp; ring

/-- Periodic shift $B(m + L, n) = B(m, n) + L \vec{a}_1$ along the zigzag edge. -/
theorem siteB_add_period (m n : ℤ) (L : ℕ) :
    siteB (m + L) n = siteB m n + (L : ℝ) • sublatticeVec 0 := by
  ext c; fin_cases c
  · simp
  · simp; ring

/-- $A$-sublattice site index type `ZMod L × ℕ` on the $L$-periodic semi-infinite cylinder. -/
@[expose] def ZigzagCylinderA (L : ℕ) : Type := ZMod L × ℕ
/-- Decidable equality on `ZigzagCylinderA L`. -/
instance instDecidableEqZigzagCylinderA (L : ℕ) : DecidableEq (ZigzagCylinderA L) :=
  inferInstanceAs (DecidableEq (ZMod L × ℕ))
/-- Countability of `ZigzagCylinderA L`. -/
instance instCountableZigzagCylinderA (L : ℕ) : Countable (ZigzagCylinderA L) := by
  cases L with
  | zero => change Countable (ℤ × ℕ); infer_instance
  | succ n => change Countable (Fin (n + 1) × ℕ); infer_instance
/-- Default site `(0, 0)` on `ZigzagCylinderA L`. -/
instance instInhabitedZigzagCylinderA (L : ℕ) : Inhabited (ZigzagCylinderA L) := ⟨((0 : ZMod L), 0)⟩

/-- $B$-sublattice site index type `ZMod L × ℕ` on the $L$-periodic semi-infinite cylinder. -/
@[expose] def ZigzagCylinderB (L : ℕ) : Type := ZMod L × ℕ
/-- Decidable equality on `ZigzagCylinderB L`. -/
instance instDecidableEqZigzagCylinderB (L : ℕ) : DecidableEq (ZigzagCylinderB L) :=
  inferInstanceAs (DecidableEq (ZMod L × ℕ))
/-- Countability of `ZigzagCylinderB L`. -/
instance instCountableZigzagCylinderB (L : ℕ) : Countable (ZigzagCylinderB L) := by
  cases L with
  | zero => change Countable (ℤ × ℕ); infer_instance
  | succ n => change Countable (Fin (n + 1) × ℕ); infer_instance
/-- Default site `(0, 0)` on `ZigzagCylinderB L`. -/
instance instInhabitedZigzagCylinderB (L : ℕ) : Inhabited (ZigzagCylinderB L) := ⟨((0 : ZMod L), 0)⟩

/-- Representative Euclidean position `siteA p.1.val p.2` of `p : ZigzagCylinderA L`. -/
noncomputable def cylinderAPos {L : ℕ} (p : ZigzagCylinderA L) : EuclideanSpace ℝ (Fin 2) :=
  siteA (p.1.val : ℤ) (p.2 : ℤ)

/-- Representative Euclidean position `siteB p.1.val (p.2 + 1)` of `p : ZigzagCylinderB L`. -/
noncomputable def cylinderBPos {L : ℕ} (p : ZigzagCylinderB L) : EuclideanSpace ℝ (Fin 2) :=
  siteB (p.1.val : ℤ) ((p.2 : ℤ) + 1)

lemma cylinderAPos_def {L : ℕ} (p : ZigzagCylinderA L) :
    cylinderAPos p = siteA (p.1.val : ℤ) (p.2 : ℤ) := by rfl
lemma cylinderBPos_def {L : ℕ} (p : ZigzagCylinderB L) :
    cylinderBPos p = siteB (p.1.val : ℤ) ((p.2 : ℤ) + 1) := by rfl
@[simp, grind =] lemma cylinderAPos_zero_apply {L : ℕ} (p : ZigzagCylinderA L) :
    cylinderAPos p 0 = 3 / 2 * (p.2 : ℝ) + 1 := by simp [cylinderAPos_def]
@[simp, grind =] lemma cylinderAPos_one_apply {L : ℕ} (p : ZigzagCylinderA L) :
    cylinderAPos p 1 = Real.sqrt 3 * (p.1.val : ℝ) - Real.sqrt 3 / 2 * (p.2 : ℝ) := by
  simp [cylinderAPos_def]
@[simp, grind =] lemma cylinderBPos_zero_apply {L : ℕ} (p : ZigzagCylinderB L) :
    cylinderBPos p 0 = 3 / 2 * ((p.2 : ℝ) + 1) := by simp [cylinderBPos_def]
@[simp, grind =] lemma cylinderBPos_one_apply {L : ℕ} (p : ZigzagCylinderB L) :
    cylinderBPos p 1 = Real.sqrt 3 * (p.1.val : ℝ) - Real.sqrt 3 / 2 * ((p.2 : ℝ) + 1) := by
  simp [cylinderBPos_def]

/-- For $L \neq 0$, `cylinderAPos` is injective on `ZigzagCylinderA L`. -/
theorem cylinderAPos_injective (L : ℕ) [NeZero L] :
    Function.Injective (cylinderAPos (L := L)) := fun _ _ h ↦ by
  rw [cylinderAPos_def, cylinderAPos_def, siteA_eq_iff] at h
  exact Prod.ext (ZMod.val_injective L (Int.ofNat.inj h.1)) (Int.ofNat.inj h.2)

/-- For $L \neq 0$, `cylinderBPos` is injective on `ZigzagCylinderB L`. -/
theorem cylinderBPos_injective (L : ℕ) [NeZero L] :
    Function.Injective (cylinderBPos (L := L)) := fun _ _ h ↦ by
  rw [cylinderBPos_def, cylinderBPos_def, siteB_eq_iff] at h
  exact Prod.ext (ZMod.val_injective L (Int.ofNat.inj h.1)) (by have := h.2; omega)

/-- Distinct $A$-sites on `ZigzagCylinderA L` ($L \neq 0$) are separated by at least $\sqrt{3}$. -/
theorem sqrt_three_le_norm_cylinderAPos_sub {L : ℕ} [NeZero L]
    {p q : ZigzagCylinderA L} (hpq : p ≠ q) : Real.sqrt 3 ≤ ‖cylinderAPos p - cylinderAPos q‖ :=
  sqrt_three_le_norm_siteA_sub fun h ↦ hpq <|
    Prod.ext (ZMod.val_injective L (Int.ofNat.inj (congrArg Prod.fst h)))
      (Int.ofNat.inj (congrArg Prod.snd h))

/-- Distinct $B$-sites on `ZigzagCylinderB L` ($L \neq 0$) are separated by at least $\sqrt{3}$. -/
theorem sqrt_three_le_norm_cylinderBPos_sub {L : ℕ} [NeZero L]
    {p q : ZigzagCylinderB L} (hpq : p ≠ q) : Real.sqrt 3 ≤ ‖cylinderBPos p - cylinderBPos q‖ := by
  refine sqrt_three_le_norm_siteB_sub fun h ↦ hpq ?_
  have hn : (p.2 : ℤ) + 1 = (q.2 : ℤ) + 1 := congrArg Prod.snd h
  exact Prod.ext (ZMod.val_injective L (Int.ofNat.inj (congrArg Prod.fst h))) (by omega)

/-- Finite $L \times W$ zigzag-bearded cylinder $A$-sublattice carrier `ZMod L × Fin (W + 1)`. -/
@[expose] def ZigzagRibbonA (L W : ℕ) : Type := ZMod L × Fin (W + 1)
/-- Decidable equality on `ZigzagRibbonA L W`. -/
instance instDecidableEqZigzagRibbonA (L W : ℕ) : DecidableEq (ZigzagRibbonA L W) :=
  inferInstanceAs (DecidableEq (ZMod L × Fin (W + 1)))
/-- Finite enumeration of `ZigzagRibbonA L W` when `L ≠ 0`. -/
instance instFintypeZigzagRibbonA (L W : ℕ) [NeZero L] : Fintype (ZigzagRibbonA L W) :=
  inferInstanceAs (Fintype (ZMod L × Fin (W + 1)))

/-- Finite $L \times W$ zigzag-bearded cylinder $B$-sublattice carrier `ZMod L × Fin W`. -/
@[expose] def ZigzagRibbonB (L W : ℕ) : Type := ZMod L × Fin W
/-- Decidable equality on `ZigzagRibbonB L W`. -/
instance instDecidableEqZigzagRibbonB (L W : ℕ) : DecidableEq (ZigzagRibbonB L W) :=
  inferInstanceAs (DecidableEq (ZMod L × Fin W))
/-- Finite enumeration of `ZigzagRibbonB L W` when `L ≠ 0`. -/
instance instFintypeZigzagRibbonB (L W : ℕ) [NeZero L] : Fintype (ZigzagRibbonB L W) :=
  inferInstanceAs (Fintype (ZMod L × Fin W))

/-- Nearest-neighbour hopping matrix $T : B \times A \to \mathbb{C}$ on the finite $L \times W$
zigzag-bearded cylinder, summing `t` over the three nearest-neighbour bonds. -/
def zigzagRibbonHopping (L W : ℕ) (t : ℂ) :
    Matrix (ZigzagRibbonB L W) (ZigzagRibbonA L W) ℂ :=
  Matrix.of fun b a ↦
    (if a.1 = b.1 ∧ a.2 = b.2.succ then t else 0) +
    (if a.1 = b.1 - 1 ∧ a.2 = b.2.castSucc then t else 0) +
    (if a.1 = b.1 ∧ a.2 = b.2.castSucc then t else 0)

lemma zigzagRibbonHopping_def (L W : ℕ) (t : ℂ) :
    zigzagRibbonHopping L W t = Matrix.of fun b a ↦
      (if a.1 = b.1 ∧ a.2 = b.2.succ then t else 0) +
      (if a.1 = b.1 - 1 ∧ a.2 = b.2.castSucc then t else 0) +
      (if a.1 = b.1 ∧ a.2 = b.2.castSucc then t else 0) := by rfl

@[simp, grind =] lemma zigzagRibbonHopping_apply (L W : ℕ) (t : ℂ)
    (b : ZigzagRibbonB L W) (a : ZigzagRibbonA L W) :
    zigzagRibbonHopping L W t b a =
      (if a.1 = b.1 ∧ a.2 = b.2.succ then t else 0) +
      (if a.1 = b.1 - 1 ∧ a.2 = b.2.castSucc then t else 0) +
      (if a.1 = b.1 ∧ a.2 = b.2.castSucc then t else 0) := by rfl

/-- On the finite $L \times W$ zigzag-bearded cylinder ($L \neq 0$, $t \neq 0$), $T^\dagger$ is
injective. -/
theorem zigzagRibbonHopping_conjTranspose_mulVecLin_injective (L W : ℕ) [NeZero L]
    {t : ℂ} (ht : t ≠ 0) :
    Function.Injective (zigzagRibbonHopping L W t).conjTranspose.mulVecLin := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hrow : ∀ d : ℕ, ∀ b : ZigzagRibbonB L W, W - 1 - b.2.val = d → v b = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro b0 hjd
      let a0 : ZigzagRibbonA L W := (b0.1, b0.2.succ)
      have heval : ((zigzagRibbonHopping L W t).conjTranspose.mulVecLin v) a0 = 0 := by
        rw [hv]; rfl
      rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at heval
      have hne_sc : b0.2.succ ≠ b0.2.castSucc := fun h ↦ by
        have hv0 := congrArg Fin.val h; simp [Fin.val_castSucc] at hv0
      have hsum : ∑ b : ZigzagRibbonB L W,
          (zigzagRibbonHopping L W t).conjTranspose a0 b * v b = star t * v b0 := by
        rw [Finset.sum_eq_single b0]
        · rw [Matrix.conjTranspose_apply, zigzagRibbonHopping_apply]; simp [a0, hne_sc]
        · intro b _ hne
          rw [Matrix.conjTranspose_apply, zigzagRibbonHopping_apply]
          have h1 : ¬(a0.1 = b.1 ∧ a0.2 = b.2.succ) := fun ⟨h1, h2⟩ ↦
            hne (Prod.ext h1.symm (Fin.succ_injective _ h2.symm))
          by_cases hcast : a0.2 = b.2.castSucc
          · have hij : b0.2.val + 1 = b.2.val := by
              simpa [a0, Fin.val_castSucc] using congrArg Fin.val hcast
            have hd_lt : W - 1 - b.2.val < d := by have := b.2.isLt; omega
            rw [ih (W - 1 - b.2.val) hd_lt b rfl, mul_zero]
          · simp [h1, hcast]
        · simp
      rw [hsum, mul_eq_zero] at heval
      exact heval.resolve_left fun hst ↦ ht (star_eq_zero.1 hst)
  funext b; exact hrow (W - 1 - b.2.val) b rfl

/-- Discrete bulk transverse momentum $k_2 = \frac{2\pi \ell}{\sqrt{3} L}$. -/
noncomputable def bulkK2 (L : ℕ) (ℓ : Fin L) : ℝ :=
  2 * Real.pi * (ℓ : ℝ) / (Real.sqrt 3 * (L : ℝ))

lemma bulkK2_def (L : ℕ) (ℓ : Fin L) :
    bulkK2 L ℓ = 2 * Real.pi * (ℓ : ℝ) / (Real.sqrt 3 * (L : ℝ)) := by rfl

@[simp, grind =] lemma sqrt_three_div_two_mul_bulkK2 (L : ℕ) (ℓ : Fin L) :
    Real.sqrt 3 / 2 * bulkK2 L ℓ = Real.pi * (ℓ : ℝ) / (L : ℝ) := by
  have hsqrt : (Real.sqrt 3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  rw [bulkK2_def]; field_simp [hsqrt]

/-- Periodicity $\exp(i k_2 A_2(m + L, n)) = \exp(i k_2 A_2(m, n))$ for `bulkK2 L ℓ`. -/
theorem exp_I_bulkK2_siteA_add_period (L : ℕ) (ℓ : Fin L) (m n : ℤ) :
    Complex.exp (Complex.I * ((bulkK2 L ℓ * siteA (m + L) n 1 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((bulkK2 L ℓ * siteA m n 1 : ℝ) : ℂ)) := by
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt (Nat.zero_lt_of_lt ℓ.isLt))
  have hsqrt : (Real.sqrt 3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  have hdiff :
      bulkK2 L ℓ * siteA (m + L) n 1 = bulkK2 L ℓ * siteA m n 1 + (ℓ : ℝ) * (2 * Real.pi) := by
    rw [siteA_one_apply, siteA_one_apply, bulkK2_def]; push_cast; field_simp [hL_ne, hsqrt]; ring
  rw [hdiff]; push_cast; rw [mul_add, Complex.exp_add]
  have hexp : Complex.exp (Complex.I * ((ℓ : ℂ) * (2 * ↑Real.pi))) = 1 := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using Complex.exp_int_mul_two_pi_mul_I (ℓ.val : ℤ)
  rw [hexp, mul_one]

/-- Finite set of normalizable, non-vanishing discrete edge-mode indices
$\ell \in \mathbb{Z}$ satisfying $L < 3\ell < 2L$ and $2\ell \neq L$. -/
@[expose] def edgeModeFinset (L : ℕ) : Finset ℤ :=
  (Finset.Ioo (0 : ℤ) (L : ℤ)).filter fun ℓ ↦
    (L : ℤ) < 3 * ℓ ∧ 3 * ℓ < 2 * (L : ℤ) ∧ 2 * ℓ ≠ (L : ℤ)

@[simp, grind =] lemma mem_edgeModeFinset {L : ℕ} {ℓ : ℤ} :
    ℓ ∈ edgeModeFinset L ↔ (L : ℤ) < 3 * ℓ ∧ 3 * ℓ < 2 * (L : ℤ) ∧ 2 * ℓ ≠ (L : ℤ) := by
  simp only [edgeModeFinset, Finset.mem_filter, Finset.mem_Ioo]; omega

/-- Subtype of allowed discrete edge-mode indices $\ell \in \mathrm{edgeModeFinset}\ L$. -/
@[expose] def EdgeMode (L : ℕ) : Type := {ℓ : ℤ // ℓ ∈ edgeModeFinset L}
/-- Decidable equality on `EdgeMode L`. -/
instance instDecidableEqEdgeMode (L : ℕ) : DecidableEq (EdgeMode L) :=
  inferInstanceAs (DecidableEq {ℓ : ℤ // ℓ ∈ edgeModeFinset L})
/-- Finite enumeration of `EdgeMode L`. -/
instance instFintypeEdgeMode (L : ℕ) : Fintype (EdgeMode L) :=
  Finset.Subtype.fintype (edgeModeFinset L)

/-- Number $N$ of normalizable, non-vanishing edge modes per spin species. -/
@[expose] def edgeModeCount (L : ℕ) : ℕ := (edgeModeFinset L).card
lemma edgeModeCount_def (L : ℕ) : edgeModeCount L = (edgeModeFinset L).card := by rfl
@[simp] lemma card_edgeMode (L : ℕ) : Fintype.card (EdgeMode L) = edgeModeCount L :=
  Fintype.card_coe (edgeModeFinset L)

/-- Cosine characterization of `edgeModeFinset L` for $0 < L$ and $0 \le \ell < L$:
$|2 \cos(\pi \ell / L)| < 1 \wedge \cos(\pi \ell / L) \neq 0$. -/
theorem mem_edgeModeFinset_iff_cos {L : ℕ} (hL : 0 < L) {ℓ : ℤ}
    (hℓ0 : 0 ≤ ℓ) (hℓL : ℓ < (L : ℤ)) :
    ℓ ∈ edgeModeFinset L ↔
      |2 * Real.cos (Real.pi * (ℓ : ℝ) / (L : ℝ))| < 1 ∧
        Real.cos (Real.pi * (ℓ : ℝ) / (L : ℝ)) ≠ 0 := by
  rw [mem_edgeModeFinset]
  let θ : ℝ := Real.pi * (ℓ : ℝ) / (L : ℝ)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 hL
  have hθ_mem : θ ∈ Set.Icc 0 Real.pi :=
    ⟨div_nonneg (mul_nonneg Real.pi_pos.le (Int.cast_nonneg hℓ0)) hL_pos.le,
      (div_le_iff₀ hL_pos).2 (by
        nlinarith [Real.pi_pos, (le_of_lt (by exact_mod_cast hℓL : (ℓ : ℝ) < (L : ℝ)))])⟩
  have hcos_2pi3 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring
  have habs_iff : |2 * Real.cos θ| < 1 ↔ (L : ℤ) < 3 * ℓ ∧ 3 * ℓ < 2 * (L : ℤ) := by
    rw [abs_lt, show (-1 < 2 * Real.cos θ ∧ 2 * Real.cos θ < 1) ↔
      (Real.cos (2 * Real.pi / 3) < Real.cos θ ∧ Real.cos θ < Real.cos (Real.pi / 3)) from by
        rw [hcos_2pi3, Real.cos_pi_div_three]
        exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩,
      Real.strictAntiOn_cos.lt_iff_gt ⟨by positivity, by linarith [Real.pi_pos]⟩ hθ_mem,
      Real.strictAntiOn_cos.lt_iff_gt hθ_mem ⟨by positivity, by linarith [Real.pi_pos]⟩]
    dsimp [θ]; rw [div_lt_iff₀ hL_pos, lt_div_iff₀ hL_pos]
    have hpi3_pos : 0 < Real.pi / 3 := by positivity
    refine ⟨fun ⟨hu, hl⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
    · have := mul_lt_mul_of_pos_left hl (by norm_num : (0 : ℝ) < 3)
      exact_mod_cast (by nlinarith [Real.pi_pos] : (L : ℝ) < 3 * (ℓ : ℝ))
    · have := mul_lt_mul_of_pos_left hu (by norm_num : (0 : ℝ) < 3)
      exact_mod_cast (by nlinarith [Real.pi_pos] : 3 * (ℓ : ℝ) < 2 * (L : ℝ))
    · linarith [mul_lt_mul_of_pos_left (by exact_mod_cast h2 : 3 * (ℓ : ℝ) < 2 * (L : ℝ)) hpi3_pos]
    · linarith [mul_lt_mul_of_pos_left (by exact_mod_cast h1 : (L : ℝ) < 3 * (ℓ : ℝ)) hpi3_pos]
  have hne_iff : Real.cos θ ≠ 0 ↔ 2 * ℓ ≠ (L : ℤ) := by
    refine not_congr ?_
    rw [← Real.cos_pi_div_two,
      Real.strictAntiOn_cos.injOn.eq_iff hθ_mem ⟨by positivity, by linarith [Real.pi_pos]⟩]
    dsimp [θ]; rw [div_eq_iff hL_pos.ne']
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [← (by exact_mod_cast h : 2 * (ℓ : ℝ) = (L : ℝ))]; ring⟩
    have : 2 * (Real.pi * (ℓ : ℝ)) = 2 * (Real.pi / 2 * (L : ℝ)) := by rw [h]
    exact_mod_cast (by nlinarith [Real.pi_pos] : 2 * (ℓ : ℝ) = (L : ℝ))
  rw [habs_iff, hne_iff, and_assoc]

/-- Reflection involution $\ell \mapsto L - \ell$ preserves `edgeModeFinset L`. -/
@[grind =] theorem sub_mem_edgeModeFinset_iff {L : ℕ} {ℓ : ℤ} :
    (L : ℤ) - ℓ ∈ edgeModeFinset L ↔ ℓ ∈ edgeModeFinset L := by
  simp only [mem_edgeModeFinset]; omega

/-- No element of `edgeModeFinset L` is fixed by $\ell \mapsto L - \ell$. -/
theorem sub_ne_self_of_mem_edgeModeFinset {L : ℕ} {ℓ : ℤ} (hℓ : ℓ ∈ edgeModeFinset L) :
    (L : ℤ) - ℓ ≠ ℓ := by rw [mem_edgeModeFinset] at hℓ; omega

/-- Upper half $(L / 2, 2L / 3)$ of the discrete edge-mode index set. -/
@[expose] def edgeUpperFinset (L : ℕ) : Finset ℤ :=
  (Finset.Ioo (0 : ℤ) (L : ℤ)).filter fun ℓ ↦ (L : ℤ) < 2 * ℓ ∧ 3 * ℓ < 2 * (L : ℤ)

@[simp, grind =] lemma mem_edgeUpperFinset {L : ℕ} {ℓ : ℤ} :
    ℓ ∈ edgeUpperFinset L ↔ (L : ℤ) < 2 * ℓ ∧ 3 * ℓ < 2 * (L : ℤ) := by
  simp only [edgeUpperFinset, Finset.mem_filter, Finset.mem_Ioo]; omega

/-- The edge-mode count $N = \mathrm{edgeModeCount}\ L$ equals $2 |\mathrm{edgeUpperFinset}\ L|$. -/
theorem edgeModeCount_eq_two_mul_card_edgeUpperFinset (L : ℕ) :
    edgeModeCount L = 2 * (edgeUpperFinset L).card := by
  have hpart : edgeModeFinset L =
      edgeUpperFinset L ∪ (edgeUpperFinset L).image (fun ℓ : ℤ ↦ (L : ℤ) - ℓ) := by
    ext ℓ
    simp only [Finset.mem_union, Finset.mem_image, mem_edgeModeFinset, mem_edgeUpperFinset]
    refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with h | ⟨m, hm, rfl⟩ <;> omega⟩
    by_cases hgt : (L : ℤ) < 2 * ℓ
    · exact Or.inl ⟨hgt, h.2.1⟩
    · exact Or.inr ⟨(L : ℤ) - ℓ, by omega, by omega⟩
  have hdisj :
      Disjoint (edgeUpperFinset L) ((edgeUpperFinset L).image (fun ℓ : ℤ ↦ (L : ℤ) - ℓ)) := by
    rw [Finset.disjoint_left]
    rintro ℓ h1 h2; rw [Finset.mem_image] at h2; rcases h2 with ⟨m, hm, rfl⟩
    rw [mem_edgeUpperFinset] at h1 hm; omega
  have hinj : Function.Injective (fun ℓ : ℤ ↦ (L : ℤ) - ℓ) :=
    fun a b (h : (L : ℤ) - a = (L : ℤ) - b) ↦ by omega
  rw [edgeModeCount_def, hpart, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hinj, two_mul]

/-- For period $L = 5$, the allowed discrete edge-mode indices are $\{2, 3\}$. -/
theorem edgeModeFinset_five : edgeModeFinset 5 = {2, 3} := by decide
/-- For period $L = 3$, $N = 0$. -/
theorem edgeModeCount_three : edgeModeCount 3 = 0 := by decide
/-- For period $L = 4$, $N = 0$. -/
theorem edgeModeCount_four : edgeModeCount 4 = 0 := by decide
/-- For period $L = 5$, $N = 2$. -/
theorem edgeModeCount_five : edgeModeCount 5 = 2 := by decide
/-- For period $L = 6$, $N = 0$. -/
theorem edgeModeCount_six : edgeModeCount 6 = 0 := by decide
/-- For period $L = 7$, $N = 2$. -/
theorem edgeModeCount_seven : edgeModeCount 7 = 2 := by decide
/-- For period $L = 11$, $N = 4$. -/
theorem edgeModeCount_eleven : edgeModeCount 11 = 4 := by decide


end Papers.arxiv_2211_09282
