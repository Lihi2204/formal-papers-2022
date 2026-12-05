module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dohyun Kim, Hansol Park, Woojoo Shim,
   "Higher-order interaction model from geometric measurements", arXiv:2211.13001v1,
   https://arxiv.org/abs/2211.13001. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_13001.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Reduced Simplicial Potentials, Gradients, and Weighted Coordinate Intertwining

Formalizes the reduced `n`-simplex potential, permutation-symmetry and fiber decomposition, exact
partial gradients, fiber-weighted vector field, and diagonal coordinate scaling equivalence from
Section 4 of Dohyun Kim, Hansol Park, and Woojoo Shim (`arXiv:2211.13001v1`),
under standard Lean axioms.

## Main declarations

* `IsPermSymmetricSimplices`, `simplicialFiber`, `nonempty_of_simplicialFiber_nonempty`,
  `sum_card_simplicialFiber`, `simplicialFiber_univ`, `card_simplicialFiber_univ`:
  permutation symmetry and vertex-incidence fibers `S_i` for reduced simplex families.
* `reducedPotential`, `reducedPotential_nonneg`, `reducedPotential_vadd_const`,
  `reducedPotential_smul`, `reducedPotential_univ_eq_div_card`, `contDiff_reducedPotential`,
  `hasGradientAt_reducedPotential`, `gradient_reducedPotential_apply`,
  `inner_gradient_reducedPotential_self`, `sum_gradient_reducedPotential_eq_zero`:
  reduced `n`-simplex potential, invariances, exact gradient (`1 / (2 * |S|)`), Euler identity,
  and vanishing gradient sum.
* `reducedWeightedField`, `reducedWeightedField_apply_eq_gradient_div`,
  `reducedWeightedField_univ_eq_gradient`, `sum_smul_reducedWeightedField_eq_zero`:
  fiber-weighted vector field (`1 / (2 * |S_i|)`) matching `S = Finset.univ` and conserving the
  fiber-weighted barycenter.
* `reducedWeightEquiv`, `reducedWeightEquiv_norm_sq`, `scaledReducedPotential`,
  `scaledReducedPotential_nonneg`, `contDiff_scaledReducedPotential`,
  `hasGradientAt_scaledReducedPotential`, `gradient_scaledReducedPotential`,
  `inner_gradient_scaledReducedPotential_self`:
  weighted coordinate equivalence intertwining `reducedWeightedField` with the gradient of
  `scaledReducedPotential`.

## Source correspondence & formalization notes

* Section 4, `\eqref{E-1}` and `\eqref{E-2}` (`arXiv:2211.13001v1`):
  `reducedPotential` and `reducedWeightedField`. As proved in `hasGradientAt_reducedPotential`,
  the true partial gradient of `reducedPotential` carries denominator `2 * |S|`, whereas the RHS
  printed in `\eqref{E-2}` carries `2 * |S_i|`; the two flows coincide on `S = Finset.univ` (up to
  global `1 / N` scaling) and are intertwined on general symmetric `S` with nonempty fibers by
  `reducedWeightEquiv`.
-/

@[expose] public section

open Filter Set
open scoped Gradient Matrix RealInnerProductSpace

namespace Papers.arxiv_2211_13001

/-! ### 1. Permutation symmetry, fibers, reduced potential, and gradients -/

section ReducedPotential

/-- `S` is permutation-symmetric if closed under precomposition by `Equiv.Perm (Fin (n + 1))`. -/
def IsPermSymmetricSimplices {n N : ℕ} (S : Finset (Fin (n + 1) → Fin N)) : Prop :=
  ∀ (j : Fin (n + 1) → Fin N) (σ : Equiv.Perm (Fin (n + 1))), j ∈ S → j ∘ σ ∈ S

/-- Definitional unfolding of `IsPermSymmetricSimplices`. -/
theorem isPermSymmetricSimplices_def {n N : ℕ} (S : Finset (Fin (n + 1) → Fin N)) :
    IsPermSymmetricSimplices S ↔
      ∀ (j : Fin (n + 1) → Fin N) (σ : Equiv.Perm (Fin (n + 1))), j ∈ S → j ∘ σ ∈ S :=
  Iff.rfl

/-- Characterization of `IsPermSymmetricSimplices`. -/
@[simp, grind =]
theorem isPermSymmetricSimplices_iff {n N : ℕ} (S : Finset (Fin (n + 1) → Fin N)) :
    IsPermSymmetricSimplices S ↔
      ∀ (j : Fin (n + 1) → Fin N) (σ : Equiv.Perm (Fin (n + 1))), j ∈ S → j ∘ σ ∈ S :=
  Iff.rfl

/-- Permutation invariance of membership in a permutation-symmetric simplex set. -/
theorem IsPermSymmetricSimplices.mem_comp_iff {n N : ℕ} {S : Finset (Fin (n + 1) → Fin N)}
    (hS : IsPermSymmetricSimplices S) (j : Fin (n + 1) → Fin N)
    (σ : Equiv.Perm (Fin (n + 1))) : j ∘ σ ∈ S ↔ j ∈ S :=
  ⟨fun h ↦ by simpa [Function.comp_assoc] using hS (j ∘ σ) σ⁻¹ h, hS j σ⟩

/-- The fiber `S_i` of `n`-tuples `j : Fin n → Fin N` whose `snoc` with `i` lies in `S`. -/
def simplicialFiber {n N : ℕ} (S : Finset (Fin (n + 1) → Fin N)) (i : Fin N) :
    Finset (Fin n → Fin N) :=
  Finset.univ.filter fun j ↦ Fin.snoc j i ∈ S

/-- Definitional unfolding of `simplicialFiber`. -/
theorem simplicialFiber_def {n N : ℕ} (S : Finset (Fin (n + 1) → Fin N)) (i : Fin N) :
    simplicialFiber S i = Finset.univ.filter fun j ↦ Fin.snoc j i ∈ S :=
  rfl

/-- Membership characterization for `simplicialFiber`. -/
@[simp, grind =]
theorem mem_simplicialFiber_iff {n N : ℕ} {S : Finset (Fin (n + 1) → Fin N)}
    {i : Fin N} {j : Fin n → Fin N} : j ∈ simplicialFiber S i ↔ Fin.snoc j i ∈ S := by
  simp [simplicialFiber_def]

private noncomputable def snocSwapEquiv (n N : ℕ) (k : Fin (n + 1)) :
    (Fin n → Fin N) × Fin N ≃ (Fin (n + 1) → Fin N) where
  toFun := fun p ↦ (Fin.snoc p.1 p.2) ∘ Equiv.swap k (Fin.last n)
  invFun := fun j ↦
    (fun a : Fin n ↦ j ((Equiv.swap k (Fin.last n)) a.castSucc),
      j ((Equiv.swap k (Fin.last n)) (Fin.last n)))
  left_inv := fun ⟨_, _⟩ ↦ by ext a <;> simp
  right_inv := fun j ↦ by
    ext a
    dsimp
    have hsnoc : ∀ x : Fin (n + 1),
        Fin.snoc (α := fun _ ↦ Fin N)
          (fun b : Fin n ↦ j ((Equiv.swap k (Fin.last n)) b.castSucc))
          (j ((Equiv.swap k (Fin.last n)) (Fin.last n))) x =
          j ((Equiv.swap k (Fin.last n)) x) := by
      intro x
      rcases Fin.eq_castSucc_or_eq_last x with ⟨b, rfl⟩ | rfl <;> simp
    rw [hsnoc, Equiv.swap_apply_self]

/-- Any nonempty fiber `simplicialFiber S i` witnesses nonemptiness of `S`. -/
theorem nonempty_of_simplicialFiber_nonempty {n N : ℕ} {S : Finset (Fin (n + 1) → Fin N)}
    {i : Fin N} (h : (simplicialFiber S i).Nonempty) : S.Nonempty :=
  let ⟨j, hj⟩ := h
  ⟨Fin.snoc j i, mem_simplicialFiber_iff.mp hj⟩

/-- The fiber cardinalities sum to `S.card`. -/
theorem sum_card_simplicialFiber {n N : ℕ} (S : Finset (Fin (n + 1) → Fin N)) :
    ∑ i : Fin N, (simplicialFiber S i).card = S.card := by
  let e := snocSwapEquiv n N (Fin.last n)
  calc
    ∑ i : Fin N, (simplicialFiber S i).card
        = ∑ i : Fin N, ∑ j : Fin n → Fin N, if Fin.snoc j i ∈ S then (1 : ℕ) else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [simplicialFiber_def, Finset.card_filter]
    _ = ∑ p : (Fin n → Fin N) × Fin N, if e p ∈ S then (1 : ℕ) else 0 := by
          rw [Finset.sum_comm, ← Fintype.sum_prod_type
            (fun p : (Fin n → Fin N) × Fin N ↦ if Fin.snoc p.1 p.2 ∈ S then (1 : ℕ) else 0)]
          exact Finset.sum_congr rfl fun p _ ↦ by simp [e, snocSwapEquiv]
    _ = S.card := by
          rw [Fintype.sum_equiv e _ (fun j ↦ if j ∈ S then (1 : ℕ) else 0) fun _ ↦ rfl,
            ← Finset.card_filter]
          simp

/-- For `S = Finset.univ`, every fiber equals `Finset.univ`. -/
@[simp]
theorem simplicialFiber_univ (n N : ℕ) (i : Fin N) :
    simplicialFiber (Finset.univ : Finset (Fin (n + 1) → Fin N)) i = Finset.univ := by
  ext j
  simp

/-- For `S = Finset.univ`, every fiber has cardinality `N ^ n`. -/
theorem card_simplicialFiber_univ (n N : ℕ) (i : Fin N) :
    (simplicialFiber (Finset.univ : Finset (Fin (n + 1) → Fin N)) i).card = N ^ n := by
  simp

/-- The reduced `n`-simplex potential. -/
noncomputable def reducedPotential (n : ℕ) (κ : ℝ) {d N : ℕ}
    (S : Finset (Fin (n + 1) → Fin N)) (X : Config d N) : ℝ :=
  (κ / (2 * (n + 1 : ℝ) * (S.card : ℝ))) * ∑ j ∈ S, Affine.simplexVol (fun k ↦ X (j k)) ^ 2

/-- Definitional unfolding of `reducedPotential`. -/
theorem reducedPotential_def (n : ℕ) (κ : ℝ) {d N : ℕ}
    (S : Finset (Fin (n + 1) → Fin N)) (X : Config d N) :
    reducedPotential n κ S X = (κ / (2 * (n + 1 : ℝ) * (S.card : ℝ))) *
      ∑ j ∈ S, Affine.simplexVol (fun k ↦ X (j k)) ^ 2 :=
  rfl

/-- For nonnegative coupling `0 ≤ κ`, `reducedPotential` is nonnegative. -/
theorem reducedPotential_nonneg (n : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) {d N : ℕ}
    (S : Finset (Fin (n + 1) → Fin N)) (X : Config d N) : 0 ≤ reducedPotential n κ S X := by
  rw [reducedPotential_def]
  positivity

/-- Translating all particles by a constant vector `ξ` preserves `reducedPotential`. -/
theorem reducedPotential_vadd_const (n : ℕ) (κ : ℝ) {d N : ℕ}
    (S : Finset (Fin (n + 1) → Fin N)) (X : Config d N) (ξ : EuclideanSpace ℝ (Fin d)) :
    reducedPotential n κ S (WithLp.toLp 2 (fun i ↦ ξ + X i)) = reducedPotential n κ S X := by
  simp only [reducedPotential_def]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦
    congrArg (· ^ 2) (Affine.simplexVol_vadd_const (fun k ↦ X (j k)) ξ))

private lemma simplexVol_smul_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n : ℕ} (c : ℝ) (p : Fin (n + 1) → V) :
    Affine.simplexVol (c • p) ^ 2 = c ^ (2 * n) * Affine.simplexVol p ^ 2 := by
  have h1 := Affine.simplexVol_sq_eq_gram_det (c • p)
  have h2 := Affine.simplexVol_sq_eq_gram_det p
  have hgram :
      Matrix.gram ℝ (fun i : Fin n ↦ (c • p) i.succ -ᵥ (c • p) 0) =
        (c ^ 2) • Matrix.gram ℝ (fun i : Fin n ↦ p i.succ -ᵥ p 0) := by
    ext i j
    simp only [Matrix.gram_apply, Matrix.smul_apply, Pi.smul_apply, vsub_eq_sub, ← smul_sub,
      inner_smul_left, inner_smul_right, smul_eq_mul, starRingEnd_apply, star_trivial]
    ring
  rw [hgram, Matrix.det_smul, Fintype.card_fin, ← h2] at h1
  refine mul_left_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))) ?_
  calc
    (n.factorial : ℝ) ^ 2 * Affine.simplexVol (c • p) ^ 2
        = ((n.factorial : ℝ) * Affine.simplexVol (c • p)) ^ 2 := by ring
    _ = (c ^ 2) ^ n * ((n.factorial : ℝ) * Affine.simplexVol p) ^ 2 := h1
    _ = (n.factorial : ℝ) ^ 2 * (c ^ (2 * n) * Affine.simplexVol p ^ 2) := by
        rw [← pow_mul, mul_comm 2 n, mul_pow]
        ring

/-- Positive-integer degree `2 * n` homogeneity of `reducedPotential`. -/
theorem reducedPotential_smul (n : ℕ) (κ : ℝ) {d N : ℕ}
    (S : Finset (Fin (n + 1) → Fin N)) (c : ℝ) (X : Config d N) :
    reducedPotential n κ S (c • X) = c ^ (2 * n) * reducedPotential n κ S X := by
  simp only [reducedPotential_def]
  have hterm : ∀ j : Fin (n + 1) → Fin N,
      Affine.simplexVol (fun k ↦ (c • X) (j k)) ^ 2 =
        c ^ (2 * n) * Affine.simplexVol (fun k ↦ X (j k)) ^ 2 :=
    fun j ↦ simplexVol_smul_sq c (fun k ↦ X (j k))
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- When `S = Finset.univ` and `0 < N`, `reducedPotential n κ Finset.univ X` equals
`(N : ℝ)⁻¹ * simplexPotential n κ X`. -/
theorem reducedPotential_univ_eq_div_card (n : ℕ) (κ : ℝ) {d N : ℕ} (hN : 0 < N)
    (X : Config d N) :
    reducedPotential n κ Finset.univ X = (N : ℝ)⁻¹ * simplexPotential n κ X := by
  rw [reducedPotential_def, simplexPotential_def,
    show ((Finset.univ : Finset (Fin (n + 1) → Fin N)).card : ℝ) = (N : ℝ) ^ (n + 1) by
      simp [Finset.card_univ, Fintype.card_fin], ← mul_assoc]
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  congr 1
  rw [pow_succ']
  field_simp

/-- `reducedPotential n κ S` is `C^m` on `Config d N` for every `m : WithTop ℕ∞`. -/
theorem contDiff_reducedPotential (n : ℕ) (κ : ℝ) {d N : ℕ}
    (S : Finset (Fin (n + 1) → Fin N)) (m : WithTop ℕ∞) :
    ContDiff ℝ m (reducedPotential n κ S (d := d) (N := N)) := by
  let L : (Fin (n + 1) → Fin N) → Config d N →L[ℝ] (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :=
    fun j ↦ ContinuousLinearMap.pi fun k ↦ PiLp.proj 2 _ (j k)
  change ContDiff ℝ m fun X : Config d N ↦
    (κ / (2 * (n + 1 : ℝ) * (S.card : ℝ))) • ∑ j ∈ S, Affine.simplexVol (L j X) ^ 2
  exact ContDiff.const_smul _ (ContDiff.sum fun j _ ↦
    (Affine.contDiff_simplexVol_sq m).comp (L j).contDiff)

private noncomputable def snocLastCLM (n d : ℕ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) where
  toFun := fun w ↦ Pi.single (Fin.last n) w
  map_add' := fun _ _ ↦ by simp [Pi.single_add]
  map_smul' := fun _ _ ↦ by simp [Pi.single_smul]
  cont := continuous_pi fun a ↦ by
    by_cases ha : a = Fin.last n
    · subst ha; simpa using continuous_id'
    · simpa [Pi.single_apply, ha] using continuous_const

private lemma hasFDerivAt_snoc {n d : ℕ} (q : Fin n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ Fin.snoc q y) (snocLastCLM n d) x := by
  rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ Fin.snoc q y) =
      fun y ↦ (Fin.snoc q (0 : EuclideanSpace ℝ (Fin d)) :
        Fin (n + 1) → EuclideanSpace ℝ (Fin d)) + snocLastCLM n d y from by
    ext y a j
    rcases Fin.eq_castSucc_or_eq_last a with ⟨b, rfl⟩ | rfl <;>
      simp [snocLastCLM, Fin.castSucc_ne_last]]
  simpa using (hasFDerivAt_const (Fin.snoc q (0 : EuclideanSpace ℝ (Fin d))) x).fun_add
    (snocLastCLM n d).hasFDerivAt

private noncomputable def swapFinCLM (n d : ℕ) (k : Fin (n + 1)) :
    (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) →L[ℝ]
      (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) where
  toFun := fun p ↦ p ∘ Equiv.swap k (Fin.last n)
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl
  cont := continuous_pi fun _ ↦ continuous_apply _

/-- Exact gradient of `reducedPotential n κ S` when `S` is permutation-symmetric. -/
theorem hasGradientAt_reducedPotential {n : ℕ} (κ : ℝ) {d N : ℕ}
    {S : Finset (Fin (n + 1) → Fin N)} (hS : IsPermSymmetricSimplices S) (X : Config d N) :
    HasGradientAt (reducedPotential n κ S)
      (WithLp.toLp 2 fun i : Fin N ↦ (κ / (2 * (S.card : ℝ))) • ∑ j ∈ simplicialFiber S i,
        ∇ (fun y : EuclideanSpace ℝ (Fin d) ↦
          Affine.simplexVol (Fin.snoc (fun a ↦ X (j a)) y) ^ 2) (X i)) X := by
  let E := EuclideanSpace ℝ (Fin d)
  let φ : (Fin (n + 1) → E) → ℝ := fun p ↦ Affine.simplexVol p ^ 2
  have hφ_diff : Differentiable ℝ φ :=
    (Affine.contDiff_simplexVol_sq (V := E) 1).differentiable one_ne_zero
  let L : (Fin (n + 1) → Fin N) → Config d N →L[ℝ] (Fin (n + 1) → E) := fun j ↦
    ContinuousLinearMap.pi fun k ↦ PiLp.proj 2 (fun _ : Fin N ↦ E) (j k)
  have hsum : HasFDerivAt (fun Y : Config d N ↦ ∑ j ∈ S, φ (L j Y))
      (∑ j ∈ S, (fderiv ℝ φ (L j X)).comp (L j)) X :=
    HasFDerivAt.fun_sum fun j _ ↦ (hφ_diff (L j X)).hasFDerivAt.comp X (L j).hasFDerivAt
  have hpot : HasFDerivAt (reducedPotential n κ S)
      ((κ / (2 * (n + 1 : ℝ) * (S.card : ℝ))) •
        ∑ j ∈ S, (fderiv ℝ φ (L j X)).comp (L j)) X :=
    hsum.const_smul (κ / (2 * (n + 1 : ℝ) * (S.card : ℝ)))
  refine hasGradientAt_iff_hasFDerivAt.mpr ?_
  convert hpot using 1
  ext v
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
  simp only [FunLike.coe_smul, FunLike.coe_sum, ContinuousLinearMap.coe_comp, Pi.smul_apply,
    Finset.sum_apply, Function.comp_apply, smul_eq_mul]
  change (∑ i : Fin N, ⟪(κ / (2 * (S.card : ℝ))) • ∑ j ∈ simplicialFiber S i,
      ∇ (fun y : E ↦ φ (Fin.snoc (fun a ↦ X (j a)) y)) (X i), v i⟫) =
    (κ / (2 * (n + 1 : ℝ) * (S.card : ℝ))) * ∑ j ∈ S,
      fderiv ℝ φ (fun k ↦ X (j k)) (fun k ↦ v (j k))
  have hcomp_deriv : ∀ j : Fin (n + 1) → Fin N,
      fderiv ℝ φ (fun k ↦ X (j k)) (fun k ↦ v (j k)) =
        ∑ k : Fin (n + 1), fderiv ℝ φ (fun a ↦ X (j a)) (Pi.single k (v (j k))) := by
    intro j
    have hv : (fun k ↦ v (j k)) = ∑ k : Fin (n + 1), Pi.single k (v (j k)) := by
      ext a c; simp [Pi.single_apply]
    nth_rw 1 [hv]
    exact map_sum (fderiv ℝ φ (fun a ↦ X (j a))) _ Finset.univ
  simp_rw [hcomp_deriv]
  rw [Finset.sum_comm]
  have hslice : ∀ k : Fin (n + 1),
      (∑ j ∈ S, fderiv ℝ φ (fun a ↦ X (j a)) (Pi.single k (v (j k)))) =
        ∑ i : Fin N, ∑ j' ∈ simplicialFiber S i,
          ⟪∇ (fun y : E ↦ φ (Fin.snoc (fun a ↦ X (j' a)) y)) (X i), v i⟫ := by
    intro k
    let σ := Equiv.swap k (Fin.last n)
    have hswap_deriv : ∀ p w : Fin (n + 1) → E, fderiv ℝ φ p w = fderiv ℝ φ (p ∘ σ) (w ∘ σ) :=
      fun p w ↦ by
        have hc := (hφ_diff _).hasFDerivAt.comp p (swapFinCLM n d k).hasFDerivAt
        rw [show φ ∘ ⇑(swapFinCLM n d k) = φ from funext fun q ↦ by
          dsimp [φ, swapFinCLM]; exact congrArg (· ^ 2) (Affine.simplexVol_comp_equiv q _)] at hc
        exact (DFunLike.congr_fun (hc.unique (hφ_diff p).hasFDerivAt) w).symm
    rw [show (∑ j ∈ S, fderiv ℝ φ (fun a ↦ X (j a)) (Pi.single k (v (j k)))) =
        ∑ j : Fin (n + 1) → Fin N,
          if j ∈ S then fderiv ℝ φ (fun a ↦ X (j a)) (Pi.single k (v (j k))) else 0 from by
      rw [← Finset.sum_filter]; congr 1; ext j; simp,
      show (∑ j : Fin (n + 1) → Fin N,
          if j ∈ S then fderiv ℝ φ (fun a ↦ X (j a)) (Pi.single k (v (j k))) else 0) =
        ∑ p : (Fin n → Fin N) × Fin N, if p.1 ∈ simplicialFiber S p.2 then
          ⟪∇ (fun y : E ↦ φ (Fin.snoc (fun a ↦ X (p.1 a)) y)) (X p.2), v p.2⟫ else 0 from by
        refine (Fintype.sum_equiv (snocSwapEquiv n N k) _ _ fun ⟨j', i⟩ ↦ ?_).symm
        have hmem : snocSwapEquiv n N k (j', i) ∈ S ↔ j' ∈ simplicialFiber S i := by
          change Fin.snoc j' i ∘ σ ∈ S ↔ j' ∈ simplicialFiber S i
          rw [hS.mem_comp_iff, mem_simplicialFiber_iff]
        split_ifs with h1 h2 h3
        · have hvec : (fun a ↦ X ((snocSwapEquiv n N k (j', i)) a)) ∘ σ =
              Fin.snoc (fun a ↦ X (j' a)) (X i) := by
            ext a c; dsimp [snocSwapEquiv, σ]; rw [Equiv.swap_apply_self]
            rcases Fin.eq_castSucc_or_eq_last a with ⟨b, rfl⟩ | rfl <;> simp
          rw [show (snocSwapEquiv n N k (j', i)) k = i by simp [snocSwapEquiv], hswap_deriv, hvec,
            show Pi.single k (v i) ∘ σ = Pi.single (Fin.last n) (v i) from by
              ext a c; simp [Pi.single_apply, σ, Equiv.swap_apply_eq_iff]]
          have hsnoc := (hφ_diff _).hasFDerivAt.comp (X i)
            (hasFDerivAt_snoc (fun a ↦ X (j' a)) (X i))
          change ⟪∇ (fun y : E ↦ φ (Fin.snoc (fun a ↦ X (j' a)) y)) (X i), v i⟫ =
            fderiv ℝ φ (Fin.snoc (fun a ↦ X (j' a)) (X i)) (snocLastCLM n d (v i))
          rw [inner_gradient_left]
          exact DFunLike.congr_fun hsnoc.fderiv (v i)
        · exact False.elim (h2 (hmem.mpr h1))
        · exact False.elim (h1 (hmem.mp h3))
        · rfl, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter]; congr 1; ext j'; simp
  simp_rw [hslice, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    real_inner_smul_left, sum_inner, ← Finset.mul_sum]
  rw [← mul_assoc]
  congr 1
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  by_cases hScard : S.card = 0
  · simp [hScard]
  · have hSr : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hScard
    field_simp
    push_cast
    ring

/-- Componentwise formula for `∇ (reducedPotential n κ S) X i`. -/
theorem gradient_reducedPotential_apply {n : ℕ} (κ : ℝ) {d N : ℕ}
    {S : Finset (Fin (n + 1) → Fin N)} (hS : IsPermSymmetricSimplices S) (X : Config d N)
    (i : Fin N) :
    ∇ (reducedPotential n κ S) X i = (κ / (2 * (S.card : ℝ))) • ∑ j ∈ simplicialFiber S i,
      ∇ (fun y : EuclideanSpace ℝ (Fin d) ↦
        Affine.simplexVol (Fin.snoc (fun a ↦ X (j a)) y) ^ 2) (X i) := by
  rw [(hasGradientAt_reducedPotential κ hS X).gradient]

private lemma inner_gradient_self_of_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    {m : ℕ} (hsmul : ∀ c : ℝ, ∀ X : E, f (c • X) = c ^ m * f X) (X : E) :
    ⟪X, ∇ f X⟫ = (m : ℝ) * f X := by
  let φ : ℝ → ℝ := fun c ↦ f (c • X)
  have hdiff := hf.differentiable one_ne_zero X
  have hd1 : HasDerivAt φ ⟪∇ f X, X⟫ (1 : ℝ) := by
    have hcomp := ((one_smul ℝ X).symm ▸ hdiff.hasGradientAt.hasFDerivAt).comp_hasDerivAt
      (1 : ℝ) (by simpa using (hasDerivAt_id (1 : ℝ)).smul_const X)
    change HasDerivAt (f ∘ fun c : ℝ ↦ c • X) ⟪∇ f X, X⟫ (1 : ℝ)
    convert hcomp using 1
    simp
  have hd2 : HasDerivAt φ ((m : ℝ) * f X) (1 : ℝ) := by
    rw [show φ = fun c : ℝ ↦ c ^ m * f X from funext fun c ↦ hsmul c X]
    convert (hasDerivAt_pow m (1 : ℝ)).mul_const (f X) using 1
    simp
  rw [real_inner_comm]
  exact hd1.unique hd2

/-- Euler's homogeneous function identity for `reducedPotential n κ S`. -/
theorem inner_gradient_reducedPotential_self (n : ℕ) (κ : ℝ) {d N : ℕ}
    (S : Finset (Fin (n + 1) → Fin N)) (X : Config d N) :
    ⟪X, ∇ (reducedPotential n κ S) X⟫ = (2 * n : ℝ) * reducedPotential n κ S X := by
  simpa [Nat.cast_mul, Nat.cast_ofNat] using inner_gradient_self_of_smul
    (contDiff_reducedPotential n κ S 1) (m := 2 * n) (reducedPotential_smul n κ S) X

/-- The sum of all particle gradients of `reducedPotential n κ S` vanishes. -/
theorem sum_gradient_reducedPotential_eq_zero (n : ℕ) (κ : ℝ) {d N : ℕ}
    (S : Finset (Fin (n + 1) → Fin N)) (X : Config d N) :
    ∑ i : Fin N, ∇ (reducedPotential n κ S) X i = 0 := by
  let gSum : EuclideanSpace ℝ (Fin d) := ∑ i : Fin N, ∇ (reducedPotential n κ S) X i
  let v : Config d N := WithLp.toLp 2 fun _ : Fin N ↦ gSum
  let ψ : ℝ → ℝ := fun s ↦ reducedPotential n κ S (X + s • v)
  have hψ_const : ψ = fun _ ↦ reducedPotential n κ S X := funext fun s ↦ by
    have hadd : X + s • v = WithLp.toLp 2 (fun i ↦ s • gSum + X i) := by
      ext i c
      simp [v, add_comm]
    change reducedPotential n κ S (X + s • v) = reducedPotential n κ S X
    rw [hadd, reducedPotential_vadd_const]
  have hd_grad : HasDerivAt ψ ⟪∇ (reducedPotential n κ S) X, v⟫ (0 : ℝ) := by
    have hcurve : HasDerivAt (fun s : ℝ ↦ X + s • v) v (0 : ℝ) := by
      simpa using (hasDerivAt_const (0 : ℝ) X).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)
    have hcomp := ((show X + (0 : ℝ) • v = X by simp) ▸
      ((contDiff_reducedPotential n κ S 1).differentiable
        one_ne_zero X).hasGradientAt.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hcurve
    change HasDerivAt (reducedPotential n κ S ∘ fun s : ℝ ↦ X + s • v)
      ⟪∇ (reducedPotential n κ S) X, v⟫ (0 : ℝ)
    convert hcomp using 1
    simp
  have hv : ⟪∇ (reducedPotential n κ S) X, v⟫ = ‖gSum‖ ^ 2 := by
    rw [PiLp.inner_apply]
    dsimp only [v]
    rw [← sum_inner, real_inner_comm, real_inner_self_eq_norm_sq]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hv ▸ hd_grad.unique (hψ_const ▸ hasDerivAt_const 0 _)))

end ReducedPotential

/-! ### 2. Fiber-weighted reduced vector field and diagonal coordinate scaling -/

section ReducedWeightedField

/-- The fiber-weighted vector field of the reduced model. -/
noncomputable def reducedWeightedField (n : ℕ) (κ : ℝ) {d N : ℕ}
    (S : Finset (Fin (n + 1) → Fin N)) (X : Config d N) : Config d N :=
  WithLp.toLp 2 fun i : Fin N ↦ (κ / (2 * ((simplicialFiber S i).card : ℝ))) •
    ∑ j ∈ simplicialFiber S i, ∇ (fun y : EuclideanSpace ℝ (Fin d) ↦
      Affine.simplexVol (Fin.snoc (fun a ↦ X (j a)) y) ^ 2) (X i)

/-- Definitional unfolding of `reducedWeightedField`. -/
theorem reducedWeightedField_def (n : ℕ) (κ : ℝ) {d N : ℕ}
    (S : Finset (Fin (n + 1) → Fin N)) (X : Config d N) :
    reducedWeightedField n κ S X = WithLp.toLp 2 fun i : Fin N ↦
      (κ / (2 * ((simplicialFiber S i).card : ℝ))) • ∑ j ∈ simplicialFiber S i,
        ∇ (fun y : EuclideanSpace ℝ (Fin d) ↦
          Affine.simplexVol (Fin.snoc (fun a ↦ X (j a)) y) ^ 2) (X i) :=
  rfl

/-- Componentwise evaluation of `reducedWeightedField`. -/
@[simp]
theorem reducedWeightedField_apply (n : ℕ) (κ : ℝ) {d N : ℕ}
    (S : Finset (Fin (n + 1) → Fin N)) (X : Config d N) (i : Fin N) :
    reducedWeightedField n κ S X i =
      (κ / (2 * ((simplicialFiber S i).card : ℝ))) • ∑ j ∈ simplicialFiber S i,
        ∇ (fun y : EuclideanSpace ℝ (Fin d) ↦
          Affine.simplexVol (Fin.snoc (fun a ↦ X (j a)) y) ^ 2) (X i) :=
  rfl

/-- Relation between `reducedWeightedField n κ S X i` and `∇ (reducedPotential n κ S) X i`. -/
theorem reducedWeightedField_apply_eq_gradient_div {n : ℕ} {κ : ℝ} {d N : ℕ}
    {S : Finset (Fin (n + 1) → Fin N)} (hS : IsPermSymmetricSimplices S)
    (hSne : S.Nonempty) {i : Fin N} (hfi : (simplicialFiber S i).Nonempty) (X : Config d N) :
    reducedWeightedField n κ S X i =
      ((S.card : ℝ) / ((simplicialFiber S i).card : ℝ)) • ∇ (reducedPotential n κ S) X i := by
  rw [reducedWeightedField_apply, gradient_reducedPotential_apply κ hS X i, smul_smul]
  congr 1
  have hS_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hSne.card_pos.ne'
  have hfi_ne : ((simplicialFiber S i).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hfi.card_pos.ne'
  field_simp

/-- When `S = Finset.univ` and `0 < N`, `reducedWeightedField n κ Finset.univ X` equals
`∇ (simplexPotential n κ) X`. -/
theorem reducedWeightedField_univ_eq_gradient (n : ℕ) (κ : ℝ) {d N : ℕ} (hN : 0 < N)
    (X : Config d N) : reducedWeightedField n κ Finset.univ X = ∇ (simplexPotential n κ) X := by
  refine PiLp.ext fun i ↦ ?_
  rw [reducedWeightedField_apply_eq_gradient_div (fun _ _ _ ↦ Finset.mem_univ _)
    ⟨fun _ ↦ ⟨0, hN⟩, Finset.mem_univ _⟩ ⟨fun _ ↦ ⟨0, hN⟩, by simp⟩ X]
  have hgrad_univ :
      ∇ (reducedPotential n κ (Finset.univ : Finset (Fin (n + 1) → Fin N))) X =
        (N : ℝ)⁻¹ • ∇ (simplexPotential n κ) X := by
    have hfun :
        reducedPotential n κ (Finset.univ : Finset (Fin (n + 1) → Fin N)) (d := d) =
          fun Y ↦ (N : ℝ)⁻¹ * simplexPotential n κ Y :=
      funext (reducedPotential_univ_eq_div_card n κ hN)
    have hdiff := (contDiff_simplexPotential n κ 1).differentiable one_ne_zero X
    have hderiv := hdiff.hasGradientAt.hasFDerivAt.const_mul (N : ℝ)⁻¹
    rw [hfun]
    refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
    simpa only [map_smul] using hderiv
  rw [hgrad_univ, PiLp.smul_apply, smul_smul, card_simplicialFiber_univ,
    show ((Finset.univ : Finset (Fin (n + 1) → Fin N)).card : ℝ) = (N : ℝ) ^ (n + 1) by
      simp [Finset.card_univ, Fintype.card_fin], pow_succ']
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  push_cast
  rw [mul_div_cancel_right₀ _ (pow_ne_zero n hNr), mul_inv_cancel₀ hNr, one_smul]

/-- The fiber-weighted force sum `∑ i, |S_i| • reducedWeightedField n κ S X i` vanishes. -/
theorem sum_smul_reducedWeightedField_eq_zero {n : ℕ} (κ : ℝ) {d N : ℕ}
    {S : Finset (Fin (n + 1) → Fin N)} (hS : IsPermSymmetricSimplices S) (X : Config d N) :
    ∑ i : Fin N, ((simplicialFiber S i).card : ℝ) • reducedWeightedField n κ S X i = 0 := by
  by_cases hSne : S.Nonempty
  · have hterm : ∀ i : Fin N, ((simplicialFiber S i).card : ℝ) • reducedWeightedField n κ S X i =
        (S.card : ℝ) • ∇ (reducedPotential n κ S) X i := fun i ↦ by
      by_cases hfi : (simplicialFiber S i).Nonempty
      · rw [reducedWeightedField_apply_eq_gradient_div hS hSne hfi X, smul_smul,
          mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hfi.card_pos.ne')]
      · rw [Finset.not_nonempty_iff_eq_empty] at hfi
        rw [gradient_reducedPotential_apply κ hS X i, hfi]
        simp
    simp_rw [hterm, ← Finset.smul_sum, sum_gradient_reducedPotential_eq_zero, smul_zero]
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    subst hSne
    simp [show ∀ i : Fin N, simplicialFiber (∅ : Finset (Fin (n + 1) → Fin N)) i = ∅ from
      fun i ↦ by ext j; simp]

/-- Linear automorphism scaling each particle `i` by `Real.sqrt ((simplicialFiber S i).card)`. -/
noncomputable def reducedWeightEquiv {n d N : ℕ} (S : Finset (Fin (n + 1) → Fin N))
    (hcov : ∀ i : Fin N, (simplicialFiber S i).Nonempty) : Config d N ≃L[ℝ] Config d N :=
  let w : Fin N → ℝ := fun i ↦ Real.sqrt ((simplicialFiber S i).card : ℝ)
  have hw_pos : ∀ i : Fin N, 0 < w i :=
    fun i ↦ Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hcov i).card_pos)
  { toFun := fun X ↦ WithLp.toLp 2 fun i : Fin N ↦ w i • X i
    invFun := fun Y ↦ WithLp.toLp 2 fun i : Fin N ↦ (w i)⁻¹ • Y i
    map_add' := fun _ _ ↦ PiLp.ext fun i ↦ by simp [smul_add]
    map_smul' := fun c X ↦ PiLp.ext fun i ↦ by
      simp only [RingHom.id_apply, PiLp.smul_apply]
      exact smul_comm (w i) c (X i)
    left_inv := fun X ↦ PiLp.ext fun i ↦ by simp [(hw_pos i).ne']
    right_inv := fun Y ↦ PiLp.ext fun i ↦ by simp [(hw_pos i).ne']
    continuous_toFun := (PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))).symm.continuous.comp <| continuous_pi fun i ↦
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i).continuous).const_smul
        (w i)
    continuous_invFun := (PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))).symm.continuous.comp <| continuous_pi fun i ↦
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i).continuous).const_smul
        (w i)⁻¹ }

/-- Componentwise evaluation of `reducedWeightEquiv`. -/
@[simp]
theorem reducedWeightEquiv_apply {n d N : ℕ} (S : Finset (Fin (n + 1) → Fin N))
    (hcov : ∀ i : Fin N, (simplicialFiber S i).Nonempty) (X : Config d N) (i : Fin N) :
    reducedWeightEquiv S hcov X i = Real.sqrt ((simplicialFiber S i).card : ℝ) • X i :=
  rfl

/-- Componentwise evaluation of `(reducedWeightEquiv S hcov).symm`. -/
@[simp]
theorem reducedWeightEquiv_symm_apply {n d N : ℕ} (S : Finset (Fin (n + 1) → Fin N))
    (hcov : ∀ i : Fin N, (simplicialFiber S i).Nonempty) (Y : Config d N) (i : Fin N) :
    (reducedWeightEquiv S hcov).symm Y i = (Real.sqrt ((simplicialFiber S i).card : ℝ))⁻¹ • Y i :=
  rfl

/-- Squared norm under `reducedWeightEquiv S hcov`. -/
theorem reducedWeightEquiv_norm_sq {n d N : ℕ} (S : Finset (Fin (n + 1) → Fin N))
    (hcov : ∀ i : Fin N, (simplicialFiber S i).Nonempty) (X : Config d N) :
    ‖reducedWeightEquiv S hcov X‖ ^ 2 =
      ∑ i : Fin N, ((simplicialFiber S i).card : ℝ) * ‖X i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [reducedWeightEquiv_apply, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]

/-- Potential on weighted coordinates whose gradient flow matches the fiber-weighted flow. -/
noncomputable def scaledReducedPotential (n : ℕ) (κ : ℝ) {d N : ℕ}
    (S : Finset (Fin (n + 1) → Fin N)) (hcov : ∀ i : Fin N, (simplicialFiber S i).Nonempty)
    (Y : Config d N) : ℝ :=
  (S.card : ℝ) * reducedPotential n κ S ((reducedWeightEquiv S hcov).symm Y)

/-- Definitional unfolding of `scaledReducedPotential`. -/
theorem scaledReducedPotential_def (n : ℕ) (κ : ℝ) {d N : ℕ}
    (S : Finset (Fin (n + 1) → Fin N)) (hcov : ∀ i : Fin N, (simplicialFiber S i).Nonempty)
    (Y : Config d N) :
    scaledReducedPotential n κ S hcov Y =
      (S.card : ℝ) * reducedPotential n κ S ((reducedWeightEquiv S hcov).symm Y) :=
  rfl

/-- For nonnegative coupling `0 ≤ κ`, `scaledReducedPotential` is nonnegative. -/
theorem scaledReducedPotential_nonneg (n : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) {d N : ℕ}
    (S : Finset (Fin (n + 1) → Fin N)) (hcov : ∀ i : Fin N, (simplicialFiber S i).Nonempty)
    (Y : Config d N) : 0 ≤ scaledReducedPotential n κ S hcov Y :=
  mul_nonneg (Nat.cast_nonneg _) (reducedPotential_nonneg n hκ S _)

/-- `scaledReducedPotential n κ S hcov` is `C^m` on `Config d N` for every `m : WithTop ℕ∞`. -/
theorem contDiff_scaledReducedPotential (n : ℕ) (κ : ℝ) {d N : ℕ}
    (S : Finset (Fin (n + 1) → Fin N)) (hcov : ∀ i : Fin N, (simplicialFiber S i).Nonempty)
    (m : WithTop ℕ∞) : ContDiff ℝ m (scaledReducedPotential n κ S hcov (d := d)) := by
  change ContDiff ℝ m fun Y : Config d N ↦
    (S.card : ℝ) • reducedPotential n κ S ((reducedWeightEquiv S hcov).symm Y)
  exact ContDiff.const_smul _
    ((contDiff_reducedPotential n κ S m).comp (reducedWeightEquiv S hcov).symm.contDiff)

/-- Under permutation symmetry and full fiber coverage, `reducedWeightEquiv S hcov` intertwines
`reducedWeightedField n κ S` with `∇ (scaledReducedPotential n κ S hcov)`. -/
theorem hasGradientAt_scaledReducedPotential {n : ℕ} (κ : ℝ) {d N : ℕ}
    {S : Finset (Fin (n + 1) → Fin N)} (hS : IsPermSymmetricSimplices S)
    (hcov : ∀ i : Fin N, (simplicialFiber S i).Nonempty) (X : Config d N) :
    HasGradientAt (scaledReducedPotential n κ S hcov)
      (reducedWeightEquiv S hcov (reducedWeightedField n κ S X))
      (reducedWeightEquiv S hcov X) := by
  let W : Config d N ≃L[ℝ] Config d N := reducedWeightEquiv S hcov
  have hfderiv_pot : HasFDerivAt (reducedPotential n κ S)
      (InnerProductSpace.toDual ℝ (Config d N) (∇ (reducedPotential n κ S) X)) (W.symm (W X)) := by
    simpa [W] using
      ((contDiff_reducedPotential n κ S 1).differentiable one_ne_zero X).hasGradientAt.hasFDerivAt
  have hsc : HasFDerivAt (scaledReducedPotential n κ S hcov)
      ((S.card : ℝ) •
        (InnerProductSpace.toDual ℝ (Config d N) (∇ (reducedPotential n κ S) X)).comp
          (W.symm : Config d N →L[ℝ] Config d N))
      (W X) :=
    (hfderiv_pot.comp (W X) W.symm.hasFDerivAt).const_mul (S.card : ℝ)
  refine hasGradientAt_iff_hasFDerivAt.mpr ?_
  convert hsc using 1
  ext v
  rw [InnerProductSpace.toDual_apply_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
    PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum]
  by_cases hN : N = 0
  · subst hN; simp
  have hSne := nonempty_of_simplicialFiber_nonempty (hcov ⟨0, Nat.pos_of_ne_zero hN⟩)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfi := hcov i
  have hw_pos : 0 < Real.sqrt ((simplicialFiber S i).card : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr hfi.card_pos)
  have hfi_ne : ((simplicialFiber S i).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hfi.card_pos.ne'
  rw [reducedWeightEquiv_apply, reducedWeightedField_apply_eq_gradient_div hS hSne hfi X,
    real_inner_smul_left, real_inner_smul_left,
    show ⟪∇ (reducedPotential n κ S) X i, ((W.symm : Config d N →L[ℝ] Config d N) v) i⟫ =
      (Real.sqrt ((simplicialFiber S i).card : ℝ))⁻¹ * ⟪∇ (reducedPotential n κ S) X i, v i⟫ from
    by rw [← real_inner_smul_right]; rfl, ← mul_assoc, ← mul_assoc]
  congr 1
  field_simp [hw_pos.ne', hfi_ne]
  exact Real.sq_sqrt (Nat.cast_nonneg _)

/-- Gradient identity `∇ (scaledReducedPotential n κ S hcov) (W X) = W (reducedWeightedField ...)`.
-/
theorem gradient_scaledReducedPotential {n : ℕ} (κ : ℝ) {d N : ℕ}
    {S : Finset (Fin (n + 1) → Fin N)} (hS : IsPermSymmetricSimplices S)
    (hcov : ∀ i : Fin N, (simplicialFiber S i).Nonempty) (X : Config d N) :
    ∇ (scaledReducedPotential n κ S hcov) (reducedWeightEquiv S hcov X) =
      reducedWeightEquiv S hcov (reducedWeightedField n κ S X) :=
  (hasGradientAt_scaledReducedPotential κ hS hcov X).gradient

/-- Euler's homogeneous function identity for `scaledReducedPotential n κ S hcov`. -/
theorem inner_gradient_scaledReducedPotential_self (n : ℕ) (κ : ℝ) {d N : ℕ}
    (S : Finset (Fin (n + 1) → Fin N)) (hcov : ∀ i : Fin N, (simplicialFiber S i).Nonempty)
    (Y : Config d N) :
    ⟪Y, ∇ (scaledReducedPotential n κ S hcov) Y⟫ =
      (2 * n : ℝ) * scaledReducedPotential n κ S hcov Y := by
  simpa [Nat.cast_mul, Nat.cast_ofNat] using inner_gradient_self_of_smul
    (contDiff_scaledReducedPotential n κ S hcov 1) (m := 2 * n)
    (fun c Z ↦ by
      rw [scaledReducedPotential_def, (reducedWeightEquiv S hcov (d := d)).symm.map_smul,
        reducedPotential_smul, scaledReducedPotential_def]
      ring)
    Y

end ReducedWeightedField

end Papers.arxiv_2211_13001
