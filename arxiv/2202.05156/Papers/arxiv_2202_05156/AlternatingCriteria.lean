module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Aebi, Grant Cairns, "A simple sum
   for simplices", arXiv:2202.05156 (v1), https://arxiv.org/abs/2202.05156. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.RingTheory.Finiteness.Defs

import PaperLib.LinearAlgebra.Alternating.Basis
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign

/-!
# Multilinear and Alternating Map Criteria

Formalization of Section 2 ("Multilinear algebra") of Christian Aebi and Grant Cairns,
"A simple sum for simplices" (`arXiv:2202.05156v1`).

## Main declarations

* `Papers.arxiv_2202_05156.IsCyclicEquivariant`: condition (a), cyclic shift equivariance
  $f(A_1, \dots, A_{k-1}, A_0) = (-1)^{k-1} f(A_0, \dots, A_{k-1})$.
* `Papers.arxiv_2202_05156.IsSwapZeroOneNeg`: condition (b), sign reversal under swapping the
  first two coordinates $f(A_1, A_0, A_2, \dots, A_{k-1}) = -f(A_0, A_1, A_2, \dots, A_{k-1})$.
* `Papers.arxiv_2202_05156.VanishesOfEqZeroOne`: condition (b'), vanishing when the first two
  coordinates coincide $f(A_0, A_0, A_2, \dots, A_{k-1}) = 0$.
* `Papers.arxiv_2202_05156.isSwapZeroOneNeg_of_vanishesOfEqZeroOne`: equivalence of (b') and (b)
  for multilinear maps.
* `Papers.arxiv_2202_05156.subgroupClosure_finRotate_swap_eq_top`: generation of $S_k$ by the
  $k$-cycle `(0, 1, ..., k-1)` and the transposition `(0, 1)` for $k \ge 2$.
* `Papers.arxiv_2202_05156.toAlternatingMapOfCyclic`: bundling a multilinear map satisfying (a)
  and (b') into a Mathlib `AlternatingMap`.
* `Papers.arxiv_2202_05156.eq_zero_of_cyclic_and_eqZeroOne_of_finrank_lt`: vanishing of any
  multilinear map satisfying (a) and (b') when $k > \dim_R V$.

## Source correspondence

* Section 2, conditions (a), (b), (b') (`higherdims.tex:192-203`).
* Section 2, vanishing for $k > \dim V$ (`higherdims.tex:205-206`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_05156

section Predicates

variable {R V W : Type*} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- Condition (a) of Section 2: a map `f : (Fin k → V) →ₘₗ[R] W` transforms by `(-1) ^ (k - 1)`
under the cyclic shift `(A_0, A_1, ..., A_{k-1}) ↦ (A_1, ..., A_{k-1}, A_0)`. -/
def IsCyclicEquivariant {k : ℕ} (f : (Fin k → V) →ₘₗ[R] W) : Prop :=
  ∀ v : Fin k → V, f (v ∘ finRotate k) = (-1 : R) ^ (k - 1) • f v

theorem isCyclicEquivariant_def {k : ℕ} (f : (Fin k → V) →ₘₗ[R] W) :
    IsCyclicEquivariant f = (∀ v : Fin k → V, f (v ∘ finRotate k) = (-1 : R) ^ (k - 1) • f v) := by
  rfl

@[simp]
theorem isCyclicEquivariant_iff {k : ℕ} (f : (Fin k → V) →ₘₗ[R] W) :
    IsCyclicEquivariant f ↔ ∀ v : Fin k → V, f (v ∘ finRotate k) = (-1 : R) ^ (k - 1) • f v := by
  exact Iff.rfl

/-- Condition (b) of Section 2: a map `f : (Fin k → V) →ₘₗ[R] W` changes sign when the first two
coordinates are transposed. -/
def IsSwapZeroOneNeg {k : ℕ} [NeZero k] (f : (Fin k → V) →ₘₗ[R] W) : Prop :=
  ∀ v : Fin k → V, f (v ∘ Equiv.swap (0 : Fin k) 1) = -f v

theorem isSwapZeroOneNeg_def {k : ℕ} [NeZero k] (f : (Fin k → V) →ₘₗ[R] W) :
    IsSwapZeroOneNeg f = (∀ v : Fin k → V, f (v ∘ Equiv.swap (0 : Fin k) 1) = -f v) := by
  rfl

@[simp]
theorem isSwapZeroOneNeg_iff {k : ℕ} [NeZero k] (f : (Fin k → V) →ₘₗ[R] W) :
    IsSwapZeroOneNeg f ↔ ∀ v : Fin k → V, f (v ∘ Equiv.swap (0 : Fin k) 1) = -f v := by
  exact Iff.rfl

/-- Condition (b') of Section 2: a map `f : (Fin k → V) →ₘₗ[R] W` vanishes whenever its first two
arguments coincide. -/
def VanishesOfEqZeroOne {k : ℕ} [NeZero k] (f : (Fin k → V) →ₘₗ[R] W) : Prop :=
  ∀ v : Fin k → V, v 0 = v 1 → f v = 0

theorem vanishesOfEqZeroOne_def {k : ℕ} [NeZero k] (f : (Fin k → V) →ₘₗ[R] W) :
    VanishesOfEqZeroOne f = (∀ v : Fin k → V, v 0 = v 1 → f v = 0) := by
  rfl

@[simp]
theorem vanishesOfEqZeroOne_iff {k : ℕ} [NeZero k] (f : (Fin k → V) →ₘₗ[R] W) :
    VanishesOfEqZeroOne f ↔ ∀ v : Fin k → V, v 0 = v 1 → f v = 0 := by
  exact Iff.rfl

/-- Section 2 (b') → (b): if a multilinear map vanishes whenever its first two coordinates are
equal, then swapping the first two coordinates negates its value. -/
theorem isSwapZeroOneNeg_of_vanishesOfEqZeroOne {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (f : (Fin k → V) →ₘₗ[R] W) (hf : VanishesOfEqZeroOne f) : IsSwapZeroOneNeg f := by
  intro v
  have h01 : (0 : Fin k) ≠ 1 := by
    intro h
    have : (0 : ℕ) = 1 % k := congrArg Fin.val h
    rw [Nat.mod_eq_of_lt hk] at this
    omega
  let w : Fin k → V := Function.update (Function.update v 1 (v 0 + v 1)) 0 (v 0 + v 1)
  have hw0 : w 0 = v 0 + v 1 := by simp [w]
  have hw1 : w 1 = v 0 + v 1 := by simp [w, h01.symm]
  have hfw : f w = 0 := hf w (hw0.trans hw1.symm)
  have hsplit0 : f w =
      f (Function.update (Function.update v 1 (v 0 + v 1)) 0 (v 0)) +
        f (Function.update (Function.update v 1 (v 0 + v 1)) 0 (v 1)) :=
    f.map_update_add (Function.update v 1 (v 0 + v 1)) 0 (v 0) (v 1)
  have hcomm0 : Function.update (Function.update v 1 (v 0 + v 1)) 0 (v 0) =
      Function.update v 1 (v 0 + v 1) := by
    ext i; by_cases hi0 : i = 0
    · subst hi0; simp [h01]
    · simp [hi0]
  have hsplit1a : f (Function.update v 1 (v 0 + v 1)) =
      f (Function.update v 1 (v 0)) + f (Function.update v 1 (v 1)) :=
    f.map_update_add v 1 (v 0) (v 1)
  have hv00 : f (Function.update v 1 (v 0)) = 0 := hf _ (by simp [h01])
  have hv1 : Function.update v 1 (v 1) = v := Function.update_eq_self 1 v
  have hcomm1 : Function.update (Function.update v 1 (v 0 + v 1)) 0 (v 1) =
      Function.update (Function.update v 0 (v 1)) 1 (v 0 + v 1) := by
    ext i
    by_cases hi0 : i = 0
    · subst hi0; simp [h01]
    · by_cases hi1 : i = 1
      · subst hi1; simp [h01.symm]
      · simp [hi0, hi1]
  have hsplit1b : f (Function.update (Function.update v 0 (v 1)) 1 (v 0 + v 1)) =
      f (Function.update (Function.update v 0 (v 1)) 1 (v 0)) +
        f (Function.update (Function.update v 0 (v 1)) 1 (v 1)) :=
    f.map_update_add (Function.update v 0 (v 1)) 1 (v 0) (v 1)
  have hv11 : f (Function.update (Function.update v 0 (v 1)) 1 (v 1)) = 0 :=
    hf _ (by simp [h01])
  have hvswap : Function.update (Function.update v 0 (v 1)) 1 (v 0) =
      v ∘ Equiv.swap (0 : Fin k) 1 := by
    ext i
    by_cases hi0 : i = 0
    · subst hi0; simp [h01]
    · by_cases hi1 : i = 1
      · subst hi1; simp
      · simp [hi0, hi1, Equiv.swap_apply_of_ne_of_ne hi0 hi1]
  have hadd : f (Function.update v 1 (v 1)) +
      f (Function.update (Function.update v 0 (v 1)) 1 (v 0)) = 0 := by
    have hcalc : f w = f (Function.update v 1 (v 1)) +
        f (Function.update (Function.update v 0 (v 1)) 1 (v 0)) := by
      rw [hsplit0, hcomm0, hsplit1a, hv00, zero_add, hcomm1, hsplit1b, hv11, add_zero]
    exact hcalc.symm.trans hfw
  rw [hv1, hvswap] at hadd
  exact eq_neg_of_add_eq_zero_right hadd

/-- Section 2 (b) → (b'): if a multilinear map over a torsion-free codomain negates under
swapping its first two coordinates, then it vanishes whenever the first two coordinates coincide. -/
theorem vanishesOfEqZeroOne_of_isSwapZeroOneNeg {k : ℕ} [NeZero k] [IsAddTorsionFree W]
    (f : (Fin k → V) →ₘₗ[R] W) (hf : IsSwapZeroOneNeg f) : VanishesOfEqZeroOne f := by
  intro v hv01
  have hswap : v ∘ Equiv.swap (0 : Fin k) 1 = v := by
    ext i
    by_cases hi0 : i = 0
    · subst hi0; simp [hv01]
    · by_cases hi1 : i = 1
      · subst hi1; simp [hv01]
      · simp [Equiv.swap_apply_of_ne_of_ne hi0 hi1]
  have hneg := hf v
  rw [hswap] at hneg
  have htwo : (2 : ℕ) • f v = 0 := by
    rw [two_nsmul]
    exact add_eq_zero_iff_eq_neg.mpr hneg
  exact (nsmul_eq_zero_iff.mp htwo).resolve_right (by decide)

/-- Section 2 (b) ↔ (b'): for `k ≥ 2` and torsion-free `W`, sign-reversal under swapping the
first two arguments is equivalent to vanishing when the first two arguments coincide. -/
theorem isSwapZeroOneNeg_iff_vanishesOfEqZeroOne {k : ℕ} [NeZero k] [IsAddTorsionFree W]
    (hk : 2 ≤ k) (f : (Fin k → V) →ₘₗ[R] W) :
    IsSwapZeroOneNeg f ↔ VanishesOfEqZeroOne f :=
  ⟨vanishesOfEqZeroOne_of_isSwapZeroOneNeg f, isSwapZeroOneNeg_of_vanishesOfEqZeroOne hk f⟩

end Predicates

section SymmetricGroupGenerators

private theorem finRotate_pow_apply {k : ℕ} (hk : 2 ≤ k) (r : ℕ) (x : Fin k) :
    (finRotate k ^ r) x = ⟨(x.val + r) % k, Nat.mod_lt _ (by omega)⟩ := by
  induction r generalizing x with
  | zero =>
    simp [Nat.mod_eq_of_lt x.isLt]
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    have : NeZero k := ⟨by omega⟩
    rw [finRotate_apply]
    ext
    simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hk, Nat.mod_add_mod, Nat.add_assoc]

private theorem conj_finRotate_pow_swap_zero_one {k : ℕ} (hk : 2 ≤ k) (r : ℕ) (hr : r + 1 < k) :
    have : NeZero k := ⟨by omega⟩
    finRotate k ^ r * Equiv.swap (0 : Fin k) 1 * (finRotate k ^ r)⁻¹ =
      Equiv.swap ⟨r, by omega⟩ ⟨r + 1, hr⟩ := by
  have : NeZero k := ⟨by omega⟩
  ext x
  simp only [Equiv.Perm.mul_apply]
  have h0 : (finRotate k ^ r) 0 = ⟨r, by omega⟩ := by
    rw [finRotate_pow_apply hk]; ext; simp [Nat.mod_eq_of_lt (by omega : r < k)]
  have h1 : (finRotate k ^ r) 1 = ⟨r + 1, hr⟩ := by
    rw [finRotate_pow_apply hk]; ext
    simp [Nat.mod_eq_of_lt hk, Nat.add_comm, Nat.mod_eq_of_lt hr]
  rw [← h0, ← h1]
  by_cases hx0 : x = (finRotate k ^ r) 0
  · subst hx0; simp
  · by_cases hx1 : x = (finRotate k ^ r) 1
    · subst hx1; simp
    · have hy0 : (finRotate k ^ r)⁻¹ x ≠ 0 := fun h ↦ hx0 (by simp [← h])
      have hy1 : (finRotate k ^ r)⁻¹ x ≠ 1 := fun h ↦ hx1 (by simp [← h])
      have hinv : (finRotate k ^ r) ((finRotate k ^ r)⁻¹ x) = x := by simp
      rw [Equiv.swap_apply_of_ne_of_ne hy0 hy1, hinv, Equiv.swap_apply_of_ne_of_ne hx0 hx1]

/-- Section 2 (Conrad, Theorem 2.5): for $k \ge 2$, the symmetric group $S_k$ on `Fin k` is
generated by the $k$-cycle `finRotate k` and the transposition `Equiv.swap 0 1`. -/
theorem subgroupClosure_finRotate_swap_eq_top {k : ℕ} (hk : 2 ≤ k) :
    have : NeZero k := ⟨by omega⟩
    Subgroup.closure ({finRotate k, Equiv.swap (0 : Fin k) 1} : Set (Equiv.Perm (Fin k))) = ⊤ := by
  have : NeZero k := ⟨by omega⟩
  set H := Subgroup.closure ({finRotate k, Equiv.swap (0 : Fin k) 1} : Set (Equiv.Perm (Fin k)))
  have hc : finRotate k ∈ H := Subgroup.subset_closure (by simp)
  have hs01 : Equiv.swap (0 : Fin k) 1 ∈ H := Subgroup.subset_closure (by simp)
  have hadj : ∀ (r : ℕ) (hr : r + 1 < k), Equiv.swap ⟨r, by omega⟩ ⟨r + 1, hr⟩ ∈ H := by
    intro r hr
    rw [← conj_finRotate_pow_swap_zero_one hk r hr]
    exact H.mul_mem (H.mul_mem (H.pow_mem hc r) hs01) (H.inv_mem (H.pow_mem hc r))
  have hzero : ∀ (m : ℕ) (hm : m < k), Equiv.swap (0 : Fin k) ⟨m, hm⟩ ∈ H := by
    intro m hm
    induction m with
    | zero =>
      have h0eq : (⟨0, hm⟩ : Fin k) = 0 := rfl
      rw [h0eq, Equiv.swap_self]
      exact H.one_mem
    | succ m ih =>
      have hm' : m < k := by omega
      by_cases hm0 : m = 0
      · subst hm0
        have h1eq : (⟨1, hm⟩ : Fin k) = 1 := by
          ext; simp [Nat.mod_eq_of_lt hk]
        rwa [h1eq]
      · have hconj : Equiv.swap (0 : Fin k) ⟨m + 1, hm⟩ =
            Equiv.swap ⟨m, hm'⟩ ⟨m + 1, hm⟩ * Equiv.swap (0 : Fin k) ⟨m, hm'⟩ *
              Equiv.swap ⟨m, hm'⟩ ⟨m + 1, hm⟩ := by
          ext x
          grind [Equiv.Perm.mul_apply]
        rw [hconj]
        exact H.mul_mem (H.mul_mem (hadj m hm) (ih hm')) (hadj m hm)
  rw [eq_top_iff]
  intro σ _
  refine Equiv.Perm.swap_induction_on σ H.one_mem fun π x y hxy hπ ↦ ?_
  have hswap : Equiv.swap x y ∈ H := by
    by_cases hx0 : x = 0
    · subst hx0; exact hzero y.val y.isLt
    · by_cases hy0 : y = 0
      · subst hy0; rw [Equiv.swap_comm]; exact hzero x.val x.isLt
      · have hconj : Equiv.swap x y =
            Equiv.swap (0 : Fin k) x * Equiv.swap (0 : Fin k) y * Equiv.swap (0 : Fin k) x := by
          ext z
          grind [Equiv.Perm.mul_apply]
        rw [hconj]
        exact H.mul_mem (H.mul_mem (hzero x.val x.isLt) (hzero y.val y.isLt)) (hzero x.val x.isLt)
  exact H.mul_mem hswap hπ

end SymmetricGroupGenerators

section AlternatingConstruction

variable {R V W : Type*} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- Section 2: a multilinear map `f : (Fin k → V) →ₘₗ[R] W` satisfying conditions (a) and (b')
transforms by `Equiv.Perm.sign σ` under every permutation `σ : Equiv.Perm (Fin k)`. -/
theorem map_perm_of_cyclic_and_eqZeroOne {k : ℕ} [NeZero k] (f : (Fin k → V) →ₘₗ[R] W)
    (hcyc : IsCyclicEquivariant f) (h01 : VanishesOfEqZeroOne f)
    (σ : Equiv.Perm (Fin k)) (v : Fin k → V) :
    f (v ∘ σ) = Equiv.Perm.sign σ • f v := by
  by_cases hk : 2 ≤ k
  · have hswap01 : IsSwapZeroOneNeg f := isSwapZeroOneNeg_of_vanishesOfEqZeroOne hk f h01
    have hmem : σ ∈ Subgroup.closure
        ({finRotate k, Equiv.swap (0 : Fin k) 1} : Set (Equiv.Perm (Fin k))) := by
      rw [subgroupClosure_finRotate_swap_eq_top hk]
      trivial
    induction hmem using Subgroup.closure_induction generalizing v with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · rw [hcyc v, sign_finRotate, Units.smul_def, ← Int.cast_smul_eq_zsmul R]
        simp
      · have h0ne1 : (0 : Fin k) ≠ 1 := by
          intro h
          have : (0 : ℕ) = 1 % k := congrArg Fin.val h
          rw [Nat.mod_eq_of_lt hk] at this
          omega
        rw [hswap01 v, Equiv.Perm.sign_swap h0ne1]
        simp [Units.smul_def]
    | one =>
      simp
    | mul x y _ _ ihx ihy =>
      have hcomp : v ∘ ⇑(x * y) = (v ∘ ⇑x) ∘ ⇑y := by
        ext i; simp
      rw [hcomp, ihy (v ∘ ⇑x), ihx v, Equiv.Perm.sign_mul, mul_comm, mul_smul]
    | inv x _ ihx =>
      have h1 : f ((v ∘ ⇑x⁻¹) ∘ ⇑x) = Equiv.Perm.sign x • f (v ∘ ⇑x⁻¹) := ihx (v ∘ ⇑x⁻¹)
      have h2 : (v ∘ ⇑x⁻¹) ∘ ⇑x = v := by ext i; simp
      rw [h2] at h1
      rw [Equiv.Perm.sign_inv]
      have hinv : Equiv.Perm.sign x * Equiv.Perm.sign x = 1 := Int.units_mul_self _
      calc
        f (v ∘ ⇑x⁻¹) = (1 : ℤˣ) • f (v ∘ ⇑x⁻¹) := (one_smul _ _).symm
        _ = (Equiv.Perm.sign x * Equiv.Perm.sign x) • f (v ∘ ⇑x⁻¹) := by rw [hinv]
        _ = Equiv.Perm.sign x • (Equiv.Perm.sign x • f (v ∘ ⇑x⁻¹)) := mul_smul _ _ _
        _ = Equiv.Perm.sign x • f v := by rw [h1]
  · have hsub : Subsingleton (Fin k) := ⟨fun a b ↦ by
      ext; have ha := a.isLt; have hb := b.isLt; omega⟩
    have hσ : σ = 1 := Subsingleton.elim _ _
    subst hσ
    simp

/-- Bundle a multilinear map `f : (Fin k → V) →ₘₗ[R] W` satisfying conditions (a) and (b') of
Section 2 into a Mathlib `AlternatingMap`. -/
def toAlternatingMapOfCyclic {k : ℕ} [NeZero k] (f : (Fin k → V) →ₘₗ[R] W)
    (hcyc : IsCyclicEquivariant f) (h01 : VanishesOfEqZeroOne f) :
    V [⋀^Fin k]→ₗ[R] W where
  toMultilinearMap := f
  map_eq_zero_of_eq' v i j hv hij := by
    by_cases hk : 2 ≤ k
    · have h0ne1 : (0 : Fin k) ≠ 1 := by
        intro h
        have : (0 : ℕ) = 1 % k := congrArg Fin.val h
        rw [Nat.mod_eq_of_lt hk] at this
        omega
      have hvanish_perm : ∀ τ : Equiv.Perm (Fin k), (v ∘ ⇑τ) 0 = (v ∘ ⇑τ) 1 → f v = 0 := by
        intro τ hτ01
        have hfτ : f (v ∘ ⇑τ) = 0 := h01 (v ∘ ⇑τ) hτ01
        rw [map_perm_of_cyclic_and_eqZeroOne f hcyc h01 τ v] at hfτ
        have hunit : (Equiv.Perm.sign τ)⁻¹ • (Equiv.Perm.sign τ • f v) =
            (Equiv.Perm.sign τ)⁻¹ • (0 : W) :=
          congrArg ((Equiv.Perm.sign τ)⁻¹ • ·) hfτ
        rw [← mul_smul, inv_mul_cancel, one_smul, smul_zero] at hunit
        exact hunit
      by_cases hi0 : i = 0
      · subst hi0
        by_cases hj1 : j = 1
        · subst hj1; exact h01 v hv
        · refine hvanish_perm (Equiv.swap 1 j) ?_
          simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h0ne1 hij,
            Equiv.swap_apply_left, hv]
      · by_cases hj0 : j = 0
        · subst hj0
          by_cases hi1 : i = 1
          · subst hi1; exact h01 v hv.symm
          · refine hvanish_perm (Equiv.swap 1 i) ?_
            simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h0ne1 hij.symm,
              Equiv.swap_apply_left, hv]
        · by_cases hi1 : i = 1
          · subst hi1
            refine hvanish_perm (Equiv.swap 0 j) ?_
            simp only [Function.comp_apply, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne h0ne1.symm hij, hv]
          · refine hvanish_perm (Equiv.swap 0 i * Equiv.swap 1 j) ?_
            simp only [Function.comp_apply, Equiv.Perm.mul_apply,
              Equiv.swap_apply_of_ne_of_ne h0ne1 (Ne.symm hj0), Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne hj0 hij.symm, hv]
    · have hsub : Subsingleton (Fin k) := ⟨fun a b ↦ by
        ext; have ha := a.isLt; have hb := b.isLt; omega⟩
      exact absurd (Subsingleton.elim i j) hij

@[simp]
theorem toAlternatingMapOfCyclic_apply {k : ℕ} [NeZero k] (f : (Fin k → V) →ₘₗ[R] W)
    (hcyc : IsCyclicEquivariant f) (h01 : VanishesOfEqZeroOne f) (v : Fin k → V) :
    toAlternatingMapOfCyclic f hcyc h01 v = f v := by
  rfl

/-- Section 2 (basis + pigeonhole proof): if `V` has a finite basis `b : Module.Basis ι R' V` over a
commutative ring `R'` with `Fintype.card ι < k`, then every multilinear map
`f : (Fin k → V) →ₘₗ[R'] W` satisfying conditions (a) and (b') vanishes identically. -/
theorem eq_zero_of_cyclic_and_eqZeroOne_of_card_basis_lt {R' : Type*} [CommRing R']
    [Module R' V] [Module R' W] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι R' V) {k : ℕ} [NeZero k] (hk : Fintype.card ι < k)
    (f : (Fin k → V) →ₘₗ[R'] W) (hcyc : IsCyclicEquivariant f)
    (h01 : VanishesOfEqZeroOne f) (v : Fin k → V) :
    f v = 0 := by
  have h0 : toAlternatingMapOfCyclic f hcyc h01 = 0 := by
    apply b.ext_alternating
    intro u hu
    exfalso
    have hcard := Fintype.card_le_of_injective u hu
    simp only [Fintype.card_fin] at hcard
    omega
  exact DFunLike.congr_fun h0 v

/-- Section 2: if `V` is a finite free module over a nontrivial commutative ring `R'` with
`Module.finrank R' V < k`, then every multilinear map `f : (Fin k → V) →ₘₗ[R'] W` satisfying
conditions (a) and (b') vanishes identically. -/
theorem eq_zero_of_cyclic_and_eqZeroOne_of_finrank_lt {R' : Type*} [CommRing R'] [Nontrivial R']
    [Module R' V] [Module.Free R' V] [Module.Finite R' V] [Module R' W]
    {k : ℕ} [NeZero k] (hk : Module.finrank R' V < k)
    (f : (Fin k → V) →ₘₗ[R'] W) (hcyc : IsCyclicEquivariant f)
    (h01 : VanishesOfEqZeroOne f) (v : Fin k → V) :
    f v = 0 := by
  have h0 : toAlternatingMapOfCyclic f hcyc h01 = 0 :=
    AlternatingMap.eq_zero_of_finrank_lt hk (toAlternatingMapOfCyclic f hcyc h01)
  exact DFunLike.congr_fun h0 v

end AlternatingConstruction

end Papers.arxiv_2202_05156

end
