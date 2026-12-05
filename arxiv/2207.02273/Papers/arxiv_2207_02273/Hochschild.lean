module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apurba Das, "A cohomological study of
   modified Rota-Baxter algebras", arXiv:2207.02273, https://arxiv.org/abs/2207.02273. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_02273.Bimodules
public import Mathlib.Algebra.Field.Rat
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Hochschild Cochains and the Comparison Morphism $\Psi^\bullet$

This module formalizes the Hochschild cochain complexes $\{C^\bullet(A, M),
\delta_{\mathrm{Hoch}}\}$ and $\{C^\bullet(A_R, \widetilde{M}),
\widetilde{\delta}_{\mathrm{Hoch}}\}$, proves $\delta_{\mathrm{Hoch}}^2 = 0$ and
$\widetilde{\delta}_{\mathrm{Hoch}}^2 = 0$ over an arbitrary commutative ring $k$, and
defines the cochain comparison maps $\Psi^\bullet : C^\bullet(A, M) \to C^\bullet(A_R,
\widetilde{M})$ (whose cochain-map proof and preprint-formula counterexample appear in
`Cohomology.lean`).

## Main declarations

- `Papers.arxiv_2207_02273.HochschildCochain`, `hochschildTensorEquiv`,
  `hochschildCochainZeroEquiv`, `hochschildCochainOneEquiv`, `hochschildCochainTwoEquiv`:
  $k$-multilinear cochain spaces $C^n(A, M) \simeq_k \mathrm{Hom}_k(A^{\otimes n}, M)$.
- `Papers.arxiv_2207_02273.hochschildDiff`, `hochschildDiff_comp_self`, `hochschildCocycles`,
  `hochschildCoboundaries`, `HochschildCohomology`: Hochschild coboundary operator and cohomology.
- `Papers.arxiv_2207_02273.InducedHochschildCochain`, `inducedCochainEquiv`,
  `inducedHochschildDiff`, `inducedHochschildDiff_comp_self`: induced Hochschild complex
  $\{C^\bullet(A_R, \widetilde{M}), \widetilde{\delta}_{\mathrm{Hoch}}\}$.
- `Papers.arxiv_2207_02273.psiMap`, `psiMap_apply`, `psiMap_zero_apply`,
  `psiMap_one_apply`, `psiMap_two_apply`: the comparison maps $\Psi^n$ and their explicit
  low-degree evaluations ($n = 0, 1, 2$).

## Source correspondence

- `main.tex` (`arXiv:2207.02273v1`):
  - Section 3, lines 569–586: `HochschildCochain`, `hochschildDiff`, `hochschildDiff_comp_self`,
    `HochschildCohomology`, `inducedHochschildDiff`, `inducedHochschildDiff_comp_self`.
  - Proposition (lines 590–599, map definition): `psiMap`, `psiMap_apply`, `psiMap_zero_apply`,
    `psiMap_one_apply`, `psiMap_two_apply` (with the cochain-map proof
    `inducedHochschildDiff_psiMap` and counterexample `psiMapLit_not_cochainMap_rat` formalized in
    `Cohomology.lean`; see `README.md#formalization-notes` for the even-cardinality discrepancy).
-/

@[expose] public section

namespace Papers.arxiv_2207_02273

section HochschildComplex

variable (k A M : Type*) [CommRing k] [NonUnitalRing A] [Module k A]
  [AddCommGroup M] [Module k M]

/-- The $n$-th Hochschild cochain module $C^n(A, M) = \mathrm{Hom}_k(A^{\otimes n}, M)$, modeled
canonically by $k$-multilinear maps $((\mathrm{Fin}\,n) \to A) \to_{\mathrm{ml}[k]} M$. -/
abbrev HochschildCochain (n : ℕ) : Type _ := (Fin n → A) →ₘₗ[k] M

/-- Canonical $k$-linear isomorphism identifying $n$-multilinear maps with $k$-linear maps out of
the $n$-fold tensor power $\bigotimes_{i : \mathrm{Fin}\,n} A$. -/
noncomputable def hochschildTensorEquiv (n : ℕ) :
    HochschildCochain k A M n ≃ₗ[k] (PiTensorProduct k fun _ : Fin n ↦ A) →ₗ[k] M :=
  PiTensorProduct.lift

/-- Canonical $k$-linear isomorphism $C^0(A, M) \simeq_k M$. -/
def hochschildCochainZeroEquiv : HochschildCochain k A M 0 ≃ₗ[k] M where
  toFun f := f 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u := MultilinearMap.constOfIsEmpty (RingHom.id k) _ u
  left_inv f := MultilinearMap.ext fun _ ↦
    MultilinearMap.congr_arg f (Subsingleton.elim _ _)
  right_inv _ := rfl

@[simp, grind =]
lemma hochschildCochainZeroEquiv_apply (f : HochschildCochain k A M 0) :
    hochschildCochainZeroEquiv k A M f = f 0 := rfl

@[simp, grind =]
lemma hochschildCochainZeroEquiv_symm_apply (u : M) (v : Fin 0 → A) :
    (hochschildCochainZeroEquiv k A M).symm u v = u := rfl

/-- Canonical $k$-linear isomorphism $C^1(A, M) \simeq_k (A \to_k M)$. -/
def hochschildCochainOneEquiv : HochschildCochain k A M 1 ≃ₗ[k] (A →ₗ[k] M) where
  toFun f :=
    { toFun := fun a ↦ f (fun _ ↦ a)
      map_add' := fun a₁ a₂ ↦ by
        have h1 : (fun _ : Fin 1 ↦ a₁ + a₂) = Function.update (fun _ ↦ a₁) 0 (a₁ + a₂) := by
          ext i; fin_cases i; rfl
        have h2 : (fun _ : Fin 1 ↦ a₁) = Function.update (fun _ ↦ a₁) 0 a₁ := by
          ext i; fin_cases i; rfl
        have h3 : (fun _ : Fin 1 ↦ a₂) = Function.update (fun _ ↦ a₁) 0 a₂ := by
          ext i; fin_cases i; rfl
        rw [h1, f.map_update_add, ← h2, ← h3]
      map_smul' := fun c a ↦ by
        have h1 : (fun _ : Fin 1 ↦ c • a) = Function.update (fun _ ↦ a) 0 (c • a) := by
          ext i; fin_cases i; rfl
        have h2 : (fun _ : Fin 1 ↦ a) = Function.update (fun _ ↦ a) 0 a := by
          ext i; fin_cases i; rfl
        rw [h1, f.map_update_smul, ← h2] }
  map_add' _ _ := LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ rfl
  invFun g :=
    { toFun := fun v ↦ g (v 0)
      map_update_add' := fun v i x y ↦ by fin_cases i; simp
      map_update_smul' := fun v i c x ↦ by fin_cases i; simp }
  left_inv f := MultilinearMap.ext fun v ↦
    MultilinearMap.congr_arg f (funext fun i ↦ by fin_cases i; rfl)
  right_inv g := LinearMap.ext fun _ ↦ rfl

@[simp, grind =]
lemma hochschildCochainOneEquiv_apply (f : HochschildCochain k A M 1) (a : A) :
    hochschildCochainOneEquiv k A M f a = f (fun _ ↦ a) := rfl

@[simp, grind =]
lemma hochschildCochainOneEquiv_symm_apply (g : A →ₗ[k] M) (v : Fin 1 → A) :
    (hochschildCochainOneEquiv k A M).symm g v = g (v 0) := rfl

/-- Canonical $k$-linear isomorphism $C^2(A, M) \simeq_k (A \to_k A \to_k M)$. -/
def hochschildCochainTwoEquiv : HochschildCochain k A M 2 ≃ₗ[k] (A →ₗ[k] A →ₗ[k] M) where
  toFun f :=
    { toFun := fun a ↦
        { toFun := fun b ↦ f ![a, b]
          map_add' := fun b₁ b₂ ↦ by
            have h : ![a, b₁ + b₂] = Function.update ![a, b₁] 1 (b₁ + b₂) := by
              ext i; fin_cases i <;> rfl
            have h1 : ![a, b₁] = Function.update ![a, b₁] 1 b₁ := by
              ext i; fin_cases i <;> rfl
            have h2 : ![a, b₂] = Function.update ![a, b₁] 1 b₂ := by
              ext i; fin_cases i <;> rfl
            rw [h, f.map_update_add, ← h1, ← h2]
          map_smul' := fun c b ↦ by
            have h : ![a, c • b] = Function.update ![a, b] 1 (c • b) := by
              ext i; fin_cases i <;> rfl
            have h1 : ![a, b] = Function.update ![a, b] 1 b := by
              ext i; fin_cases i <;> rfl
            rw [h, f.map_update_smul, ← h1] }
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦ by
        have h : ![a₁ + a₂, b] = Function.update ![a₁, b] 0 (a₁ + a₂) := by
          ext i; fin_cases i <;> rfl
        have h1 : ![a₁, b] = Function.update ![a₁, b] 0 a₁ := by
          ext i; fin_cases i <;> rfl
        have h2 : ![a₂, b] = Function.update ![a₁, b] 0 a₂ := by
          ext i; fin_cases i <;> rfl
        change f ![a₁ + a₂, b] = f ![a₁, b] + f ![a₂, b]
        rw [h, f.map_update_add, ← h1, ← h2]
      map_smul' := fun c a ↦ LinearMap.ext fun b ↦ by
        have h : ![c • a, b] = Function.update ![a, b] 0 (c • a) := by
          ext i; fin_cases i <;> rfl
        have h1 : ![a, b] = Function.update ![a, b] 0 a := by
          ext i; fin_cases i <;> rfl
        change f ![c • a, b] = c • f ![a, b]
        rw [h, f.map_update_smul, ← h1]; rfl }
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl
  invFun g :=
    { toFun := fun v ↦ g (v 0) (v 1)
      map_update_add' := fun v i x y ↦ by fin_cases i <;> simp
      map_update_smul' := fun v i c x ↦ by fin_cases i <;> simp }
  left_inv f := MultilinearMap.ext fun v ↦
    MultilinearMap.congr_arg f (funext fun i ↦ by fin_cases i <;> rfl)
  right_inv g := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl

@[simp, grind =]
lemma hochschildCochainTwoEquiv_apply (f : HochschildCochain k A M 2) (a b : A) :
    hochschildCochainTwoEquiv k A M f a b = f ![a, b] := rfl

@[simp, grind =]
lemma hochschildCochainTwoEquiv_symm_apply (g : A →ₗ[k] A →ₗ[k] M) (v : Fin 2 → A) :
    (hochschildCochainTwoEquiv k A M).symm g v = g (v 0) (v 1) := rfl

variable {k A M}

section FaceMaps

/-- Contraction at adjacent positions `i` and `i + 1` in a tuple `v : Fin (n + 1) → A`:
`faceMul v i` has length `n`, replaces `(v i.castSucc, v i.succ)` by `v i.castSucc * v i.succ`,
and leaves all other entries unchanged. -/
def faceMul {n : ℕ} (v : Fin (n + 1) → A) (i : Fin n) (j : Fin n) : A :=
  if (j : ℕ) < i then v j.castSucc
  else if j = i then v i.castSucc * v i.succ
  else v j.succ

lemma faceMul_lt {n : ℕ} (v : Fin (n + 1) → A) (i j : Fin n) (hj : (j : ℕ) < i) :
    faceMul v i j = v j.castSucc := by
  simp only [faceMul]
  split_ifs
  rfl

lemma faceMul_eq {n : ℕ} (v : Fin (n + 1) → A) (i : Fin n) :
    faceMul v i i = v i.castSucc * v i.succ := by
  simp only [faceMul, lt_self_iff_false, ↓reduceIte]

lemma faceMul_gt {n : ℕ} (v : Fin (n + 1) → A) (i j : Fin n) (hj : (i : ℕ) < j) :
    faceMul v i j = v j.succ := by
  have h1 : ¬ (j : ℕ) < i := Nat.not_lt.mpr (Nat.le_of_lt hj)
  have h2 : j ≠ i := Fin.ne_of_gt hj
  simp only [faceMul, h1, ↓reduceIte, h2]

private lemma faceMul_update_lt {n : ℕ} [DecidableEq (Fin (n + 1))] (v : Fin (n + 1) → A)
    (i p₀ : Fin n) (hp : (p₀ : ℕ) < i) (z : A) :
    faceMul (Function.update v p₀.castSucc z) i = Function.update (faceMul v i) p₀ z := by
  ext m
  by_cases hm : m = p₀
  · subst hm; simp only [faceMul_lt _ _ _ hp, Function.update_self]
  · rw [Function.update_of_ne hm]
    by_cases hmi : (m : ℕ) < i
    · have hne : m.castSucc ≠ p₀.castSucc := fun h ↦ hm (Fin.castSucc_injective _ h)
      simp only [faceMul_lt _ _ _ hmi, Function.update_of_ne hne]
    · by_cases hmeq : m = i
      · subst hmeq
        have h1 : m.castSucc ≠ p₀.castSucc := fun h ↦ hm (Fin.castSucc_injective _ h)
        have h2 : m.succ ≠ p₀.castSucc := fun h ↦ by
          have := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_succ] at this; omega
        simp only [faceMul_eq, Function.update_of_ne h1, Function.update_of_ne h2]
      · have hgt : (i : ℕ) < m :=
          lt_of_le_of_ne (Nat.not_lt.mp hmi) (fun h ↦ hmeq (Fin.ext h.symm))
        have hne : m.succ ≠ p₀.castSucc := fun h ↦ by
          have := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_succ] at this; omega
        simp only [faceMul_gt _ _ _ hgt, Function.update_of_ne hne]

private lemma faceMul_update_castSucc_self {n : ℕ} [DecidableEq (Fin (n + 1))]
    (v : Fin (n + 1) → A) (i : Fin n) (z : A) :
    faceMul (Function.update v i.castSucc z) i =
      Function.update (faceMul v i) i (z * v i.succ) := by
  ext m
  by_cases hm : m = i
  · subst hm
    have hne : m.succ ≠ m.castSucc := fun h ↦ by
      have := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_succ] at this; omega
    simp only [faceMul_eq, Function.update_self, Function.update_of_ne hne]
  · rw [Function.update_of_ne hm]
    by_cases hmi : (m : ℕ) < i
    · have hne : m.castSucc ≠ i.castSucc := fun h ↦ hm (Fin.castSucc_injective _ h)
      simp only [faceMul_lt _ _ _ hmi, Function.update_of_ne hne]
    · have hgt : (i : ℕ) < m :=
        lt_of_le_of_ne (Nat.not_lt.mp hmi) (fun h ↦ hm (Fin.ext h.symm))
      have hne : m.succ ≠ i.castSucc := fun h ↦ by
        have := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_succ] at this; omega
      simp only [faceMul_gt _ _ _ hgt, Function.update_of_ne hne]

private lemma faceMul_update_succ_self {n : ℕ} [DecidableEq (Fin (n + 1))]
    (v : Fin (n + 1) → A) (i : Fin n) (z : A) :
    faceMul (Function.update v i.succ z) i =
      Function.update (faceMul v i) i (v i.castSucc * z) := by
  ext m
  by_cases hm : m = i
  · subst hm
    have hne : m.castSucc ≠ m.succ := fun h ↦ by
      have := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_succ] at this; omega
    simp only [faceMul_eq, Function.update_self, Function.update_of_ne hne]
  · rw [Function.update_of_ne hm]
    by_cases hmi : (m : ℕ) < i
    · have hne : m.castSucc ≠ i.succ := fun h ↦ by
        have := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_succ] at this; omega
      simp only [faceMul_lt _ _ _ hmi, Function.update_of_ne hne]
    · have hgt : (i : ℕ) < m :=
        lt_of_le_of_ne (Nat.not_lt.mp hmi) (fun h ↦ hm (Fin.ext h.symm))
      have hne : m.succ ≠ i.succ := fun h ↦ hm (Fin.succ_injective _ h)
      simp only [faceMul_gt _ _ _ hgt, Function.update_of_ne hne]

private lemma faceMul_update_gt {n : ℕ} [DecidableEq (Fin (n + 1))] (v : Fin (n + 1) → A)
    (i p₀ : Fin n) (hp : (i : ℕ) < p₀) (z : A) :
    faceMul (Function.update v p₀.succ z) i = Function.update (faceMul v i) p₀ z := by
  ext m
  by_cases hm : m = p₀
  · subst hm; simp only [faceMul_gt _ _ _ hp, Function.update_self]
  · rw [Function.update_of_ne hm]
    by_cases hmi : (m : ℕ) < i
    · have hne : m.castSucc ≠ p₀.succ := fun h ↦ by
        have := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_succ] at this; omega
      simp only [faceMul_lt _ _ _ hmi, Function.update_of_ne hne]
    · by_cases hmeq : m = i
      · subst hmeq
        have h1 : m.castSucc ≠ p₀.succ := fun h ↦ by
          have := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_succ] at this; omega
        have h2 : m.succ ≠ p₀.succ := fun h ↦ hm (Fin.succ_injective _ h)
        simp only [faceMul_eq, Function.update_of_ne h1, Function.update_of_ne h2]
      · have hgt : (i : ℕ) < m :=
          lt_of_le_of_ne (Nat.not_lt.mp hmi) (fun h ↦ hmeq (Fin.ext h.symm))
        have hne : m.succ ≠ p₀.succ := fun h ↦ hm (Fin.succ_injective _ h)
        simp only [faceMul_gt _ _ _ hgt, Function.update_of_ne hne]

private theorem faceMul_map_update_add {n : ℕ} [DecidableEq (Fin (n + 1))]
    (f : HochschildCochain k A M n) (i : Fin n)
    (v : Fin (n + 1) → A) (p : Fin (n + 1)) (x y : A) :
    f (faceMul (Function.update v p (x + y)) i) =
      f (faceMul (Function.update v p x) i) + f (faceMul (Function.update v p y) i) := by
  rcases lt_trichotomy (p : ℕ) (i : ℕ) with hp | hp | hp
  · have hEq : p = (⟨p, Nat.lt_trans hp i.isLt⟩ : Fin n).castSucc := Fin.ext rfl
    rw [hEq, faceMul_update_lt _ _ _ hp, faceMul_update_lt _ _ _ hp,
      faceMul_update_lt _ _ _ hp, f.map_update_add]
  · have hEq : p = i.castSucc := Fin.ext hp
    rw [hEq, faceMul_update_castSucc_self, faceMul_update_castSucc_self,
      faceMul_update_castSucc_self, add_mul, f.map_update_add]
  · by_cases hpi : (p : ℕ) = (i : ℕ) + 1
    · have hEq : p = i.succ := Fin.ext hpi
      rw [hEq, faceMul_update_succ_self, faceMul_update_succ_self,
        faceMul_update_succ_self, mul_add, f.map_update_add]
    · have hgt : (i : ℕ) < (p : ℕ) - 1 := by omega
      have hEq : p = (⟨(p : ℕ) - 1, by omega⟩ : Fin n).succ :=
        Fin.ext (by simp only [Fin.val_succ]; omega)
      rw [hEq, faceMul_update_gt _ _ _ hgt, faceMul_update_gt _ _ _ hgt,
        faceMul_update_gt _ _ _ hgt, f.map_update_add]

private theorem faceMul_map_update_smul [IsScalarTower k A A] [SMulCommClass k A A]
    {n : ℕ} [DecidableEq (Fin (n + 1))] (f : HochschildCochain k A M n) (i : Fin n)
    (v : Fin (n + 1) → A) (p : Fin (n + 1)) (c : k) (x : A) :
    f (faceMul (Function.update v p (c • x)) i) =
      c • f (faceMul (Function.update v p x) i) := by
  rcases lt_trichotomy (p : ℕ) (i : ℕ) with hp | hp | hp
  · have hEq : p = (⟨p, Nat.lt_trans hp i.isLt⟩ : Fin n).castSucc := Fin.ext rfl
    rw [hEq, faceMul_update_lt _ _ _ hp, faceMul_update_lt _ _ _ hp, f.map_update_smul,
      RingHom.id_apply]
  · have hEq : p = i.castSucc := Fin.ext hp
    rw [hEq, faceMul_update_castSucc_self, faceMul_update_castSucc_self, smul_mul_assoc,
      f.map_update_smul, RingHom.id_apply]
  · by_cases hpi : (p : ℕ) = (i : ℕ) + 1
    · have hEq : p = i.succ := Fin.ext hpi
      rw [hEq, faceMul_update_succ_self, faceMul_update_succ_self, mul_smul_comm,
        f.map_update_smul, RingHom.id_apply]
    · have hgt : (i : ℕ) < (p : ℕ) - 1 := by omega
      have hEq : p = (⟨(p : ℕ) - 1, by omega⟩ : Fin n).succ :=
        Fin.ext (by simp only [Fin.val_succ]; omega)
      rw [hEq, faceMul_update_gt _ _ _ hgt, faceMul_update_gt _ _ _ hgt, f.map_update_smul,
        RingHom.id_apply]

/-- Left face operator $d_0 : C^n(A, M) \to_k C^{n+1}(A, M)$, sending $f$ to
$(a_0, \ldots, a_n) \mapsto a_0 \cdot f(a_1, \dots, a_n)$. -/
def leftFace (B : RotaBaxter.Bimodule k A M) (n : ℕ) :
    HochschildCochain k A M n →ₗ[k] HochschildCochain k A M (n + 1) where
  toFun f :=
    { toFun := fun v ↦ B.lsmul (v 0) (f (Fin.tail v))
      map_update_add' := fun v i x y ↦ by
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · have ht : ∀ z : A, Fin.tail (Function.update v 0 z) = Fin.tail v := fun z ↦ by
            ext m; simp [Fin.tail]
          simp only [Function.update_self, ht, map_add, LinearMap.add_apply]
        · have h0 : ∀ z : A, Function.update v j.succ z 0 = v 0 := fun z ↦
            Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
          have ht : ∀ z : A, Fin.tail (Function.update v j.succ z) =
              Function.update (Fin.tail v) j z := fun z ↦ by
            ext m; by_cases hm : m = j
            · subst hm; simp [Fin.tail]
            · simp [Fin.tail, Function.update_of_ne hm,
                Function.update_of_ne (fun h ↦ hm (Fin.succ_injective _ h))]
          simp only [h0, ht, f.map_update_add, map_add]
      map_update_smul' := fun v i c x ↦ by
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · have ht : ∀ z : A, Fin.tail (Function.update v 0 z) = Fin.tail v := fun z ↦ by
            ext m; simp [Fin.tail]
          simp only [Function.update_self, ht, map_smul, LinearMap.smul_apply, RingHom.id_apply]
        · have h0 : ∀ z : A, Function.update v j.succ z 0 = v 0 := fun z ↦
            Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
          have ht : ∀ z : A, Fin.tail (Function.update v j.succ z) =
              Function.update (Fin.tail v) j z := fun z ↦ by
            ext m; by_cases hm : m = j
            · subst hm; simp [Fin.tail]
            · simp [Fin.tail, Function.update_of_ne hm,
                Function.update_of_ne (fun h ↦ hm (Fin.succ_injective _ h))]
          simp only [h0, ht, f.map_update_smul, map_smul] }
  map_add' _ _ := MultilinearMap.ext fun _ ↦ by simp [map_add]
  map_smul' _ _ := MultilinearMap.ext fun _ ↦ by simp [map_smul]

@[simp, grind =]
lemma leftFace_apply (B : RotaBaxter.Bimodule k A M) {n : ℕ}
    (f : HochschildCochain k A M n) (v : Fin (n + 1) → A) :
    leftFace B n f v = B.lsmul (v 0) (f (Fin.tail v)) := rfl

/-- Right face operator $d_{n+1} : C^n(A, M) \to_k C^{n+1}(A, M)$, sending $f$ to
$(a_0, \ldots, a_n) \mapsto f(a_0, \ldots, a_{n-1}) \cdot a_n$. -/
def rightFace (B : RotaBaxter.Bimodule k A M) (n : ℕ) :
    HochschildCochain k A M n →ₗ[k] HochschildCochain k A M (n + 1) where
  toFun f :=
    { toFun := fun v ↦ B.rsmul (f (Fin.init v)) (v (Fin.last n))
      map_update_add' := fun v i x y ↦ by
        rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · have hl : ∀ z : A, Function.update v j.castSucc z (Fin.last n) = v (Fin.last n) :=
            fun z ↦ Function.update_of_ne (Fin.castSucc_lt_last j).ne.symm _ _
          have hi : ∀ z : A, Fin.init (Function.update v j.castSucc z) =
              Function.update (Fin.init v) j z := fun z ↦ by
            ext m; by_cases hm : m = j
            · subst hm; simp [Fin.init]
            · simp [Fin.init, Function.update_of_ne hm,
                Function.update_of_ne ((Fin.castSucc_injective _).ne hm)]
          simp only [hl, hi, f.map_update_add, map_add, LinearMap.add_apply]
        · have hi : ∀ z : A, Fin.init (Function.update v (Fin.last n) z) = Fin.init v :=
            fun z ↦ by
              ext m
              have hne : m.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last m).ne
              simp [Fin.init, hne]
          simp only [Function.update_self, hi, map_add]
      map_update_smul' := fun v i c x ↦ by
        rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · have hl : ∀ z : A, Function.update v j.castSucc z (Fin.last n) = v (Fin.last n) :=
            fun z ↦ Function.update_of_ne (Fin.castSucc_lt_last j).ne.symm _ _
          have hi : ∀ z : A, Fin.init (Function.update v j.castSucc z) =
              Function.update (Fin.init v) j z := fun z ↦ by
            ext m; by_cases hm : m = j
            · subst hm; simp [Fin.init]
            · simp [Fin.init, Function.update_of_ne hm,
                Function.update_of_ne ((Fin.castSucc_injective _).ne hm)]
          simp only [hl, hi, f.map_update_smul, map_smul, LinearMap.smul_apply]
        · have hi : ∀ z : A, Fin.init (Function.update v (Fin.last n) z) = Fin.init v :=
            fun z ↦ by
              ext m
              have hne : m.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last m).ne
              simp [Fin.init, hne]
          simp only [Function.update_self, hi, map_smul, RingHom.id_apply] }
  map_add' _ _ := MultilinearMap.ext fun _ ↦ by simp [map_add]
  map_smul' _ _ := MultilinearMap.ext fun _ ↦ by simp [map_smul]

@[simp, grind =]
lemma rightFace_apply (B : RotaBaxter.Bimodule k A M) {n : ℕ}
    (f : HochschildCochain k A M n) (v : Fin (n + 1) → A) :
    rightFace B n f v = B.rsmul (f (Fin.init v)) (v (Fin.last n)) := rfl

/-- Interior face operator $d_{i+1} : C^n(A, M) \to_k C^{n+1}(A, M)$ for $i : \mathrm{Fin}\,n$,
multiplying the adjacent entries $v(i)$ and $v(i+1)$. -/
def mulFace [IsScalarTower k A A] [SMulCommClass k A A] (n : ℕ) (i : Fin n) :
    HochschildCochain k A M n →ₗ[k] HochschildCochain k A M (n + 1) where
  toFun f :=
    { toFun := fun v ↦ f (faceMul v i)
      map_update_add' := fun v p x y ↦ by exact faceMul_map_update_add f i v p x y
      map_update_smul' := fun v p c x ↦ by exact faceMul_map_update_smul f i v p c x }
  map_add' _ _ := MultilinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := MultilinearMap.ext fun _ ↦ rfl

@[simp, grind =]
lemma mulFace_apply [IsScalarTower k A A] [SMulCommClass k A A] {n : ℕ} (i : Fin n)
    (f : HochschildCochain k A M n) (v : Fin (n + 1) → A) :
    mulFace n i f v = f (faceMul v i) := rfl

end FaceMaps

section Differential

variable [IsScalarTower k A A] [SMulCommClass k A A]

/-- Hochschild coboundary map $\delta_{\mathrm{Hoch}}^n : C^n(A, M) \to_k C^{n+1}(A, M)$, defined by
$$(\delta_{\mathrm{Hoch}} f)(a_0, \dots, a_n) = (-1)^{n+1} a_0 \cdot f(a_1, \dots, a_n) +
f(a_0, \dots, a_{n-1}) \cdot a_n + \sum_{i=0}^{n-1} (-1)^{i+n+2} f(a_0, \dots, a_i a_{i+1},
\dots, a_n).$$ -/
def hochschildDiff (B : RotaBaxter.Bimodule k A M) (n : ℕ) :
    HochschildCochain k A M n →ₗ[k] HochschildCochain k A M (n + 1) :=
  ((-1 : ℤ) ^ (n + 1)) • leftFace B n + rightFace B n +
    ∑ i : Fin n, ((-1 : ℤ) ^ ((i : ℕ) + n + 2)) • mulFace n i

lemma hochschildDiff_apply (B : RotaBaxter.Bimodule k A M) (n : ℕ)
    (f : HochschildCochain k A M n) (v : Fin (n + 1) → A) :
    hochschildDiff B n f v =
      ((-1 : ℤ) ^ (n + 1)) • B.lsmul (v 0) (f (Fin.tail v)) +
        B.rsmul (f (Fin.init v)) (v (Fin.last n)) +
        ∑ i : Fin n, ((-1 : ℤ) ^ ((i : ℕ) + n + 2)) • f (faceMul v i) := by
  simp only [hochschildDiff, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    add_apply, smul_apply, sum_apply, leftFace_apply, rightFace_apply, mulFace_apply]

@[simp]
lemma hochschildDiff_zero_apply (B : RotaBaxter.Bimodule k A M)
    (f : HochschildCochain k A M 0) (v : Fin 1 → A) :
    hochschildDiff B 0 f v = B.rsmul (f 0) (v 0) - B.lsmul (v 0) (f 0) := by
  rw [hochschildDiff_apply]
  simp only [zero_add, pow_one, neg_smul, one_smul, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero]
  have ht : Fin.tail v = 0 := Subsingleton.elim _ _
  have hi : Fin.init v = 0 := Subsingleton.elim _ _
  have hl : Fin.last 0 = (0 : Fin 1) := rfl
  rw [ht, hi, hl]; abel

@[simp]
lemma hochschildDiff_one_apply (B : RotaBaxter.Bimodule k A M)
    (f : HochschildCochain k A M 1) (a b : A) :
    hochschildDiff B 1 f ![a, b] =
      B.lsmul a (f (fun _ ↦ b)) - f (fun _ ↦ a * b) + B.rsmul (f (fun _ ↦ a)) b := by
  rw [hochschildDiff_apply]
  have hu : (Finset.univ : Finset (Fin 1)) = {0} := by
    ext x; fin_cases x; simp
  have hv0 : ![a, b] 0 = a := rfl
  have hvl : ![a, b] (Fin.last 1) = b := rfl
  have htail : Fin.tail ![a, b] = fun _ ↦ b := by ext i; fin_cases i; rfl
  have hinit : Fin.init ![a, b] = fun _ ↦ a := by ext i; fin_cases i; rfl
  have hface : faceMul ![a, b] 0 = fun _ ↦ a * b := by
    ext i; fin_cases i; simp [faceMul]
  rw [hu, Finset.sum_singleton, hv0, hvl, htail, hinit, hface]
  simp only [Fin.val_zero, zero_add]
  have hp2 : (-1 : ℤ) ^ (1 + 1) = 1 := by norm_num
  have hp3 : (-1 : ℤ) ^ (1 + 2) = -1 := by norm_num
  rw [hp2, hp3]; simp only [one_smul, neg_smul]; abel

@[simp]
lemma hochschildDiff_two_apply (B : RotaBaxter.Bimodule k A M)
    (f : HochschildCochain k A M 2) (a b c : A) :
    hochschildDiff B 2 f ![a, b, c] =
      -(B.lsmul a (f ![b, c]) - f ![a * b, c] + f ![a, b * c] - B.rsmul (f ![a, b]) c) := by
  rw [hochschildDiff_apply]
  have htail : Fin.tail ![a, b, c] = ![b, c] := by ext i; fin_cases i <;> rfl
  have hinit : Fin.init ![a, b, c] = ![a, b] := by ext i; fin_cases i <;> rfl
  have hf0 : faceMul ![a, b, c] 0 = ![a * b, c] := by
    ext i; fin_cases i <;> simp [faceMul]
  have hf1 : faceMul ![a, b, c] 1 = ![a, b * c] := by
    ext i; fin_cases i <;> simp [faceMul]
  rw [Fin.sum_univ_two, htail, hinit, hf0, hf1]
  change ((-1 : ℤ) ^ (2 + 1)) • B.lsmul a (f ![b, c]) + B.rsmul (f ![a, b]) c +
      (((-1 : ℤ) ^ (0 + 2 + 2)) • f ![a * b, c] + ((-1 : ℤ) ^ (1 + 2 + 2)) • f ![a, b * c]) = _
  have hp3 : (-1 : ℤ) ^ (2 + 1) = -1 := by norm_num
  have hp4 : (-1 : ℤ) ^ (0 + 2 + 2) = 1 := by norm_num
  have hp5 : (-1 : ℤ) ^ (1 + 2 + 2) = -1 := by norm_num
  rw [hp3, hp4, hp5]; simp only [one_smul, neg_smul]; abel

/-- The `n + 2` cosimplicial face maps $F_j : C^n(A, M) \to_k C^{n+1}(A, M)$ indexed by
$j : \mathrm{Fin}\,(n + 2)$, where $F_0 = \mathrm{leftFace}$, $F_{i+1} = \mathrm{mulFace}\,i$,
and $F_{n+1} = \mathrm{rightFace}$. -/
def simplicialFace (B : RotaBaxter.Bimodule k A M) (n : ℕ) (j : Fin (n + 2)) :
    HochschildCochain k A M n →ₗ[k] HochschildCochain k A M (n + 1) :=
  Fin.cases (leftFace B n) (fun j' ↦ Fin.lastCases (rightFace B n) (fun i ↦ mulFace n i) j') j

@[simp]
lemma simplicialFace_zero (B : RotaBaxter.Bimodule k A M) (n : ℕ) :
    simplicialFace B n 0 = leftFace B n := rfl

@[simp]
lemma simplicialFace_last (B : RotaBaxter.Bimodule k A M) (n : ℕ) :
    simplicialFace B n (Fin.last (n + 1)) = rightFace B n := by
  have h : (Fin.last (n + 1) : Fin (n + 2)) = (Fin.last n).succ := rfl
  rw [h]
  dsimp only [simplicialFace]
  rw [Fin.cases_succ, Fin.lastCases_last]

@[simp]
lemma simplicialFace_succ_castSucc (B : RotaBaxter.Bimodule k A M) (n : ℕ) (i : Fin n) :
    simplicialFace B n i.castSucc.succ = mulFace n i := by
  simp only [simplicialFace, Fin.cases_succ, Fin.lastCases_castSucc]

private lemma simplicialFace_of_val_zero (B : RotaBaxter.Bimodule k A M) {n : ℕ}
    {j : Fin (n + 2)} (hj : (j : ℕ) = 0) :
    simplicialFace B n j = leftFace B n := by
  have h : j = 0 := Fin.ext hj
  rw [h, simplicialFace_zero]

private lemma simplicialFace_of_val_last (B : RotaBaxter.Bimodule k A M) {n : ℕ}
    {j : Fin (n + 2)} (hj : (j : ℕ) = n + 1) :
    simplicialFace B n j = rightFace B n := by
  have h : j = Fin.last (n + 1) := Fin.ext hj
  rw [h, simplicialFace_last]

private lemma simplicialFace_of_val_succ (B : RotaBaxter.Bimodule k A M) {n : ℕ}
    {j : Fin (n + 2)} {i : Fin n} (hj : (j : ℕ) = (i : ℕ) + 1) :
    simplicialFace B n j = mulFace n i := by
  have h : j = i.castSucc.succ := Fin.ext (by simpa [Fin.val_succ, Fin.val_castSucc] using hj)
  rw [h, simplicialFace_succ_castSucc]

lemma hochschildDiff_eq_sum_simplicialFace (B : RotaBaxter.Bimodule k A M) (n : ℕ) :
    hochschildDiff B n =
      ((-1 : ℤ) ^ (n + 1)) • ∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) • simplicialFace B n j := by
  ext f v
  rw [hochschildDiff_apply]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, smul_apply, sum_apply]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [Fin.val_zero, pow_zero, one_smul, simplicialFace_zero, Fin.val_succ,
    Fin.val_castSucc, simplicialFace_succ_castSucc, leftFace_apply, mulFace_apply]
  have hlast_eq : (Fin.last n).succ = Fin.last (n + 1) := rfl
  rw [hlast_eq, simplicialFace_last, Fin.val_last, rightFace_apply]
  rw [zsmul_add, zsmul_add, Finset.smul_sum]
  have h_last : ((-1 : ℤ) ^ (n + 1)) • ((-1 : ℤ) ^ (n + 1)) •
      B.rsmul (f (Fin.init v)) (v (Fin.last n)) = B.rsmul (f (Fin.init v)) (v (Fin.last n)) := by
    rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
  have h_mid : ∀ i : Fin n,
      ((-1 : ℤ) ^ (n + 1)) • ((-1 : ℤ) ^ ((i : ℕ) + 1)) • f (faceMul v i) =
        ((-1 : ℤ) ^ ((i : ℕ) + n + 2)) • f (faceMul v i) := by
    intro i; rw [smul_smul, ← pow_add]
    have hexp : (n + 1) + ((i : ℕ) + 1) = (i : ℕ) + n + 2 := by omega
    rw [hexp]
  simp_rw [h_mid]; rw [h_last]; abel

private lemma leftFace_leftFace (B : RotaBaxter.Bimodule k A M) (n : ℕ)
    (f : HochschildCochain k A M n) (v : Fin (n + 2) → A) :
    leftFace B (n + 1) (leftFace B n f) v = mulFace (n + 1) 0 (leftFace B n f) v := by
  simp only [leftFace_apply, mulFace_apply, faceMul_eq, B.lsmul_mul]
  have h0 : v (0 : Fin (n + 1)).castSucc = v 0 := rfl
  have h1 : v (0 : Fin (n + 1)).succ = Fin.tail v 0 := rfl
  have ht : Fin.tail (faceMul v 0) = Fin.tail (Fin.tail v) := by
    ext m; exact (faceMul_gt v 0 m.succ (Nat.succ_pos _)).symm
  rw [h0, h1, ht]

private lemma rightFace_rightFace (B : RotaBaxter.Bimodule k A M) (n : ℕ)
    (f : HochschildCochain k A M n) (v : Fin (n + 2) → A) :
    mulFace (n + 1) (Fin.last n) (rightFace B n f) v =
      rightFace B (n + 1) (rightFace B n f) v := by
  simp only [mulFace_apply, rightFace_apply]
  have hinit : Fin.init (faceMul v (Fin.last n)) = Fin.init (Fin.init v) := by
    ext m; exact faceMul_lt v (Fin.last n) m.castSucc m.isLt
  have hlast : faceMul v (Fin.last n) (Fin.last n) =
      v (Fin.last n).castSucc * v (Fin.last n).succ := faceMul_eq v (Fin.last n)
  have h_init_last : Fin.init v (Fin.last n) = v (Fin.last n).castSucc := rfl
  have h_v_last : v (Fin.last (n + 1)) = v (Fin.last n).succ := rfl
  rw [hinit, hlast, h_init_last, h_v_last]; exact (B.rsmul_mul _ _ _).symm

omit [IsScalarTower k A A] [SMulCommClass k A A] in
private lemma leftFace_rightFace (B : RotaBaxter.Bimodule k A M) (n : ℕ)
    (f : HochschildCochain k A M n) (v : Fin (n + 2) → A) :
    rightFace B (n + 1) (leftFace B n f) v = leftFace B (n + 1) (rightFace B n f) v := by
  simp only [rightFace_apply, leftFace_apply]
  have h0 : Fin.init v 0 = v 0 := rfl
  have hl : Fin.tail v (Fin.last n) = v (Fin.last (n + 1)) := rfl
  have hti : Fin.tail (Fin.init v) = Fin.init (Fin.tail v) := by ext m; rfl
  rw [h0, hl, hti, B.rsmul_lsmul]

private lemma leftFace_mulFace (B : RotaBaxter.Bimodule k A M) (n : ℕ) (i : Fin n)
    (f : HochschildCochain k A M n) (v : Fin (n + 2) → A) :
    mulFace (n + 1) i.succ (leftFace B n f) v = leftFace B (n + 1) (mulFace n i f) v := by
  simp only [mulFace_apply, leftFace_apply]
  have h0 : faceMul v i.succ 0 = v 0 := faceMul_lt v i.succ 0 (Nat.succ_pos _)
  have ht : Fin.tail (faceMul v i.succ) = faceMul (Fin.tail v) i := by
    ext m; simp only [Fin.tail]
    rcases lt_trichotomy (m : ℕ) (i : ℕ) with hm | hm | hm
    · exact (faceMul_lt v i.succ m.succ (Nat.succ_lt_succ hm)).trans
        (faceMul_lt (Fin.tail v) i m hm).symm
    · have hmeq : m = i := Fin.ext hm; subst hmeq
      exact (faceMul_eq v m.succ).trans (faceMul_eq (Fin.tail v) m).symm
    · exact (faceMul_gt v i.succ m.succ (Nat.succ_lt_succ hm)).trans
        (faceMul_gt (Fin.tail v) i m hm).symm
  rw [h0, ht]

private lemma rightFace_mulFace (B : RotaBaxter.Bimodule k A M) (n : ℕ) (i : Fin n)
    (f : HochschildCochain k A M n) (v : Fin (n + 2) → A) :
    mulFace (n + 1) i.castSucc (rightFace B n f) v = rightFace B (n + 1) (mulFace n i f) v := by
  simp only [mulFace_apply, rightFace_apply]
  have hl : faceMul v i.castSucc (Fin.last n) = v (Fin.last (n + 1)) := by
    rw [faceMul_gt _ _ _ i.isLt]; rfl
  have hi : Fin.init (faceMul v i.castSucc) = faceMul (Fin.init v) i := by
    ext m; simp only [Fin.init]
    rcases lt_trichotomy (m : ℕ) (i : ℕ) with hm | hm | hm
    · exact (faceMul_lt v i.castSucc m.castSucc hm).trans (faceMul_lt (Fin.init v) i m hm).symm
    · have hmeq : m = i := Fin.ext hm; subst hmeq
      exact (faceMul_eq v m.castSucc).trans (faceMul_eq (Fin.init v) m).symm
    · exact (faceMul_gt v i.castSucc m.castSucc hm).trans (faceMul_gt (Fin.init v) i m hm).symm
  rw [hl, hi]

private lemma faceMul_faceMul_eq {n : ℕ} (v : Fin (n + 2) → A) (i : Fin n) :
    faceMul (faceMul v i.castSucc) i = faceMul (faceMul v i.succ) i := by
  ext m
  rcases lt_trichotomy (m : ℕ) (i : ℕ) with hm | hm | hm
  · rw [faceMul_lt (faceMul v i.castSucc) i m hm, faceMul_lt v i.castSucc m.castSucc hm,
      faceMul_lt (faceMul v i.succ) i m hm, faceMul_lt v i.succ m.castSucc (Nat.lt_succ_of_lt hm)]
  · have hmeq : m = i := Fin.ext hm; subst hmeq
    rw [faceMul_eq (faceMul v m.castSucc) m, faceMul_eq v m.castSucc,
      faceMul_gt v m.castSucc m.succ (Nat.lt_succ_self _),
      faceMul_eq (faceMul v m.succ) m, faceMul_lt v m.succ m.castSucc (Nat.lt_succ_self _),
      faceMul_eq v m.succ]
    exact mul_assoc _ _ _
  · rw [faceMul_gt (faceMul v i.castSucc) i m hm,
      faceMul_gt v i.castSucc m.succ (Nat.lt_succ_of_lt hm),
      faceMul_gt (faceMul v i.succ) i m hm, faceMul_gt v i.succ m.succ (Nat.succ_lt_succ hm)]

private lemma faceMul_faceMul_lt {n : ℕ} (v : Fin (n + 2) → A) (i : Fin n) (j : Fin (n + 1))
    (hij : (i : ℕ) + 1 < (j : ℕ)) :
    faceMul (faceMul v i.castSucc) ⟨(j : ℕ) - 1, by omega⟩ = faceMul (faceMul v j) i := by
  let i' : Fin (n + 1) := i.castSucc
  let j' : Fin n := ⟨(j : ℕ) - 1, by omega⟩
  ext m
  rcases lt_trichotomy (m : ℕ) (i : ℕ) with hm | hm | hm
  · have hmj' : (m : ℕ) < (j' : ℕ) := by dsimp [j']; omega
    have hmj : (m.castSucc : ℕ) < (j : ℕ) := by simp only [Fin.val_castSucc]; omega
    rw [faceMul_lt (faceMul v i.castSucc) j' m hmj', faceMul_lt v i.castSucc m.castSucc hm,
      faceMul_lt (faceMul v j) i m hm, faceMul_lt v j m.castSucc hmj]
  · have hmeq : m = i := Fin.ext hm; subst hmeq
    have hmj' : (m : ℕ) < (j' : ℕ) := by dsimp [j']; omega
    have hm0 : (m.castSucc : ℕ) < (j : ℕ) := by simp only [Fin.val_castSucc]; omega
    have hm1 : (m.succ : ℕ) < (j : ℕ) := by simp only [Fin.val_succ]; omega
    rw [faceMul_lt (faceMul v m.castSucc) j' m hmj', faceMul_eq (faceMul v j) m,
      faceMul_lt v j m.castSucc hm0, faceMul_lt v j m.succ hm1]
    exact faceMul_eq v m.castSucc
  · rcases lt_trichotomy (m : ℕ) (j' : ℕ) with hmj | hmj | hmj
    · have hm_lt_j : (m.succ : ℕ) < (j : ℕ) := by
        simp only [Fin.val_succ]; dsimp [j'] at hmj; omega
      have him : (i' : ℕ) < (m.castSucc : ℕ) := by dsimp [i']; omega
      rw [faceMul_lt (faceMul v i.castSucc) j' m hmj, faceMul_gt v i.castSucc m.castSucc him,
        faceMul_gt (faceMul v j) i m hm, faceMul_lt v j m.succ hm_lt_j]
      rfl
    · have hm_eq_j' : m = j' := Fin.ext hmj; subst hm_eq_j'
      have hgt1 : (i' : ℕ) < (j'.castSucc : ℕ) := by dsimp [i', j']; omega
      have hgt2 : (i' : ℕ) < (j'.succ : ℕ) := by dsimp [i', j']; omega
      rw [faceMul_eq (faceMul v i.castSucc) j', faceMul_gt v i.castSucc j'.castSucc hgt1,
        faceMul_gt v i.castSucc j'.succ hgt2, faceMul_gt (faceMul v j) i j' hm]
      have hjc : j'.castSucc.succ = j.castSucc :=
        Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc, j']; omega)
      have hjs : j'.succ.succ = j.succ :=
        Fin.ext (by simp only [Fin.val_succ, j']; omega)
      have hjs' : j'.succ = j := Fin.ext (by simp only [Fin.val_succ, j']; omega)
      rw [hjc, hjs, hjs', faceMul_eq v j]
    · have hgt_is : (i' : ℕ) < (m.succ : ℕ) := by dsimp [i']; omega
      have hgt_jm : (j : ℕ) < (m.succ : ℕ) := by
        simp only [Fin.val_succ]; dsimp [j'] at hmj; omega
      rw [faceMul_gt (faceMul v i.castSucc) j' m hmj, faceMul_gt v i.castSucc m.succ hgt_is,
        faceMul_gt (faceMul v j) i m hm, faceMul_gt v j m.succ hgt_jm]

private theorem simplicialFace_comp_eq_of_le (B : RotaBaxter.Bimodule k A M) (n : ℕ)
    (a : Fin (n + 2)) (b : Fin (n + 3)) (hab : (a : ℕ) < (b : ℕ)) :
    (simplicialFace B (n + 1) b).comp (simplicialFace B n a) =
      (simplicialFace B (n + 1) a.castSucc).comp
        (simplicialFace B n ⟨(b : ℕ) - 1, by omega⟩) := by
  ext f v
  simp only [LinearMap.comp_apply]
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a₀, rfl⟩
  · have hbpos : 0 < (b : ℕ) := hab
    let b' : Fin (n + 2) := ⟨(b : ℕ) - 1, by omega⟩
    rw [simplicialFace_of_val_zero B (j := (0 : Fin (n + 2))) rfl,
      simplicialFace_of_val_zero B (j := (0 : Fin (n + 2)).castSucc) rfl]
    rcases Fin.eq_castSucc_or_eq_last b' with ⟨j, hj⟩ | hj
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · have hbe : (b' : ℕ) = 0 := by
          have := congrArg Fin.val hj
          simpa [Fin.val_castSucc, Fin.val_zero] using this
        rw [simplicialFace_of_val_succ B (j := b) (i := (0 : Fin (n + 1))) (by
              dsimp [b'] at hbe; simp only [Fin.val_zero]; omega),
          simplicialFace_of_val_zero B (j := ⟨(b : ℕ) - 1, _⟩) (by simpa [b'] using hbe)]
        exact (leftFace_leftFace B n f v).symm
      · have hbe : (b' : ℕ) = (j' : ℕ) + 1 := by
          have := congrArg Fin.val hj
          simpa [Fin.val_castSucc, Fin.val_succ] using this
        rw [simplicialFace_of_val_succ B (j := b) (i := j'.succ) (by
              dsimp [b'] at hbe; simp only [Fin.val_succ]; omega),
          simplicialFace_of_val_succ B (j := ⟨(b : ℕ) - 1, _⟩) (i := j') (by simpa [b'] using hbe)]
        exact leftFace_mulFace B n j' f v
    · have hbe : (b' : ℕ) = n + 1 := by
        have := congrArg Fin.val hj
        simpa [Fin.val_last] using this
      rw [simplicialFace_of_val_last B (j := b) (by dsimp [b'] at hbe; omega),
        simplicialFace_of_val_last B (j := ⟨(b : ℕ) - 1, _⟩) (by simpa [b'] using hbe)]
      exact leftFace_rightFace B n f v
  · rcases Fin.eq_castSucc_or_eq_last a₀ with ⟨i, rfl⟩ | rfl
    · have hb_ge : (i : ℕ) + 2 ≤ (b : ℕ) := by
        simp only [Fin.val_succ, Fin.val_castSucc] at hab; omega
      let b' : Fin (n + 2) := ⟨(b : ℕ) - 1, by omega⟩
      rw [simplicialFace_of_val_succ B (j := i.castSucc.succ) (i := i) rfl,
        simplicialFace_of_val_succ B (j := i.castSucc.succ.castSucc) (i := i.castSucc)
          (by simp)]
      rcases Fin.eq_castSucc_or_eq_last b' with ⟨j, hj⟩ | hj
      · have hbe : (b' : ℕ) = (j : ℕ) := by
          have := congrArg Fin.val hj
          simpa [Fin.val_castSucc] using this
        have hij : (i : ℕ) < (j : ℕ) := by dsimp [b'] at hbe; omega
        by_cases hji1 : (j : ℕ) = (i : ℕ) + 1
        · have hb_is : (b : ℕ) = (i.succ : ℕ) + 1 := by
            dsimp [b'] at hbe; simp only [Fin.val_succ]; omega
          have hb'_i : (⟨(b : ℕ) - 1, by omega⟩ : Fin (n + 2)).val = (i : ℕ) + 1 := by
            dsimp [b'] at hbe; dsimp; omega
          rw [simplicialFace_of_val_succ B (j := b) (i := i.succ) hb_is,
              simplicialFace_of_val_succ B (j := ⟨(b : ℕ) - 1, _⟩) (i := i) hb'_i,
              mulFace_apply, mulFace_apply, mulFace_apply, mulFace_apply]
          exact congrArg f (faceMul_faceMul_eq v i).symm
        · have hij2 : (i : ℕ) + 1 < (j : ℕ) := lt_of_le_of_ne hij (Ne.symm hji1)
          let j' : Fin n := ⟨(j : ℕ) - 1, by omega⟩
          rw [simplicialFace_of_val_succ B (j := b) (i := j) (by dsimp [b'] at hbe; omega),
              simplicialFace_of_val_succ B (j := ⟨(b : ℕ) - 1, _⟩) (i := j') (by
                dsimp [b'] at hbe; dsimp [j']; omega),
              mulFace_apply, mulFace_apply, mulFace_apply, mulFace_apply]
          exact congrArg f (faceMul_faceMul_lt v i j hij2).symm
      · have hbe : (b' : ℕ) = n + 1 := by
          have := congrArg Fin.val hj
          simpa [Fin.val_last] using this
        rw [simplicialFace_of_val_last B (j := b) (by dsimp [b'] at hbe; omega),
          simplicialFace_of_val_last B (j := ⟨(b : ℕ) - 1, _⟩) (by simpa [b'] using hbe)]
        exact (rightFace_mulFace B n i f v).symm
    · have ha_val : ((Fin.last n).succ : ℕ) = n + 1 := by simp
      have hb_val : (b : ℕ) = n + 2 := by have := b.isLt; omega
      rw [simplicialFace_of_val_last B (j := b) hb_val,
        simplicialFace_of_val_last B (j := (Fin.last n).succ) ha_val,
        simplicialFace_of_val_succ B (j := (Fin.last n).succ.castSucc) (i := Fin.last n)
          (by simp),
        simplicialFace_of_val_last B (j := ⟨(b : ℕ) - 1, _⟩) (by simp [hb_val])]
      exact (rightFace_rightFace B n f v).symm

/-- For every associative $k$-algebra $A$ and $A$-bimodule $B$, the Hochschild coboundary squares
to zero: $\delta_{\mathrm{Hoch}}^{n+1} \circ \delta_{\mathrm{Hoch}}^n = 0$. -/
theorem hochschildDiff_comp_self (B : RotaBaxter.Bimodule k A M) (n : ℕ) :
    (hochschildDiff B (n + 1)).comp (hochschildDiff B n) = 0 := by
  ext f v
  rw [LinearMap.comp_apply, LinearMap.zero_apply, zero_apply]
  rw [hochschildDiff_eq_sum_simplicialFace, hochschildDiff_eq_sum_simplicialFace]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, smul_apply, sum_apply]
  have hinner : ∀ j : Fin (n + 3),
      simplicialFace B (n + 1) j (((-1 : ℤ) ^ (n + 1)) •
          ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • simplicialFace B n i f) v =
        ((-1 : ℤ) ^ (n + 1)) • ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) •
          ((simplicialFace B (n + 1) j).comp (simplicialFace B n i)) f v := by
    intro j
    rw [map_zsmul, map_sum, smul_apply, sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_zsmul, smul_apply, LinearMap.comp_apply]
  simp_rw [hinner]
  suffices h :
      ∑ j : Fin (n + 3), ∑ i : Fin (n + 2),
        (((-1 : ℤ) ^ (j : ℕ)) * ((-1 : ℤ) ^ (i : ℕ))) •
          ((simplicialFace B (n + 1) j).comp (simplicialFace B n i)) f v = 0 by
    have hre :
        ((-1 : ℤ) ^ (n + 1 + 1)) • ∑ j : Fin (n + 3), ((-1 : ℤ) ^ (j : ℕ)) •
            ((-1 : ℤ) ^ (n + 1)) • ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) •
              ((simplicialFace B (n + 1) j).comp (simplicialFace B n i)) f v =
          (((-1 : ℤ) ^ (n + 1 + 1)) * ((-1 : ℤ) ^ (n + 1))) •
            ∑ j : Fin (n + 3), ∑ i : Fin (n + 2),
              (((-1 : ℤ) ^ (j : ℕ)) * ((-1 : ℤ) ^ (i : ℕ))) •
                ((simplicialFace B (n + 1) j).comp (simplicialFace B n i)) f v := by
      simp_rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [smul_smul]
      congr 1
      ring
    rw [hre, h, smul_zero]
  let S₁ : Finset (Fin (n + 3) × Fin (n + 2)) :=
    Finset.univ.filter (fun p ↦ (p.1 : ℕ) ≤ (p.2 : ℕ))
  let S₂ : Finset (Fin (n + 3) × Fin (n + 2)) :=
    Finset.univ.filter (fun p ↦ (p.2 : ℕ) < (p.1 : ℕ))
  have hpart :
      (Finset.univ : Finset (Fin (n + 3) × Fin (n + 2))) = S₁ ∪ S₂ := by
    ext p; simp only [S₁, S₂, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and]
    exact iff_true_intro (le_or_gt (p.1 : ℕ) (p.2 : ℕ)) |>.symm
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [S₁, S₂, Finset.mem_filter] at h1 h2; omega
  rw [← Finset.sum_product',
    show (Finset.univ : Finset (Fin (n + 3))) ×ˢ Finset.univ = Finset.univ from
      Finset.univ_product_univ,
    hpart, Finset.sum_union hdisj]
  have hbij :
      ∑ p ∈ S₁, (((-1 : ℤ) ^ (p.1 : ℕ)) * ((-1 : ℤ) ^ (p.2 : ℕ))) •
          ((simplicialFace B (n + 1) p.1).comp (simplicialFace B n p.2)) f v =
        - ∑ p ∈ S₂, (((-1 : ℤ) ^ (p.1 : ℕ)) * ((-1 : ℤ) ^ (p.2 : ℕ))) •
            ((simplicialFace B (n + 1) p.1).comp (simplicialFace B n p.2)) f v := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun p hp ↦ (p.2.succ, ⟨(p.1 : ℕ), by
        simp only [S₁, Finset.mem_filter] at hp; omega⟩)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simp only [Fin.val_succ]; omega
    · intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨h2, h1⟩ := Prod.mk.inj heq
      ext
      · exact by simpa using congrArg Fin.val h1
      · exact congrArg Fin.val (Fin.succ_injective _ h2)
    · intro q hq
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨(⟨(q.2 : ℕ), by omega⟩, ⟨(q.1 : ℕ) - 1, by omega⟩), ?_, ?_⟩
      · simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · ext <;> simp; omega
    · intro p hp
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      let a : Fin (n + 2) := ⟨(p.1 : ℕ), by omega⟩
      have ha_eq : p.1 = a.castSucc := Fin.ext rfl
      have hlt : (a : ℕ) < (p.2.succ : ℕ) := by dsimp [a]; simp; omega
      have hcomm := simplicialFace_comp_eq_of_le B n a p.2.succ hlt
      have hb_eq : (⟨(p.2.succ : ℕ) - 1, by omega⟩ : Fin (n + 2)) = p.2 := Fin.ext (by simp)
      rw [hb_eq, ← ha_eq] at hcomm
      have hval := LinearMap.congr_fun hcomm f
      have hvalv := MultilinearMap.congr_fun hval v
      rw [← hvalv]
      have hsign : ((-1 : ℤ) ^ (p.1 : ℕ)) * ((-1 : ℤ) ^ (p.2 : ℕ)) =
          - (((-1 : ℤ) ^ (p.2.succ : ℕ)) * ((-1 : ℤ) ^ (p.1 : ℕ))) := by
        simp only [Fin.val_succ, pow_succ, mul_neg, mul_one]; ring
      rw [hsign, neg_smul]
  rw [hbij, neg_add_cancel]

end Differential

section CohomologyModules

variable [IsScalarTower k A A] [SMulCommClass k A A]

/-- Space of Hochschild $n$-cocycles $Z^n(A, M) = \ker(\delta_{\mathrm{Hoch}}^n)$. -/
def hochschildCocycles (B : RotaBaxter.Bimodule k A M) (n : ℕ) :
    Submodule k (HochschildCochain k A M n) :=
  LinearMap.ker (hochschildDiff B n)

/-- Space of Hochschild $n$-coboundaries $B^n(A, M)$ ($0$ for $n = 0$, and
$\mathrm{im}(\delta_{\mathrm{Hoch}}^{n-1})$ for $n \ge 1$). -/
def hochschildCoboundaries (B : RotaBaxter.Bimodule k A M) :
    (n : ℕ) → Submodule k (HochschildCochain k A M n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (hochschildDiff B n)

lemma hochschildCoboundaries_le_cocycles (B : RotaBaxter.Bimodule k A M) (n : ℕ) :
    hochschildCoboundaries B n ≤ hochschildCocycles B n := by
  cases n with
  | zero => exact bot_le
  | succ m =>
    intro x hx
    rcases hx with ⟨y, rfl⟩
    change hochschildDiff B (m + 1) (hochschildDiff B m y) = 0
    exact LinearMap.congr_fun (hochschildDiff_comp_self B m) y

/-- The $n$-th Hochschild cohomology module $H^n(A, M) = Z^n(A, M) / B^n(A, M)$. -/
abbrev HochschildCohomology (B : RotaBaxter.Bimodule k A M) (n : ℕ) : Type _ :=
  hochschildCocycles B n ⧸ (hochschildCoboundaries B n).comap (hochschildCocycles B n).subtype

end CohomologyModules

end HochschildComplex

section InducedHochschildAndPsiMap

variable {k A M₀ : Type*} [CommRing k] [NonUnitalRing A] [Module k A]
  [AddCommGroup M₀] [Module k M₀] {κ : k}

section InducedDiff

variable [IsScalarTower k A A] [SMulCommClass k A A]

/-- The $n$-th Hochschild cochain module $C^n(A_R, \widetilde{M})$ of the induced algebra $A_R$
with coefficients in $\widetilde{M}$, carried on `(Fin n → InducedAlgebra R) →ₘₗ[k] M₀` and
canonically linearly equivalent to `HochschildCochain k A M₀ n` via `toInduced R`. -/
abbrev InducedHochschildCochain (R : ModifiedRotaBaxterOp κ A) (n : ℕ) : Type _ :=
  HochschildCochain k (InducedAlgebra R) M₀ n

/-- Canonical $k$-linear equivalence $C^n(A_R, \widetilde{M}) \simeq_k \mathrm{Hom}_k(A^{\otimes n},
M)$. -/
def inducedCochainEquiv (R : ModifiedRotaBaxterOp κ A) (n : ℕ) :
    InducedHochschildCochain (k := k) (A := A) (M₀ := M₀) R n ≃ₗ[k]
      HochschildCochain k A M₀ n :=
  LinearEquiv.multilinearMapCongrLeft (fun _ ↦ toInduced R)

@[simp, grind =]
lemma inducedCochainEquiv_apply (R : ModifiedRotaBaxterOp κ A) {n : ℕ}
    (f : InducedHochschildCochain (k := k) (A := A) (M₀ := M₀) R n) (v : Fin n → A) :
    inducedCochainEquiv R n f v = f (fun i ↦ toInduced R (v i)) := rfl

@[simp, grind =]
lemma inducedCochainEquiv_symm_apply (R : ModifiedRotaBaxterOp κ A) {n : ℕ}
    (f : HochschildCochain k A M₀ n) (v : Fin n → InducedAlgebra R) :
    (inducedCochainEquiv (M₀ := M₀) R n).symm f v = f (fun i ↦ (toInduced R).symm (v i)) := rfl

/-- The Hochschild coboundary operator $\widetilde{\delta}_{\mathrm{Hoch}} : C^n(A, M) \to_k
C^{n+1}(A, M)$ induced by the algebra $A_R$ and bimodule $\widetilde{M}$. -/
def inducedHochschildDiff (R : ModifiedRotaBaxterOp κ A)
    (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀) (n : ℕ) :
    HochschildCochain k A M₀ n →ₗ[k] HochschildCochain k A M₀ (n + 1) :=
  (inducedCochainEquiv R (n + 1)).toLinearMap.comp
    ((hochschildDiff (M.inducedBimoduleTilde R) n).comp (inducedCochainEquiv R n).symm.toLinearMap)

lemma inducedHochschildDiff_apply (R : ModifiedRotaBaxterOp κ A)
    (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀) (n : ℕ)
    (f : HochschildCochain k A M₀ n) (v : Fin (n + 1) → A) :
    inducedHochschildDiff R M n f v =
      ((-1 : ℤ) ^ (n + 1)) • (M.lsmul (R (v 0)) (f (Fin.tail v)) -
          M.op (M.lsmul (v 0) (f (Fin.tail v)))) +
        (M.rsmul (f (Fin.init v)) (R (v (Fin.last n))) -
          M.op (M.rsmul (f (Fin.init v)) (v (Fin.last n)))) +
        ∑ i : Fin n, ((-1 : ℤ) ^ ((i : ℕ) + n + 2)) •
          f (fun j ↦ if (j : ℕ) < i then v j.castSucc
            else if j = i then R (v i.castSucc) * v i.succ + v i.castSucc * R (v i.succ)
            else v j.succ) := by
  change (inducedCochainEquiv R (n + 1))
    ((hochschildDiff (M.inducedBimoduleTilde R) n)
      ((inducedCochainEquiv (M₀ := M₀) R n).symm f)) v = _
  rw [inducedCochainEquiv_apply, hochschildDiff_apply]
  simp only [inducedCochainEquiv_symm_apply,
    ModifiedRotaBaxterBimodule.inducedBimoduleTilde_lsmul_apply,
    ModifiedRotaBaxterBimodule.inducedBimoduleTilde_rsmul_apply, toInduced_symm_toInduced]
  congr 1

/-- $\widetilde{\delta}_{\mathrm{Hoch}}$ squares to zero in every degree. -/
theorem inducedHochschildDiff_comp_self (R : ModifiedRotaBaxterOp κ A)
    (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀) (n : ℕ) :
    (inducedHochschildDiff R M (n + 1)).comp (inducedHochschildDiff R M n) = 0 := by
  ext f v
  rw [LinearMap.comp_apply, LinearMap.zero_apply, zero_apply]
  have hc := LinearMap.congr_fun (hochschildDiff_comp_self (M.inducedBimoduleTilde R) n)
    ((inducedCochainEquiv (M₀ := M₀) R n).symm f)
  rw [LinearMap.comp_apply, LinearMap.zero_apply] at hc
  have hinner : (inducedCochainEquiv (M₀ := M₀) R (n + 1)).symm
      (inducedHochschildDiff R M n f) =
      (hochschildDiff (M.inducedBimoduleTilde R) n)
        ((inducedCochainEquiv (M₀ := M₀) R n).symm f) := by
    change (inducedCochainEquiv (M₀ := M₀) R (n + 1)).symm
      ((inducedCochainEquiv (M₀ := M₀) R (n + 1)) _) = _
    exact (inducedCochainEquiv (M₀ := M₀) R (n + 1)).symm_apply_apply _
  change (inducedCochainEquiv R (n + 2))
      ((hochschildDiff (M.inducedBimoduleTilde R) (n + 1))
        ((inducedCochainEquiv (M₀ := M₀) R (n + 1)).symm (inducedHochschildDiff R M n f))) v = 0
  rw [hinner, hc, map_zero]; rfl

@[simp]
lemma inducedHochschildDiff_zero_apply (R : ModifiedRotaBaxterOp κ A)
    (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀)
    (f : HochschildCochain k A M₀ 0) (v : Fin 1 → A) :
    inducedHochschildDiff R M 0 f v =
      (M.rsmul (f 0) (R (v 0)) - M.op (M.rsmul (f 0) (v 0))) -
        (M.lsmul (R (v 0)) (f 0) - M.op (M.lsmul (v 0) (f 0))) := by
  rw [inducedHochschildDiff_apply]
  simp only [zero_add, pow_one, neg_smul, one_smul, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero]
  have ht : Fin.tail v = 0 := Subsingleton.elim _ _
  have hi : Fin.init v = 0 := Subsingleton.elim _ _
  have hl : Fin.last 0 = (0 : Fin 1) := rfl
  rw [ht, hi, hl]; abel

@[simp]
lemma inducedHochschildDiff_one_apply (R : ModifiedRotaBaxterOp κ A)
    (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀)
    (f : HochschildCochain k A M₀ 1) (a b : A) :
    inducedHochschildDiff R M 1 f ![a, b] =
      M.lsmul (R a) (f (fun _ ↦ b)) - M.op (M.lsmul a (f (fun _ ↦ b))) +
        (M.rsmul (f (fun _ ↦ a)) (R b) - M.op (M.rsmul (f (fun _ ↦ a)) b)) -
        f (fun _ ↦ R a * b + a * R b) := by
  rw [inducedHochschildDiff_apply]
  have hu : (Finset.univ : Finset (Fin 1)) = {0} := by
    ext x; fin_cases x; simp
  have hv0 : ![a, b] 0 = a := rfl
  have hvl : ![a, b] (Fin.last 1) = b := rfl
  have htail : Fin.tail ![a, b] = fun _ ↦ b := by ext i; fin_cases i; rfl
  have hinit : Fin.init ![a, b] = fun _ ↦ a := by ext i; fin_cases i; rfl
  have hmid : (fun j : Fin 1 ↦ if (j : ℕ) < 0 then ![a, b] j.castSucc
      else if j = 0 then
        R (![a, b] (0 : Fin 1).castSucc) * ![a, b] (0 : Fin 1).succ +
          ![a, b] (0 : Fin 1).castSucc * R (![a, b] (0 : Fin 1).succ)
      else ![a, b] j.succ) = fun _ ↦ R a * b + a * R b := by
    ext j; fin_cases j; rfl
  rw [hu, Finset.sum_singleton, hv0, hvl, htail, hinit]
  simp only [Fin.val_zero, zero_add]
  have h2 : (-1 : ℤ) ^ (1 + 1) = 1 := by norm_num
  have h3 : (-1 : ℤ) ^ (1 + 2) = -1 := by norm_num
  change ((-1 : ℤ) ^ (1 + 1)) • (M.lsmul (R a) (f (fun _ ↦ b)) - M.op (M.lsmul a (f (fun _ ↦ b)))) +
      (M.rsmul (f (fun _ ↦ a)) (R b) - M.op (M.rsmul (f (fun _ ↦ a)) b)) +
      ((-1 : ℤ) ^ (1 + 2)) • f _ = _
  rw [hmid, h2, h3]; simp only [one_smul, neg_smul]; abel

end InducedDiff

/-! #### The cochain morphism $\Psi^n : C^n(A, M) \to_k C^n(A_R, \widetilde{M})$ -/

/-- Auxiliary tuple substitution: on `s : Finset (Fin n)` keep `v i` untouched for `i ∈ s` and
apply `R` to `v i` for `i ∉ s`. -/
def substBySubset {n : ℕ} (R : A →ₗ[k] A) (s : Finset (Fin n)) (v : Fin n → A) (i : Fin n) : A :=
  if i ∈ s then v i else R (v i)

/-- Multilinear pull-back of `f : HochschildCochain k A M₀ n` along `substBySubset R s`. -/
def compSubstBySubset {n : ℕ} (R : A →ₗ[k] A) (s : Finset (Fin n)) :
    HochschildCochain k A M₀ n →ₗ[k] HochschildCochain k A M₀ n :=
  MultilinearMap.compLinearMapₗ (fun i ↦ if i ∈ s then LinearMap.id else R)

@[simp, grind =]
lemma compSubstBySubset_apply {n : ℕ} (R : A →ₗ[k] A) (s : Finset (Fin n))
    (f : HochschildCochain k A M₀ n) (v : Fin n → A) :
    compSubstBySubset (M₀ := M₀) R s f v = f (substBySubset R s v) := by
  simp only [compSubstBySubset, MultilinearMap.compLinearMapₗ_apply,
    MultilinearMap.compLinearMap_apply]
  congr 1; ext i; simp only [substBySubset]; split_ifs <;> rfl

/-- The cochain morphism $\Psi^n : C^n(A, M) \to_k C^n(A_R, \widetilde{M})$:
$$\Psi^n(f)(a_1, \dots, a_n) =
\sum_{\substack{I \subseteq \{1,\dots,n\} \\ |I| \text{ even}}} (-\kappa)^{|I|/2}
f(\dots, a_{i_1}, \dots, a_{i_r}, \dots) -
\sum_{\substack{I \subseteq \{1,\dots,n\} \\ |I| \text{ odd}}} (-\kappa)^{(|I|-1)/2}
S\bigl(f(\dots, a_{i_1}, \dots, a_{i_r}, \dots)\bigr),$$
where $a_j$ is kept un-acted for $j \in I$ and replaced by $R(a_j)$ for $j \notin I$.
At $n = 0$, $\Psi^0 = \mathrm{id}_M$. -/
def psiMap (R : ModifiedRotaBaxterOp κ A)
    (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀) (n : ℕ) :
    HochschildCochain k A M₀ n →ₗ[k] HochschildCochain k A M₀ n :=
  ∑ s : Finset (Fin n),
    if Even s.card then
      (((-κ) ^ (s.card / 2)) • compSubstBySubset R.toLinearMap s)
    else
      (-((-κ) ^ ((s.card - 1) / 2))) •
        ((LinearMap.compMultilinearMapₗ k M.op).comp (compSubstBySubset R.toLinearMap s))

lemma psiMap_apply (R : ModifiedRotaBaxterOp κ A)
    (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀) (n : ℕ)
    (f : HochschildCochain k A M₀ n) (v : Fin n → A) :
    psiMap R M n f v =
      ∑ s : Finset (Fin n),
        if Even s.card then
          (-κ) ^ (s.card / 2) • f (substBySubset R.toLinearMap s v)
        else
          -((-κ) ^ ((s.card - 1) / 2) • M.op (f (substBySubset R.toLinearMap s v))) := by
  simp only [psiMap, LinearMap.sum_apply, sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs <;> simp [neg_smul]

@[simp]
lemma psiMap_zero_apply (R : ModifiedRotaBaxterOp κ A)
    (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀)
    (f : HochschildCochain k A M₀ 0) (v : Fin 0 → A) :
    psiMap R M 0 f v = f v := by
  rw [psiMap_apply]
  have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
    ext s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Finset.eq_empty_of_isEmpty s
  rw [huniv, Finset.sum_singleton]
  have hzero : substBySubset R.toLinearMap ∅ v = v := by
    ext i; exact i.elim0
  rw [hzero]
  simp only [Finset.card_empty, Nat.zero_div, pow_zero, one_smul]
  split_ifs with h
  · exact MultilinearMap.congr_arg f rfl
  · exact absurd (by decide : Even 0) h

@[simp]
lemma psiMap_one_apply (R : ModifiedRotaBaxterOp κ A)
    (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀)
    (f : HochschildCochain k A M₀ 1) (a : A) :
    psiMap R M 1 f (fun _ ↦ a) = f (fun _ ↦ R a) - M.op (f (fun _ ↦ a)) := by
  rw [psiMap_apply]
  have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by
    ext s; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h0 : (0 : Fin 1) ∈ s
    · right; ext x; fin_cases x; simp [h0]
    · left; ext x; fin_cases x; simp [h0]
  rw [huniv, Finset.sum_pair (by simp)]
  have hsub0 : substBySubset R.toLinearMap ∅ (fun _ : Fin 1 ↦ a) = fun _ ↦ R a := by
    ext i; simp [substBySubset]
  have hsub1 : substBySubset R.toLinearMap {0} (fun _ : Fin 1 ↦ a) = fun _ ↦ a := by
    ext i; fin_cases i; simp [substBySubset]
  rw [hsub0, hsub1]
  simp only [Finset.card_empty, Nat.zero_div, pow_zero, one_smul, Finset.card_singleton,
    Nat.sub_self]
  have he0 : Even (0 : ℕ) := by decide
  have ho1 : ¬ Even (1 : ℕ) := by decide
  simp only [he0, ho1, ↓reduceIte]
  abel

@[simp]
lemma psiMap_two_apply (R : ModifiedRotaBaxterOp κ A)
    (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀)
    (f : HochschildCochain k A M₀ 2) (a b : A) :
    psiMap R M 2 f ![a, b] =
      f ![R a, R b] - M.op (f ![a, R b] + f ![R a, b]) - κ • f ![a, b] := by
  rw [psiMap_apply]
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by
    ext s; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s
    · right; right; right; ext x; fin_cases x <;> simp [h0, h1]
    · right; left; ext x; fin_cases x <;> simp [h0, h1]
    · right; right; left; ext x; fin_cases x <;> simp [h0, h1]
    · left; ext x; fin_cases x <;> simp [h0, h1]
  have hne0 : (∅ : Finset (Fin 2)) ∉ ({({0} : Finset (Fin 2)), {1}, {0, 1}} : Finset _) := by
    simp [Finset.ext_iff]
  have hne1 : ({0} : Finset (Fin 2)) ∉ ({({1} : Finset (Fin 2)), {0, 1}} : Finset _) := by
    simp [Finset.ext_iff]
  have hne2 : ({1} : Finset (Fin 2)) ∉ ({({0, 1} : Finset (Fin 2))} : Finset _) := by
    simp [Finset.ext_iff]
  rw [huniv, Finset.sum_insert hne0, Finset.sum_insert hne1, Finset.sum_insert hne2,
    Finset.sum_singleton]
  have hs0 : substBySubset R.toLinearMap ∅ ![a, b] = ![R a, R b] := by
    ext i; fin_cases i <;> simp [substBySubset]
  have hs1 : substBySubset R.toLinearMap {0} ![a, b] = ![a, R b] := by
    ext i; fin_cases i <;> simp [substBySubset]
  have hs2 : substBySubset R.toLinearMap {1} ![a, b] = ![R a, b] := by
    ext i; fin_cases i <;> simp [substBySubset]
  have hs3 : substBySubset R.toLinearMap {0, 1} ![a, b] = ![a, b] := by
    ext i; fin_cases i <;> simp [substBySubset]
  have hc2 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
  rw [hs0, hs1, hs2, hs3, hc2]
  simp only [Finset.card_empty, Nat.zero_div, pow_zero, one_smul, Finset.card_singleton,
    Nat.sub_self, Nat.div_self zero_lt_two, pow_one, neg_smul, map_add]
  have he0 : Even (0 : ℕ) := by decide
  have ho1 : ¬ Even (1 : ℕ) := by decide
  have he2 : Even (2 : ℕ) := by decide
  simp only [he0, ho1, he2, ↓reduceIte]
  abel

end InducedHochschildAndPsiMap

end Papers.arxiv_2207_02273
