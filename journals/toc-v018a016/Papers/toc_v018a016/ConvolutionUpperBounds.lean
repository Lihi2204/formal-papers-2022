module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Per Austrin, Petteri Kaski, and Kaie Kubjas,
   "Tensor Network Complexity of Multilinear Maps", toc-v018a016, DOI:
   https://doi.org/10.4086/toc.2022.v018a016. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.toc_v018a016.AlgebraicUpperBounds

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Group and Semigroup Algebra Products (§5.5–§5.6, Lemma 5.10)

This module formalizes the bilinear convolution upper bounds of Sections 5.5 and 5.6 of Per Austrin,
Petteri Kaski, and Kaie Kubjas, *Tensor Network Complexity of Multilinear Maps* (Theory of
Computing, 2022, doi:10.4086/toc.2022.v018a016):

* **Unified transform-convolution builder**: `bitBilinearMap`, `transformConvCore`,
  `bitBilinearMap_upper_of_transform`.
* **Lemma 5.10 (`lemma_5_10_groupAlg_cyclic`, `lemma_5_10_groupAlg_elemAbelian`)**: group algebra
  products on `F[ℤ_{2^k}]` (linked to `Cslib.cyclicConv`) and `F[ℤ_2^k]` in `O(2^k k)` operations
  whenever `IsUnit (2 : F)`.
* **Semigroup algebra products (§5.6)**: `semigroup_inter_product` and `semigroup_union_product`
  on `F[({0,1}^k, ∩)]` and `F[({0,1}^k, ∪)]` in `O(2^k k)` operations.
-/

public section

namespace Papers.toc_v018a016

open scoped BigOperators HyperTensorNetwork SocketedMap
open Cslib.Circuits.Frontier.Carving

/-! ### Bilinear convolution maps on `k`-bit vectors -/

/-- Any bilinear convolution map on `k`-bit vectors `(Fin k → Bool)` of the form
`h(z) = ∑_{op x y = z} f(x) * g(y)` (equation (3.6)). -/
@[expose] noncomputable def bitBilinearMap (F : Type*) [CommRing F] (k : ℕ) (hk : 0 < k)
    (op : (Fin k → Bool) → (Fin k → Bool) → (Fin k → Bool)) : SocketedMap.{0} F :=
  @SocketedMap.ofHatTensor F _ 2 (by decide)
    (fun _ => Fin k) inferInstance inferInstance (fun _ => ⟨⟨0, hk⟩⟩)
    (Fin k) inferInstance inferInstance
    (fun _ _ => Bool) inferInstance inferInstance (fun _ _ => ⟨false⟩)
    (fun _ => Bool) inferInstance inferInstance (fun _ => ⟨false⟩)
    fun j j' => if op (j 0) (j 1) = j' then 1 else 0

/-- Fine-grained tensor of `bitBilinearMap`. -/
theorem hatTensor_bitBilinearMap {F : Type*} [CommRing F] {k : ℕ} (hk : 0 < k)
    (op : (Fin k → Bool) → (Fin k → Bool) → (Fin k → Bool))
    (j : ∀ _ : Fin 2, Position (Fin k) (fun _ => Bool)) (j' : Position (Fin k) (fun _ => Bool)) :
    (bitBilinearMap F k hk op).hatTensor ((bitBilinearMap F k hk op).combinePos j j') =
      if op (j 0) (j 1) = j' then 1 else 0 := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact SocketedMap.hatTensor_ofHatTensor _ j j'

/-- `bitBilinearMap` evaluates the semigroup/group algebra convolution product
`h(z) = ∑_{op x y = z} f(x) * g(y)` (equation (3.6)). -/
theorem bitBilinearMap_apply {F : Type*} [CommRing F] {k : ℕ} (hk : 0 < k)
    (op : (Fin k → Bool) → (Fin k → Bool) → (Fin k → Bool))
    (f g : (Fin k → Bool) → F) (z : Fin k → Bool) :
    (bitBilinearMap F k hk op).map (fun s x => match s with | ⟨0, _⟩ => f x | ⟨_ + 1, _⟩ => g x) z =
      ∑ x : Fin k → Bool, ∑ y : Fin k → Bool, if op x y = z then f x * g y else 0 := by
  classical
  change (∑ j : (∀ _ : Fin 2, Position (Fin k) (fun _ => Bool)),
      (if op (j 0) (j 1) = z then (1 : F) else 0) *
        ∏ s : Fin 2, (match s with | ⟨0, _⟩ => f (j s) | ⟨_ + 1, _⟩ => g (j s))) = _
  let e : ((Fin k → Bool) × (Fin k → Bool)) ≃
      (∀ _ : Fin 2, Position (Fin k) (fun _ => Bool)) :=
    { toFun := fun p s => match s with | ⟨0, _⟩ => p.1 | ⟨_ + 1, _⟩ => p.2
      invFun := fun j => (j 0, j 1)
      left_inv := fun _ => rfl
      right_inv := fun j => funext fun s => by fin_cases s <;> rfl }
  rw [← Fintype.sum_equiv e _ _ fun _ => rfl, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_two]
  split_ifs <;> ring

/-- Cyclic addition on `k`-bit vectors representing `ℤ_{2^k}` under `bitsEquiv k`. -/
@[expose] def bitsAddCyclic (k : ℕ) (x y : Fin k → Bool) : Fin k → Bool :=
  (bitsEquiv k).symm (bitsEquiv k x + bitsEquiv k y)

/-- Pointwise XOR on `k`-bit vectors representing `ℤ_2^k`. -/
@[expose] def bitsXor (k : ℕ) (x y : Fin k → Bool) : Fin k → Bool :=
  fun i => xor (x i) (y i)

/-- Pointwise intersection on `k`-bit vectors representing `({0,1}^k, ∩)`. -/
@[expose] def bitsAnd (k : ℕ) (x y : Fin k → Bool) : Fin k → Bool :=
  fun i => x i && y i

/-- Pointwise union on `k`-bit vectors representing `({0,1}^k, ∪)`. -/
@[expose] def bitsOr (k : ℕ) (x y : Fin k → Bool) : Fin k → Bool :=
  fun i => x i || y i

/-- `bitBilinearMap F k hk (bitsAddCyclic k)` evaluates `Cslib.cyclicConv` under `bitsEquiv k`. -/
theorem bitBilinearMap_cyclic_eq_cslib_cyclicConv {F : Type*} [CommRing F] {k : ℕ} (hk : 0 < k)
    (f g : Fin (2 ^ k) → F) (z : Fin k → Bool) :
    (bitBilinearMap F k hk (bitsAddCyclic k)).map
        (fun s x => match s with
          | ⟨0, _⟩ => f (bitsEquiv k x)
          | ⟨_ + 1, _⟩ => g (bitsEquiv k x)) z =
      Cslib.cyclicConv f g (bitsEquiv k z) := by
  classical
  have h1 := bitBilinearMap_apply hk (bitsAddCyclic k)
    (fun x => f (bitsEquiv k x)) (fun x => g (bitsEquiv k x)) z
  refine h1.trans ?_
  change (∑ x : Fin k → Bool, ∑ y : Fin k → Bool,
      if bitsAddCyclic k x y = z then f (bitsEquiv k x) * g (bitsEquiv k y) else 0) =
    ∑ a : Fin (2 ^ k), f a * g (bitsEquiv k z - a)
  rw [Fintype.sum_equiv (bitsEquiv k) _ (fun a => ∑ y : Fin k → Bool,
    if bitsAddCyclic k ((bitsEquiv k).symm a) y = z then
      f a * g (bitsEquiv k y) else 0) (fun x => by simp)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_equiv (bitsEquiv k) _ (fun b =>
    if a + b = bitsEquiv k z then f a * g b else 0) (fun y => by
      simp only [bitsAddCyclic, Equiv.apply_symm_apply]
      have hiff : (bitsEquiv k).symm (a + bitsEquiv k y) = z ↔ a + bitsEquiv k y = bitsEquiv k z :=
        (bitsEquiv k).symm_apply_eq
      by_cases h : a + bitsEquiv k y = bitsEquiv k z
      · simp [h]
      · simp [mt hiff.mp h, h])]
  rw [Finset.sum_eq_single (bitsEquiv k z - a)]
  · simp
  · intro b _ hne
    have hneq : a + b ≠ bitsEquiv k z := fun h => hne (by rw [← h]; abel)
    simp [hneq]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-! ### Unified 3-copy transform-convolution network -/

/-- Unified 3-copy transform-convolution core network:
- `inl (inl v)`: forward transform copy 0 (input modes `inl (0, i)` to freq modes `inr (inl s)`),
- `inl (inr v)`: forward transform copy 1 (input modes `inl (1, i)` to freq modes `inr (inl s)`),
- `inr v`: inverse transform (freq modes `inr (inl s)` to output modes `inr (inr i)`),
with an optional scalar `scale : F` folded into vertex `inr (inl 0)` of the inverse transform. -/
@[expose] noncomputable def transformConvCore (F : Type*) [CommRing F] (k : ℕ) (hk : 0 < k)
    (fwdB invB : Fin k → Bool → Bool → F)
    (fwdTw invTw : Fin k → (Fin k → Bool) → Bool → F) (scale : F) :
    HyperTensorNetwork.{0} F where
  V := ((Fin k ⊕ Fin k) ⊕ (Fin k ⊕ Fin k)) ⊕ (Fin k ⊕ Fin k)
  E := (Fin 2 × Fin k) ⊕ (Fin k ⊕ Fin k)
  fintypeV := inferInstance
  decEqV := inferInstance
  fintypeE := inferInstance
  decEqE := inferInstance
  inc v e :=
    match v, e with
    | .inl (.inl (.inl s)), .inl (u, i) => u = 0 ∧ i.1 = k - 1 - s.1
    | .inl (.inl (.inl s)), .inr (.inl s') => s = s'
    | .inl (.inl (.inr s)), .inl (u, i) => u = 0 ∧ i.1 < k - 1 - s.1
    | .inl (.inl (.inr s)), .inr (.inl s') => s = s'
    | .inl (.inr (.inl s)), .inl (u, i) => u = 1 ∧ i.1 = k - 1 - s.1
    | .inl (.inr (.inl s)), .inr (.inl s') => s = s'
    | .inl (.inr (.inr s)), .inl (u, i) => u = 1 ∧ i.1 < k - 1 - s.1
    | .inl (.inr (.inr s)), .inr (.inl s') => s = s'
    | .inr (.inl s), .inr (.inl i) => i.1 = k - 1 - s.1
    | .inr (.inl s), .inr (.inr s') => s = s'
    | .inr (.inr s), .inr (.inl i) => i.1 < k - 1 - s.1
    | .inr (.inr s), .inr (.inr s') => s = s'
    | _, _ => False
  decInc v e :=
    match v, e with
    | .inl (.inl (.inl s)), .inl (u, i) => inferInstanceAs (Decidable (u = 0 ∧ i.1 = k - 1 - s.1))
    | .inl (.inl (.inl s)), .inr (.inl s') => inferInstanceAs (Decidable (s = s'))
    | .inl (.inl (.inr s)), .inl (u, i) => inferInstanceAs (Decidable (u = 0 ∧ i.1 < k - 1 - s.1))
    | .inl (.inl (.inr s)), .inr (.inl s') => inferInstanceAs (Decidable (s = s'))
    | .inl (.inr (.inl s)), .inl (u, i) => inferInstanceAs (Decidable (u = 1 ∧ i.1 = k - 1 - s.1))
    | .inl (.inr (.inl s)), .inr (.inl s') => inferInstanceAs (Decidable (s = s'))
    | .inl (.inr (.inr s)), .inl (u, i) => inferInstanceAs (Decidable (u = 1 ∧ i.1 < k - 1 - s.1))
    | .inl (.inr (.inr s)), .inr (.inl s') => inferInstanceAs (Decidable (s = s'))
    | .inr (.inl s), .inr (.inl i) => inferInstanceAs (Decidable (i.1 = k - 1 - s.1))
    | .inr (.inl s), .inr (.inr s') => inferInstanceAs (Decidable (s = s'))
    | .inr (.inr s), .inr (.inl i) => inferInstanceAs (Decidable (i.1 < k - 1 - s.1))
    | .inr (.inr s), .inr (.inr s') => inferInstanceAs (Decidable (s = s'))
    | .inl (.inl (.inl _)), .inr (.inr _) => inferInstanceAs (Decidable False)
    | .inl (.inl (.inr _)), .inr (.inr _) => inferInstanceAs (Decidable False)
    | .inl (.inr (.inl _)), .inr (.inr _) => inferInstanceAs (Decidable False)
    | .inl (.inr (.inr _)), .inr (.inr _) => inferInstanceAs (Decidable False)
    | .inr (.inl _), .inl _ => inferInstanceAs (Decidable False)
    | .inr (.inr _), .inl _ => inferInstanceAs (Decidable False)
  boundary e :=
    match e with
    | .inl _ => True
    | .inr (.inl _) => False
    | .inr (.inr _) => True
  decBoundary e :=
    match e with
    | .inl _ => inferInstance
    | .inr (.inl _) => inferInstance
    | .inr (.inr _) => inferInstance
  nondeg e := by
    cases e with
    | inl ui =>
      rcases ui with ⟨u, i⟩
      fin_cases u
      · exact ⟨.inl (.inl (.inl ⟨k - 1 - i.1, by omega⟩)), ⟨rfl, by dsimp; omega⟩⟩
      · exact ⟨.inl (.inr (.inl ⟨k - 1 - i.1, by omega⟩)), ⟨rfl, by dsimp; omega⟩⟩
    | inr q =>
      cases q with
      | inl s => exact ⟨.inl (.inl (.inl s)), rfl⟩
      | inr s => exact ⟨.inr (.inl s), rfl⟩
  idx _ := Bool
  fintypeIdx _ := inferInstance
  decEqIdx _ := inferInstance
  nonemptyIdx _ := ⟨false⟩
  tensor v x :=
    match v with
    | .inl (.inl (.inl s)) =>
        fwdB s (x ⟨.inl (0, ⟨k - 1 - s.1, by omega⟩), ⟨rfl, rfl⟩⟩) (x ⟨.inr (.inl s), rfl⟩)
    | .inl (.inl (.inr s)) =>
        fwdTw s (fun i => if h : i.1 < k - 1 - s.1 then x ⟨.inl (0, i), ⟨rfl, h⟩⟩ else false)
          (x ⟨.inr (.inl s), rfl⟩)
    | .inl (.inr (.inl s)) =>
        fwdB s (x ⟨.inl (1, ⟨k - 1 - s.1, by omega⟩), ⟨rfl, rfl⟩⟩) (x ⟨.inr (.inl s), rfl⟩)
    | .inl (.inr (.inr s)) =>
        fwdTw s (fun i => if h : i.1 < k - 1 - s.1 then x ⟨.inl (1, i), ⟨rfl, h⟩⟩ else false)
          (x ⟨.inr (.inl s), rfl⟩)
    | .inr (.inl s) =>
        (if s = ⟨0, hk⟩ then scale else 1) *
          invB s (x ⟨.inr (.inl ⟨k - 1 - s.1, by omega⟩), rfl⟩) (x ⟨.inr (.inr s), rfl⟩)
    | .inr (.inr s) =>
        invTw s (fun i => if h : i.1 < k - 1 - s.1 then x ⟨.inr (.inl i), h⟩ else false)
          (x ⟨.inr (.inr s), rfl⟩)

/-- Exact realization of `bitBilinearMap F k hk op` via forward stage weights `(fwdB, fwdTw)` and
inverse stage weights `(invB, invTw)` with scalar `scale : F`. -/
@[expose] noncomputable def transformConvRealization (F : Type*) [CommRing F] (k : ℕ) (hk : 0 < k)
    (op : (Fin k → Bool) → (Fin k → Bool) → (Fin k → Bool))
    (fwdB invB : Fin k → Bool → Bool → F)
    (fwdTw invTw : Fin k → (Fin k → Bool) → Bool → F)
    (scale : F)
    (hfwdTw_dep : ∀ (s : Fin k) (a₁ a₂ : Fin k → Bool) (b : Bool),
      (∀ i : Fin k, i.1 < k - 1 - s.1 → a₁ i = a₂ i) → fwdTw s a₁ b = fwdTw s a₂ b)
    (hinvTw_dep : ∀ (s : Fin k) (a₁ a₂ : Fin k → Bool) (b : Bool),
      (∀ i : Fin k, i.1 < k - 1 - s.1 → a₁ i = a₂ i) → invTw s a₁ b = invTw s a₂ b)
    (hconv : ∀ a b z : Fin k → Bool,
      scale * (∑ c : Fin k → Bool,
        (∏ s : Fin k, fwdB s (a ⟨k - 1 - s.1, by omega⟩) (c s) * fwdTw s a (c s)) *
        (∏ s : Fin k, fwdB s (b ⟨k - 1 - s.1, by omega⟩) (c s) * fwdTw s b (c s)) *
        (∏ s : Fin k, invB s (c ⟨k - 1 - s.1, by omega⟩) (z s) * invTw s c (z s))) =
      if op a b = z then 1 else 0) :
    Realization (bitBilinearMap F k hk op) :=
  let core := transformConvCore F k hk fwdB invB fwdTw invTw scale
  let A := bitBilinearMap F k hk op
  { core := core
    boundaryEquiv :=
      { toFun := fun ⟨e, he⟩ => match e, he with
          | .inl (u, i), _ => .inl ⟨u, i⟩
          | .inr (.inr s), _ => .inr s
          | .inr (.inl _), he => False.elim he
        invFun := fun a => match a with
          | .inl ⟨u, i⟩ => ⟨.inl (u, i), True.intro⟩
          | .inr s => ⟨.inr (.inr s), True.intro⟩
        left_inv := fun ⟨e, he⟩ => match e, he with
          | .inl _, _ => rfl
          | .inr (.inr _), _ => rfl
          | .inr (.inl _), he => False.elim he
        right_inv := fun a => match a with
          | .inl ⟨_, _⟩ => rfl
          | .inr _ => rfl }
    idxEquiv := fun ⟨e, he⟩ => match e, he with
      | .inl _, _ => Equiv.refl Bool
      | .inr (.inr _), _ => Equiv.refl Bool
      | .inr (.inl _), he => False.elim he
    value_eq := fun x => by
      classical
      let aFn : Fin k → Bool := fun i => x (.inl ⟨(0 : Fin 2), i⟩)
      let bFn : Fin k → Bool := fun i => x (.inl ⟨(1 : Fin 2), i⟩)
      let zFn : Fin k → Bool := fun s => x (.inr s)
      let bPos : Position core.BoundaryMode (fun e => core.idx e.1) := fun ⟨e, he⟩ =>
        match e, he with
        | .inl (⟨0, _⟩, i), _ => aFn i
        | .inl (⟨_ + 1, _⟩, i), _ => bFn i
        | .inr (.inr s), _ => zFn s
        | .inr (.inl _), h => False.elim h
      refine (congrArg core.value (show _ = bPos from funext fun ⟨e, he⟩ => by
        cases e with
        | inl ui => rcases ui with ⟨u, i⟩; fin_cases u <;> rfl
        | inr q => cases q with | inl _ => exact False.elim he | inr _ => rfl)).trans ?_
      rw [core.value_eq_sum_prod]
      let eInt : (Fin k → Bool) ≃ Position core.InternalMode (fun e => core.idx e.1) :=
        { toFun := fun c ⟨e, he⟩ => match e, he with
            | .inr (.inl s), _ => c s
            | .inl _, he => False.elim (he True.intro)
            | .inr (.inr _), he => False.elim (he True.intro)
          invFun := fun y s => y ⟨.inr (.inl s), fun h => h⟩
          left_inv := fun _ => rfl
          right_inv := fun y => funext fun ⟨e, he⟩ => by
            cases e with
            | inl _ => exact False.elim (he True.intro)
            | inr q => cases q with | inl _ => rfl | inr _ => exact False.elim (he True.intro) }
      let _ := core.fintypeE
      let _ := core.fintypeIdx
      have hterm : ∀ c : Fin k → Bool,
          (∏ v : core.V, core.tensor v (fun e => core.combinePos bPos (eInt c) e.1)) =
          scale *
            ((∏ s : Fin k, fwdB s (aFn ⟨k - 1 - s.1, by omega⟩) (c s) * fwdTw s aFn (c s)) *
             (∏ s : Fin k, fwdB s (bFn ⟨k - 1 - s.1, by omega⟩) (c s) * fwdTw s bFn (c s)) *
             (∏ s : Fin k, invB s (c ⟨k - 1 - s.1, by omega⟩) (zFn s) * invTw s c (zFn s))) := by
        intro c
        let pos := core.combinePos bPos (eInt c)
        let posB : (Fin 2 × Fin k) ⊕ (Fin k ⊕ Fin k) → Bool := fun e => pos e
        have hp0 : ∀ i : Fin k, posB (.inl (0, i)) = aFn i := fun i => by
          dsimp only [posB, pos]
          rw [core.combinePos_of_boundary bPos _ (e := .inl (0, i)) True.intro]
        have hp1 : ∀ i : Fin k, posB (.inl (1, i)) = bFn i := fun i => by
          dsimp only [posB, pos]
          rw [core.combinePos_of_boundary bPos _ (e := .inl (1, i)) True.intro]
        have hpc : ∀ s : Fin k, posB (.inr (.inl s)) = c s := fun s => by
          dsimp only [posB, pos]
          rw [core.combinePos_of_not_boundary bPos _ (e := .inr (.inl s)) (fun h => h)]; rfl
        have hpz : ∀ s : Fin k, posB (.inr (.inr s)) = zFn s := fun s => by
          dsimp only [posB, pos]
          rw [core.combinePos_of_boundary bPos _ (e := .inr (.inr s)) True.intro]
        change (∏ v : ((Fin k ⊕ Fin k) ⊕ (Fin k ⊕ Fin k)) ⊕ (Fin k ⊕ Fin k),
          core.tensor v (fun e => pos e.1)) = _
        simp only [Fintype.prod_sum_type]
        have hA : (∏ s : Fin k, core.tensor (.inl (.inl (.inl s))) (fun e => pos e.1)) *
            (∏ s : Fin k, core.tensor (.inl (.inl (.inr s))) (fun e => pos e.1)) =
            ∏ s : Fin k, fwdB s (aFn ⟨k - 1 - s.1, by omega⟩) (c s) * fwdTw s aFn (c s) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun s _ => ?_
          change fwdB s (posB (.inl (0, ⟨k - 1 - s.1, by omega⟩))) (posB (.inr (.inl s))) *
            fwdTw s (fun i => if h : i.1 < k - 1 - s.1 then posB (.inl (0, i)) else false)
              (posB (.inr (.inl s))) = _
          rw [hp0 ⟨k - 1 - s.1, by omega⟩, hpc s]
          congr 1
          exact hfwdTw_dep s _ aFn (c s) fun i hi => by rw [dite_eq_left hi, hp0 i]
        have hB : (∏ s : Fin k, core.tensor (.inl (.inr (.inl s))) (fun e => pos e.1)) *
            (∏ s : Fin k, core.tensor (.inl (.inr (.inr s))) (fun e => pos e.1)) =
            ∏ s : Fin k, fwdB s (bFn ⟨k - 1 - s.1, by omega⟩) (c s) * fwdTw s bFn (c s) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun s _ => ?_
          change fwdB s (posB (.inl (1, ⟨k - 1 - s.1, by omega⟩))) (posB (.inr (.inl s))) *
            fwdTw s (fun i => if h : i.1 < k - 1 - s.1 then posB (.inl (1, i)) else false)
              (posB (.inr (.inl s))) = _
          rw [hp1 ⟨k - 1 - s.1, by omega⟩, hpc s]
          congr 1
          exact hfwdTw_dep s _ bFn (c s) fun i hi => by rw [dite_eq_left hi, hp1 i]
        have hI : (∏ s : Fin k, core.tensor (.inr (.inl s)) (fun e => pos e.1)) *
            (∏ s : Fin k, core.tensor (.inr (.inr s)) (fun e => pos e.1)) =
            scale * ∏ s : Fin k,
              invB s (c ⟨k - 1 - s.1, by omega⟩) (zFn s) * invTw s c (zFn s) := by
          rw [← Finset.prod_mul_distrib]
          have hsc : (∏ s : Fin k, if s = ⟨0, hk⟩ then scale else (1 : F)) = scale := by
            rw [Finset.prod_eq_single (⟨0, hk⟩ : Fin k)]
            · simp
            · intro s _ hne; simp [hne]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          rw [← hsc, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun s _ => ?_
          change ((if s = ⟨0, hk⟩ then scale else 1) *
              invB s (posB (.inr (.inl ⟨k - 1 - s.1, by omega⟩))) (posB (.inr (.inr s)))) *
            invTw s (fun i => if h : i.1 < k - 1 - s.1 then posB (.inr (.inl i)) else false)
              (posB (.inr (.inr s))) = _
          rw [hpc ⟨k - 1 - s.1, by omega⟩, hpz s]
          have htw := hinvTw_dep s
            (fun i => if h : i.1 < k - 1 - s.1 then posB (.inr (.inl i)) else false)
            c (zFn s) fun i hi => by rw [dite_eq_left hi, hpc i]
          rw [htw]; ring
        rw [hA, hB, hI]; ring
      have hsum_eq :
          (∑ y : Position core.InternalMode (fun e => core.idx e.1),
            ∏ v : core.V, core.tensor v (fun e => core.combinePos bPos y e.1)) =
          scale * ∑ c : Fin k → Bool,
            ((∏ s : Fin k, fwdB s (aFn ⟨k - 1 - s.1, by omega⟩) (c s) * fwdTw s aFn (c s)) *
             (∏ s : Fin k, fwdB s (bFn ⟨k - 1 - s.1, by omega⟩) (c s) * fwdTw s bFn (c s)) *
             (∏ s : Fin k, invB s (c ⟨k - 1 - s.1, by omega⟩) (zFn s) * invTw s c (zFn s))) := by
        rw [Finset.mul_sum]
        exact (Fintype.sum_equiv eInt _ _ fun c => (hterm c).symm).symm
      rw [hsum_eq, hconv aFn bFn zFn]
      let j : ∀ _ : Fin 2, Position (Fin k) (fun _ => Bool) := fun u i => x (.inl ⟨u, i⟩)
      let j' : Position (Fin k) (fun _ => Bool) := zFn
      have hx : x = A.combinePos j j' := by
        funext e; cases e with | inl q => rfl | inr s => rfl
      rw [hx]
      refine Eq.trans ?_ (hatTensor_bitBilinearMap hk op j j').symm
      by_cases hc : op aFn bFn = zFn
      · trans (1 : F)
        · exact ite_eq_left_iff.mpr fun h => absurd hc h
        · exact (ite_eq_left_iff.mpr fun h => absurd hc h).symm
      · trans (0 : F)
        · exact ite_eq_right_iff.mpr fun h => absurd h hc
        · exact (ite_eq_right_iff.mpr fun h => absurd h hc).symm }

/-- Unified theorem: any `bitBilinearMap F k hk op` factored through forward stage weights
`(fwdB, fwdTw)` and inverse stage weights `(invB, invTw)` with scalar `scale : F` admits a
loopless tensor network execution with `execTreeCost ≤ 2^{k+1}`, `R.cost ≤ 2^{k+1}`, and
`execTreeOpCount ≤ 10 * 2^k * k` (`O(2^k k)` operations). -/
theorem bitBilinearMap_upper_of_transform (F : Type*) [CommRing F] (k : ℕ) (hk : 0 < k)
    (op : (Fin k → Bool) → (Fin k → Bool) → (Fin k → Bool))
    (fwdB invB : Fin k → Bool → Bool → F)
    (fwdTw invTw : Fin k → (Fin k → Bool) → Bool → F)
    (scale : F)
    (hfwdTw_dep : ∀ (s : Fin k) (a₁ a₂ : Fin k → Bool) (b : Bool),
      (∀ i : Fin k, i.1 < k - 1 - s.1 → a₁ i = a₂ i) → fwdTw s a₁ b = fwdTw s a₂ b)
    (hinvTw_dep : ∀ (s : Fin k) (a₁ a₂ : Fin k → Bool) (b : Bool),
      (∀ i : Fin k, i.1 < k - 1 - s.1 → a₁ i = a₂ i) → invTw s a₁ b = invTw s a₂ b)
    (hconv : ∀ a b z : Fin k → Bool,
      scale * (∑ c : Fin k → Bool,
        (∏ s : Fin k, fwdB s (a ⟨k - 1 - s.1, by omega⟩) (c s) * fwdTw s a (c s)) *
        (∏ s : Fin k, fwdB s (b ⟨k - 1 - s.1, by omega⟩) (c s) * fwdTw s b (c s)) *
        (∏ s : Fin k, invB s (c ⟨k - 1 - s.1, by omega⟩) (z s) * invTw s c (z s))) =
      if op a b = z then 1 else 0) :
    ∃ (R : Realization (bitBilinearMap F k hk op)) (t : BinTree (R.attach 0).V),
      (R.attach 0).IsLoopless ∧
      (R.attach 0).IsExecTree t ∧
      R.cost ≤ 2 ^ (k + 1) ∧
      (R.attach 0).execTreeCost t ≤ 2 ^ (k + 1) ∧
      (R.attach 0).execTreeOpCount t ≤ 10 * 2 ^ k * k := by
  classical
  let A := bitBilinearMap F k hk op
  let R := transformConvRealization F k hk op fwdB invB fwdTw invTw scale
    hfwdTw_dep hinvTw_dep hconv
  let D := R.attach 0
  let toED : (Fin 2 × Fin k) ⊕ (Fin k ⊕ Fin k) → D.E := id
  let fromED : D.E → (Fin 2 × Fin k) ⊕ (Fin k ⊕ Fin k) := id
  let vIn : Fin 2 → D.V := fun u => Sum.inr u
  have hbd_D : ∀ e : D.E, D.boundary e ↔ ∃ s : Fin k, e = toED (.inr (.inr s)) := fun e => by
    refine (R.isOutputMode_iff (e := (e : R.core.E))).trans ?_
    cases e with
    | inl _ => exact ⟨(fun ⟨_, _, h⟩ => by cases h), (fun ⟨_, h⟩ => by cases h)⟩
    | inr q => cases q with
      | inl _ => exact ⟨(fun ⟨h, _⟩ => False.elim h), (fun ⟨_, h⟩ => by cases h)⟩
      | inr s => exact ⟨fun _ => ⟨s, rfl⟩, fun _ => ⟨True.intro, s, rfl⟩⟩
  have hinc_in : ∀ (u : Fin 2) (e : D.E),
      D.inc (vIn u) e ↔ ∃ i : Fin k, e = toED (.inl (u, i)) := fun u e => by
    let ku : Fin A.arity := u
    refine (R.isInputMode_iff (k := ku) (e := (e : R.core.E))).trans ?_
    cases e with
    | inl ui =>
      rcases ui with ⟨u', i⟩
      constructor
      · rintro ⟨_, i', h⟩
        have h1 := Sigma.mk.inj_iff.mp (Sum.inl.inj h)
        have hu : u' = u := h1.1
        subst hu; exact ⟨i, rfl⟩
      · rintro ⟨i', h⟩
        rcases Prod.mk.inj (Sum.inl.inj h) with ⟨rfl, rfl⟩
        exact ⟨True.intro, i, rfl⟩
    | inr q =>
      cases q with
      | inl _ => exact ⟨(fun ⟨h, _⟩ => False.elim h), (fun ⟨_, h⟩ => by cases h)⟩
      | inr _ => exact ⟨(fun ⟨_, _, h⟩ => by cases h), (fun ⟨_, h⟩ => by cases h)⟩
  have hll : D.IsLoopless := by
    intro e ⟨hnb, hcard1⟩
    have heq : e = toED (fromED e) := rfl
    rw [heq] at hnb hcard1
    cases hfe : fromED e with
    | inr q =>
      rw [hfe] at hnb hcard1
      cases q with
      | inr s => exact hnb ((hbd_D (toED (.inr (.inr s)))).mpr ⟨s, rfl⟩)
      | inl s =>
        let v₁ : D.V := Sum.inl (.inl (.inl (.inl s)))
        let v₂ : D.V := Sum.inl (.inl (.inr (.inl s)))
        have hsub : ({v₁, v₂} : Finset D.V) ⊆
            Finset.univ.filter fun v : D.V => D.inc v (toED (.inr (.inl s))) := by
          intro v hv
          rw [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_pair (fun h => by cases Sum.inl.inj (Sum.inl.inj h))] at hle
        have h1 : (Finset.univ.filter fun v : D.V => D.inc v (toED (.inr (.inl s)))).card = 1 := by
          rw [← hcard1]
        omega
    | inl ui =>
      rw [hfe] at hnb hcard1
      rcases ui with ⟨u, i⟩
      let v₁ : D.V :=
        if u = 0 then Sum.inl (.inl (.inl (.inl ⟨k - 1 - i.1, by omega⟩)))
        else Sum.inl (.inl (.inr (.inl ⟨k - 1 - i.1, by omega⟩)))
      let v₂ : D.V := vIn u
      have hv₁ : D.inc v₁ (toED (.inl (u, i))) := by
        fin_cases u <;> (dsimp [v₁]; exact ⟨rfl, by dsimp; omega⟩)
      have hv₂ : D.inc v₂ (toED (.inl (u, i))) := (hinc_in u (toED (.inl (u, i)))).mpr ⟨i, rfl⟩
      have hne : v₁ ≠ v₂ := by fin_cases u <;> exact Sum.inl_ne_inr
      have hsub : ({v₁, v₂} : Finset D.V) ⊆
          Finset.univ.filter fun v : D.V => D.inc v (toED (.inl (u, i))) := by
        intro v hv
        rw [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₁⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₂⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at hle
      have h1 : (Finset.univ.filter fun v : D.V => D.inc v (toED (.inl (u, i)))).card = 1 := by
        rw [← hcard1]
      omega
  let injFL : Fin 2 → Fin k → D.V := fun u s =>
    match u with
    | ⟨0, _⟩ => Sum.inl (.inl (.inl (.inl s)))
    | ⟨_ + 1, _⟩ => Sum.inl (.inl (.inr (.inl s)))
  let injFR : Fin 2 → Fin k → D.V := fun u s =>
    match u with
    | ⟨0, _⟩ => Sum.inl (.inl (.inl (.inr s)))
    | ⟨_ + 1, _⟩ => Sum.inl (.inl (.inr (.inr s)))
  let injIL : Fin k → D.V := fun s => Sum.inl (.inr (.inl s))
  let injIR : Fin k → D.V := fun s => Sum.inl (.inr (.inr s))
  let tF (u : Fin 2) : BinTree D.V :=
    dftPrefixTree k (injFL u) (injFR u) (.leaf (vIn u)) k le_rfl
  let t0 : BinTree D.V := tF 0
  let t1 : BinTree D.V := tF 1
  let tMid : BinTree D.V := .node t0 t1
  let tFull : BinTree D.V := dftPrefixTree k injIL injIR tMid k le_rfl
  have hprod_card : ∀ S : Finset D.E,
      (∏ e ∈ S, Fintype.card (D.idx e)) = 2 ^ S.card := fun S => by
    have hc : ∀ e ∈ S, Fintype.card (D.idx e) = 2 := fun _ _ => Fintype.card_bool
    rw [Finset.prod_congr rfl hc, Finset.prod_const]
  let slice (f g : Fin k → D.E) (m : ℕ) : Finset D.E :=
    (Finset.univ.filter fun i : Fin k => i.1 < k - m).image f ∪
    (Finset.univ.filter fun s : Fin k => s.1 < m).image g
  have hcard_slice : ∀ (f g : Fin k → D.E) (hf : Function.Injective f) (hg : Function.Injective g)
      (hfg : ∀ a b, f a ≠ g b) (m : ℕ) (hm : m ≤ k),
      (slice f g m).card = k := by
    intro f g hf hg hfg m hm
    dsimp only [slice]
    have hdisj : Disjoint
        ((Finset.univ.filter fun i : Fin k => i.1 < k - m).image f)
        ((Finset.univ.filter fun s : Fin k => s.1 < m).image g) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_image.mp he1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨b, _, hEq⟩
      exact hfg a b hEq.symm
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hf,
      Finset.card_image_of_injective _ hg]
    have hcnt : ∀ n ≤ k, (Finset.univ.filter fun i : Fin k => i.1 < n).card = n := fun n hn => by
      refine (Finset.card_bij (fun (i : Fin k) _ => i.1) ?_ ?_ ?_).trans (Finset.card_range n)
      · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro _ _ _ _ h; exact Fin.ext h
      · intro j hj
        have hjn : j < n := Finset.mem_range.mp hj
        exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjn⟩, rfl⟩
    rw [hcnt (k - m) (by omega), hcnt m hm]; omega
  let fIn : Fin 2 → Fin k → D.E := fun u i => toED (.inl (u, i))
  let fc : Fin k → D.E := fun s => toED (.inr (.inl s))
  let fz : Fin k → D.E := fun s => toED (.inr (.inr s))
  -- Unified forward phase bounds for `u ∈ {0, 1}`.
  have hsubF : ∀ (u : Fin 2) (m : ℕ) (hm : m ≤ k),
      D.subBoundary (treeFinset (dftPrefixTree k (injFL u) (injFR u) (.leaf (vIn u)) m hm)) ⊆
        slice (fIn u) fc m := by
    intro u m hm e he
    rw [D.mem_subBoundary_iff] at he
    rcases he with ⟨⟨v, hv, hinc⟩, hbd | ⟨w, hw, hwinc⟩⟩
    · rw [hbd_D] at hbd; rcases hbd with ⟨s, rfl⟩
      rw [mem_treeFinset_iff_mem_treeLeaves, mem_treeLeaves_dftPrefix] at hv
      rcases hv with hb | ⟨s', _, rfl | rfl⟩
      · rw [treeLeaves_leaf] at hb; rw [List.mem_singleton] at hb; subst hb
        rcases (hinc_in u _).mp hinc with ⟨_, h⟩; cases h
      · fin_cases u <;> cases hinc
      · fin_cases u <;> cases hinc
    · rw [mem_treeFinset_iff_mem_treeLeaves, mem_treeLeaves_dftPrefix] at hv hw
      cases e with
      | inr q =>
        cases q with
        | inr _ =>
          rcases hv with hb | ⟨_, _, rfl | rfl⟩
          · rw [treeLeaves_leaf] at hb; rw [List.mem_singleton] at hb; subst hb
            rcases (hinc_in u _).mp hinc with ⟨_, h⟩; cases h
          · fin_cases u <;> cases hinc
          · fin_cases u <;> cases hinc
        | inl s =>
          have hsm : s.1 < m := by
            rcases hv with hb | ⟨s', hs', rfl | rfl⟩
            · rw [treeLeaves_leaf] at hb; rw [List.mem_singleton] at hb; subst hb
              rcases (hinc_in u _).mp hinc with ⟨_, h⟩; cases h
            · fin_cases u <;> (have hEq : s' = s := hinc; subst hEq; exact hs')
            · fin_cases u <;> (have hEq : s' = s := hinc; subst hEq; exact hs')
          exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsm⟩, rfl⟩)
      | inl ui =>
        rcases ui with ⟨u', i⟩
        have hu' : u' = u := by
          rcases hv with hb | ⟨_, _, rfl | rfl⟩
          · rw [treeLeaves_leaf] at hb; rw [List.mem_singleton] at hb; subst hb
            rcases (hinc_in u _).mp hinc with ⟨_, h⟩
            exact (Prod.mk.inj (Sum.inl.inj h)).1
          · fin_cases u <;> exact hinc.1
          · fin_cases u <;> exact hinc.1
        subst hu'
        have hi_lt : i.1 < k - m := by
          cases w with
          | inr u₂ =>
            rcases (hinc_in u₂ _).mp hwinc with ⟨_, h⟩
            have hu2 : u₂ = u' := (Prod.mk.inj (Sum.inl.inj h)).1.symm
            subst hu2
            exact False.elim (hw (Or.inl (List.mem_singleton.mpr rfl)))
          | inl w0 =>
            cases w0 with
            | inr wI => cases wI <;> cases hwinc
            | inl wF =>
              fin_cases u'
              · cases wF with
                | inr w1 => cases w1 <;> exact absurd hwinc.1 (by decide)
                | inl w0' =>
                  cases w0' with
                  | inl s =>
                    have hnot : ¬ s.1 < m := fun hlt => hw (Or.inr ⟨s, hlt, Or.inl rfl⟩)
                    have := hwinc.2; omega
                  | inr s =>
                    have hnot : ¬ s.1 < m := fun hlt => hw (Or.inr ⟨s, hlt, Or.inr rfl⟩)
                    have := hwinc.2; omega
              · cases wF with
                | inl w0' => cases w0' <;> exact absurd hwinc.1 (by decide)
                | inr w1 =>
                  cases w1 with
                  | inl s =>
                    have hnot : ¬ s.1 < m := fun hlt => hw (Or.inr ⟨s, hlt, Or.inl rfl⟩)
                    have := hwinc.2; omega
                  | inr s =>
                    have hnot : ¬ s.1 < m := fun hlt => hw (Or.inr ⟨s, hlt, Or.inr rfl⟩)
                    have := hwinc.2; omega
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_lt⟩, rfl⟩)
  have hsubF_L : ∀ (u : Fin 2) (m : ℕ) (hm : m < k),
      D.subBoundary (treeFinset (.node
        (dftPrefixTree k (injFL u) (injFR u) (.leaf (vIn u)) m (by omega))
        (.leaf (injFL u ⟨m, hm⟩)))) ⊆ slice (fIn u) fc (m + 1) := by
    intro u m hm e he
    rw [D.mem_subBoundary_iff] at he
    rcases he with ⟨⟨v, hv, hinc⟩, hbd | ⟨w, hw, hwinc⟩⟩
    · rw [hbd_D] at hbd; rcases hbd with ⟨s, rfl⟩
      rw [treeFinset_node, treeFinset_leaf, Finset.mem_union, Finset.mem_singleton,
        mem_treeFinset_iff_mem_treeLeaves, mem_treeLeaves_dftPrefix] at hv
      rcases hv with (hb | ⟨_, _, rfl | rfl⟩) | rfl
      · rw [treeLeaves_leaf] at hb; rw [List.mem_singleton] at hb; subst hb
        rcases (hinc_in u _).mp hinc with ⟨_, h⟩; cases h
      · fin_cases u <;> cases hinc
      · fin_cases u <;> cases hinc
      · fin_cases u <;> cases hinc
    · rw [treeFinset_node, treeFinset_leaf, Finset.mem_union, Finset.mem_singleton,
        mem_treeFinset_iff_mem_treeLeaves, mem_treeLeaves_dftPrefix] at hv hw
      cases e with
      | inr q =>
        cases q with
        | inr _ =>
          rcases hv with (hb | ⟨_, _, rfl | rfl⟩) | rfl
          · rw [treeLeaves_leaf] at hb; rw [List.mem_singleton] at hb; subst hb
            rcases (hinc_in u _).mp hinc with ⟨_, h⟩; cases h
          · fin_cases u <;> cases hinc
          · fin_cases u <;> cases hinc
          · fin_cases u <;> cases hinc
        | inl s =>
          have hsm : s.1 < m + 1 := by
            rcases hv with (hb | ⟨s', hs', rfl | rfl⟩) | rfl
            · rw [treeLeaves_leaf] at hb; rw [List.mem_singleton] at hb; subst hb
              rcases (hinc_in u _).mp hinc with ⟨_, h⟩; cases h
            · fin_cases u <;> (have hEq : s' = s := hinc; subst hEq; omega)
            · fin_cases u <;> (have hEq : s' = s := hinc; subst hEq; omega)
            · fin_cases u <;>
                (have hEq := congrArg Fin.val (show (⟨m, hm⟩ : Fin k) = s from hinc);
                 dsimp only at hEq; omega)
          exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsm⟩, rfl⟩)
      | inl ui =>
        rcases ui with ⟨u', i⟩
        have hu' : u' = u := by
          rcases hv with (hb | ⟨_, _, rfl | rfl⟩) | rfl
          · rw [treeLeaves_leaf] at hb; rw [List.mem_singleton] at hb; subst hb
            rcases (hinc_in u _).mp hinc with ⟨_, h⟩
            exact (Prod.mk.inj (Sum.inl.inj h)).1
          · fin_cases u <;> exact hinc.1
          · fin_cases u <;> exact hinc.1
          · fin_cases u <;> exact hinc.1
        subst hu'
        have hi_lt : i.1 < k - (m + 1) := by
          cases w with
          | inr u₂ =>
            rcases (hinc_in u₂ _).mp hwinc with ⟨_, h⟩
            have hu2 : u₂ = u' := (Prod.mk.inj (Sum.inl.inj h)).1.symm
            subst hu2
            exact False.elim (hw (Or.inl (Or.inl (List.mem_singleton.mpr rfl))))
          | inl w0 =>
            cases w0 with
            | inr wI => cases wI <;> cases hwinc
            | inl wF =>
              fin_cases u'
              · cases wF with
                | inr w1 => cases w1 <;> exact absurd hwinc.1 (by decide)
                | inl w0' =>
                  cases w0' with
                  | inl s =>
                    have hnot : ¬ s.1 ≤ m := by
                      intro hle
                      by_cases hsm : s.1 = m
                      · apply hw; right; congr 4; exact Fin.ext hsm
                      · exact hw (Or.inl (Or.inr ⟨s, by omega, Or.inl rfl⟩))
                    have := hwinc.2; omega
                  | inr s =>
                    have hnot : ¬ s.1 < m := fun hlt => hw (Or.inl (Or.inr ⟨s, hlt, Or.inr rfl⟩))
                    have := hwinc.2; omega
              · cases wF with
                | inl w0' => cases w0' <;> exact absurd hwinc.1 (by decide)
                | inr w1 =>
                  cases w1 with
                  | inl s =>
                    have hnot : ¬ s.1 ≤ m := by
                      intro hle
                      by_cases hsm : s.1 = m
                      · apply hw; right; congr 4; exact Fin.ext hsm
                      · exact hw (Or.inl (Or.inr ⟨s, by omega, Or.inl rfl⟩))
                    have := hwinc.2; omega
                  | inr s =>
                    have hnot : ¬ s.1 < m := fun hlt => hw (Or.inl (Or.inr ⟨s, hlt, Or.inr rfl⟩))
                    have := hwinc.2; omega
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_lt⟩, rfl⟩)
  -- Phase 2 (inverse) bounds starting from `tMid`.
  let vFwd : (Fin k ⊕ Fin k) ⊕ (Fin k ⊕ Fin k) → D.V := fun wF => Sum.inl (.inl wF)
  have hmem_tMid_wF : ∀ wF : (Fin k ⊕ Fin k) ⊕ (Fin k ⊕ Fin k),
      vFwd wF ∈ treeLeaves tMid := fun wF => by
    rw [show treeLeaves tMid = treeLeaves t0 ++ treeLeaves t1 from rfl, List.mem_append]
    cases wF with
    | inl w0' =>
      left
      rw [show t0 = dftPrefixTree k (injFL 0) (injFR 0) (.leaf (vIn 0)) k le_rfl from rfl,
        mem_treeLeaves_dftPrefix]
      cases w0' with
      | inl s => exact Or.inr ⟨s, s.2, Or.inl rfl⟩
      | inr s => exact Or.inr ⟨s, s.2, Or.inr rfl⟩
    | inr w1 =>
      right
      rw [show t1 = dftPrefixTree k (injFL 1) (injFR 1) (.leaf (vIn 1)) k le_rfl from rfl,
        mem_treeLeaves_dftPrefix]
      cases w1 with
      | inl s => exact Or.inr ⟨s, s.2, Or.inl rfl⟩
      | inr s => exact Or.inr ⟨s, s.2, Or.inr rfl⟩
  have hsubI : ∀ (m : ℕ) (hm : m ≤ k),
      D.subBoundary (treeFinset (dftPrefixTree k injIL injIR tMid m hm)) ⊆
        slice fc fz m := by
    intro m hm e he
    rw [D.mem_subBoundary_iff] at he
    rcases he with ⟨⟨v, hv, hinc⟩, hbd | ⟨w, hw, hwinc⟩⟩
    · rw [hbd_D] at hbd; rcases hbd with ⟨s, rfl⟩
      rw [mem_treeFinset_iff_mem_treeLeaves, mem_treeLeaves_dftPrefix] at hv
      have hsm : s.1 < m := by
        rcases hv with htMid | ⟨s', hs', rfl | rfl⟩
        · simp only [tMid, t0, t1, tF, treeLeaves_node, treeLeaves_leaf, List.mem_append,
          mem_treeLeaves_dftPrefix,
            List.mem_singleton] at htMid
          rcases htMid with (rfl | ⟨_, _, rfl | rfl⟩) | (rfl | ⟨_, _, rfl | rfl⟩)
          · rcases (hinc_in 0 _).mp hinc with ⟨_, h⟩; cases h
          · cases hinc
          · cases hinc
          · rcases (hinc_in 1 _).mp hinc with ⟨_, h⟩; cases h
          · cases hinc
          · cases hinc
        · have hEq : s' = s := hinc; subst hEq; exact hs'
        · have hEq : s' = s := hinc; subst hEq; exact hs'
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsm⟩, rfl⟩)
    · rw [mem_treeFinset_iff_mem_treeLeaves, mem_treeLeaves_dftPrefix] at hv hw
      cases e with
      | inl ui =>
        exfalso; apply hw; left
        simp only [tMid, t0, t1, tF, treeLeaves_node, treeLeaves_leaf, List.mem_append,
          mem_treeLeaves_dftPrefix,
          List.mem_singleton]
        cases w with
        | inr u => fin_cases u <;> [exact Or.inl (Or.inl rfl); exact Or.inr (Or.inl rfl)]
        | inl w0 =>
          cases w0 with
          | inr wI => cases wI <;> cases hwinc
          | inl wF =>
            cases wF with
            | inl w0' => cases w0' with
              | inl s => exact Or.inl (Or.inr ⟨s, s.2, Or.inl rfl⟩)
              | inr s => exact Or.inl (Or.inr ⟨s, s.2, Or.inr rfl⟩)
            | inr w1 => cases w1 with
              | inl s => exact Or.inr (Or.inr ⟨s, s.2, Or.inl rfl⟩)
              | inr s => exact Or.inr (Or.inr ⟨s, s.2, Or.inr rfl⟩)
      | inr q =>
        cases q with
        | inr s =>
          have hsm : s.1 < m := by
            rcases hv with htMid | ⟨s', hs', rfl | rfl⟩
            · simp only [tMid, t0, t1, tF, treeLeaves_node, treeLeaves_leaf, List.mem_append,
              mem_treeLeaves_dftPrefix,
                List.mem_singleton] at htMid
              rcases htMid with (rfl | ⟨_, _, rfl | rfl⟩) | (rfl | ⟨_, _, rfl | rfl⟩)
              · rcases (hinc_in 0 _).mp hinc with ⟨_, h⟩; cases h
              · cases hinc
              · cases hinc
              · rcases (hinc_in 1 _).mp hinc with ⟨_, h⟩; cases h
              · cases hinc
              · cases hinc
            · have hEq : s' = s := hinc; subst hEq; exact hs'
            · have hEq : s' = s := hinc; subst hEq; exact hs'
          exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsm⟩, rfl⟩)
        | inl i =>
          have hi_lt : i.1 < k - m := by
            cases w with
            | inr u => rcases (hinc_in u _).mp hwinc with ⟨_, h⟩; cases h
            | inl w0 =>
              cases w0 with
              | inl wF => exact False.elim (hw (Or.inl (hmem_tMid_wF wF)))
              | inr wI =>
                cases wI with
                | inl s =>
                  have hnot : ¬ s.1 < m := fun hlt => hw (Or.inr ⟨s, hlt, Or.inl rfl⟩)
                  have : i.1 = k - 1 - s.1 := hwinc; omega
                | inr s =>
                  have hnot : ¬ s.1 < m := fun hlt => hw (Or.inr ⟨s, hlt, Or.inr rfl⟩)
                  have : i.1 < k - 1 - s.1 := hwinc; omega
          exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_lt⟩, rfl⟩)
  have hsubI_L : ∀ (m : ℕ) (hm : m < k),
      D.subBoundary (treeFinset (.node
        (dftPrefixTree k injIL injIR tMid m (by omega))
        (.leaf (injIL ⟨m, hm⟩)))) ⊆ slice fc fz (m + 1) := by
    intro m hm e he
    rw [D.mem_subBoundary_iff] at he
    rcases he with ⟨⟨v, hv, hinc⟩, hbd | ⟨w, hw, hwinc⟩⟩
    · rw [hbd_D] at hbd; rcases hbd with ⟨s, rfl⟩
      rw [treeFinset_node, treeFinset_leaf, Finset.mem_union, Finset.mem_singleton,
        mem_treeFinset_iff_mem_treeLeaves, mem_treeLeaves_dftPrefix] at hv
      have hsm : s.1 < m + 1 := by
        rcases hv with (htMid | ⟨s', hs', rfl | rfl⟩) | rfl
        · simp only [tMid, t0, t1, tF, treeLeaves_node, treeLeaves_leaf, List.mem_append,
          mem_treeLeaves_dftPrefix,
            List.mem_singleton] at htMid
          rcases htMid with (rfl | ⟨_, _, rfl | rfl⟩) | (rfl | ⟨_, _, rfl | rfl⟩)
          · rcases (hinc_in 0 _).mp hinc with ⟨_, h⟩; cases h
          · cases hinc
          · cases hinc
          · rcases (hinc_in 1 _).mp hinc with ⟨_, h⟩; cases h
          · cases hinc
          · cases hinc
        · have hEq : s' = s := hinc; subst hEq; omega
        · have hEq : s' = s := hinc; subst hEq; omega
        · have hEq : (⟨m, hm⟩ : Fin k) = s := hinc; subst hEq; exact Nat.lt_succ_self m
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsm⟩, rfl⟩)
    · rw [treeFinset_node, treeFinset_leaf, Finset.mem_union, Finset.mem_singleton,
        mem_treeFinset_iff_mem_treeLeaves, mem_treeLeaves_dftPrefix] at hv hw
      cases e with
      | inl ui =>
        exfalso; apply hw; left; left
        simp only [tMid, t0, t1, tF, treeLeaves_node, treeLeaves_leaf, List.mem_append,
          mem_treeLeaves_dftPrefix,
          List.mem_singleton]
        cases w with
        | inr u => fin_cases u <;> [exact Or.inl (Or.inl rfl); exact Or.inr (Or.inl rfl)]
        | inl w0 =>
          cases w0 with
          | inr wI => cases wI <;> cases hwinc
          | inl wF =>
            cases wF with
            | inl w0' => cases w0' with
              | inl s => exact Or.inl (Or.inr ⟨s, s.2, Or.inl rfl⟩)
              | inr s => exact Or.inl (Or.inr ⟨s, s.2, Or.inr rfl⟩)
            | inr w1 => cases w1 with
              | inl s => exact Or.inr (Or.inr ⟨s, s.2, Or.inl rfl⟩)
              | inr s => exact Or.inr (Or.inr ⟨s, s.2, Or.inr rfl⟩)
      | inr q =>
        cases q with
        | inr s =>
          have hsm : s.1 < m + 1 := by
            rcases hv with (htMid | ⟨s', hs', rfl | rfl⟩) | rfl
            · simp only [tMid, t0, t1, tF, treeLeaves_node, treeLeaves_leaf, List.mem_append,
              mem_treeLeaves_dftPrefix,
                List.mem_singleton] at htMid
              rcases htMid with (rfl | ⟨_, _, rfl | rfl⟩) | (rfl | ⟨_, _, rfl | rfl⟩)
              · rcases (hinc_in 0 _).mp hinc with ⟨_, h⟩; cases h
              · cases hinc
              · cases hinc
              · rcases (hinc_in 1 _).mp hinc with ⟨_, h⟩; cases h
              · cases hinc
              · cases hinc
            · have hEq : s' = s := hinc; subst hEq; omega
            · have hEq : s' = s := hinc; subst hEq; omega
            · have hEq : (⟨m, hm⟩ : Fin k) = s := hinc; subst hEq; exact Nat.lt_succ_self m
          exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsm⟩, rfl⟩)
        | inl i =>
          have hi_lt : i.1 < k - (m + 1) := by
            cases w with
            | inr u => rcases (hinc_in u _).mp hwinc with ⟨_, h⟩; cases h
            | inl w0 =>
              cases w0 with
              | inl wF => exact False.elim (hw (Or.inl (Or.inl (hmem_tMid_wF wF))))
              | inr wI =>
                cases wI with
                | inl s =>
                  have hnot : ¬ s.1 ≤ m := by
                    intro hle
                    by_cases hsm : s.1 = m
                    · apply hw; right; congr 3; exact Fin.ext hsm
                    · exact hw (Or.inl (Or.inr ⟨s, by omega, Or.inl rfl⟩))
                  have : i.1 = k - 1 - s.1 := hwinc; omega
                | inr s =>
                  have hnot : ¬ s.1 < m := fun hlt => hw (Or.inl (Or.inr ⟨s, hlt, Or.inr rfl⟩))
                  have : i.1 < k - 1 - s.1 := hwinc; omega
          exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_lt⟩, rfl⟩)
  -- Generic induction over a `dftPrefixTree` stage given `hsub`, `hsubL`, and leaf inclusions.
  have hrun_phase : ∀ (injL injR : Fin k → D.V) (baseT : BinTree D.V) (f g : Fin k → D.E),
      Function.Injective f → Function.Injective g → (∀ a b, f a ≠ g b) →
      (∀ (m : ℕ) (hm : m ≤ k), D.subBoundary (treeFinset (dftPrefixTree k injL injR baseT m hm)) ⊆
        slice f g m) →
      (∀ (m : ℕ) (hm : m < k), D.subBoundary (treeFinset (.node
        (dftPrefixTree k injL injR baseT m (by omega)) (.leaf (injL ⟨m, hm⟩)))) ⊆
        slice f g (m + 1)) →
      (∀ (m : ℕ) (hm : m < k), D.subBoundary {injL ⟨m, hm⟩} ⊆
        insert (g ⟨m, hm⟩) (slice f g m)) →
      (∀ (m : ℕ) (hm : m < k), D.subBoundary {injR ⟨m, hm⟩} ⊆ slice f g (m + 1)) →
      D.execTreeCost baseT ≤ 2 ^ (k + 1) →
      D.execTreeCost (dftPrefixTree k injL injR baseT k le_rfl) ≤ 2 ^ (k + 1) ∧
      D.execTreeOpCount (dftPrefixTree k injL injR baseT k le_rfl) ≤
        D.execTreeOpCount baseT + 3 * 2 ^ k * k := by
    intro injL injR baseT f g hf hg hfg hsub hsubL hL hR hbaseC
    suffices h : ∀ (m : ℕ) (hm : m ≤ k),
        D.execTreeCost (dftPrefixTree k injL injR baseT m hm) ≤ 2 ^ (k + 1) ∧
        D.execTreeOpCount (dftPrefixTree k injL injR baseT m hm) ≤
          D.execTreeOpCount baseT + 3 * 2 ^ k * m from h k le_rfl
    intro m hm
    induction m with
    | zero => simpa using hbaseC
    | succ m ih =>
      obtain ⟨ih_cost, ih_op⟩ := ih (by omega)
      have hnodeL : D.nodeCost (dftPrefixTree k injL injR baseT m (by omega))
          (.leaf (injL ⟨m, hm⟩)) ≤ 2 ^ (k + 1) := by
        rw [D.nodeCost_eq_prod, treeFinset_leaf, hprod_card]
        have hunion := Finset.union_subset
          ((hsub m (by omega)).trans (Finset.subset_insert _ _)) (hL m hm)
        exact Nat.pow_le_pow_right (by decide)
          ((Finset.card_le_card hunion).trans ((Finset.card_insert_le _ _).trans
            (by rw [hcard_slice f g hf hg hfg m (by omega)])))
      have hnodeR : D.nodeCost (.node (dftPrefixTree k injL injR baseT m (by omega))
          (.leaf (injL ⟨m, hm⟩))) (.leaf (injR ⟨m, hm⟩)) ≤ 2 ^ k := by
        rw [D.nodeCost_eq_prod, treeFinset_leaf, hprod_card]
        have hunion := Finset.union_subset (hsubL m hm) (hR m hm)
        exact Nat.pow_le_pow_right (by decide)
          ((Finset.card_le_card hunion).trans (le_of_eq (hcard_slice f g hf hg hfg (m + 1) hm)))
      have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      simp only [dftPrefixTree_succ, D.execTreeCost_node, D.execTreeCost_leaf,
        D.execTreeOpCount_node, D.execTreeOpCount_leaf]
      refine ⟨max_le (by omega) (max_le (max_le hnodeL (max_le ih_cost (Nat.zero_le _)))
        (Nat.zero_le _)), ?_⟩
      have hmul : 3 * 2 ^ k * (m + 1) = 3 * 2 ^ k * m + 2 ^ (k + 1) + 2 ^ k := by rw [hpow2]; ring
      omega
  have htF_b : ∀ u : Fin 2, D.execTreeCost (tF u) ≤ 2 ^ (k + 1) ∧
      D.execTreeOpCount (tF u) ≤ 3 * 2 ^ k * k := fun u => by
    have h := hrun_phase (injFL u) (injFR u) (.leaf (vIn u)) (fIn u) fc
      (fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).2)
      (fun _ _ h => Sum.inl.inj (Sum.inr.inj h))
      (fun _ _ h => by cases h) (hsubF u) (hsubF_L u)
      (fun m hm e he => by
        rw [D.mem_subBoundary_iff] at he
        rcases he.1 with ⟨v, hv, hinc⟩; rw [Finset.mem_singleton] at hv; subst hv
        dsimp only [injFL] at hinc
        cases e with
        | inl ui =>
          rcases ui with ⟨u', i⟩
          have hu' : u' = u ∧ i.1 = k - 1 - m := by fin_cases u <;> exact hinc
          rcases hu' with ⟨rfl, hi⟩
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩))
        | inr q => cases q with
          | inr _ => fin_cases u <;> cases hinc
          | inl s =>
            have hEq : (⟨m, hm⟩ : Fin k) = s := by fin_cases u <;> exact hinc
            subst hEq; exact Finset.mem_insert_self _ _)
      (fun m hm e he => by
        rw [D.mem_subBoundary_iff] at he
        rcases he.1 with ⟨v, hv, hinc⟩; rw [Finset.mem_singleton] at hv; subst hv
        dsimp only [injFR] at hinc
        cases e with
        | inl ui =>
          rcases ui with ⟨u', i⟩
          have hu' : u' = u ∧ i.1 < k - 1 - m := by fin_cases u <;> exact hinc
          rcases hu' with ⟨rfl, hi⟩
          exact Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩)
        | inr q => cases q with
          | inr _ => fin_cases u <;> cases hinc
          | inl s =>
            have hEq : (⟨m, hm⟩ : Fin k) = s := by fin_cases u <;> exact hinc
            subst hEq
            exact Finset.mem_union_right _
              (Finset.mem_image.mpr
                ⟨⟨m, hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self m⟩, rfl⟩))
      (by simp only [D.execTreeCost_leaf]; exact Nat.zero_le _)
    simpa only [D.execTreeOpCount_leaf, Nat.zero_add] using h
  have ht0_b := htF_b 0
  have ht1_b := htF_b 1
  have hmid_node : D.nodeCost t0 t1 ≤ 2 ^ k := by
    rw [D.nodeCost_eq_prod, hprod_card]
    have h0k : slice (fIn 0) fc k = Finset.univ.image fc := by ext e; simp [slice]
    have h1k : slice (fIn 1) fc k = Finset.univ.image fc := by ext e; simp [slice]
    have hunion : D.subBoundary (treeFinset t0) ∪ D.subBoundary (treeFinset t1) ⊆
        Finset.univ.image fc :=
      Finset.union_subset (h0k ▸ hsubF 0 k le_rfl) (h1k ▸ hsubF 1 k le_rfl)
    have hcard_le : (D.subBoundary (treeFinset t0) ∪ D.subBoundary (treeFinset t1)).card ≤ k :=
      (Finset.card_le_card hunion).trans ((Finset.card_image_le).trans (by simp))
    exact Nat.pow_le_pow_right (by decide) hcard_le
  have htMid_cost : D.execTreeCost tMid ≤ 2 ^ (k + 1) := by
    have hpow2 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp only [tMid]
    rw [D.execTreeCost_node]
    exact max_le (hmid_node.trans hpow2) (max_le ht0_b.1 ht1_b.1)
  have htMid_op : D.execTreeOpCount tMid ≤ 7 * 2 ^ k * k := by
    dsimp only [tMid]
    rw [D.execTreeOpCount_node]
    have hmid' : D.nodeCost (tF 0) (tF 1) ≤ 2 ^ k := hmid_node
    dsimp only [t0, t1]
    have h2k : 2 ^ k ≤ 2 ^ k * k := Nat.le_mul_of_pos_right _ hk
    have h7 : 7 * 2 ^ k * k = 3 * 2 ^ k * k + 3 * 2 ^ k * k + 2 ^ k * k := by ring
    omega
  have htFull_b := hrun_phase injIL injIR tMid fc fz
    (fun _ _ h => Sum.inl.inj (Sum.inr.inj h))
    (fun _ _ h => Sum.inr.inj (Sum.inr.inj h))
    (fun _ _ h => by cases Sum.inr.inj h) hsubI hsubI_L
    (fun m hm e he => by
      rw [D.mem_subBoundary_iff] at he
      rcases he.1 with ⟨v, hv, hinc⟩; rw [Finset.mem_singleton] at hv; subst hv
      cases e with
      | inl _ => cases hinc
      | inr q => cases q with
        | inl i =>
          have hi : i.1 = k - 1 - m := hinc
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩))
        | inr s =>
          have hEq : (⟨m, hm⟩ : Fin k) = s := hinc; subst hEq; exact Finset.mem_insert_self _ _)
    (fun m hm e he => by
      rw [D.mem_subBoundary_iff] at he
      rcases he.1 with ⟨v, hv, hinc⟩; rw [Finset.mem_singleton] at hv; subst hv
      cases e with
      | inl _ => cases hinc
      | inr q => cases q with
        | inl i =>
          have hi : i.1 < k - 1 - m := hinc
          exact Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩)
        | inr s =>
          have hEq : (⟨m, hm⟩ : Fin k) = s := hinc; subst hEq
          exact Finset.mem_union_right _
            (Finset.mem_image.mpr
              ⟨⟨m, hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self m⟩, rfl⟩))
    htMid_cost
  have htFull_exec : D.IsExecTree tFull := by
    have hnot_leaf : ∀ (v : D.V) (u : Fin 2), v ≠ vIn u → v ∉ treeLeaves (.leaf (vIn u)) := by
      intro v u hne hv
      exact hne (List.mem_singleton.mp hv)
    have hnd0 : (treeLeaves t0).Nodup :=
      nodup_dftPrefix (fun _ _ h => Sum.inl.inj (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj h))))
        (fun _ _ h => Sum.inr.inj (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj h))))
        (fun _ _ h => by cases Sum.inl.inj (Sum.inl.inj (Sum.inl.inj h)))
        (show (treeLeaves (.leaf (vIn 0))).Nodup from List.nodup_singleton _)
        (fun s => ⟨hnot_leaf (injFL 0 s) 0 (fun h => by dsimp only [injFL, vIn] at h; cases h),
          hnot_leaf (injFR 0 s) 0 (fun h => by dsimp only [injFR, vIn] at h; cases h)⟩)
        k le_rfl
    have hnd1 : (treeLeaves t1).Nodup :=
      nodup_dftPrefix (fun _ _ h => Sum.inl.inj (Sum.inr.inj (Sum.inl.inj (Sum.inl.inj h))))
        (fun _ _ h => Sum.inr.inj (Sum.inr.inj (Sum.inl.inj (Sum.inl.inj h))))
        (fun _ _ h => by cases Sum.inr.inj (Sum.inl.inj (Sum.inl.inj h)))
        (show (treeLeaves (.leaf (vIn 1))).Nodup from List.nodup_singleton _)
        (fun s => ⟨hnot_leaf (injFL 1 s) 1 (fun h => by dsimp only [injFL, vIn] at h; cases h),
          hnot_leaf (injFR 1 s) 1 (fun h => by dsimp only [injFR, vIn] at h; cases h)⟩)
        k le_rfl
    have hndMid : (treeLeaves tMid).Nodup := by
      rw [show treeLeaves tMid = treeLeaves t0 ++ treeLeaves t1 from rfl, List.nodup_append]
      refine ⟨hnd0, hnd1, fun a ha b hb heq => ?_⟩
      subst heq
      simp only [t0, t1, tF, mem_treeLeaves_dftPrefix, treeLeaves_leaf, List.mem_singleton] at ha hb
      rcases ha with rfl | ⟨_, _, rfl | rfl⟩ <;>
        rcases hb with h | ⟨_, _, h | h⟩ <;>
        first | (dsimp only [vIn] at h; cases h) | cases Sum.inl.inj h
    have hnot_mid : ∀ v : D.V,
        (∀ s : Fin k, v ≠ injFL 0 s ∧ v ≠ injFR 0 s ∧ v ≠ injFL 1 s ∧ v ≠ injFR 1 s) →
        v ≠ vIn 0 → v ≠ vIn 1 → v ∉ treeLeaves tMid := by
      intro v hF h0 h1 hv
      rw [show treeLeaves tMid = treeLeaves t0 ++ treeLeaves t1 from rfl, List.mem_append,
        show t0 = dftPrefixTree k (injFL 0) (injFR 0) (.leaf (vIn 0)) k le_rfl from rfl,
        show t1 = dftPrefixTree k (injFL 1) (injFR 1) (.leaf (vIn 1)) k le_rfl from rfl,
        mem_treeLeaves_dftPrefix, mem_treeLeaves_dftPrefix] at hv
      rcases hv with (hv0 | ⟨s, _, rfl | rfl⟩) | (hv1 | ⟨s, _, rfl | rfl⟩)
      · exact h0 (List.mem_singleton.mp hv0)
      · exact (hF s).1 rfl
      · exact (hF s).2.1 rfl
      · exact h1 (List.mem_singleton.mp hv1)
      · exact (hF s).2.2.1 rfl
      · exact (hF s).2.2.2 rfl
    refine ⟨nodup_dftPrefix (fun _ _ h => Sum.inl.inj (Sum.inr.inj (Sum.inl.inj h)))
      (fun _ _ h => Sum.inr.inj (Sum.inr.inj (Sum.inl.inj h)))
      (fun _ _ h => by cases Sum.inr.inj (Sum.inl.inj h))
      hndMid (fun s =>
        ⟨hnot_mid (injIL s) (fun _ => ⟨(fun h => by cases Sum.inl.inj h),
            (fun h => by cases Sum.inl.inj h), (fun h => by cases Sum.inl.inj h),
            (fun h => by cases Sum.inl.inj h)⟩)
          (fun h => by cases h) (fun h => by cases h),
         hnot_mid (injIR s) (fun _ => ⟨(fun h => by cases Sum.inl.inj h),
            (fun h => by cases Sum.inl.inj h), (fun h => by cases Sum.inl.inj h),
            (fun h => by cases Sum.inl.inj h)⟩)
          (fun h => by cases h) (fun h => by cases h)⟩)
      k le_rfl, ?_⟩
    ext v
    simp only [Set.mem_univ, iff_true, ← mem_treeLeaves_iff_mem_leafSet]
    rw [mem_treeLeaves_dftPrefix]
    cases v with
    | inr u =>
      left
      change vIn u ∈ treeLeaves tMid
      simp only [tMid, t0, t1, tF, treeLeaves_node, treeLeaves_leaf, List.mem_append,
        mem_treeLeaves_dftPrefix,
        List.mem_singleton]
      fin_cases u <;> [exact Or.inl (Or.inl rfl); exact Or.inr (Or.inl rfl)]
    | inl v0 =>
      cases v0 with
      | inr vI =>
        right
        cases vI with
        | inl s => exact ⟨s, s.2, Or.inl rfl⟩
        | inr s => exact ⟨s, s.2, Or.inr rfl⟩
      | inl vF => exact Or.inl (hmem_tMid_wF vF)
  have h10 : 10 * 2 ^ k * k = 7 * 2 ^ k * k + 3 * 2 ^ k * k := by ring
  exact ⟨R, tFull, hll, htFull_exec,
    (HyperTensorNetwork.netCost_le_execTreeCost hll htFull_exec).trans htFull_b.1,
    htFull_b.1, htFull_b.2.trans (by omega)⟩

/-! ### Instantiations: Lemma 5.10 (group algebras) and Section 5.6 (semigroup algebras) -/

/-- **Lemma 5.10 (Part 1, `F[ℤ_{2^k}]`)**: Whenever `IsUnit (2 : F)` and `ρ : F` satisfies
`ρ ^ (2 ^ (k - 1)) = -1`, the cyclic group algebra product on `F[ℤ_{2^k}]` (`bitBilinearMap` for
`bitsAddCyclic k`, equivalent to `Cslib.cyclicConv`) is computed in `execTreeCost ≤ 2^{k+1}` and
`execTreeOpCount ≤ 10 * 2^k * k` (`O(2^k k)` operations). -/
theorem lemma_5_10_groupAlg_cyclic (F : Type*) [CommRing F] (k : ℕ) (hk : 0 < k) (ρ : F)
    (hneg : ρ ^ (2 ^ (k - 1)) = -1) (h2 : IsUnit (2 : F)) :
    ∃ (R : Realization (bitBilinearMap F k hk (bitsAddCyclic k))) (t : BinTree (R.attach 0).V),
      (R.attach 0).IsLoopless ∧
      (R.attach 0).IsExecTree t ∧
      R.cost ≤ 2 ^ (k + 1) ∧
      (R.attach 0).execTreeCost t ≤ 2 ^ (k + 1) ∧
      (R.attach 0).execTreeOpCount t ≤ 10 * 2 ^ k * k := by
  have hk_eq : k = (k - 1) + 1 := by omega
  have hpr : IsPrincipalRoot ρ (2 ^ k) := by
    rw [hk_eq]
    exact IsPrincipalRoot.of_pow_two_pow_eq_neg_one hneg
  have hρ_pow : ρ ^ (2 ^ k) = 1 := hpr.pow_eq_one
  let ρinv : F := ρ ^ (2 ^ k - 1)
  have hρ_mul : ρ * ρinv = 1 := by
    dsimp only [ρinv]
    rw [← pow_succ', show (2 ^ k - 1) + 1 = 2 ^ k by
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide); omega, hρ_pow]
  have hneg_inv : ρinv ^ (2 ^ (k - 1)) = -1 := by
    dsimp only [ρinv]
    rw [← pow_mul, mul_comm, pow_mul, hneg]
    have hodd : Odd (2 ^ k - 1) := by
      have h2k : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      have heven : Even (2 ^ k) :=
        ⟨2 ^ (k - 1), by
          have hpow : 2 ^ k = 2 ^ (k - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hk]
          omega⟩
      rcases heven with ⟨m, hm⟩
      exact ⟨m - 1, by omega⟩
    exact hodd.neg_one_pow
  obtain ⟨u2, hu2⟩ := h2
  let scale : F := ((u2⁻¹ : Fˣ) : F) ^ k
  have hscale_mul : scale * ((2 ^ k : ℕ) : F) = 1 := by
    dsimp only [scale]
    push_cast
    rw [← hu2, ← mul_pow, Units.inv_mul, one_pow]
  let fwdB : Fin k → Bool → Bool → F := fun _ a b => if a && b then -1 else 1
  let fwdTw : Fin k → (Fin k → Bool) → Bool → F := fun s a b =>
    if b then ρ ^ (2 ^ s.1 * ∑ i : Fin k, if i.1 < k - 1 - s.1 ∧ a i then 2 ^ i.1 else 0) else 1
  let invTw : Fin k → (Fin k → Bool) → Bool → F := fun s c b =>
    if b then ρinv ^ (2 ^ s.1 * ∑ i : Fin k, if i.1 < k - 1 - s.1 ∧ c i then 2 ^ i.1 else 0) else 1
  refine bitBilinearMap_upper_of_transform F k hk (bitsAddCyclic k) fwdB fwdB fwdTw invTw scale
    ?_ ?_ ?_
  · intro s a₁ a₂ b h
    dsimp only [fwdTw]
    by_cases hb : b = true
    · simp only [hb, ↓reduceIte]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i.1 < k - 1 - s.1
      · simp [hi, h i hi]
      · simp [hi]
    · simp [hb]
  · intro s c₁ c₂ b h
    dsimp only [invTw]
    by_cases hb : b = true
    · simp only [hb, ↓reduceIte]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i.1 < k - 1 - s.1
      · simp [hi, h i hi]
      · simp [hi]
    · simp [hb]
  · intro a b z
    have hsum_eq :
        (∑ c : Fin k → Bool,
          (∏ s : Fin k, fwdB s (a ⟨k - 1 - s.1, by omega⟩) (c s) * fwdTw s a (c s)) *
          (∏ s : Fin k, fwdB s (b ⟨k - 1 - s.1, by omega⟩) (c s) * fwdTw s b (c s)) *
          (∏ s : Fin k, fwdB s (c ⟨k - 1 - s.1, by omega⟩) (z s) * invTw s c (z s))) =
        ∑ c : Fin (2 ^ k),
          ρ ^ (bitsVal a * c.1) * ρ ^ (bitsVal b * c.1) * ρinv ^ (c.1 * bitsVal z) := by
      refine Fintype.sum_equiv (bitsEquiv k) _ _ fun c => ?_
      rw [dftCyclic_factorization hk hneg a c, dftCyclic_factorization hk hneg b c,
        dftCyclic_factorization hk hneg_inv c z]
      rfl
    rw [hsum_eq]
    have hpow_combine : ∀ c : Fin (2 ^ k),
        ρ ^ (bitsVal a * c.1) * ρ ^ (bitsVal b * c.1) * ρinv ^ (c.1 * bitsVal z) =
        (ρ ^ (bitsVal a + bitsVal b + (-(bitsEquiv k z) : Fin (2 ^ k)).1)) ^ c.1 := by
      intro c
      have hneg_mod : ρinv ^ (c.1 * bitsVal z) =
          ρ ^ ((-(bitsEquiv k z) : Fin (2 ^ k)).1 * c.1) := by
        have hdvd : 2 ^ k ∣ (bitsVal z + (-(bitsEquiv k z) : Fin (2 ^ k)).1) := by
          rw [Nat.dvd_iff_mod_eq_zero]
          have hadd := Fin.val_add (bitsEquiv k z) (-(bitsEquiv k z))
          rw [add_neg_cancel] at hadd
          exact hadd.symm
        rcases hdvd with ⟨q, hq⟩
        have h1 : ρ ^ (bitsVal z * c.1) * ρ ^ ((-(bitsEquiv k z) : Fin (2 ^ k)).1 * c.1) = 1 := by
          rw [← pow_add, ← add_mul, hq, mul_assoc, pow_mul, hρ_pow, one_pow]
        have h2 : ρ ^ (bitsVal z * c.1) * ρinv ^ (c.1 * bitsVal z) = 1 := by
          rw [mul_comm c.1 (bitsVal z), ← mul_pow, hρ_mul, one_pow]
        calc ρinv ^ (c.1 * bitsVal z)
            = 1 * ρinv ^ (c.1 * bitsVal z) := (one_mul _).symm
          _ = (ρ ^ ((-(bitsEquiv k z) : Fin (2 ^ k)).1 * c.1) * ρ ^ (bitsVal z * c.1)) *
                ρinv ^ (c.1 * bitsVal z) := by rw [mul_comm _ (ρ ^ _), h1]
          _ = ρ ^ ((-(bitsEquiv k z) : Fin (2 ^ k)).1 * c.1) *
                (ρ ^ (bitsVal z * c.1) * ρinv ^ (c.1 * bitsVal z)) := by ring
          _ = ρ ^ ((-(bitsEquiv k z) : Fin (2 ^ k)).1 * c.1) := by rw [h2, mul_one]
      rw [hneg_mod, ← pow_add, ← pow_add, ← add_mul, ← add_mul, pow_mul]
    rw [Finset.sum_congr rfl fun c _ => hpow_combine c, Fin.sum_univ_eq_sum_range,
      hpr.geom_sum_pow]
    have hdvd_iff :
        (2 ^ k ∣ bitsVal a + bitsVal b + (-(bitsEquiv k z) : Fin (2 ^ k)).1) ↔
        bitsAddCyclic k a b = z := by
      rw [Nat.dvd_iff_mod_eq_zero, bitsAddCyclic, Equiv.symm_apply_eq]
      have hval : ((bitsEquiv k a + bitsEquiv k b + -(bitsEquiv k z) : Fin (2 ^ k)) : ℕ) =
          (bitsVal a + bitsVal b + (-(bitsEquiv k z) : Fin (2 ^ k)).1) % 2 ^ k := by
        simp only [Fin.val_add, Nat.mod_add_mod, bitsEquiv_apply_val]
      rw [← hval, Fin.val_eq_zero_iff, add_neg_eq_zero]
    by_cases h : bitsAddCyclic k a b = z
    · simp only [hdvd_iff.mpr h, h, ↓reduceIte]
      exact hscale_mul
    · simp only [mt hdvd_iff.mp h, h, ↓reduceIte, mul_zero]

private lemma bitBilinearMap_upper_of_pointwise {F : Type*} [CommRing F] (k : ℕ) (hk : 0 < k)
    (opBit : Bool → Bool → Bool) (fwd inv : Bool → Bool → F) (scale factor : F)
    (hscale : scale * factor ^ k = 1)
    (hbit : ∀ a b z : Bool, (∑ c : Bool, fwd a c * fwd b c * inv c z) =
      if opBit a b = z then factor else 0) :
    ∃ (R : Realization (bitBilinearMap F k hk (fun a b i => opBit (a i) (b i))))
      (t : BinTree (R.attach 0).V),
      (R.attach 0).IsLoopless ∧ (R.attach 0).IsExecTree t ∧ R.cost ≤ 2 ^ (k + 1) ∧
      (R.attach 0).execTreeCost t ≤ 2 ^ (k + 1) ∧
      (R.attach 0).execTreeOpCount t ≤ 10 * 2 ^ k * k := by
  let fwdS : Fin k → Bool → Bool → F := fun _ => fwd
  let invS : Fin k → Bool → Bool → F := fun _ => inv
  let oneTw : Fin k → (Fin k → Bool) → Bool → F := fun _ _ _ => 1
  refine bitBilinearMap_upper_of_transform F k hk (fun a b i => opBit (a i) (b i))
    fwdS invS oneTw oneTw scale (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) fun a b z => ?_
  have hreidx : ∀ c : Fin k → Bool,
      (∏ s : Fin k, fwd (a ⟨k - 1 - s.1, by omega⟩) (c s) * 1) *
      (∏ s : Fin k, fwd (b ⟨k - 1 - s.1, by omega⟩) (c s) * 1) *
      (∏ s : Fin k, inv (c ⟨k - 1 - s.1, by omega⟩) (z s) * 1) =
      ∏ s : Fin k,
        fwd (a ⟨k - 1 - s.1, by omega⟩) (c s) * fwd (b ⟨k - 1 - s.1, by omega⟩) (c s) *
          inv (c s) (z ⟨k - 1 - s.1, by omega⟩) := fun c => by
    have hrev : (∏ s : Fin k, inv (c ⟨k - 1 - s.1, by omega⟩) (z s) * 1) =
        ∏ s : Fin k, inv (c s) (z ⟨k - 1 - s.1, by omega⟩) := by
      let rev : Fin k ≃ Fin k :=
        { toFun := fun s => ⟨k - 1 - s.1, by omega⟩
          invFun := fun s => ⟨k - 1 - s.1, by omega⟩
          left_inv := fun s => Fin.ext (by dsimp; omega)
          right_inv := fun s => Fin.ext (by dsimp; omega) }
      refine (Fintype.prod_equiv rev _ _ fun s => ?_).symm
      simp only [rev, Equiv.coe_fn_mk, mul_one]
      have hkk : (⟨k - 1 - (k - 1 - s.1), by omega⟩ : Fin k) = s := Fin.ext (by dsimp only; omega)
      rw [hkk]
    rw [hrev, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ => by simp only [mul_one]
  rw [Finset.sum_congr rfl fun c _ => hreidx c,
    ← Fintype.prod_sum (fun (s : Fin k) (cs : Bool) => fwd (a ⟨k - 1 - s.1, by omega⟩) cs *
      fwd (b ⟨k - 1 - s.1, by omega⟩) cs * inv cs (z ⟨k - 1 - s.1, by omega⟩)),
    Finset.prod_congr rfl fun s _ =>
      hbit (a ⟨k - 1 - s.1, by omega⟩) (b ⟨k - 1 - s.1, by omega⟩) (z ⟨k - 1 - s.1, by omega⟩)]
  by_cases h : (fun i => opBit (a i) (b i)) = z
  · simp only [h, ↓reduceIte]
    have hall : ∀ s : Fin k,
        opBit (a ⟨k - 1 - s.1, by omega⟩) (b ⟨k - 1 - s.1, by omega⟩) =
          z ⟨k - 1 - s.1, by omega⟩ := fun s => congrFun h ⟨k - 1 - s.1, by omega⟩
    simp only [hall, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact hscale
  · simp only [h, ↓reduceIte]
    have hex : ∃ s : Fin k,
        opBit (a ⟨k - 1 - s.1, by omega⟩) (b ⟨k - 1 - s.1, by omega⟩) ≠
          z ⟨k - 1 - s.1, by omega⟩ := by
      by_contra hall; push Not at hall
      apply h; funext i
      have hi := hall ⟨k - 1 - i.1, by omega⟩
      have hkk : (⟨k - 1 - (k - 1 - i.1), by omega⟩ : Fin k) = i := Fin.ext (by dsimp only; omega)
      rwa [hkk] at hi
    rcases hex with ⟨s, hs⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs]), mul_zero]

/-- **Lemma 5.10 (Part 2, `F[ℤ_2^k]`)**: Whenever `IsUnit (2 : F)`, the elementary Abelian group
algebra product on `F[ℤ_2^k]` (`bitBilinearMap` for `bitsXor k`) is computed in
`execTreeCost ≤ 2^{k+1}` and `execTreeOpCount ≤ 10 * 2^k * k` (`O(2^k k)` operations). -/
theorem lemma_5_10_groupAlg_elemAbelian (F : Type*) [CommRing F] (k : ℕ) (hk : 0 < k)
    (h2 : IsUnit (2 : F)) :
    ∃ (R : Realization (bitBilinearMap F k hk (bitsXor k))) (t : BinTree (R.attach 0).V),
      (R.attach 0).IsLoopless ∧
      (R.attach 0).IsExecTree t ∧
      R.cost ≤ 2 ^ (k + 1) ∧
      (R.attach 0).execTreeCost t ≤ 2 ^ (k + 1) ∧
      (R.attach 0).execTreeOpCount t ≤ 10 * 2 ^ k * k := by
  obtain ⟨u2, hu2⟩ := h2
  have hscale : ((u2⁻¹ : Fˣ) : F) ^ k * (2 : F) ^ k = 1 := by
    rw [← hu2, ← mul_pow, Units.inv_mul, one_pow]
  exact bitBilinearMap_upper_of_pointwise k hk xor
    (fun a b => if a && b then (-1 : F) else 1) (fun a b => if a && b then (-1 : F) else 1)
    (((u2⁻¹ : Fˣ) : F) ^ k) (2 : F) hscale fun a b z => by
      cases a <;> cases b <;> cases z <;> simp <;> ring

/-- **Section 5.6 (Intersection semigroup algebra `F[({0,1}^k, ∩)]`)**: Computed in
`execTreeCost ≤ 2^{k+1}` and `execTreeOpCount ≤ 10 * 2^k * k` (`O(2^k k)` operations) over any
commutative ring `F`. -/
theorem semigroup_inter_product (F : Type*) [CommRing F] (k : ℕ) (hk : 0 < k) :
    ∃ (R : Realization (bitBilinearMap F k hk (bitsAnd k))) (t : BinTree (R.attach 0).V),
      (R.attach 0).IsLoopless ∧
      (R.attach 0).IsExecTree t ∧
      R.cost ≤ 2 ^ (k + 1) ∧
      (R.attach 0).execTreeCost t ≤ 2 ^ (k + 1) ∧
      (R.attach 0).execTreeOpCount t ≤ 10 * 2 ^ k * k :=
  bitBilinearMap_upper_of_pointwise k hk and
    (fun a c => if (!c) || a then (1 : F) else 0)
    (fun c z => if z = c then (1 : F) else if (!z) && c then -1 else 0) 1 1 (by simp)
    fun a b z => by cases a <;> cases b <;> cases z <;> simp

/-- **Section 5.6 (Union semigroup algebra `F[({0,1}^k, ∪)]`)**: Computed in
`execTreeCost ≤ 2^{k+1}` and `execTreeOpCount ≤ 10 * 2^k * k` (`O(2^k k)` operations) over any
commutative ring `F`. -/
theorem semigroup_union_product (F : Type*) [CommRing F] (k : ℕ) (hk : 0 < k) :
    ∃ (R : Realization (bitBilinearMap F k hk (bitsOr k))) (t : BinTree (R.attach 0).V),
      (R.attach 0).IsLoopless ∧
      (R.attach 0).IsExecTree t ∧
      R.cost ≤ 2 ^ (k + 1) ∧
      (R.attach 0).execTreeCost t ≤ 2 ^ (k + 1) ∧
      (R.attach 0).execTreeOpCount t ≤ 10 * 2 ^ k * k :=
  bitBilinearMap_upper_of_pointwise k hk or
    (fun a c => if (!a) || c then (1 : F) else 0)
    (fun c z => if z = c then (1 : F) else if (!c) && z then -1 else 0) 1 1 (by simp)
    fun a b z => by cases a <;> cases b <;> cases z <;> simp

end Papers.toc_v018a016
