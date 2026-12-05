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

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Papers.toc_v018a016.Realization

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Concrete Multilinear Maps of Section 3

This module constructs the benchmark socketed multilinear maps of Section 3 of Per Austrin,
Petteri Kaski, and Kaie Kubjas, *Tensor Network Complexity of Multilinear Maps* (Theory of
Computing, 2022, doi:10.4086/toc.2022.v018a016), together with their exact evaluation formulas:

* **`SocketedMap.ofHatTensor`**: canonical constructor from a fine-grained tensor.
* **Permanent and determinant `n`-linear forms (§3.2)**: `permMap`, `permMap_apply_eq_permanent`,
  `detMap`, `detMap_apply_eq_det`.
* **Matrix multiplication bilinear map `⟨n, r, m⟩` (§3.3)**: `matMulMap`, `matMulMap_apply`.
* **Uniform `ℓ`-linear Kruskal operator `⟨n, ..., n | r⟩` (§3.5)**: `kruskalMap`,
  `kruskalMap_apply`.
* **Homomorphism-counting `P`-linear form (§3.6)**: `homFormMap`, `homFormMap_apply`.

All declarations live under `namespace Papers.toc_v018a016` under standard Lean axioms.
-/

public section

namespace Papers.toc_v018a016

open scoped BigOperators SocketedMap

/-- Construct a `SocketedMap.{0}` directly from its fine-grained tensor
`hat : (∀ k, Position (inModes k) (inIdx k)) → Position outModes outIdx → F`. -/
@[expose] def SocketedMap.ofHatTensor {F : Type*} [CommSemiring F]
    (arity : ℕ) (arity_pos : 0 < arity)
    (inModes : Fin arity → Type) [∀ k, Fintype (inModes k)] [∀ k, DecidableEq (inModes k)]
    [∀ k, Nonempty (inModes k)]
    (outModes : Type) [Fintype outModes] [DecidableEq outModes]
    (inIdx : ∀ k, inModes k → Type) [∀ k e, Fintype (inIdx k e)] [∀ k e, DecidableEq (inIdx k e)]
    [∀ k e, Nonempty (inIdx k e)]
    (outIdx : outModes → Type) [∀ e, Fintype (outIdx e)] [∀ e, DecidableEq (outIdx e)]
    [∀ e, Nonempty (outIdx e)]
    (hat : (∀ k : Fin arity, Position (inModes k) (inIdx k)) → Position outModes outIdx → F) :
    SocketedMap.{0} F where
  arity := arity
  arity_pos := arity_pos
  inModes := inModes
  fintypeInModes := inferInstance
  decEqInModes := inferInstance
  nonemptyInModes := inferInstance
  outModes := outModes
  fintypeOutModes := inferInstance
  decEqOutModes := inferInstance
  inIdx := inIdx
  fintypeInIdx := inferInstance
  decEqInIdx := inferInstance
  nonemptyInIdx := inferInstance
  outIdx := outIdx
  fintypeOutIdx := inferInstance
  decEqOutIdx := inferInstance
  nonemptyOutIdx := inferInstance
  map :=
    { toFun := fun X j' =>
        ∑ j : (∀ k : Fin arity, Position (inModes k) (inIdx k)),
          hat j j' * ∏ k : Fin arity, X k (j k)
      map_update_add' := fun X r x y => by
        classical
        funext j'
        simp only [Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hprod : ∀ z : ModeTensor F (inModes r) (inIdx r),
            (∏ k : Fin arity, Function.update X r z k (j k)) =
              z (j r) * ∏ k ∈ Finset.univ.erase r, X k (j k) := fun z => by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), Function.update_self]
          congr 1
          exact Finset.prod_congr rfl fun k hk => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        rw [hprod (x + y), hprod x, hprod y, Pi.add_apply]; ring
      map_update_smul' := fun X r c x => by
        classical
        funext j'
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hprod : ∀ z : ModeTensor F (inModes r) (inIdx r),
            (∏ k : Fin arity, Function.update X r z k (j k)) =
              z (j r) * ∏ k ∈ Finset.univ.erase r, X k (j k) := fun z => by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), Function.update_self]
          congr 1
          exact Finset.prod_congr rfl fun k hk => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        rw [hprod (c • x), hprod x, Pi.smul_apply, smul_eq_mul]; ring }

/-- Fine-grained tensor of `SocketedMap.ofHatTensor` recovers `hat`. -/
theorem SocketedMap.hatTensor_ofHatTensor {F : Type*} [CommSemiring F]
    {arity : ℕ} {arity_pos : 0 < arity}
    {inModes : Fin arity → Type} [∀ k, Fintype (inModes k)] [∀ k, DecidableEq (inModes k)]
    [∀ k, Nonempty (inModes k)]
    {outModes : Type} [Fintype outModes] [DecidableEq outModes]
    {inIdx : ∀ k, inModes k → Type} [∀ k e, Fintype (inIdx k e)] [∀ k e, DecidableEq (inIdx k e)]
    [∀ k e, Nonempty (inIdx k e)]
    {outIdx : outModes → Type} [∀ e, Fintype (outIdx e)] [∀ e, DecidableEq (outIdx e)]
    [∀ e, Nonempty (outIdx e)]
    (hat : (∀ k : Fin arity, Position (inModes k) (inIdx k)) → Position outModes outIdx → F)
    (j : ∀ k : Fin arity, Position (inModes k) (inIdx k)) (j' : Position outModes outIdx) :
    (SocketedMap.ofHatTensor arity arity_pos inModes outModes inIdx outIdx hat).hatTensor
        ((SocketedMap.ofHatTensor arity arity_pos inModes outModes inIdx outIdx hat).combinePos
          j j') =
      hat j j' := by
  classical
  rw [SocketedMap.hatTensor_eq_map_basis]
  change ∑ j₁ : (∀ k : Fin arity, Position (inModes k) (inIdx k)),
      hat j₁ j' * ∏ k : Fin arity, basisTensor (j k) (j₁ k) = hat j j'
  rw [Finset.sum_eq_single j]
  · simp [basisTensor_self]
  · intro j₁ _ hj₁
    have hex : ∃ k, j₁ k ≠ j k := by
      by_contra hall; push Not at hall; exact hj₁ (funext hall)
    rcases hex with ⟨k, hk⟩
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ k) (basisTensor_ne hk))
  · intro h; exact absurd (Finset.mem_univ j) h

/-- **Section 3.2: Permanent `n`-linear form** on the `n` rows of an `n × n` matrix (`n ≥ 1`). -/
@[expose] noncomputable def permMap (F : Type*) [CommSemiring F] (n : ℕ) (hn : 0 < n) :
    SocketedMap.{0} F :=
  @SocketedMap.ofHatTensor F _ n hn (fun _ => PUnit.{1}) inferInstance inferInstance inferInstance
    PEmpty.{1} inferInstance inferInstance
    (fun _ _ => Fin n) inferInstance inferInstance (fun _ _ => ⟨⟨0, hn⟩⟩)
    (fun e => e.elim) (fun e => e.elim) (fun e => e.elim) (fun e => e.elim)
    fun j _ => by
      classical
      exact if Function.Bijective (fun k : Fin n => j k PUnit.unit) then 1 else 0

/-- `permMap` is a multilinear form. -/
theorem isForm_permMap (F : Type*) [CommSemiring F] (n : ℕ) (hn : 0 < n) :
    (permMap F n hn).IsForm := by
  rw [SocketedMap.isForm_iff]
  change IsEmpty PEmpty.{1}
  exact inferInstance

/-- Fine-grained tensor of `permMap`. -/
theorem hatTensor_permMap {F : Type*} [CommSemiring F] {n : ℕ} (hn : 0 < n)
    (j : ∀ _ : Fin n, Position PUnit.{1} (fun _ => Fin n))
    (j' : Position PEmpty.{1} (fun e => e.elim)) :
    (permMap F n hn).hatTensor ((permMap F n hn).combinePos j j') =
      by classical exact
        if Function.Bijective (fun k : Fin n => j k PUnit.unit) then 1 else 0 := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let _ : ∀ e : PEmpty.{1}, Fintype e.elim := fun e => e.elim
  let _ : ∀ e : PEmpty.{1}, DecidableEq e.elim := fun e => e.elim
  let _ : ∀ e : PEmpty.{1}, Nonempty e.elim := fun e => e.elim
  exact SocketedMap.hatTensor_ofHatTensor _ j j'

/-- `permMap` evaluates `Matrix.permanent` on an `n × n` matrix (§3.2). -/
theorem permMap_apply_eq_permanent {F : Type*} [CommSemiring F] {n : ℕ} (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) F) (u : Position PEmpty.{1} (fun e => e.elim)) :
    (permMap F n hn).map (fun i p => M i (p PUnit.unit)) u = M.permanent := by
  classical
  have hmap : (permMap F n hn).map (fun i p => M i (p PUnit.unit)) u =
      ∑ j : (∀ _ : Fin n, Position PUnit.{1} (fun _ => Fin n)),
        (if Function.Bijective (fun k : Fin n => j k PUnit.unit) then (1 : F) else 0) *
          ∏ k : Fin n, M k (j k PUnit.unit) :=
    Finset.sum_congr rfl fun j _ => by congr 1
  have hrhs : M.permanent = ∑ σ : Equiv.Perm (Fin n), ∏ k : Fin n, M k (σ k) := by
    rw [Matrix.permanent]
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun σ => ?_
    exact Fintype.prod_equiv σ _ _ fun k => by simp
  rw [hmap, hrhs]
  let eFn : (Fin n → Fin n) ≃ (∀ _ : Fin n, Position PUnit.{1} (fun _ => Fin n)) :=
    { toFun := fun f k _ => f k
      invFun := fun j k => j k PUnit.unit
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.sum_equiv eFn _ _ fun _ => rfl]
  simp only [eFn, Equiv.coe_fn_mk, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  refine (Finset.sum_bij (fun (σ : Equiv.Perm (Fin n)) _ => (σ : Fin n → Fin n)) ?_ ?_ ?_ ?_).symm
  · intro σ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩
  · intro σ₁ _ σ₂ _ h; exact Equiv.coe_fn_injective h
  · intro f hf
    exact ⟨Equiv.ofBijective f (Finset.mem_filter.mp hf).2, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

/-- **Section 3.2: Determinant `n`-linear form** on the `n` rows of an `n × n` matrix (`n ≥ 1`). -/
@[expose] noncomputable def detMap (F : Type*) [CommRing F] (n : ℕ) (hn : 0 < n) :
    SocketedMap.{0} F :=
  @SocketedMap.ofHatTensor F _ n hn (fun _ => PUnit.{1}) inferInstance inferInstance inferInstance
    PEmpty.{1} inferInstance inferInstance
    (fun _ _ => Fin n) inferInstance inferInstance (fun _ _ => ⟨⟨0, hn⟩⟩)
    (fun e => e.elim) (fun e => e.elim) (fun e => e.elim) (fun e => e.elim)
    fun j _ => by
      classical
      exact
        if h : Function.Bijective (fun k : Fin n => j k PUnit.unit) then
          (Equiv.Perm.sign (Equiv.ofBijective (fun k : Fin n => j k PUnit.unit) h) : ℤ)
        else 0

/-- `detMap` is a multilinear form. -/
theorem isForm_detMap (F : Type*) [CommRing F] (n : ℕ) (hn : 0 < n) :
    (detMap F n hn).IsForm := by
  rw [SocketedMap.isForm_iff]
  change IsEmpty PEmpty.{1}
  exact inferInstance

/-- Fine-grained tensor of `detMap`. -/
theorem hatTensor_detMap {F : Type*} [CommRing F] {n : ℕ} (hn : 0 < n)
    (j : ∀ _ : Fin n, Position PUnit.{1} (fun _ => Fin n))
    (j' : Position PEmpty.{1} (fun e => e.elim)) :
    (detMap F n hn).hatTensor ((detMap F n hn).combinePos j j') =
      by classical exact
        if h : Function.Bijective (fun k : Fin n => j k PUnit.unit) then
          (Equiv.Perm.sign (Equiv.ofBijective (fun k : Fin n => j k PUnit.unit) h) : ℤ)
        else 0 := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let _ : ∀ e : PEmpty.{1}, Fintype e.elim := fun e => e.elim
  let _ : ∀ e : PEmpty.{1}, DecidableEq e.elim := fun e => e.elim
  let _ : ∀ e : PEmpty.{1}, Nonempty e.elim := fun e => e.elim
  exact SocketedMap.hatTensor_ofHatTensor _ j j'

/-- `detMap` evaluates `Matrix.det` on an `n × n` matrix (§3.2). -/
theorem detMap_apply_eq_det {F : Type*} [CommRing F] {n : ℕ} (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) F) (u : Position PEmpty.{1} (fun e => e.elim)) :
    (detMap F n hn).map (fun i p => M i (p PUnit.unit)) u = M.det := by
  classical
  rw [Matrix.det_apply]
  change ∑ j : (∀ _ : Fin n, Position PUnit.{1} (fun _ => Fin n)),
      (if h : Function.Bijective (fun k : Fin n => j k PUnit.unit) then
        ((Equiv.Perm.sign (Equiv.ofBijective (fun k : Fin n => j k PUnit.unit) h) : ℤ) : F)
       else 0) * ∏ k : Fin n, M k (j k PUnit.unit) =
    ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ k : Fin n, M (σ k) k
  have hrhs : (∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ k : Fin n, M (σ k) k) =
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : F) * ∏ k : Fin n, M k (σ k) := by
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun σ => ?_
    simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, Units.smul_def, zsmul_eq_mul]
    congr 1
    exact Fintype.prod_equiv σ _ _ fun k => by simp
  rw [hrhs]
  let eFn : (Fin n → Fin n) ≃ (∀ _ : Fin n, Position PUnit.{1} (fun _ => Fin n)) :=
    { toFun := fun f k _ => f k
      invFun := fun j k => j k PUnit.unit
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.sum_equiv eFn _ _ fun _ => rfl]
  simp only [eFn, Equiv.coe_fn_mk, dite_mul, zero_mul]
  rw [← Finset.sum_filter_of_ne (p := fun f : Fin n → Fin n => Function.Bijective f)]
  · refine (Finset.sum_bij (fun (σ : Equiv.Perm (Fin n)) _ => (σ : Fin n → Fin n)) ?_ ?_ ?_ ?_).symm
    · intro σ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩
    · intro σ₁ _ σ₂ _ h; exact Equiv.coe_fn_injective h
    · intro f hf
      exact ⟨Equiv.ofBijective f (Finset.mem_filter.mp hf).2, Finset.mem_univ _, rfl⟩
    · intro σ _
      simp only [σ.bijective, ↓reduceDIte]
      have hEq : Equiv.ofBijective (σ : Fin n → Fin n) σ.bijective = σ := by ext x; rfl
      rw [hEq]
  · intro f _ hne
    by_contra hnot
    exact hne (by simp only [show ¬ Function.Bijective (fun k => f k) from hnot, ↓reduceDIte])

/-- Input index type family for matrix multiplication `⟨n, r, m⟩`. -/
@[expose] def matMulInIdx (n r m : ℕ) (k e : Fin 2) : Type :=
  match k.1, e.1 with
  | 0, 0 => Fin n
  | 0, _ => Fin r
  | _, 0 => Fin r
  | _, _ => Fin m

/-- Output index type family for matrix multiplication `⟨n, r, m⟩`. -/
@[expose] def matMulOutIdx (n m : ℕ) (e : Fin 2) : Type :=
  match e.1 with
  | 0 => Fin n
  | _ => Fin m

/-- Fintype instance for `matMulInIdx`. -/
scoped instance instFintypeMatMulInIdx (n r m : ℕ) :
    ∀ k e : Fin 2, Fintype (matMulInIdx n r m k e)
  | ⟨0, _⟩, ⟨0, _⟩ => inferInstanceAs (Fintype (Fin n))
  | ⟨0, _⟩, ⟨_ + 1, _⟩ => inferInstanceAs (Fintype (Fin r))
  | ⟨_ + 1, _⟩, ⟨0, _⟩ => inferInstanceAs (Fintype (Fin r))
  | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩ => inferInstanceAs (Fintype (Fin m))

/-- DecidableEq instance for `matMulInIdx`. -/
scoped instance instDecEqMatMulInIdx (n r m : ℕ) :
    ∀ k e : Fin 2, DecidableEq (matMulInIdx n r m k e)
  | ⟨0, _⟩, ⟨0, _⟩ => inferInstanceAs (DecidableEq (Fin n))
  | ⟨0, _⟩, ⟨_ + 1, _⟩ => inferInstanceAs (DecidableEq (Fin r))
  | ⟨_ + 1, _⟩, ⟨0, _⟩ => inferInstanceAs (DecidableEq (Fin r))
  | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩ => inferInstanceAs (DecidableEq (Fin m))

/-- Nonempty witness for `matMulInIdx`. -/
theorem nonemptyMatMulInIdx (n r m : ℕ) (hn : 0 < n) (hr : 0 < r)
    (hm : 0 < m) : ∀ k e : Fin 2, Nonempty (matMulInIdx n r m k e)
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨⟨0, hn⟩⟩
  | ⟨0, _⟩, ⟨_ + 1, _⟩ => ⟨⟨0, hr⟩⟩
  | ⟨_ + 1, _⟩, ⟨0, _⟩ => ⟨⟨0, hr⟩⟩
  | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩ => ⟨⟨0, hm⟩⟩

/-- Fintype instance for `matMulOutIdx`. -/
scoped instance instFintypeMatMulOutIdx (n m : ℕ) :
    ∀ e : Fin 2, Fintype (matMulOutIdx n m e)
  | ⟨0, _⟩ => inferInstanceAs (Fintype (Fin n))
  | ⟨_ + 1, _⟩ => inferInstanceAs (Fintype (Fin m))

/-- DecidableEq instance for `matMulOutIdx`. -/
scoped instance instDecEqMatMulOutIdx (n m : ℕ) :
    ∀ e : Fin 2, DecidableEq (matMulOutIdx n m e)
  | ⟨0, _⟩ => inferInstanceAs (DecidableEq (Fin n))
  | ⟨_ + 1, _⟩ => inferInstanceAs (DecidableEq (Fin m))

/-- Nonempty witness for `matMulOutIdx`. -/
theorem nonemptyMatMulOutIdx (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    ∀ e : Fin 2, Nonempty (matMulOutIdx n m e)
  | ⟨0, _⟩ => ⟨⟨0, hn⟩⟩
  | ⟨_ + 1, _⟩ => ⟨⟨0, hm⟩⟩

/-- **Section 3.3: Matrix multiplication bilinear map** `⟨n, r, m⟩` (`n, r, m ≥ 1`). -/
@[expose] noncomputable def matMulMap (F : Type*) [CommSemiring F] (n r m : ℕ) (hn : 0 < n)
    (hr : 0 < r) (hm : 0 < m) : SocketedMap.{0} F :=
  @SocketedMap.ofHatTensor F _ 2 (by omega) (fun _ => Fin 2)
    inferInstance inferInstance inferInstance (Fin 2) inferInstance inferInstance
    (matMulInIdx n r m) (instFintypeMatMulInIdx n r m) (instDecEqMatMulInIdx n r m)
    (nonemptyMatMulInIdx n r m hn hr hm)
    (matMulOutIdx n m) (instFintypeMatMulOutIdx n m) (instDecEqMatMulOutIdx n m)
    (nonemptyMatMulOutIdx n m hn hm)
    fun j j' => by
      classical
      exact if (j 0 0 : Fin n) = (j' 0 : Fin n) ∧ (j 0 1 : Fin r) = (j 1 0 : Fin r) ∧
          (j 1 1 : Fin m) = (j' 1 : Fin m) then 1 else 0

/-- `matMulMap` evaluates `A * B` on an `n × r` matrix `A` and an `r × m` matrix `B` (§3.3). -/
theorem matMulMap_apply {F : Type*} [CommSemiring F] {n r m : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hm : 0 < m)
    (A : Matrix (Fin n) (Fin r) F) (B : Matrix (Fin r) (Fin m) F)
    (i : Fin n) (j : Fin m) :
    (matMulMap F n r m hn hr hm).map
        (fun k (p : Position (Fin 2) (matMulInIdx n r m k)) => match k with
          | ⟨0, _⟩ => A (p 0) (p 1)
          | ⟨1, _⟩ => B (p 0) (p 1))
        (fun (e : Fin 2) => match e with | ⟨0, _⟩ => i | ⟨1, _⟩ => j) =
      (A * B) i j := by
  classical
  rw [Matrix.mul_apply]
  have hmap : (matMulMap F n r m hn hr hm).map
        (fun k (p : Position (Fin 2) (matMulInIdx n r m k)) => match k with
          | ⟨0, _⟩ => A (p 0) (p 1)
          | ⟨1, _⟩ => B (p 0) (p 1))
        (fun (e : Fin 2) => match e with | ⟨0, _⟩ => i | ⟨1, _⟩ => j) =
      ∑ x : (∀ k : Fin 2, Position (Fin 2) (matMulInIdx n r m k)),
        (if (x 0 0 : Fin n) = i ∧ (x 0 1 : Fin r) = (x 1 0 : Fin r) ∧ (x 1 1 : Fin m) = j
         then (1 : F) else 0) *
          ∏ k : Fin 2, (match k with
            | ⟨0, _⟩ => A (x 0 0) (x 0 1)
            | ⟨1, _⟩ => B (x 1 0) (x 1 1)) := by
    refine Finset.sum_congr rfl fun x _ => by congr 1
  rw [hmap]
  simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  let mkX : Fin r → ∀ k : Fin 2, Position (Fin 2) (matMulInIdx n r m k) := fun t k e =>
    match k, e with
    | ⟨0, _⟩, ⟨0, _⟩ => i
    | ⟨0, _⟩, ⟨1, _⟩ => t
    | ⟨1, _⟩, ⟨0, _⟩ => t
    | ⟨1, _⟩, ⟨1, _⟩ => j
  refine (Finset.sum_bij (fun t _ => mkX t) ?_ ?_ ?_ ?_).symm
  · intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl, rfl⟩
  · intro t₁ _ t₂ _ h
    exact congrFun (congrFun h 0) 1
  · intro x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨h00, h01, h11⟩
    refine ⟨x 0 1, Finset.mem_univ _, ?_⟩
    funext k e
    fin_cases k <;> fin_cases e
    · exact h00.symm
    · rfl
    · exact h01
    · exact h11.symm
  · intro t _; simp [Fin.prod_univ_two, mkX]

/-- Input index type family for the `ℓ`-linear Kruskal operator `⟨n, ..., n | r⟩`. -/
@[expose] def kruskalInIdx (n r : ℕ) (ℓ : ℕ) (_ : Fin ℓ) (b : Bool) : Type :=
  match b with
  | true => Fin n
  | false => Fin r

/-- Fintype instance for `kruskalInIdx`. -/
scoped instance instFintypeKruskalInIdx (n r ℓ : ℕ) :
    ∀ k b, Fintype (kruskalInIdx n r ℓ k b)
  | _, true => inferInstanceAs (Fintype (Fin n))
  | _, false => inferInstanceAs (Fintype (Fin r))

/-- DecidableEq instance for `kruskalInIdx`. -/
scoped instance instDecEqKruskalInIdx (n r ℓ : ℕ) :
    ∀ k b, DecidableEq (kruskalInIdx n r ℓ k b)
  | _, true => inferInstanceAs (DecidableEq (Fin n))
  | _, false => inferInstanceAs (DecidableEq (Fin r))

/-- Nonempty witness for `kruskalInIdx`. -/
theorem nonemptyKruskalInIdx (n r ℓ : ℕ) (hn : 0 < n) (hr : 0 < r) :
    ∀ k b, Nonempty (kruskalInIdx n r ℓ k b)
  | _, true => ⟨⟨0, hn⟩⟩
  | _, false => ⟨⟨0, hr⟩⟩

/-- **Section 3.5: Uniform `ℓ`-linear Kruskal operator** `⟨n, ..., n | r⟩` (`ℓ, n, r ≥ 1`). -/
@[expose] noncomputable def kruskalMap (F : Type*) [CommSemiring F] (ℓ n r : ℕ) (hℓ : 0 < ℓ)
    (hn : 0 < n) (hr : 0 < r) : SocketedMap.{0} F :=
  @SocketedMap.ofHatTensor F _ ℓ hℓ (fun _ => Bool)
    inferInstance inferInstance inferInstance (Fin ℓ) inferInstance inferInstance
    (kruskalInIdx n r ℓ) (instFintypeKruskalInIdx n r ℓ) (instDecEqKruskalInIdx n r ℓ)
    (nonemptyKruskalInIdx n r ℓ hn hr)
    (fun _ => Fin n) inferInstance inferInstance (fun _ => ⟨⟨0, hn⟩⟩)
    fun j j' => by
      classical
      exact
        if (∀ s : Fin ℓ, j s true = j' s) ∧ (∀ s : Fin ℓ, j s false = j ⟨0, hℓ⟩ false)
        then 1 else 0

/-- `kruskalMap` is not a multilinear form (since `Fin ℓ` is nonempty). -/
theorem not_isForm_kruskalMap (F : Type*) [CommSemiring F] {ℓ n r : ℕ}
    (hℓ : 0 < ℓ) (hn : 0 < n) (hr : 0 < r) :
    ¬ (kruskalMap F ℓ n r hℓ hn hr).IsForm := fun h => h.elim ⟨0, hℓ⟩

/-- Fine-grained tensor of `kruskalMap`. -/
theorem hatTensor_kruskalMap {F : Type*} [CommSemiring F] {ℓ n r : ℕ}
    (hℓ : 0 < ℓ) (hn : 0 < n) (hr : 0 < r)
    (j : ∀ k : Fin ℓ, Position Bool (kruskalInIdx n r ℓ k))
    (j' : Position (Fin ℓ) (fun _ => Fin n)) :
    (kruskalMap F ℓ n r hℓ hn hr).hatTensor ((kruskalMap F ℓ n r hℓ hn hr).combinePos j j') =
      by classical exact
        if (∀ s : Fin ℓ, j s true = j' s) ∧ (∀ s : Fin ℓ, j s false = j ⟨0, hℓ⟩ false)
        then 1 else 0 := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  let _ : Nonempty (Fin ℓ) := ⟨⟨0, hℓ⟩⟩
  let _ := nonemptyKruskalInIdx n r ℓ hn hr
  exact SocketedMap.hatTensor_ofHatTensor (F := F) _ j j'

/-- `kruskalMap` evaluates equation (3.8): `(Y)_{i₁...i_ℓ} = ∑_{t ∈ [r]} ∏_s A^{(s)}_{i_s, t}`. -/
theorem kruskalMap_apply {F : Type*} [CommSemiring F] {ℓ n r : ℕ}
    (hℓ : 0 < ℓ) (hn : 0 < n) (hr : 0 < r)
    (A : Fin ℓ → Matrix (Fin n) (Fin r) F) (i' : Fin ℓ → Fin n) :
    (kruskalMap F ℓ n r hℓ hn hr).map
        (fun s (p : Position Bool (kruskalInIdx n r ℓ s)) => A s (p true) (p false)) i' =
      ∑ t : Fin r, ∏ s : Fin ℓ, A s (i' s) t := by
  classical
  have hsum : (kruskalMap F ℓ n r hℓ hn hr).map
      (fun s (p : Position Bool (kruskalInIdx n r ℓ s)) => A s (p true) (p false)) i' =
      ∑ j : (∀ k : Fin ℓ, Position Bool (kruskalInIdx n r ℓ k)),
        (if (∀ s : Fin ℓ, j s true = i' s) ∧ (∀ s : Fin ℓ, j s false = j ⟨0, hℓ⟩ false)
         then (1 : F) else 0) * ∏ s : Fin ℓ, A s (j s true) (j s false) := by
    rfl
  rw [hsum]
  simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  let mkJ : Fin r → ∀ k : Fin ℓ, Position Bool (kruskalInIdx n r ℓ k) :=
    fun t s b => match b with | true => i' s | false => t
  refine (Finset.sum_bij (fun t _ => mkJ t) ?_ ?_ ?_ ?_).symm
  · intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl, fun _ => rfl⟩
  · intro t₁ _ t₂ _ h
    exact congrFun (congrFun h ⟨0, hℓ⟩) false
  · intro j hj
    rcases (Finset.mem_filter.mp hj).2 with ⟨htrue, hfalse⟩
    refine ⟨j ⟨0, hℓ⟩ false, Finset.mem_univ _, ?_⟩
    funext s b; cases b with
    | true => exact (htrue s).symm
    | false => exact (hfalse s).symm
  · intro _ _; rfl

/-- Canonical enumeration of edges of a `k`-uniform hypergraph `P`. -/
@[expose] noncomputable def homFormEdgeEquiv {k : ℕ} {V : Type}
    (P : TauCeti.UniformHypergraph k V) :
    Fin P.edges.card ≃ {S : Finset V // S ∈ P.edges} :=
  (Fintype.equivFinOfCardEq
    (by simp : Fintype.card {S : Finset V // S ∈ P.edges} = P.edges.card)).symm

/-- Nonempty witness for the vertices of each edge of a `k`-uniform hypergraph with `k > 0`. -/
theorem nonemptyHomFormInModes {k : ℕ} {V : Type}
    (P : TauCeti.UniformHypergraph k V) (hk : 0 < k)
    (idx : Fin P.edges.card) :
    Nonempty {v : V // v ∈ (homFormEdgeEquiv P idx).1} :=
  let hcard := P.edge_card (homFormEdgeEquiv P idx).1 (homFormEdgeEquiv P idx).2
  let hpos : 0 < (homFormEdgeEquiv P idx).1.card := by omega
  ⟨⟨(Finset.card_pos.mp hpos).choose, (Finset.card_pos.mp hpos).choose_spec⟩⟩

/-- **Section 3.6: Homomorphism-counting `P`-linear form** of order `n` for a `k`-uniform
hypergraph `P` with nonempty edge set and `1 ≤ k`, `1 ≤ n` (equation (3.14)). -/
@[expose] noncomputable def homFormMap (F : Type*) [CommSemiring F] {k : ℕ} {V : Type}
    [Fintype V] [DecidableEq V] (P : TauCeti.UniformHypergraph k V)
    (hk : 0 < k) (hP : P.edges.Nonempty) (n : ℕ) (hn : 0 < n) : SocketedMap.{0} F :=
  @SocketedMap.ofHatTensor F _ P.edges.card (Finset.card_pos.mpr hP)
    (fun idx => {v : V // v ∈ (homFormEdgeEquiv P idx).1})
    inferInstance inferInstance (nonemptyHomFormInModes P hk)
    PEmpty.{1} inferInstance inferInstance
    (fun _ _ => Fin n) inferInstance inferInstance (fun _ _ => ⟨⟨0, hn⟩⟩)
    (fun e => e.elim) (fun e => e.elim) (fun e => e.elim) (fun e => e.elim)
    fun j _ => by
      classical
      exact
        if ∃ σ : V → Fin n, ∀ (idx : Fin P.edges.card)
            (v : {v : V // v ∈ (homFormEdgeEquiv P idx).1}),
            j idx v = σ v.1 then 1 else 0

/-- `homFormMap` is a multilinear form. -/
theorem isForm_homFormMap (F : Type*) [CommSemiring F] {k : ℕ} {V : Type}
    [Fintype V] [DecidableEq V] (P : TauCeti.UniformHypergraph k V)
    (hk : 0 < k) (hP : P.edges.Nonempty) (n : ℕ) (hn : 0 < n) :
    (homFormMap F P hk hP n hn).IsForm := by
  rw [SocketedMap.isForm_iff]
  change IsEmpty PEmpty.{1}
  exact inferInstance

/-- Fine-grained tensor of `homFormMap`. -/
theorem hatTensor_homFormMap {F : Type*} [CommSemiring F] {k : ℕ} {V : Type}
    [Fintype V] [DecidableEq V] (P : TauCeti.UniformHypergraph k V)
    (hk : 0 < k) (hP : P.edges.Nonempty) (n : ℕ) (hn : 0 < n)
    (j : ∀ idx : Fin P.edges.card,
      Position {v : V // v ∈ (homFormEdgeEquiv P idx).1} (fun _ => Fin n))
    (j' : Position PEmpty.{1} (fun e => e.elim)) :
    (homFormMap F P hk hP n hn).hatTensor ((homFormMap F P hk hP n hn).combinePos j j') =
      by classical exact
        if ∃ σ : V → Fin n, ∀ (idx : Fin P.edges.card)
            (v : {v : V // v ∈ (homFormEdgeEquiv P idx).1}), j idx v = σ v.1 then 1 else 0 := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let _ := nonemptyHomFormInModes P hk
  let _ : ∀ e : PEmpty.{1}, Fintype e.elim := fun e => e.elim
  let _ : ∀ e : PEmpty.{1}, DecidableEq e.elim := fun e => e.elim
  let _ : ∀ e : PEmpty.{1}, Nonempty e.elim := fun e => e.elim
  exact SocketedMap.hatTensor_ofHatTensor _ j j'

end Papers.toc_v018a016
