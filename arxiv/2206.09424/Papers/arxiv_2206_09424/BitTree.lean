module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Fahad Khan, Khalid Saleem,
   Mohammed Alotaibi, Mohammad Mazyad Hazzazi, Eid Rehman, Aaqif Afzaal Abbasi, Muhammad Asif
   Gondal, "Construction and Optimization of TRNG Based Substitution Boxes for Block Encryption
   Algorithms", arXiv:2206.09424, https://arxiv.org/abs/2206.09424, DOI:
   https://doi.org/10.32604/cmc.2022.027655. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09424.Defs
public import Papers.arxiv_2206_09424.Nonlinearity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Verified Binary-Tree Fast Walsh–Hadamard Transform (`arXiv:2206.09424`)

This module provides a formally verified complete binary tree representation `BitTree α n` of
functions `BitString n → α`, together with kernel-executable, mathematically proved evaluators for
Walsh spectra and bijectivity in Khan et al. (`arXiv:2206.09424`, Sections 4.1 & 4.4):

* `BitTree.fwht`: an `O(n · 2^n)` strict-butterfly Fast Walsh–Hadamard Transform proved identically
  equal to `walshInt` (`BitTree.get_fwht_sign_eq_walshInt`), with single-pass linear checks
  `BitTree.walshAllLe` and `BitTree.walshAnyEq`.
* `BitTree.xorShift` and `BitTree.xorShiftAux`: zero-lookup structural tree transforms implementing
  input translation `x ↦ x + Δx` and single-bit flip `x ↦ x + e_r`.
* `BitTree.bijective_of_invNatTree`: pure-`Nat` verified bijectivity test on `Byte`.

GMP base-256 packed differential, SAC, and BIC-SAC evaluators built on `BitTree` live in
`Papers.arxiv_2206_09424.PackedEval`. Every reduction runs purely inside the Lean 4 kernel under
standard Lean axioms (with zero `native_decide`).
-/

public section

namespace Papers.arxiv_2206_09424

open Cslib Cslib.BitString Cslib.Crypto Finset

/-- Complete binary tree of depth `n`, storing `2^n` values indexed by `BitString n` (most
significant bit `Fin.last` selecting left `false` vs right `true`). -/
inductive BitTree (α : Type*) : ℕ → Type _
  | leaf : α → BitTree α 0
  | node : {n : ℕ} → BitTree α n → BitTree α n → BitTree α (n + 1)

namespace BitTree

/-- Look up the entry at `x : BitString n` (branching on `x (Fin.last _)`). -/
@[expose]
def get {α : Type*} : {n : ℕ} → BitTree α n → BitString n → α
  | 0, .leaf a, _ => a
  | _ + 1, .node l r, x =>
      if x (Fin.last _) then r.get (Fin.init x) else l.get (Fin.init x)

/-- Build a `BitTree α n` from any function `BitString n → α`. -/
@[expose]
def ofFn {α : Type*} : {n : ℕ} → (BitString n → α) → BitTree α n
  | 0, f => .leaf (f Fin.elim0)
  | _ + 1, f =>
      .node (ofFn fun y ↦ f (Fin.snoc y false)) (ofFn fun y ↦ f (Fin.snoc y true))

/-- `ofFn` is a right inverse to `get`. -/
theorem get_ofFn {α : Type*} :
    ∀ {n : ℕ} (f : BitString n → α) (x : BitString n), (ofFn f).get x = f x
  | 0, f, x => by
      have hx : x = Fin.elim0 := funext fun i ↦ Fin.elim0 i
      subst hx
      rfl
  | n + 1, f, x => by
      simp only [ofFn, get]
      cases h : x (Fin.last n)
      · simp only [Bool.false_eq_true, ↓reduceIte, get_ofFn]
        have hx : Fin.snoc (Fin.init x) false = x := by
          rw [← h]
          exact Fin.snoc_init_self x
        rw [hx]
      · simp only [↓reduceIte, get_ofFn]
        have hx : Fin.snoc (Fin.init x) true = x := by
          rw [← h]
          exact Fin.snoc_init_self x
        rw [hx]

/-- Map a function across all leaves of a `BitTree`. -/
@[expose]
def map {α β : Type*} (f : α → β) : {n : ℕ} → BitTree α n → BitTree β n
  | 0, .leaf a => .leaf (f a)
  | _ + 1, .node l r => .node (l.map f) (r.map f)

/-- `get` commutes with `map`. -/
theorem get_map {α β : Type*} (f : α → β) :
    ∀ {n : ℕ} (t : BitTree α n) (x : BitString n), (t.map f).get x = f (t.get x)
  | 0, .leaf _, _ => rfl
  | _ + 1, .node l r, x => by
      simp only [map, get]
      split_ifs <;> [exact get_map f r _; exact get_map f l _]

/-- Pointwise combination of two `BitTree`s of equal depth. -/
@[expose]
def zipWith {α β γ : Type*} (f : α → β → γ) :
    {n : ℕ} → BitTree α n → BitTree β n → BitTree γ n
  | 0, .leaf a, .leaf b => .leaf (f a b)
  | _ + 1, .node l₁ r₁, .node l₂ r₂ => .node (zipWith f l₁ l₂) (zipWith f r₁ r₂)

/-- `get` commutes with `zipWith`. -/
theorem get_zipWith {α β γ : Type*} (f : α → β → γ) :
    ∀ {n : ℕ} (t₁ : BitTree α n) (t₂ : BitTree β n) (x : BitString n),
      (zipWith f t₁ t₂).get x = f (t₁.get x) (t₂.get x)
  | 0, .leaf _, .leaf _, _ => rfl
  | _ + 1, .node l₁ r₁, .node l₂ r₂, x => by
      simp only [zipWith, get]
      split_ifs <;> [exact get_zipWith f r₁ r₂ _; exact get_zipWith f l₁ l₂ _]

/-- Sum of all leaves of a `BitTree ℕ n`. -/
@[expose]
def sumNat : {n : ℕ} → BitTree ℕ n → ℕ
  | 0, .leaf a => a
  | _ + 1, .node l r => Nat.add l.sumNat r.sumNat

/-- Split a sum over `BitString (n + 1)` into `Fin.last = false` and `Fin.last = true`. -/
theorem sum_bitString_succ {M : Type*} [AddCommMonoid M] {n : ℕ}
    (f : BitString (n + 1) → M) :
    ∑ x : BitString (n + 1), f x =
      (∑ y : BitString n, f (Fin.snoc y false)) + ∑ y : BitString n, f (Fin.snoc y true) := by
  let e : BitString n × Bool ≃ BitString (n + 1) :=
    { toFun := fun p ↦ Fin.snoc p.1 p.2
      invFun := fun x ↦ (Fin.init x, x (Fin.last n))
      left_inv := fun p ↦ by simp [Fin.init_snoc, Fin.snoc_last]
      right_inv := fun x ↦ Fin.snoc_init_self x }
  rw [← Fintype.sum_equiv e (fun p ↦ f (Fin.snoc p.1 p.2)) f (fun _ ↦ rfl),
    Fintype.sum_prod_type_right, Fintype.sum_bool, add_comm]

/-- `sumNat` equals the mathematical sum over `BitString n`. -/
theorem sumNat_eq_sum :
    ∀ {n : ℕ} (t : BitTree ℕ n), t.sumNat = ∑ x : BitString n, t.get x
  | 0, .leaf a => by
      have hsub : (Finset.univ : Finset (BitString 0)) = {Fin.elim0} := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact funext fun i ↦ Fin.elim0 i
      rw [hsub, Finset.sum_singleton]
      rfl
  | n + 1, .node l r => by
      rw [sumNat, sumNat_eq_sum l, sumNat_eq_sum r, sum_bitString_succ]
      congr 1
      · refine Finset.sum_congr rfl fun y _ ↦ ?_
        simp [get, Fin.snoc_last, Fin.init_snoc]
      · refine Finset.sum_congr rfl fun y _ ↦ ?_
        simp [get, Fin.snoc_last, Fin.init_snoc]

/-- Maximum leaf value of a `BitTree ℕ n`. -/
@[expose]
def maxNat : {n : ℕ} → BitTree ℕ n → ℕ
  | 0, .leaf a => a
  | _ + 1, .node l r =>
      let ml := l.maxNat
      let mr := r.maxNat
      if Nat.ble ml mr then mr else ml

private theorem maxNat_node {n : ℕ} (l r : BitTree ℕ n) :
    (BitTree.node l r).maxNat = max l.maxNat r.maxNat := by
  simp only [maxNat]
  cases h : Nat.ble l.maxNat r.maxNat
  · have hgt : ¬ l.maxNat ≤ r.maxNat := by
      intro hle
      have := Nat.ble_eq.mpr hle
      rw [h] at this
      exact Bool.false_ne_true this
    exact (max_eq_left (Nat.le_of_not_ge hgt)).symm
  · exact (max_eq_right (Nat.ble_eq.mp h)).symm

/-- Every entry of a `BitTree ℕ n` is at most `t.maxNat`. -/
theorem get_le_maxNat :
    ∀ {n : ℕ} (t : BitTree ℕ n) (x : BitString n), t.get x ≤ t.maxNat
  | 0, .leaf _, _ => le_rfl
  | _ + 1, .node l r, x => by
      rw [maxNat_node]
      simp only [get]
      split_ifs
      · exact (get_le_maxNat r _).trans (le_max_right _ _)
      · exact (get_le_maxNat l _).trans (le_max_left _ _)

/-- Some `x : BitString n` attains `t.get x = t.maxNat`. -/
theorem exists_get_eq_maxNat :
    ∀ {n : ℕ} (t : BitTree ℕ n), ∃ x : BitString n, t.get x = t.maxNat
  | 0, .leaf _ => ⟨Fin.elim0, rfl⟩
  | n + 1, .node l r => by
      rw [maxNat_node]
      rcases le_total l.maxNat r.maxNat with hlr | hrl
      · obtain ⟨y, hy⟩ := exists_get_eq_maxNat r
        refine ⟨Fin.snoc y true, ?_⟩
        simp only [get, Fin.snoc_last, Fin.init_snoc, ↓reduceIte, hy, max_eq_right hlr]
      · obtain ⟨y, hy⟩ := exists_get_eq_maxNat l
        refine ⟨Fin.snoc y false, ?_⟩
        simp only [get, Fin.snoc_last, Fin.init_snoc, Bool.false_eq_true, ↓reduceIte, hy,
          max_eq_left hrl]

/-- Universal Boolean check over all leaves of a `BitTree`. -/
@[expose]
def allBool {α : Type*} (p : α → Bool) : {n : ℕ} → BitTree α n → Bool
  | 0, .leaf a => p a
  | _ + 1, .node l r => l.allBool p && r.allBool p

/-- `allBool p t = true` iff `p (t.get x) = true` for all `x : BitString n`. -/
theorem allBool_eq_true_iff {α : Type*} (p : α → Bool) :
    ∀ {n : ℕ} (t : BitTree α n), t.allBool p = true ↔ ∀ x : BitString n, p (t.get x) = true
  | 0, .leaf a => by
      simp only [allBool, get]
      exact ⟨fun h _ ↦ h, fun h ↦ h Fin.elim0⟩
  | n + 1, .node l r => by
      simp only [allBool, Bool.and_eq_true, allBool_eq_true_iff]
      constructor
      · rintro ⟨hl, hr⟩ x
        simp only [get]
        split_ifs
        · exact hr (Fin.init x)
        · exact hl (Fin.init x)
      · intro h
        refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
        · simpa [get, Fin.snoc_last, Fin.init_snoc] using h (Fin.snoc y false)
        · simpa [get, Fin.snoc_last, Fin.init_snoc] using h (Fin.snoc y true)

/-- Existential Boolean check over all leaves of a `BitTree`. -/
@[expose]
def anyBool {α : Type*} (p : α → Bool) : {n : ℕ} → BitTree α n → Bool
  | 0, .leaf a => p a
  | _ + 1, .node l r => l.anyBool p || r.anyBool p

/-- `anyBool p t = true` iff `p (t.get x) = true` for some `x : BitString n`. -/
theorem anyBool_eq_true_iff {α : Type*} (p : α → Bool) :
    ∀ {n : ℕ} (t : BitTree α n), t.anyBool p = true ↔ ∃ x : BitString n, p (t.get x) = true
  | 0, .leaf a => by
      simp only [anyBool, get]
      exact ⟨fun h ↦ ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ ↦ h⟩
  | n + 1, .node l r => by
      simp only [anyBool, Bool.or_eq_true, anyBool_eq_true_iff]
      constructor
      · rintro (⟨y, hy⟩ | ⟨y, hy⟩)
        · exact ⟨Fin.snoc y false, by simpa [get, Fin.snoc_last, Fin.init_snoc] using hy⟩
        · exact ⟨Fin.snoc y true, by simpa [get, Fin.snoc_last, Fin.init_snoc] using hy⟩
      · rintro ⟨x, hx⟩
        simp only [get] at hx
        split_ifs at hx
        · exact Or.inr ⟨Fin.init x, hx⟩
        · exact Or.inl ⟨Fin.init x, hx⟩

/-! ### Verified Strict-Butterfly Fast Walsh–Hadamard Transform (`O(n · 2^n)`) -/

/-- Force an integer expression to constructor form before duplicating it in a butterfly step,
preventing exponential zeta-reduction blowup in the Lean 4 kernel. -/
@[expose]
def forceInt {α : Type*} (z : ℤ) (k : ℤ → α) : α :=
  match z with
  | .ofNat 0 => k (.ofNat 0)
  | .ofNat (m + 1) => k (.ofNat (Nat.add m 1))
  | .negSucc 0 => k (.negSucc 0)
  | .negSucc (m + 1) => k (.negSucc (Nat.add m 1))

private theorem forceInt_eq {α : Type*} (z : ℤ) (k : ℤ → α) : forceInt z k = k z := by
  cases z with
  | ofNat n => cases n <;> rfl
  | negSucc n => cases n <;> rfl

/-- Single-pass strict butterfly combining two depth-`n` integer trees into `(sum, diff)` without
duplicating subtrees during kernel reduction. -/
@[expose]
def butterflyStrict : {n : ℕ} → BitTree ℤ n → BitTree ℤ n → BitTree ℤ n × BitTree ℤ n
  | 0, .leaf a, .leaf b =>
      forceInt a fun a' ↦ forceInt b fun b' ↦ (.leaf (Int.add a' b'), .leaf (Int.sub a' b'))
  | _ + 1, .node l₁ r₁, .node l₂ r₂ =>
      match butterflyStrict l₁ l₂, butterflyStrict r₁ r₂ with
      | (al, sl), (ar, sr) => (.node al ar, .node sl sr)

private theorem butterflyStrict_eq :
    ∀ {n : ℕ} (t₁ t₂ : BitTree ℤ n),
      butterflyStrict t₁ t₂ = (zipWith Int.add t₁ t₂, zipWith Int.sub t₁ t₂)
  | 0, .leaf a, .leaf b => by simp only [butterflyStrict, forceInt_eq, zipWith]
  | _ + 1, .node l₁ r₁, .node l₂ r₂ => by
      simp only [butterflyStrict, butterflyStrict_eq l₁ l₂, butterflyStrict_eq r₁ r₂, zipWith]

/-- Recursive strict-butterfly Fast Walsh–Hadamard Transform on `BitTree ℤ n`. -/
@[expose]
def fwht : {n : ℕ} → BitTree ℤ n → BitTree ℤ n
  | 0, .leaf a => .leaf a
  | _ + 1, .node l r =>
      match butterflyStrict l.fwht r.fwht with
      | (s, d) => .node s d

private theorem fwht_node {n : ℕ} (l r : BitTree ℤ n) :
    (BitTree.node l r).fwht = .node (zipWith Int.add l.fwht r.fwht)
      (zipWith Int.sub l.fwht r.fwht) := by
  simp only [fwht, butterflyStrict_eq]

private theorem dotProduct_snoc {n : ℕ} (y : BitString n) (b : Bool) (φ : BitString (n + 1)) :
    Fin.snoc y b ⬝ᵥ φ = ((y ⬝ᵥ Fin.init φ) ^^ (b && φ (Fin.last n))) := by
  rw [dotProduct, Fin.sum_univ_castSucc, Fin.snoc_last]
  have hinit :
      ∑ i : Fin n, (Fin.snoc (α := fun _ ↦ Bool) y b) i.castSucc * φ i.castSucc =
        y ⬝ᵥ Fin.init φ := by
    rw [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.snoc_castSucc (α := fun _ ↦ Bool) b y i]
    rfl
  rw [hinit, Bool.add_eq_xor, Bool.mul_eq_and]

/-- **Verified FWHT Correctness Theorem**: for every `t : BitTree ℤ n` and every `φ : BitString n`,
`t.fwht.get φ = ∑ x, (-1)^(x · φ) * t.get x`. -/
theorem get_fwht :
    ∀ {n : ℕ} (t : BitTree ℤ n) (φ : BitString n),
      t.fwht.get φ = ∑ x : BitString n, (if x ⬝ᵥ φ then (-1 : ℤ) else 1) * t.get x
  | 0, .leaf a, φ => by
      have hsub : (Finset.univ : Finset (BitString 0)) = {Fin.elim0} := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact funext fun i ↦ Fin.elim0 i
      rw [hsub, Finset.sum_singleton]
      simp [fwht, get, dotProduct, Bool.zero_eq_false]
  | n + 1, .node l r, φ => by
      conv_lhs => simp only [fwht_node, get, get_zipWith]
      rw [sum_bitString_succ]
      have hfl := get_fwht l (Fin.init φ)
      have hfr := get_fwht r (Fin.init φ)
      have hl_sum :
          ∑ y : BitString n,
              (if Fin.snoc y false ⬝ᵥ φ then (-1 : ℤ) else 1) * (node l r).get (Fin.snoc y false) =
            ∑ y : BitString n, (if y ⬝ᵥ Fin.init φ then (-1 : ℤ) else 1) * l.get y := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        simp [dotProduct_snoc, get, Fin.snoc_last, Fin.init_snoc]
      rw [hl_sum, ← hfl]
      cases hlast : φ (Fin.last n)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hr_sum :
            ∑ y : BitString n,
                (if Fin.snoc y true ⬝ᵥ φ then (-1 : ℤ) else 1) * (node l r).get (Fin.snoc y true) =
              ∑ y : BitString n, (if y ⬝ᵥ Fin.init φ then (-1 : ℤ) else 1) * r.get y := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          simp [dotProduct_snoc, hlast, get, Fin.snoc_last, Fin.init_snoc]
        rw [hr_sum, ← hfr]
        rfl
      · simp only [↓reduceIte]
        have hr_sum :
            ∑ y : BitString n,
                (if Fin.snoc y true ⬝ᵥ φ then (-1 : ℤ) else 1) * (node l r).get (Fin.snoc y true) =
              -(∑ y : BitString n, (if y ⬝ᵥ Fin.init φ then (-1 : ℤ) else 1) * r.get y) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          simp only [dotProduct_snoc, hlast, Bool.and_true, Bool.xor_true, get, Fin.snoc_last,
            Fin.init_snoc, ↓reduceIte]
          cases y ⬝ᵥ Fin.init φ <;> simp
        rw [hr_sum, ← hfr]
        exact sub_eq_add_neg _ _

/-- **Bridge from `BitTree.fwht` to `walshInt`**: if `t : BitTree Bool n` represents `g`, then
the FWHT of its `±1` sign tree computes `walshInt g` identically at every mask `φ`. -/
theorem get_fwht_sign_eq_walshInt {n : ℕ} (g : BooleanFunction n) (t : BitTree Bool n)
    (ht : ∀ x : BitString n, t.get x = g x) (φ : BitString n) :
    (t.map fun b ↦ if b then (-1 : ℤ) else 1).fwht.get φ = walshInt g φ := by
  rw [get_fwht, walshInt_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [get_map, ht x]
  cases g x <;> cases x ⬝ᵥ φ <;> decide

/-- `maxAbsWalshNat g` equals the maximum leaf magnitude of the FWHT tree. -/
theorem maxAbsWalshNat_eq_fwht_maxNat {n : ℕ} (g : BooleanFunction n) (t : BitTree Bool n)
    (ht : ∀ x : BitString n, t.get x = g x) :
    maxAbsWalshNat g = ((t.map fun b ↦ if b then (-1 : ℤ) else 1).fwht.map Int.natAbs).maxNat := by
  set w := (t.map fun b ↦ if b then (-1 : ℤ) else 1).fwht.map Int.natAbs
  have hw (φ : BitString n) : w.get φ = (walshInt g φ).natAbs := by
    simp only [w, get_map, get_fwht_sign_eq_walshInt g t ht]
  apply maxAbsWalshNat_eq_of_bounds
  · intro φ
    rw [← hw φ]
    exact get_le_maxNat w φ
  · obtain ⟨φ, hφ⟩ := exists_get_eq_maxNat w
    exact ⟨φ, by rw [← hw φ, hφ]⟩

/-! ### Structural XOR Shift -/

/-- Structural XOR shift `x ↦ t.get (x + Δx)` on a `BitTree` without any leaf lookups. -/
@[expose]
def xorShift {α : Type*} : {n : ℕ} → BitString n → BitTree α n → BitTree α n
  | 0, _, t => t
  | _ + 1, dx, .node l r =>
      let sl := l.xorShift (Fin.init dx)
      let sr := r.xorShift (Fin.init dx)
      if dx (Fin.last _) then .node sr sl else .node sl sr

/-- Correctness of `xorShift`: `(t.xorShift dx).get x = t.get (x + dx)`. -/
theorem get_xorShift {α : Type*} :
    ∀ {n : ℕ} (dx : BitString n) (t : BitTree α n) (x : BitString n),
      (t.xorShift dx).get x = t.get (x + dx)
  | 0, _, .leaf _, _ => rfl
  | n + 1, dx, .node l r, x => by
      have hinit : Fin.init (x + dx) = Fin.init x + Fin.init dx := by
        funext i
        rfl
      have hlast : (x + dx) (Fin.last n) = (x (Fin.last n) ^^ dx (Fin.last n)) := by
        rw [Pi.add_apply, Bool.add_eq_xor]
      simp only [xorShift]
      cases hdx : dx (Fin.last n) <;> cases hx : x (Fin.last n) <;>
        simp [get, hinit, hlast, hdx, hx, get_xorShift]

/-! ### Fast Pure-`Nat` Kernel-Primitive `8`-Bit Conversion and Evaluators -/

/-- Extract bit `k` of `v : ℕ` using kernel-primitive division, modulo, and `Nat.beq`. -/
@[expose]
def natBit (v k : ℕ) : Bool :=
  Nat.beq (Nat.mod (Nat.div v (2 ^ k)) 2) 1

/-- Characterization of `natBit v k` as a decidable equality. -/
theorem natBit_eq_decide (v k : ℕ) : natBit v k = decide ((v / 2 ^ k) % 2 = 1) :=
  Bool.eq_iff_iff.mpr (by rw [natBit, Nat.beq_eq, decide_eq_true_iff]; rfl)

private theorem natBit_eq_testBit (v k : ℕ) : natBit v k = v.testBit k := by
  rw [natBit_eq_decide, Nat.testBit_eq_decide_div_mod_eq]

/-- Convert a natural number `< 256` (or any `v : ℕ` via its low 8 bits) into a `BitString 8`. -/
@[expose]
def natToBitString8 (v : ℕ) : BitString 8 :=
  fun i ↦ natBit v i.val

/-- `natBit (BitString.equivFin n x).val i.val = x i` for every `n : ℕ`. -/
theorem natBit_val_equivFin :
    ∀ {n : ℕ} (x : BitString n) (i : Fin n),
      natBit (BitString.equivFin n x : ℕ) i.val = x i
  | 0, _, i => Fin.elim0 i
  | n + 1, x, i => by
      have hcons := BitString.val_equivFin_cons (x 0) (Fin.tail x)
      rw [Fin.cons_self_tail x] at hcons
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · rw [natBit_eq_decide, hcons, Fin.val_zero, pow_zero, Nat.div_one]
        cases x 0 <;> simp
      · rw [natBit_eq_decide, hcons, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
        have hdiv : ((x 0).toNat + 2 * (BitString.equivFin n (Fin.tail x) : ℕ)) / 2 =
            (BitString.equivFin n (Fin.tail x) : ℕ) := by
          cases x 0
          · simp
          · simp
            omega
        rw [hdiv, ← natBit_eq_decide]
        exact natBit_val_equivFin (Fin.tail x) j

/-- `natToBitString8 b.val = (BitString.equivFin 8).symm b` for every `b : Byte`. -/
theorem natToBitString8_eq_equivFin_symm (b : Byte) :
    natToBitString8 b.val = (BitString.equivFin 8).symm b := by
  funext i
  have h := natBit_val_equivFin ((BitString.equivFin 8).symm b) i
  rw [Equiv.apply_symm_apply] at h
  exact h

/-- Lookup in a `BitTree α 8` directly by natural index `v : ℕ` (reading its low 8 bits). -/
@[expose]
def getNat8 {α : Type*} (t : BitTree α 8) (v : ℕ) : α :=
  t.get (natToBitString8 v)

/-- `getNat8 t (BitString.equivFin 8 x).val = t.get x`. -/
theorem getNat8_val_equivFin {α : Type*} (t : BitTree α 8) (x : BitString 8) :
    t.getNat8 (BitString.equivFin 8 x : ℕ) = t.get x := by
  unfold getNat8
  have heq : natToBitString8 (BitString.equivFin 8 x : ℕ) = x := by
    funext i
    exact natBit_val_equivFin x i
  rw [heq]

/-- Build a depth-2 subtree of 4 entries. -/
@[expose]
def mk4 {α : Type*} (a b c d : α) : BitTree α 2 :=
  .node (.node (.leaf a) (.leaf b)) (.node (.leaf c) (.leaf d))

/-- Build a depth-4 row subtree of 16 entries (matching one row of a `16 × 16` S-box table). -/
@[expose]
def mk16 {α : Type*}
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : α) : BitTree α 4 :=
  .node (.node (mk4 a0 a1 a2 a3) (mk4 a4 a5 a6 a7))
        (.node (mk4 a8 a9 a10 a11) (mk4 a12 a13 a14 a15))

/-- Build a depth-8 `16 × 16` table tree from 16 row subtrees. -/
@[expose]
def mk256 {α : Type*}
    (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 : BitTree α 4) : BitTree α 8 :=
  .node (.node (.node r0 r1) (.node r2 r3))
        (.node (.node r4 r5) (.node r6 r7))
  |> fun top ↦
    .node top
      (.node (.node (.node r8 r9) (.node r10 r11))
             (.node (.node r12 r13) (.node r14 r15)))

/-- Fast `8`-bit dot product parity between two natural numbers using only kernel-primitive `Nat`
arithmetic (`Nat.div`, `Nat.mod`, `Nat.mul`, `Nat.add`, `Nat.beq`; zero `Nat.land` recursion). -/
@[expose]
def natDot8 (a b : ℕ) : Bool :=
  let p :=
    Nat.add
      (Nat.add
        (Nat.add (Nat.mul (Nat.mod a 2) (Nat.mod b 2))
          (Nat.mul (Nat.mod (Nat.div a 2) 2) (Nat.mod (Nat.div b 2) 2)))
        (Nat.add (Nat.mul (Nat.mod (Nat.div a 4) 2) (Nat.mod (Nat.div b 4) 2))
          (Nat.mul (Nat.mod (Nat.div a 8) 2) (Nat.mod (Nat.div b 8) 2))))
      (Nat.add
        (Nat.add (Nat.mul (Nat.mod (Nat.div a 16) 2) (Nat.mod (Nat.div b 16) 2))
          (Nat.mul (Nat.mod (Nat.div a 32) 2) (Nat.mod (Nat.div b 32) 2)))
        (Nat.add (Nat.mul (Nat.mod (Nat.div a 64) 2) (Nat.mod (Nat.div b 64) 2))
          (Nat.mul (Nat.mod (Nat.div a 128) 2) (Nat.mod (Nat.div b 128) 2))))
  Nat.beq (Nat.mod p 2) 1

/-- `natDot8 a b` equals the `BitString 8` dot product `natToBitString8 a ⬝ᵥ natToBitString8 b`. -/
theorem natDot8_eq_dotProduct (a b : ℕ) :
    natDot8 a b = (natToBitString8 a ⬝ᵥ natToBitString8 b) := by
  have hbit (k : Fin 8) :
      ((a / 2 ^ k.val) % 2) * ((b / 2 ^ k.val) % 2) =
        (natBit a k.val && natBit b k.val).toNat := by
    have ha : (a / 2 ^ k.val) % 2 < 2 := Nat.mod_lt _ (by omega)
    have hb : (b / 2 ^ k.val) % 2 < 2 := Nat.mod_lt _ (by omega)
    set x := (a / 2 ^ k.val) % 2
    set y := (b / 2 ^ k.val) % 2
    rcases (by omega : x = 0 ∨ x = 1) with hx | hx <;>
      rcases (by omega : y = 0 ∨ y = 1) with hy | hy <;>
      simp [natBit_eq_decide, x, y, hx, hy]
  have hsum :
      ((a % 2) * (b % 2) + ((a / 2) % 2) * ((b / 2) % 2) +
        (((a / 4) % 2) * ((b / 4) % 2) + ((a / 8) % 2) * ((b / 8) % 2))) +
      (((a / 16) % 2) * ((b / 16) % 2) + ((a / 32) % 2) * ((b / 32) % 2) +
        (((a / 64) % 2) * ((b / 64) % 2) + ((a / 128) % 2) * ((b / 128) % 2))) =
        ∑ k : Fin 8, (natBit a k.val && natBit b k.val).toNat := by
    rw [Fin.sum_univ_eight]
    have h0 := hbit 0; have h1 := hbit 1; have h2 := hbit 2; have h3 := hbit 3
    have h4 := hbit 4; have h5 := hbit 5; have h6 := hbit 6; have h7 := hbit 7
    simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.val_one, pow_one,
      show (2 : Fin 8).val = 2 from rfl, show (3 : Fin 8).val = 3 from rfl,
      show (4 : Fin 8).val = 4 from rfl, show (5 : Fin 8).val = 5 from rfl,
      show (6 : Fin 8).val = 6 from rfl, show (7 : Fin 8).val = 7 from rfl,
      show (2 : ℕ) ^ 2 = 4 from rfl, show (2 : ℕ) ^ 3 = 8 from rfl,
      show (2 : ℕ) ^ 4 = 16 from rfl, show (2 : ℕ) ^ 5 = 32 from rfl,
      show (2 : ℕ) ^ 6 = 64 from rfl,
      show (2 : ℕ) ^ 7 = 128 from rfl] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
    omega
  have hdot :
      (natToBitString8 a ⬝ᵥ natToBitString8 b) =
        decide ((∑ k : Fin 8, (natBit a k.val && natBit b k.val).toNat) % 2 = 1) := by
    rw [BitString.dotProduct_eq_parityOn, parityOn]
    congr 2
    have hcard :
        #{i ∈ {i | natToBitString8 b i = true} | natToBitString8 a i = true} =
          ∑ k : Fin 8, (natBit a k.val && natBit b k.val).toNat := by
      rw [Finset.card_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [natToBitString8]
      by_cases ha : natBit a k.val = true <;> by_cases hb : natBit b k.val = true <;>
        simp [ha, hb]
    exact congrArg (· % 2) hcard
  have hnat : natDot8 a b =
      decide (((((a % 2) * (b % 2) + ((a / 2) % 2) * ((b / 2) % 2) +
          (((a / 4) % 2) * ((b / 4) % 2) + ((a / 8) % 2) * ((b / 8) % 2))) +
        (((a / 16) % 2) * ((b / 16) % 2) + ((a / 32) % 2) * ((b / 32) % 2) +
          (((a / 64) % 2) * ((b / 64) % 2) + ((a / 128) % 2) * ((b / 128) % 2)))) % 2) = 1) :=
    Bool.eq_iff_iff.mpr (by rw [natDot8, Nat.beq_eq, decide_eq_true_iff]; rfl)
  rw [hnat, hsum, ← hdot]

/-- Check that all entries of a `BitTree ℕ 8` lie in `[0, 255]`. -/
@[expose]
def allLt256 (t : BitTree ℕ 8) : Bool :=
  t.allBool fun v ↦ Nat.ble v 255

/-- Byte-level function defined by a `BitTree ℕ 8` of byte entries. -/
@[expose]
def byteFunOfNatTree (t : BitTree ℕ 8) (x : Byte) : Byte :=
  Fin.ofNat 256 (t.getNat8 x.val)

/-- Canonical `SBox 8 8` defined by a `BitTree ℕ 8` of byte entries. -/
@[expose]
def sboxOfNatTree (t : BitTree ℕ 8) : SBox 8 8 :=
  sboxOfByteFun (byteFunOfNatTree t)

/-- When `t.allLt256 = true`, every leaf value of `t` is `< 256`. -/
theorem get_lt_256_of_allLt256 {t : BitTree ℕ 8} (ht : t.allLt256 = true) (x : BitString 8) :
    t.get x < 256 := by
  have hle : t.get x ≤ 255 := Nat.ble_eq.mp ((allBool_eq_true_iff _ t).mp ht x)
  omega

/-- When `t.allLt256 = true`, `(byteFunOfNatTree t x).val = t.getNat8 x.val`. -/
theorem val_byteFunOfNatTree {t : BitTree ℕ 8} (ht : t.allLt256 = true) (x : Byte) :
    (byteFunOfNatTree t x).val = t.getNat8 x.val := by
  have hlt : t.getNat8 x.val < 256 := get_lt_256_of_allLt256 ht (natToBitString8 x.val)
  simp [byteFunOfNatTree, Nat.mod_eq_of_lt hlt]

/-- When `t.allLt256 = true`, `sboxOfNatTree t x = natToBitString8 (t.get x)`. -/
theorem sboxOfNatTree_apply {t : BitTree ℕ 8} (ht : t.allLt256 = true) (x : BitString 8) :
    sboxOfNatTree t x = natToBitString8 (t.get x) := by
  rw [sboxOfNatTree, sboxOfByteFun_apply, ← natToBitString8_eq_equivFin_symm,
    val_byteFunOfNatTree ht, getNat8_val_equivFin]

/-- Pure-constructor range tree `start, start + 1, …, start + 2^n - 1` for instant kernel checks. -/
@[expose]
def mkRangeTree (start : ℕ) : (n : ℕ) → BitTree ℕ n
  | 0 => .leaf start
  | n + 1 => .node (mkRangeTree start n) (mkRangeTree (start + 2 ^ n) n)

/-- Entry `x` of `mkRangeTree start n` equals `start + (BitString.equivFin n x).val`. -/
theorem get_mkRangeTree :
    ∀ (start : ℕ) {n : ℕ} (x : BitString n),
      (mkRangeTree start n).get x = start + (BitString.equivFin n x : ℕ)
  | start, 0, x => by
      simp [mkRangeTree, get]
  | start, n + 1, x => by
      rw [mkRangeTree, get, BitString.val_equivFin_succ]
      cases h : x (Fin.last n)
      · simp only [Bool.false_eq_true, ↓reduceIte, get_mkRangeTree, Bool.toNat_false, zero_mul,
          add_zero]
      · simp only [↓reduceIte, get_mkRangeTree, Bool.toNat_true, one_mul]
        omega

/-- Pure-`Nat` recursive lookup in a `BitTree α n` using a halved power-of-2 mask `p`. -/
@[expose]
def getFastAux {α : Type*} : {n : ℕ} → BitTree α n → ℕ → ℕ → α
  | 0, .leaf a, _, _ => a
  | _ + 1, .node l r, v, p =>
      if Nat.beq (Nat.mod (Nat.div v p) 2) 1 then
        r.getFastAux v (Nat.div p 2)
      else
        l.getFastAux v (Nat.div p 2)

/-- Pure-`Nat` depth-8 lookup with zero `Nat.pow` calls (`p = 128, 64, …, 1`). -/
@[expose]
def getFast8 {α : Type*} (t : BitTree α 8) (v : ℕ) : α :=
  t.getFastAux v 128

/-- `getFast8 t v` agrees identically with `getNat8 t v`. -/
theorem getFast8_eq_getNat8 {α : Type*} (t : BitTree α 8) (v : ℕ) :
    t.getFast8 v = t.getNat8 v := by
  have hgen : ∀ {n : ℕ} (f : BitString n) (u : BitTree α n) (p : ℕ),
      (∀ k, n = k + 1 → p = 2 ^ k) → (∀ i : Fin n, f i = natBit v i.val) →
      u.getFastAux v p = u.get f := by
    intro n f u p hp hf
    induction u generalizing p with
    | leaf _ => rfl
    | node l r ihl ihr =>
      rename_i m
      have hpm : p = 2 ^ m := hp m rfl
      have hnext : ∀ k, m = k + 1 → Nat.div p 2 = 2 ^ k := by
        intro k hk
        subst hk
        rw [hpm, pow_succ]
        change (2 ^ k * 2) / 2 = 2 ^ k
        omega
      have hlast : f (Fin.last m) = Nat.beq (Nat.mod (Nat.div v p) 2) 1 := by
        rw [hf (Fin.last m), hpm]
        rfl
      have hinit : ∀ i : Fin m, Fin.init f i = natBit v i.val := fun i ↦ hf i.castSucc
      simp only [getFastAux, get, hlast]
      split_ifs
      · exact ihr (Fin.init f) (Nat.div p 2) hnext hinit
      · exact ihl (Fin.init f) (Nat.div p 2) hnext hinit
  exact hgen (natToBitString8 v) t 128
    (fun k hk ↦ by rw [show k = 7 by omega]; rfl) (fun _ ↦ rfl)

/-- Pure-`Nat` XOR shift on a `BitTree α n` using a halved power-of-2 mask `p`. -/
@[expose]
def xorShiftAux {α : Type*} : {n : ℕ} → ℕ → ℕ → BitTree α n → BitTree α n
  | 0, _, _, t => t
  | _ + 1, dx, p, .node l r =>
      let sl := l.xorShiftAux dx (Nat.div p 2)
      let sr := r.xorShiftAux dx (Nat.div p 2)
      if Nat.beq (Nat.mod (Nat.div dx p) 2) 1 then .node sr sl else .node sl sr

/-- `xorShiftAux dx 128 t` agrees identically with `xorShift (natToBitString8 dx) t`. -/
theorem xorShiftAux_eq_xorShift {α : Type*} (dx : ℕ) (t : BitTree α 8) :
    t.xorShiftAux dx 128 = t.xorShift (natToBitString8 dx) := by
  have hgen : ∀ {n : ℕ} (f : BitString n) (u : BitTree α n) (p : ℕ),
      (∀ k, n = k + 1 → p = 2 ^ k) → (∀ i : Fin n, f i = natBit dx i.val) →
      u.xorShiftAux dx p = u.xorShift f := by
    intro n f u p hp hf
    induction u generalizing p with
    | leaf _ => rfl
    | node l r ihl ihr =>
      rename_i m
      have hpm : p = 2 ^ m := hp m rfl
      have hnext : ∀ k, m = k + 1 → Nat.div p 2 = 2 ^ k := by
        intro k hk
        subst hk
        rw [hpm, pow_succ]
        change (2 ^ k * 2) / 2 = 2 ^ k
        omega
      have hlast : f (Fin.last m) = Nat.beq (Nat.mod (Nat.div dx p) 2) 1 := by
        rw [hf (Fin.last m), hpm]
        rfl
      have hinit : ∀ i : Fin m, Fin.init f i = natBit dx i.val := fun i ↦ hf i.castSucc
      simp only [xorShiftAux, xorShift, hlast,
        ihl (Fin.init f) (Nat.div p 2) hnext hinit, ihr (Fin.init f) (Nat.div p 2) hnext hinit]
  exact hgen (natToBitString8 dx) t 128
    (fun k hk ↦ by rw [show k = 7 by omega]; rfl) (fun _ ↦ rfl)

/-- Parity equality of two natural numbers modulo `2` is the negation of their bit XOR. -/
theorem beq_mod2_iff_xor_false (x y : ℕ) :
    Nat.beq (Nat.mod x 2) (Nat.mod y 2) =
      !(Nat.beq (Nat.mod x 2) 1 ^^ Nat.beq (Nat.mod y 2) 1) := by
  have hx : x % 2 < 2 := Nat.mod_lt _ (by omega)
  have hy : y % 2 < 2 := Nat.mod_lt _ (by omega)
  change Nat.beq (x % 2) (y % 2) = !(Nat.beq (x % 2) 1 ^^ Nat.beq (y % 2) 1)
  rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with h0 | h0 <;>
    rcases (by omega : y % 2 = 0 ∨ y % 2 = 1) with h1 | h1 <;>
    rw [h0, h1] <;> rfl


/-- Pure-`Nat` verified bijectivity test using `mkRangeTree 0 8` and `getFast8`. -/
theorem bijective_of_invNatTree (t inv : BitTree ℕ 8) (ht : t.allLt256 = true)
    (hcheck : (zipWith (fun a b ↦ Nat.beq (inv.getFast8 a) b) t (mkRangeTree 0 8)).allBool id =
      true) :
    Function.Bijective (byteFunOfNatTree t) := by
  have hall := (allBool_eq_true_iff id _).mp hcheck
  have hleft : Function.LeftInverse (byteFunOfNatTree inv) (byteFunOfNatTree t) := by
    intro x
    have hx := hall ((BitString.equivFin 8).symm x)
    rw [get_zipWith, get_mkRangeTree, zero_add, Equiv.apply_symm_apply] at hx
    have heqVal : inv.getFast8 (t.get ((BitString.equivFin 8).symm x)) = x.val :=
      Nat.beq_eq.mp hx
    rw [getFast8_eq_getNat8] at heqVal
    have hgt : t.getNat8 x.val = t.get ((BitString.equivFin 8).symm x) := by
      rw [getNat8, natToBitString8_eq_equivFin_symm]
    apply Fin.ext
    simp only [byteFunOfNatTree, Fin.val_ofNat]
    have hmodt : t.getNat8 x.val % 256 = t.getNat8 x.val :=
      Nat.mod_eq_of_lt (get_lt_256_of_allLt256 ht (natToBitString8 x.val))
    rw [hmodt, hgt, heqVal, Nat.mod_eq_of_lt x.isLt]
  exact Finite.injective_iff_bijective.mp hleft.injective

/-- Check a predicate on `k ∈ [lo, lo + len)` via pure-`Nat` recursive loop. -/
@[expose]
def checkRange (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, len + 1 => f lo && checkRange f (lo + 1) len

/-- Soundness of `checkRange`. -/
theorem checkRange_eq_true_iff (f : ℕ → Bool) :
    ∀ (lo len : ℕ), checkRange f lo len = true ↔ ∀ k : ℕ, lo ≤ k → k < lo + len → f k = true
  | lo, 0 => by
      simp only [checkRange, add_zero, true_iff]
      intro k h1 h2
      omega
  | lo, len + 1 => by
      simp only [checkRange, Bool.and_eq_true, checkRange_eq_true_iff]
      constructor
      · rintro ⟨h0, hrest⟩ k h1 h2
        by_cases hk : k = lo
        · subst hk; exact h0
        · exact hrest k (by omega) (by omega)
      · intro h
        exact ⟨h lo le_rfl (by omega), fun k h1 h2 ↦ h k (by omega) (by omega)⟩

/-- `unitVec r` equals `natToBitString8 (2 ^ r.val)` for `r : Fin 8`. -/
theorem unitVec_eq_natToBitString8 (r : Fin 8) :
    unitVec r = natToBitString8 (2 ^ r.val) := by
  funext i
  rw [unitVec_apply, natToBitString8, natBit_eq_testBit, Nat.testBit_two_pow]
  by_cases h : i = r
  · subst h
    simp
  · have hval : r.val ≠ i.val := fun hv ↦ h (Fin.ext hv.symm)
    simp [h, hval]


/-! ### Fast Single-Pass Linear Walsh Bound and Attainment Checkers -/

/-- Linear-traversal check that every Walsh coefficient of component `β` has magnitude `≤ bound`. -/
@[expose]
def walshAllLe (t : BitTree ℕ 8) (β bound : ℕ) : Bool :=
  ((t.map fun b ↦ if natDot8 b β then (-1 : ℤ) else 1).fwht).allBool
    fun z ↦ Nat.ble z.natAbs bound

/-- Linear-traversal check that some Walsh coefficient of component `β` attains `bound`. -/
@[expose]
def walshAnyEq (t : BitTree ℕ 8) (β bound : ℕ) : Bool :=
  ((t.map fun b ↦ if natDot8 b β then (-1 : ℤ) else 1).fwht).anyBool
    fun z ↦ Nat.beq z.natAbs bound

private theorem get_componentFwht_eq_walshInt (t : BitTree ℕ 8) (ht : t.allLt256 = true)
    (β : Byte) (φ : BitString 8) :
    ((t.map fun b ↦ if natDot8 b β.val then (-1 : ℤ) else 1).fwht).get φ =
      walshInt (componentFunc (sboxOfNatTree t) ((BitString.equivFin 8).symm β)) φ := by
  have hfn : ∀ x : BitString 8,
      (t.map fun b ↦ natDot8 b β.val).get x =
        componentFunc (sboxOfNatTree t) ((BitString.equivFin 8).symm β) x := by
    intro x
    rw [get_map, componentFunc_apply, sboxOfNatTree_apply ht,
      ← natToBitString8_eq_equivFin_symm, natDot8_eq_dotProduct]
  have hmap :
      (t.map fun b ↦ if natDot8 b β.val then (-1 : ℤ) else 1) =
        (t.map fun b ↦ natDot8 b β.val).map fun b ↦ if b then (-1 : ℤ) else 1 := by
    have hcomp : ∀ {n : ℕ} (u : BitTree ℕ n),
        u.map (fun b ↦ if natDot8 b β.val then (-1 : ℤ) else 1) =
          (u.map fun b ↦ natDot8 b β.val).map fun b ↦ if b then (-1 : ℤ) else 1 := by
      intro n u
      induction u with
      | leaf _ => rfl
      | node _ _ ihl ihr => simp [map, ihl, ihr]
    exact hcomp t
  rw [hmap]
  exact get_fwht_sign_eq_walshInt _ _ hfn φ

/-- Soundness of `walshAllLe`: if `t.walshAllLe β.val B = true`, then
`maxAbsWalshNat (componentFunc (sboxOfNatTree t) ((BitString.equivFin 8).symm β)) ≤ B`. -/
theorem maxAbsWalshNat_le_of_walshAllLe (t : BitTree ℕ 8) (ht : t.allLt256 = true)
    (β : Byte) (B : ℕ) (hok : t.walshAllLe β.val B = true) :
    maxAbsWalshNat (componentFunc (sboxOfNatTree t) ((BitString.equivFin 8).symm β)) ≤ B := by
  have hall := (allBool_eq_true_iff _ _).mp hok
  apply (maxAbsWalshNat_le_iff _ B).mpr
  intro φ
  rw [← get_componentFwht_eq_walshInt t ht β φ]
  exact Nat.ble_eq.mp (hall φ)

/-- Soundness of `walshAllLe` + `walshAnyEq`: exact equality `maxAbsWalshNat = M`. -/
theorem maxAbsWalshNat_eq_of_walshAllLe_and_anyEq (t : BitTree ℕ 8) (ht : t.allLt256 = true)
    (β : Byte) (M : ℕ) (hle : t.walshAllLe β.val M = true) (heq : t.walshAnyEq β.val M = true) :
    maxAbsWalshNat (componentFunc (sboxOfNatTree t) ((BitString.equivFin 8).symm β)) = M := by
  have hall := (allBool_eq_true_iff _ _).mp hle
  obtain ⟨φ, hφ⟩ := (anyBool_eq_true_iff _ _).mp heq
  apply maxAbsWalshNat_eq_of_bounds
  · intro ψ
    rw [← get_componentFwht_eq_walshInt t ht β ψ]
    exact Nat.ble_eq.mp (hall ψ)
  · exact ⟨φ, by rw [← get_componentFwht_eq_walshInt t ht β φ]; exact Nat.beq_eq.mp hφ⟩

end BitTree

end Papers.arxiv_2206_09424
