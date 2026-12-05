module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Klíma, Jonatan Kolegar, "Well
   quasi-orders arising from finite ordered semigroups", arXiv:2203.06535,
   https://arxiv.org/abs/2203.06535. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Mathlib.Algebra.Free
public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Algebra.Group.WithOne.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
public import Mathlib.Data.PNat.Basic
public import Mathlib.Order.WellQuasiOrder

import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.WithOne.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Induction

/-!
# Preliminaries for Well Quasi-Orders Arising from Finite Ordered Semigroups

This module formalizes Section 2 (`s:preliminaries`) of Ondřej Klíma and Jonatan Kolegar,
*Well Quasi-Orders Arising from Finite Ordered Semigroups* (`arXiv:2203.06535`).

## Main definitions

* `powSucc`, `powPNat`: positive integer powers in an arbitrary semigroup.
* `omegaPow`: the unique idempotent power `s^ω` of an element `s` in a finite semigroup.
* `evalHom`: the evaluation homomorphism `eval_S : S^+ → S`.
* `IsSemigroupIdeal`, `principalIdeal`, `GreenJLe`, `GreenJ`, `GreenLLe`, `GreenL`, `GreenRLe`,
  `IsSimpleSemigroup`: semigroup ideals and Green's relations (`J`, `L`, `R`).
* `leSigma`: the stable quasi-order `≤_σ` on `List A` induced by a homomorphism `σ : A^+ → S`.
* `IsFactorOfOmega`, `IsUnavoidable`, `periodicOmega`, `twoSidedLang`, `oneSidedLang`:
  infinite words (reusing `Cslib.ωSequence`), unavoidable languages, and the languages `L_σ`.
* `IsCongenial`: congeniality of a finite ordered semigroup.

## Main results

* `exists_idempotent_subprod`: Lemma `l:folk` (every sufficiently long sequence in a finite
  semigroup has a contiguous idempotent subproduct).
* `leSigma_isPreorder`, `leSigma_append`, `leSigma_map_le`: basic properties of `≤_σ`.
* `wellQuasiOrdered_leSigma_comp_map`: Lemma `l:vetsi-abeceda` (pullback of WQO along
  letter-to-letter homomorphisms).
* `isCongenial_iff_eval`: Lemma `l:evaluace` (`S` is congenial iff `≤_{eval_S}` is a WQO).
-/

public section

namespace Papers.arxiv_2203_06535

universe u v

/-! ### Positive Powers and Idempotent Powers in Semigroups -/

/-- The `(n + 1)`-st power `s^(n + 1)` of an element `s` in a semigroup. -/
@[expose] def powSucc {S : Type*} [Semigroup S] (s : S) : ℕ → S
  | 0 => s
  | n + 1 => powSucc s n * s

/-- Positive integer power `s^n` (`n : ℕ+`) in a semigroup. -/
@[expose] def powPNat {S : Type*} [Semigroup S] (s : S) (n : ℕ+) : S :=
  powSucc s (n.val - 1)

section PowLemmas

variable {S : Type*} [Semigroup S]

@[simp] theorem powSucc_zero (s : S) : powSucc s 0 = s := rfl

@[simp] theorem powSucc_succ (s : S) (n : ℕ) : powSucc s (n + 1) = powSucc s n * s := rfl

theorem powSucc_succ_left (s : S) (n : ℕ) : powSucc s (n + 1) = s * powSucc s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      powSucc s (n + 2) = powSucc s (n + 1) * s := rfl
      _ = (s * powSucc s n) * s := by rw [ih]
      _ = s * (powSucc s n * s) := mul_assoc _ _ _
      _ = s * powSucc s (n + 1) := rfl

theorem powSucc_mul_powSucc (s : S) (m n : ℕ) :
    powSucc s m * powSucc s n = powSucc s (m + n + 1) := by
  induction n with
  | zero => simp [powSucc]
  | succ n ih =>
    rw [powSucc_succ, ← mul_assoc, ih, ← powSucc_succ]
    congr 1

theorem coe_powSucc (s : S) (n : ℕ) :
    ((powSucc s n : S) : WithOne S) = (s : WithOne S) ^ (n + 1) := by
  induction n with
  | zero => simp [powSucc]
  | succ n ih =>
    rw [powSucc_succ, WithOne.coe_mul, ih, ← pow_succ]

theorem powSucc_powSucc (s : S) (m n : ℕ) :
    powSucc (powSucc s m) n = powSucc s ((m + 1) * (n + 1) - 1) := by
  apply WithOne.coe_injective
  rw [coe_powSucc, coe_powSucc, coe_powSucc, ← pow_mul]
  congr 1

theorem powSucc_mul_comm (s t : S) (n : ℕ) :
    powSucc (s * t) n * s = s * powSucc (t * s) n := by
  induction n with
  | zero => exact mul_assoc s t s
  | succ n ih =>
    calc
      powSucc (s * t) (n + 1) * s = powSucc (s * t) n * (s * t) * s := rfl
      _ = (powSucc (s * t) n * s) * (t * s) := by simp only [mul_assoc]
      _ = (s * powSucc (t * s) n) * (t * s) := by rw [ih]
      _ = s * powSucc (t * s) (n + 1) := by rw [mul_assoc, ← powSucc_succ]

theorem powSucc_eq_of_isIdempotentElem {e : S} (he : IsIdempotentElem e) (n : ℕ) :
    powSucc e n = e := by
  induction n with
  | zero => rfl
  | succ n ih => rw [powSucc_succ, ih, he.eq]

theorem map_powSucc {T : Type*} [Semigroup T] (f : S →ₙ* T) (s : S) (n : ℕ) :
    f (powSucc s n) = powSucc (f s) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [powSucc_succ, map_mul, ih, powSucc_succ]

@[simp] theorem powPNat_one (s : S) : powPNat s 1 = s := rfl

theorem powPNat_add (s : S) (m n : ℕ+) : powPNat s (m + n) = powPNat s m * powPNat s n := by
  unfold powPNat
  rw [powSucc_mul_powSucc]
  congr 1
  have hm : 1 ≤ m.val := m.pos
  have hn : 1 ≤ n.val := n.pos
  change (m.val + n.val) - 1 = (m.val - 1) + (n.val - 1) + 1
  omega

theorem powPNat_mul (s : S) (m n : ℕ+) : powPNat (powPNat s m) n = powPNat s (m * n) := by
  unfold powPNat
  rw [powSucc_powSucc]
  congr 1
  have hm : 1 ≤ m.val := m.pos
  have hn : 1 ≤ n.val := n.pos
  have hm' : m.val - 1 + 1 = m.val := by omega
  have hn' : n.val - 1 + 1 = n.val := by omega
  rw [hm', hn']
  rfl

theorem powPNat_eq_powSucc (s : S) (n : ℕ+) :
    powPNat s n = powSucc s (n.val - 1) := rfl

theorem coe_powPNat (s : S) (n : ℕ+) :
    ((powPNat s n : S) : WithOne S) = (s : WithOne S) ^ (n : ℕ) := by
  unfold powPNat
  rw [coe_powSucc]
  have hn : n.val - 1 + 1 = n.val := Nat.sub_add_cancel n.pos
  rw [hn]

theorem powPNat_eq_of_isIdempotentElem {e : S} (he : IsIdempotentElem e) (n : ℕ+) :
    powPNat e n = e :=
  powSucc_eq_of_isIdempotentElem he (n.val - 1)

theorem map_powPNat {T : Type*} [Semigroup T] (f : S →ₙ* T) (s : S) (n : ℕ+) :
    f (powPNat s n) = powPNat (f s) n :=
  map_powSucc f s (n.val - 1)

theorem powSucc_mono [Preorder S] [MulLeftMono S] [MulRightMono S]
    {s t : S} (h : s ≤ t) (n : ℕ) : powSucc s n ≤ powSucc t n := by
  induction n with
  | zero => exact h
  | succ n ih => exact mul_le_mul' ih h

theorem powPNat_mono [Preorder S] [MulLeftMono S] [MulRightMono S]
    {s t : S} (h : s ≤ t) (n : ℕ+) : powPNat s n ≤ powPNat t n :=
  powSucc_mono h (n.val - 1)

/-- In a finite semigroup, every element has a positive power that is idempotent. -/
theorem exists_isIdempotentElem_powPNat [Finite S] (s : S) :
    ∃ n : ℕ+, IsIdempotentElem (powPNat s n) := by
  obtain ⟨a, b, hab, hEq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ powSucc s n)
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm hEq.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
  set d := b - a
  have hd : 0 < d := Nat.sub_pos_of_lt hlt
  have hge : ∀ m : ℕ, a ≤ m → powSucc s (m + d) = powSucc s m := by
    intro m hm
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
    cases r with
    | zero => simpa [d, Nat.add_sub_of_le hlt.le] using hEq.symm
    | succ r =>
      have h1 : a + (r + 1) + d = b + r + 1 := by omega
      have h2 : a + (r + 1) = a + r + 1 := by omega
      rw [h1, ← powSucc_mul_powSucc, ← hEq, powSucc_mul_powSucc, ← h2]
  have hge_mul : ∀ m k : ℕ, a ≤ m → powSucc s (m + k * d) = powSucc s m := by
    intro m k hm
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.add_mul, one_mul, ← Nat.add_assoc,
        hge _ (Nat.le_trans hm (Nat.le_add_right m _)), ih]
  set k := a + 1
  have hkd_pos : 0 < k * d := Nat.mul_pos (Nat.succ_pos a) hd
  refine ⟨⟨k * d, hkd_pos⟩, ?_⟩
  change powSucc s (k * d - 1) * powSucc s (k * d - 1) = powSucc s (k * d - 1)
  rw [powSucc_mul_powSucc]
  have hidx : k * d - 1 + (k * d - 1) + 1 = (k * d - 1) + k * d := by omega
  rw [hidx]
  have ha_le : a ≤ k * d - 1 := by
    have : a + 1 ≤ k * d := Nat.le_mul_of_pos_right k hd
    omega
  exact hge_mul (k * d - 1) k ha_le

/-- Two idempotent positive powers of the same element in a semigroup must be equal. -/
theorem eq_of_isIdempotentElem_powPNat {s : S} {m n : ℕ+}
    (hm : IsIdempotentElem (powPNat s m)) (hn : IsIdempotentElem (powPNat s n)) :
    powPNat s m = powPNat s n := by
  calc
    powPNat s m = powPNat (powPNat s m) n := (powPNat_eq_of_isIdempotentElem hm n).symm
    _ = powPNat s (m * n) := powPNat_mul s m n
    _ = powPNat s (n * m) := by rw [mul_comm]
    _ = powPNat (powPNat s n) m := (powPNat_mul s n m).symm
    _ = powPNat s n := powPNat_eq_of_isIdempotentElem hn m

/-- The unique idempotent power `s^ω` of an element `s` in a finite semigroup. -/
noncomputable def omegaPow [Finite S] (s : S) : S :=
  powPNat s (Classical.choose (exists_isIdempotentElem_powPNat s))

/-- `s^ω` is idempotent. -/
theorem omegaPow_isIdempotentElem [Finite S] (s : S) : IsIdempotentElem (omegaPow s) :=
  Classical.choose_spec (exists_isIdempotentElem_powPNat s)

/-- There exists a positive integer `k` such that `s^k = s^ω`. -/
theorem exists_powPNat_eq_omegaPow [Finite S] (s : S) :
    ∃ k : ℕ+, powPNat s k = omegaPow s :=
  ⟨Classical.choose (exists_isIdempotentElem_powPNat s), rfl⟩

/-- Any idempotent positive power of `s` equals `s^ω`. -/
theorem eq_omegaPow_of_isIdempotentElem [Finite S] {s : S} {k : ℕ+}
    (hk : IsIdempotentElem (powPNat s k)) : powPNat s k = omegaPow s :=
  eq_of_isIdempotentElem_powPNat hk (omegaPow_isIdempotentElem s)

theorem omegaPow_eq_self_of_isIdempotentElem [Finite S] {e : S} (he : IsIdempotentElem e) :
    omegaPow e = e := by
  have h1 : IsIdempotentElem (powPNat e 1) := by simpa using he
  exact (eq_omegaPow_of_isIdempotentElem h1).symm

@[simp] theorem omegaPow_mul_omegaPow [Finite S] (s : S) : omegaPow s * omegaPow s = omegaPow s :=
  (omegaPow_isIdempotentElem s).eq

theorem omegaPow_mul_comm [Finite S] (s : S) : omegaPow s * s = s * omegaPow s := by
  obtain ⟨k, hk⟩ := exists_powPNat_eq_omegaPow s
  calc
    omegaPow s * s = powPNat s k * powPNat s 1 := by rw [hk, powPNat_one]
    _ = powPNat s (k + 1) := (powPNat_add s k 1).symm
    _ = powPNat s (1 + k) := by rw [add_comm]
    _ = powPNat s 1 * powPNat s k := powPNat_add s 1 k
    _ = s * omegaPow s := by rw [hk, powPNat_one]

theorem mul_omegaPow_assoc [Finite S] (s t : S) :
    omegaPow (s * t) * s = s * omegaPow (t * s) := by
  obtain ⟨k₁, hk₁⟩ := exists_powPNat_eq_omegaPow (s * t)
  obtain ⟨k₂, hk₂⟩ := exists_powPNat_eq_omegaPow (t * s)
  set k := k₁ * k₂
  have h1 : powPNat (s * t) k = omegaPow (s * t) := by
    rw [← powPNat_mul (s * t) k₁ k₂, hk₁,
      powPNat_eq_of_isIdempotentElem (omegaPow_isIdempotentElem (s * t))]
  have h2 : powPNat (t * s) k = omegaPow (t * s) := by
    rw [show k = k₂ * k₁ from mul_comm k₁ k₂, ← powPNat_mul (t * s) k₂ k₁, hk₂,
      powPNat_eq_of_isIdempotentElem (omegaPow_isIdempotentElem (t * s))]
  rw [← h1, ← h2]
  exact powSucc_mul_comm s t (k.val - 1)

theorem omegaPow_powPNat [Finite S] (s : S) (m : ℕ+) :
    omegaPow (powPNat s m) = omegaPow s := by
  obtain ⟨k, hk⟩ := exists_powPNat_eq_omegaPow (powPNat s m)
  rw [← hk, powPNat_mul s m k]
  exact eq_omegaPow_of_isIdempotentElem (by
    rw [← powPNat_mul s m k, hk]
    exact omegaPow_isIdempotentElem (powPNat s m))

theorem omegaPow_mono [Finite S] [Preorder S] [MulLeftMono S] [MulRightMono S]
    {s t : S} (h : s ≤ t) : omegaPow s ≤ omegaPow t := by
  obtain ⟨k₁, hk₁⟩ := exists_powPNat_eq_omegaPow s
  obtain ⟨k₂, hk₂⟩ := exists_powPNat_eq_omegaPow t
  have h1 : powPNat s (k₁ * k₂) = omegaPow s := by
    rw [← powPNat_mul s k₁ k₂, hk₁, powPNat_eq_of_isIdempotentElem (omegaPow_isIdempotentElem s)]
  have h2 : powPNat t (k₁ * k₂) = omegaPow t := by
    rw [mul_comm k₁ k₂, ← powPNat_mul t k₂ k₁, hk₂,
      powPNat_eq_of_isIdempotentElem (omegaPow_isIdempotentElem t)]
  rw [← h1, ← h2]
  exact powPNat_mono h (k₁ * k₂)

theorem map_omegaPow {T : Type*} [Semigroup T] [Finite S] [Finite T]
    (f : S →ₙ* T) (s : S) : f (omegaPow s) = omegaPow (f s) := by
  obtain ⟨k, hk⟩ := exists_powPNat_eq_omegaPow s
  rw [← hk, map_powPNat]
  exact eq_omegaPow_of_isIdempotentElem (by
    rw [← map_powPNat, hk]
    exact (omegaPow_isIdempotentElem s).map f)

end PowLemmas

/-! ### Semigroup Ideals and Green's Relations -/

section Green

variable {S : Type*} [Semigroup S]

/-- A two-sided ideal of a semigroup `S`: a nonempty subset closed under left and right
multiplication by elements of `S`. -/
def IsSemigroupIdeal (I : Set S) : Prop :=
  I.Nonempty ∧ (∀ t ∈ I, ∀ s : S, t * s ∈ I) ∧ (∀ t ∈ I, ∀ s : S, s * t ∈ I)

theorem isSemigroupIdeal_iff (I : Set S) :
    IsSemigroupIdeal I ↔
      I.Nonempty ∧ (∀ t ∈ I, ∀ s : S, t * s ∈ I) ∧ (∀ t ∈ I, ∀ s : S, s * t ∈ I) := by rfl

/-- The principal two-sided ideal `S^1 s S^1` generated by `s : S`. -/
def principalIdeal (s : S) : Set S :=
  { t : S | ∃ x y : WithOne S, x * (s : WithOne S) * y = (t : WithOne S) }

theorem mem_principalIdeal_self (s : S) : s ∈ principalIdeal s :=
  ⟨1, 1, by simp⟩

theorem principalIdeal_isSemigroupIdeal (s : S) : IsSemigroupIdeal (principalIdeal s) := by
  refine ⟨⟨s, mem_principalIdeal_self s⟩, ?_, ?_⟩
  · rintro t ⟨x, y, hxy⟩ u
    refine ⟨x, y * u, ?_⟩
    rw [← mul_assoc, hxy, WithOne.coe_mul]
  · rintro t ⟨x, y, hxy⟩ u
    refine ⟨u * x, y, ?_⟩
    rw [mul_assoc (u : WithOne S), mul_assoc (u : WithOne S), hxy, WithOne.coe_mul]

/-- Green's `J`-preorder: `s ≤_J t` iff `S^1 s S^1 ⊆ S^1 t S^1`. -/
def GreenJLe (s t : S) : Prop :=
  principalIdeal s ⊆ principalIdeal t

theorem greenJLe_iff (s t : S) :
    GreenJLe s t ↔ ∃ x y : WithOne S, x * (t : WithOne S) * y = (s : WithOne S) := by
  constructor
  · intro h
    exact h (mem_principalIdeal_self s)
  · rintro ⟨x, y, hxy⟩ u ⟨a, b, hab⟩
    refine ⟨a * x, y * b, ?_⟩
    calc
      a * x * (t : WithOne S) * (y * b) = a * (x * (t : WithOne S) * y) * b := by
        simp only [mul_assoc]
      _ = a * (s : WithOne S) * b := by rw [hxy]
      _ = (u : WithOne S) := hab

theorem greenJLe_refl (s : S) : GreenJLe s s := subset_rfl

theorem greenJLe_trans {s t u : S} (h₁ : GreenJLe s t) (h₂ : GreenJLe t u) : GreenJLe s u :=
  h₁.trans h₂

theorem greenJLe_mul_left (s t : S) : GreenJLe (s * t) t := by
  rw [greenJLe_iff]
  exact ⟨(s : WithOne S), 1, by simp [WithOne.coe_mul]⟩

theorem greenJLe_mul_right (s t : S) : GreenJLe (s * t) s := by
  rw [greenJLe_iff]
  exact ⟨1, (t : WithOne S), by simp [WithOne.coe_mul]⟩

/-- Green's `J`-equivalence: `s J t` iff `S^1 s S^1 = S^1 t S^1`. -/
def GreenJ (s t : S) : Prop :=
  principalIdeal s = principalIdeal t

theorem greenJ_iff (s t : S) : GreenJ s t ↔ GreenJLe s t ∧ GreenJLe t s :=
  Set.Subset.antisymm_iff

theorem greenJ_refl (s : S) : GreenJ s s := Eq.refl (principalIdeal s)

theorem greenJ_symm {s t : S} (h : GreenJ s t) : GreenJ t s := h.symm

theorem greenJ_trans {s t u : S} (h₁ : GreenJ s t) (h₂ : GreenJ t u) : GreenJ s u :=
  h₁.trans h₂

end Green

/-- A semigroup is simple if it has no proper two-sided ideal. -/
def IsSimpleSemigroup (S : Type*) [Semigroup S] : Prop :=
  ∀ I : Set S, IsSemigroupIdeal I → I = Set.univ

theorem isSimpleSemigroup_iff_forall_greenJ (S : Type*) [Semigroup S] :
    IsSimpleSemigroup S ↔ ∀ s t : S, GreenJ s t := by
  constructor
  · intro hS s t
    rw [GreenJ, hS _ (principalIdeal_isSemigroupIdeal s),
      hS _ (principalIdeal_isSemigroupIdeal t)]
  · intro hJ I hI
    ext t
    simp only [Set.mem_univ, iff_true]
    obtain ⟨s, hs⟩ := hI.1
    have ht : t ∈ principalIdeal s := by
      rw [hJ s t]
      exact mem_principalIdeal_self t
    obtain ⟨x, y, hxy⟩ := ht
    cases x using WithOne.recOneCoe with
    | one =>
      cases y using WithOne.recOneCoe with
      | one =>
        simp only [one_mul, mul_one, WithOne.coe_inj] at hxy
        exact hxy ▸ hs
      | coe b =>
        simp only [one_mul, ← WithOne.coe_mul, WithOne.coe_inj] at hxy
        exact hxy ▸ hI.2.1 s hs b
    | coe a =>
      cases y using WithOne.recOneCoe with
      | one =>
        simp only [mul_one, ← WithOne.coe_mul, WithOne.coe_inj] at hxy
        exact hxy ▸ hI.2.2 s hs a
      | coe b =>
        simp only [← WithOne.coe_mul, WithOne.coe_inj] at hxy
        exact hxy ▸ hI.2.1 (a * s) (hI.2.2 s hs a) b

section Green

variable {S : Type*} [Semigroup S]

/-- Green's `L`-preorder: `s ≤_L t` iff there exists `y ∈ S^1` such that `y * t = s`. -/
def GreenLLe (s t : S) : Prop :=
  ∃ y : WithOne S, y * (t : WithOne S) = (s : WithOne S)

/-- Green's `L`-equivalence: `s L t` iff `s ≤_L t` and `t ≤_L s`. -/
def GreenL (s t : S) : Prop :=
  GreenLLe s t ∧ GreenLLe t s

/-- Green's `R`-preorder: `s ≤_R t` iff there exists `y ∈ S^1` such that `t * y = s`. -/
def GreenRLe (s t : S) : Prop :=
  ∃ y : WithOne S, (t : WithOne S) * y = (s : WithOne S)

theorem greenLLe_iff (s t : S) :
    GreenLLe s t ↔ ∃ y : WithOne S, y * (t : WithOne S) = (s : WithOne S) := by rfl

theorem greenL_iff (s t : S) : GreenL s t ↔ GreenLLe s t ∧ GreenLLe t s := by rfl

theorem greenRLe_iff (s t : S) :
    GreenRLe s t ↔ ∃ y : WithOne S, (t : WithOne S) * y = (s : WithOne S) := by rfl

theorem greenLLe_refl (s : S) : GreenLLe s s := ⟨1, one_mul _⟩

theorem greenLLe_trans {s t u : S} (h₁ : GreenLLe s t) (h₂ : GreenLLe t u) : GreenLLe s u := by
  obtain ⟨y₁, hy₁⟩ := h₁
  obtain ⟨y₂, hy₂⟩ := h₂
  exact ⟨y₁ * y₂, by rw [mul_assoc, hy₂, hy₁]⟩

theorem greenLLe_mul_left (s t : S) : GreenLLe (s * t) t :=
  ⟨(s : WithOne S), (WithOne.coe_mul s t).symm⟩

theorem greenRLe_refl (s : S) : GreenRLe s s := ⟨1, mul_one _⟩

theorem greenRLe_trans {s t u : S} (h₁ : GreenRLe s t) (h₂ : GreenRLe t u) : GreenRLe s u := by
  obtain ⟨y₁, hy₁⟩ := h₁
  obtain ⟨y₂, hy₂⟩ := h₂
  exact ⟨y₂ * y₁, by rw [← mul_assoc, hy₂, hy₁]⟩

theorem greenRLe_mul_right (s t : S) : GreenRLe (s * t) s :=
  ⟨(t : WithOne S), (WithOne.coe_mul s t).symm⟩

theorem greenJLe_of_greenLLe {s t : S} (h : GreenLLe s t) : GreenJLe s t := by
  obtain ⟨y, hy⟩ := h
  rw [greenJLe_iff]
  exact ⟨y, 1, by simpa using hy⟩

theorem greenJLe_of_greenRLe {s t : S} (h : GreenRLe s t) : GreenJLe s t := by
  obtain ⟨y, hy⟩ := h
  rw [greenJLe_iff]
  exact ⟨1, y, by simpa using hy⟩

/-- An idempotent is a right identity for every element in its `L`-class (in fact for any
`s ≤_L e`). -/
theorem mul_idempotent_of_greenLLe {s e : S} (he : IsIdempotentElem e) (h : GreenLLe s e) :
    s * e = s := by
  obtain ⟨y, hy⟩ := h
  apply WithOne.coe_injective
  calc
    ((s * e : S) : WithOne S) = (s : WithOne S) * (e : WithOne S) := WithOne.coe_mul s e
    _ = y * (e : WithOne S) * (e : WithOne S) := by rw [hy]
    _ = y * ((e * e : S) : WithOne S) := by rw [mul_assoc, WithOne.coe_mul]
    _ = y * (e : WithOne S) := by rw [he.eq]
    _ = (s : WithOne S) := hy

/-- Green's left stability in a finite semigroup: if `a ≤_L b` and `b ≤_J a`, then `b ≤_L a`. -/
theorem greenLLe_of_greenJLe_of_greenLLe [Finite S] {a b : S}
    (hab : GreenLLe a b) (hba : GreenJLe b a) : GreenLLe b a := by
  obtain ⟨u, hu⟩ := hab
  obtain ⟨x, y, hxy⟩ := (greenJLe_iff b a).mp hba
  have hstep : ∀ k : ℕ, (x * u) ^ k * (b : WithOne S) * y ^ k = (b : WithOne S) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        (x * u) ^ (k + 1) * (b : WithOne S) * y ^ (k + 1)
            = (x * u) ^ k * ((x * u) * (b : WithOne S) * y) * y ^ k := by
              rw [pow_succ, pow_succ']; simp only [mul_assoc]
        _ = (x * u) ^ k * (b : WithOne S) * y ^ k := by
              have h1 : (x * u) * (b : WithOne S) * y = (b : WithOne S) := by
                rw [mul_assoc x u (b : WithOne S), hu, hxy]
              rw [h1]
        _ = (b : WithOne S) := ih
  cases hxu : x * u using WithOne.recOneCoe with
  | one =>
    cases hu1 : u using WithOne.recOneCoe with
    | one =>
      simp only [hu1, one_mul, WithOne.coe_inj] at hu
      exact hu ▸ greenLLe_refl a
    | coe u' =>
      cases hx1 : x using WithOne.recOneCoe with
      | one => simp [hx1, hu1] at hxu
      | coe x' => simp [hx1, hu1, ← WithOne.coe_mul] at hxu
  | coe w =>
    obtain ⟨k, hk⟩ := exists_powPNat_eq_omegaPow w
    have hpow_idem : (x * u) ^ (k : ℕ) * (x * u) ^ (k : ℕ) = (x * u) ^ (k : ℕ) := by
      rw [hxu, ← coe_powPNat w k, hk, ← WithOne.coe_mul, omegaPow_mul_omegaPow]
    have hfix : (x * u) ^ (k : ℕ) * (b : WithOne S) = (b : WithOne S) := by
      have hkstep := hstep k
      calc
        (x * u) ^ (k : ℕ) * (b : WithOne S)
            = (x * u) ^ (k : ℕ) * ((x * u) ^ (k : ℕ) * (b : WithOne S) * y ^ (k : ℕ)) := by
              rw [hkstep]
        _ = ((x * u) ^ (k : ℕ) * (x * u) ^ (k : ℕ)) * (b : WithOne S) * y ^ (k : ℕ) := by
              simp only [mul_assoc]
        _ = (x * u) ^ (k : ℕ) * (b : WithOne S) * y ^ (k : ℕ) := by rw [hpow_idem]
        _ = (b : WithOne S) := hkstep
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero k.pos.ne'
    refine ⟨(x * u) ^ m * x, ?_⟩
    calc
      (x * u) ^ m * x * (a : WithOne S)
          = (x * u) ^ m * x * (u * (b : WithOne S)) := by rw [hu]
      _ = (x * u) ^ m * (x * u) * (b : WithOne S) := by simp only [mul_assoc]
      _ = (x * u) ^ (k : ℕ) * (b : WithOne S) := by rw [hm, pow_succ]
      _ = (b : WithOne S) := hfix

/-- Green's right stability in a finite semigroup: if `a ≤_R b` and `b ≤_J a`, then `b ≤_R a`. -/
theorem greenRLe_of_greenJLe_of_greenRLe [Finite S] {a b : S}
    (hab : GreenRLe a b) (hba : GreenJLe b a) : GreenRLe b a := by
  obtain ⟨u, hu⟩ := hab
  obtain ⟨x, y, hxy⟩ := (greenJLe_iff b a).mp hba
  have hstep : ∀ k : ℕ, x ^ k * (b : WithOne S) * (u * y) ^ k = (b : WithOne S) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        x ^ (k + 1) * (b : WithOne S) * (u * y) ^ (k + 1)
            = x ^ k * (x * (b : WithOne S) * (u * y)) * (u * y) ^ k := by
              rw [pow_succ, pow_succ']; simp only [mul_assoc]
        _ = x ^ k * (b : WithOne S) * (u * y) ^ k := by
              have h1 : x * (b : WithOne S) * (u * y) = (b : WithOne S) := by
                calc
                  x * (b : WithOne S) * (u * y) = x * ((b : WithOne S) * u) * y := by
                    simp only [mul_assoc]
                  _ = x * (a : WithOne S) * y := by rw [hu]
                  _ = (b : WithOne S) := hxy
              rw [h1]
        _ = (b : WithOne S) := ih
  cases huy : u * y using WithOne.recOneCoe with
  | one =>
    cases hu1 : u using WithOne.recOneCoe with
    | one =>
      simp only [hu1, mul_one, WithOne.coe_inj] at hu
      exact hu ▸ greenRLe_refl a
    | coe u' =>
      cases hy1 : y using WithOne.recOneCoe with
      | one => simp [hy1, hu1] at huy
      | coe y' => simp [hy1, hu1, ← WithOne.coe_mul] at huy
  | coe w =>
    obtain ⟨k, hk⟩ := exists_powPNat_eq_omegaPow w
    have hpow_idem : (u * y) ^ (k : ℕ) * (u * y) ^ (k : ℕ) = (u * y) ^ (k : ℕ) := by
      rw [huy, ← coe_powPNat w k, hk, ← WithOne.coe_mul, omegaPow_mul_omegaPow]
    have hfix : (b : WithOne S) * (u * y) ^ (k : ℕ) = (b : WithOne S) := by
      have hkstep := hstep k
      calc
        (b : WithOne S) * (u * y) ^ (k : ℕ)
            = (x ^ (k : ℕ) * (b : WithOne S) * (u * y) ^ (k : ℕ)) * (u * y) ^ (k : ℕ) := by
              rw [hkstep]
        _ = x ^ (k : ℕ) * (b : WithOne S) * ((u * y) ^ (k : ℕ) * (u * y) ^ (k : ℕ)) := by
              simp only [mul_assoc]
        _ = x ^ (k : ℕ) * (b : WithOne S) * (u * y) ^ (k : ℕ) := by rw [hpow_idem]
        _ = (b : WithOne S) := hkstep
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero k.pos.ne'
    refine ⟨y * (u * y) ^ m, ?_⟩
    calc
      (a : WithOne S) * (y * (u * y) ^ m)
          = ((b : WithOne S) * u) * (y * (u * y) ^ m) := by rw [hu]
      _ = (b : WithOne S) * ((u * y) * (u * y) ^ m) := by simp only [mul_assoc]
      _ = (b : WithOne S) * (u * y) ^ (k : ℕ) := by rw [hm, pow_succ']
      _ = (b : WithOne S) := hfix

end Green

/-! ### Finite Multicolor Ramsey for Triangles and Lemma `l:folk` -/

/-- Auxiliary finite multicolor Ramsey bound for monochromatic triangles: for `c` colors,
any coloring of pairs `{i, j}` (`0 ≤ i < j < ramseyTriBound c`) admits a monochromatic
triangle `i < j < k`. -/
private def ramseyTriBound : ℕ → ℕ
  | 0 => 2
  | c + 1 => (c + 1) * ramseyTriBound c + 1

private theorem ramseyTriBound_ge_two (c : ℕ) : 2 ≤ ramseyTriBound c := by
  induction c with
  | zero => decide
  | succ c ih =>
    simp only [ramseyTriBound]
    have : 1 * 2 ≤ (c + 1) * ramseyTriBound c := Nat.mul_le_mul (Nat.succ_pos c) ih
    omega

private theorem exists_monochromatic_triangle {c : ℕ} {C : Type*} [Fintype C]
    (hC : Fintype.card C = c) (f : ∀ i j : ℕ, i < j → C) :
    ∃ i j k : ℕ, i < j ∧ j < k ∧ k < ramseyTriBound c ∧
      ∃ hij : i < j, ∃ hjk : j < k, ∃ hik : i < k,
        f i j hij = f j k hjk ∧ f i j hij = f i k hik := by
  induction c generalizing C with
  | zero =>
    have hEmpty : IsEmpty C := Fintype.card_eq_zero_iff.mp hC
    exact isEmptyElim (f 0 1 Nat.zero_lt_one)
  | succ c ih =>
    classical
    set N := ramseyTriBound c
    have hN_pos : 0 < N := by have := ramseyTriBound_ge_two c; omega
    set M := (c + 1) * N
    have hlt_card :
        (Finset.univ : Finset C).card * (N - 1) < (Finset.univ : Finset (Fin M)).card := by
      simp only [Finset.card_univ, Fintype.card_fin, hC]
      have : (c + 1) * (N - 1) + (c + 1) = (c + 1) * N := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel hN_pos]
      omega
    let g : Fin M → C := fun x ↦ f 0 (x.val + 1) (Nat.succ_pos x.val)
    have hcol_ex : ∃ col : C, N ≤ (Finset.univ.filter (fun x : Fin M ↦ g x = col)).card := by
      by_contra hall
      push Not at hall
      have hsum : (Finset.univ : Finset (Fin M)).card =
          (Finset.univ : Finset C).sum
            (fun col ↦ (Finset.univ.filter (fun x : Fin M ↦ g x = col)).card) := by
        simpa using (Finset.card_eq_sum_card_fiberwise (f := g)
          (s := (Finset.univ : Finset (Fin M))) (t := (Finset.univ : Finset C))
          (fun _ _ ↦ Finset.mem_univ _))
      have hle : (Finset.univ : Finset C).sum
            (fun col ↦ (Finset.univ.filter (fun x : Fin M ↦ g x = col)).card) ≤
          (Finset.univ : Finset C).sum (fun _col ↦ N - 1) :=
        Finset.sum_le_sum fun col _ ↦ Nat.le_sub_one_of_lt (hall col)
      rw [Finset.sum_const, Nat.nsmul_eq_mul] at hle
      omega
    obtain ⟨col, hS_ge⟩ := hcol_ex
    set S_col := Finset.univ.filter (fun x : Fin M ↦ g x = col)
    by_cases hmono : ∃ x ∈ S_col, ∃ y ∈ S_col, ∃ hxy : x.val < y.val,
        f (x.val + 1) (y.val + 1) (Nat.add_lt_add_right hxy 1) = col
    · obtain ⟨x, hx, y, hy, hxy, hfy⟩ := hmono
      have hxg : f 0 (x.val + 1) (Nat.succ_pos x.val) = col := (Finset.mem_filter.mp hx).2
      have hyg : f 0 (y.val + 1) (Nat.succ_pos y.val) = col := (Finset.mem_filter.mp hy).2
      have hylt : y.val + 1 < ramseyTriBound (c + 1) := by
        change y.val + 1 < (c + 1) * N + 1
        have : y.val < (c + 1) * N := y.isLt
        omega
      refine ⟨0, x.val + 1, y.val + 1, Nat.succ_pos x.val, Nat.add_lt_add_right hxy 1, hylt,
        Nat.succ_pos x.val, Nat.add_lt_add_right hxy 1, Nat.succ_pos y.val, ?_, ?_⟩
      · rw [hxg, hfy]
      · rw [hxg, hyg]
    · push Not at hmono
      let emb : Fin S_col.card ↪o Fin M := S_col.orderEmbOfFin rfl
      let idx : ℕ → ℕ :=
        fun t ↦ if ht : t < N then (emb ⟨t, lt_of_lt_of_le ht hS_ge⟩).val + 1 else 0
      have hidx_mem : ∀ t (ht : t < N), emb ⟨t, lt_of_lt_of_le ht hS_ge⟩ ∈ S_col := fun t ht ↦
        S_col.orderEmbOfFin_mem rfl ⟨t, lt_of_lt_of_le ht hS_ge⟩
      have hidx_mono : ∀ {a b : ℕ}, a < b → b < N → idx a < idx b := by
        intro a b hab hb
        have ha : a < N := lt_trans hab hb
        simp only [idx, ha, hb, ↓reduceDIte]
        exact Nat.add_lt_add_right
          (emb.strictMono (show (⟨a, _⟩ : Fin S_col.card) < ⟨b, _⟩ from hab)) 1
      let C' := { x : C // x ≠ col }
      have hC'_card : Fintype.card C' = c := by
        have h1 : Fintype.card { x : C // x = col } = 1 := Fintype.card_unique
        rw [Fintype.card_subtype_compl, h1, hC]
        omega
      have hne_col : ∀ {a b : ℕ} (hab : a < b) (hb : b < N),
          f (idx a) (idx b) (hidx_mono hab hb) ≠ col := by
        intro a b hab hb
        have ha : a < N := lt_trans hab hb
        have hxa := hidx_mem a ha
        have hxb := hidx_mem b hb
        have hlt_val : (emb ⟨a, lt_of_lt_of_le ha hS_ge⟩).val <
            (emb ⟨b, lt_of_lt_of_le hb hS_ge⟩).val :=
          emb.strictMono (show (⟨a, _⟩ : Fin S_col.card) < ⟨b, _⟩ from hab)
        have hspec := hmono _ hxa _ hxb hlt_val
        simpa only [idx, ha, hb, ↓reduceDIte] using hspec
      have hne_C' : Nonempty C' := by
        have hone : 1 < N := by have := ramseyTriBound_ge_two c; omega
        exact ⟨⟨f (idx 0) (idx 1) (hidx_mono Nat.zero_lt_one hone),
          hne_col Nat.zero_lt_one hone⟩⟩
      let f' : ∀ a b : ℕ, a < b → C' := fun a b hab ↦
        if hb : b < N then ⟨f (idx a) (idx b) (hidx_mono hab hb), hne_col hab hb⟩
        else Classical.arbitrary C'
      obtain ⟨a, b, d, hab, hbd, hdN, _, _, _, heq1, heq2⟩ := ih hC'_card f'
      have hbN : b < N := lt_trans hbd hdN
      have h1 : f (idx a) (idx b) (hidx_mono hab hbN) = f (idx b) (idx d) (hidx_mono hbd hdN) := by
        have := congrArg Subtype.val heq1
        simpa only [f', hbN, hdN, ↓reduceDIte] using this
      have h2 : f (idx a) (idx b) (hidx_mono hab hbN) =
          f (idx a) (idx d) (hidx_mono (lt_trans hab hbd) hdN) := by
        have := congrArg Subtype.val heq2
        simpa only [f', hbN, hdN, ↓reduceDIte] using this
      have hdl : idx d < ramseyTriBound (c + 1) := by
        simp only [idx, hdN, ↓reduceDIte]
        change (emb ⟨d, lt_of_lt_of_le hdN hS_ge⟩).val + 1 < (c + 1) * N + 1
        have : (emb ⟨d, lt_of_lt_of_le hdN hS_ge⟩).val < (c + 1) * N :=
          (emb ⟨d, lt_of_lt_of_le hdN hS_ge⟩).isLt
        omega
      exact ⟨idx a, idx b, idx d, hidx_mono hab hbN, hidx_mono hbd hdN, hdl,
        hidx_mono hab hbN, hidx_mono hbd hdN, hidx_mono (lt_trans hab hbd) hdN, h1, h2⟩

/-- Product of `d + 1` consecutive elements `s(i) * s(i + 1) * ... * s(i + d)`. -/
def subprodLen {S : Type*} [Semigroup S] {n : ℕ} (s : Fin n → S) (i : ℕ) :
    (d : ℕ) → i + d < n → S
  | 0, h => s ⟨i, h⟩
  | d + 1, h => subprodLen s i d (by omega) * s ⟨i + d + 1, h⟩

/-- Product of a contiguous nonempty subsegment `s(i) * s(i+1) * ... * s(j)` for `i ≤ j`. -/
def subprod {S : Type*} [Semigroup S] {n : ℕ} (s : Fin n → S)
    (i j : ℕ) (hij : i ≤ j) (hjn : j < n) : S :=
  subprodLen s i (j - i) (by omega)

private theorem subprodLen_congr {S : Type*} [Semigroup S] {n : ℕ} (s : Fin n → S)
    {i d₁ d₂ : ℕ} (hd : d₁ = d₂) (h₁ : i + d₁ < n) (h₂ : i + d₂ < n) :
    subprodLen s i d₁ h₁ = subprodLen s i d₂ h₂ := by
  subst hd; rfl

theorem subprod_self {S : Type*} [Semigroup S] {n : ℕ} (s : Fin n → S)
    (i : ℕ) (hi : i < n) : subprod s i i le_rfl hi = s ⟨i, hi⟩ := by
  unfold subprod
  rw [subprodLen_congr s (Nat.sub_self i) (by omega) (by omega)]
  rfl

private theorem subprod_congr {S : Type*} [Semigroup S] {n : ℕ} (s : Fin n → S)
    {i₁ i₂ j₁ j₂ : ℕ} (hi : i₁ = i₂) (hj : j₁ = j₂)
    (h₁ : i₁ ≤ j₁) (h₂ : i₂ ≤ j₂) (hn₁ : j₁ < n) (hn₂ : j₂ < n) :
    subprod s i₁ j₁ h₁ hn₁ = subprod s i₂ j₂ h₂ hn₂ := by
  subst hi; subst hj; rfl

theorem subprod_succ {S : Type*} [Semigroup S] {n : ℕ} (s : Fin n → S)
    (i j : ℕ) (hij : i ≤ j) (hj1 : j + 1 < n) :
    subprod s i (j + 1) (Nat.le_succ_of_le hij) hj1 =
      subprod s i j hij (by omega) * s ⟨j + 1, hj1⟩ := by
  unfold subprod
  rw [subprodLen_congr s (show j + 1 - i = (j - i) + 1 by omega) (by omega) (by omega)]
  simp only [subprodLen]
  congr 1
  exact congrArg s (Fin.ext (by dsimp only; omega))

theorem subprod_mul_subprod {S : Type*} [Semigroup S] {n : ℕ} (s : Fin n → S)
    {i j k : ℕ} (hij : i ≤ j) (hjk : j < k) (hkn : k < n) :
    subprod s i j hij (by omega) * subprod s (j + 1) k (by omega) hkn =
      subprod s i k (by omega) hkn := by
  obtain ⟨d, hkd⟩ := Nat.exists_eq_add_of_le (show j + 1 ≤ k by omega)
  induction d generalizing k with
  | zero =>
    have hkj : k = j + 1 := by omega
    subst hkj
    rw [subprod_self, subprod_succ]
  | succ d ih =>
    have hkj : k = (j + 1 + d) + 1 := by omega
    subst hkj
    rw [subprod_succ s (j + 1) (j + 1 + d) (by omega) hkn,
      subprod_succ s i (j + 1 + d) (by omega) hkn, ← mul_assoc,
      ih (by omega) (by omega) rfl]

/-- **Lemma `l:folk`** (`main.tex:273-276`): For every finite semigroup `S`, there exists `n > 0`
such that every sequence `s_0, ..., s_{n-1}` in `S` admits `i ≤ j < n` whose contiguous product
`s_i * ... * s_j` is idempotent. -/
theorem exists_idempotent_subprod (S : Type u) [Semigroup S] [Finite S] :
    ∃ n : ℕ, 0 < n ∧ ∀ s : Fin n → S,
      ∃ (i j : ℕ) (hij : i ≤ j) (hjn : j < n), IsIdempotentElem (subprod s i j hij hjn) := by
  classical
  have : Fintype S := Fintype.ofFinite S
  by_cases hEmpty : IsEmpty S
  · exact ⟨1, Nat.zero_lt_one, fun s ↦ isEmptyElim (s ⟨0, Nat.zero_lt_one⟩)⟩
  · have hne : Nonempty S := not_isEmpty_iff.mp hEmpty
    set N := ramseyTriBound (Fintype.card S)
    have hN : 2 ≤ N := ramseyTriBound_ge_two (Fintype.card S)
    refine ⟨N - 1, by omega, fun s ↦ ?_⟩
    let f : ∀ i j : ℕ, i < j → S := fun i j hij ↦
      if hj : j < N then subprod s i (j - 1) (by omega) (by omega)
      else Classical.arbitrary S
    have hf_eq : ∀ (a b : ℕ) (hab : a < b) (hb : b < N),
        f a b hab = subprod s a (b - 1) (by omega) (by omega) := fun a b hab hb ↦ by
      simp [f, hb]
    obtain ⟨i, j, k, hij, hjk, hkN, hij', hjk', hik', heq1, heq2⟩ :=
      exists_monochromatic_triangle (c := Fintype.card S) rfl f
    have hjN : j < N := lt_trans hjk hkN
    have h1 : subprod s i (j - 1) (by omega) (by omega) =
        subprod s j (k - 1) (by omega) (by omega) := by
      rw [← hf_eq i j hij' hjN, ← hf_eq j k hjk' hkN, heq1]
    have h2 : subprod s i (j - 1) (by omega) (by omega) =
        subprod s i (k - 1) (by omega) (by omega) := by
      rw [← hf_eq i j hij' hjN, ← hf_eq i k hik' hkN, heq2]
    refine ⟨i, j - 1, by omega, by omega, ?_⟩
    rw [IsIdempotentElem]
    have h1' : subprod s i (j - 1) (by omega) (by omega) =
        subprod s ((j - 1) + 1) (k - 1) (by omega) (by omega) :=
      h1.trans (subprod_congr s (by omega) rfl _ _ _ _)
    calc
      subprod s i (j - 1) (by omega) (by omega) * subprod s i (j - 1) (by omega) (by omega)
          = subprod s i (j - 1) (by omega) (by omega) *
              subprod s ((j - 1) + 1) (k - 1) (by omega) (by omega) := by rw [← h1']
      _ = subprod s i (k - 1) (by omega) (by omega) :=
            subprod_mul_subprod s (by omega) (by omega) (by omega)
      _ = subprod s i (j - 1) (by omega) (by omega) := h2.symm

/-! ### Free Semigroup, Evaluation Homomorphism, and Words -/

/-- The evaluation homomorphism `eval_S : S^+ → S` sending each letter `s` to `s`. -/
@[expose] def evalHom (S : Type u) [Semigroup S] : FreeSemigroup S →ₙ* S :=
  FreeSemigroup.lift id

@[simp] theorem evalHom_of {S : Type u} [Semigroup S] (s : S) :
    evalHom S (FreeSemigroup.of s) = s := rfl

theorem evalHom_surjective (S : Type u) [Semigroup S] :
    Function.Surjective (evalHom S) :=
  fun s ↦ ⟨FreeSemigroup.of s, rfl⟩

/-- Convert a nonempty word in `FreeSemigroup A` to a `List A`. -/
@[expose] def toList {A : Type*} (w : FreeSemigroup A) : List A :=
  w.head :: w.tail

/-- Convert a nonempty `List A` to a `FreeSemigroup A`. -/
@[expose] def ofList {A : Type*} : (l : List A) → l ≠ [] → FreeSemigroup A
  | a :: l, _ => ⟨a, l⟩
  | [], h => absurd rfl h

@[simp] theorem toList_of {A : Type*} (a : A) : toList (FreeSemigroup.of a) = [a] := rfl

@[simp] theorem toList_mul {A : Type*} (u v : FreeSemigroup A) :
    toList (u * v) = toList u ++ toList v := rfl

@[simp] theorem toList_ne_nil {A : Type*} (u : FreeSemigroup A) : toList u ≠ [] :=
  List.cons_ne_nil _ _

@[simp] theorem length_toList {A : Type*} (u : FreeSemigroup A) :
    (toList u).length = u.length := rfl

@[simp] theorem toList_ofList {A : Type*} (l : List A) (hl : l ≠ []) :
    toList (ofList l hl) = l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a l => rfl

@[simp] theorem ofList_toList {A : Type*} (u : FreeSemigroup A) :
    ofList (toList u) (toList_ne_nil u) = u := by
  cases u; rfl

theorem toList_injective {A : Type*} : Function.Injective (@toList A) := by
  intro u v h
  rw [← ofList_toList u, ← ofList_toList v]
  congr 1

@[simp] theorem ofList_singleton {A : Type*} (a : A) :
    ofList [a] (List.cons_ne_nil a []) = FreeSemigroup.of a := rfl

theorem ofList_append {A : Type*} {l₁ l₂ : List A} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    ofList (l₁ ++ l₂) (List.append_ne_nil_of_left_ne_nil h₁ l₂) =
      ofList l₁ h₁ * ofList l₂ h₂ := by
  apply toList_injective
  simp

theorem ofList_cons_eq_mul {A : Type*} (a : A) {l : List A} (hl : l ≠ []) :
    ofList (a :: l) (List.cons_ne_nil a l) = FreeSemigroup.of a * ofList l hl := by
  apply toList_injective
  simp

theorem toList_map {A B : Type*} (f : A → B) (u : FreeSemigroup A) :
    toList (FreeSemigroup.map f u) = (toList u).map f := by
  induction u using FreeSemigroup.recOnMul with
  | ih1 a => simp
  | ih2 a y _ hy => simp [map_mul, hy]

theorem toList_powSucc {A : Type*} (u : FreeSemigroup A) (n : ℕ) :
    toList (powSucc u n) = List.flatten (List.replicate (n + 1) (toList u)) := by
  induction n with
  | zero => simp [powSucc]
  | succ n ih =>
    rw [powSucc_succ, toList_mul, ih, List.replicate_succ' (n := n + 1), List.flatten_append,
      List.flatten_singleton]

/-- First letter `f(w)` of a nonempty word `w ∈ A^+`. -/
@[expose] def firstLetter {A : Type*} (w : FreeSemigroup A) : A := w.head

/-- Last letter `ℓ(w)` of a nonempty word `w ∈ A^+`. -/
@[expose] def lastLetter {A : Type*} (w : FreeSemigroup A) : A :=
  (toList w).getLast (toList_ne_nil w)

@[simp] theorem firstLetter_of {A : Type*} (a : A) :
    firstLetter (FreeSemigroup.of a) = a := rfl

@[simp] theorem lastLetter_of {A : Type*} (a : A) :
    lastLetter (FreeSemigroup.of a) = a := rfl

@[simp] theorem firstLetter_mul {A : Type*} (u v : FreeSemigroup A) :
    firstLetter (u * v) = firstLetter u := rfl

@[simp] theorem lastLetter_mul {A : Type*} (u v : FreeSemigroup A) :
    lastLetter (u * v) = lastLetter v := by
  simp [lastLetter, List.getLast_append_of_ne_nil]

theorem lastLetter_eq_getLast {A : Type*} (w : FreeSemigroup A) :
    lastLetter w = (toList w).getLast (toList_ne_nil w) := rfl

/-! ### The Quasi-Order `≤_σ` on `A^*` (`main.tex:289-299`) -/

section LeSigma

variable {A : Type*} {S : Type*} [Semigroup S] [PartialOrder S]

/-- **Definition** (`main.tex:289-292`): The quasi-order `≤_σ` on `List A` (`A^*`) induced by a
semigroup homomorphism `σ : A^+ → S` into an ordered semigroup `S`.
We have `u ≤_σ v` iff writing `u = a_1 ... a_n`, there exist nonempty words `v_1, ..., v_n ∈ A^+`
such that `v = v_1 ... v_n` and `σ(a_i) ≤ σ(v_i)` for all `i`. -/
inductive leSigma (σ : FreeSemigroup A →ₙ* S) : List A → List A → Prop
  | nil : leSigma σ [] []
  | cons {a : A} {u : List A} {v₁ : FreeSemigroup A} {v₂ : List A}
      (hσ : σ (FreeSemigroup.of a) ≤ σ v₁) (hrest : leSigma σ u v₂) :
      leSigma σ (a :: u) (toList v₁ ++ v₂)

theorem leSigma_nil_left {σ : FreeSemigroup A →ₙ* S} {v : List A} :
    leSigma σ [] v ↔ v = [] := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .nil

theorem leSigma_nil_right {σ : FreeSemigroup A →ₙ* S} {u : List A} :
    leSigma σ u [] ↔ u = [] := by
  constructor
  · intro h
    cases h with
    | nil => rfl
  · rintro rfl; exact .nil

theorem leSigma_cons_left {σ : FreeSemigroup A →ₙ* S} {a : A} {u v : List A} :
    leSigma σ (a :: u) v ↔
      ∃ (v₁ : FreeSemigroup A) (v₂ : List A),
        v = toList v₁ ++ v₂ ∧ σ (FreeSemigroup.of a) ≤ σ v₁ ∧ leSigma σ u v₂ := by
  constructor
  · intro h
    cases h with
    | cons hσ hrest => exact ⟨_, _, rfl, hσ, hrest⟩
  · rintro ⟨v₁, v₂, rfl, hσ, hrest⟩
    exact .cons hσ hrest

theorem leSigma_singleton_left {σ : FreeSemigroup A →ₙ* S} {a : A} {v : List A} :
    leSigma σ [a] v ↔ ∃ v₁ : FreeSemigroup A, v = toList v₁ ∧ σ (FreeSemigroup.of a) ≤ σ v₁ := by
  rw [leSigma_cons_left]
  constructor
  · rintro ⟨v₁, v₂, rfl, hσ, hrest⟩
    rw [leSigma_nil_left] at hrest
    subst hrest
    exact ⟨v₁, by simp, hσ⟩
  · rintro ⟨v₁, rfl, hσ⟩
    exact ⟨v₁, [], by simp, hσ, .nil⟩

theorem leSigma_singleton_toList {σ : FreeSemigroup A →ₙ* S} {a : A} {v : FreeSemigroup A} :
    leSigma σ [a] (toList v) ↔ σ (FreeSemigroup.of a) ≤ σ v := by
  rw [leSigma_singleton_left]
  constructor
  · rintro ⟨v₁, hv, hσ⟩
    exact toList_injective hv ▸ hσ
  · intro hσ
    exact ⟨v, rfl, hσ⟩

/-- Equivalence of the inductive `leSigma` with the explicit list-of-factors formulation in
`main.tex:290-291`. -/
theorem leSigma_iff_exists_factors {σ : FreeSemigroup A →ₙ* S} {u v : List A} :
    leSigma σ u v ↔
      ∃ vs : List (FreeSemigroup A),
        vs.length = u.length ∧
        v = (vs.map toList).flatten ∧
        List.Forall₂ (fun a w ↦ σ (FreeSemigroup.of a) ≤ σ w) u vs := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨[], rfl, rfl, .nil⟩
    | @cons a u v₁ v₂ hσ _ ih =>
      obtain ⟨vs, hlen, hv, hfor⟩ := ih
      refine ⟨v₁ :: vs, by simp [hlen], by simp [hv], .cons hσ hfor⟩
  · rintro ⟨vs, -, rfl, hfor⟩
    induction hfor with
    | nil => exact .nil
    | cons hσ _ ih => exact .cons hσ ih

theorem leSigma_refl (σ : FreeSemigroup A →ₙ* S) (u : List A) : leSigma σ u u := by
  induction u with
  | nil => exact .nil
  | cons a u ih =>
    simpa [toList_of] using leSigma.cons (v₁ := FreeSemigroup.of a) le_rfl ih

theorem leSigma_append {σ : FreeSemigroup A →ₙ* S} {u₁ u₂ v₁ v₂ : List A}
    (h₁ : leSigma σ u₁ v₁) (h₂ : leSigma σ u₂ v₂) : leSigma σ (u₁ ++ u₂) (v₁ ++ v₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | @cons a u w₁ w₂ hσ _ ih =>
    rw [List.cons_append, List.append_assoc]
    exact .cons hσ ih

theorem leSigma_append_left_iff {σ : FreeSemigroup A →ₙ* S} {u₁ u₂ v : List A} :
    leSigma σ (u₁ ++ u₂) v ↔
      ∃ v₁ v₂ : List A, v = v₁ ++ v₂ ∧ leSigma σ u₁ v₁ ∧ leSigma σ u₂ v₂ := by
  constructor
  · intro h
    induction u₁ generalizing v with
    | nil => exact ⟨[], v, rfl, .nil, h⟩
    | cons a u₁ ih =>
      rw [List.cons_append, leSigma_cons_left] at h
      obtain ⟨w₁, w₂, rfl, hσ, hrest⟩ := h
      obtain ⟨v₁, v₂, rfl, h₁, h₂⟩ := ih hrest
      exact ⟨toList w₁ ++ v₁, v₂, (List.append_assoc _ _ _).symm, .cons hσ h₁, h₂⟩
  · rintro ⟨v₁, v₂, rfl, h₁, h₂⟩
    exact leSigma_append h₁ h₂

theorem leSigma_length_le {σ : FreeSemigroup A →ₙ* S} {u v : List A} (h : leSigma σ u v) :
    u.length ≤ v.length := by
  induction h with
  | nil => exact le_rfl
  | @cons a u v₁ v₂ _ _ ih =>
    simp only [List.length_cons, List.length_append, length_toList]
    have h1 : 1 ≤ v₁.length := Nat.succ_le_succ (Nat.zero_le _)
    omega

theorem leSigma_map_le [MulLeftMono S] [MulRightMono S]
    {σ : FreeSemigroup A →ₙ* S} {u v : FreeSemigroup A}
    (h : leSigma σ (toList u) (toList v)) : σ u ≤ σ v := by
  induction u using FreeSemigroup.recOnMul generalizing v with
  | ih1 a =>
    rwa [toList_of, leSigma_singleton_toList] at h
  | ih2 a u _ ih =>
    rw [toList_mul, toList_of, List.singleton_append, leSigma_cons_left] at h
    obtain ⟨v₁, v₂, hv, hσ, hrest⟩ := h
    have hv₂_ne : v₂ ≠ [] := by
      intro hnil
      subst hnil
      rw [leSigma_nil_right] at hrest
      exact toList_ne_nil u hrest
    let v₂' : FreeSemigroup A := ofList v₂ hv₂_ne
    have hv_eq : v = v₁ * v₂' := by
      apply toList_injective
      simp [hv, v₂']
    rw [hv_eq, map_mul, map_mul]
    have hrest' : leSigma σ (toList u) (toList v₂') := by simpa [v₂'] using hrest
    exact mul_le_mul' hσ (ih hrest')

theorem leSigma_trans [MulLeftMono S] [MulRightMono S] {σ : FreeSemigroup A →ₙ* S}
    {u v w : List A} (h₁ : leSigma σ u v) (h₂ : leSigma σ v w) : leSigma σ u w := by
  induction h₁ generalizing w with
  | nil => exact h₂
  | @cons a u v₁ v₂ hσ _ ih =>
    rw [leSigma_append_left_iff] at h₂
    obtain ⟨w₁, w₂, rfl, hw₁, hw₂⟩ := h₂
    have hw₁_ne : w₁ ≠ [] := by
      intro hnil
      subst hnil
      rw [leSigma_nil_right] at hw₁
      exact toList_ne_nil v₁ hw₁
    let w₁' : FreeSemigroup A := ofList w₁ hw₁_ne
    have hw₁_eq : w₁ = toList w₁' := (toList_ofList w₁ hw₁_ne).symm
    have hσ' : σ v₁ ≤ σ w₁' := leSigma_map_le (hw₁_eq ▸ hw₁)
    rw [hw₁_eq]
    exact .cons (le_trans hσ hσ') (ih hw₂)

/-- `leSigma σ` is a preorder on `List A`. -/
theorem leSigma_isPreorder [MulLeftMono S] [MulRightMono S] (σ : FreeSemigroup A →ₙ* S) :
    IsPreorder (List A) (leSigma σ) where
  refl := leSigma_refl σ
  trans _ _ _ := leSigma_trans

theorem leSigma_eq_length_iff {σ : FreeSemigroup A →ₙ* S} {u v : List A}
    (hlen : u.length = v.length) :
    leSigma σ u v ↔
      List.Forall₂ (fun a b ↦ σ (FreeSemigroup.of a) ≤ σ (FreeSemigroup.of b)) u v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp [leSigma_nil_left]
    | cons _ _ => simp at hlen
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      constructor
      · intro h
        rw [leSigma_cons_left] at h
        obtain ⟨v₁, v₂, hv, hσ, hrest⟩ := h
        have hlen_rest : u.length ≤ v₂.length := leSigma_length_le hrest
        have hv1_len : v₁.length = 1 := by
          have hvlen := congrArg List.length hv
          simp only [List.length_cons, List.length_append, length_toList] at hvlen
          have h1 : 1 ≤ v₁.length := Nat.succ_le_succ (Nat.zero_le _)
          omega
        cases v₁ with
        | mk hd tl =>
          simp only [FreeSemigroup.length, Nat.add_eq_right] at hv1_len
          have htl : tl = [] := List.eq_nil_of_length_eq_zero hv1_len
          subst htl
          simp only [toList, List.cons_append, List.nil_append, List.cons.injEq] at hv
          obtain ⟨rfl, rfl⟩ := hv
          exact .cons hσ ((ih hlen).mp hrest)
      · intro h
        cases h with
        | cons hab hrest =>
          simpa [toList_of] using leSigma.cons (v₁ := FreeSemigroup.of b) hab ((ih hlen).mpr hrest)

/-- Pullback of `leSigma` along a letter-to-letter homomorphism `FreeSemigroup.map f`. -/
theorem leSigma_comp_map_iff {B : Type*} (σ : FreeSemigroup A →ₙ* S) (f : B → A)
    {u v : List B} :
    leSigma (σ.comp (FreeSemigroup.map f)) u v ↔ leSigma σ (u.map f) (v.map f) := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | @cons b u v₁ v₂ hσ _ ih =>
      rw [List.map_cons, List.map_append, ← toList_map]
      exact .cons (by simpa using hσ) ih
  · intro h
    induction u generalizing v with
    | nil =>
      rw [List.map_nil, leSigma_nil_left, List.map_eq_nil_iff] at h
      subst h
      exact .nil
    | cons b u ih =>
      rw [List.map_cons, leSigma_cons_left] at h
      obtain ⟨w₁, w₂, hmap, hσ, hrest⟩ := h
      set k := (toList w₁).length
      have hk_pos : 0 < k := by
        change 0 < w₁.tail.length + 1
        exact Nat.succ_pos _
      have hk_le : k ≤ v.length := by
        have := congrArg List.length hmap
        simp only [List.length_map, List.length_append] at this
        omega
      let v₁l := v.take k
      let v₂ := v.drop k
      have hv_split : v = v₁l ++ v₂ := (List.take_append_drop k v).symm
      have hv₁l_ne : v₁l ≠ [] := by
        intro hnil
        have : v₁l.length = 0 := by simp [hnil]
        simp only [v₁l, List.length_take, Nat.min_eq_left hk_le] at this
        omega
      let v₁ : FreeSemigroup B := ofList v₁l hv₁l_ne
      have hlen1 : (v₁l.map f).length = (toList w₁).length := by
        simp only [List.length_map, v₁l, List.length_take, Nat.min_eq_left hk_le, k]
      have hmap_split : v₁l.map f ++ v₂.map f = toList w₁ ++ w₂ := by
        rw [← List.map_append, ← hv_split, hmap]
      have ⟨h1, h2⟩ := List.append_inj hmap_split hlen1
      have hw₁_eq : FreeSemigroup.map f v₁ = w₁ := by
        apply toList_injective
        rw [toList_map, toList_ofList, h1]
      rw [hv_split, ← toList_ofList v₁l hv₁l_ne]
      refine .cons ?_ (ih (h2 ▸ hrest))
      change σ (FreeSemigroup.map f (FreeSemigroup.of b)) ≤ σ (FreeSemigroup.map f v₁)
      rw [FreeSemigroup.map_of, hw₁_eq]
      exact hσ

end LeSigma

/-! ### Infinite Words, Unavoidability, and Congeniality (`main.tex:281-342`) -/

section Unavoidability

variable {A : Type*}

/-- A finite word `u : List A` is a factor of an infinite word `v : Cslib.ωSequence A` if it
occurs at some contiguous interval `[m, m + u.length)`. -/
def IsFactorOfOmega (u : List A) (v : Cslib.ωSequence A) : Prop :=
  ∃ m : ℕ, v.extract m (m + u.length) = u

theorem isFactorOfOmega_iff (u : List A) (v : Cslib.ωSequence A) :
    IsFactorOfOmega u v ↔ ∃ m : ℕ, v.extract m (m + u.length) = u := by rfl

theorem isFactorOfOmega_iff_exists_drop (u : List A) (v : Cslib.ωSequence A) :
    IsFactorOfOmega u v ↔ ∃ m : ℕ, (v.drop m).take u.length = u := by
  simp [IsFactorOfOmega, Cslib.ωSequence.extract_eq_drop_take]

/-- A language `L ⊆ A^*` is unavoidable over `A` if every infinite word over `A` contains a
factor in `L`. -/
def IsUnavoidable (L : Set (List A)) : Prop :=
  ∀ v : Cslib.ωSequence A, ∃ u ∈ L, IsFactorOfOmega u v

theorem isUnavoidable_iff (L : Set (List A)) :
    IsUnavoidable L ↔ ∀ v : Cslib.ωSequence A, ∃ u ∈ L, IsFactorOfOmega u v := by rfl

theorem isUnavoidable_mono {L₁ L₂ : Set (List A)} (hsub : L₁ ⊆ L₂) (h₁ : IsUnavoidable L₁) :
    IsUnavoidable L₂ := by
  intro v
  obtain ⟨u, hu, hfac⟩ := h₁ v
  exact ⟨u, hsub hu, hfac⟩

/-- The periodic infinite word `u^∞` generated by a nonempty finite word `u : FreeSemigroup A`. -/
@[expose] def periodicOmega (u : FreeSemigroup A) : Cslib.ωSequence A :=
  ⟨fun n ↦ (toList u)[n % u.length]'(Nat.mod_lt n (Nat.succ_pos _))⟩

theorem periodicOmega_apply (u : FreeSemigroup A) (n : ℕ) :
    periodicOmega u n = (toList u)[n % u.length]'(Nat.mod_lt n (Nat.succ_pos _)) := rfl

theorem periodicOmega_add_length (u : FreeSemigroup A) (n : ℕ) :
    periodicOmega u (n + u.length) = periodicOmega u n := by
  simp only [periodicOmega_apply]
  congr 1
  exact Nat.add_mod_right n u.length

theorem periodicOmega_add_mul_length (u : FreeSemigroup A) (n k : ℕ) :
    periodicOmega u (n + k * u.length) = periodicOmega u n := by
  simp only [periodicOmega_apply]
  congr 1
  exact Nat.add_mul_mod_self_right n k u.length

theorem take_length_periodicOmega (u : FreeSemigroup A) :
    (periodicOmega u).take u.length = toList u := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    have hi : i < u.length := by simpa using hi₁
    have hget := Cslib.ωSequence.getElem?_take (s := periodicOmega u) hi
    rw [List.getElem?_eq_getElem hi₁, Option.some.injEq] at hget
    rw [hget, periodicOmega_apply]
    simp [Nat.mod_eq_of_lt hi]

/-- The two-sided language `L_σ = {a w a | a ∈ A, w ∈ A^*, a ≤_σ a w a}` from
Proposition `p:bucher` (`main.tex:313`). -/
def twoSidedLang {S : Type*} [Semigroup S] [PartialOrder S] (σ : FreeSemigroup A →ₙ* S) :
    Set (List A) :=
  { u : List A | ∃ (a : A) (w : List A), u = a :: w ++ [a] ∧ leSigma σ [a] (a :: w ++ [a]) }

/-- The one-sided language `{a w | a ∈ A, w ∈ A^+, a ≤_σ a w}` (repaired condition (3) of
Proposition `p:bucher`, matching `main.tex:573`). -/
def oneSidedLang {S : Type*} [Semigroup S] [PartialOrder S] (σ : FreeSemigroup A →ₙ* S) :
    Set (List A) :=
  { u : List A | ∃ (a : A) (w : FreeSemigroup A),
      u = a :: toList w ∧ leSigma σ [a] (a :: toList w) }

/-- The literal condition (3) language `{a w | a ∈ A, w ∈ A^*, a ≤_σ a w}` from `main.tex:314`
(which permits `w = ε`, recorded here to exhibit the formalization note counterexample). -/
def oneSidedLangWithEmpty {S : Type*} [Semigroup S] [PartialOrder S] (σ : FreeSemigroup A →ₙ* S) :
    Set (List A) :=
  { u : List A | ∃ (a : A) (w : List A), u = a :: w ∧ leSigma σ [a] (a :: w) }

theorem twoSidedLang_subset_oneSidedLang {S : Type*} [Semigroup S] [PartialOrder S]
    (σ : FreeSemigroup A →ₙ* S) : twoSidedLang σ ⊆ oneSidedLang σ := by
  rintro u ⟨a, w, rfl, hle⟩
  refine ⟨a, ofList (w ++ [a]) (List.append_ne_nil_of_right_ne_nil w (List.cons_ne_nil a [])),
    by simp, by simpa using hle⟩

theorem mem_twoSidedLang_iff {S : Type*} [Semigroup S] [PartialOrder S]
    {σ : FreeSemigroup A →ₙ* S} {u : List A} :
    u ∈ twoSidedLang σ ↔
      ∃ (w : FreeSemigroup A), 2 ≤ w.length ∧ u = toList w ∧
        firstLetter w = lastLetter w ∧ σ (FreeSemigroup.of (firstLetter w)) ≤ σ w := by
  constructor
  · rintro ⟨a, mid, rfl, hle⟩
    let w : FreeSemigroup A := ⟨a, mid ++ [a]⟩
    refine ⟨w, by simp [w, FreeSemigroup.length], rfl, ?_, ?_⟩
    · simp [firstLetter, lastLetter, toList, w]
    · exact (leSigma_singleton_toList (v := w)).mp hle
  · rintro ⟨w, hlen, rfl, hfl, hσ⟩
    cases w with
    | mk a tl =>
      have htl_ne : tl ≠ [] := by
        intro hnil
        subst hnil
        simp [FreeSemigroup.length] at hlen
      let mid := tl.dropLast
      have htl_eq : tl = mid ++ [tl.getLast htl_ne] := (List.dropLast_append_getLast htl_ne).symm
      have hlast : tl.getLast htl_ne = a := by
        have h1 : lastLetter ⟨a, tl⟩ = tl.getLast htl_ne := by
          simp [lastLetter, toList, List.getLast_cons htl_ne]
        exact h1.symm.trans hfl.symm
      have htl_eq' : tl = mid ++ [a] := hlast ▸ htl_eq
      refine ⟨a, mid, ?_, ?_⟩
      · simp [toList, htl_eq']
      · have hle := (leSigma_singleton_toList (σ := σ) (a := a) (v := ⟨a, tl⟩)).mpr hσ
        simpa [toList, htl_eq'] using hle

theorem mem_oneSidedLang_iff {S : Type*} [Semigroup S] [PartialOrder S]
    {σ : FreeSemigroup A →ₙ* S} {u : List A} :
    u ∈ oneSidedLang σ ↔
      ∃ (w : FreeSemigroup A), 2 ≤ w.length ∧ u = toList w ∧
        σ (FreeSemigroup.of (firstLetter w)) ≤ σ w := by
  constructor
  · rintro ⟨a, v, rfl, hle⟩
    let w : FreeSemigroup A := FreeSemigroup.of a * v
    refine ⟨w, ?_, by simp [w], ?_⟩
    · simp only [w, FreeSemigroup.length_mul, FreeSemigroup.length_of]
      have : 1 ≤ v.length := Nat.succ_le_succ (Nat.zero_le _)
      omega
    · exact (leSigma_singleton_toList (v := w)).mp (by simpa [w] using hle)
  · rintro ⟨w, hlen, rfl, hσ⟩
    cases w with
    | mk a tl =>
      have htl_ne : tl ≠ [] := by
        intro hnil
        subst hnil
        simp [FreeSemigroup.length] at hlen
      refine ⟨a, ofList tl htl_ne, ?_, ?_⟩
      · rw [toList_ofList]; rfl
      · rw [toList_ofList]
        exact (leSigma_singleton_toList (σ := σ) (a := a) (v := ⟨a, tl⟩)).mpr hσ

/-- Every nonempty word `u` has a single-letter prefix in `oneSidedLangWithEmpty σ`, so
`oneSidedLangWithEmpty σ` is always unavoidable over any alphabet `A`. -/
theorem isUnavoidable_oneSidedLangWithEmpty {S : Type*} [Semigroup S] [PartialOrder S]
    (σ : FreeSemigroup A →ₙ* S) : IsUnavoidable (oneSidedLangWithEmpty σ) := by
  intro v
  refine ⟨[v 0], ⟨v 0, [], rfl, leSigma_refl σ [v 0]⟩, 0, ?_⟩
  simp [Cslib.ωSequence.extract_eq_drop_take]

end Unavoidability

/-! ### Congenial Semigroups and Lemmas `l:vetsi-abeceda` & `l:evaluace` -/

/-- An ordered semigroup `S` is *congenial* (`S ∈ 𝒞`, `main.tex:318`) if for every finite alphabet
`A` (in the same universe as `S`) and every semigroup homomorphism `σ : A^+ → S`, the induced
quasi-order `≤_σ` is a well quasi-order on `A^*`. (By `IsCongenial.wellQuasiOrdered_leSigma`,
this implies WQO for alphabets in any universe.) -/
def IsCongenial (S : Type u) [Semigroup S] [PartialOrder S] : Prop :=
  ∀ (A : Type u) [Finite A] (σ : FreeSemigroup A →ₙ* S), WellQuasiOrdered (leSigma σ)

theorem isCongenial_iff (S : Type u) [Semigroup S] [PartialOrder S] :
    IsCongenial S ↔
      ∀ (A : Type u) [Finite A] (σ : FreeSemigroup A →ₙ* S), WellQuasiOrdered (leSigma σ) := by
  rfl

/-- **Lemma `l:vetsi-abeceda`** (`main.tex:327-334`, Appendix `main.tex:787-808`):
If `σ : A^+ → S` induces a WQO `≤_σ`, and `α : B^+ → A^+` is a letter-to-letter homomorphism
(`α = FreeSemigroup.map f`), then `φ = σ ∘ α` induces a WQO `≤_φ`. -/
theorem wellQuasiOrdered_leSigma_comp_map {A : Type*} {B : Type*} {S : Type*}
    [Semigroup S] [PartialOrder S]
    (σ : FreeSemigroup A →ₙ* S) (f : B → A)
    (hσ : WellQuasiOrdered (leSigma σ)) :
    WellQuasiOrdered (leSigma (σ.comp (FreeSemigroup.map f))) := by
  intro seq
  obtain ⟨k, l, hkl, hle⟩ := hσ (fun i ↦ (seq i).map f)
  exact ⟨k, l, hkl, (leSigma_comp_map_iff σ f).mpr hle⟩

/-- Pullback of WQO from `evalHom S` to any homomorphism `φ : B^+ → S` from any universe `v`. -/
theorem wellQuasiOrdered_leSigma_of_eval {B : Type v} {S : Type u}
    [Semigroup S] [PartialOrder S]
    (φ : FreeSemigroup B →ₙ* S)
    (heval : WellQuasiOrdered (leSigma (evalHom S))) :
    WellQuasiOrdered (leSigma φ) := by
  have hcomp : φ = (evalHom S).comp (FreeSemigroup.map (fun b ↦ φ (FreeSemigroup.of b))) := by
    ext b
    simp
  rw [hcomp]
  exact wellQuasiOrdered_leSigma_comp_map (evalHom S) (fun b ↦ φ (FreeSemigroup.of b)) heval

/-- **Lemma `l:evaluace`** (`main.tex:338-342`, Appendix `main.tex:811-826`):
A finite ordered semigroup `S` is congenial if and only if `≤_{eval_S}` is a WQO on `S^*`. -/
theorem isCongenial_iff_eval (S : Type u) [Semigroup S] [PartialOrder S] [Finite S] :
    IsCongenial S ↔ WellQuasiOrdered (leSigma (evalHom S)) := by
  constructor
  · intro h
    exact h S (evalHom S)
  · intro heval A _ σ
    exact wellQuasiOrdered_leSigma_of_eval σ heval

/-- Universe-polymorphic characterization of congeniality: if `S` is a finite congenial ordered
semigroup, then `≤_φ` is a WQO for every homomorphism `φ : B^+ → S` from any alphabet `B` in
any universe `v`. -/
theorem IsCongenial.wellQuasiOrdered_leSigma {S : Type u} [Semigroup S] [PartialOrder S] [Finite S]
    (hS : IsCongenial S) {B : Type v} (φ : FreeSemigroup B →ₙ* S) :
    WellQuasiOrdered (leSigma φ) :=
  wellQuasiOrdered_leSigma_of_eval φ ((isCongenial_iff_eval S).mp hS)

end Papers.arxiv_2203_06535
