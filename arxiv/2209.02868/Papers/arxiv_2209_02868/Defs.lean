module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fumio Hazama, "Construction of smooth rhythms
through a monotone invariant measure", arXiv:2209.02868 (v1), https://arxiv.org/abs/2209.02868v1.
Original paper copyright (c) 2022 Fumio Hazama, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Rat.Floor

import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Shared Definitions for Smooth Rhythms and Monotone Invariant Measures

Shared carrier types, modular arithmetic operations, and dynamical-system predicates for
`arXiv:2209.02868v1` ("Construction of smooth rhythms through a monotone invariant measure" by
Fumio Hazama).
-/

@[expose] public section

namespace Papers.arxiv_2209_02868

section ModularOperations

/-- Least nonnegative remainder map $R_m : \mathbb{Z} \to \mathrm{Fin}\; m$. -/
def modRem (m : ℕ) [NeZero m] (z : ℤ) : Fin m :=
  ⟨(z % (m : ℤ)).toNat,
    (Int.toNat_lt (Int.emod_nonneg z (Nat.cast_ne_zero.mpr (NeZero.ne m)))).mpr
      (Int.emod_lt_of_pos z (Nat.cast_pos.mpr (NeZero.pos m)))⟩

lemma modRem_def (m : ℕ) [NeZero m] (z : ℤ) :
    modRem m z = ⟨(z % (m : ℤ)).toNat,
      (Int.toNat_lt (Int.emod_nonneg z (Nat.cast_ne_zero.mpr (NeZero.ne m)))).mpr
        (Int.emod_lt_of_pos z (Nat.cast_pos.mpr (NeZero.pos m)))⟩ := rfl

@[grind =]
lemma val_modRem (m : ℕ) [NeZero m] (z : ℤ) : (modRem m z).val = (z % (m : ℤ)).toNat := rfl

@[simp, grind =]
lemma coe_modRem (m : ℕ) [NeZero m] (z : ℤ) : ((modRem m z).val : ℤ) = z % (m : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg z (Nat.cast_ne_zero.mpr (NeZero.ne m)))

/-- Integer shift $a +_m z$ on `Fin m`, sending $a \in \mathrm{Fin}\; m$ and $z \in \mathbb{Z}$ to
$((a + z) \bmod m) \in \mathrm{Fin}\; m$. -/
def addInt {m : ℕ} (a : Fin m) (z : ℤ) : Fin m :=
  ⟨(((a.val : ℤ) + z) % (m : ℤ)).toNat,
    (Int.toNat_lt (Int.emod_nonneg ((a.val : ℤ) + z) (Nat.cast_ne_zero.mpr a.pos.ne'))).mpr
      (Int.emod_lt_of_pos ((a.val : ℤ) + z) (Nat.cast_pos.mpr a.pos))⟩

lemma addInt_def {m : ℕ} (a : Fin m) (z : ℤ) :
    addInt a z = ⟨(((a.val : ℤ) + z) % (m : ℤ)).toNat,
      (Int.toNat_lt (Int.emod_nonneg ((a.val : ℤ) + z) (Nat.cast_ne_zero.mpr a.pos.ne'))).mpr
        (Int.emod_lt_of_pos ((a.val : ℤ) + z) (Nat.cast_pos.mpr a.pos))⟩ := rfl

@[simp, grind =]
lemma val_addInt_coe {m : ℕ} (a : Fin m) (z : ℤ) :
    ((addInt a z).val : ℤ) = ((a.val : ℤ) + z) % (m : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg ((a.val : ℤ) + z) (Nat.cast_ne_zero.mpr a.pos.ne'))

@[simp, grind =]
lemma addInt_zero {m : ℕ} (a : Fin m) : addInt a 0 = a := by
  apply Fin.ext
  rw [← Nat.cast_inj (R := ℤ), val_addInt_coe, add_zero]
  exact Int.emod_eq_of_lt (Nat.cast_nonneg a.val) (Nat.cast_lt.mpr a.isLt)

/-- Associativity of sequential integer shifts on `Fin m`. -/
lemma addInt_add {m : ℕ} (a : Fin m) (z₁ z₂ : ℤ) :
    addInt (addInt a z₁) z₂ = addInt a (z₁ + z₂) := by
  apply Fin.ext
  rw [← Nat.cast_inj (R := ℤ), val_addInt_coe, val_addInt_coe, val_addInt_coe,
    Int.emod_add_emod, add_assoc]

@[simp, grind =]
lemma addInt_coe {m : ℕ} (a b : Fin m) : addInt a (b.val : ℤ) = a + b := by
  apply Fin.ext
  rw [← Nat.cast_inj (R := ℤ), val_addInt_coe, Fin.val_add]
  push_cast; rfl

/-- Permutation of `Fin m` given by shifting by $z \in \mathbb{Z}$. -/
def addIntEquiv {m : ℕ} (z : ℤ) : Equiv.Perm (Fin m) where
  toFun a := addInt a z
  invFun a := addInt a (-z)
  left_inv a := by dsimp; rw [addInt_add, add_neg_cancel, addInt_zero]
  right_inv a := by dsimp; rw [addInt_add, neg_add_cancel, addInt_zero]

@[simp, grind =]
lemma addIntEquiv_apply {m : ℕ} (z : ℤ) (a : Fin m) : addIntEquiv z a = addInt a z := rfl

@[simp, grind =]
lemma addIntEquiv_symm_apply {m : ℕ} (z : ℤ) (a : Fin m) :
    (addIntEquiv z).symm a = addInt a (-z) := rfl

/-- Right shift by any fixed integer $z \in \mathbb{Z}$ is a bijection on `Fin m`. -/
lemma addInt_right_bijective {m : ℕ} (z : ℤ) :
    Function.Bijective (fun a : Fin m ↦ addInt a z) := (addIntEquiv z).bijective

/-- Cyclic closed interval $[a, b]_m = \{x \in \mathrm{Fin}\; m \mid (x -_m a) \le (b -_m a)\}$. -/
def cyclicIcc {m : ℕ} (a b : Fin m) : Finset (Fin m) :=
  Finset.univ.filter (fun x ↦ (x - a).val ≤ (b - a).val)

lemma cyclicIcc_def {m : ℕ} (a b : Fin m) :
    cyclicIcc a b = Finset.univ.filter (fun x ↦ (x - a).val ≤ (b - a).val) := rfl

@[simp, grind =]
lemma mem_cyclicIcc {m : ℕ} {a b x : Fin m} :
    x ∈ cyclicIcc a b ↔ (x - a).val ≤ (b - a).val := by simp [cyclicIcc_def]

end ModularOperations

section RhythmCarriers

/-- A rhythm of length $N$ with $n$ onsets ($\mathbf{R}_N^n$). -/
@[ext]
structure Rhythm (N n : ℕ) where
  /-- The $n$-tuple of beat onset positions in $\mathrm{Fin}\; N$. -/
  onset : Fin n → Fin N
  /-- Distinctness of all $n$ onset positions. -/
  injective : Function.Injective onset
  /-- Cyclic winding condition $\sum_{k=0}^{n-1} (a_k -_N a_{k-_n 1}) = N$. -/
  sum_sub_eq : (∑ k : Fin n, ((onset k - onset (addInt k (-1))).val : ℤ)) = (N : ℤ)

/-- The space $m\mathbf{R}_N^n = \mathrm{Fin}\; n \times \mathbf{R}_N^n$ of marked rhythms. -/
abbrev MarkedRhythm (N n : ℕ) : Type := Fin n × Rhythm N n

/-- The marked entry $a_k \in \mathrm{Fin}\; N$ of a marked rhythm $(k, \boldsymbol{a})$. -/
def MarkedRhythm.markedEntry {N n : ℕ} (A : MarkedRhythm N n) : Fin N := A.2.onset A.1

lemma MarkedRhythm.markedEntry_def {N n : ℕ} (A : MarkedRhythm N n) :
    MarkedRhythm.markedEntry A = A.2.onset A.1 := rfl

@[simp, grind =]
lemma MarkedRhythm.markedEntry_mk {N n : ℕ} (k : Fin n) (a : Rhythm N n) :
    MarkedRhythm.markedEntry (k, a) = a.onset k := rfl

/-- The rhythm difference space $\mathbf{D}_N^n$: $n$-tuples of nonzero residues in
$\mathrm{Fin}\; N$ whose integer values sum to $N$. -/
@[ext]
structure RhythmDiff (N n : ℕ) where
  /-- The $n$-tuple of inter-onset durations in $\mathrm{Fin}\; N$. -/
  entry : Fin n → Fin N
  /-- Every entry is nonzero in $\mathrm{Fin}\; N$. -/
  entry_pos : ∀ k : Fin n, 0 < (entry k).val
  /-- The integer values of all $n$ entries sum to $N$. -/
  sum_entry_eq : (∑ k : Fin n, ((entry k).val : ℤ)) = (N : ℤ)

/-- The space $m\mathbf{D}_N^n = \mathrm{Fin}\; n \times \mathbf{D}_N^n$ of marked differences. -/
abbrev MarkedDiff (N n : ℕ) : Type := Fin n × RhythmDiff N n

/-- Marker inclusion $\iota_k : \mathbf{R}_N^n \to m\mathbf{R}_N^n$. -/
def markInclusion {N n : ℕ} (k : Fin n) (a : Rhythm N n) : MarkedRhythm N n := (k, a)

lemma markInclusion_def {N n : ℕ} (k : Fin n) (a : Rhythm N n) :
    markInclusion k a = (k, a) := rfl

@[simp, grind =]
lemma markInclusion_fst {N n : ℕ} (k : Fin n) (a : Rhythm N n) : (markInclusion k a).1 = k := rfl

@[simp, grind =]
lemma markInclusion_snd {N n : ℕ} (k : Fin n) (a : Rhythm N n) : (markInclusion k a).2 = a := rfl

/-- Discrete average $rav_N(a, b) = a +_N \lfloor (b -_N a) / 2 \rfloor$. -/
def discreteAvg {N : ℕ} (a b : Fin N) : Fin N := addInt a ⌊((b - a).val : ℚ) / 2⌋

lemma discreteAvg_def {N : ℕ} (a b : Fin N) :
    discreteAvg a b = addInt a ⌊((b - a).val : ℚ) / 2⌋ := rfl

end RhythmCarriers

section DynamicalSystemPredicates

/-- A permutation $\varphi : X \simeq X$ is an automorphism of $(X, F)$ if $F \circ \varphi =
\varphi \circ F$. -/
def IsAutomorphism {X : Type*} (F : X → X) (φ : Equiv.Perm X) : Prop :=
  Function.Commute F φ

lemma isAutomorphism_def {X : Type*} (F : X → X) (φ : Equiv.Perm X) :
    IsAutomorphism F φ = Function.Commute F φ := rfl

@[simp, grind =]
lemma isAutomorphism_iff {X : Type*} (F : X → X) (φ : Equiv.Perm X) :
    IsAutomorphism F φ ↔ ∀ x : X, F (φ x) = φ (F x) := Iff.rfl

/-- A real-valued function $\mu : X \to \mathbb{R}$ is an invariant measure with respect to
$\varphi : X \simeq X$ if $\mu(\varphi(x)) = \mu(x)$ for all $x \in X$. -/
def IsInvariantMeasure {X : Type*} (φ : Equiv.Perm X) (μ : X → ℝ) : Prop :=
  ∀ x : X, μ (φ x) = μ x

lemma isInvariantMeasure_def {X : Type*} (φ : Equiv.Perm X) (μ : X → ℝ) :
    IsInvariantMeasure φ μ = ∀ x : X, μ (φ x) = μ x := rfl

@[simp, grind =]
lemma isInvariantMeasure_iff {X : Type*} (φ : Equiv.Perm X) (μ : X → ℝ) :
    IsInvariantMeasure φ μ ↔ ∀ x : X, μ (φ x) = μ x := Iff.rfl

/-- A real-valued function $\mu : X \to \mathbb{R}$ is a monotone measure for $F : X \to X$ if
$\mu(x) \le \mu(F(x))$ for all $x \in X$. -/
def IsMonotoneMeasure {X : Type*} (F : X → X) (μ : X → ℝ) : Prop :=
  ∀ x : X, μ x ≤ μ (F x)

lemma isMonotoneMeasure_def {X : Type*} (F : X → X) (μ : X → ℝ) :
    IsMonotoneMeasure F μ = ∀ x : X, μ x ≤ μ (F x) := rfl

@[simp, grind =]
lemma isMonotoneMeasure_iff {X : Type*} (F : X → X) (μ : X → ℝ) :
    IsMonotoneMeasure F μ ↔ ∀ x : X, μ x ≤ μ (F x) := Iff.rfl

/-- A point $x \in X$ is $(\mu, F)$-invariant if $\mu(F(x)) = \mu(x)$. -/
def IsMeasureInvariantPt {X : Type*} (μ : X → ℝ) (F : X → X) (x : X) : Prop :=
  μ (F x) = μ x

lemma isMeasureInvariantPt_def {X : Type*} (μ : X → ℝ) (F : X → X) (x : X) :
    IsMeasureInvariantPt μ F x = (μ (F x) = μ x) := rfl

@[simp, grind =]
lemma isMeasureInvariantPt_iff {X : Type*} (μ : X → ℝ) (F : X → X) (x : X) :
    IsMeasureInvariantPt μ F x ↔ μ (F x) = μ x := Iff.rfl

/-- A point $x \in X$ is $\mu$-stable under $F$ if it is $(\mu, F^{[\ell]})$-invariant for all
$\ell > 0$. -/
def IsMeasureStablePt {X : Type*} (μ : X → ℝ) (F : X → X) (x : X) : Prop :=
  ∀ ℓ : ℕ, 0 < ℓ → IsMeasureInvariantPt μ (F^[ℓ]) x

lemma isMeasureStablePt_def {X : Type*} (μ : X → ℝ) (F : X → X) (x : X) :
    IsMeasureStablePt μ F x = ∀ ℓ : ℕ, 0 < ℓ → IsMeasureInvariantPt μ (F^[ℓ]) x := rfl

@[simp, grind =]
lemma isMeasureStablePt_iff {X : Type*} (μ : X → ℝ) (F : X → X) (x : X) :
    IsMeasureStablePt μ F x ↔ ∀ ℓ : ℕ, 0 < ℓ → μ (F^[ℓ] x) = μ x := Iff.rfl

/-- The set $St(\mu)$ of all $\mu$-stable points of $(X, F)$. -/
def stablePts {X : Type*} (μ : X → ℝ) (F : X → X) : Set X :=
  {x | IsMeasureStablePt μ F x}

lemma stablePts_def {X : Type*} (μ : X → ℝ) (F : X → X) :
    stablePts μ F = {x | IsMeasureStablePt μ F x} := rfl

@[simp, grind =]
lemma mem_stablePts_iff {X : Type*} (μ : X → ℝ) (F : X → X) (x : X) :
    x ∈ stablePts μ F ↔ IsMeasureStablePt μ F x := Iff.rfl

end DynamicalSystemPredicates

end Papers.arxiv_2209_02868
