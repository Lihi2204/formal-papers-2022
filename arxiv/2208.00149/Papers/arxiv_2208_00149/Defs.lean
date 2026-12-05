module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahul Hameed K, Albin Mathew, Germina K A,
   Thomas Zaslavsky, "Vector Valued Switching in Signed Graphs", arXiv:2208.00149,
   https://arxiv.org/abs/2208.00149. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SignedGraph.Simple
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Core Definitions for Vector Valued Switching in Signed Graphs

This module defines the fundamental notions from Shahul Hameed K, Albin Mathew, Germina K A, and
Thomas Zaslavsky, *Vector Valued Switching in Signed Graphs* (`arXiv:2208.00149`), built directly
on the canonical carrier `SimpleGraph.SignedGraph V` from
`PaperLib.Combinatorics.SignedGraph.Simple`.

## Main declarations

* **Ternary vectors and inner products**: `IsOmegaCoord`, `IsOmegaVec`, `dotProd`, `toEuclidean`,
  `inner_toEuclidean`, `signUnit`.
* **Walk signs, balance, and antibalance**: `walkSign`, `IsBalanced`, `IsAntibalanced`, `IsAllPos`.
* **Vector valued switching (`k`-switching)**: `IsKSwitching`, `switchByVec`, `IsKPositive`,
  `IsStrongKPositive`, `HasKPositive`, `HasStrongKPositive`.
* **Balancing and strong balancing dimensions**: `bdim`, `pureSbdim`, `sbdim`.
* **Signed subgraphs**: `SignedEmb`.
-/

public section

namespace Papers.arxiv_2208_00149

open SimpleGraph
open SimpleGraph.SignedGraph

/-! ### 1. Ternary Alphabet `Ω = {-1, 0, 1}`, Inner Products, and Signs -/

/-- Membership in the ternary alphabet `Ω = {-1, 0, 1} ⊂ ℤ ⊂ ℝ`. -/
def IsOmegaCoord (x : ℤ) : Prop := x = -1 ∨ x = 0 ∨ x = 1

theorem isOmegaCoord_def (x : ℤ) : IsOmegaCoord x ↔ x = -1 ∨ x = 0 ∨ x = 1 := by rfl

instance instDecidablePredIsOmegaCoord : DecidablePred IsOmegaCoord :=
  fun x ↦ decidable_of_iff (x = -1 ∨ x = 0 ∨ x = 1) (isOmegaCoord_def x).symm

/-- A vector `v : Fin k → ℤ` lies in `Ω^k` iff every coordinate lies in `{-1, 0, 1}`. -/
def IsOmegaVec {k : ℕ} (v : Fin k → ℤ) : Prop := ∀ i, IsOmegaCoord (v i)

theorem isOmegaVec_def {k : ℕ} (v : Fin k → ℤ) :
    IsOmegaVec v ↔ ∀ i, IsOmegaCoord (v i) := by rfl

instance instDecidablePredIsOmegaVec {k : ℕ} : DecidablePred (@IsOmegaVec k) :=
  fun v ↦ decidable_of_iff (∀ i, IsOmegaCoord (v i)) (isOmegaVec_def v).symm

theorem isOmegaCoord_neg_one : IsOmegaCoord (-1) := (isOmegaCoord_def _).mpr (Or.inl rfl)

@[simp]
theorem isOmegaCoord_zero : IsOmegaCoord 0 := (isOmegaCoord_def _).mpr (Or.inr (Or.inl rfl))

@[simp]
theorem isOmegaCoord_one : IsOmegaCoord 1 := (isOmegaCoord_def _).mpr (Or.inr (Or.inr rfl))

@[simp]
theorem isOmegaCoord_neg_iff {x : ℤ} : IsOmegaCoord (-x) ↔ IsOmegaCoord x := by
  simp only [isOmegaCoord_def]
  omega

theorem isOmegaCoord_mul {x y : ℤ} (hx : IsOmegaCoord x) (hy : IsOmegaCoord y) :
    IsOmegaCoord (x * y) := by
  rw [isOmegaCoord_def] at hx hy ⊢
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> decide

theorem isOmegaCoord_units_coe (u : ℤˣ) : IsOmegaCoord (u : ℤ) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

@[simp]
theorem isOmegaVec_zero (k : ℕ) : IsOmegaVec (0 : Fin k → ℤ) :=
  (isOmegaVec_def _).mpr fun _ ↦ isOmegaCoord_zero

@[simp]
theorem isOmegaVec_neg_iff {k : ℕ} {v : Fin k → ℤ} : IsOmegaVec (-v) ↔ IsOmegaVec v := by
  simp only [isOmegaVec_def, Pi.neg_apply, isOmegaCoord_neg_iff]

/-- The standard inner product on `ℤ^k`, agreeing with the Euclidean inner product on `ℝ^k`. -/
def dotProd {k : ℕ} (u v : Fin k → ℤ) : ℤ := ∑ i : Fin k, u i * v i

theorem dotProd_def {k : ℕ} (u v : Fin k → ℤ) :
    dotProd u v = ∑ i : Fin k, u i * v i := by rfl

theorem dotProd_comm {k : ℕ} (u v : Fin k → ℤ) : dotProd u v = dotProd v u := by
  simp only [dotProd_def, mul_comm]

@[simp]
theorem dotProd_zero_left {k : ℕ} (v : Fin k → ℤ) : dotProd 0 v = 0 := by
  simp [dotProd_def]

@[simp]
theorem dotProd_zero_right {k : ℕ} (u : Fin k → ℤ) : dotProd u 0 = 0 := by
  simp [dotProd_def]

@[simp]
theorem dotProd_neg_left {k : ℕ} (u v : Fin k → ℤ) : dotProd (-u) v = -dotProd u v := by
  simp [dotProd_def, Finset.sum_neg_distrib]

@[simp]
theorem dotProd_neg_right {k : ℕ} (u v : Fin k → ℤ) : dotProd u (-v) = -dotProd u v := by
  simp [dotProd_def, Finset.sum_neg_distrib]

theorem dotProd_smul_left {k : ℕ} (c : ℤ) (u v : Fin k → ℤ) :
    dotProd (fun i ↦ c * u i) v = c * dotProd u v := by
  simp [dotProd_def, Finset.mul_sum, mul_assoc]

theorem dotProd_smul_right {k : ℕ} (c : ℤ) (u v : Fin k → ℤ) :
    dotProd u (fun i ↦ c * v i) = c * dotProd u v := by
  rw [dotProd_comm, dotProd_smul_left, dotProd_comm]

theorem dotProd_self_nonneg {k : ℕ} (u : Fin k → ℤ) : 0 ≤ dotProd u u := by
  rw [dotProd_def]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)

theorem dotProd_self_eq_zero_iff {k : ℕ} (u : Fin k → ℤ) : dotProd u u = 0 ↔ u = 0 := by
  constructor
  · intro h
    rw [dotProd_def] at h
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (u i)).mp h
    funext i
    exact mul_self_eq_zero.mp (h0 i (Finset.mem_univ i))
  · rintro rfl
    exact dotProd_zero_left 0

theorem dotProd_self_pos_iff {k : ℕ} (u : Fin k → ℤ) : 0 < dotProd u u ↔ u ≠ 0 := by
  constructor
  · intro h hu
    subst hu
    simp at h
  · intro h
    have hne : dotProd u u ≠ 0 := mt (dotProd_self_eq_zero_iff u).mp h
    have hge := dotProd_self_nonneg u
    omega

/-- Canonical embedding of `ℤ^k` into `EuclideanSpace ℝ (Fin k)`. -/
noncomputable def toEuclidean {k : ℕ} (v : Fin k → ℤ) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun i ↦ (v i : ℝ))

theorem toEuclidean_def {k : ℕ} (v : Fin k → ℤ) :
    toEuclidean v = WithLp.toLp 2 (fun i ↦ (v i : ℝ)) := by rfl

@[simp]
theorem toEuclidean_apply {k : ℕ} (v : Fin k → ℤ) (i : Fin k) :
    toEuclidean v i = (v i : ℝ) := by rfl

theorem toEuclidean_injective {k : ℕ} : Function.Injective (@toEuclidean k) := by
  intro u v h
  funext i
  have hi : (u i : ℝ) = (v i : ℝ) := congrArg (fun w ↦ w i) h
  exact Int.cast_injective hi

@[simp]
theorem toEuclidean_zero (k : ℕ) : toEuclidean (0 : Fin k → ℤ) = 0 := by
  ext i
  simp [toEuclidean_apply]

@[simp]
theorem toEuclidean_neg {k : ℕ} (v : Fin k → ℤ) : toEuclidean (-v) = -toEuclidean v := by
  ext i
  simp [toEuclidean_apply]

/-- The Euclidean inner product on `ℝ^k` restricts to `dotProd` on `ℤ^k`. -/
@[simp]
theorem inner_toEuclidean {k : ℕ} (u v : Fin k → ℤ) :
    @inner ℝ _ _ (toEuclidean u) (toEuclidean v) = (dotProd u v : ℝ) := by
  rw [PiLp.inner_apply, dotProd_def]
  simp only [RCLike.inner_apply, conj_trivial, toEuclidean_apply, Int.cast_sum, Int.cast_mul,
    mul_comm]

/-- The squared Euclidean norm of `toEuclidean v` equals `dotProd v v`. -/
theorem norm_sq_toEuclidean {k : ℕ} (v : Fin k → ℤ) :
    ‖toEuclidean v‖ ^ 2 = (dotProd v v : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq, dotProd_def]
  simp [sq]

/-- Sign of a nonzero integer as a unit in `ℤˣ`. -/
def signUnit (z : ℤ) : ℤˣ := if 0 < z then 1 else -1

theorem signUnit_def (z : ℤ) : signUnit z = if 0 < z then 1 else -1 := by rfl

@[simp]
theorem signUnit_pos {z : ℤ} (hz : 0 < z) : signUnit z = 1 := by
  simp [signUnit_def, hz]

@[simp]
theorem signUnit_neg_of_neg {z : ℤ} (hz : z < 0) : signUnit z = -1 := by
  have h : ¬ 0 < z := not_lt.mpr (le_of_lt hz)
  simp [signUnit_def, h]

theorem signUnit_coe_mul_pos {z : ℤ} (hz : z ≠ 0) : 0 < (signUnit z : ℤ) * z := by
  rcases lt_or_gt_of_ne hz with h | h
  · rw [signUnit_neg_of_neg h]; simp; omega
  · rw [signUnit_pos h]; simp; omega

theorem signUnit_neg {z : ℤ} (hz : z ≠ 0) : signUnit (-z) = -signUnit z := by
  rcases lt_or_gt_of_ne hz with h | h
  · rw [signUnit_neg_of_neg h, signUnit_pos (by omega)]; rfl
  · rw [signUnit_pos h, signUnit_neg_of_neg (by omega)]

theorem signUnit_mul {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    signUnit (a * b) = signUnit a * signUnit b := by
  rcases lt_or_gt_of_ne ha with ha' | ha' <;> rcases lt_or_gt_of_ne hb with hb' | hb'
  · have hab : 0 < a * b := mul_pos_of_neg_of_neg ha' hb'
    rw [signUnit_neg_of_neg ha', signUnit_neg_of_neg hb', signUnit_pos hab]
    simp
  · have hab : a * b < 0 := mul_neg_of_neg_of_pos ha' hb'
    rw [signUnit_neg_of_neg ha', signUnit_pos hb', signUnit_neg_of_neg hab]
    simp
  · have hab : a * b < 0 := mul_neg_of_pos_of_neg ha' hb'
    rw [signUnit_pos ha', signUnit_neg_of_neg hb', signUnit_neg_of_neg hab]
    simp
  · have hab : 0 < a * b := mul_pos ha' hb'
    rw [signUnit_pos ha', signUnit_pos hb', signUnit_pos hab]
    simp

theorem signUnit_units_coe (u : ℤˣ) : signUnit (u : ℤ) = u := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact signUnit_pos (by decide)
  · exact signUnit_neg_of_neg (by decide)

theorem units_mul_signUnit_eq_one_iff {s : ℤˣ} {z : ℤ} :
    (z ≠ 0 ∧ s * signUnit z = 1) ↔ 0 < (s : ℤ) * z := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · constructor
    · rintro ⟨hz, hs⟩
      rw [one_mul] at hs
      rcases lt_or_gt_of_ne hz with h | h
      · rw [signUnit_neg_of_neg h] at hs; exact absurd hs (by decide)
      · simpa using h
    · intro h
      have hz : 0 < z := by simpa using h
      exact ⟨ne_of_gt hz, by simp [signUnit_pos hz]⟩
  · constructor
    · rintro ⟨hz, hs⟩
      rcases lt_or_gt_of_ne hz with h | h
      · simp; omega
      · rw [signUnit_pos h] at hs; exact absurd hs (by decide)
    · intro h
      have hz : z < 0 := by simp at h; omega
      exact ⟨ne_of_lt hz, by simp [signUnit_neg_of_neg hz]⟩

/-! ### 2. Walk Signs, Balance, Antibalance, and All-Positive Signed Graphs -/

section WalkAndBalance

variable {V : Type*}

/-- The sign of a walk in a signed simple graph `S`, defined as the product of edge signs along
its steps. -/
def walkSign (S : SignedGraph V) : {u v : V} → S.ground.Walk u v → ℤˣ
  | _, _, .nil => 1
  | _, _, .cons h p => S.edgeSign h * walkSign S p

@[simp]
theorem walkSign_nil (S : SignedGraph V) (u : V) :
    walkSign S (Walk.nil : S.ground.Walk u u) = 1 := by rfl

@[simp]
theorem walkSign_cons (S : SignedGraph V) {u v w : V} (h : S.ground.Adj u v)
    (p : S.ground.Walk v w) :
    walkSign S (Walk.cons h p) = S.edgeSign h * walkSign S p := by rfl

@[simp]
theorem walkSign_append (S : SignedGraph V) {u v w : V} (p : S.ground.Walk u v)
    (q : S.ground.Walk v w) :
    walkSign S (p.append q) = walkSign S p * walkSign S q := by
  induction p with
  | nil => simp
  | cons h p ih => simp [Walk.cons_append, ih, mul_assoc]

@[simp]
theorem walkSign_reverse (S : SignedGraph V) {u v : V} (p : S.ground.Walk u v) :
    walkSign S p.reverse = walkSign S p := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [Walk.reverse_cons, walkSign_append, ih]
    simp [S.edgeSign_symm h, mul_comm]

theorem walkSign_switchBy (S : SignedGraph V) (η : V → ℤˣ) {u v : V}
    (p : S.ground.Walk u v) :
    walkSign (S.switchBy η) p = η u * walkSign S p * η v := by
  induction p with
  | @nil a =>
    change 1 = η a * 1 * η a
    rw [mul_one, Int.units_mul_self]
  | @cons a b c h p ih =>
    change (S.switchBy η).edgeSign h * walkSign (S.switchBy η) p = _
    rw [ih, S.edgeSign_switchBy η h, walkSign_cons]
    have hmul : η b * η b = 1 := Int.units_mul_self (η b)
    calc
      η a * S.edgeSign h * η b * (η b * walkSign S p * η c)
          = η a * S.edgeSign h * (η b * η b) * walkSign S p * η c := by ac_rfl
      _ = η a * (S.edgeSign h * walkSign S p) * η c := by rw [hmul, mul_one]; ac_rfl

theorem walkSign_switchBy_closed (S : SignedGraph V) (η : V → ℤˣ) {u : V}
    (p : S.ground.Walk u u) :
    walkSign (S.switchBy η) p = walkSign S p := by
  rw [walkSign_switchBy]
  calc
    η u * walkSign S p * η u = (η u * η u) * walkSign S p := by ac_rfl
    _ = walkSign S p := by rw [Int.units_mul_self, one_mul]

theorem walkSign_toAllPos (G : SimpleGraph V) {u v : V} (p : G.Walk u v) :
    walkSign G.toAllPos p = 1 := by
  induction p with
  | nil => change 1 = 1; rfl
  | cons h p ih =>
    change G.toAllPos.edgeSign h * walkSign G.toAllPos p = 1
    rw [ih, mul_one]
    exact edgeSign_toAllPos G h

theorem walkSign_neg (S : SignedGraph V) {u v : V} (p : S.ground.Walk u v) :
    walkSign (-S) p = (-1 : ℤˣ) ^ p.length * walkSign S p := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [walkSign_cons, walkSign_cons, ih, S.edgeSign_neg h, Walk.length_cons, pow_succ]
    have hneg : -S.edgeSign h = (-1 : ℤˣ) * S.edgeSign h := by simp
    rw [hneg]
    ac_rfl

/-- A signed graph is balanced iff every cycle has positive sign (`+1`). -/
def IsBalanced (S : SignedGraph V) : Prop :=
  ∀ ⦃v : V⦄ (c : S.ground.Walk v v), c.IsCycle → walkSign S c = 1

theorem isBalanced_def (S : SignedGraph V) :
    IsBalanced S ↔ ∀ ⦃v : V⦄ (c : S.ground.Walk v v), c.IsCycle → walkSign S c = 1 := by rfl

/-- A signed graph `S` is antibalanced iff `-S` is balanced. -/
def IsAntibalanced (S : SignedGraph V) : Prop := IsBalanced (-S)

theorem isAntibalanced_def (S : SignedGraph V) : IsAntibalanced S ↔ IsBalanced (-S) := by rfl

/-- A signed graph is all-positive iff every edge has sign `+1`. -/
def IsAllPos (S : SignedGraph V) : Prop := S = S.ground.toAllPos

theorem isAllPos_def (S : SignedGraph V) : IsAllPos S ↔ S = S.ground.toAllPos := by rfl

@[simp]
theorem isAllPos_iff (S : SignedGraph V) :
    IsAllPos S ↔ ∀ ⦃u v : V⦄ (h : S.ground.Adj u v), S.edgeSign h = 1 := by
  rw [isAllPos_def, ext_edgeSign_iff]
  simp

theorem isAllPos_toAllPos (G : SimpleGraph V) : IsAllPos G.toAllPos := by
  rw [isAllPos_def]; rfl

end WalkAndBalance

/-! ### 3. Vector Valued Switching (`k`-Switching) and Balancing Dimensions -/

section VectorSwitching

variable {V : Type*}

/-- A `k`-switching function on `S` is a map `ζ : V → Ω^k` such that `⟨ζ u, ζ v⟩ ≠ 0` for every
edge `uv` of `S`. -/
def IsKSwitching (S : SignedGraph V) (k : ℕ) (ζ : V → Fin k → ℤ) : Prop :=
  (∀ v, IsOmegaVec (ζ v)) ∧ ∀ ⦃u v : V⦄, S.ground.Adj u v → dotProd (ζ u) (ζ v) ≠ 0

theorem isKSwitching_def (S : SignedGraph V) (k : ℕ) (ζ : V → Fin k → ℤ) :
    IsKSwitching S k ζ ↔
      (∀ v, IsOmegaVec (ζ v)) ∧ ∀ ⦃u v : V⦄, S.ground.Adj u v → dotProd (ζ u) (ζ v) ≠ 0 := by
  rfl

/-- The switched signed graph `Σ^ζ` with edge sign `σ^ζ(uv) = σ(uv) * sgn(⟨ζ u, ζ v⟩)`. -/
@[expose]
def switchByVec (S : SignedGraph V) {k : ℕ} (ζ : V → Fin k → ℤ) : SignedGraph V where
  ground := S.ground
  sign e := S.sign e *
    Sym2.lift ⟨fun u v ↦ signUnit (dotProd (ζ u) (ζ v)),
      fun u v ↦ congrArg signUnit (dotProd_comm (ζ u) (ζ v))⟩ e.1

theorem switchByVec_def (S : SignedGraph V) {k : ℕ} (ζ : V → Fin k → ℤ) :
    switchByVec S ζ =
      ⟨S.ground, fun e ↦ S.sign e *
        Sym2.lift ⟨fun u v ↦ signUnit (dotProd (ζ u) (ζ v)),
          fun u v ↦ congrArg signUnit (dotProd_comm (ζ u) (ζ v))⟩ e.1⟩ := by rfl

@[simp]
theorem ground_switchByVec (S : SignedGraph V) {k : ℕ} (ζ : V → Fin k → ℤ) :
    (switchByVec S ζ).ground = S.ground := rfl

@[simp]
theorem edgeSign_switchByVec (S : SignedGraph V) {k : ℕ} (ζ : V → Fin k → ℤ)
    {u v : V} (h : S.ground.Adj u v) :
    (switchByVec S ζ).edgeSign h = S.edgeSign h * signUnit (dotProd (ζ u) (ζ v)) := rfl

/-- A `k`-positive (positive `k`-switching) function for `S` is a `k`-switching function that
switches `S` to an all-positive signed graph. -/
def IsKPositive (S : SignedGraph V) (k : ℕ) (ζ : V → Fin k → ℤ) : Prop :=
  IsKSwitching S k ζ ∧ IsAllPos (switchByVec S ζ)

theorem isKPositive_def (S : SignedGraph V) (k : ℕ) (ζ : V → Fin k → ℤ) :
    IsKPositive S k ζ ↔ IsKSwitching S k ζ ∧ IsAllPos (switchByVec S ζ) := by rfl

@[simp]
theorem isKPositive_iff (S : SignedGraph V) (k : ℕ) (ζ : V → Fin k → ℤ) :
    IsKPositive S k ζ ↔
      (∀ v, IsOmegaVec (ζ v)) ∧
        ∀ ⦃u v : V⦄ (h : S.ground.Adj u v), 0 < (S.edgeSign h : ℤ) * dotProd (ζ u) (ζ v) := by
  rw [isKPositive_def, isKSwitching_def, isAllPos_iff]
  constructor
  · rintro ⟨⟨hΩ, hne⟩, hall⟩
    refine ⟨hΩ, fun u v h ↦ ?_⟩
    exact units_mul_signUnit_eq_one_iff.mp ⟨hne h, hall h⟩
  · rintro ⟨hΩ, hpos⟩
    refine ⟨⟨hΩ, fun u v h ↦ (units_mul_signUnit_eq_one_iff.mpr (hpos h)).1⟩,
      fun u v h ↦ (units_mul_signUnit_eq_one_iff.mpr (hpos h)).2⟩

/-- A strongly `k`-positive function is an injective `k`-positive switching function. -/
def IsStrongKPositive (S : SignedGraph V) (k : ℕ) (ζ : V → Fin k → ℤ) : Prop :=
  IsKPositive S k ζ ∧ Function.Injective ζ

theorem isStrongKPositive_def (S : SignedGraph V) (k : ℕ) (ζ : V → Fin k → ℤ) :
    IsStrongKPositive S k ζ ↔ IsKPositive S k ζ ∧ Function.Injective ζ := by rfl

/-- `S` admits a `k`-positive switching function. -/
def HasKPositive (S : SignedGraph V) (k : ℕ) : Prop :=
  ∃ ζ : V → Fin k → ℤ, IsKPositive S k ζ

theorem hasKPositive_def (S : SignedGraph V) (k : ℕ) :
    HasKPositive S k ↔ ∃ ζ : V → Fin k → ℤ, IsKPositive S k ζ := by rfl

/-- `S` admits an injective `k`-positive switching function. -/
def HasStrongKPositive (S : SignedGraph V) (k : ℕ) : Prop :=
  ∃ ζ : V → Fin k → ℤ, IsStrongKPositive S k ζ

theorem hasStrongKPositive_def (S : SignedGraph V) (k : ℕ) :
    HasStrongKPositive S k ↔ ∃ ζ : V → Fin k → ℤ, IsStrongKPositive S k ζ := by rfl

theorem HasStrongKPositive.hasKPositive {S : SignedGraph V} {k : ℕ}
    (h : HasStrongKPositive S k) : HasKPositive S k :=
  let ⟨ζ, hζ, _⟩ := h
  ⟨ζ, hζ⟩

/-- The balancing dimension `bdim(Σ)`: the least integer `k ≥ 1` such that `Σ` admits a
`k`-positive switching function. -/
noncomputable def bdim (S : SignedGraph V) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ HasKPositive S k}

theorem bdim_def (S : SignedGraph V) :
    bdim S = sInf {k : ℕ | 1 ≤ k ∧ HasKPositive S k} := by rfl

/-- The pure injective switching dimension without the all-positive override: the least `k ≥ 1`
such that `Σ` admits an injective `k`-positive switching function. -/
noncomputable def pureSbdim (S : SignedGraph V) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ HasStrongKPositive S k}

theorem pureSbdim_def (S : SignedGraph V) :
    pureSbdim S = sInf {k : ℕ | 1 ≤ k ∧ HasStrongKPositive S k} := by rfl

/-- The strong balancing dimension `sbdim(Σ)`: equal to `1` if `Σ` is all-positive, and otherwise
the least `k ≥ 1` admitting an injective `k`-positive switching function. -/
noncomputable def sbdim (S : SignedGraph V) : ℕ :=
  by classical exact if IsAllPos S then 1 else pureSbdim S

theorem sbdim_def (S : SignedGraph V) :
    sbdim S = by classical exact if IsAllPos S then 1 else pureSbdim S := by rfl

theorem sbdim_of_isAllPos {S : SignedGraph V} (h : IsAllPos S) : sbdim S = 1 := by
  simp only [sbdim_def, h, ↓reduceIte]

theorem sbdim_of_not_isAllPos {S : SignedGraph V} (h : ¬ IsAllPos S) :
    sbdim S = pureSbdim S := by
  simp only [sbdim_def, h, ↓reduceIte]

end VectorSwitching

/-! ### 4. Signed Subgraph Embeddings -/

/-- A signed subgraph embedding of `S'` into `S`: an injective map on vertices that preserves
adjacency and edge signs. -/
structure SignedEmb {V' V : Type*} (S' : SignedGraph V') (S : SignedGraph V) where
  /-- The underlying injective vertex map. -/
  toEmbedding : V' ↪ V
  /-- Adjacency in `S'` is preserved in `S`. -/
  map_adj' : ∀ ⦃u v : V'⦄, S'.ground.Adj u v → S.ground.Adj (toEmbedding u) (toEmbedding v)
  /-- Edge signs agree along the embedding. -/
  map_edgeSign' : ∀ ⦃u v : V'⦄ (h : S'.ground.Adj u v),
    S.edgeSign (map_adj' h) = S'.edgeSign h

instance instFunLikeSignedEmb {V' V : Type*} {S' : SignedGraph V'} {S : SignedGraph V} :
    FunLike (SignedEmb S' S) V' V where
  coe f := f.toEmbedding
  coe_injective f g h := by
    cases f; cases g
    congr
    exact DFunLike.coe_injective h

theorem SignedEmb.injective {V' V : Type*} {S' : SignedGraph V'} {S : SignedGraph V}
    (f : SignedEmb S' S) : Function.Injective f := f.toEmbedding.injective

theorem SignedEmb.map_adj {V' V : Type*} {S' : SignedGraph V'} {S : SignedGraph V}
    (f : SignedEmb S' S) {u v : V'} (h : S'.ground.Adj u v) :
    S.ground.Adj (f u) (f v) := f.map_adj' h

theorem SignedEmb.map_edgeSign {V' V : Type*} {S' : SignedGraph V'} {S : SignedGraph V}
    (f : SignedEmb S' S) {u v : V'} (h : S'.ground.Adj u v) :
    S.edgeSign (f.map_adj h) = S'.edgeSign h := f.map_edgeSign' h

/-- Every signed isomorphism gives a signed subgraph embedding. -/
def SignedEmb.ofSignedIso {V' V : Type*} {S' : SignedGraph V'} {S : SignedGraph V}
    (φ : SignedIso S' S) : SignedEmb S' S where
  toEmbedding := φ.toIso.toEquiv.toEmbedding
  map_adj' _ _ h := φ.toIso.map_rel_iff.mpr h
  map_edgeSign' _ _ h := φ.map_edgeSign h

/-- A spanning signed subgraph (`S'.ground ≤ S.ground` with matching edge signs) embeds into `S`. -/
def SignedEmb.ofLe {V : Type*} {S' S : SignedGraph V} (hle : S'.ground ≤ S.ground)
    (hsign : ∀ ⦃u v : V⦄ (h : S'.ground.Adj u v), S.edgeSign (hle h) = S'.edgeSign h) :
    SignedEmb S' S where
  toEmbedding := Function.Embedding.refl V
  map_adj' _ _ h := hle h
  map_edgeSign' _ _ h := hsign h

/-- An induced signed subgraph `S.induce s` embeds canonically into `S`. -/
def SignedEmb.ofInduce {V : Type*} (S : SignedGraph V) (s : Set V) :
    SignedEmb (S.induce s) S where
  toEmbedding := Function.Embedding.subtype (· ∈ s)
  map_adj' _ _ h := h
  map_edgeSign' _ _ _ := rfl

end Papers.arxiv_2208_00149

end
