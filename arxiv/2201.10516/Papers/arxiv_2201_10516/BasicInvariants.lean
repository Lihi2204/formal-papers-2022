module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Araújo, Choiwah Chow, Mikoláš Janota,
   "Boosting Isomorphic Model Filtering with Invariants", arXiv:2201.10516,
   https://arxiv.org/abs/2201.10516. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10516.Preliminaries

import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases

/-!
# Basic Invariants (U1–U4, B1–B10, R1–R4, T1) and Proposition 2

Formalization of Section 3 (`sec:basic:invariants`) of Araújo, Chow, and Janota,
*Boosting Isomorphic Model Filtering with Invariants* (`arXiv:2201.10516`).

## Main definitions

- Unary invariants (`subsec:unary_invariants`): `invU1`, `invU2`, `invU3`, `invU4`,
  `u3Preimage`, and `unaryBasicVector`.
- Binary operation invariants (`subsec:binary_invariants`): `leftPow`, `invB1`–`invB10`,
  and `binaryBasicVector`.
- Binary relation invariants (`subsec:binary_relations_invariants`): `invR1`–`invR4`,
  and `relationBasicVector`.
- Ternary operation invariant (`subsec:ternary_operation_invariants`): `invT1`,
  and `ternaryBasicVector`.

## Main results

- `Papers.arxiv_2201_10516.u3Preimage_image_eq` and `Papers.arxiv_2201_10516.prop_u3`:
  Proposition 2 (`prop:u3`, `main.tex:250-289`), proving $f(K^A_x) = K^B_{f(x)}$ and equality
  of sorted **U3** invariant vectors across isomorphic finite structures.
- Pointwise and sorted-vector isomorphism invariance for all 19 basic invariants (**U1–U4**,
  **B1–B10**, **R1–R4**, **T1**).
- `Papers.arxiv_2201_10516.group_card_idempotents_eq_one` and
  `Papers.arxiv_2201_10516.finite_semigroup_exists_idempotent`: the two Section 3 algebraic
  background facts (`main.tex:226-228`).
-/

public section

namespace Papers.arxiv_2201_10516

universe u v

open FirstOrder FirstOrder.Language

section HomHelpers

variable {L : Language.{u, v}} {A B : Type*} [L.Structure A] [L.Structure B]

/-- Action of a structure isomorphism on a unary operation. -/
theorem map_fun₁ (f : A ≃[L] B) (g : L.Functions 1) (x : A) :
    f (Structure.funMap g ![x]) = Structure.funMap g ![f x] := by
  have hcomp : f ∘ ![x] = ![f x] := by
    ext i
    fin_cases i
    rfl
  rw [← hcomp]
  exact HomClass.map_fun f g ![x]

/-- Action of a structure isomorphism on a binary operation. -/
theorem map_fun₂ (f : A ≃[L] B) (b : L.Functions 2) (x y : A) :
    f (Structure.funMap b ![x, y]) = Structure.funMap b ![f x, f y] := by
  have hcomp : f ∘ ![x, y] = ![f x, f y] := by
    ext i
    fin_cases i <;> rfl
  rw [← hcomp]
  exact HomClass.map_fun f b ![x, y]

/-- Action of a structure isomorphism on a ternary operation. -/
theorem map_fun₃ (f : A ≃[L] B) (t : L.Functions 3) (x y z : A) :
    f (Structure.funMap t ![x, y, z]) = Structure.funMap t ![f x, f y, f z] := by
  have hcomp : f ∘ ![x, y, z] = ![f x, f y, f z] := by
    ext i
    fin_cases i <;> rfl
  rw [← hcomp]
  exact HomClass.map_fun f t ![x, y, z]

/-- Action of a structure isomorphism on a binary relation. -/
theorem map_rel₂ (f : A ≃[L] B) (r : L.Relations 2) (x y : A) :
    Structure.RelMap r ![f x, f y] ↔ Structure.RelMap r ![x, y] := by
  have hcomp : f ∘ ![x, y] = ![f x, f y] := by
    ext i
    fin_cases i <;> rfl
  rw [← hcomp]
  exact StrongHomClass.map_rel f r ![x, y]

private theorem natCard_subtype_iso (f : A ≃[L] B)
    {p : A → Prop} {q : B → Prop} (h : ∀ a : A, p a ↔ q (f a)) :
    Nat.card {b : B // q b} = Nat.card {a : A // p a} :=
  (Nat.card_congr (Equiv.subtypeEquiv f.toEquiv fun a ↦ h a)).symm

private theorem natCard_range_iso (f : A ≃[L] B)
    {hA : A → A} {hB : B → B} (h : ∀ a : A, hB (f a) = f (hA a)) :
    Nat.card (Set.range hB) = Nat.card (Set.range hA) := by
  have hset : Set.range hB = f.toEquiv '' Set.range hA := by
    ext b
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨hA (f.symm y), ⟨f.symm y, rfl⟩, ?_⟩
      change f (hA (f.symm y)) = hB y
      rw [← h (f.symm y), f.apply_symm_apply]
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨f a, h a⟩
  rw [hset, Nat.card_image_equiv]

end HomHelpers

section UnaryInvariants

variable {L : Language.{u, v}} {M A B : Type*} [L.Structure M] [L.Structure A] [L.Structure B]

/-- Invariant **U1** (`unary:inv:1`, `main.tex:238`): `1` if `g(x) = x`, `0` otherwise
(fixed point). -/
noncomputable def invU1 (g : L.Functions 1) (x : M) : ℕ :=
  indicator (Structure.funMap g ![x] = x)

/-- Invariant **U2** (`unary:inv:2`, `main.tex:239`): `1` if `g(x) ≠ x` and `g(g(x)) = x`,
`0` otherwise (transposition). -/
noncomputable def invU2 (g : L.Functions 1) (x : M) : ℕ :=
  indicator (Structure.funMap g ![x] ≠ x ∧ Structure.funMap g ![Structure.funMap g ![x] ] = x)

/-- Preimage set $K^C_x = \{y \in C \mid g^C(y) = x\}$ from the proof of Proposition 2
(`main.tex:258`). -/
def u3Preimage (g : L.Functions 1) (x : M) : Set M :=
  {y : M | Structure.funMap g ![y] = x}

/-- Invariant **U3** (`unary:inv:3`, `main.tex:240`): the number of `y ∈ M` such that
`g(y) = x` (size of the inverse image). -/
noncomputable def invU3 (g : L.Functions 1) (x : M) : ℕ :=
  Nat.card (u3Preimage g x)

/-- Invariant **U4** (`unary:inv:4`, `main.tex:241`): the number of `y ∈ M` such that
`g(g(y)) = x` (size of the inverse image under `g²`). -/
noncomputable def invU4 (g : L.Functions 1) (x : M) : ℕ :=
  Nat.card {y : M // Structure.funMap g ![Structure.funMap g ![y] ] = x}

/-- Combined 4-entry basic invariant vector `[U1, U2, U3, U4]` of `x` for a unary operation `g`. -/
noncomputable def unaryBasicVector (g : L.Functions 1) (x : M) : List ℕ :=
  [invU1 g x, invU2 g x, invU3 g x, invU4 g x]

/-- Length of `unaryBasicVector` is always `4`. -/
@[simp]
theorem unaryBasicVector_length (g : L.Functions 1) (x : M) :
    (unaryBasicVector g x).length = 4 := by
  unfold unaryBasicVector
  rfl

/-- Pointwise isomorphism invariance of **U1**. -/
theorem invU1_map (f : A ≃[L] B) (g : L.Functions 1) (x : A) :
    invU1 g (f x) = invU1 g x := by
  unfold invU1
  apply indicator_congr
  rw [← map_fun₁ f g x]
  exact EquivLike.apply_eq_iff_eq f

/-- Sorted invariant vector equality for **U1**. -/
theorem sortedInvariantVector_invU1_eq [Fintype A] [Fintype B] (f : A ≃[L] B)
    (g : L.Functions 1) :
    sortedInvariantVector (invU1 (M := A) g) = sortedInvariantVector (invU1 (M := B) g) :=
  sortedInvariantVector_eq_of_equiv f.toEquiv (invU1_map f g)

/-- Pointwise isomorphism invariance of **U2**. -/
theorem invU2_map (f : A ≃[L] B) (g : L.Functions 1) (x : A) :
    invU2 g (f x) = invU2 g x := by
  unfold invU2
  apply indicator_congr
  rw [← map_fun₁ f g x, ← map_fun₁ f g (Structure.funMap g ![x])]
  exact and_congr (not_congr (EquivLike.apply_eq_iff_eq f)) (EquivLike.apply_eq_iff_eq f)

/-- Sorted invariant vector equality for **U2**. -/
theorem sortedInvariantVector_invU2_eq [Fintype A] [Fintype B] (f : A ≃[L] B)
    (g : L.Functions 1) :
    sortedInvariantVector (invU2 (M := A) g) = sortedInvariantVector (invU2 (M := B) g) :=
  sortedInvariantVector_eq_of_equiv f.toEquiv (invU2_map f g)

/-- Key claim in the proof of Proposition 2 (`main.tex:258-271`): an isomorphism `f : A ≃[L] B`
maps the preimage set $K^A_x$ onto $K^B_{f(x)}$. -/
theorem u3Preimage_image_eq (f : A ≃[L] B) (g : L.Functions 1) (x : A) :
    f '' u3Preimage g x = u3Preimage g (f x) := by
  ext y
  constructor
  · rintro ⟨a, ha, rfl⟩
    change Structure.funMap g ![f a] = f x
    rw [← map_fun₁ f g a]
    exact congrArg f ha
  · intro hy
    refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
    change Structure.funMap g ![f.symm y] = x
    apply EquivLike.injective f
    rw [map_fun₁ f g (f.symm y), f.apply_symm_apply]
    exact hy

/-- Pointwise isomorphism invariance of **U3** (`main.tex:259`): $|K^B_{f(x)}| = |K^A_x|$. -/
theorem invU3_map (f : A ≃[L] B) (g : L.Functions 1) (x : A) :
    invU3 g (f x) = invU3 g x := by
  unfold invU3
  have himg : f.toEquiv '' u3Preimage g x = u3Preimage g (f x) := u3Preimage_image_eq f g x
  rw [← himg, Nat.card_image_equiv f.toEquiv]

/-- **Proposition 2** (`prop:u3`, `main.tex:250-289`): if `f : A ≃[L] B` is an isomorphism of
finite algebras, then the sorted invariant vectors calculated according to **U3** for `A` and `B`
are equal. -/
theorem prop_u3 [Fintype A] [Fintype B] (f : A ≃[L] B) (g : L.Functions 1) :
    sortedInvariantVector (invU3 (M := A) g) = sortedInvariantVector (invU3 (M := B) g) :=
  sortedInvariantVector_eq_of_equiv f.toEquiv (invU3_map f g)

/-- Pointwise isomorphism invariance of **U4**. -/
theorem invU4_map (f : A ≃[L] B) (g : L.Functions 1) (x : A) :
    invU4 g (f x) = invU4 g x := by
  unfold invU4
  refine natCard_subtype_iso f fun y ↦ ?_
  rw [← map_fun₁ f g y, ← map_fun₁ f g (Structure.funMap g ![y])]
  exact (EquivLike.apply_eq_iff_eq f).symm

/-- Sorted invariant vector equality for **U4**. -/
theorem sortedInvariantVector_invU4_eq [Fintype A] [Fintype B] (f : A ≃[L] B)
    (g : L.Functions 1) :
    sortedInvariantVector (invU4 (M := A) g) = sortedInvariantVector (invU4 (M := B) g) :=
  sortedInvariantVector_eq_of_equiv f.toEquiv (invU4_map f g)

/-- Pointwise invariance of the combined unary basic invariant vector. -/
theorem unaryBasicVector_map (f : A ≃[L] B) (g : L.Functions 1) (x : A) :
    unaryBasicVector g (f x) = unaryBasicVector g x := by
  simp only [unaryBasicVector, invU1_map, invU2_map, invU3_map, invU4_map]

end UnaryInvariants

section BinaryOpInvariants

variable {L : Language.{u, v}} {M A B : Type*} [L.Structure M] [L.Structure A] [L.Structure B]

/-- Left-associated positive power $x^n = (\dots((x * x) * x) \dots * x)$ for $n \ge 1$
(`main.tex:301`). For totalization at `n = 0`, returns `x`; all specifications guard `1 ≤ n`. -/
def leftPow (b : L.Functions 2) (x : M) : ℕ → M
  | 0 => x
  | 1 => x
  | n + 2 => Structure.funMap b ![leftPow b x (n + 1), x]

/-- Base equation $x^1 = x$ for `leftPow`. -/
@[simp]
theorem leftPow_one (b : L.Functions 2) (x : M) : leftPow b x 1 = x := by
  rw [leftPow]

/-- Step equation $x^{n+1} = x^n * x$ for `leftPow` when $1 \le n$. -/
theorem leftPow_succ (b : L.Functions 2) (x : M) {n : ℕ} (hn : 1 ≤ n) :
    leftPow b x (n + 1) = Structure.funMap b ![leftPow b x n, x] := by
  cases n with
  | zero => exact absurd hn (by decide)
  | succ k => rw [leftPow]

/-- Structure isomorphisms commute with left-associated powers `leftPow`. -/
theorem map_leftPow (f : A ≃[L] B) (b : L.Functions 2) (x : A) (n : ℕ) :
    f (leftPow b x n) = leftPow b (f x) n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ k =>
      rw [leftPow_succ b x (Nat.succ_le_succ (Nat.zero_le k)),
        leftPow_succ b (f x) (Nat.succ_le_succ (Nat.zero_le k)), map_fun₂ f b, ih]

/-- Pigeonhole existence of a periodicity witness for `leftPow` on any finite structure:
there exist $1 \le k < n \le |M| + 1$ with $x^n = x^k$. -/
theorem exists_leftPow_eq_le [Finite M] (b : L.Functions 2) (x : M) :
    ∃ n, n ≤ Nat.card M + 1 ∧ ∃ k, 1 ≤ k ∧ k < n ∧ leftPow b x n = leftPow b x k := by
  classical
  let _inst : Fintype M := Fintype.ofFinite M
  have hlt : Fintype.card M < Fintype.card (Fin (Nat.card M + 1)) := by
    rw [Fintype.card_fin, Nat.card_eq_fintype_card]
    exact Nat.lt_succ_self _
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (Nat.card M + 1) ↦ leftPow b x (i.1 + 1)) hlt
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt' | hgt'
  · exact ⟨j.1 + 1, Nat.succ_le_of_lt j.2, i.1 + 1, Nat.succ_le_succ (Nat.zero_le _),
      Nat.succ_lt_succ hlt', heq.symm⟩
  · exact ⟨i.1 + 1, Nat.succ_le_of_lt i.2, j.1 + 1, Nat.succ_le_succ (Nat.zero_le _),
      Nat.succ_lt_succ hgt', heq⟩

/-- Existence of a periodicity witness $1 \le k < n$ with $x^n = x^k$ on any finite structure. -/
theorem exists_leftPow_eq [Finite M] (b : L.Functions 2) (x : M) :
    ∃ n, ∃ k, 1 ≤ k ∧ k < n ∧ leftPow b x n = leftPow b x k := by
  obtain ⟨n, _, k, hk, hkn, heq⟩ := exists_leftPow_eq_le b x
  exact ⟨n, k, hk, hkn, heq⟩

/-- Invariant **B1** (`main.tex:301`): the smallest integer `n` such that `x^n = x^k` for some
`1 ≤ k < n` (*periodicity*). -/
noncomputable def invB1 [Finite M] (b : L.Functions 2) (x : M) : ℕ := by
  classical exact Nat.find (exists_leftPow_eq b x)

/-- Specification of **B1**: there exists `1 ≤ k < invB1 b x` with $x^{\mathrm{invB1}} = x^k$. -/
theorem invB1_spec [Finite M] (b : L.Functions 2) (x : M) :
    ∃ k, 1 ≤ k ∧ k < invB1 b x ∧ leftPow b x (invB1 b x) = leftPow b x k := by
  classical exact Nat.find_spec (exists_leftPow_eq b x)

/-- Minimality of **B1**: any `n` with some `1 ≤ k < n` and $x^n = x^k$ satisfies
`invB1 b x ≤ n`. -/
theorem invB1_min [Finite M] (b : L.Functions 2) (x : M) {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (heq : leftPow b x n = leftPow b x k) :
    invB1 b x ≤ n := by
  classical exact Nat.find_min' (exists_leftPow_eq b x) ⟨k, hk, hkn, heq⟩

/-- **B1** is always at least `2`. -/
theorem two_le_invB1 [Finite M] (b : L.Functions 2) (x : M) : 2 ≤ invB1 b x := by
  obtain ⟨k, hk, hkn, _⟩ := invB1_spec b x
  exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hk hkn)

/-- **B1** is bounded above by `Nat.card M + 1`. -/
theorem invB1_le_card_add_one [Finite M] (b : L.Functions 2) (x : M) :
    invB1 b x ≤ Nat.card M + 1 := by
  obtain ⟨n, hn, k, hk, hkn, heq⟩ := exists_leftPow_eq_le b x
  exact le_trans (invB1_min b x hk hkn heq) hn

/-- Invariant **B2** (`main.tex:302`): the number of `y ∈ M` such that `x = (x * y) * x`
(*number of inverses*). -/
noncomputable def invB2 (b : L.Functions 2) (x : M) : ℕ :=
  Nat.card {y : M // x = Structure.funMap b ![Structure.funMap b ![x, y], x]}

/-- Invariant **B3** (`main.tex:303`): the number of distinct `x * y` for `y ∈ M`
(*size of right ideal*). -/
noncomputable def invB3 (b : L.Functions 2) (x : M) : ℕ :=
  Nat.card (Set.range fun y : M ↦ Structure.funMap b ![x, y])

/-- Invariant **B4** (`main.tex:304`): the number of distinct `y * x` for `y ∈ M`
(*size of left ideal*). -/
noncomputable def invB4 (b : L.Functions 2) (x : M) : ℕ :=
  Nat.card (Set.range fun y : M ↦ Structure.funMap b ![y, x])

/-- Invariant **B5** (`inv:idempotent`, `main.tex:305`): `1` if `x * x = x`, `0` otherwise
(*idempotency*). -/
noncomputable def invB5 (b : L.Functions 2) (x : M) : ℕ :=
  indicator (Structure.funMap b ![x, x] = x)

/-- **B5** equals `1` at any idempotent element `x * x = x`. -/
theorem invB5_of_eq {b : L.Functions 2} {x : M} (h : Structure.funMap b ![x, x] = x) :
    invB5 b x = 1 :=
  indicator_of_pos h

/-- **B5** equals `0` at any non-idempotent element `x * x ≠ x`. -/
theorem invB5_of_ne {b : L.Functions 2} {x : M} (h : Structure.funMap b ![x, x] ≠ x) :
    invB5 b x = 0 :=
  indicator_of_neg h

/-- Invariant **B6** (`main.tex:306`): the number of `y ∈ M` such that
`x * (y * y) = (y * y) * x` (*number of commuting squares*). -/
noncomputable def invB6 (b : L.Functions 2) (x : M) : ℕ :=
  Nat.card {y : M //
    Structure.funMap b ![x, Structure.funMap b ![y, y] ] =
      Structure.funMap b ![Structure.funMap b ![y, y], x]}

/-- Invariant **B7** (`main.tex:307`): the number of `y ∈ M` such that `x = y * y`
(*number of square roots*). -/
noncomputable def invB7 (b : L.Functions 2) (x : M) : ℕ :=
  Nat.card {y : M // x = Structure.funMap b ![y, y]}

/-- Invariant **B8** (`main.tex:308`): the number of `y ∈ M` such that
`x * (x * y) = (x * x) * y` (*number of square associatizers*). -/
noncomputable def invB8 (b : L.Functions 2) (x : M) : ℕ :=
  Nat.card {y : M //
    Structure.funMap b ![x, Structure.funMap b ![x, y] ] =
      Structure.funMap b ![Structure.funMap b ![x, x], y]}

/-- Invariant **B9** (`main.tex:309`): the number of pairs `(y, z) ∈ M × M` such that
`z * y = y * z = x` (*number of commuting pairs*). -/
noncomputable def invB9 (b : L.Functions 2) (x : M) : ℕ :=
  Nat.card {p : M × M //
    Structure.funMap b ![p.2, p.1] = Structure.funMap b ![p.1, p.2] ∧
      Structure.funMap b ![p.1, p.2] = x}

/-- Invariant **B10** (`main.tex:310`): the number of `y ∈ M` such that there exist `s, t ∈ M`
with `x = s * t` and `y = t * s` (*number of conjugates*). -/
noncomputable def invB10 (b : L.Functions 2) (x : M) : ℕ :=
  Nat.card {y : M // ∃ s t : M,
    x = Structure.funMap b ![s, t] ∧ y = Structure.funMap b ![t, s]}

/-- Combined 10-entry basic invariant vector `[B1, ..., B10]` of `x` for a binary operation `b`. -/
noncomputable def binaryBasicVector [Finite M] (b : L.Functions 2) (x : M) : List ℕ :=
  [invB1 b x, invB2 b x, invB3 b x, invB4 b x, invB5 b x,
   invB6 b x, invB7 b x, invB8 b x, invB9 b x, invB10 b x]

/-- Length of `binaryBasicVector` is always `10`. -/
@[simp]
theorem binaryBasicVector_length [Finite M] (b : L.Functions 2) (x : M) :
    (binaryBasicVector b x).length = 10 := by
  unfold binaryBasicVector
  rfl

/-- Entry `4` (0-indexed) of `binaryBasicVector b x` is **B5** (`invB5 b x`). -/
theorem binaryBasicVector_getElem?_four [Finite M] (b : L.Functions 2) (x : M) :
    (binaryBasicVector b x)[4]? = some (invB5 b x) := by
  unfold binaryBasicVector
  rfl

/-- Pointwise isomorphism invariance of **B1**. -/
theorem invB1_map [Finite A] [Finite B] (f : A ≃[L] B) (b : L.Functions 2) (x : A) :
    invB1 b (f x) = invB1 b x := by
  apply le_antisymm
  · obtain ⟨k, hk, hkn, heq⟩ := invB1_spec b x
    apply invB1_min b (f x) hk hkn
    rw [← map_leftPow f b x, ← map_leftPow f b x, heq]
  · obtain ⟨k, hk, hkn, heq⟩ := invB1_spec b (f x)
    apply invB1_min b x hk hkn
    apply EquivLike.injective f
    rw [map_leftPow f b x, map_leftPow f b x]
    exact heq

/-- Sorted invariant vector equality for **B1**. -/
theorem sortedInvariantVector_invB1_eq [Fintype A] [Fintype B] (f : A ≃[L] B)
    (b : L.Functions 2) :
    sortedInvariantVector (invB1 (M := A) b) = sortedInvariantVector (invB1 (M := B) b) :=
  sortedInvariantVector_eq_of_equiv f.toEquiv (invB1_map f b)

/-- Pointwise isomorphism invariance of **B2**. -/
theorem invB2_map (f : A ≃[L] B) (b : L.Functions 2) (x : A) :
    invB2 b (f x) = invB2 b x := by
  unfold invB2
  refine natCard_subtype_iso f fun y ↦ ?_
  rw [← map_fun₂ f b x y, ← map_fun₂ f b _ x]
  exact (EquivLike.apply_eq_iff_eq f).symm

/-- Sorted invariant vector equality for **B2**. -/
theorem sortedInvariantVector_invB2_eq [Fintype A] [Fintype B] (f : A ≃[L] B)
    (b : L.Functions 2) :
    sortedInvariantVector (invB2 (M := A) b) = sortedInvariantVector (invB2 (M := B) b) :=
  sortedInvariantVector_eq_of_equiv f.toEquiv (invB2_map f b)

/-- Pointwise isomorphism invariance of **B3**. -/
theorem invB3_map (f : A ≃[L] B) (b : L.Functions 2) (x : A) :
    invB3 b (f x) = invB3 b x := by
  unfold invB3
  exact natCard_range_iso f fun y ↦ (map_fun₂ f b x y).symm

/-- Sorted invariant vector equality for **B3**. -/
theorem sortedInvariantVector_invB3_eq [Fintype A] [Fintype B] (f : A ≃[L] B)
    (b : L.Functions 2) :
    sortedInvariantVector (invB3 (M := A) b) = sortedInvariantVector (invB3 (M := B) b) :=
  sortedInvariantVector_eq_of_equiv f.toEquiv (invB3_map f b)

/-- Pointwise isomorphism invariance of **B4**. -/
theorem invB4_map (f : A ≃[L] B) (b : L.Functions 2) (x : A) :
    invB4 b (f x) = invB4 b x := by
  unfold invB4
  exact natCard_range_iso f fun y ↦ (map_fun₂ f b y x).symm

/-- Sorted invariant vector equality for **B4**. -/
theorem sortedInvariantVector_invB4_eq [Fintype A] [Fintype B] (f : A ≃[L] B)
    (b : L.Functions 2) :
    sortedInvariantVector (invB4 (M := A) b) = sortedInvariantVector (invB4 (M := B) b) :=
  sortedInvariantVector_eq_of_equiv f.toEquiv (invB4_map f b)

/-- Pointwise isomorphism invariance of **B5**. -/
theorem invB5_map (f : A ≃[L] B) (b : L.Functions 2) (x : A) :
    invB5 b (f x) = invB5 b x := by
  unfold invB5
  apply indicator_congr
  rw [← map_fun₂ f b x x]
  exact EquivLike.apply_eq_iff_eq f

/-- Sorted invariant vector equality for **B5**. -/
theorem sortedInvariantVector_invB5_eq [Fintype A] [Fintype B] (f : A ≃[L] B)
    (b : L.Functions 2) :
    sortedInvariantVector (invB5 (M := A) b) = sortedInvariantVector (invB5 (M := B) b) :=
  sortedInvariantVector_eq_of_equiv f.toEquiv (invB5_map f b)

/-- Pointwise isomorphism invariance of **B6**. -/
theorem invB6_map (f : A ≃[L] B) (b : L.Functions 2) (x : A) :
    invB6 b (f x) = invB6 b x := by
  unfold invB6
  refine natCard_subtype_iso f fun y ↦ ?_
  rw [← map_fun₂ f b y y, ← map_fun₂ f b x _, ← map_fun₂ f b _ x]
  exact (EquivLike.apply_eq_iff_eq f).symm

/-- Sorted invariant vector equality for **B6**. -/
theorem sortedInvariantVector_invB6_eq [Fintype A] [Fintype B] (f : A ≃[L] B)
    (b : L.Functions 2) :
    sortedInvariantVector (invB6 (M := A) b) = sortedInvariantVector (invB6 (M := B) b) :=
  sortedInvariantVector_eq_of_equiv f.toEquiv (invB6_map f b)

/-- Pointwise isomorphism invariance of **B7**. -/
theorem invB7_map (f : A ≃[L] B) (b : L.Functions 2) (x : A) :
    invB7 b (f x) = invB7 b x := by
  unfold invB7
  refine natCard_subtype_iso f fun y ↦ ?_
  rw [← map_fun₂ f b y y]
  exact (EquivLike.apply_eq_iff_eq f).symm

/-- Sorted invariant vector equality for **B7**. -/
theorem sortedInvariantVector_invB7_eq [Fintype A] [Fintype B] (f : A ≃[L] B)
    (b : L.Functions 2) :
    sortedInvariantVector (invB7 (M := A) b) = sortedInvariantVector (invB7 (M := B) b) :=
  sortedInvariantVector_eq_of_equiv f.toEquiv (invB7_map f b)

/-- Pointwise isomorphism invariance of **B8**. -/
theorem invB8_map (f : A ≃[L] B) (b : L.Functions 2) (x : A) :
    invB8 b (f x) = invB8 b x := by
  unfold invB8
  refine natCard_subtype_iso f fun y ↦ ?_
  rw [← map_fun₂ f b x y, ← map_fun₂ f b x _, ← map_fun₂ f b x x, ← map_fun₂ f b _ y]
  exact (EquivLike.apply_eq_iff_eq f).symm

/-- Sorted invariant vector equality for **B8**. -/
theorem sortedInvariantVector_invB8_eq [Fintype A] [Fintype B] (f : A ≃[L] B)
    (b : L.Functions 2) :
    sortedInvariantVector (invB8 (M := A) b) = sortedInvariantVector (invB8 (M := B) b) :=
  sortedInvariantVector_eq_of_equiv f.toEquiv (invB8_map f b)

/-- Pointwise isomorphism invariance of **B9**. -/
theorem invB9_map (f : A ≃[L] B) (b : L.Functions 2) (x : A) :
    invB9 b (f x) = invB9 b x := by
  unfold invB9
  symm
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.prodCongr f.toEquiv f.toEquiv) fun p ↦ ?_)
  change (Structure.funMap b ![p.2, p.1] = Structure.funMap b ![p.1, p.2] ∧
      Structure.funMap b ![p.1, p.2] = x) ↔
    (Structure.funMap b ![f p.2, f p.1] = Structure.funMap b ![f p.1, f p.2] ∧
      Structure.funMap b ![f p.1, f p.2] = f x)
  rw [← map_fun₂ f b p.2 p.1, ← map_fun₂ f b p.1 p.2]
  exact and_congr (EquivLike.apply_eq_iff_eq f).symm (EquivLike.apply_eq_iff_eq f).symm

/-- Sorted invariant vector equality for **B9**. -/
theorem sortedInvariantVector_invB9_eq [Fintype A] [Fintype B] (f : A ≃[L] B)
    (b : L.Functions 2) :
    sortedInvariantVector (invB9 (M := A) b) = sortedInvariantVector (invB9 (M := B) b) :=
  sortedInvariantVector_eq_of_equiv f.toEquiv (invB9_map f b)

/-- Pointwise isomorphism invariance of **B10**. -/
theorem invB10_map (f : A ≃[L] B) (b : L.Functions 2) (x : A) :
    invB10 b (f x) = invB10 b x := by
  unfold invB10
  refine natCard_subtype_iso f fun y ↦ ?_
  constructor
  · rintro ⟨s, t, hx, hy⟩
    refine ⟨f s, f t, ?_, ?_⟩
    · rw [← map_fun₂ f b s t, hx]
    · rw [← map_fun₂ f b t s, hy]
  · rintro ⟨s, t, hx, hy⟩
    refine ⟨f.symm s, f.symm t, ?_, ?_⟩
    · apply EquivLike.injective f
      rw [map_fun₂ f b, f.apply_symm_apply, f.apply_symm_apply]
      exact hx
    · apply EquivLike.injective f
      rw [map_fun₂ f b, f.apply_symm_apply, f.apply_symm_apply]
      exact hy

/-- Sorted invariant vector equality for **B10**. -/
theorem sortedInvariantVector_invB10_eq [Fintype A] [Fintype B] (f : A ≃[L] B)
    (b : L.Functions 2) :
    sortedInvariantVector (invB10 (M := A) b) = sortedInvariantVector (invB10 (M := B) b) :=
  sortedInvariantVector_eq_of_equiv f.toEquiv (invB10_map f b)

/-- Pointwise invariance of the combined binary basic invariant vector. -/
theorem binaryBasicVector_map [Finite A] [Finite B] (f : A ≃[L] B) (b : L.Functions 2) (x : A) :
    binaryBasicVector b (f x) = binaryBasicVector b x := by
  simp only [binaryBasicVector, invB1_map, invB2_map, invB3_map, invB4_map, invB5_map,
    invB6_map, invB7_map, invB8_map, invB9_map, invB10_map]

end BinaryOpInvariants

section BinaryRelInvariants

variable {L : Language.{u, v}} {M A B : Type*} [L.Structure M] [L.Structure A] [L.Structure B]

/-- Invariant **R1** (`main.tex:319`): the number of distinct `y ∈ M` such that `R(x, y)`. -/
noncomputable def invR1 (r : L.Relations 2) (x : M) : ℕ :=
  Nat.card {y : M // Structure.RelMap r ![x, y]}

/-- Invariant **R2** (`main.tex:320`): the number of distinct `y ∈ M` such that `R(y, x)`. -/
noncomputable def invR2 (r : L.Relations 2) (x : M) : ℕ :=
  Nat.card {y : M // Structure.RelMap r ![y, x]}

/-- Invariant **R3** (`main.tex:321`): `1` if `R(x, x)`, `0` otherwise (reflexivity). -/
noncomputable def invR3 (r : L.Relations 2) (x : M) : ℕ :=
  indicator (Structure.RelMap r ![x, x])

/-- Invariant **R4** (`main.tex:322`): the number of `y ∈ M` such that `R(x, y) ∧ R(y, x)`. -/
noncomputable def invR4 (r : L.Relations 2) (x : M) : ℕ :=
  Nat.card {y : M // Structure.RelMap r ![x, y] ∧ Structure.RelMap r ![y, x]}

/-- Combined 4-entry basic invariant vector `[R1, R2, R3, R4]` of `x` for a binary relation `r`. -/
noncomputable def relationBasicVector (r : L.Relations 2) (x : M) : List ℕ :=
  [invR1 r x, invR2 r x, invR3 r x, invR4 r x]

/-- Length of `relationBasicVector` is always `4`. -/
@[simp]
theorem relationBasicVector_length (r : L.Relations 2) (x : M) :
    (relationBasicVector r x).length = 4 := by
  unfold relationBasicVector
  rfl

/-- Pointwise isomorphism invariance of **R1**. -/
theorem invR1_map (f : A ≃[L] B) (r : L.Relations 2) (x : A) :
    invR1 r (f x) = invR1 r x := by
  unfold invR1
  exact natCard_subtype_iso f fun y ↦ (map_rel₂ f r x y).symm

/-- Sorted invariant vector equality for **R1**. -/
theorem sortedInvariantVector_invR1_eq [Fintype A] [Fintype B] (f : A ≃[L] B)
    (r : L.Relations 2) :
    sortedInvariantVector (invR1 (M := A) r) = sortedInvariantVector (invR1 (M := B) r) :=
  sortedInvariantVector_eq_of_equiv f.toEquiv (invR1_map f r)

/-- Pointwise isomorphism invariance of **R2**. -/
theorem invR2_map (f : A ≃[L] B) (r : L.Relations 2) (x : A) :
    invR2 r (f x) = invR2 r x := by
  unfold invR2
  exact natCard_subtype_iso f fun y ↦ (map_rel₂ f r y x).symm

/-- Sorted invariant vector equality for **R2**. -/
theorem sortedInvariantVector_invR2_eq [Fintype A] [Fintype B] (f : A ≃[L] B)
    (r : L.Relations 2) :
    sortedInvariantVector (invR2 (M := A) r) = sortedInvariantVector (invR2 (M := B) r) :=
  sortedInvariantVector_eq_of_equiv f.toEquiv (invR2_map f r)

/-- Pointwise isomorphism invariance of **R3**. -/
theorem invR3_map (f : A ≃[L] B) (r : L.Relations 2) (x : A) :
    invR3 r (f x) = invR3 r x := by
  unfold invR3
  exact indicator_congr (map_rel₂ f r x x)

/-- Sorted invariant vector equality for **R3**. -/
theorem sortedInvariantVector_invR3_eq [Fintype A] [Fintype B] (f : A ≃[L] B)
    (r : L.Relations 2) :
    sortedInvariantVector (invR3 (M := A) r) = sortedInvariantVector (invR3 (M := B) r) :=
  sortedInvariantVector_eq_of_equiv f.toEquiv (invR3_map f r)

/-- Pointwise isomorphism invariance of **R4**. -/
theorem invR4_map (f : A ≃[L] B) (r : L.Relations 2) (x : A) :
    invR4 r (f x) = invR4 r x := by
  unfold invR4
  refine natCard_subtype_iso f fun y ↦ ?_
  exact and_congr (map_rel₂ f r x y).symm (map_rel₂ f r y x).symm

/-- Sorted invariant vector equality for **R4**. -/
theorem sortedInvariantVector_invR4_eq [Fintype A] [Fintype B] (f : A ≃[L] B)
    (r : L.Relations 2) :
    sortedInvariantVector (invR4 (M := A) r) = sortedInvariantVector (invR4 (M := B) r) :=
  sortedInvariantVector_eq_of_equiv f.toEquiv (invR4_map f r)

/-- Pointwise invariance of the combined binary-relation basic invariant vector. -/
theorem relationBasicVector_map (f : A ≃[L] B) (r : L.Relations 2) (x : A) :
    relationBasicVector r (f x) = relationBasicVector r x := by
  simp only [relationBasicVector, invR1_map, invR2_map, invR3_map, invR4_map]

end BinaryRelInvariants

section TernaryOpInvariants

variable {L : Language.{u, v}} {M A B : Type*} [L.Structure M] [L.Structure A] [L.Structure B]

/-- Invariant **T1** (`main.tex:329`): the number of triples `(a, b, c) ∈ M³` such that
`t(a, b, c) = x` (frequency of occurrence in the ternary operation table). -/
noncomputable def invT1 (t : L.Functions 3) (x : M) : ℕ :=
  Nat.card {p : M × M × M // Structure.funMap t ![p.1, p.2.1, p.2.2] = x}

/-- Single-entry basic invariant vector `[T1]` of `x` for a ternary operation `t`. -/
noncomputable def ternaryBasicVector (t : L.Functions 3) (x : M) : List ℕ :=
  [invT1 t x]

/-- Length of `ternaryBasicVector` is always `1`. -/
@[simp]
theorem ternaryBasicVector_length (t : L.Functions 3) (x : M) :
    (ternaryBasicVector t x).length = 1 := by
  unfold ternaryBasicVector
  rfl

/-- Pointwise isomorphism invariance of **T1**. -/
theorem invT1_map (f : A ≃[L] B) (t : L.Functions 3) (x : A) :
    invT1 t (f x) = invT1 t x := by
  unfold invT1
  symm
  let e3 : A × A × A ≃ B × B × B :=
    Equiv.prodCongr f.toEquiv (Equiv.prodCongr f.toEquiv f.toEquiv)
  refine Nat.card_congr (Equiv.subtypeEquiv e3 fun p ↦ ?_)
  change (Structure.funMap t ![p.1, p.2.1, p.2.2] = x) ↔
    (Structure.funMap t ![f p.1, f p.2.1, f p.2.2] = f x)
  rw [← map_fun₃ f t p.1 p.2.1 p.2.2]
  exact (EquivLike.apply_eq_iff_eq f).symm

/-- Sorted invariant vector equality for **T1**. -/
theorem sortedInvariantVector_invT1_eq [Fintype A] [Fintype B] (f : A ≃[L] B)
    (t : L.Functions 3) :
    sortedInvariantVector (invT1 (M := A) t) = sortedInvariantVector (invT1 (M := B) t) :=
  sortedInvariantVector_eq_of_equiv f.toEquiv (invT1_map f t)

/-- Pointwise invariance of the ternary basic invariant vector. -/
theorem ternaryBasicVector_map (f : A ≃[L] B) (t : L.Functions 3) (x : A) :
    ternaryBasicVector t (f x) = ternaryBasicVector t x := by
  simp only [ternaryBasicVector, invT1_map]

end TernaryOpInvariants

section AlgebraicRemarks

/-- Section 3 remark (`main.tex:226`): every group has a unique idempotent element (the
identity `1`), so the idempotency invariant **B5** does not separate groups of equal order. -/
theorem group_card_idempotents_eq_one (G : Type*) [Group G] :
    Nat.card {x : G // x * x = x} = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨1, mul_one 1⟩, ?_⟩
  rintro ⟨x, hx⟩
  ext
  calc
    x = x * 1 := (mul_one x).symm
    _ = x * (x * x⁻¹) := by rw [mul_inv_cancel]
    _ = (x * x) * x⁻¹ := (mul_assoc x x x⁻¹).symm
    _ = x * x⁻¹ := by rw [hx]
    _ = 1 := mul_inv_cancel x

private def sgPow {S : Type*} [Mul S] (x : S) : ℕ → S
  | 0 => x
  | n + 1 => sgPow x n * x

private theorem sgPow_add {S : Type*} [Semigroup S] (x : S) (a b : ℕ) :
    sgPow x (a + b + 1) = sgPow x a * sgPow x b := by
  induction b with
  | zero => rfl
  | succ k ih =>
    change sgPow x (a + k + 1) * x = sgPow x a * (sgPow x k * x)
    rw [ih, mul_assoc]

/-- Section 3 remark (`main.tex:228`): every finite nonempty semigroup contains at least one
idempotent element. -/
theorem finite_semigroup_exists_idempotent (S : Type*) [Semigroup S] [Finite S] [Nonempty S] :
    ∃ e : S, e * e = e := by
  obtain ⟨x⟩ := ‹Nonempty S›
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (sgPow x)
  have hex : ∃ a d : ℕ, 1 ≤ d ∧ sgPow x a = sgPow x (a + d) := by
    rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨i, j - i, Nat.sub_pos_of_lt hlt, by rwa [Nat.add_sub_cancel' hlt.le]⟩
    · exact ⟨j, i - j, Nat.sub_pos_of_lt hgt, by rw [Nat.add_sub_cancel' hgt.le]; exact heq.symm⟩
  obtain ⟨a, d, hd, hper⟩ := hex
  have hshift : ∀ r, sgPow x (a + r) = sgPow x (a + r + d) := by
    intro r
    induction r with
    | zero => simpa using hper
    | succ r ih =>
      have h1 : a + (r + 1) + d = a + r + d + 1 := by omega
      rw [h1]
      change sgPow x (a + r) * x = sgPow x (a + r + d) * x
      rw [ih]
  have hshift' : ∀ m, a ≤ m → sgPow x m = sgPow x (m + d) := by
    intro m hm
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact hshift r
  have hmul : ∀ t m, a ≤ m → sgPow x (m + t * d) = sgPow x m := by
    intro t
    induction t with
    | zero => intro m _; simp
    | succ t ih =>
      intro m hm
      have h1 : m + (t + 1) * d = (m + t * d) + d := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      rw [h1, ← hshift' (m + t * d) (le_trans hm (Nat.le_add_right m _)), ih m hm]
  let m : ℕ := (a + 1) * d - 1
  have hm_ge : a ≤ m := by
    have h1 : a + 1 ≤ (a + 1) * d := Nat.le_mul_of_pos_right (a + 1) hd
    omega
  have hm_add : m + m + 1 = m + (a + 1) * d := by
    have hpos : 1 ≤ (a + 1) * d := Nat.mul_pos (Nat.succ_pos a) hd
    omega
  refine ⟨sgPow x m, ?_⟩
  rw [← sgPow_add, hm_add, hmul (a + 1) m hm_ge]

end AlgebraicRemarks

end Papers.arxiv_2201_10516
