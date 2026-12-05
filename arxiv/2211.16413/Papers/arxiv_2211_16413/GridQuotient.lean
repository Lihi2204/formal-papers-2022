module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankit Vishnubhotla, "Minimal Dynamical
   System for $\mathbb{R}^n$", arXiv:2211.16413 (v1), https://arxiv.org/abs/2211.16413. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Compactification.StoneCechChar
public import Mathlib.Topology.UnitInterval

import Mathlib.Algebra.Order.Floor.Ring

/-!
# Grid and Stone--Čech Cube Quotients for $\mathbb{R}^n$

This module formalizes the boundary-identification quotient spaces $(\mathbb{Z}^n \times
\mathbb{I}^n)/h$ and $(\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h$ used to model $\mathbb{R}^n$
and the phase space of its universal ambit.

## Main declarations

- `Papers.«arxiv-2211.16413».UnitCube`: the $n$-dimensional unit cube $\mathbb{I}^n = [0, 1]^n$.
- `Papers.«arxiv-2211.16413».intShift`, `Papers.«arxiv-2211.16413».stoneCechShift`,
  `Papers.«arxiv-2211.16413».stoneCechShiftHomeomorph`: integer translation maps $h_N$ on
  $\mathbb{Z}^n$ and their continuous homeomorphic extensions to $\beta(\mathbb{Z}^n)$.
- `Papers.«arxiv-2211.16413».cubeFlip`, `Papers.«arxiv-2211.16413».signedIndicator`,
  `Papers.«arxiv-2211.16413».cubeFlip_add_signedIndicator`: boundary coordinate flip maps $\psi_A$
  on $\mathbb{I}^n$ and signed boundary indicators $1'_C$.
- `Papers.«arxiv-2211.16413».ambitRel`, `Papers.«arxiv-2211.16413».AmbitQuotient`,
  `Papers.«arxiv-2211.16413».ambitQuotMk`, `Papers.«arxiv-2211.16413».ambitQuotMk_eq_iff`:
  the boundary-identification equivalence relation $h$ on $\beta(\mathbb{Z}^n) \times \mathbb{I}^n$,
  compactness and Hausdorffness of $(\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h$, and the exact
  characterization of quotient fibers.
- `Papers.«arxiv-2211.16413».gridRel`, `Papers.«arxiv-2211.16413».GridQuotient`,
  `Papers.«arxiv-2211.16413».gridToRn`, `Papers.«arxiv-2211.16413».gridQuotientHomeomorphRn`,
  `Papers.«arxiv-2211.16413».gridQuotientToAmbitQuotient`:
  the discrete grid quotient $(\mathbb{Z}^n \times \mathbb{I}^n)/h \simeq_{\mathrm{t}} \mathbb{R}^n$
  and its canonical map into $(\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h$.

## Source correspondence

- `main.tex` (`arXiv:2211.16413v1`, Section 3):
  - Lines 75–76: `UnitCube`, `intShift`, `stoneCechShift`.
  - Lines 78–85: `cubeFlip`.
  - Lines 87–98: `gridRel`, `GridQuotient`, `gridToRn`, `gridQuotientHomeomorphRn`.
  - Line 106: `ambitRel`, `AmbitQuotient`, `ambitQuotMk`.
  - Lines 179–190: `signedIndicator`, `ambitQuotMk_eq_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2211_16413

open Filter Function Set Topology

/-! ### 1. The $n$-dimensional unit cube $\mathbb{I}^n$ -/

section UnitCube

/-- The $n$-dimensional closed unit cube $\mathbb{I}^n = [0, 1]^n$. -/
abbrev UnitCube (n : ℕ) : Type := Fin n → unitInterval

/-- Each coordinate of a point in `UnitCube n` is non-negative. -/
theorem unitCube_zero_le {n : ℕ} (i : UnitCube n) (k : Fin n) : (0 : ℝ) ≤ (i k : ℝ) :=
  (i k).2.1

/-- Each coordinate of a point in `UnitCube n` is at most $1$. -/
theorem unitCube_le_one {n : ℕ} (i : UnitCube n) (k : Fin n) : (i k : ℝ) ≤ 1 :=
  (i k).2.2

/-- A coordinate of `i : UnitCube n` equals `1` if and only if its real coercion equals `1`. -/
theorem unitCube_eq_one_iff {n : ℕ} {i : UnitCube n} {k : Fin n} :
    i k = 1 ↔ (i k : ℝ) = 1 :=
  Subtype.ext_iff

/-- A coordinate of `i : UnitCube n` equals `0` if and only if its real coercion equals `0`. -/
theorem unitCube_eq_zero_iff {n : ℕ} {i : UnitCube n} {k : Fin n} :
    i k = 0 ↔ (i k : ℝ) = 0 :=
  Subtype.ext_iff

end UnitCube

/-! ### 2. Integer shift maps $h_N$ and Stone--Čech extensions -/

section IntegerShifts

/-- Integer translation $h_N(\vec{z}) = \vec{z} + N$ on $\mathbb{Z}^n$. -/
@[expose] def intShift {n : ℕ} (N : Fin n → ℤ) (z : Fin n → ℤ) : Fin n → ℤ :=
  z + N

/-- Definitional unfolding of `intShift`. -/
theorem intShift_def {n : ℕ} (N z : Fin n → ℤ) : intShift N z = z + N := rfl

@[simp, grind =]
theorem intShift_apply {n : ℕ} (N z : Fin n → ℤ) (k : Fin n) :
    intShift N z k = z k + N k := rfl

@[simp]
theorem intShift_zero {n : ℕ} (z : Fin n → ℤ) : intShift 0 z = z :=
  add_zero z

@[simp]
theorem intShift_add {n : ℕ} (N₁ N₂ z : Fin n → ℤ) :
    intShift (N₁ + N₂) z = intShift N₁ (intShift N₂ z) := by
  ext k
  simp only [intShift_apply, Pi.add_apply]
  omega

@[simp]
theorem intShift_neg_self {n : ℕ} (N z : Fin n → ℤ) :
    intShift (-N) (intShift N z) = z := by
  rw [← intShift_add, neg_add_cancel, intShift_zero]

@[simp]
theorem intShift_self_neg {n : ℕ} (N z : Fin n → ℤ) :
    intShift N (intShift (-N) z) = z := by
  rw [← intShift_add, add_neg_cancel, intShift_zero]

/-- Integer translation $h_N$ as a homeomorphism of the discrete space $\mathbb{Z}^n$. -/
def intShiftHomeomorph {n : ℕ} (N : Fin n → ℤ) : (Fin n → ℤ) ≃ₜ (Fin n → ℤ) where
  toFun := intShift N
  invFun := intShift (-N)
  left_inv := intShift_neg_self N
  right_inv := intShift_self_neg N
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

/-- Continuous extension of the integer shift $h_N : \mathbb{Z}^n \to \mathbb{Z}^n$ to the
Stone--Čech compactification $\beta(\mathbb{Z}^n)$. -/
@[expose] noncomputable def stoneCechShift {n : ℕ} (N : Fin n → ℤ) :
    StoneCech (Fin n → ℤ) → StoneCech (Fin n → ℤ) :=
  stoneCechExtend (continuous_of_discreteTopology (f := fun z ↦ stoneCechUnit (intShift N z)))

/-- Definitional unfolding of `stoneCechShift`. -/
theorem stoneCechShift_def {n : ℕ} (N : Fin n → ℤ) :
    stoneCechShift N =
      stoneCechExtend
        (continuous_of_discreteTopology (f := fun z ↦ stoneCechUnit (intShift N z))) :=
  rfl

@[simp, grind =]
theorem stoneCechShift_stoneCechUnit {n : ℕ} (N z : Fin n → ℤ) :
    stoneCechShift N (stoneCechUnit z) = stoneCechUnit (intShift N z) :=
  stoneCechExtend_stoneCechUnit _ z

/-- `stoneCechShift N` is continuous on $\beta(\mathbb{Z}^n)$. -/
@[continuity, fun_prop]
theorem continuous_stoneCechShift {n : ℕ} (N : Fin n → ℤ) :
    Continuous (stoneCechShift N) :=
  continuous_stoneCechExtend _

@[simp]
theorem stoneCechShift_zero {n : ℕ} (p : StoneCech (Fin n → ℤ)) :
    stoneCechShift 0 p = p :=
  congrFun
    (stoneCech_hom_ext (continuous_stoneCechShift 0) continuous_id (funext fun z ↦ by simp)) p

@[simp]
theorem stoneCechShift_add {n : ℕ} (N₁ N₂ : Fin n → ℤ) (p : StoneCech (Fin n → ℤ)) :
    stoneCechShift (N₁ + N₂) p = stoneCechShift N₁ (stoneCechShift N₂ p) :=
  congrFun (stoneCech_hom_ext (continuous_stoneCechShift (N₁ + N₂))
    ((continuous_stoneCechShift N₁).comp (continuous_stoneCechShift N₂))
    (funext fun z ↦ by simp)) p

@[simp]
theorem stoneCechShift_neg_self {n : ℕ} (N : Fin n → ℤ) (p : StoneCech (Fin n → ℤ)) :
    stoneCechShift (-N) (stoneCechShift N p) = p := by
  rw [← stoneCechShift_add, neg_add_cancel, stoneCechShift_zero]

@[simp]
theorem stoneCechShift_self_neg {n : ℕ} (N : Fin n → ℤ) (p : StoneCech (Fin n → ℤ)) :
    stoneCechShift N (stoneCechShift (-N) p) = p := by
  rw [← stoneCechShift_add, add_neg_cancel, stoneCechShift_zero]

/-- `stoneCechShift N` is injective on $\beta(\mathbb{Z}^n)$. -/
theorem stoneCechShift_injective {n : ℕ} (N : Fin n → ℤ) :
    Function.Injective (stoneCechShift N) :=
  Function.LeftInverse.injective (stoneCechShift_neg_self N)

/-- `stoneCechShift N` is surjective on $\beta(\mathbb{Z}^n)$. -/
theorem stoneCechShift_surjective {n : ℕ} (N : Fin n → ℤ) :
    Function.Surjective (stoneCechShift N) :=
  Function.RightInverse.surjective (stoneCechShift_self_neg N)

/-- The Stone--Čech shift $h_N : \beta(\mathbb{Z}^n) \simeq_{\mathrm{t}} \beta(\mathbb{Z}^n)$ as a
homeomorphism with inverse $h_{-N}$. -/
@[expose] noncomputable def stoneCechShiftHomeomorph {n : ℕ} (N : Fin n → ℤ) :
    StoneCech (Fin n → ℤ) ≃ₜ StoneCech (Fin n → ℤ) where
  toFun := stoneCechShift N
  invFun := stoneCechShift (-N)
  left_inv := stoneCechShift_neg_self N
  right_inv := stoneCechShift_self_neg N
  continuous_toFun := continuous_stoneCechShift N
  continuous_invFun := continuous_stoneCechShift (-N)

@[simp]
theorem stoneCechShiftHomeomorph_apply {n : ℕ} (N : Fin n → ℤ) (p : StoneCech (Fin n → ℤ)) :
    stoneCechShiftHomeomorph N p = stoneCechShift N p := rfl

@[simp]
theorem stoneCechShiftHomeomorph_symm_apply {n : ℕ} (N : Fin n → ℤ) (p : StoneCech (Fin n → ℤ)) :
    (stoneCechShiftHomeomorph N).symm p = stoneCechShift (-N) p := rfl

end IntegerShifts

/-! ### 3. Boundary flip maps $\psi_A$ and signed boundary indicators $1'_C$ -/

section BoundaryFlips

/-- The boundary coordinate flip map $\psi_A : \mathbb{I}^n \to \mathbb{I}^n$, exchanging $0$ and
$1$ in every coordinate $k \in A$ and leaving all other coordinates unchanged. -/
@[expose] noncomputable def cubeFlip {n : ℕ} (A : Finset (Fin n)) (i : UnitCube n) : UnitCube n :=
  fun k ↦ if k ∈ A then (if i k = 1 then 0 else if i k = 0 then 1 else i k) else i k

/-- Definitional unfolding of `cubeFlip`. -/
theorem cubeFlip_def {n : ℕ} (A : Finset (Fin n)) (i : UnitCube n) :
    cubeFlip A i =
      fun k ↦ if k ∈ A then (if i k = 1 then 0 else if i k = 0 then 1 else i k) else i k :=
  rfl

@[simp]
theorem cubeFlip_apply {n : ℕ} (A : Finset (Fin n)) (i : UnitCube n) (k : Fin n) :
    cubeFlip A i k =
      if k ∈ A then (if i k = 1 then 0 else if i k = 0 then 1 else i k) else i k :=
  rfl

/-- Outside $A$, `cubeFlip A` leaves coordinates unchanged. -/
theorem cubeFlip_apply_of_notMem {n : ℕ} {A : Finset (Fin n)} (i : UnitCube n)
    {k : Fin n} (hk : k ∉ A) : cubeFlip A i k = i k :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hk

/-- On $k \in A$ with $i_k = 1$, `cubeFlip A i k = 0`. -/
theorem cubeFlip_apply_eq_zero {n : ℕ} {A : Finset (Fin n)} {i : UnitCube n}
    {k : Fin n} (hk : k ∈ A) (hi : i k = 1) : cubeFlip A i k = 0 := by
  simp [hk, hi]

/-- On $k \in A$ with $i_k = 0$, `cubeFlip A i k = 1`. -/
theorem cubeFlip_apply_eq_one {n : ℕ} {A : Finset (Fin n)} {i : UnitCube n}
    {k : Fin n} (hk : k ∈ A) (hi : i k = 0) : cubeFlip A i k = 1 := by
  simp [hk, hi]

@[simp]
theorem cubeFlip_empty {n : ℕ} (i : UnitCube n) : cubeFlip ∅ i = i := by
  ext k
  simp

@[simp]
theorem cubeFlip_cubeFlip {n : ℕ} (A : Finset (Fin n)) (i : UnitCube n) :
    cubeFlip A (cubeFlip A i) = i := by
  ext k
  by_cases hk : k ∈ A
  · by_cases h1 : i k = 1
    · simp [hk, h1]
    · by_cases h0 : i k = 0
      · simp [hk, h0]
      · simp [hk, h1, h0]
  · simp [hk]

/-- Signed boundary indicator $1'_{A \cup (-B)} : \mathrm{Fin}\ n \to \mathbb{Z}$, equal to $1$ on
$A \setminus B$, $-1$ on $B \setminus A$, and $0$ otherwise. -/
@[expose] def signedIndicator {n : ℕ} (A B : Finset (Fin n)) : Fin n → ℤ :=
  fun k ↦ if k ∈ A ∧ k ∉ B then 1 else if k ∈ B ∧ k ∉ A then -1 else 0

/-- Definitional unfolding of `signedIndicator`. -/
theorem signedIndicator_def {n : ℕ} (A B : Finset (Fin n)) :
    signedIndicator A B =
      fun k ↦ if k ∈ A ∧ k ∉ B then 1 else if k ∈ B ∧ k ∉ A then -1 else 0 :=
  rfl

@[simp]
theorem signedIndicator_apply {n : ℕ} (A B : Finset (Fin n)) (k : Fin n) :
    signedIndicator A B k =
      if k ∈ A ∧ k ∉ B then 1 else if k ∈ B ∧ k ∉ A then -1 else 0 :=
  rfl

@[simp]
theorem signedIndicator_empty_empty {n : ℕ} :
    signedIndicator (∅ : Finset (Fin n)) ∅ = 0 := by
  ext k
  simp

/-- Swapping $A$ and $B$ negates `signedIndicator A B`. -/
theorem signedIndicator_self_neg {n : ℕ} (A B : Finset (Fin n)) :
    signedIndicator B A = -signedIndicator A B := by
  ext k
  simp only [signedIndicator_apply, Pi.neg_apply]
  by_cases hA : k ∈ A <;> by_cases hB : k ∈ B <;> simp [hA, hB]

/-- Sets of coordinates where `i k = 1` and where `i k = 0` are disjoint. -/
theorem disjoint_of_unitCube_eq_one_eq_zero {n : ℕ} {i : UnitCube n} {A B : Finset (Fin n)}
    (hA : ∀ k ∈ A, i k = 1) (hB : ∀ k ∈ B, i k = 0) : Disjoint A B := by
  rw [Finset.disjoint_left]
  intro k hkA hkB
  have h10 : (1 : unitInterval) = 0 := (hA k hkA).symm.trans (hB k hkB)
  exact one_ne_zero h10

/-- Fundamental coordinate identity relating boundary flips and signed boundary indicators:
when $i_k = 1$ on $A$ and $i_k = 0$ on $B$, $(\psi_{A \cup B}(\vec{i}))_k + (1'_{A,B})_k = i_k$. -/
theorem cubeFlip_add_signedIndicator {n : ℕ} {i : UnitCube n} {A B : Finset (Fin n)}
    (hA : ∀ k ∈ A, i k = 1) (hB : ∀ k ∈ B, i k = 0) (k : Fin n) :
    (cubeFlip (A ∪ B) i k : ℝ) + (signedIndicator A B k : ℝ) = (i k : ℝ) := by
  have hdisj := disjoint_of_unitCube_eq_one_eq_zero hA hB
  by_cases hkA : k ∈ A
  · have hkB : k ∉ B := Finset.disjoint_left.mp hdisj hkA
    have hik : i k = 1 := hA k hkA
    simp [hkA, hkB, hik]
  · by_cases hkB : k ∈ B
    · have hik : i k = 0 := hB k hkB
      simp [hkA, hkB, hik]
    · simp [hkA, hkB]

/-- Converse boundary-shift decomposition: any integer vector $N \in \mathbb{Z}^n$ satisfying
$i_k = i'_k + N_k$ for $i, i' \in \mathbb{I}^n$ arises as $N = 1'_{A', B'}$ and
$i' = \psi_{A' \cup B'}(i)$ for subsets $A' \subseteq \{k \mid i_k = 1\}$ and
$B' \subseteq \{k \mid i_k = 0\}$. -/
theorem exists_signedIndicator_cubeFlip_of_eq_add {n : ℕ} {i i' : UnitCube n} {N : Fin n → ℤ}
    (h : ∀ k : Fin n, (i k : ℝ) = (i' k : ℝ) + (N k : ℝ)) :
    ∃ A' B' : Finset (Fin n),
      (∀ k ∈ A', i k = 1) ∧
      (∀ k ∈ B', i k = 0) ∧
      N = signedIndicator A' B' ∧
      i' = cubeFlip (A' ∪ B') i := by
  let A' : Finset (Fin n) := Finset.univ.filter fun k ↦ N k = 1
  let B' : Finset (Fin n) := Finset.univ.filter fun k ↦ N k = -1
  have hN_bounds : ∀ k : Fin n, N k = 1 ∨ N k = -1 ∨ N k = 0 := by
    intro k
    have hk := h k
    have hi0 : (0 : ℝ) ≤ (i k : ℝ) := unitCube_zero_le i k
    have hi1 : (i k : ℝ) ≤ 1 := unitCube_le_one i k
    have hi'0 : (0 : ℝ) ≤ (i' k : ℝ) := unitCube_zero_le i' k
    have hi'1 : (i' k : ℝ) ≤ 1 := unitCube_le_one i' k
    have hle : (N k : ℝ) ≤ 1 := by linarith
    have hge : (-1 : ℝ) ≤ (N k : ℝ) := by linarith
    have hleZ : N k ≤ 1 := by exact_mod_cast hle
    have hgeZ : (-1 : ℤ) ≤ N k := by exact_mod_cast hge
    omega
  have hA' : ∀ k ∈ A', i k = 1 := by
    intro k hk
    have hNk : N k = 1 := (Finset.mem_filter.mp hk).2
    have hk_eq := h k
    rw [hNk, Int.cast_one] at hk_eq
    have hi1 : (i k : ℝ) ≤ 1 := unitCube_le_one i k
    have hi'0 : (0 : ℝ) ≤ (i' k : ℝ) := unitCube_zero_le i' k
    exact unitCube_eq_one_iff.mpr (by linarith)
  have hB' : ∀ k ∈ B', i k = 0 := by
    intro k hk
    have hNk : N k = -1 := (Finset.mem_filter.mp hk).2
    have hk_eq := h k
    rw [hNk, Int.cast_neg, Int.cast_one] at hk_eq
    have hi0 : (0 : ℝ) ≤ (i k : ℝ) := unitCube_zero_le i k
    have hi'1 : (i' k : ℝ) ≤ 1 := unitCube_le_one i' k
    exact unitCube_eq_zero_iff.mpr (by linarith)
  have hN_eq : N = signedIndicator A' B' := by
    ext k
    rcases hN_bounds k with h1 | hm1 | h0
    · simp [A', B', h1]
    · simp [A', B', hm1]
    · simp [A', B', h0]
  refine ⟨A', B', hA', hB', hN_eq, ?_⟩
  ext k
  have hk_add := cubeFlip_add_signedIndicator hA' hB' k
  have hk_eq := h k
  rw [hN_eq] at hk_eq
  linarith

end BoundaryFlips

/-! ### 4. Equivalence relation $h$ on $\beta(\mathbb{Z}^n) \times \mathbb{I}^n$ -/

section AmbitQuotient

/-- The boundary-identification equivalence relation $h$ on $\beta(\mathbb{Z}^n) \times
\mathbb{I}^n$, relating $(p, \vec{i})$ and $(p', \vec{i}')$ when $p' = h_N(p)$ and
$i_k = i'_k + N_k$ for some $N \in \mathbb{Z}^n$. -/
@[expose] def ambitRel (n : ℕ) (a b : StoneCech (Fin n → ℤ) × UnitCube n) : Prop :=
  ∃ N : Fin n → ℤ, b.1 = stoneCechShift N a.1 ∧
    ∀ k : Fin n, (a.2 k : ℝ) = (b.2 k : ℝ) + (N k : ℝ)

/-- Definitional unfolding of `ambitRel`. -/
theorem ambitRel_def (n : ℕ) (a b : StoneCech (Fin n → ℤ) × UnitCube n) :
    ambitRel n a b ↔ ∃ N : Fin n → ℤ, b.1 = stoneCechShift N a.1 ∧
      ∀ k : Fin n, (a.2 k : ℝ) = (b.2 k : ℝ) + (N k : ℝ) :=
  Iff.rfl

/-- `ambitRel n` is an equivalence relation on $\beta(\mathbb{Z}^n) \times \mathbb{I}^n$. -/
theorem equivalence_ambitRel (n : ℕ) : Equivalence (ambitRel n) where
  refl a := ⟨0, by simp, fun k ↦ by simp⟩
  symm {a b} := by
    rintro ⟨N, h1, h2⟩
    refine ⟨-N, ?_, fun k ↦ ?_⟩
    · rw [h1, stoneCechShift_neg_self]
    · have hk := h2 k
      simp only [Pi.neg_apply, Int.cast_neg]
      linarith
  trans {a b c} := by
    rintro ⟨N₁, h1, h2⟩ ⟨N₂, g1, g2⟩
    refine ⟨N₂ + N₁, ?_, fun k ↦ ?_⟩
    · rw [g1, h1, stoneCechShift_add]
    · have hk₁ := h2 k
      have hk₂ := g2 k
      simp only [Pi.add_apply, Int.cast_add]
      linarith

/-- The setoid on $\beta(\mathbb{Z}^n) \times \mathbb{I}^n$ induced by `ambitRel n`. -/
@[expose] def ambitSetoid (n : ℕ) : Setoid (StoneCech (Fin n → ℤ) × UnitCube n) where
  r := ambitRel n
  iseqv := equivalence_ambitRel n

/-- The quotient space $(\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h$ modeling the phase space of the
universal ambit of $\mathbb{R}^n$. -/
abbrev AmbitQuotient (n : ℕ) : Type :=
  Quotient (ambitSetoid n)

/-- Canonical quotient projection $[(p, \vec{i})]_h \in
(\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h$. -/
@[expose] def ambitQuotMk {n : ℕ} (p : StoneCech (Fin n → ℤ))
    (i : UnitCube n) : AmbitQuotient n :=
  Quotient.mk (ambitSetoid n) (p, i)

/-- Definitional unfolding of `ambitQuotMk`. -/
theorem ambitQuotMk_def {n : ℕ} (p : StoneCech (Fin n → ℤ))
    (i : UnitCube n) :
    ambitQuotMk p i = Quotient.mk (ambitSetoid n) (p, i) := rfl

/-- Shifting the Stone--Čech coordinate by $N$ and shifting the cube coordinate by $-N$
leaves the quotient class $[(p, \vec{i})]_h$ unchanged. -/
theorem ambitQuotMk_stoneCechShift_of_eq_add {n : ℕ} (p : StoneCech (Fin n → ℤ))
    {i i' : UnitCube n} {N : Fin n → ℤ}
    (h : ∀ k : Fin n, (i k : ℝ) = (i' k : ℝ) + (N k : ℝ)) :
    ambitQuotMk (stoneCechShift N p) i' = ambitQuotMk p i :=
  Quotient.sound ((equivalence_ambitRel n).symm ⟨N, rfl, h⟩)

/-- Exact characterization of quotient equality $[(p', \vec{i}')]_h = [(p, \vec{i})]_h$ via
boundary flips $\psi_{A' \cup B'}$ and signed indicators $1'_{A', B'}$. -/
theorem ambitQuotMk_eq_iff {n : ℕ} (p p' : StoneCech (Fin n → ℤ)) (i i' : UnitCube n) :
    ambitQuotMk p' i' = ambitQuotMk p i ↔
      ∃ A' B' : Finset (Fin n),
        (∀ k ∈ A', i k = 1) ∧
        (∀ k ∈ B', i k = 0) ∧
        p' = stoneCechShift (signedIndicator A' B') p ∧
        i' = cubeFlip (A' ∪ B') i := by
  rw [ambitQuotMk_def, ambitQuotMk_def, Quotient.eq]
  change ambitRel n (p', i') (p, i) ↔ _
  constructor
  · intro hrel
    obtain ⟨N, h1, h2⟩ := (equivalence_ambitRel n).symm hrel
    obtain ⟨A', B', hA', hB', rfl, hi'⟩ := exists_signedIndicator_cubeFlip_of_eq_add h2
    exact ⟨A', B', hA', hB', h1, hi'⟩
  · rintro ⟨A', B', hA', hB', rfl, rfl⟩
    exact Quotient.exact <| ambitQuotMk_stoneCechShift_of_eq_add p fun k ↦
      (cubeFlip_add_signedIndicator hA' hB' k).symm

/-- The graph of `ambitRel n` is closed in
$(\beta(\mathbb{Z}^n) \times \mathbb{I}^n)^2$. -/
theorem isClosed_ambitRel (n : ℕ) :
    IsClosed {ab : (StoneCech (Fin n → ℤ) × UnitCube n) × (StoneCech (Fin n → ℤ) × UnitCube n) |
      ambitRel n ab.1 ab.2} := by
  let coeffSet : Finset ℤ := {-1, 0, 1}
  let box : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n ↦ coeffSet
  have h_eq : {ab : (StoneCech (Fin n → ℤ) × UnitCube n) × (StoneCech (Fin n → ℤ) × UnitCube n) |
      ambitRel n ab.1 ab.2} =
      ⋃ N ∈ box, ({ab | ab.2.1 = stoneCechShift N ab.1.1} ∩
        ⋂ k : Fin n, {ab | (ab.1.2 k : ℝ) = (ab.2.2 k : ℝ) + (N k : ℝ)}) := by
    ext ⟨a, b⟩
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨N, h1, h2⟩
      refine ⟨N, ?_, h1, h2⟩
      rw [Fintype.mem_piFinset]
      intro k
      have hk := h2 k
      have ha0 : (0 : ℝ) ≤ (a.2 k : ℝ) := unitCube_zero_le a.2 k
      have ha1 : (a.2 k : ℝ) ≤ 1 := unitCube_le_one a.2 k
      have hb0 : (0 : ℝ) ≤ (b.2 k : ℝ) := unitCube_zero_le b.2 k
      have hb1 : (b.2 k : ℝ) ≤ 1 := unitCube_le_one b.2 k
      have hleZ : N k ≤ 1 := by exact_mod_cast (show (N k : ℝ) ≤ 1 by linarith)
      have hgeZ : (-1 : ℤ) ≤ N k := by exact_mod_cast (show (-1 : ℝ) ≤ (N k : ℝ) by linarith)
      simp only [coeffSet, Finset.mem_insert, Finset.mem_singleton]
      omega
    · rintro ⟨N, _, h1, h2⟩
      exact ⟨N, h1, h2⟩
  rw [h_eq]
  refine box.finite_toSet.isClosed_biUnion fun N _ ↦ IsClosed.inter ?_ (isClosed_iInter fun k ↦ ?_)
  · exact isClosed_eq (continuous_fst.comp continuous_snd)
      ((continuous_stoneCechShift N).comp (continuous_fst.comp continuous_fst))
  · refine isClosed_eq ?_ ?_
    · exact continuous_subtype_val.comp
        ((continuous_apply k).comp (continuous_snd.comp continuous_fst))
    · exact (continuous_subtype_val.comp
        ((continuous_apply k).comp (continuous_snd.comp continuous_snd))).add continuous_const

instance instT2SpaceAmbitQuotient (n : ℕ) : T2Space (AmbitQuotient n) := by
  let X := StoneCech (Fin n → ℤ) × UnitCube n
  let q : X → AmbitQuotient n := Quotient.mk (ambitSetoid n)
  let R : Set (X × X) := {ab : X × X | ambitRel n ab.1 ab.2}
  have hR_closed : IsClosed R := isClosed_ambitRel n
  have hfib_closed : ∀ y : AmbitQuotient n, IsClosed (q ⁻¹' {y}) := by
    intro y
    obtain ⟨x₀, rfl⟩ := Quotient.exists_rep y
    have hpre : q ⁻¹' {q x₀} = (fun x : X ↦ (x₀, x)) ⁻¹' R := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h ↦ (equivalence_ambitRel n).symm (Quotient.exact h),
        fun h ↦ Quotient.sound ((equivalence_ambitRel n).symm h)⟩
    rw [hpre]
    exact hR_closed.preimage (continuous_const.prodMk continuous_id)
  have : NormalSpace X := NormalSpace.of_compactSpace_r1Space
  refine ⟨fun {y₁ y₂} hne ↦ ?_⟩
  have hdisj : Disjoint (q ⁻¹' {y₁}) (q ⁻¹' {y₂}) := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact hne (hx₁.symm.trans hx₂)
  obtain ⟨U₁, U₂, hU₁, hU₂, hsub₁, hsub₂, hUdisj⟩ :=
    normal_separation (hfib_closed y₁) (hfib_closed y₂) hdisj
  have hsat_open : ∀ U : Set X, IsOpen U → IsOpen {y : AmbitQuotient n | q ⁻¹' {y} ⊆ U} := by
    intro U hU
    dsimp only [q]
    rw [← (isQuotientMap_quotient_mk' (s := ambitSetoid n)).isOpen_preimage,
      ← isClosed_compl_iff]
    have hcompl_eq :
        (Quotient.mk (ambitSetoid n) ⁻¹'
          {y : AmbitQuotient n | q ⁻¹' {y} ⊆ U})ᶜ =
        Prod.fst '' (R ∩ (Set.univ ×ˢ Uᶜ)) := by
      ext x
      simp only [q, R, Set.mem_compl_iff, Set.mem_preimage, mem_ofPred_eq, Set.not_subset,
        Set.mem_singleton_iff, Set.mem_image, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ,
        true_and]
      constructor
      · rintro ⟨x', hqx', hx'U⟩
        exact ⟨(x, x'), ⟨(equivalence_ambitRel n).symm (Quotient.exact hqx'), hx'U⟩, rfl⟩
      · rintro ⟨⟨a, x'⟩, ⟨hrel, hx'U⟩, rfl⟩
        exact ⟨x', Quotient.sound ((equivalence_ambitRel n).symm hrel), hx'U⟩
    change IsClosed ((Quotient.mk (ambitSetoid n) ⁻¹'
      {y : AmbitQuotient n | q ⁻¹' {y} ⊆ U})ᶜ)
    rw [hcompl_eq]
    have hcomp : IsCompact (R ∩ (Set.univ ×ˢ Uᶜ)) :=
      (isCompact_univ.prod hU.isClosed_compl.isCompact).inter_left hR_closed
    exact (hcomp.image continuous_fst).isClosed
  refine ⟨{y | q ⁻¹' {y} ⊆ U₁}, {y | q ⁻¹' {y} ⊆ U₂},
    hsat_open U₁ hU₁, hsat_open U₂ hU₂, hsub₁, hsub₂, ?_⟩
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  obtain ⟨x, rfl⟩ := Quotient.exists_rep y
  exact Set.disjoint_left.mp hUdisj (hy₁ rfl) (hy₂ rfl)

/-- The quotient projection $\beta(\mathbb{Z}^n) \times \mathbb{I}^n \to
(\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h$ is a topological quotient map. -/
theorem isQuotientMap_ambitQuotMk (n : ℕ) :
    Topology.IsQuotientMap
      (fun x : StoneCech (Fin n → ℤ) × UnitCube n ↦ ambitQuotMk x.1 x.2) :=
  isQuotientMap_quotient_mk'

/-- The quotient projection $\beta(\mathbb{Z}^n) \times \mathbb{I}^n \to
(\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h$ is a closed map. -/
theorem isClosedMap_ambitQuotMk (n : ℕ) :
    IsClosedMap (fun x : StoneCech (Fin n → ℤ) × UnitCube n ↦ ambitQuotMk x.1 x.2) :=
  (continuous_quotient_mk').isClosedMap

end AmbitQuotient

/-! ### 5. Discrete grid quotient $(\mathbb{Z}^n \times \mathbb{I}^n)/h \simeq_{\mathrm{t}}
$\mathbb{R}^n$ -/

section GridQuotient

/-- The discrete grid boundary-identification relation $h$ on $\mathbb{Z}^n \times \mathbb{I}^n$,
relating $(\vec{z}, \vec{i})$ and $(\vec{z}', \vec{i}')$ when $\vec{z}' = \vec{z} + N$ and
$i_k = i'_k + N_k$ for some $N \in \mathbb{Z}^n$. -/
@[expose] def gridRel (n : ℕ) (a b : (Fin n → ℤ) × UnitCube n) : Prop :=
  ∃ N : Fin n → ℤ, b.1 = a.1 + N ∧
    ∀ k : Fin n, (a.2 k : ℝ) = (b.2 k : ℝ) + (N k : ℝ)

/-- Definitional unfolding of `gridRel`. -/
theorem gridRel_def (n : ℕ) (a b : (Fin n → ℤ) × UnitCube n) :
    gridRel n a b ↔ ∃ N : Fin n → ℤ, b.1 = a.1 + N ∧
      ∀ k : Fin n, (a.2 k : ℝ) = (b.2 k : ℝ) + (N k : ℝ) :=
  Iff.rfl

/-- `gridRel n` is an equivalence relation on $\mathbb{Z}^n \times \mathbb{I}^n$. -/
theorem equivalence_gridRel (n : ℕ) : Equivalence (gridRel n) where
  refl a := ⟨0, by simp, fun k ↦ by simp⟩
  symm {a b} := by
    rintro ⟨N, h1, h2⟩
    refine ⟨-N, ?_, fun k ↦ ?_⟩
    · rw [h1, add_neg_cancel_right]
    · have hk := h2 k
      simp only [Pi.neg_apply, Int.cast_neg]
      linarith
  trans {a b c} := by
    rintro ⟨N₁, h1, h2⟩ ⟨N₂, g1, g2⟩
    refine ⟨N₂ + N₁, ?_, fun k ↦ ?_⟩
    · rw [g1, h1]
      ext k
      simp only [Pi.add_apply]
      omega
    · have hk₁ := h2 k
      have hk₂ := g2 k
      simp only [Pi.add_apply, Int.cast_add]
      linarith

/-- The setoid on $\mathbb{Z}^n \times \mathbb{I}^n$ induced by `gridRel n`. -/
@[expose] def gridSetoid (n : ℕ) : Setoid ((Fin n → ℤ) × UnitCube n) where
  r := gridRel n
  iseqv := equivalence_gridRel n

/-- The discrete grid quotient $(\mathbb{Z}^n \times \mathbb{I}^n)/h$. -/
abbrev GridQuotient (n : ℕ) : Type :=
  Quotient (gridSetoid n)

/-- Canonical quotient projection $[(\vec{z}, \vec{i})]_h \in (\mathbb{Z}^n \times \mathbb{I}^n)/h$.
-/
@[expose] def gridQuotMk {n : ℕ} (z : Fin n → ℤ) (i : UnitCube n) : GridQuotient n :=
  Quotient.mk (gridSetoid n) (z, i)

/-- Definitional unfolding of `gridQuotMk`. -/
theorem gridQuotMk_def {n : ℕ} (z : Fin n → ℤ) (i : UnitCube n) :
    gridQuotMk z i = Quotient.mk (gridSetoid n) (z, i) := rfl

/-- The addition map $(\vec{z}, \vec{i}) \mapsto \vec{z} + \vec{i}$ from
$\mathbb{Z}^n \times \mathbb{I}^n$ to $\mathbb{R}^n$. -/
@[expose] def gridToRn {n : ℕ} (a : (Fin n → ℤ) × UnitCube n) : Fin n → ℝ :=
  fun k ↦ (a.1 k : ℝ) + (a.2 k : ℝ)

/-- Definitional unfolding of `gridToRn`. -/
theorem gridToRn_def {n : ℕ} (a : (Fin n → ℤ) × UnitCube n) :
    gridToRn a = fun k ↦ (a.1 k : ℝ) + (a.2 k : ℝ) := rfl

@[simp]
theorem gridToRn_apply {n : ℕ} (a : (Fin n → ℤ) × UnitCube n) (k : Fin n) :
    gridToRn a k = (a.1 k : ℝ) + (a.2 k : ℝ) := rfl

/-- `gridToRn` is continuous. -/
@[continuity, fun_prop]
theorem continuous_gridToRn (n : ℕ) : Continuous (gridToRn (n := n)) := by
  refine continuous_pi fun k ↦ ?_
  exact ((continuous_of_discreteTopology (f := fun z : Fin n → ℤ ↦ (z k : ℝ))).comp
    continuous_fst).add (continuous_subtype_val.comp ((continuous_apply k).comp continuous_snd))

/-- Fibers of `gridToRn` coincide exactly with `gridRel n` equivalence classes. -/
theorem gridToRn_eq_iff {n : ℕ} (a b : (Fin n → ℤ) × UnitCube n) :
    gridToRn a = gridToRn b ↔ gridRel n a b := by
  constructor
  · intro h
    refine ⟨b.1 - a.1, (add_sub_cancel a.1 b.1).symm, fun k ↦ ?_⟩
    have hk := congrFun h k
    simp only [gridToRn_apply, Pi.sub_apply, Int.cast_sub] at hk ⊢
    linarith
  · rintro ⟨N, h1, h2⟩
    ext k
    have hk1 : (b.1 k : ℝ) = (a.1 k : ℝ) + (N k : ℝ) := by
      have := congrFun h1 k
      simp only [Pi.add_apply] at this
      exact_mod_cast this
    have hk2 := h2 k
    simp only [gridToRn_apply]
    linarith

/-- `gridToRn` is surjective onto $\mathbb{R}^n$, realized by splitting each coordinate into its
integer floor and fractional part. -/
theorem surjective_gridToRn (n : ℕ) : Function.Surjective (gridToRn (n := n)) := by
  intro x
  refine ⟨⟨fun k ↦ ⌊x k⌋, fun k ↦ ⟨Int.fract (x k), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩,
    ?_⟩
  ext k
  exact Int.floor_add_fract (x k)

/-- `gridToRn` is a closed map from $\mathbb{Z}^n \times \mathbb{I}^n$ to $\mathbb{R}^n$. -/
theorem isClosedMap_gridToRn (n : ℕ) : IsClosedMap (gridToRn (n := n)) := by
  intro F hF
  rw [← closure_subset_iff_isClosed]
  intro x hx
  let a : Fin n → ℝ := fun k ↦ x k - 1
  let b : Fin n → ℝ := fun k ↦ x k + 1
  let K : Set (Fin n → ℝ) := Set.univ.pi fun k ↦ Set.Icc (a k) (b k)
  let S : Finset (Fin n → ℤ) := Fintype.piFinset fun k ↦ Finset.Icc ⌈a k - 1⌉ ⌊b k⌋
  let G : Set (Fin n → ℝ) :=
    ⋃ z ∈ S, gridToRn '' (F ∩ ({z} ×ˢ (Set.univ : Set (UnitCube n))))
  have hK_nhds : K ∈ 𝓝 x :=
    set_pi_mem_nhds Set.finite_univ fun k _ ↦ Icc_mem_nhds (by linarith) (by linarith)
  have hG_closed : IsClosed G := by
    refine S.finite_toSet.isClosed_biUnion fun z _ ↦ ?_
    have hcomp : IsCompact (F ∩ ({z} ×ˢ (Set.univ : Set (UnitCube n)))) :=
      (isCompact_singleton.prod isCompact_univ).inter_left hF
    exact (hcomp.image (continuous_gridToRn n)).isClosed
  have hG_sub : G ⊆ gridToRn '' F :=
    Set.iUnion₂_subset fun _ _ ↦ Set.image_mono Set.inter_subset_left
  have hFK_sub : (gridToRn '' F) ∩ K ⊆ G := by
    rintro y ⟨⟨⟨z, i⟩, hziF, rfl⟩, hyK⟩
    have hzS : z ∈ S := by
      rw [Fintype.mem_piFinset]
      intro k
      have hyk := hyK k (Set.mem_univ k)
      simp only [gridToRn_apply, Set.mem_Icc] at hyk
      have hi0 : (0 : ℝ) ≤ (i k : ℝ) := unitCube_zero_le i k
      have hi1 : (i k : ℝ) ≤ 1 := unitCube_le_one i k
      rw [Finset.mem_Icc]
      exact ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩
    refine Set.mem_biUnion hzS ?_
    exact ⟨⟨z, i⟩, ⟨hziF, Set.mem_singleton z, Set.mem_univ i⟩, rfl⟩
  have hxG : x ∈ G := by
    rw [← hG_closed.closure_eq, mem_closure_iff_nhds]
    intro U hU
    obtain ⟨y, hyUK, hyF⟩ := mem_closure_iff_nhds.mp hx (U ∩ K) (Filter.inter_mem hU hK_nhds)
    exact ⟨y, hyUK.1, hFK_sub ⟨hyF, hyUK.2⟩⟩
  exact hG_sub hxG

/-- `gridToRn` is a topological quotient map onto $\mathbb{R}^n$. -/
theorem isQuotientMap_gridToRn (n : ℕ) : Topology.IsQuotientMap (gridToRn (n := n)) :=
  (isClosedMap_gridToRn n).isQuotientMap (continuous_gridToRn n) (surjective_gridToRn n)

/-- Homeomorphism $(\mathbb{Z}^n \times \mathbb{I}^n)/h \simeq_{\mathrm{t}} \mathbb{R}^n$
identifying the discrete grid quotient with Euclidean space $\mathbb{R}^n$. -/
@[expose] noncomputable def gridQuotientHomeomorphRn (n : ℕ) : GridQuotient n ≃ₜ (Fin n → ℝ) := by
  let toFun : GridQuotient n → (Fin n → ℝ) :=
    Quotient.lift gridToRn fun a b hab ↦ (gridToRn_eq_iff a b).mpr hab
  have hbij : Function.Bijective toFun := by
    refine ⟨?_, ?_⟩
    · intro q₁ q₂ h
      refine Quotient.inductionOn₂ q₁ q₂ (fun a b h' ↦ ?_) h
      exact Quotient.sound ((gridToRn_eq_iff a b).mp h')
    · intro x
      obtain ⟨a, ha⟩ := surjective_gridToRn n x
      exact ⟨Quotient.mk (gridSetoid n) a, ha⟩
  let e : GridQuotient n ≃ (Fin n → ℝ) := Equiv.ofBijective toFun hbij
  have hcont : Continuous e :=
    (isQuotientMap_quotient_mk').continuous_iff.mpr (continuous_gridToRn n)
  have hclosed : IsClosedMap e := by
    intro C hC
    have hpre : IsClosed ((Quotient.mk (gridSetoid n)) ⁻¹' C) :=
      hC.preimage continuous_quotient_mk'
    have himg : e '' C = gridToRn '' ((Quotient.mk (gridSetoid n)) ⁻¹' C) := by
      ext x
      constructor
      · rintro ⟨q, hqC, rfl⟩
        obtain ⟨a, rfl⟩ := Quotient.exists_rep q
        exact ⟨a, hqC, rfl⟩
      · rintro ⟨a, haC, rfl⟩
        exact ⟨Quotient.mk (gridSetoid n) a, haC, rfl⟩
    rw [himg]
    exact isClosedMap_gridToRn n _ hpre
  exact
    { toEquiv := e
      continuous_toFun := hcont
      continuous_invFun := continuous_iff_isClosed.mpr fun C hC ↦ by
        change IsClosed (e.symm ⁻¹' C)
        rw [← e.image_eq_preimage_symm]
        exact hclosed C hC }

@[simp]
theorem gridQuotientHomeomorphRn_mk {n : ℕ} (z : Fin n → ℤ) (i : UnitCube n) :
    gridQuotientHomeomorphRn n (gridQuotMk z i) = gridToRn (z, i) := rfl

@[simp]
theorem gridQuotientHomeomorphRn_symm_gridToRn {n : ℕ} (z : Fin n → ℤ) (i : UnitCube n) :
    (gridQuotientHomeomorphRn n).symm (gridToRn (z, i)) = gridQuotMk z i :=
  (gridQuotientHomeomorphRn n).symm_apply_apply (gridQuotMk z i)

/-- Canonical continuous map $(\mathbb{Z}^n \times \mathbb{I}^n)/h \to
(\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h$ induced by $\eta_{\mathbb{Z}^n} \times \mathrm{id}$.
-/
@[expose] noncomputable def gridQuotientToAmbitQuotient (n : ℕ) :
    GridQuotient n → AmbitQuotient n :=
  Quotient.lift (fun a : (Fin n → ℤ) × UnitCube n ↦ ambitQuotMk (stoneCechUnit a.1) a.2)
    fun a b hab ↦ by
      obtain ⟨N, h1, h2⟩ := hab
      apply Quotient.sound
      refine ⟨N, ?_, h2⟩
      simp [h1, intShift]

@[simp]
theorem gridQuotientToAmbitQuotient_mk {n : ℕ} (z : Fin n → ℤ) (i : UnitCube n) :
    gridQuotientToAmbitQuotient n (gridQuotMk z i) = ambitQuotMk (stoneCechUnit z) i := rfl

/-- `gridQuotientToAmbitQuotient` is continuous. -/
@[continuity, fun_prop]
theorem continuous_gridQuotientToAmbitQuotient (n : ℕ) :
    Continuous (gridQuotientToAmbitQuotient n) := by
  rw [(isQuotientMap_quotient_mk').continuous_iff]
  exact continuous_quotient_mk'.comp
    ((continuous_stoneCechUnit.comp continuous_fst).prodMk continuous_snd)

end GridQuotient

end Papers.arxiv_2211_16413
