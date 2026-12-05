module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Greferath, Cornelia Roessing, "Group
   testing via residuation and partial geometries", arXiv:2202.05876 (v1),
   https://arxiv.org/abs/2202.05876. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semimodule.Boolean
public import Mathlib.Data.Matrix.Mul
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Order.CompleteBooleanAlgebra

/-!
# Linear Algebra and Hamming Metric on the Boolean Semifield

Formalizes Section 2.1 ("Linear Algebra on the Boolean Semifield") and Figure 1 (`\label{d2op}`)
of Greferath–Rössing (`arXiv:2202.05876v1`) on the canonical Boolean semifield `BoolSemifield`:

1. Boolean algebra and complete Boolean algebra structures on `BoolSemifield` and vector spaces
   `ι → BoolSemifield`, De Morgan's laws, order characterization `x ≤ y ↔ y = x + y`, and
   `BoolSemifield`-semimodule expansion into standard basis vectors.
2. Linear independence `IsBoolLinearIndep` over `BoolSemifield` (`b i ≰ ⨆ j ≠ i, b j`).
3. Hamming weight `hammingNorm`, Hamming distance `hammingDist`, the identity
   `δ(x, y) = w(x + y) - w(x * y)`, and Hamming balls `hammingBall`.

## Main declarations

- `Papers.arxiv_2202_05876.instBooleanAlgebraBoolSemifield`,
  `Papers.arxiv_2202_05876.instCompleteBooleanAlgebraBoolSemifield`: Boolean and complete
  Boolean algebra structures on `BoolSemifield`.
- `boolSemifield_mul_le_left`, `boolSemifield_mul_le_right`, `boolSemifield_le_add_left`,
  `boolSemifield_le_add_right`, `le_sum_of_mem`, `sum_le_iff`: basic order and finite-sum
  monotonicity lemmas on `BoolSemifield` and `ι → BoolSemifield`.
- `Papers.arxiv_2202_05876.IsBoolLinearIndep`: linear independence of a family of Boolean
  vectors.
- `hammingNorm_eq_card_eq_one`, `hammingNorm_eq_hammingDist_zero`,
  `Papers.arxiv_2202_05876.hammingDist_eq_hammingNorm_add_sub_mul`: Hamming weight
  characterizations and the identity `δ(x, y) = w(x + y) - w(x * y)`.
- `Papers.arxiv_2202_05876.hammingBall`: Hamming disk `B_δ(x, d)`.

## Source correspondence

- `gref-roessing.tex` (`arXiv:2202.05876v1`, Section 2.1,
  Figure 1 `\label{d2op}`): Boolean semifield operations, `BoolSemifield`-semimodule structure,
  Boolean algebra on $\mathbb{B}_2^n$, linear independence, Hamming weight and distance, and
  Hamming disks.
-/

@[expose] public section

namespace Papers.arxiv_2202_05876

/-! ### Boolean Algebra and Complete Lattice on `BoolSemifield` -/

/-- Boolean algebra structure on `BoolSemifield`, extending its existing `DistribLattice`,
`OrderTop`, and `OrderBot` instances with `xᶜ = ⟨!x.val⟩`. -/
scoped instance (priority := 100) instBooleanAlgebraBoolSemifield :
    BooleanAlgebra BoolSemifield where
  __ := (inferInstance : DistribLattice BoolSemifield)
  bot := 0
  top := 1
  bot_le x := Bool.false_le x.val
  le_top x := Bool.le_true x.val
  compl x := ⟨!x.val⟩
  inf_compl_le_bot x := by cases x with | mk b => cases b <;> decide
  top_le_sup_compl x := by cases x with | mk b => cases b <;> decide

/-- Complete Boolean algebra structure on `BoolSemifield`, extending
`instBooleanAlgebraBoolSemifield`. -/
noncomputable scoped instance (priority := 50) instCompleteBooleanAlgebraBoolSemifield :
    CompleteBooleanAlgebra BoolSemifield where
  __ := instBooleanAlgebraBoolSemifield
  sSup S := @ite BoolSemifield ((1 : BoolSemifield) ∈ S) (Classical.propDecidable _) 1 0
  sInf S := @ite BoolSemifield ((0 : BoolSemifield) ∈ S) (Classical.propDecidable _) 0 1
  isLUB_sSup S := by
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · split_ifs with h1
      · exact le_top
      · rcases BoolSemifield.eq_zero_or_eq_one x with rfl | rfl
        · exact le_rfl
        · exact absurd hx h1
    · split_ifs with h1
      · exact hx h1
      · exact bot_le
  isGLB_sInf S := by
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · split_ifs with h0
      · exact bot_le
      · rcases BoolSemifield.eq_zero_or_eq_one x with rfl | rfl
        · exact absurd hx h0
        · exact le_rfl
    · split_ifs with h0
      · exact hx h0
      · exact le_top

section ScalarLaws

/-- In `BoolSemifield`, `⊥ = 0`. -/
@[simp, grind =]
theorem boolSemifield_bot_eq_zero : (⊥ : BoolSemifield) = 0 := rfl

/-- In `BoolSemifield`, `⊤ = 1`. -/
@[simp, grind =]
theorem boolSemifield_top_eq_one : (⊤ : BoolSemifield) = 1 := rfl

/-- In `BoolSemifield`, `0ᶜ = 1`. -/
@[simp, grind =]
theorem boolSemifield_compl_zero : (0 : BoolSemifield)ᶜ = 1 := rfl

/-- In `BoolSemifield`, `1ᶜ = 0`. -/
@[simp, grind =]
theorem boolSemifield_compl_one : (1 : BoolSemifield)ᶜ = 0 := rfl

/-- On `BoolSemifield`, addition coincides with lattice join `⊔`. -/
theorem boolSemifield_add_eq_sup (x y : BoolSemifield) : x + y = x ⊔ y := by
  cases x with | mk a => cases y with | mk b => cases a <;> cases b <;> decide

/-- On `BoolSemifield`, multiplication coincides with lattice meet `⊓`. -/
theorem boolSemifield_mul_eq_inf (x y : BoolSemifield) : x * y = x ⊓ y := by
  cases x with | mk a => cases y with | mk b => cases a <;> cases b <;> decide

/-- Order on `BoolSemifield` satisfies `x ≤ y ↔ y = x + y`. -/
theorem boolSemifield_le_iff_add_eq (x y : BoolSemifield) : x ≤ y ↔ y = x + y := by
  cases x with | mk a => cases y with | mk b => cases a <;> cases b <;> decide

/-- De Morgan's law for addition on `BoolSemifield`: `(x + y)ᶜ = xᶜ * yᶜ`. -/
@[simp]
theorem boolSemifield_compl_add (x y : BoolSemifield) : (x + y)ᶜ = xᶜ * yᶜ := by
  cases x with | mk a => cases y with | mk b => cases a <;> cases b <;> decide

/-- De Morgan's law for multiplication on `BoolSemifield`: `(x * y)ᶜ = xᶜ + yᶜ`. -/
@[simp]
theorem boolSemifield_compl_mul (x y : BoolSemifield) : (x * y)ᶜ = xᶜ + yᶜ := by
  cases x with | mk a => cases y with | mk b => cases a <;> cases b <;> decide

/-- Every element `x : BoolSemifield` satisfies `xᶜ + x = 1`. -/
@[simp]
theorem boolSemifield_compl_add_self (x : BoolSemifield) : xᶜ + x = 1 := by
  cases x with | mk b => cases b <;> decide

/-- Every element `x : BoolSemifield` satisfies `x + xᶜ = 1`. -/
@[simp]
theorem boolSemifield_add_compl_self (x : BoolSemifield) : x + xᶜ = 1 := by
  cases x with | mk b => cases b <;> decide

/-- Every element `x : BoolSemifield` satisfies `xᶜ * x = 0`. -/
@[simp]
theorem boolSemifield_compl_mul_self (x : BoolSemifield) : xᶜ * x = 0 := by
  cases x with | mk b => cases b <;> decide

/-- Every element `x : BoolSemifield` satisfies `x * xᶜ = 0`. -/
@[simp]
theorem boolSemifield_mul_compl_self (x : BoolSemifield) : x * xᶜ = 0 := by
  cases x with | mk b => cases b <;> decide

/-- `x * y ≤ x` in `BoolSemifield`. -/
theorem boolSemifield_mul_le_left (x y : BoolSemifield) : x * y ≤ x := by
  rw [boolSemifield_mul_eq_inf]; exact inf_le_left

/-- `x * y ≤ y` in `BoolSemifield`. -/
theorem boolSemifield_mul_le_right (x y : BoolSemifield) : x * y ≤ y := by
  rw [boolSemifield_mul_eq_inf]; exact inf_le_right

/-- `x ≤ x + y` in `BoolSemifield`. -/
theorem boolSemifield_le_add_left (x y : BoolSemifield) : x ≤ x + y := by
  rw [boolSemifield_add_eq_sup]; exact le_sup_left

/-- `y ≤ x + y` in `BoolSemifield`. -/
theorem boolSemifield_le_add_right (x y : BoolSemifield) : y ≤ x + y := by
  rw [boolSemifield_add_eq_sup]; exact le_sup_right

/-- `x ≤ 1` in `BoolSemifield`. -/
@[simp]
theorem boolSemifield_le_one (x : BoolSemifield) : x ≤ (1 : BoolSemifield) :=
  le_top (a := x)

end ScalarLaws

/-! ### Boolean Algebra and Semimodule Structure on `ι → BoolSemifield` -/

section VectorLaws

variable {ι κ : Type*}

/-- Componentwise addition on `ι → BoolSemifield` equals lattice join `⊔`. -/
theorem pi_add_eq_sup (x y : ι → BoolSemifield) : x + y = x ⊔ y :=
  funext fun i ↦ boolSemifield_add_eq_sup (x i) (y i)

/-- Componentwise multiplication on `ι → BoolSemifield` equals lattice meet `⊓`. -/
theorem pi_mul_eq_inf (x y : ι → BoolSemifield) : x * y = x ⊓ y :=
  funext fun i ↦ boolSemifield_mul_eq_inf (x i) (y i)

/-- In `ι → BoolSemifield`, `⊥ = 0`. -/
@[simp]
theorem pi_bot_eq_zero : (⊥ : ι → BoolSemifield) = 0 := rfl

/-- In `ι → BoolSemifield`, `⊤ = 1`. -/
@[simp]
theorem pi_top_eq_one : (⊤ : ι → BoolSemifield) = 1 := rfl

/-- Componentwise order characterization `x ≤ y ↔ y = x + y` in `ι → BoolSemifield`. -/
theorem pi_le_iff_add_eq (x y : ι → BoolSemifield) : x ≤ y ↔ y = x + y := by
  simp_rw [funext_iff, Pi.le_def, Pi.add_apply, boolSemifield_le_iff_add_eq]

/-- De Morgan's law on `ι → BoolSemifield`: `(x + y)ᶜ = xᶜ * yᶜ`. -/
@[simp]
theorem pi_compl_add (x y : ι → BoolSemifield) : (x + y)ᶜ = xᶜ * yᶜ :=
  funext fun i ↦ boolSemifield_compl_add (x i) (y i)

/-- De Morgan's law on `ι → BoolSemifield`: `(x * y)ᶜ = xᶜ + yᶜ`. -/
@[simp]
theorem pi_compl_mul (x y : ι → BoolSemifield) : (x * y)ᶜ = xᶜ + yᶜ :=
  funext fun i ↦ boolSemifield_compl_mul (x i) (y i)

/-- De Morgan's law for finite sums on `ι → BoolSemifield`:
`(∑ j ∈ s, f j)ᶜ = ∏ j ∈ s, (f j)ᶜ`. -/
theorem pi_compl_sum (s : Finset κ) (f : κ → ι → BoolSemifield) :
    (∑ j ∈ s, f j)ᶜ = ∏ j ∈ s, (f j)ᶜ := by
  classical
  induction s using Finset.induction_on with
  | empty => ext i; simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, pi_compl_add, ih, Finset.prod_insert ha]

/-- Finite sums in `BoolSemifield` coincide with finite suprema `s.sup f`. -/
theorem boolSemifield_sum_eq_sup {κ : Type*} (s : Finset κ) (f : κ → BoolSemifield) :
    ∑ j ∈ s, f j = s.sup f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert, boolSemifield_add_eq_sup, ih]

/-- Finite sums on `ι → BoolSemifield` coincide with finite suprema `s.sup f`. -/
theorem pi_sum_eq_sup (s : Finset κ) (f : κ → ι → BoolSemifield) :
    ∑ j ∈ s, f j = s.sup f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert, pi_add_eq_sup, ih]

/-- Single-term lower bound for sums in `ι → BoolSemifield`. -/
theorem le_sum_of_mem {s : Finset κ} {f : κ → ι → BoolSemifield} {a : κ} (ha : a ∈ s) :
    f a ≤ ∑ j ∈ s, f j := by
  rw [pi_sum_eq_sup]; exact Finset.le_sup ha

/-- Sum of `BoolSemifield` vectors is `≤ y` iff every summand is `≤ y`. -/
theorem sum_le_iff {s : Finset κ} {f : κ → ι → BoolSemifield} {y : ι → BoolSemifield} :
    ∑ j ∈ s, f j ≤ y ↔ ∀ j ∈ s, f j ≤ y := by
  rw [pi_sum_eq_sup, Finset.sup_le_iff]

/-- Every `x : ι → BoolSemifield` over `[Fintype ι]` decomposes as `∑ i, x i • Pi.single i 1`. -/
theorem pi_eq_sum_single [Fintype ι] [DecidableEq ι] (x : ι → BoolSemifield) :
    x = ∑ i, x i • Pi.single i (1 : BoolSemifield) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- Every `x : ι → BoolSemifield` is the supremum of its standard basis vectors over
`{i | x i = 1}`. -/
theorem pi_eq_sSup_single [DecidableEq ι] (x : ι → BoolSemifield) :
    x = sSup ((fun i ↦ Pi.single i (1 : BoolSemifield)) '' {i : ι | x i = 1}) := by
  funext j
  have hsSup : (sSup ((fun i ↦ Pi.single i (1 : BoolSemifield)) '' {i : ι | x i = 1})) j =
      ⨆ i ∈ {i : ι | x i = 1}, (Pi.single i (1 : BoolSemifield) : ι → BoolSemifield) j := by
    rw [sSup_image]; simp [iSup_apply]
  rw [hsSup]
  rcases BoolSemifield.eq_zero_or_eq_one (x j) with h0 | h1
  · rw [h0]
    refine le_antisymm zero_le ?_
    refine iSup₂_le fun i hi ↦ ?_
    rcases eq_or_ne i j with rfl | hij
    · exact absurd (h0.symm.trans hi) zero_ne_one
    · simp [hij.symm]
  · rw [h1]
    refine le_antisymm ?_ (boolSemifield_le_one _)
    refine le_trans ?_ (le_iSup₂ (f := fun i (_ : x i = 1) ↦
      (Pi.single i (1 : BoolSemifield) : ι → BoolSemifield) j) j h1)
    simp

/-- A standard basis vector `Pi.single i 1` satisfies `Pi.single i 1 ≤ x` iff `x i = 1`. -/
@[simp, grind =]
theorem single_le_iff [DecidableEq ι] (i : ι) (x : ι → BoolSemifield) :
    Pi.single i (1 : BoolSemifield) ≤ x ↔ x i = 1 := by
  constructor
  · intro h
    have hi := h i
    simp only [Pi.single_eq_same] at hi
    exact le_antisymm (boolSemifield_le_one (x i)) hi
  · intro h j
    rcases eq_or_ne j i with rfl | hji
    · simp [h]
    · simp [hji]

/-- Row-sum expansion of `Matrix.vecMul x H` over `[Fintype ι]` as
`∑ i ∈ Finset.univ.filter (fun i ↦ x i ≠ 0), H i`. -/
theorem vecMul_eq_sum_filter [Fintype ι] (x : ι → BoolSemifield)
    (H : Matrix ι κ BoolSemifield) :
    Matrix.vecMul x H = ∑ i ∈ Finset.univ.filter (fun i ↦ x i ≠ 0), H i := by
  rw [Matrix.vecMul_eq_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i ↦ x i ≠ 0)]
  have h0 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ x i ≠ 0), x i • H i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_filter, not_not] at hi
    rw [hi.2, zero_smul]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_filter, BoolSemifield.ne_zero_iff_eq_one] at hi
  rw [hi.2, one_smul]

/-- Every nonzero coordinate `i` of `x` satisfies `H i ≤ Matrix.vecMul x H`. -/
theorem row_le_vecMul_of_ne_zero [Fintype ι] {x : ι → BoolSemifield}
    (H : Matrix ι κ BoolSemifield) {i : ι} (hi : x i ≠ 0) :
    H i ≤ Matrix.vecMul x H := by
  rw [vecMul_eq_sum_filter]
  exact le_sum_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

/-- If `x ≤ y` in `ι → BoolSemifield`, then `Matrix.vecMul x H ≤ Matrix.vecMul y H`. -/
theorem vecMul_mono [Fintype ι] (H : Matrix ι κ BoolSemifield) :
    Monotone (fun x : ι → BoolSemifield ↦ Matrix.vecMul x H) := by
  intro x y hxy j
  simp only [Matrix.vecMul_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [boolSemifield_sum_eq_sup, boolSemifield_sum_eq_sup]
  refine Finset.sup_le fun i _ ↦ ?_
  refine le_trans ?_ (Finset.le_sup (Finset.mem_univ i))
  rw [boolSemifield_mul_eq_inf, boolSemifield_mul_eq_inf]
  exact inf_le_inf_right (H i j) (hxy i)

end VectorLaws

/-! ### Linear Independence over `BoolSemifield` -/

section LinearIndependence

/-- A family `b : κ → (ι → BoolSemifield)` is *linearly independent* over `BoolSemifield` if no
`b i` is bounded above by the supremum (equivalently finite sum) of all other vectors `b j`
(`j ≠ i`). -/
def IsBoolLinearIndep {κ ι : Type*} (b : κ → ι → BoolSemifield) : Prop :=
  ∀ i : κ, ¬ b i ≤ ⨆ (j : κ) (_ : j ≠ i), b j

/-- Definitional unfolding of `IsBoolLinearIndep`. -/
theorem isBoolLinearIndep_def {κ ι : Type*} (b : κ → ι → BoolSemifield) :
    IsBoolLinearIndep b ↔ ∀ i : κ, ¬ b i ≤ ⨆ (j : κ) (_ : j ≠ i), b j := Iff.rfl

/-- Characterization of `IsBoolLinearIndep` via `∑ j ∈ Finset.univ.erase i, b j` when
`[Fintype κ]` and `[DecidableEq κ]`. -/
@[simp, grind =]
theorem isBoolLinearIndep_iff {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    (b : κ → ι → BoolSemifield) :
    IsBoolLinearIndep b ↔ ∀ i : κ, ¬ b i ≤ ∑ j ∈ Finset.univ.erase i, b j := by
  refine forall_congr' fun i ↦ ?_
  have hsup : (⨆ (j : κ) (_ : j ≠ i), b j) = ∑ j ∈ Finset.univ.erase i, b j := by
    rw [pi_sum_eq_sup]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun j hj ↦ ?_
      exact Finset.le_sup (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    · refine Finset.sup_le fun j hj ↦ ?_
      exact le_iSup₂ (f := fun j _ ↦ b j) j (Finset.mem_erase.mp hj).1
  rw [hsup]

/-- Any linearly independent family over `BoolSemifield` has pairwise distinct members. -/
theorem IsBoolLinearIndep.injective {κ ι : Type*}
    {b : κ → ι → BoolSemifield} (hb : IsBoolLinearIndep b) : Function.Injective b := by
  intro i j hij
  by_contra hne
  apply hb i
  rw [hij]
  exact le_iSup₂ (f := fun k _ ↦ b k) j (Ne.symm hne)

/-- Every vector in a linearly independent family over `BoolSemifield` is nonzero. -/
theorem IsBoolLinearIndep.ne_zero {κ ι : Type*}
    {b : κ → ι → BoolSemifield} (hb : IsBoolLinearIndep b) (i : κ) : b i ≠ 0 := by
  intro h0
  apply hb i
  rw [h0]
  exact fun _ ↦ zero_le

/-- Positive benchmark: the standard basis vectors in `Fin 3 → BoolSemifield` are linearly
independent. -/
theorem isBoolLinearIndep_stdBasis_fin_three :
    IsBoolLinearIndep (fun i : Fin 3 ↦ Pi.single i (1 : BoolSemifield)) := by
  rw [isBoolLinearIndep_iff]
  intro i hle
  have hi := hle i
  simp only [Pi.single_eq_same, Finset.sum_apply] at hi
  have hsum : (∑ j ∈ Finset.univ.erase i,
      (Pi.single j (1 : BoolSemifield) : Fin 3 → BoolSemifield) i) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Pi.single_apply, ite_eq_right]
    intro hij
    exact absurd hij.symm (Finset.mem_erase.mp hj).1
  rw [hsum] at hi
  exact one_ne_zero (le_antisymm hi zero_le)

/-- Negative benchmark: `[e_0, e_1, e_0 + e_1]` in `Fin 2 → BoolSemifield` is not linearly
independent. -/
theorem not_isBoolLinearIndep_dependent_fin_three :
    ¬ IsBoolLinearIndep (fun i : Fin 3 ↦
      match i with
      | 0 => ![1, 0]
      | 1 => ![0, 1]
      | 2 => ![(1 : BoolSemifield), 1]) := by
  rw [isBoolLinearIndep_iff]
  intro h
  apply h 2
  intro k
  fin_cases k <;> decide

end LinearIndependence

/-! ### Hamming Distance, Hamming Weight, and Hamming Balls -/

section Hamming

variable {ι : Type*} [Fintype ι]

/-- In `ι → BoolSemifield`, `hammingNorm x` equals the number of coordinates where `x i = 1`. -/
theorem hammingNorm_eq_card_eq_one (x : ι → BoolSemifield) :
    hammingNorm x = (Finset.univ.filter fun i ↦ x i = 1).card := by
  simp only [hammingNorm, BoolSemifield.ne_zero_iff_eq_one]

/-- Hamming weight `w(x)` equals `δ(x, 0)` (re-exporting `hammingDist_zero_right`). -/
theorem hammingNorm_eq_hammingDist_zero (x : ι → BoolSemifield) :
    hammingNorm x = hammingDist x 0 :=
  (hammingDist_zero_right x).symm

/-- Hamming weight is monotone on `ι → BoolSemifield`. -/
theorem hammingNorm_mono {x y : ι → BoolSemifield} (hxy : x ≤ y) :
    hammingNorm x ≤ hammingNorm y := by
  refine Finset.card_le_card (Finset.monotone_filter_right Finset.univ fun i _ hi ↦ ?_)
  have hy := hxy i
  rw [BoolSemifield.ne_zero_iff_eq_one] at hi ⊢
  exact le_antisymm (boolSemifield_le_one (y i)) (hi ▸ hy)

/-- `hammingNorm (x * y) ≤ hammingNorm (x + y)` in `ι → BoolSemifield`. -/
theorem hammingNorm_mul_le_add (x y : ι → BoolSemifield) :
    hammingNorm (x * y) ≤ hammingNorm (x + y) :=
  hammingNorm_mono fun i ↦
    (boolSemifield_mul_le_left (x i) (y i)).trans (boolSemifield_le_add_left (x i) (y i))

/-- Additive identity `δ(x, y) + w(x * y) = w(x + y)` in `ι → BoolSemifield`. -/
theorem hammingDist_add_hammingNorm_mul (x y : ι → BoolSemifield) :
    hammingDist x y + hammingNorm (x * y) = hammingNorm (x + y) := by
  rw [hammingDist, hammingNorm, hammingNorm,
    Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases BoolSemifield.eq_zero_or_eq_one (x i) with hx | hx <;>
    rcases BoolSemifield.eq_zero_or_eq_one (y i) with hy | hy <;>
    simp [hx, hy]

/-- Paper identity `δ(x, y) = w(x + y) - w(x * y)` in `ι → BoolSemifield` (where `ℕ`
subtraction is exact since `w(x * y) ≤ w(x + y)`). -/
theorem hammingDist_eq_hammingNorm_add_sub_mul (x y : ι → BoolSemifield) :
    hammingDist x y = hammingNorm (x + y) - hammingNorm (x * y) := by
  have h := hammingDist_add_hammingNorm_mul x y
  omega

/-- Distance to the all-ones vector `1` equals the Hamming weight of the complement:
`δ(1, z) = w(zᶜ)`. -/
@[simp]
theorem hammingDist_one_eq_hammingNorm_compl (z : ι → BoolSemifield) :
    hammingDist (1 : ι → BoolSemifield) z = hammingNorm zᶜ := by
  simp only [hammingDist, hammingNorm, Pi.one_apply, Pi.compl_apply]
  congr 1
  ext i
  rcases BoolSemifield.eq_zero_or_eq_one (z i) with hz | hz <;> simp [hz]

/-- Closed Hamming disk `B_δ(x, d) = {z | δ(x, z) ≤ d}` in `ι → BoolSemifield`. -/
def hammingBall (x : ι → BoolSemifield) (d : ℕ) : Set (ι → BoolSemifield) :=
  {z | hammingDist x z ≤ d}

/-- Definitional unfolding of `hammingBall`. -/
theorem hammingBall_def (x : ι → BoolSemifield) (d : ℕ) :
    hammingBall x d = {z | hammingDist x z ≤ d} := rfl

/-- Membership characterization for `hammingBall`. -/
@[simp, grind =]
theorem mem_hammingBall_iff {x z : ι → BoolSemifield} {d : ℕ} :
    z ∈ hammingBall x d ↔ hammingDist x z ≤ d := Iff.rfl

/-- Membership in `B_δ(0, d)` is equivalent to `hammingNorm z ≤ d`. -/
theorem mem_hammingBall_zero_iff {z : ι → BoolSemifield} {d : ℕ} :
    z ∈ hammingBall (0 : ι → BoolSemifield) d ↔ hammingNorm z ≤ d := by
  simp [hammingDist_zero_left]

/-- Membership in `B_δ(1, d)` is equivalent to `hammingNorm zᶜ ≤ d`. -/
theorem mem_hammingBall_one_iff {z : ι → BoolSemifield} {d : ℕ} :
    z ∈ hammingBall (1 : ι → BoolSemifield) d ↔ hammingNorm zᶜ ≤ d := by
  rw [mem_hammingBall_iff, hammingDist_one_eq_hammingNorm_compl]

/-- Complement bijection between `B_δ(0, d)` and `B_δ(1, d)`: `zᶜ ∈ B_δ(1, d) ↔ z ∈ B_δ(0, d)`.
-/
theorem compl_mem_hammingBall_one_iff {z : ι → BoolSemifield} {d : ℕ} :
    zᶜ ∈ hammingBall (1 : ι → BoolSemifield) d ↔ z ∈ hammingBall (0 : ι → BoolSemifield) d := by
  rw [mem_hammingBall_one_iff, compl_compl, mem_hammingBall_zero_iff]

/-- Hamming balls are monotone in the radius `d`. -/
theorem hammingBall_mono {x : ι → BoolSemifield} {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    hammingBall x d₁ ⊆ hammingBall x d₂ :=
  fun _ hz ↦ le_trans hz h

/-- `B_δ(0, d)` is downward closed under the componentwise order `≤`. -/
theorem mem_hammingBall_zero_of_le {x y : ι → BoolSemifield} {d : ℕ}
    (hy : y ∈ hammingBall (0 : ι → BoolSemifield) d) (hxy : x ≤ y) :
    x ∈ hammingBall (0 : ι → BoolSemifield) d := by
  rw [mem_hammingBall_zero_iff] at hy ⊢
  exact (hammingNorm_mono hxy).trans hy

/-- The standard basis vector `Pi.single i 1` has Hamming weight `1`. -/
@[simp]
theorem hammingNorm_single [DecidableEq ι] (i : ι) :
    hammingNorm (Pi.single i (1 : BoolSemifield) : ι → BoolSemifield) = 1 := by
  rw [hammingNorm_eq_card_eq_one]
  have hf : Finset.univ.filter
      (fun j ↦ (Pi.single i (1 : BoolSemifield) : ι → BoolSemifield) j = 1) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases eq_or_ne j i with rfl | hji
    · simp
    · simp [hji]
  rw [hf, Finset.card_singleton]

/-- An indicator vector of `T : Finset ι` has Hamming weight `T.card`. -/
@[simp]
theorem hammingNorm_indicator [DecidableEq ι] (T : Finset ι) :
    hammingNorm (fun i : ι ↦ if i ∈ T then (1 : BoolSemifield) else 0) = T.card := by
  rw [hammingNorm_eq_card_eq_one]
  have hf :
      Finset.univ.filter (fun i : ι ↦ (if i ∈ T then (1 : BoolSemifield) else 0) = 1) = T := by
    ext i
    simp
  rw [hf]

/-- Subadditivity of Hamming weight over Boolean addition: `w(x + y) ≤ w(x) + w(y)`. -/
theorem hammingNorm_add_le (x y : ι → BoolSemifield) :
    hammingNorm (x + y) ≤ hammingNorm x + hammingNorm y := by
  rw [hammingNorm_eq_card_eq_one, hammingNorm_eq_card_eq_one, hammingNorm_eq_card_eq_one,
    Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases BoolSemifield.eq_zero_or_eq_one (x i) with hx | hx <;>
    rcases BoolSemifield.eq_zero_or_eq_one (y i) with hy | hy <;>
    simp [hx, hy]

end Hamming

end Papers.arxiv_2202_05876
