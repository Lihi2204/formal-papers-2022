module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Biesner, Thore Gerlach, Christian
   Bauckhage, Bernd Kliem, Rafet Sifa, "Solving Subset Sum Problems using Quantum Inspired
   Optimization Algorithms with Applications in Auditing and Financial Data Analysis",
   arXiv:2211.02653 (v1), https://arxiv.org/abs/2211.02653. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.HopfieldNetwork
public import PaperLib.Optimization.Qubo.HollowCanonical

/-!
# Core Definitions for Subset-Sum Auditing, QUBO/Ising Reductions, and Hopfield Networks

Core structures and definitions for `arXiv:2211.02653v1` built on
`PaperLib.Optimization.Qubo.HollowCanonical` and
`PaperLib.NumericalAnalysis.NeuralNetwork.HopfieldNetwork`.
-/

public section

open scoped Matrix
open PaperLib Optimization.Qubo NeuralNetwork

namespace Papers.arxiv_2211_02653

/-- Set-based integer subset-sum solution predicate: `Y ⊆ X` with `∑ y ∈ Y, y = T`. -/
@[expose] def IsSetSubsetSumSol (X : Finset ℤ) (T : ℤ) (Y : Finset ℤ) : Prop :=
  Y ⊆ X ∧ ∑ y ∈ Y, y = T
theorem isSetSubsetSumSol_def (X : Finset ℤ) (T : ℤ) (Y : Finset ℤ) :
    IsSetSubsetSumSol X T Y = (Y ⊆ X ∧ ∑ y ∈ Y, y = T) := rfl
@[simp, grind =] theorem isSetSubsetSumSol_iff (X : Finset ℤ) (T : ℤ) (Y : Finset ℤ) :
    IsSetSubsetSumSol X T Y ↔ Y ⊆ X ∧ ∑ y ∈ Y, y = T := Iff.rfl
instance instDecidableIsSetSubsetSumSol (X : Finset ℤ) (T : ℤ) (Y : Finset ℤ) :
    Decidable (IsSetSubsetSumSol X T Y) :=
  decidable_of_iff (Y ⊆ X ∧ ∑ y ∈ Y, y = T) (isSetSubsetSumSol_iff X T Y).symm

/-- Finite set of all subsets `Y ⊆ X` whose elements sum to `T`. -/
@[expose] def setSubsetSumSolutions (X : Finset ℤ) (T : ℤ) : Finset (Finset ℤ) :=
  X.powerset.filter fun Y ↦ ∑ y ∈ Y, y = T
theorem setSubsetSumSolutions_def (X : Finset ℤ) (T : ℤ) :
    setSubsetSumSolutions X T = X.powerset.filter fun Y ↦ ∑ y ∈ Y, y = T := rfl
@[simp, grind =] theorem mem_setSubsetSumSolutions_iff {X : Finset ℤ} {T : ℤ} {Y : Finset ℤ} :
    Y ∈ setSubsetSumSolutions X T ↔ IsSetSubsetSumSol X T Y := by
  simp [setSubsetSumSolutions_def]

/-- Index-subset formulation of subset sum over an additive commutative monoid `R`. -/
@[expose] def IsSubsetSumIdxSol {ι R : Type*} [AddCommMonoid R]
    (x : ι → R) (T : R) (S : Finset ι) : Prop := ∑ i ∈ S, x i = T
theorem isSubsetSumIdxSol_def {ι R : Type*} [AddCommMonoid R] (x : ι → R) (T : R) (S : Finset ι) :
    IsSubsetSumIdxSol x T S = (∑ i ∈ S, x i = T) := rfl
@[simp, grind =] theorem isSubsetSumIdxSol_iff {ι R : Type*} [AddCommMonoid R]
    (x : ι → R) (T : R) (S : Finset ι) : IsSubsetSumIdxSol x T S ↔ ∑ i ∈ S, x i = T := Iff.rfl

/-- Binary-vector formulation of subset sum on `ℝ^ι`: `z ∈ {0, 1}^ι` and `x ⬝ᵥ z = T`. -/
@[expose] def IsBinarySubsetSumSol {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (T : ℝ) (z : ι → ℝ) : Prop :=
  UnitCommitment.IsBinaryVec z ∧ x ⬝ᵥ z = T
theorem isBinarySubsetSumSol_def {ι : Type*} [Fintype ι] (x : ι → ℝ) (T : ℝ) (z : ι → ℝ) :
    IsBinarySubsetSumSol x T z = (UnitCommitment.IsBinaryVec z ∧ x ⬝ᵥ z = T) := rfl
@[simp, grind =] theorem isBinarySubsetSumSol_iff {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (T : ℝ) (z : ι → ℝ) :
    IsBinarySubsetSumSol x T z ↔ UnitCommitment.IsBinaryVec z ∧ x ⬝ᵥ z = T := Iff.rfl

/-- Binary `{0, 1}` indicator vector of a finite index subset `S : Finset ι`. -/
@[expose] noncomputable def indicatorVec {ι : Type*} (S : Finset ι) : ι → ℝ :=
  fun i ↦ @ite ℝ (i ∈ S) (Classical.propDecidable (i ∈ S)) 1 0
theorem indicatorVec_def {ι : Type*} (S : Finset ι) :
    indicatorVec S = fun i ↦ @ite ℝ (i ∈ S) (Classical.propDecidable (i ∈ S)) 1 0 := rfl
@[simp, grind =] theorem indicatorVec_apply {ι : Type*} (S : Finset ι) (i : ι) :
    indicatorVec S i = @ite ℝ (i ∈ S) (Classical.propDecidable (i ∈ S)) 1 0 := rfl

/-- Support of a real vector as the finite set of indices where `z i = 1`. -/
@[expose] noncomputable def binarySupport {ι : Type*} [Fintype ι] (z : ι → ℝ) : Finset ι :=
  @Finset.filter ι (fun i ↦ z i = 1) (Classical.decPred _) Finset.univ
theorem binarySupport_def {ι : Type*} [Fintype ι] (z : ι → ℝ) :
    binarySupport z = @Finset.filter ι (fun i ↦ z i = 1) (Classical.decPred _) Finset.univ := rfl
@[simp, grind =] theorem mem_binarySupport_iff {ι : Type*} [Fintype ι] {z : ι → ℝ} {i : ι} :
    i ∈ binarySupport z ↔ z i = 1 := by simp [binarySupport_def]

/-- Financial column sum rule on `m` rows specifying addend indices and a target row index. -/
@[ext] structure SumRule (m : ℕ) where
  /-- Indices of addend rows in the financial column. -/
  addends : Finset (Fin m)
  /-- Index of the target sum row in the financial column. -/
  target : Fin m
  deriving DecidableEq

/-- A sum rule is proper when its target row is excluded from its addend rows. -/
@[expose] def IsProperSumRule {m : ℕ} (r : SumRule m) : Prop := r.target ∉ r.addends
theorem isProperSumRule_def {m : ℕ} (r : SumRule m) :
    IsProperSumRule r = (r.target ∉ r.addends) := rfl
@[simp, grind =] theorem isProperSumRule_iff {m : ℕ} (r : SumRule m) :
    IsProperSumRule r ↔ r.target ∉ r.addends := Iff.rfl
instance instDecidableIsProperSumRule {m : ℕ} (r : SumRule m) : Decidable (IsProperSumRule r) :=
  decidable_of_iff (r.target ∉ r.addends) (isProperSumRule_iff r).symm

/-- A column `col : Fin m → ℤ` complies with a sum rule `r` when addends sum to `col r.target`. -/
@[expose] def CompliesWithRule {m : ℕ} (col : Fin m → ℤ) (r : SumRule m) : Prop :=
  ∑ i ∈ r.addends, col i = col r.target
theorem compliesWithRule_def {m : ℕ} (col : Fin m → ℤ) (r : SumRule m) :
    CompliesWithRule col r = (∑ i ∈ r.addends, col i = col r.target) := rfl
@[simp, grind =] theorem compliesWithRule_iff {m : ℕ} (col : Fin m → ℤ) (r : SumRule m) :
    CompliesWithRule col r ↔ ∑ i ∈ r.addends, col i = col r.target := Iff.rfl
instance instDecidableCompliesWithRule {m : ℕ} (col : Fin m → ℤ) (r : SumRule m) :
    Decidable (CompliesWithRule col r) :=
  decidable_of_iff (∑ i ∈ r.addends, col i = col r.target) (compliesWithRule_iff col r).symm

/-- A column complies with a sum structure `rules` when it complies with every rule in `rules`. -/
@[expose] def CompliesWithSumStructure {m : ℕ} (col : Fin m → ℤ)
    (rules : Finset (SumRule m)) : Prop := ∀ r ∈ rules, CompliesWithRule col r
theorem compliesWithSumStructure_def {m : ℕ} (col : Fin m → ℤ) (rules : Finset (SumRule m)) :
    CompliesWithSumStructure col rules = (∀ r ∈ rules, CompliesWithRule col r) := rfl
@[simp, grind =] theorem compliesWithSumStructure_iff {m : ℕ}
    (col : Fin m → ℤ) (rules : Finset (SumRule m)) :
    CompliesWithSumStructure col rules ↔ ∀ r ∈ rules, CompliesWithRule col r := Iff.rfl
instance instDecidableCompliesWithSumStructure {m : ℕ} (col : Fin m → ℤ)
    (rules : Finset (SumRule m)) : Decidable (CompliesWithSumStructure col rules) :=
  decidable_of_iff (∀ r ∈ rules,
    CompliesWithRule col r) (compliesWithSumStructure_iff col rules).symm

/-- Vector of the `n` remaining entries in `col : Fin (n + 1) → ℤ` after omitting row `k`. -/
@[expose] def colOtherEntries {n : ℕ} (col : Fin (n + 1) → ℤ) (k : Fin (n + 1)) : Fin n → ℤ :=
  col ∘ k.succAbove
theorem colOtherEntries_def {n : ℕ} (col : Fin (n + 1) → ℤ) (k : Fin (n + 1)) :
    colOtherEntries col k = col ∘ k.succAbove := rfl
@[simp, grind =] theorem colOtherEntries_apply {n : ℕ}
    (col : Fin (n + 1) → ℤ) (k : Fin (n + 1)) (j : Fin n) :
    colOtherEntries col k j = col (k.succAbove j) := rfl

/-- Proper sum rule on `n + 1` rows built from target `k` and a subset `S` of the `n` other rows. -/
@[expose] def sumRuleOfOtherIdx {n : ℕ} (k : Fin (n + 1)) (S : Finset (Fin n)) : SumRule (n +
  1) where
  addends := S.map k.succAboveOrderEmb.toEmbedding
  target := k
theorem sumRuleOfOtherIdx_def {n : ℕ} (k : Fin (n + 1)) (S : Finset (Fin n)) :
    sumRuleOfOtherIdx k S = ⟨S.map k.succAboveOrderEmb.toEmbedding, k⟩ := rfl
@[simp, grind =] theorem sumRuleOfOtherIdx_addends {n : ℕ} (k : Fin (n + 1)) (S : Finset (Fin n)) :
    (sumRuleOfOtherIdx k S).addends = S.map k.succAboveOrderEmb.toEmbedding := rfl
@[simp, grind =] theorem sumRuleOfOtherIdx_target {n : ℕ} (k : Fin (n + 1)) (S : Finset (Fin n)) :
    (sumRuleOfOtherIdx k S).target = k := rfl

/-- Sum structure extracted from `col` by solving subset sum for every target entry `k`. -/
@[expose] noncomputable def extractedSumStructure {n : ℕ} (col : Fin (n + 1) → ℤ) :
    Finset (SumRule (n + 1)) :=
  Finset.univ.biUnion fun k : Fin (n + 1) ↦
    (@Finset.filter (Finset (Fin n))
      (fun S ↦ IsSubsetSumIdxSol (colOtherEntries col k) (col k) S)
      (Classical.decPred _) Finset.univ).image (sumRuleOfOtherIdx k)
theorem extractedSumStructure_def {n : ℕ} (col : Fin (n + 1) → ℤ) :
    extractedSumStructure col =
      Finset.univ.biUnion fun k : Fin (n + 1) ↦
        (@Finset.filter (Finset (Fin n))
          (fun S ↦ IsSubsetSumIdxSol (colOtherEntries col k) (col k) S)
          (Classical.decPred _) Finset.univ).image (sumRuleOfOtherIdx k) := rfl

/-- Multi-column financial table sum rule on `r × c` cells. -/
@[ext] structure TableSumRule (r c : ℕ) where
  /-- Addend `(row, col)` cell coordinates in the table. -/
  addends : Finset (Fin r × Fin c)
  /-- Target sum `(row, col)` cell coordinate in the table. -/
  target : Fin r × Fin c
  deriving DecidableEq

/-- A table `tbl : Fin r → Fin c → ℤ` complies with `rule` when addend cells sum to target. -/
@[expose] def CompliesWithTableRule {r c : ℕ}
    (tbl : Fin r → Fin c → ℤ) (rule : TableSumRule r c) : Prop :=
  ∑ p ∈ rule.addends, tbl p.1 p.2 = tbl rule.target.1 rule.target.2
theorem compliesWithTableRule_def {r c : ℕ} (tbl : Fin r → Fin c → ℤ) (rule : TableSumRule r c) :
    CompliesWithTableRule tbl rule =
      (∑ p ∈ rule.addends, tbl p.1 p.2 = tbl rule.target.1 rule.target.2) := rfl
@[simp, grind =] theorem compliesWithTableRule_iff {r c : ℕ}
    (tbl : Fin r → Fin c → ℤ) (rule : TableSumRule r c) :
    CompliesWithTableRule tbl rule ↔
      ∑ p ∈ rule.addends, tbl p.1 p.2 = tbl rule.target.1 rule.target.2 := Iff.rfl
instance instDecidableCompliesWithTableRule {r c : ℕ}
    (tbl : Fin r → Fin c → ℤ) (rule : TableSumRule r c) :
    Decidable (CompliesWithTableRule tbl rule) :=
  decidable_of_iff (∑ p ∈ rule.addends, tbl p.1 p.2 = tbl rule.target.1 rule.target.2)
    (compliesWithTableRule_iff tbl rule).symm

/-- Squared-error objective `(x ⬝ᵥ z - T)^2` measuring deviation from target sum `T`. -/
@[expose] def subsetSumSqErr {ι : Type*} [Fintype ι] (x : ι → ℝ) (T : ℝ) (z : ι → ℝ) : ℝ :=
  (x ⬝ᵥ z - T) ^ 2
theorem subsetSumSqErr_def {ι : Type*} [Fintype ι] (x : ι → ℝ) (T : ℝ) (z : ι → ℝ) :
    subsetSumSqErr x T z = (x ⬝ᵥ z - T) ^ 2 := rfl
@[simp, grind =] theorem subsetSumSqErr_apply {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (T : ℝ) (z : ι → ℝ) : subsetSumSqErr x T z = (x ⬝ᵥ z - T) ^ 2 := rfl

/-- Rank-one QUBO coupling matrix `P = x xᵀ`. -/
@[expose] def subsetSumQuboMat {ι : Type*} (x : ι → ℝ) : Matrix ι ι ℝ := Matrix.vecMulVec x x
theorem subsetSumQuboMat_def {ι : Type*} (x : ι → ℝ) :
    subsetSumQuboMat x = Matrix.vecMulVec x x := rfl
@[simp, grind =] theorem subsetSumQuboMat_apply {ι : Type*} (x : ι → ℝ) (i j : ι) :
    subsetSumQuboMat x i j = x i * x j := rfl

/-- Linear QUBO bias vector `p = 2 T x`. -/
@[expose] def subsetSumQuboVec {ι : Type*} (x : ι → ℝ) (T : ℝ) : ι → ℝ := (2 * T) • x
theorem subsetSumQuboVec_def {ι : Type*} (x : ι → ℝ) (T : ℝ) :
    subsetSumQuboVec x T = (2 * T) • x := rfl
@[simp, grind =] theorem subsetSumQuboVec_apply {ι : Type*} (x : ι → ℝ) (T : ℝ) (i : ι) :
    subsetSumQuboVec x T i = 2 * T * x i := rfl

/-- Constant-free subset-sum QUBO energy `zᵀ P z - pᵀ z`. -/
@[expose] def subsetSumQuboEnergy {ι : Type*} [Fintype ι] (x : ι → ℝ) (T : ℝ) (z : ι → ℝ) : ℝ :=
  z ⬝ᵥ subsetSumQuboMat x *ᵥ z - subsetSumQuboVec x T ⬝ᵥ z
theorem subsetSumQuboEnergy_def {ι : Type*} [Fintype ι] (x : ι → ℝ) (T : ℝ) (z : ι → ℝ) :
    subsetSumQuboEnergy x T z = z ⬝ᵥ subsetSumQuboMat x *ᵥ z - subsetSumQuboVec x T ⬝ᵥ z := rfl
@[simp, grind =] theorem subsetSumQuboEnergy_apply {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (T : ℝ) (z : ι → ℝ) :
    subsetSumQuboEnergy x T z = z ⬝ᵥ subsetSumQuboMat x *ᵥ z - subsetSumQuboVec x T ⬝ᵥ z := rfl

/-- Subset-sum Ising coupling matrix `Q = (1 / 4) x xᵀ`. -/
@[expose] noncomputable def subsetSumIsingMat {ι : Type*} (x : ι → ℝ) : Matrix ι ι ℝ :=
  quboToIsingMat (subsetSumQuboMat x)
theorem subsetSumIsingMat_def {ι : Type*} (x : ι → ℝ) :
    subsetSumIsingMat x = quboToIsingMat (subsetSumQuboMat x) := rfl
@[simp, grind =] theorem subsetSumIsingMat_apply {ι : Type*} (x : ι → ℝ) (i j : ι) :
    subsetSumIsingMat x i j = (1 / 4 : ℝ) * (x i * x j) := rfl

/-- Subset-sum Ising local field vector `q = (1 / 2) (P *ᵥ 1 - p)`. -/
@[expose] noncomputable def subsetSumIsingVec {ι : Type*} [Fintype ι] (x : ι → ℝ) (T : ℝ) :
    ι → ℝ := quboToIsingVec (subsetSumQuboMat x) (subsetSumQuboVec x T)
theorem subsetSumIsingVec_def {ι : Type*} [Fintype ι] (x : ι → ℝ) (T : ℝ) :
    subsetSumIsingVec x T = quboToIsingVec (subsetSumQuboMat x) (subsetSumQuboVec x T) := rfl
@[simp, grind =] theorem subsetSumIsingVec_apply {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (T : ℝ) (i : ι) :
    subsetSumIsingVec x T i =
      (1 / 2 : ℝ) * ((subsetSumQuboMat x *ᵥ 1) i - 2 * T * x i) := rfl

/-- Hopfield network encoding a bipolar Ising problem `sᵀ Q s + qᵀ s` via `W = -2 Q`, `θ = q`. -/
@[expose] noncomputable def isingHopfieldNet {ι : Type*} (Q : Matrix ι ι ℝ) (q : ι → ℝ) :
    HopfieldNet ι where
  weights := (-2 : ℝ) • Q
  threshold := q
theorem isingHopfieldNet_def {ι : Type*} (Q : Matrix ι ι ℝ) (q : ι → ℝ) :
    isingHopfieldNet Q q = ⟨(-2 : ℝ) • Q, q⟩ := rfl
@[simp, grind =] theorem isingHopfieldNet_weights {ι : Type*} (Q : Matrix ι ι ℝ) (q : ι → ℝ) :
    (isingHopfieldNet Q q).weights = (-2 : ℝ) • Q := rfl
@[simp, grind =] theorem isingHopfieldNet_threshold {ι : Type*} (Q : Matrix ι ι ℝ) (q : ι → ℝ) :
    (isingHopfieldNet Q q).threshold = q := rfl

/-- Hopfield network encoding a QUBO `zᵀ P z - pᵀ z` via `quboToIsingMat`, `quboToIsingVec`. -/
@[expose] noncomputable def quboHopfieldNet {ι : Type*} [Fintype ι]
    (P : Matrix ι ι ℝ) (p : ι → ℝ) : HopfieldNet ι :=
  isingHopfieldNet (quboToIsingMat P) (quboToIsingVec P p)
theorem quboHopfieldNet_def {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (p : ι → ℝ) :
    quboHopfieldNet P p = isingHopfieldNet (quboToIsingMat P) (quboToIsingVec P p) := rfl

/-- Unhollowed rank-one subset-sum Hopfield network. -/
@[expose] noncomputable def rawSubsetSumHopfieldNet {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (T : ℝ) : HopfieldNet ι :=
  quboHopfieldNet (subsetSumQuboMat x) (subsetSumQuboVec x T)
theorem rawSubsetSumHopfieldNet_def {ι : Type*} [Fintype ι] (x : ι → ℝ) (T : ℝ) :
    rawSubsetSumHopfieldNet x T = quboHopfieldNet (subsetSumQuboMat x) (subsetSumQuboVec x T) := rfl

/-- Ground-state energy constant `-(((1 / 2) * (∑ i, x i) - T)^2)` of `rawSubsetSumHopfieldNet`. -/
@[expose] noncomputable def subsetSumGroundEnergy {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (T : ℝ) : ℝ := -(((1 / 2 : ℝ) * (∑ i, x i) - T) ^ 2)
theorem subsetSumGroundEnergy_def {ι : Type*} [Fintype ι] (x : ι → ℝ) (T : ℝ) :
    subsetSumGroundEnergy x T = -(((1 / 2 : ℝ) * (∑ i, x i) - T) ^ 2) := rfl
@[simp, grind =] theorem subsetSumGroundEnergy_apply {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (T : ℝ) : subsetSumGroundEnergy x T = -(((1 / 2 : ℝ) * (∑ i, x i) - T) ^ 2) := rfl

/-- Well-formed hollowed subset-sum Hopfield network from `hollowSymmMat` and `hollowLinVec`. -/
@[expose] noncomputable def subsetSumHopfieldNet {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (T : ℝ) : HopfieldNet ι :=
  quboHopfieldNet (hollowSymmMat (subsetSumQuboMat x))
    (hollowLinVec (subsetSumQuboMat x) (subsetSumQuboVec x T))
theorem subsetSumHopfieldNet_def {ι : Type*} [Fintype ι] (x : ι → ℝ) (T : ℝ) :
    subsetSumHopfieldNet x T =
      quboHopfieldNet (hollowSymmMat (subsetSumQuboMat x))
        (hollowLinVec (subsetSumQuboMat x) (subsetSumQuboVec x T)) := rfl

/-- Ground-state energy `subsetSumGroundEnergy x T - (1 / 4) * ∑ i, x i ^ 2` of hollowed net. -/
@[expose] noncomputable def hollowSubsetSumGroundEnergy {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (T : ℝ) : ℝ := subsetSumGroundEnergy x T - (1 / 4 : ℝ) * ∑ i, x i ^ 2
theorem hollowSubsetSumGroundEnergy_def {ι : Type*} [Fintype ι] (x : ι → ℝ) (T : ℝ) :
    hollowSubsetSumGroundEnergy x T = subsetSumGroundEnergy x T - (1 / 4 : ℝ) * ∑ i, x i ^ 2 := rfl
@[simp, grind =] theorem hollowSubsetSumGroundEnergy_apply {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (T : ℝ) :
    hollowSubsetSumGroundEnergy x T =
      -(((1 / 2 : ℝ) * (∑ i, x i) - T) ^ 2) - (1 / 4 : ℝ) * ∑ i, x i ^ 2 := rfl

/-- Unweighted quadratic Hopfield expression `-(s ⬝ᵥ W *ᵥ s) + θ ⬝ᵥ s` from Algorithm 1 line 454. -/
@[expose] noncomputable def algo1Line454Energy {ι : Type*} [Fintype ι]
    (net : HopfieldNet ι) (s : ι → ℝ) : ℝ := -(s ⬝ᵥ net.weights *ᵥ s) + net.threshold ⬝ᵥ s
theorem algo1Line454Energy_def {ι : Type*} [Fintype ι] (net : HopfieldNet ι) (s : ι → ℝ) :
    algo1Line454Energy net s = -(s ⬝ᵥ net.weights *ᵥ s) + net.threshold ⬝ᵥ s := rfl
@[simp, grind =] theorem algo1Line454Energy_apply {ι : Type*} [Fintype ι]
    (net : HopfieldNet ι) (s : ι → ℝ) :
    algo1Line454Energy net s = -(s ⬝ᵥ net.weights *ᵥ s) + net.threshold ⬝ᵥ s := rfl

/-- Finite set of all subsets `S : Finset (Fin n)` minimizing the QUBO for `col` at target `k`. -/
@[expose] noncomputable def quboOptimalSubsets {n : ℕ} (col : Fin (n + 1) → ℤ) (k : Fin (n + 1)) :
    Finset (Finset (Fin n)) :=
  @Finset.filter (Finset (Fin n))
    (fun S ↦ IsQUBOMinSol
      (subsetSumQuboMat (fun j ↦ (colOtherEntries col k j : ℝ)))
      (-subsetSumQuboVec (fun j ↦ (colOtherEntries col k j : ℝ)) (col k : ℝ))
      0 (indicatorVec S))
    (Classical.decPred _) Finset.univ
theorem quboOptimalSubsets_def {n : ℕ} (col : Fin (n + 1) → ℤ) (k : Fin (n + 1)) :
    quboOptimalSubsets col k =
      @Finset.filter (Finset (Fin n))
        (fun S ↦ IsQUBOMinSol
          (subsetSumQuboMat (fun j ↦ (colOtherEntries col k j : ℝ)))
          (-subsetSumQuboVec (fun j ↦ (colOtherEntries col k j : ℝ)) (col k : ℝ))
          0 (indicatorVec S))
        (Classical.decPred _) Finset.univ := rfl
@[simp, grind =] theorem mem_quboOptimalSubsets_iff {n : ℕ} {col : Fin (n + 1) → ℤ}
    {k : Fin (n + 1)} {S : Finset (Fin n)} :
    S ∈ quboOptimalSubsets col k ↔
      IsQUBOMinSol
        (subsetSumQuboMat (fun j ↦ (colOtherEntries col k j : ℝ)))
        (-subsetSumQuboVec (fun j ↦ (colOtherEntries col k j : ℝ)) (col k : ℝ))
        0 (indicatorVec S) := by
  simp only [quboOptimalSubsets_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Number of global QUBO optima `N_{\mathrm{optim}}` for column `col` at target row `k`. -/
@[expose] noncomputable def quboOptimaCount {n : ℕ} (col : Fin (n + 1) → ℤ) (k : Fin (n + 1)) : ℕ :=
  (quboOptimalSubsets col k).card
theorem quboOptimaCount_def {n : ℕ} (col : Fin (n + 1) → ℤ) (k : Fin (n + 1)) :
    quboOptimaCount col k = (quboOptimalSubsets col k).card := rfl
@[simp, grind =] theorem quboOptimaCount_apply {n : ℕ} (col : Fin (n + 1) → ℤ) (k : Fin (n + 1)) :
    quboOptimaCount col k = (quboOptimalSubsets col k).card := rfl

end Papers.arxiv_2211_02653
