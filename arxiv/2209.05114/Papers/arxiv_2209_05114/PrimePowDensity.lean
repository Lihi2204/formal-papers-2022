module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anina Gruica, Alberto Ravagnani, "Rook
   Theory of the Etzion-Silberstein Conjecture", arXiv:2209.05114,
   https://arxiv.org/abs/2209.05114, DOI: https://doi.org/10.5802/alco.337. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.FerrersRank
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount

/-!
# Prime-Power Asymptotic Framework and Density of Ferrers Rank Spaces

This module formalizes the prime-power asymptotic index, canonical finite field models, the
enumeration and density function of Ferrers diagram rank-metric spaces, the Haglund ball degree
bound, and the projective low-rank line incidence framework from Gruica and Ravagnani's paper on
the rook theory of the Etzion–Silberstein conjecture. All declarations are proved under standard
Lean axioms.

1. **Prime-power index carrier and canonical finite fields**: ordered infinite subtype of prime
   powers `q = p ^ e`, non-vacuity of `Filter.atTop`, divergence `q.1 → +∞`, Gaussian binomial
   asymptotics, and canonical `GaloisField` models of cardinality `q.1`.
2. **Ferrers rank-space finsets, counts, and density**: enumeration of `k`-dimensional
   `[B, d]`-spaces over finite fields, field-isomorphism invariance, reduction to `PrimePowField`,
   `[0, 1]` bounds, filter boundedness and coboundedness, and `k = 0`, `d = 1` evaluations.
3. **Haglund ball degree bound and low-rank line incidence**: degree bound `≤ |B|` on
   `haglundBallPoly B r`, projective `1`-dimensional low-rank subspace counts, Grassmannian
   partition into good and bad subspaces, and low-rank line incidence characterization.

## Main declarations

- `Papers.«arxiv-2209.05114».PrimePow`, `Papers.«arxiv-2209.05114».two_le_primePow`,
  `Papers.«arxiv-2209.05114».instInhabitedPrimePow`,
  `Papers.«arxiv-2209.05114».instInfinitePrimePow`,
  `Papers.«arxiv-2209.05114».instNeBotAtTopPrimePow`,
  `Papers.«arxiv-2209.05114».tendsto_val_primePow_atTop`,
  `Papers.«arxiv-2209.05114».tendsto_cast_primePow_atTop`,
  `Papers.«arxiv-2209.05114».tendsto_qBinom_div_pow_primePow`.
- `Papers.«arxiv-2209.05114».PrimePowField`, `Papers.«arxiv-2209.05114».natCard_primePowField`,
  `Papers.«arxiv-2209.05114».card_primePowField`.
- `Papers.«arxiv-2209.05114».ferrersRankSpaces`,
  `Papers.«arxiv-2209.05114».ferrersRankSpaceCount`,
  `Papers.«arxiv-2209.05114».ferrersRankDensity`,
  `Papers.«arxiv-2209.05114».ferrersRankDensityAt`.
- `Papers.«arxiv-2209.05114».haglundBallPoly_natDegree_le_card`,
  `Papers.«arxiv-2209.05114».lowRankLines`,
  `Papers.«arxiv-2209.05114».grassmannSupported`,
  `Papers.«arxiv-2209.05114».badSubspaces`,
  `Papers.«arxiv-2209.05114».lineCount`.

## Source correspondence

Corresponds to `main.tex`, Section 3 (`\label{sec:3}`):

- Prime-power asymptotic index and `\label{eq:qbin}` (`main.tex:1071–1088`):
  `Papers.«arxiv-2209.05114».PrimePow`, `Papers.«arxiv-2209.05114».two_le_primePow`,
  `Papers.«arxiv-2209.05114».instInfinitePrimePow`,
  `Papers.«arxiv-2209.05114».instNeBotAtTopPrimePow`,
  `Papers.«arxiv-2209.05114».tendsto_val_primePow_atTop`,
  `Papers.«arxiv-2209.05114».tendsto_qBinom_div_pow_primePow`,
  `Papers.«arxiv-2209.05114».PrimePowField`, `Papers.«arxiv-2209.05114».card_primePowField`.
- `\label{def:delta}` (`main.tex:1096–1102`): `Papers.«arxiv-2209.05114».ferrersRankSpaces`,
  `Papers.«arxiv-2209.05114».ferrersRankSpaceCount`,
  `Papers.«arxiv-2209.05114».ferrersRankDensity`,
  `Papers.«arxiv-2209.05114».ferrersRankDensityAt`,
  `Papers.«arxiv-2209.05114».ferrersRankDensity_eq_at`,
  `Papers.«arxiv-2209.05114».ferrersRankDensityAt_nonneg`,
  `Papers.«arxiv-2209.05114».ferrersRankDensityAt_le_one`,
  `Papers.«arxiv-2209.05114».ferrersRankDensityAt_dist_one`.
- Haglund ball degree bound and projective low-rank line incidence for `\label{def:ball}` and
  `\label{thm:sparsedense}` (`main.tex:1147–1185`):
  `Papers.«arxiv-2209.05114».haglundBallPoly_natDegree_le_card`,
  `Papers.«arxiv-2209.05114».lowRankLines`, `Papers.«arxiv-2209.05114».grassmannSupported`,
  `Papers.«arxiv-2209.05114».badSubspaces`, `Papers.«arxiv-2209.05114».lineCount`,
  `Papers.«arxiv-2209.05114».mem_badSubspaces_iff`.
-/

public section

open Filter Topology
open scoped Matrix Polynomial

namespace Papers.arxiv_2209_05114

open Combinatorics RankMetric

/-! ### Prime-power index carrier and canonical finite fields -/

/-- The subtype of natural-number prime powers `q = p ^ e` (`p` prime, `1 ≤ e`), indexing finite
field cardinalities in `q → +∞` asymptotics. -/
abbrev PrimePow := {q : ℕ // IsPrimePow q}

/-- Every prime power `q : PrimePow` is at least `2`. -/
theorem two_le_primePow (q : PrimePow) : 2 ≤ q.1 := q.2.two_le

/-- `PrimePow` is inhabited by `2`. -/
scoped instance instInhabitedPrimePow : Inhabited PrimePow := ⟨⟨2, Nat.prime_two.isPrimePow⟩⟩

/-- There are infinitely many prime powers, witnessed via the infinitude of primes. -/
scoped instance instInfinitePrimePow : Infinite PrimePow := by
  rw [← not_finite_iff_infinite]
  intro hfin
  let _ : Fintype PrimePow := Fintype.ofFinite PrimePow
  obtain ⟨p, hgt, hp⟩ := Nat.exists_infinite_primes
    ((Finset.univ : Finset PrimePow).sup Subtype.val + 1)
  have hle : p ≤ (Finset.univ : Finset PrimePow).sup Subtype.val :=
    Finset.le_sup (f := Subtype.val) (Finset.mem_univ (⟨p, hp.isPrimePow⟩ : PrimePow))
  omega

/-- The `Filter.atTop` filter on `PrimePow` is nontrivial (`NeBot`). -/
scoped instance instNeBotAtTopPrimePow : Filter.NeBot (Filter.atTop : Filter PrimePow) :=
  Filter.atTop_neBot

/-- The underlying natural-number value `q.1` tends to `+∞` along `Filter.atTop` on `PrimePow`. -/
theorem tendsto_val_primePow_atTop :
    Filter.Tendsto (Subtype.val : PrimePow → ℕ) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦
    let ⟨p, hpb, hp⟩ := Nat.exists_infinite_primes b
    ⟨⟨p, hp.isPrimePow⟩, fun _ hq ↦ hpb.trans hq⟩

/-- Real-cast prime powers `(q.1 : ℝ)` tend to `+∞` along `Filter.atTop` on `PrimePow`. -/
theorem tendsto_cast_primePow_atTop :
    Filter.Tendsto (fun q : PrimePow ↦ (q.1 : ℝ)) Filter.atTop Filter.atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_val_primePow_atTop

/-- Asymptotic equivalence `qBinom q a b / q ^ (b * (a - b)) → 1` along `q : PrimePow` for
`b ≤ a`. -/
theorem tendsto_qBinom_div_pow_primePow {a b : ℕ} (hba : b ≤ a) :
    Filter.Tendsto (fun q : PrimePow ↦ qBinom (q.1 : ℝ) a b / (q.1 : ℝ) ^ (b * (a - b)))
      Filter.atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_qBinomConst_atTop.comp tendsto_cast_primePow_atTop) ?_ ?_
  · filter_upwards with q
    have hq1 : (1 : ℝ) < (q.1 : ℝ) := by
      exact_mod_cast (by have := two_le_primePow q; omega : 1 < q.1)
    exact (one_le_div (pow_pos (zero_lt_one.trans hq1) _)).mpr (pow_mul_sub_le_qBinom hq1 hba)
  · filter_upwards with q
    have hq1 : (1 : ℝ) < (q.1 : ℝ) := by
      exact_mod_cast (by have := two_le_primePow q; omega : 1 < q.1)
    exact (div_le_iff₀ (pow_pos (zero_lt_one.trans hq1) _)).mpr
      (qBinom_le_qBinomConst_mul_pow hq1 hba)

/-- Canonical finite field of cardinality `q.1` associated with a prime power `q : PrimePow`,
realized as `GaloisField p e` for the prime-power decomposition `p ^ e = q.1`. -/
@[expose] def PrimePowField (q : PrimePow) : Type :=
  let h := (isPrimePow_nat_iff q.1).mp q.2
  @GaloisField h.choose ⟨h.choose_spec.choose_spec.1⟩ h.choose_spec.choose

/-- Field structure on `PrimePowField q`. -/
noncomputable instance instFieldPrimePowField (q : PrimePow) : Field (PrimePowField q) :=
  let h := (isPrimePow_nat_iff q.1).mp q.2
  show Field (@GaloisField h.choose ⟨h.choose_spec.choose_spec.1⟩ h.choose_spec.choose) from
    inferInstance

/-- `Fintype` structure on `PrimePowField q`. -/
noncomputable instance instFintypePrimePowField (q : PrimePow) : Fintype (PrimePowField q) :=
  let h := (isPrimePow_nat_iff q.1).mp q.2
  @Fintype.ofFinite (PrimePowField q)
    (show Finite (@GaloisField h.choose ⟨h.choose_spec.choose_spec.1⟩ h.choose_spec.choose) from
      inferInstance)

/-- Classical decidable equality on `PrimePowField q`. -/
noncomputable instance instDecidableEqPrimePowField (q : PrimePow) :
    DecidableEq (PrimePowField q) := Classical.decEq (PrimePowField q)

/-- The `Nat.card` of `PrimePowField q` equals `q.1`. -/
theorem natCard_primePowField (q : PrimePow) : Nat.card (PrimePowField q) = q.1 := by
  let h := (isPrimePow_nat_iff q.1).mp q.2
  exact (@GaloisField.card h.choose ⟨h.choose_spec.choose_spec.1⟩ h.choose_spec.choose
    h.choose_spec.choose_spec.2.1.ne').trans h.choose_spec.choose_spec.2.2

/-- The `Fintype.card` of `PrimePowField q` equals `q.1`. -/
@[simp]
theorem card_primePowField (q : PrimePow) : Fintype.card (PrimePowField q) = q.1 := by
  rw [← Nat.card_eq_fintype_card, natCard_primePowField]

/-! ### Ferrers rank-space finsets, counts, and density function -/

private lemma card_filter_univ_eq_natCard {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] : (Finset.univ.filter P).card = Nat.card {x : α // P x} := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]

/-- The finite set of `k`-dimensional `[B, d]`-spaces over a finite field `F`. -/
noncomputable def ferrersRankSpaces (F : Type*) [Field F] [Fintype F] {n m : ℕ}
    (B : FerrersBoard n m) (k d : ℕ) : Finset (Submodule F (Matrix (Fin n) (Fin m) F)) :=
  @Finset.filter _ (fun C ↦ IsFerrersRankSpace F B d C ∧ Module.finrank F C = k)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `ferrersRankSpaces`. -/
theorem ferrersRankSpaces_def (F : Type*) [Field F] [Fintype F] {n m : ℕ}
    (B : FerrersBoard n m) (k d : ℕ) :
    ferrersRankSpaces F B k d =
      @Finset.filter _ (fun C ↦ IsFerrersRankSpace F B d C ∧ Module.finrank F C = k)
        (Classical.decPred _) Finset.univ := by rfl

/-- Membership characterization for `ferrersRankSpaces`. -/
@[simp]
theorem mem_ferrersRankSpaces {F : Type*} [Field F] [Fintype F] {n m : ℕ}
    {B : FerrersBoard n m} {k d : ℕ} {C : Submodule F (Matrix (Fin n) (Fin m) F)} :
    C ∈ ferrersRankSpaces F B k d ↔ IsFerrersRankSpace F B d C ∧ Module.finrank F C = k := by
  simp [ferrersRankSpaces]

/-- The number of `k`-dimensional `[B, d]`-spaces over a field `F` (via `Nat.card`). -/
noncomputable def ferrersRankSpaceCount (F : Type*) [Field F] {n m : ℕ}
    (B : FerrersBoard n m) (k d : ℕ) : ℕ :=
  Nat.card {C : Submodule F (Matrix (Fin n) (Fin m) F) //
    IsFerrersRankSpace F B d C ∧ Module.finrank F C = k}

/-- Definitional unfolding of `ferrersRankSpaceCount`. -/
theorem ferrersRankSpaceCount_def (F : Type*) [Field F] {n m : ℕ}
    (B : FerrersBoard n m) (k d : ℕ) :
    ferrersRankSpaceCount F B k d =
      Nat.card {C : Submodule F (Matrix (Fin n) (Fin m) F) //
        IsFerrersRankSpace F B d C ∧ Module.finrank F C = k} := by rfl

/-- Over a finite field `F`, the cardinality of `ferrersRankSpaces F B k d` equals
`ferrersRankSpaceCount F B k d`. -/
@[simp]
theorem card_ferrersRankSpaces (F : Type*) [Field F] [Fintype F] {n m : ℕ}
    (B : FerrersBoard n m) (k d : ℕ) :
    (ferrersRankSpaces F B k d).card = ferrersRankSpaceCount F B k d := by
  rw [ferrersRankSpaces_def, ferrersRankSpaceCount_def, card_filter_univ_eq_natCard]

/-- Isomorphic fields have equal `Nat.card` counts of `k`-dimensional `[B, d]`-spaces. -/
theorem ferrersRankSpaceCount_congr_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) {n m : ℕ} (B : FerrersBoard n m) (k d : ℕ) :
    ferrersRankSpaceCount F₁ B k d = ferrersRankSpaceCount F₂ B k d := by
  rw [ferrersRankSpaceCount_def, ferrersRankSpaceCount_def]
  refine Nat.card_congr
    { toFun C := ⟨mapMatrixSubmodule e C.1, C.2.1.map_ringEquiv e,
        (finrank_mapMatrixSubmodule e C.1).trans C.2.2⟩
      invFun D := ⟨mapMatrixSubmodule e.symm D.1, D.2.1.map_ringEquiv e.symm,
        (finrank_mapMatrixSubmodule e.symm D.1).trans D.2.2⟩
      left_inv C := Subtype.ext <| Submodule.ext fun M ↦ by
        simp only [mem_mapMatrixSubmodule]
        rw [show (M.map e.symm.symm).map e.symm = M by ext i j; simp]
      right_inv D := Subtype.ext <| Submodule.ext fun N ↦ by
        simp only [mem_mapMatrixSubmodule]
        rw [show (N.map e.symm).map e.symm.symm = N by ext i j; simp] }

/-- At dimension `k = 0`, the unique `0`-dimensional `[B, d]`-space is `⊥`, so the count is `1`. -/
@[simp]
theorem ferrersRankSpaceCount_zero_dim (F : Type*) [Field F] {n m : ℕ}
    (B : FerrersBoard n m) (d : ℕ) : ferrersRankSpaceCount F B 0 d = 1 := by
  rw [ferrersRankSpaceCount_def]
  exact @Nat.card_unique _
    ⟨⟨⊥, isFerrersRankSpace_bot F B d, finrank_bot F (Matrix (Fin n) (Fin m) F)⟩⟩
    ⟨fun a b ↦ Subtype.ext <|
      (Submodule.finrank_eq_zero.mp a.2.2).trans (Submodule.finrank_eq_zero.mp b.2.2).symm⟩

/-- Every `k`-dimensional `[B, d]`-space is a `k`-dimensional subspace of `B.supportedMatrices F`,
bounding `ferrersRankSpaceCount F B k d` above by `qBinom (Fintype.card F) B.cells.card k`. -/
theorem ferrersRankSpaceCount_le_qBinom (F : Type*) [Field F] [Fintype F] {n m : ℕ}
    (B : FerrersBoard n m) (k d : ℕ) :
    ferrersRankSpaceCount F B k d ≤ qBinom (Fintype.card F) B.cells.card k := by
  rw [ferrersRankSpaceCount_def, ← Nat.card_eq_fintype_card, ← B.finrank_supportedMatrices F,
    ← Submodule.natCard_le_and_finrank_eq (B.supportedMatrices F) k]
  exact Nat.card_le_card_of_injective
    (fun C ↦ ⟨C.1, (isFerrersRankSpace_iff.mp C.2.1).1, C.2.2⟩)
    (fun _ _ h ↦ Subtype.ext (congrArg (fun z ↦ z.1) h))

/-- At minimum rank `d = 1`, every `k`-dimensional subspace of `B.supportedMatrices F` is a
`[B, 1]`-space, so `ferrersRankSpaceCount F B k 1 = qBinom (Fintype.card F) B.cells.card k`. -/
@[simp]
theorem ferrersRankSpaceCount_dist_one (F : Type*) [Field F] [Fintype F] {n m : ℕ}
    (B : FerrersBoard n m) (k : ℕ) :
    ferrersRankSpaceCount F B k 1 = qBinom (Fintype.card F) B.cells.card k := by
  rw [ferrersRankSpaceCount_def, ← Nat.card_eq_fintype_card, ← B.finrank_supportedMatrices F,
    ← Submodule.natCard_le_and_finrank_eq (B.supportedMatrices F) k]
  have hfull := isFerrersRankSpace_iff.mp (isFerrersRankSpace_supportedMatrices_one F B)
  exact Nat.card_congr
    { toFun C := ⟨C.1, (isFerrersRankSpace_iff.mp C.2.1).1, C.2.2⟩
      invFun C := ⟨C.1, isFerrersRankSpace_iff.mpr
        ⟨C.2.1, fun M hM hne ↦ hfull.2 M (C.2.1 hM) hne⟩, C.2.2⟩
      left_inv _ := Subtype.ext rfl
      right_inv _ := Subtype.ext rfl }

/-- The density of `k`-dimensional `[B, d]`-spaces among all `k`-dimensional subspaces of
`B.supportedMatrices F` over a finite field `F`. -/
noncomputable def ferrersRankDensity (F : Type*) [Field F] [Fintype F] {n m : ℕ}
    (B : FerrersBoard n m) (k d : ℕ) : ℝ :=
  (ferrersRankSpaceCount F B k d : ℝ) / ((qBinom (Fintype.card F) B.cells.card k : ℕ) : ℝ)

/-- Definitional unfolding of `ferrersRankDensity`. -/
theorem ferrersRankDensity_def (F : Type*) [Field F] [Fintype F] {n m : ℕ}
    (B : FerrersBoard n m) (k d : ℕ) :
    ferrersRankDensity F B k d =
      (ferrersRankSpaceCount F B k d : ℝ) /
        ((qBinom (Fintype.card F) B.cells.card k : ℕ) : ℝ) := by rfl

/-- Invariance of `ferrersRankDensity` under field isomorphisms `e : F₁ ≃+* F₂`. -/
theorem ferrersRankDensity_congr_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Fintype F₁]
    [Field F₂] [Fintype F₂] (e : F₁ ≃+* F₂) {n m : ℕ}
    (B : FerrersBoard n m) (k d : ℕ) :
    ferrersRankDensity F₁ B k d = ferrersRankDensity F₂ B k d := by
  rw [ferrersRankDensity_def, ferrersRankDensity_def,
    ferrersRankSpaceCount_congr_ringEquiv e B k d, Fintype.card_congr e.toEquiv]

/-- The prime-power density function `δ_q(B, k, d)` evaluated on the canonical finite field
`PrimePowField q` of cardinality `q.1`. -/
noncomputable def ferrersRankDensityAt (q : PrimePow) {n m : ℕ}
    (B : FerrersBoard n m) (k d : ℕ) : ℝ :=
  ferrersRankDensity (PrimePowField q) B k d

/-- Definitional unfolding of `ferrersRankDensityAt`. -/
theorem ferrersRankDensityAt_def (q : PrimePow) {n m : ℕ}
    (B : FerrersBoard n m) (k d : ℕ) :
    ferrersRankDensityAt q B k d = ferrersRankDensity (PrimePowField q) B k d := by rfl

/-- Over any finite field `F` with `hq : IsPrimePow (Fintype.card F)`, `ferrersRankDensity F B k d`
agrees with `ferrersRankDensityAt ⟨Fintype.card F, hq⟩ B k d`. -/
theorem ferrersRankDensity_eq_at (F : Type*) [Field F] [Fintype F]
    (hq : IsPrimePow (Fintype.card F)) {n m : ℕ}
    (B : FerrersBoard n m) (k d : ℕ) :
    ferrersRankDensity F B k d = ferrersRankDensityAt ⟨Fintype.card F, hq⟩ B k d :=
  let q : PrimePow := ⟨Fintype.card F, hq⟩
  ferrersRankDensity_congr_ringEquiv
    (FiniteField.ringEquivOfCardEq (card_primePowField q).symm) B k d

/-- The density `ferrersRankDensityAt q B k d` is always nonnegative. -/
theorem ferrersRankDensityAt_nonneg (q : PrimePow) {n m : ℕ}
    (B : FerrersBoard n m) (k d : ℕ) : 0 ≤ ferrersRankDensityAt q B k d := by
  rw [ferrersRankDensityAt_def, ferrersRankDensity_def]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The density `ferrersRankDensityAt q B k d` never exceeds `1`. -/
theorem ferrersRankDensityAt_le_one (q : PrimePow) {n m : ℕ}
    (B : FerrersBoard n m) (k d : ℕ) : ferrersRankDensityAt q B k d ≤ 1 := by
  rw [ferrersRankDensityAt_def, ferrersRankDensity_def]
  exact div_le_one_of_le₀
    (Nat.cast_le.mpr (ferrersRankSpaceCount_le_qBinom (PrimePowField q) B k d))
    (Nat.cast_nonneg _)

/-- `ferrersRankDensityAt` is bounded above along `Filter.atTop` on `PrimePow`. -/
theorem isBoundedUnder_ferrersRankDensityAt {n m : ℕ}
    (B : FerrersBoard n m) (k d : ℕ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop fun q ↦ ferrersRankDensityAt q B k d :=
  Filter.isBoundedUnder_of ⟨1, fun q ↦ ferrersRankDensityAt_le_one q B k d⟩

/-- `ferrersRankDensityAt` is cobounded above along `Filter.atTop` on `PrimePow`, since every
eventual upper bound is nonnegative. -/
theorem isCoboundedUnder_ferrersRankDensityAt {n m : ℕ}
    (B : FerrersBoard n m) (k d : ℕ) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop fun q ↦ ferrersRankDensityAt q B k d :=
  Filter.isCoboundedUnder_le_of_le Filter.atTop fun q ↦ ferrersRankDensityAt_nonneg q B k d

/-- At dimension `k = 0`, `ferrersRankDensityAt q B 0 d = 1`. -/
@[simp]
theorem ferrersRankDensityAt_zero_dim (q : PrimePow) {n m : ℕ}
    (B : FerrersBoard n m) (d : ℕ) : ferrersRankDensityAt q B 0 d = 1 := by
  simp [ferrersRankDensityAt_def, ferrersRankDensity_def]

/-- At minimum rank `d = 1`, `ferrersRankDensityAt q B k 1 = 1` whenever `k ≤ B.cells.card`. -/
theorem ferrersRankDensityAt_dist_one (q : PrimePow) {n m k : ℕ}
    (B : FerrersBoard n m) (k_le : k ≤ B.cells.card) :
    ferrersRankDensityAt q B k 1 = 1 := by
  rw [ferrersRankDensityAt_def, ferrersRankDensity_def, ferrersRankSpaceCount_dist_one,
    card_primePowField, qBinom_natCast]
  exact div_self (qBinom_pos (Nat.cast_nonneg _) k_le).ne'

/-! ### Haglund ball degree bound and projective low-rank line incidence -/

/-- For every Ferrers board `B` and integer `r`, the degree of `haglundBallPoly B r` is at most
the number of cells `B.cells.card`. -/
theorem haglundBallPoly_natDegree_le_card {n m : ℕ} (B : FerrersBoard n m) (r : ℕ) :
    (haglundBallPoly B r).natDegree ≤ B.cells.card := by
  rw [haglundBallPoly_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
  rw [haglundRankPoly_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun C hC ↦ ?_
  obtain ⟨hsub, hcard, _⟩ := mem_nonAttackingRooks.mp hC
  have hi_le : i ≤ B.cells.card := hcard ▸ Finset.card_le_card hsub
  have h1 : ((Polynomial.X - 1 : ℤ[X]) ^ i).natDegree ≤ i := by
    calc ((Polynomial.X - 1 : ℤ[X]) ^ i).natDegree
        ≤ i * (Polynomial.X - 1 : ℤ[X]).natDegree := Polynomial.natDegree_pow_le
      _ ≤ i * 1 := Nat.mul_le_mul_left i (by
          rw [show (Polynomial.X - 1 : ℤ[X]) = Polynomial.X - Polynomial.C 1 from by simp,
            Polynomial.natDegree_X_sub_C])
      _ = i := mul_one i
  calc ((Polynomial.X - 1 : ℤ[X]) ^ i *
          Polynomial.X ^ (B.cells.card - i - rookInv B C)).natDegree
      ≤ ((Polynomial.X - 1 : ℤ[X]) ^ i).natDegree +
          (Polynomial.X ^ (B.cells.card - i - rookInv B C) : ℤ[X]).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ i + (B.cells.card - i - rookInv B C) := by
        rw [Polynomial.natDegree_X_pow]; exact Nat.add_le_add_right h1 _
    _ ≤ B.cells.card := by omega

private lemma rank_pos_of_ne_zero {F : Type*} [Field F] {n m : ℕ}
    {M : Matrix (Fin n) (Fin m) F} (hM : M ≠ 0) : 1 ≤ M.rank := by
  by_contra hlt
  have hr0 : M.rank = 0 := by omega
  rw [Matrix.rank_eq_finrank_span_cols, Submodule.finrank_eq_zero, Submodule.span_eq_bot] at hr0
  exact hM (Matrix.ext fun i j ↦ congrFun (hr0 (M.col j) ⟨j, rfl⟩) i)

private lemma rank_smul_le {F : Type*} [Field F] {n m : ℕ}
    (c : F) (M : Matrix (Fin n) (Fin m) F) : (c • M).rank ≤ M.rank := by
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨j, rfl⟩
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨j, rfl⟩)

/-- The finite set of `1`-dimensional subspaces of `B.supportedMatrices F` whose elements all have
matrix rank at most `r`. -/
noncomputable def lowRankLines (F : Type*) [Field F] [Fintype F] {n m : ℕ}
    (B : FerrersBoard n m) (r : ℕ) :
    Finset (Submodule F (Matrix (Fin n) (Fin m) F)) :=
  @Finset.filter _
    (fun W ↦ W ≤ B.supportedMatrices F ∧ Module.finrank F W = 1 ∧ ∀ M ∈ W, M.rank ≤ r)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `lowRankLines`. -/
theorem lowRankLines_def (F : Type*) [Field F] [Fintype F] {n m : ℕ}
    (B : FerrersBoard n m) (r : ℕ) :
    lowRankLines F B r =
      @Finset.filter _
        (fun W ↦ W ≤ B.supportedMatrices F ∧ Module.finrank F W = 1 ∧ ∀ M ∈ W, M.rank ≤ r)
        (Classical.decPred _) Finset.univ := by rfl

/-- Membership characterization for `lowRankLines`. -/
@[simp]
theorem mem_lowRankLines {F : Type*} [Field F] [Fintype F] {n m : ℕ}
    {B : FerrersBoard n m} {r : ℕ}
    {W : Submodule F (Matrix (Fin n) (Fin m) F)} :
    W ∈ lowRankLines F B r ↔
      W ≤ B.supportedMatrices F ∧ Module.finrank F W = 1 ∧ ∀ M ∈ W, M.rank ≤ r := by
  simp [lowRankLines]

/-- Fiber decomposition of the rank-`≤ r` ball in `B.supportedMatrices F` into `0` and the nonzero
lines in `lowRankLines F B r`, each of size `Fintype.card F - 1`. -/
theorem card_lowRankLines_mul_sub_one (F : Type*) [Field F] [Fintype F]
    {n m : ℕ} (B : FerrersBoard n m) (r : ℕ) :
    1 + (lowRankLines F B r).card * (Fintype.card F - 1) =
      Nat.card {M : B.supportedMatrices F // M.1.rank ≤ r} := by
  classical
  let S := B.supportedMatrices F
  have : Fintype S := Fintype.ofFinite S
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let ball : Finset S := Finset.univ.filter fun M : S ↦ M.1.rank ≤ r
  let nzBall : Finset S := Finset.univ.filter fun M : S ↦ M ≠ 0 ∧ M.1.rank ≤ r
  have hball_eq : ball = insert (0 : S) nzBall := by
    ext M
    simp only [ball, nzBall, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rcases eq_or_ne M 0 with rfl | hne <;> simp [Matrix.rank_zero, *]
  have h0_notMem : (0 : S) ∉ nzBall := by simp [nzBall]
  change _ = ball.card
  rw [hball_eq, Finset.card_insert_of_notMem h0_notMem, add_comm 1]
  congr 1
  have hbiU : nzBall = (lowRankLines F B r).biUnion
      (fun W ↦ Finset.univ.filter fun M : S ↦ M ≠ 0 ∧ M.1 ∈ W) := by
    ext M
    simp only [nzBall, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_lowRankLines]
    refine ⟨fun ⟨hne, hr⟩ ↦ ?_, fun ⟨W, ⟨_, _, hW⟩, hne, hMW⟩ ↦ ⟨hne, hW M.1 hMW⟩⟩
    have hM0 : M.1 ≠ 0 := fun h ↦ hne (Subtype.ext h)
    refine ⟨F ∙ M.1, ⟨Submodule.span_le.mpr (Set.singleton_subset_iff.mpr M.2),
      finrank_span_singleton hM0, ?_⟩, hne, Submodule.mem_span_singleton_self M.1⟩
    intro N hN
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hN
    exact (rank_smul_le c M.1).trans hr
  have hdisj : (lowRankLines F B r : Set (Submodule F (Matrix (Fin n) (Fin m) F))).PairwiseDisjoint
      (fun W ↦ Finset.univ.filter fun M : S ↦ M ≠ 0 ∧ M.1 ∈ W) := by
    intro W₁ hW₁ W₂ hW₂ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro M h₁ h₂
    rcases Finset.mem_filter.mp h₁ with ⟨_, hM0, hMW₁⟩
    rcases Finset.mem_filter.mp h₂ with ⟨_, _, hMW₂⟩
    have hM1 : M.1 ≠ 0 := fun h ↦ hM0 (Subtype.ext h)
    have hspan₁ := Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hMW₁))
      ((finrank_span_singleton hM1).trans (mem_lowRankLines.mp hW₁).2.1.symm)
    have hspan₂ := Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hMW₂))
      ((finrank_span_singleton hM1).trans (mem_lowRankLines.mp hW₂).2.1.symm)
    exact hne (hspan₁.symm.trans hspan₂)
  rw [hbiU, Finset.card_biUnion hdisj]
  have hfiber : ∀ W ∈ lowRankLines F B r,
      (Finset.univ.filter fun M : S ↦ M ≠ 0 ∧ M.1 ∈ W).card = Fintype.card F - 1 := by
    intro W hW
    rcases mem_lowRankLines.mp hW with ⟨hWS, hdimW, _⟩
    have : Fintype W := Fintype.ofFinite W
    have hcardW : Fintype.card W = Fintype.card F := by
      rw [Module.card_eq_pow_finrank (K := F) (V := W), hdimW, pow_one]
    have hsub : (Finset.univ.filter fun M : S ↦ M ≠ 0 ∧ M.1 ∈ W).card =
        (Finset.univ.erase (0 : W)).card := by
      refine Finset.card_bij (fun M hM ↦ ⟨M.1, (Finset.mem_filter.mp hM).2.2⟩) ?_
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun z ↦ z.1) h)) ?_
      · intro M hM
        refine Finset.mem_erase.mpr ⟨fun h0 ↦ ?_, Finset.mem_univ _⟩
        exact (Finset.mem_filter.mp hM).2.1 (Subtype.ext (congrArg (fun z : W ↦ z.1) h0))
      · intro x hx
        refine ⟨⟨x.1, hWS x.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun h0 ↦ ?_, x.2⟩⟩,
          Subtype.ext rfl⟩
        exact (Finset.mem_erase.mp hx).1 (Subtype.ext (congrArg (fun z : S ↦ z.1) h0))
    rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ (0 : W)), Finset.card_univ, hcardW]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]

private lemma tendsto_sum_range_zero {D : ℕ} (f : ℕ → ℝ → ℝ)
    (hf : ∀ i < D, Filter.Tendsto (f i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun x : ℝ ↦ ∑ i ∈ Finset.range D, f i x) Filter.atTop (nhds 0) := by
  induction D with
  | zero => simp
  | succ m ih =>
    have h1 := ih fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)
    have hadd : Filter.Tendsto (fun x : ℝ ↦ (∑ i ∈ Finset.range m, f i x) + f m x)
        Filter.atTop (nhds 0) := by simpa using h1.add (hf m (Nat.lt_succ_self m))
    exact hadd.congr fun x ↦ (Finset.sum_range_succ (fun i ↦ f i x) m).symm

private lemma sum_range_div_pow (Q : ℝ[X]) (D : ℕ) {x : ℝ} (hx : x ≠ 0) :
    (∑ i ∈ Finset.range D, Q.coeff i * x ^ i) / x ^ D =
      ∑ i ∈ Finset.range D, Q.coeff i * (x⁻¹) ^ (D - i) := by
  have hdiv : ∀ m : ℕ, (∑ i ∈ Finset.range m, Q.coeff i * x ^ i) / x ^ D =
      ∑ i ∈ Finset.range m, (Q.coeff i * x ^ i) / x ^ D := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, add_div, ih, Finset.sum_range_succ]
  rw [hdiv]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hlt : i < D := Finset.mem_range.mp hi
  rw [show x ^ D = x ^ i * x ^ (D - i) by rw [← pow_add, Nat.add_sub_of_le hlt.le], inv_pow]
  field_simp [hx]

private lemma tendsto_eval_div_pow_natDegree (Q : ℝ[X]) :
    Filter.Tendsto (fun x : ℝ ↦ Q.eval x / x ^ Q.natDegree)
      Filter.atTop (nhds Q.leadingCoeff) := by
  set D := Q.natDegree
  have hsum : Filter.Tendsto (fun x : ℝ ↦ ∑ i ∈ Finset.range D, Q.coeff i * (x⁻¹) ^ (D - i))
      Filter.atTop (nhds 0) :=
    tendsto_sum_range_zero _ fun i hi ↦ by
      have hpow : Filter.Tendsto (fun x : ℝ ↦ (x⁻¹) ^ (D - i)) Filter.atTop (nhds (0 : ℝ)) := by
        simpa [zero_pow (by omega : D - i ≠ 0)] using
          (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow (D - i)
      simpa using hpow.const_mul (Q.coeff i)
  have hlim : Filter.Tendsto
      (fun x : ℝ ↦ (∑ i ∈ Finset.range D, Q.coeff i * (x⁻¹) ^ (D - i)) + Q.leadingCoeff)
      Filter.atTop (nhds Q.leadingCoeff) := by simpa using hsum.add tendsto_const_nhds
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_div, Polynomial.leadingCoeff,
    mul_div_cancel_right₀ _ (pow_ne_zero D hx.ne'), sum_range_div_pow Q D hx.ne']

/-- For any integer polynomial `P : ℤ[X]`, `P.eval q / q ^ P.natDegree` tends to `P.leadingCoeff`
along prime powers `q : PrimePow`. -/
theorem tendsto_eval_intPoly_div_pow_primePow (P : ℤ[X]) :
    Filter.Tendsto (fun q : PrimePow ↦ ((P.eval (q.1 : ℤ) : ℤ) : ℝ) / (q.1 : ℝ) ^ P.natDegree)
      Filter.atTop (nhds (P.leadingCoeff : ℝ)) := by
  let Q : ℝ[X] := P.map (Int.castRingHom ℝ)
  have hdeg : Q.natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective P
  have hlead : Q.leadingCoeff = (P.leadingCoeff : ℝ) := by
    rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective P]; rfl
  have hcomp := (tendsto_eval_div_pow_natDegree Q).comp tendsto_cast_primePow_atTop
  rw [hdeg, hlead] at hcomp
  refine hcomp.congr fun q ↦ ?_
  dsimp only [Function.comp_def, Q]; congr 1
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range,
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective]; simp

private lemma one_le_eval_haglundBallPoly (q : PrimePow) {n m : ℕ}
    (B : FerrersBoard n m) (r : ℕ) :
    1 ≤ (haglundBallPoly B r).eval (q.1 : ℤ) := by
  have hev := eval_haglundBallPoly_eq_card_rank_le (PrimePowField q) B r
  rw [card_primePowField] at hev; rw [hev]
  have : Finite {M : B.supportedMatrices (PrimePowField q) // M.1.rank ≤ r} :=
    Finite.of_injective Subtype.val Subtype.val_injective
  have : Nonempty {M : B.supportedMatrices (PrimePowField q) // M.1.rank ≤ r} :=
    ⟨⟨0, by simp [Matrix.rank_zero]⟩⟩
  exact_mod_cast Nat.succ_le_of_lt Nat.card_pos

/-- The leading coefficient of `haglundBallPoly B r` is strictly positive for all `B` and `r`. -/
theorem leadingCoeff_haglundBallPoly_pos {n m : ℕ} (B : FerrersBoard n m) (r : ℕ) :
    0 < (haglundBallPoly B r).leadingCoeff := by
  let P := haglundBallPoly B r
  have h1 : 1 ≤ P.eval ((default : PrimePow).1 : ℤ) := one_le_eval_haglundBallPoly default B r
  have hlead_ne : P.leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦ by rw [h0, Polynomial.eval_zero] at h1; omega
  have hnonneg : (0 : ℝ) ≤ (P.leadingCoeff : ℝ) := by
    refine ge_of_tendsto' (tendsto_eval_intPoly_div_pow_primePow P) fun q ↦ ?_
    have hq1 : 1 ≤ P.eval (q.1 : ℤ) := one_le_eval_haglundBallPoly q B r
    have hnum : (0 : ℝ) ≤ ((P.eval (q.1 : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (0 : ℤ) ≤ P.eval (q.1 : ℤ))
    exact div_nonneg hnum (by positivity)
  have hnonneg_int : 0 ≤ P.leadingCoeff := by exact_mod_cast hnonneg
  change 0 < P.leadingCoeff; omega

/-- Real-cast identity expressing `(lowRankLines (PrimePowField q) B r).card * (q - 1)` as
`(haglundBallPoly B r).eval q - 1`. -/
theorem card_lowRankLines_cast_eq (q : PrimePow) {n m : ℕ}
    (B : FerrersBoard n m) (r : ℕ) :
    ((lowRankLines (PrimePowField q) B r).card : ℝ) * ((q.1 : ℝ) - 1) =
      ((haglundBallPoly B r).eval (q.1 : ℤ) : ℤ) - 1 := by
  have hnat := card_lowRankLines_mul_sub_one (PrimePowField q) B r
  have hev := eval_haglundBallPoly_eq_card_rank_le (PrimePowField q) B r
  rw [card_primePowField] at hnat hev
  have hq2 : 1 ≤ q.1 := Nat.one_le_of_lt (two_le_primePow q)
  have hcast : ((1 + (lowRankLines (PrimePowField q) B r).card * (q.1 - 1) : ℕ) : ℤ) =
      (haglundBallPoly B r).eval (q.1 : ℤ) := by rw [hnat, ← hev]
  have hreal : (1 : ℝ) + ((lowRankLines (PrimePowField q) B r).card : ℝ) * ((q.1 : ℝ) - 1) =
      (((haglundBallPoly B r).eval (q.1 : ℤ) : ℤ) : ℝ) := by
    simpa [Nat.cast_sub hq2] using congrArg (Int.cast (R := ℝ)) hcast
  linarith

/-- Whenever `1 ≤ (haglundBallPoly B r).natDegree`, the normalized low-rank line count
`#(lowRankLines (PrimePowField q) B r) / q ^ (natDegree - 1)` tends to the leading coefficient of
`haglundBallPoly B r`. -/
theorem tendsto_card_lowRankLines_div_pow {n m r : ℕ} {B : FerrersBoard n m}
    (hD : 1 ≤ (haglundBallPoly B r).natDegree) :
    Filter.Tendsto
      (fun q : PrimePow ↦ ((lowRankLines (PrimePowField q) B r).card : ℝ) /
        (q.1 : ℝ) ^ ((haglundBallPoly B r).natDegree - 1))
      Filter.atTop (nhds ((haglundBallPoly B r).leadingCoeff : ℝ)) := by
  let P := haglundBallPoly B r
  set D := P.natDegree
  have hinv : Filter.Tendsto (fun q : PrimePow ↦ (q.1 : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_cast_primePow_atTop
  have hpow0 : Filter.Tendsto (fun q : PrimePow ↦ ((q.1 : ℝ)⁻¹) ^ D) Filter.atTop (nhds 0) := by
    simpa [zero_pow (by omega : D ≠ 0)] using hinv.pow D
  have hrat : Filter.Tendsto (fun q : PrimePow ↦ (1 - (q.1 : ℝ)⁻¹)⁻¹) Filter.atTop (nhds 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).inv₀
      (by norm_num : (1 : ℝ) - 0 ≠ 0)
  have hlim : Filter.Tendsto
      (fun q : PrimePow ↦ (((P.eval (q.1 : ℤ) : ℤ) : ℝ) / (q.1 : ℝ) ^ D - ((q.1 : ℝ)⁻¹) ^ D) *
        (1 - (q.1 : ℝ)⁻¹)⁻¹)
      Filter.atTop (nhds (P.leadingCoeff : ℝ)) := by
    simpa using ((tendsto_eval_intPoly_div_pow_primePow P).sub hpow0).mul hrat
  refine hlim.congr fun q ↦ ?_
  have hq2 : (2 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast two_le_primePow q
  have hx0 : (q.1 : ℝ) ≠ 0 := by linarith
  have hx1 : (q.1 : ℝ) - 1 ≠ 0 := by linarith
  have hL : ((lowRankLines (PrimePowField q) B r).card : ℝ) =
      (((P.eval (q.1 : ℤ) : ℤ) : ℝ) - 1) / ((q.1 : ℝ) - 1) :=
    (eq_div_iff hx1).mpr (card_lowRankLines_cast_eq q B r)
  rw [hL, inv_pow, show (q.1 : ℝ) ^ D = (q.1 : ℝ) ^ (D - 1) * (q.1 : ℝ) by
    rw [← pow_succ, Nat.sub_add_cancel hD]]
  field_simp [hx0, hx1]

/-- The Grassmannian finset of all `k`-dimensional subspaces of `B.supportedMatrices F`. -/
noncomputable def grassmannSupported (F : Type*) [Field F] [Fintype F] {n m : ℕ}
    (B : FerrersBoard n m) (k : ℕ) :
    Finset (Submodule F (Matrix (Fin n) (Fin m) F)) :=
  @Finset.filter _ (fun U ↦ U ≤ B.supportedMatrices F ∧ Module.finrank F U = k)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `grassmannSupported`. -/
theorem grassmannSupported_def (F : Type*) [Field F] [Fintype F] {n m : ℕ}
    (B : FerrersBoard n m) (k : ℕ) :
    grassmannSupported F B k =
      @Finset.filter _ (fun U ↦ U ≤ B.supportedMatrices F ∧ Module.finrank F U = k)
        (Classical.decPred _) Finset.univ := by rfl

/-- Membership characterization for `grassmannSupported`. -/
@[simp]
theorem mem_grassmannSupported {F : Type*} [Field F] [Fintype F] {n m : ℕ}
    {B : FerrersBoard n m} {k : ℕ}
    {U : Submodule F (Matrix (Fin n) (Fin m) F)} :
    U ∈ grassmannSupported F B k ↔ U ≤ B.supportedMatrices F ∧ Module.finrank F U = k := by
  simp [grassmannSupported]

/-- The cardinality of `grassmannSupported F B k` is `qBinom (Fintype.card F) B.cells.card k`. -/
@[simp]
theorem card_grassmannSupported (F : Type*) [Field F] [Fintype F] {n m : ℕ}
    (B : FerrersBoard n m) (k : ℕ) :
    (grassmannSupported F B k).card = qBinom (Fintype.card F) B.cells.card k := by
  rw [grassmannSupported, card_filter_univ_eq_natCard,
    Submodule.natCard_le_and_finrank_eq (B.supportedMatrices F) k,
    Nat.card_eq_fintype_card, B.finrank_supportedMatrices F]

/-- The finset of `k`-dimensional subspaces of `B.supportedMatrices F` that fail to be
`[B, d]`-spaces. -/
noncomputable def badSubspaces (F : Type*) [Field F] [Fintype F] {n m : ℕ}
    (B : FerrersBoard n m) (k d : ℕ) :
    Finset (Submodule F (Matrix (Fin n) (Fin m) F)) :=
  @Finset.filter _ (fun U ↦ ¬ IsFerrersRankSpace F B d U)
    (Classical.decPred _) (grassmannSupported F B k)

/-- Definitional unfolding of `badSubspaces`. -/
theorem badSubspaces_def (F : Type*) [Field F] [Fintype F] {n m : ℕ}
    (B : FerrersBoard n m) (k d : ℕ) :
    badSubspaces F B k d =
      @Finset.filter _ (fun U ↦ ¬ IsFerrersRankSpace F B d U)
        (Classical.decPred _) (grassmannSupported F B k) := by rfl

/-- Complementary partition of `grassmannSupported F B k` into `[B, d]`-spaces and
`badSubspaces F B k d`. -/
theorem count_add_card_badSubspaces (F : Type*) [Field F] [Fintype F] {n m : ℕ}
    (B : FerrersBoard n m) (k d : ℕ) :
    ferrersRankSpaceCount F B k d + (badSubspaces F B k d).card =
      qBinom (Fintype.card F) B.cells.card k := by
  classical
  have hgood : ferrersRankSpaceCount F B k d =
      ((grassmannSupported F B k).filter fun U ↦ IsFerrersRankSpace F B d U).card := by
    rw [← card_ferrersRankSpaces]
    congr 1; ext U
    simp only [mem_ferrersRankSpaces, Finset.mem_filter, mem_grassmannSupported]
    exact ⟨fun ⟨hC, hk⟩ ↦ ⟨⟨(isFerrersRankSpace_iff.mp hC).1, hk⟩, hC⟩,
      fun ⟨⟨_, hk⟩, hC⟩ ↦ ⟨hC, hk⟩⟩
  rw [hgood, badSubspaces, Finset.filter_congr_decidable,
    Finset.card_filter_add_card_filter_not, card_grassmannSupported]

/-- Complementary density formula `δ_q(B, k, d) = 1 - #(badSubspaces) / qBinom q |B| k`. -/
theorem ferrersRankDensityAt_eq_one_sub (q : PrimePow) {n m k d : ℕ}
    {B : FerrersBoard n m} (hk : k ≤ B.cells.card) :
    ferrersRankDensityAt q B k d =
      1 - ((badSubspaces (PrimePowField q) B k d).card : ℝ) / qBinom (q.1 : ℝ) B.cells.card k := by
  have hqB_pos : (0 : ℝ) < qBinom (q.1 : ℝ) B.cells.card k := qBinom_pos (Nat.cast_nonneg _) hk
  have hpart : (ferrersRankSpaceCount (PrimePowField q) B k d : ℝ) +
      ((badSubspaces (PrimePowField q) B k d).card : ℝ) = qBinom (q.1 : ℝ) B.cells.card k := by
    have h := count_add_card_badSubspaces (PrimePowField q) B k d
    rw [card_primePowField] at h; rw [← qBinom_natCast]; exact_mod_cast h
  rw [ferrersRankDensityAt_def, ferrersRankDensity_def, card_primePowField, qBinom_natCast]
  field_simp [hqB_pos.ne']; linarith

/-- The number of `1`-dimensional subspaces `W ∈ lowRankLines F B (d - 1)` contained in `U`. -/
noncomputable def lineCount (F : Type*) [Field F] [Fintype F] {n m : ℕ}
    (B : FerrersBoard n m) (d : ℕ)
    (U : Submodule F (Matrix (Fin n) (Fin m) F)) : ℕ :=
  (@Finset.filter _ (· ≤ U) (Classical.decPred _) (lowRankLines F B (d - 1))).card

/-- Definitional unfolding of `lineCount`. -/
theorem lineCount_def (F : Type*) [Field F] [Fintype F] {n m : ℕ}
    (B : FerrersBoard n m) (d : ℕ)
    (U : Submodule F (Matrix (Fin n) (Fin m) F)) :
    lineCount F B d U =
      (@Finset.filter _ (· ≤ U) (Classical.decPred _) (lowRankLines F B (d - 1))).card := by rfl

/-- Indicator-sum representation of `lineCount F B d U` over `lowRankLines F B (d - 1)`. -/
theorem lineCount_eq_sum (F : Type*) [Field F] [Fintype F] {n m : ℕ}
    (B : FerrersBoard n m) (d : ℕ)
    (U : Submodule F (Matrix (Fin n) (Fin m) F)) [DecidablePred (· ≤ U)] :
    lineCount F B d U = ∑ W ∈ lowRankLines F B (d - 1), if W ≤ U then 1 else 0 := by
  rw [lineCount, Finset.filter_congr_decidable, Finset.card_filter]

/-- A `k`-dimensional subspace `U` of `B.supportedMatrices F` fails to be a `[B, d]`-space if and
only if it contains at least one line in `lowRankLines F B (d - 1)`. -/
theorem mem_badSubspaces_iff {F : Type*} [Field F] [Fintype F] {n m : ℕ}
    {B : FerrersBoard n m} {k d : ℕ}
    {U : Submodule F (Matrix (Fin n) (Fin m) F)} :
    U ∈ badSubspaces F B k d ↔ U ∈ grassmannSupported F B k ∧ 1 ≤ lineCount F B d U := by
  classical
  rw [badSubspaces, lineCount, Finset.filter_congr_decidable, Finset.filter_congr_decidable]
  simp only [Finset.mem_filter, Finset.one_le_card]
  refine and_congr_right fun hU ↦ ?_
  rcases mem_grassmannSupported.mp hU with ⟨hUS, _⟩
  rw [isFerrersRankSpace_iff]
  constructor
  · intro hnot
    push Not at hnot
    obtain ⟨M₀, hM₀U, hM₀_ne, hrank_lt⟩ := hnot hUS
    have hpos := rank_pos_of_ne_zero hM₀_ne
    have hr_le : M₀.rank ≤ d - 1 := by omega
    refine ⟨F ∙ M₀, Finset.mem_filter.mpr ⟨mem_lowRankLines.mpr
      ⟨Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hUS hM₀U)),
        finrank_span_singleton hM₀_ne, ?_⟩,
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hM₀U)⟩⟩
    intro N hN
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hN
    exact (rank_smul_le c M₀).trans hr_le
  · rintro ⟨W, hW⟩ ⟨_, hall⟩
    rcases Finset.mem_filter.mp hW with ⟨hWL, hWU⟩
    rcases mem_lowRankLines.mp hWL with ⟨_, hdimW, hWrank⟩
    let b := Module.finBasis F W
    let i₀ : Fin (Module.finrank F W) := ⟨0, by omega⟩
    have hM₀_ne : (b i₀).1 ≠ 0 := fun h0 ↦ b.ne_zero i₀ (Subtype.ext h0)
    have h1 := rank_pos_of_ne_zero hM₀_ne
    have h2 := hWrank (b i₀).1 (b i₀).2
    have h3 := hall (b i₀).1 (hWU (b i₀).2) hM₀_ne
    omega

end Papers.arxiv_2209_05114
