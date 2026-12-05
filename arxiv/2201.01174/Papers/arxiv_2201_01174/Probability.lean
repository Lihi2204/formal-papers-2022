module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Mueller Graf, Daniel Lemire, "Binary
   Fuse Filters: Fast and Smaller Than Xor Filters", arXiv:2201.01174,
   https://arxiv.org/abs/2201.01174, DOI: https://doi.org/10.1145/3510449. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.DataStructure.ApproximateMembership.Spec
public import CslibFrontier.Probability.UniversalHash
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.FinEnum
public import Papers.arxiv_2201_01174.Construction
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Fuse Filters: Linearity, False-Positive Probability, Retries, and Space Lower Bound

This module establishes the probabilistic and information-theoretic properties of binary fuse
filters from `arXiv:2201.01174`:

* `assignCoeff`, `assignTable_eq_fold_assignCoeff`, and `assignTable_eq_of_eqOn`: exact
  `𝔽₂^k`-linearity of the back-substitution table `H` in the fingerprints `{F(y) : y ∈ S}`,
  proving that `H` and every query evaluation depend only on the restriction of `F` to `S`.
* `falsePositive_prob_uniform` and `falsePositive_prob_of_cond_le`: for any peelable hash
  configuration on `S` and any absent key `x ∉ S`, the false-positive probability is exactly
  `1 / 2 ^ k` under a uniformly random `k`-bit fingerprint function (and at most `1 / 2 ^ k`
  whenever `F(x)` is conditionally bounded by `1 / 2 ^ k` given `F|_S`; `main.tex`, lines 176,
  212, 308).
* `twoUniversal_bitVec_collision_le`, `prehash64_collision_le`, and
  `prehash64_total_falsePositive_le`: universal-hashing collision bound (reusing
  `Cslib.Probability.IsTwoUniversal` from `CslibFrontier.Probability.UniversalHash`) and the
  64-bit pre-hashing error bound `1 / 2 ^ k + |S| / 2 ^ 64` (`main.tex`, lines 176, 437).
* `expectedTrials_eq_inv`, `expectedTrials_le_of_success_ge_nine_tenths`, and
  `expectedTrials_lt_of_failure_lt_one_percent`: exact geometric expected number of retry trials
  `1 / p` and its bounds at `90%` and `> 99%` success rates (`main.tex`, lines 229, 341).
* `staticFilter_card_lower_bound` and `staticFilter_bits_lower_bound`: the information-theoretic
  space lower bound `n * log₂(1 / ε) ≤ M` (`main.tex`, lines 125, 151, 176).
* `staticTranscript`, `staticTranscript_noFalseNegatives`, and
  `staticTranscript_falsePositiveAt_prob`: connection of static binary fuse filters to
  `Cslib.DataStructure.ApproximateMembership`.
-/

public section

namespace Papers.arxiv_2201_01174

open scoped ENNReal

/-! ### Cardinality of `BitVec k` and XOR-Symmetric-Difference Linearity -/

/-- The finite type `BitVec k` has cardinality `2 ^ k`. -/
private lemma fintype_card_bitVec (k : ℕ) : Fintype.card (BitVec k) = 2 ^ k := by
  rw [← FinEnum.card_eq_fintypeCard, FinEnum.card_bitVec]

/-- XOR fold over the symmetric difference `s₁ ∆ s₂` equals the XOR of the individual folds. -/
theorem finset_fold_symmDiff_xor {U W : Type*} [DecidableEq U] [XorOp W] [Zero W] [LawfulXor W]
    (s₁ s₂ : Finset U) (F : U → W) :
    (symmDiff s₁ s₂).fold XorOp.xor 0 F =
      s₁.fold XorOp.xor 0 F ^^^ s₂.fold XorOp.xor 0 F := by
  have hdisj : Disjoint (symmDiff s₁ s₂) (s₁ ∩ s₂) := by
    rw [Finset.disjoint_left]
    intro x hsd hinter
    rw [Finset.mem_symmDiff] at hsd
    rw [Finset.mem_inter] at hinter
    tauto
  have hunion : (symmDiff s₁ s₂).disjUnion (s₁ ∩ s₂) hdisj = s₁ ∪ s₂ := by
    ext x
    simp only [Finset.mem_disjUnion, Finset.mem_symmDiff, Finset.mem_inter, Finset.mem_union]
    tauto
  have h1 := Finset.fold_union_inter (op := XorOp.xor) (s₁ := s₁) (s₂ := s₂)
    (b₁ := (0 : W)) (b₂ := 0) (f := F)
  have h2 := Finset.fold_disjUnion (op := XorOp.xor) (s₁ := symmDiff s₁ s₂) (s₂ := s₁ ∩ s₂)
    (b₁ := (0 : W)) (b₂ := 0) (f := F) hdisj
  rw [hunion] at h2
  change (s₁ ∪ s₂).fold XorOp.xor 0 F ^^^ (s₁ ∩ s₂).fold XorOp.xor 0 F =
      s₁.fold XorOp.xor 0 F ^^^ s₂.fold XorOp.xor 0 F at h1
  change (s₁ ∪ s₂).fold XorOp.xor ((0 : W) ^^^ 0) F =
      (symmDiff s₁ s₂).fold XorOp.xor 0 F ^^^ (s₁ ∩ s₂).fold XorOp.xor 0 F at h2
  rw [LawfulXor.xor_zero] at h2
  rw [← h1, h2, xor_cancel_right]

/-- Symmetric difference of a `Fin r`-indexed family of finite key sets. -/
@[expose] def symmDiffFin {r : ℕ} {U : Type*} [DecidableEq U] (g : Fin r → Finset U) : Finset U :=
  (List.finRange r).foldl (fun acc j ↦ symmDiff acc (g j)) ∅

/-- XOR fold of `symmDiffFin g` equals `xorFin` of the individual folds. -/
private theorem fold_symmDiffFin_xor {r : ℕ} {U W : Type*} [DecidableEq U]
    [XorOp W] [Zero W] [LawfulXor W] (g : Fin r → Finset U) (F : U → W) :
    (symmDiffFin g).fold XorOp.xor 0 F = xorFin (fun j ↦ (g j).fold XorOp.xor 0 F) := by
  rw [xorFin_eq_foldl]
  dsimp only [symmDiffFin]
  have hgen : ∀ (l : List (Fin r)) (accS : Finset U),
      (l.foldl (fun acc j ↦ symmDiff acc (g j)) accS).fold XorOp.xor 0 F =
        l.foldl (fun acc j ↦ acc ^^^ (g j).fold XorOp.xor 0 F) (accS.fold XorOp.xor 0 F) := by
    intro l
    induction l with
    | nil => intro accS; rfl
    | cons a t ih =>
      intro accS
      rw [List.foldl_cons, List.foldl_cons, ih, finset_fold_symmDiff_xor]
  simpa only [Finset.fold_empty] using hgen (List.finRange r) ∅

/-- If every `g j ⊆ S`, then `symmDiffFin g ⊆ S`. -/
private theorem symmDiffFin_subset {r : ℕ} {U : Type*} [DecidableEq U] {S : Finset U}
    {g : Fin r → Finset U} (hg : ∀ j, g j ⊆ S) :
    symmDiffFin g ⊆ S := by
  dsimp only [symmDiffFin]
  have hgen : ∀ (l : List (Fin r)) (accS : Finset U), accS ⊆ S →
      l.foldl (fun acc j ↦ symmDiff acc (g j)) accS ⊆ S := by
    intro l
    induction l with
    | nil => intro accS hacc; exact hacc
    | cons a t ih =>
      intro accS hacc
      rw [List.foldl_cons]
      apply ih
      intro x hx
      rw [Finset.mem_symmDiff] at hx
      rcases hx with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact hacc h1
      · exact hg a h2
  exact hgen (List.finRange r) ∅ (Finset.empty_subset S)

/-- Coefficient-set update mirroring `assignStep` over `𝔽₂` (completely independent of `F`). -/
@[expose] def assignCoeffStep {cfg : FuseConfig} {U : Type*} [DecidableEq U]
    (h : FuseHash cfg U) (C : Fin cfg.arrayLength → Finset U) (xi : U × Fin cfg.arrayLength) :
    Fin cfg.arrayLength → Finset U :=
  Function.update C xi.2 (symmDiff (symmDiffFin (fun j ↦ C (h.loc j xi.1))) {xi.1})

/-- Coefficient subsets `assignCoeff h P i ⊆ S` describing each table entry `H[i]` as an XOR
linear combination of `{F(y) : y ∈ S}` independent of the fingerprint function `F`. -/
@[expose] def assignCoeff {cfg : FuseConfig} {U : Type*} [DecidableEq U]
    (h : FuseHash cfg U) (P : List (U × Fin cfg.arrayLength)) :
    Fin cfg.arrayLength → Finset U :=
  P.foldl (assignCoeffStep h) (fun _ ↦ ∅)

/-- **Exact `𝔽₂^k`-Linearity of the Fingerprint Table**: every table entry `assignTable h F P i`
equals the XOR of `F y` over `y ∈ assignCoeff h P i`, where `assignCoeff h P i` does not depend
on `F`. -/
theorem assignTable_eq_fold_assignCoeff {cfg : FuseConfig} {U : Type*} [DecidableEq U] {k : ℕ}
    (h : FuseHash cfg U) (F : U → BitVec k) (P : List (U × Fin cfg.arrayLength))
    (i : Fin cfg.arrayLength) :
    assignTable h F P i = (assignCoeff h P i).fold XorOp.xor 0 F := by
  have hgen : ∀ (l : List (U × Fin cfg.arrayLength))
      (H : Fin cfg.arrayLength → BitVec k) (C : Fin cfg.arrayLength → Finset U),
      (∀ loc, H loc = (C loc).fold XorOp.xor 0 F) →
      ∀ loc, l.foldl (assignStep h F) H loc =
        (l.foldl (assignCoeffStep h) C loc).fold XorOp.xor 0 F := by
    intro l
    induction l with
    | nil =>
      intro H C hHC loc
      exact hHC loc
    | cons xi rest ih =>
      intro H C hHC loc
      rw [List.foldl_cons, List.foldl_cons]
      apply ih
      intro j
      dsimp only [assignCoeffStep]
      by_cases hjeq : j = xi.2
      · subst hjeq
        rw [assignStep_self, Function.update_self, finset_fold_symmDiff_xor,
          Finset.fold_singleton]
        have hxor0 : XorOp.xor (F xi.1) (0 : BitVec k) = F xi.1 := LawfulXor.xor_zero (F xi.1)
        rw [hxor0, fold_symmDiffFin_xor, xorAt_eq_xorFin]
        have hfun : (fun idx : Fin cfg.arity ↦ H (h.loc idx xi.1)) =
            (fun idx ↦ (C (h.loc idx xi.1)).fold XorOp.xor 0 F) :=
          funext fun idx ↦ hHC (h.loc idx xi.1)
        rw [hfun]
      · rw [assignStep_of_ne h F H xi hjeq, Function.update_of_ne hjeq]
        exact hHC j
  exact hgen P (fun _ ↦ 0#k) (fun _ ↦ ∅) (fun _ ↦ rfl) i

/-- Every coefficient subset `assignCoeff h P i` is contained in the keys appearing in `P`. -/
theorem assignCoeff_subset {cfg : FuseConfig} {U : Type*} [DecidableEq U]
    (h : FuseHash cfg U) {S : Finset U} {P : List (U × Fin cfg.arrayLength)}
    (hP : ∀ p ∈ P, p.1 ∈ S) (i : Fin cfg.arrayLength) :
    assignCoeff h P i ⊆ S := by
  have hgen : ∀ (l : List (U × Fin cfg.arrayLength)) (C : Fin cfg.arrayLength → Finset U),
      (∀ p ∈ l, p.1 ∈ S) → (∀ loc, C loc ⊆ S) →
      ∀ loc, l.foldl (assignCoeffStep h) C loc ⊆ S := by
    intro l
    induction l with
    | nil => intro C _ hC loc; exact hC loc
    | cons xi rest ih =>
      intro C hl hC loc
      rw [List.foldl_cons]
      apply ih (assignCoeffStep h C xi) (fun p hp ↦ hl p (List.mem_cons_of_mem xi hp))
      intro j
      dsimp only [assignCoeffStep]
      by_cases hjeq : j = xi.2
      · subst hjeq
        rw [Function.update_self]
        intro x hx
        rw [Finset.mem_symmDiff] at hx
        rcases hx with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact symmDiffFin_subset (fun idx ↦ hC (h.loc idx xi.1)) h1
        · rw [Finset.mem_singleton] at h2
          subst h2
          exact hl xi (List.mem_cons_self ..)
      · rw [Function.update_of_ne hjeq]
        exact hC j
  exact hgen P (fun _ ↦ ∅) hP (fun _ ↦ Finset.empty_subset S) i

/-- If two fingerprint functions agree on `S`, then `assignTable` produces identical tables. -/
theorem assignTable_eq_of_eqOn {cfg : FuseConfig} {U : Type*} {k : ℕ}
    (h : FuseHash cfg U) {S : Finset U} {P : List (U × Fin cfg.arrayLength)}
    (hP : ∀ p ∈ P, p.1 ∈ S) {F₁ F₂ : U → BitVec k} (hEq : ∀ y ∈ S, F₁ y = F₂ y) :
    assignTable h F₁ P = assignTable h F₂ P := by
  classical
  funext i
  rw [assignTable_eq_fold_assignCoeff, assignTable_eq_fold_assignCoeff]
  refine Finset.fold_congr fun y hy ↦ hEq y (assignCoeff_subset h hP i hy)

/-- Every key in `(peel h S).2` belongs to `S` (so `assignTable` on `(peel h S).2` depends only
on the restriction of `F` to `S`). -/
theorem peel_keys_mem {cfg : FuseConfig} {U : Type*} [DecidableEq U]
    (h : FuseHash cfg U) {S : Finset U} (hpeel : IsPeelable h S)
    {p : U × Fin cfg.arrayLength} (hp : p ∈ (peel h S).2) :
    p.1 ∈ S := by
  have hlen : (peel h S).2.length = S.card := (peel_succeeds_iff h S).1.mpr hpeel
  have ho := isPeelingOrder_reverse_of_peel_length h S hlen
  have hmem : p.1 ∈ ((peel h S).2.reverse.map Prod.fst).toFinset := by
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨p, List.mem_reverse.mpr hp, rfl⟩
  rwa [ho.keys_toFinset] at hmem

/-- For peelable `h` on `S`, the filter's XOR aggregate `eval` at any query key `x` depends only
on the restriction of `F` to `S`. -/
theorem xorAt_peel_eq_of_eqOn {cfg : FuseConfig} {U : Type*} [DecidableEq U] {k : ℕ}
    (h : FuseHash cfg U) {S : Finset U} (hpeel : IsPeelable h S)
    {F₁ F₂ : U → BitVec k} (hEq : ∀ y ∈ S, F₁ y = F₂ y) (x : U) :
    xorAt h (assignTable h F₁ (peel h S).2) x = xorAt h (assignTable h F₂ (peel h S).2) x := by
  have htab := assignTable_eq_of_eqOn h (fun _ hp ↦ peel_keys_mem h hpeel hp) hEq
  rw [htab]

/-! ### Exact False-Positive Probability `ε = 1 / 2^k` (`main.tex`, lines 176, 212, 308) -/

/-- Exact query result of a constructed binary fuse filter (`false` if construction fails). -/
@[expose] def queryBuilt {cfg : FuseConfig} {U : Type*} [DecidableEq U] {k : ℕ}
    (h : FuseHash cfg U) (F : U → BitVec k) (S : Finset U) (x : U) : Bool :=
  match buildFilter h F S with
  | some bf => bf.query x
  | none => false

/-- When `S` is peelable under `h`, `queryBuilt h F S x = true` iff
`xorAt h (assignTable h F (peel h S).2) x = F x`. -/
theorem queryBuilt_eq_true_iff {cfg : FuseConfig} {U : Type*} [DecidableEq U] {k : ℕ}
    {h : FuseHash cfg U} {S : Finset U} (hpeel : IsPeelable h S) (F : U → BitVec k) (x : U) :
    queryBuilt h F S x = true ↔ xorAt h (assignTable h F (peel h S).2) x = F x := by
  dsimp only [queryBuilt]
  rw [buildFilter_eq_some_of_isPeelable hpeel F]
  rw [BinaryFuseFilter.query_eq_true_iff, BinaryFuseFilter.eval_eq_xorAt]

/-- Counting lemma: over a finite universe `U`, for peelable `h` on `S` and any absent key
`x ∉ S`, the number of fingerprint functions `F : U → BitVec k` causing a false positive at `x`
is exactly `Fintype.card (U → BitVec k) / 2 ^ k` (written multiplicatively without floor). -/
theorem card_falsePositive_mul_two_pow {cfg : FuseConfig} {U : Type*} [Fintype U] [DecidableEq U]
    {k : ℕ} (h : FuseHash cfg U) {S : Finset U} (hpeel : IsPeelable h S)
    {x : U} (hx : x ∉ S) :
    (Finset.univ.filter (fun F : U → BitVec k ↦ queryBuilt h F S x = true)).card * 2 ^ k =
      Fintype.card (U → BitVec k) := by
  -- Biject `F : U → BitVec k` with `({y : U // y ≠ x} → BitVec k) × BitVec k`.
  let splitEquiv : (U → BitVec k) ≃ ({y : U // y ≠ x} → BitVec k) × BitVec k :=
    { toFun := fun F ↦ (fun y ↦ F y.1, F x)
      invFun := fun p u ↦ if hu : u = x then p.2 else p.1 ⟨u, hu⟩
      left_inv := fun F ↦ by
        funext u
        by_cases hu : u = x
        · subst hu; simp
        · simp [hu]
      right_inv := fun ⟨g, v⟩ ↦ by
        apply Prod.ext
        · funext ⟨y, hy⟩
          simp [hy]
        · simp }
  let target : ({y : U // y ≠ x} → BitVec k) → BitVec k :=
    fun g ↦ xorAt h (assignTable h (splitEquiv.symm (g, 0#k)) (peel h S).2) x
  -- Show the false-positive event matches the graph `{(g, target g)}` under `splitEquiv`.
  have hpred : ∀ (g : {y : U // y ≠ x} → BitVec k) (v : BitVec k),
      queryBuilt h (splitEquiv.symm (g, v)) S x = true ↔ v = target g := by
    intro g v
    rw [queryBuilt_eq_true_iff hpeel]
    have hEqOn : ∀ y ∈ S, splitEquiv.symm (g, v) y = splitEquiv.symm (g, 0#k) y := by
      intro y hy
      have hyx : y ≠ x := fun hEq ↦ hx (hEq ▸ hy)
      simp [splitEquiv, hyx]
    have hxor := xorAt_peel_eq_of_eqOn h hpeel hEqOn x
    have hv : splitEquiv.symm (g, v) x = v := by simp [splitEquiv]
    rw [hxor, hv]
    exact eq_comm
  -- Count via equivalence to `{y : U // y ≠ x} → BitVec k`.
  let fpSet := Finset.univ.filter (fun F : U → BitVec k ↦ queryBuilt h F S x = true)
  have hcardFp : fpSet.card = Fintype.card ({y : U // y ≠ x} → BitVec k) := by
    rw [← Fintype.card_coe fpSet]
    refine Fintype.card_eq.mpr ⟨{
      toFun := fun F ↦ (splitEquiv F.1).1
      invFun := fun g ↦ ⟨splitEquiv.symm (g, target g), by
        simp only [fpSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hpred g (target g)).mpr rfl⟩
      left_inv := fun ⟨F, hF⟩ ↦ by
        apply Subtype.ext
        simp only [fpSet, Finset.mem_filter, Finset.mem_univ, true_and] at hF
        have hF' : queryBuilt h (splitEquiv.symm (splitEquiv F)) S x = true := by
          simpa only [Equiv.symm_apply_apply] using hF
        have hv : (splitEquiv F).2 = target (splitEquiv F).1 := (hpred _ _).mp hF'
        calc
          splitEquiv.symm ((splitEquiv F).1, target (splitEquiv F).1)
              = splitEquiv.symm ((splitEquiv F).1, (splitEquiv F).2) := by rw [← hv]
          _ = splitEquiv.symm (splitEquiv F) := rfl
          _ = F := splitEquiv.symm_apply_apply F
      right_inv := fun g ↦ by
        simp }⟩
  have hcardAll : Fintype.card (U → BitVec k) =
      Fintype.card ({y : U // y ≠ x} → BitVec k) * 2 ^ k := by
    rw [Fintype.card_congr splitEquiv, Fintype.card_prod, fintype_card_bitVec]
  rw [hcardFp, hcardAll]

/-- **Exact False-Positive Probability (`ε = 1 / 2 ^ k`) under Uniform Fingerprints**
(`main.tex`, lines 176, 212, 308): for any peelable hash configuration `h` on `S` and any
absent key `x ∉ S`, a uniformly random `k`-bit fingerprint function `F : U → BitVec k` yields a
false positive at `x` with exact probability `(2 ^ k : ℝ≥0∞)⁻¹`. -/
theorem falsePositive_prob_uniform {cfg : FuseConfig} {U : Type*} [Fintype U] [DecidableEq U]
    {k : ℕ} (h : FuseHash cfg U) {S : Finset U} (hpeel : IsPeelable h S)
    {x : U} (hx : x ∉ S) :
    (Cslib.Probability.PMF.uniformOfFintype (U → BitVec k)).toOuterMeasure
        {F : U → BitVec k | queryBuilt h F S x = true} = (2 ^ k : ℝ≥0∞)⁻¹ := by
  have : Nonempty (U → BitVec k) := ⟨fun _ ↦ 0#k⟩
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype]
  have hcard := card_falsePositive_mul_two_pow (k := k) h hpeel hx
  have h2kNe : (2 ^ k : ℝ≥0∞) ≠ 0 := by positivity
  have h2kTop : (2 ^ k : ℝ≥0∞) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have htotPos : 0 < Fintype.card (U → BitVec k) := Fintype.card_pos
  have htotNe : (Fintype.card (U → BitVec k) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr htotPos.ne'
  have htotTop : (Fintype.card (U → BitVec k) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hcast :
      ((Finset.univ.filter (fun F : U → BitVec k ↦ queryBuilt h F S x = true)).card : ℝ≥0∞) *
        (2 ^ k : ℝ≥0∞) = (Fintype.card (U → BitVec k) : ℝ≥0∞) := by
    exact_mod_cast hcard
  have hEq :
      ((Finset.univ.filter (fun F : U → BitVec k ↦ queryBuilt h F S x = true)).card : ℝ≥0∞) =
        (Fintype.card (U → BitVec k) : ℝ≥0∞) * (2 ^ k : ℝ≥0∞)⁻¹ := by
    rw [← hcast, mul_assoc, ENNReal.mul_inv_cancel h2kNe h2kTop, mul_one]
  simpa only [Set.mem_ofPred_eq] using by
    rw [hEq, mul_comm (Fintype.card (U → BitVec k) : ℝ≥0∞), mul_assoc,
      ENNReal.mul_inv_cancel htotNe htotTop, mul_one]

/-- **General Conditional-Uniformity False-Positive Bound**: for any finite seed distribution
`seed : PMF Seed` and fingerprint family `F : Seed → U → BitVec k`, if for every restriction
`r : S → BitVec k` and every target word `v : BitVec k` the conditional probability of
`F s x = v` given `F s|_S = r` is at most `ε` (e.g. `ε = 1 / 2 ^ k` for any `(|S|+1)`-wise
independent hash family at `x ∉ S`), then the false-positive probability at `x` is at most `ε`. -/
theorem falsePositive_prob_of_cond_le {cfg : FuseConfig} {Seed U : Type*} [Finite Seed]
    [DecidableEq U] {k : ℕ} (h : FuseHash cfg U) {S : Finset U} (hpeel : IsPeelable h S)
    (x : U) (seed : PMF Seed) (F : Seed → U → BitVec k) {ε : ℝ≥0∞}
    (hcond : ∀ (r : S → BitVec k) (v : BitVec k),
      seed.toOuterMeasure {s | (fun y : S ↦ F s y.1) = r ∧ F s x = v} ≤
        ε * seed.toOuterMeasure {s | (fun y : S ↦ F s y.1) = r}) :
    seed.toOuterMeasure {s | queryBuilt h (F s) S x = true} ≤ ε := by
  classical
  let := Fintype.ofFinite Seed
  let extend : (S → BitVec k) → (U → BitVec k) :=
    fun r u ↦ if hu : u ∈ S then r ⟨u, hu⟩ else 0#k
  let target : (S → BitVec k) → BitVec k :=
    fun r ↦ xorAt h (assignTable h (extend r) (peel h S).2) x
  have hsub : {s : Seed | queryBuilt h (F s) S x = true} ⊆
      ⋃ r : S → BitVec k, {s : Seed | (fun y : S ↦ F s y.1) = r ∧ F s x = target r} := by
    intro s hs
    simp only [Set.mem_ofPred_eq] at hs
    rw [Set.mem_iUnion]
    refine ⟨fun y : S ↦ F s y.1, rfl, ?_⟩
    have hEqOn : ∀ y ∈ S, F s y = extend (fun z : S ↦ F s z.1) y := by
      intro y hy
      simp [extend, hy]
    have hxor := xorAt_peel_eq_of_eqOn h hpeel hEqOn x
    exact ((queryBuilt_eq_true_iff hpeel (F s) x).mp hs).symm.trans hxor
  have hsumAll : (∑ r : S → BitVec k, seed.toOuterMeasure {s | (fun y : S ↦ F s y.1) = r}) = 1 := by
    have hmeas : ∀ r : S → BitVec k,
        seed.toOuterMeasure {s | (fun y : S ↦ F s y.1) = r} =
          ∑ s : Seed, if (fun y : S ↦ F s y.1) = r then seed s else 0 := by
      intro r
      rw [PMF.toOuterMeasure_apply, tsum_fintype]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hr : (fun y : S ↦ F s y.1) = r
      · simp [Set.indicator_of_mem, hr]
      · simp [Set.indicator_of_notMem, hr]
    simp_rw [hmeas]
    rw [Finset.sum_comm]
    have hinner : ∀ s : Seed,
        (∑ r : S → BitVec k, if (fun y : S ↦ F s y.1) = r then seed s else 0) = seed s := by
      intro s
      simp
    simp_rw [hinner]
    simpa only [tsum_fintype] using seed.tsum_coe
  calc
    seed.toOuterMeasure {s | queryBuilt h (F s) S x = true}
        ≤ seed.toOuterMeasure
            (⋃ r : S → BitVec k, {s | (fun y : S ↦ F s y.1) = r ∧ F s x = target r}) :=
          seed.toOuterMeasure.mono hsub
    _ ≤ ∑ r : S → BitVec k,
          seed.toOuterMeasure {s | (fun y : S ↦ F s y.1) = r ∧ F s x = target r} := by
          simpa only [tsum_fintype] using
            MeasureTheory.measure_iUnion_le (μ := seed.toOuterMeasure)
              (fun r : S → BitVec k ↦ {s | (fun y : S ↦ F s y.1) = r ∧ F s x = target r})
    _ ≤ ∑ r : S → BitVec k, ε * seed.toOuterMeasure {s | (fun y : S ↦ F s y.1) = r} :=
          Finset.sum_le_sum fun r _ ↦ hcond r (target r)
    _ = ε * ∑ r : S → BitVec k, seed.toOuterMeasure {s | (fun y : S ↦ F s y.1) = r} := by
          rw [Finset.mul_sum]
    _ = ε := by rw [hsumAll, mul_one]

/-! ### Universal Hashing and 64-Bit Pre-Hashing Collision Bound (`main.tex`, lines 176, 437) -/

/-- For any Carter–Wegman 2-universal fingerprint family (`Cslib.Probability.IsTwoUniversal`) into
`k`-bit words (`BitVec k`), any two distinct keys collide with probability at most `1 / 2 ^ k`
(`main.tex`, line 176). -/
theorem twoUniversal_bitVec_collision_le {Seed U : Type*} {k : ℕ}
    {seed : PMF Seed} {F : Seed → U → BitVec k}
    (huni : Cslib.Probability.IsTwoUniversal seed F) {x y : U} (hxy : x ≠ y) :
    seed.toOuterMeasure {s | F s x = F s y} ≤ (2 ^ k : ℝ≥0∞)⁻¹ := by
  have h := huni x y hxy
  simpa only [fintype_card_bitVec, Nat.cast_pow, Nat.cast_ofNat] using h

/-- **64-Bit Pre-Hashing Collision Bound** (`main.tex`, line 437): hashing keys from an arbitrary
universe `V` to 64-bit integers (`BitVec 64`) via a 2-universal hash family causes an absent key
`x ∉ S` to collide with some key in `S` with probability at most `|S| / 2 ^ 64`. -/
theorem prehash64_collision_le {Seed V : Type*} [Fintype Seed]
    {seed : PMF Seed} {g : Seed → V → BitVec 64}
    (hg : Cslib.Probability.IsTwoUniversal seed g) (S : Finset V) {x : V} (hx : x ∉ S) :
    (∑ s : Seed, if ∃ y ∈ S, g s y = g s x then (seed s).toReal else 0) ≤
      (S.card : ℝ) / (2 ^ 64 : ℝ) := by
  classical
  have hcoll := hg.collision_with_set_le S x
  have hcard : (Fintype.card (BitVec 64) : ℝ) = (2 ^ 64 : ℝ) := by
    exact_mod_cast fintype_card_bitVec 64
  have herase : S.erase x = S := Finset.erase_eq_of_notMem hx
  rw [herase, hcard] at hcoll
  refine le_trans (le_of_eq ?_) hcoll
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hiff : (∃ y ∈ S, g s y = g s x) ↔ (∃ y ∈ S, y ≠ x ∧ g s y = g s x) := by
    constructor
    · rintro ⟨y, hy, hgy⟩
      exact ⟨y, hy, fun hEq ↦ hx (hEq ▸ hy), hgy⟩
    · rintro ⟨y, hy, _, hgy⟩
      exact ⟨y, hy, hgy⟩
  by_cases h1 : ∃ y ∈ S, g s y = g s x
  · have h2 : ∃ y ∈ S, y ≠ x ∧ g s y = g s x := hiff.mp h1
    simp only [h1, h2, ↓reduceIte]
  · have h2 : ¬ ∃ y ∈ S, y ≠ x ∧ g s y = g s x := fun h ↦ h1 (hiff.mpr h)
    simp only [h1, h2, ↓reduceIte]

/-- **Combined False-Positive Bound with 64-Bit Pre-Hashing** (`main.tex`, line 437):
when keys from `V` are pre-hashed to `BitVec 64` via a 2-universal family `g` and independently
filtered by a `k`-bit filter with false-positive probability `≤ 1 / 2 ^ k` on uncollided keys,
the overall false-positive probability for `x ∉ S` is at most `1 / 2 ^ k + |S| / 2 ^ 64`. -/
theorem prehash64_total_falsePositive_le {Seed₁ Seed₂ V : Type*} [Fintype Seed₁] [Fintype Seed₂]
    {k : ℕ} (seed₁ : PMF Seed₁) (seed₂ : PMF Seed₂)
    (g : Seed₁ → V → BitVec 64) (hg : Cslib.Probability.IsTwoUniversal seed₁ g)
    (filterQuery : Seed₁ → Seed₂ → V → Bool) (S : Finset V) {x : V} (hx : x ∉ S)
    (hfp : ∀ s₁ : Seed₁, (∀ y ∈ S, g s₁ y ≠ g s₁ x) →
      (∑ s₂ : Seed₂, if filterQuery s₁ s₂ x = true then (seed₂ s₂).toReal else 0) ≤
        (1 : ℝ) / (2 ^ k : ℝ)) :
    (∑ s₁ : Seed₁, ∑ s₂ : Seed₂,
      if filterQuery s₁ s₂ x = true then (seed₁ s₁).toReal * (seed₂ s₂).toReal else 0) ≤
      (1 : ℝ) / (2 ^ k : ℝ) + (S.card : ℝ) / (2 ^ 64 : ℝ) := by
  classical
  have hsum1 : ∑ s₁ : Seed₁, (seed₁ s₁).toReal = 1 := by
    have h1 : (∑ s₁ : Seed₁, seed₁ s₁) = 1 := by
      simpa only [tsum_fintype] using seed₁.tsum_coe
    have hne : ∀ s₁ : Seed₁, seed₁ s₁ ≠ ⊤ := fun s₁ ↦ PMF.apply_ne_top seed₁ s₁
    rw [← ENNReal.toReal_sum (fun s₁ _ ↦ hne s₁), h1, ENNReal.toReal_one]
  have hsum2 : ∑ s₂ : Seed₂, (seed₂ s₂).toReal = 1 := by
    have h2 : (∑ s₂ : Seed₂, seed₂ s₂) = 1 := by
      simpa only [tsum_fintype] using seed₂.tsum_coe
    have hne : ∀ s₂ : Seed₂, seed₂ s₂ ≠ ⊤ := fun s₂ ↦ PMF.apply_ne_top seed₂ s₂
    rw [← ENNReal.toReal_sum (fun s₂ _ ↦ hne s₂), h2, ENNReal.toReal_one]
  have hinner : ∀ s₁ : Seed₁,
      (∑ s₂ : Seed₂, if filterQuery s₁ s₂ x = true
        then (seed₁ s₁).toReal * (seed₂ s₂).toReal else 0) ≤
      (seed₁ s₁).toReal * ((1 : ℝ) / (2 ^ k : ℝ)) +
        (if ∃ y ∈ S, g s₁ y = g s₁ x then (seed₁ s₁).toReal else 0) := by
    intro s₁
    have hfact : (∑ s₂ : Seed₂, if filterQuery s₁ s₂ x = true
        then (seed₁ s₁).toReal * (seed₂ s₂).toReal else 0) =
      (seed₁ s₁).toReal *
        (∑ s₂ : Seed₂, if filterQuery s₁ s₂ x = true then (seed₂ s₂).toReal else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
      split_ifs <;> ring
    rw [hfact]
    by_cases hcol : ∃ y ∈ S, g s₁ y = g s₁ x
    · simp only [hcol, ↓reduceIte]
      have hle1 : (∑ s₂ : Seed₂, if filterQuery s₁ s₂ x = true
          then (seed₂ s₂).toReal else 0) ≤ 1 := by
        calc
          _ ≤ ∑ s₂ : Seed₂, (seed₂ s₂).toReal := by
            refine Finset.sum_le_sum fun s₂ _ ↦ ?_
            split_ifs
            · exact le_rfl
            · exact ENNReal.toReal_nonneg
          _ = 1 := hsum2
      have hnn1 : 0 ≤ (seed₁ s₁).toReal := ENNReal.toReal_nonneg
      have hnnk : (0 : ℝ) ≤ (1 : ℝ) / (2 ^ k : ℝ) := by positivity
      nlinarith
    · simp only [hcol, ↓reduceIte, add_zero]
      push Not at hcol
      exact mul_le_mul_of_nonneg_left (hfp s₁ hcol) ENNReal.toReal_nonneg
  calc
    (∑ s₁ : Seed₁, ∑ s₂ : Seed₂,
        if filterQuery s₁ s₂ x = true then (seed₁ s₁).toReal * (seed₂ s₂).toReal else 0)
        ≤ ∑ s₁ : Seed₁, ((seed₁ s₁).toReal * ((1 : ℝ) / (2 ^ k : ℝ)) +
            if ∃ y ∈ S, g s₁ y = g s₁ x then (seed₁ s₁).toReal else 0) :=
          Finset.sum_le_sum fun s₁ _ ↦ hinner s₁
    _ = (∑ s₁ : Seed₁, (seed₁ s₁).toReal) * ((1 : ℝ) / (2 ^ k : ℝ)) +
          ∑ s₁ : Seed₁, if ∃ y ∈ S, g s₁ y = g s₁ x then (seed₁ s₁).toReal else 0 := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    _ ≤ 1 * ((1 : ℝ) / (2 ^ k : ℝ)) + (S.card : ℝ) / (2 ^ 64 : ℝ) := by
          rw [hsum1]
          exact add_le_add le_rfl (prehash64_collision_le hg S hx)
    _ = (1 : ℝ) / (2 ^ k : ℝ) + (S.card : ℝ) / (2 ^ 64 : ℝ) := by rw [one_mul]

/-! ### Expected Number of Random Construction Trials (`main.tex`, lines 229, 341) -/

/-- Closed-form finite partial sum for `∑_{t=0}^{N-1} (t+1) q^t`. -/
private theorem sum_succ_mul_pow (q : ℝ) (N : ℕ) :
    (∑ t ∈ Finset.range N, ((t + 1 : ℕ) : ℝ) * q ^ t) * (1 - q) ^ 2 =
      1 - ((N + 1 : ℕ) : ℝ) * q ^ N + (N : ℝ) * q ^ (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    push_cast
    ring

/-- Auxiliary limit: `(N : ℝ) * q ^ N → 0` for `0 ≤ q < 1`. -/
private theorem tendsto_nat_mul_pow_zero {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * q ^ N) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 1) * q ^ N) Filter.atTop (nhds 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one 1 hq0 hq1
  simpa only [pow_one] using h1

/-- **Expected Number of Trials Under Geometric Retries** (`main.tex`, lines 229, 341):
when each independent construction attempt succeeds with probability `p ∈ (0, 1]`, the expected
number of attempts `∑' t, (t + 1) * (1 - p)^t * p` equals `p⁻¹`. -/
theorem expectedTrials_eq_inv {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑' t : ℕ, ((t + 1 : ℕ) : ℝ) * (1 - p) ^ t * p) = p⁻¹ := by
  set q : ℝ := 1 - p
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q < 1 := by linarith
  have h1mq : 1 - q = p := by ring
  have hhasSum : HasSum (fun t : ℕ ↦ ((t + 1 : ℕ) : ℝ) * q ^ t * p) p⁻¹ := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun t ↦ by positivity)]
    have hterm : ∀ N : ℕ, (∑ t ∈ Finset.range N, ((t + 1 : ℕ) : ℝ) * q ^ t * p) =
        (1 - ((N + 1 : ℕ) : ℝ) * q ^ N + (N : ℝ) * q ^ (N + 1)) / p := by
      intro N
      have hps := sum_succ_mul_pow q N
      rw [h1mq] at hps
      rw [← Finset.sum_mul]
      have hpne : p ≠ 0 := hp0.ne'
      field_simp [hpne]
      linarith
    simp_rw [hterm]
    have hqN : Filter.Tendsto (fun N : ℕ ↦ q ^ N) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
    have hNqN : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * q ^ N) Filter.atTop (nhds 0) :=
      tendsto_nat_mul_pow_zero hq0 hq1
    have hN1qN : Filter.Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) * q ^ N) Filter.atTop (nhds 0) := by
      have hrew : (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) * q ^ N) =
          (fun N : ℕ ↦ (N : ℝ) * q ^ N + q ^ N) := by
        funext N; push_cast; ring
      rw [hrew]
      simpa only [add_zero] using hNqN.add hqN
    have hNqN1 : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * q ^ (N + 1)) Filter.atTop (nhds 0) := by
      have hrew : (fun N : ℕ ↦ (N : ℝ) * q ^ (N + 1)) =
          (fun N : ℕ ↦ ((N : ℝ) * q ^ N) * q) := by
        funext N; rw [pow_succ]; ring
      rw [hrew]
      simpa only [zero_mul] using hNqN.mul_const q
    have hnum : Filter.Tendsto
        (fun N : ℕ ↦ 1 - ((N + 1 : ℕ) : ℝ) * q ^ N + (N : ℝ) * q ^ (N + 1))
        Filter.atTop (nhds 1) := by
      simpa only [sub_zero, add_zero] using (tendsto_const_nhds.sub hN1qN).add hNqN1
    simpa only [one_div] using hnum.div_const p
  exact hhasSum.tsum_eq

/-- A success rate of at least `90%` yields expected number of trials at most `10 / 9`
(`main.tex`, line 229). -/
theorem expectedTrials_le_of_success_ge_nine_tenths {p : ℝ} (hp : 9 / 10 ≤ p) (hp1 : p ≤ 1) :
    (∑' t : ℕ, ((t + 1 : ℕ) : ℝ) * (1 - p) ^ t * p) ≤ 10 / 9 := by
  have hp0 : 0 < p := by linarith
  rw [expectedTrials_eq_inv hp0 hp1]
  have h1 : (9 / 10 : ℝ)⁻¹ = 10 / 9 := by norm_num
  rw [← h1]
  exact inv_anti₀ (by norm_num) hp

/-- A failure rate strictly below `1%` (`1 - p < 1 / 100`) yields expected number of trials
strictly below `100 / 99` (`main.tex`, line 341). -/
theorem expectedTrials_lt_of_failure_lt_one_percent {p : ℝ} (hfail : 1 - p < 1 / 100)
    (hp1 : p ≤ 1) :
    (∑' t : ℕ, ((t + 1 : ℕ) : ℝ) * (1 - p) ^ t * p) < 100 / 99 := by
  have hp : 99 / 100 < p := by linarith
  have hp0 : 0 < p := by linarith
  rw [expectedTrials_eq_inv hp0 hp1]
  have h1 : (99 / 100 : ℝ)⁻¹ = 100 / 99 := by norm_num
  rw [← h1]
  exact inv_strictAnti₀ (by norm_num) hp

/-! ### Information-Theoretic Space Lower Bound (`main.tex`, lines 125, 151, 176) -/

/-- Monotonicity of binomial ratios: for `m ≤ u`, `u^n * choose m n ≤ m^n * choose u n`. -/
private theorem pow_mul_choose_le {u m n : ℕ} (hmu : m ≤ u) :
    u ^ n * Nat.choose m n ≤ m ^ n * Nat.choose u n := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hmn : m < n + 1
    · rw [Nat.choose_eq_zero_of_lt hmn, Nat.mul_zero]
      exact Nat.zero_le _
    · push Not at hmn
      have hun : n + 1 ≤ u := le_trans hmn hmu
      -- Use `(n + 1) * choose a (n + 1) = (a - n) * choose a n`.
      have hstep : u * (m - n) ≤ m * (u - n) := by
        zify [show n ≤ m by omega, show n ≤ u by omega]
        nlinarith
      have hrec_m : (n + 1) * Nat.choose m (n + 1) = (m - n) * Nat.choose m n := by
        have h := Nat.add_one_mul_choose_eq m n
        have h1 : m - n + 1 = (m - n) + 1 := rfl
        have h2 : Nat.choose m (n + 1) * (n + 1) = Nat.choose m n * (m - n) := by
          have := Nat.choose_succ_right_eq m n
          linarith
        linarith
      have hrec_u : (n + 1) * Nat.choose u (n + 1) = (u - n) * Nat.choose u n := by
        have := Nat.choose_succ_right_eq u n
        linarith
      have hmul : (n + 1) * (u ^ (n + 1) * Nat.choose m (n + 1)) ≤
          (n + 1) * (m ^ (n + 1) * Nat.choose u (n + 1)) := by
        calc
          (n + 1) * (u ^ (n + 1) * Nat.choose m (n + 1))
              = u ^ (n + 1) * ((n + 1) * Nat.choose m (n + 1)) := by ring
          _ = u ^ n * (u * (m - n)) * Nat.choose m n := by rw [hrec_m, pow_succ]; ring
          _ = (u * (m - n)) * (u ^ n * Nat.choose m n) := by ring
          _ ≤ (m * (u - n)) * (m ^ n * Nat.choose u n) :=
              Nat.mul_le_mul hstep ih
          _ = m ^ (n + 1) * ((u - n) * Nat.choose u n) := by rw [pow_succ]; ring
          _ = m ^ (n + 1) * ((n + 1) * Nat.choose u (n + 1)) := by rw [hrec_u]
          _ = (n + 1) * (m ^ (n + 1) * Nat.choose u (n + 1)) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos n)

/-- **Exact Combinatorial Space Lower Bound** (Carter–Floyd–Gill–Markowsky–Wegman, `main.tex`,
lines 125, 151, 176): any static `M`-bit approximate-membership filter on a finite universe `U`
representing `n`-element subsets with zero false negatives and at most `f` false positives per
set satisfies `choose |U| n ≤ 2 ^ M * choose (n + f) n`. -/
theorem staticFilter_card_lower_bound {U : Type*} [Fintype U] [DecidableEq U]
    {n M f : ℕ}
    (encode : {S : Finset U // S.card = n} → BitVec M)
    (member : BitVec M → U → Bool)
    (hNoFN : ∀ (S : {S : Finset U // S.card = n}) (x : U),
      x ∈ S.1 → member (encode S) x = true)
    (hFP : ∀ (S : {S : Finset U // S.card = n}),
      (Finset.univ.filter (fun x : U ↦ x ∉ S.1 ∧ member (encode S) x = true)).card ≤ f) :
    Nat.choose (Fintype.card U) n ≤ 2 ^ M * Nat.choose (n + f) n := by
  classical
  -- Map each `n`-element subset `S` to its `M`-bit code `encode S`.
  let allSubsets : Finset (Finset U) := Finset.powersetCard n Finset.univ
  have hcardSub : allSubsets.card = Nat.choose (Fintype.card U) n := by
    rw [Finset.card_powersetCard, Finset.card_univ]
  -- For each code `c : BitVec M`, bound the fiber `{S : card = n | encode S = c}`.
  have hfiber : ∀ c : BitVec M,
      (Finset.univ.filter (fun S : {S : Finset U // S.card = n} ↦ encode S = c)).card ≤
        Nat.choose (n + f) n := by
    intro c
    set fiber := Finset.univ.filter (fun S : {S : Finset U // S.card = n} ↦ encode S = c)
    by_cases hempty : fiber = ∅
    · rw [hempty, Finset.card_empty]; exact Nat.zero_le _
    · obtain ⟨S₀, hS₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hcEq : encode S₀ = c := (Finset.mem_filter.mp hS₀).2
      let A : Finset U := Finset.univ.filter (fun x : U ↦ member c x = true)
      have hAcard : A.card ≤ n + f := by
        have hsub : A ⊆ S₀.1 ∪
            Finset.univ.filter (fun x : U ↦ x ∉ S₀.1 ∧ member (encode S₀) x = true) := by
          intro x hx
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          rw [Finset.mem_union]
          by_cases hxS : x ∈ S₀.1
          · exact Or.inl hxS
          · right
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcEq]
            exact ⟨hxS, hx⟩
        calc
          A.card ≤ (S₀.1 ∪
              Finset.univ.filter (fun x : U ↦ x ∉ S₀.1 ∧ member (encode S₀) x = true)).card :=
            Finset.card_le_card hsub
          _ ≤ S₀.1.card +
              (Finset.univ.filter (fun x : U ↦ x ∉ S₀.1 ∧ member (encode S₀) x = true)).card :=
            Finset.card_union_le _ _
          _ ≤ n + f := by
            rw [S₀.2]
            exact Nat.add_le_add_left (hFP S₀) n
      -- Every `S ∈ fiber` satisfies `S.1 ∈ Finset.powersetCard n A`.
      have hinj : Set.InjOn (fun S : {S : Finset U // S.card = n} ↦ S.1) (fiber : Set _) :=
        fun _ _ _ _ hEq ↦ Subtype.ext hEq
      have himgSub : fiber.image (fun S ↦ S.1) ⊆ Finset.powersetCard n A := by
        intro T hT
        rw [Finset.mem_image] at hT
        obtain ⟨S, hS, rfl⟩ := hT
        have hSc : encode S = c := (Finset.mem_filter.mp hS).2
        rw [Finset.mem_powersetCard]
        refine ⟨?_, S.2⟩
        intro x hx
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hSc]
        exact hNoFN S x hx
      calc
        fiber.card = (fiber.image (fun S ↦ S.1)).card :=
          (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.powersetCard n A).card := Finset.card_le_card himgSub
        _ = Nat.choose A.card n := Finset.card_powersetCard n A
        _ ≤ Nat.choose (n + f) n := Nat.choose_le_choose n hAcard
  -- Sum the fiber cardinalities over all `2 ^ M` codes `c : BitVec M`.
  have hcardTyp : Fintype.card {S : Finset U // S.card = n} = Nat.choose (Fintype.card U) n := by
    have heq : Fintype.card {S : Finset U // S.card = n} = allSubsets.card := by
      rw [← Fintype.card_coe allSubsets]
      refine Fintype.card_eq.mpr ⟨{
        toFun := fun S ↦ ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
        invFun := fun T ↦ ⟨T.1, (Finset.mem_powersetCard.mp T.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }⟩
    rw [heq, hcardSub]
  calc
    Nat.choose (Fintype.card U) n = Fintype.card {S : Finset U // S.card = n} := hcardTyp.symm
    _ = ∑ c : BitVec M,
          (Finset.univ.filter (fun S : {S : Finset U // S.card = n} ↦ encode S = c)).card := by
          rw [← Finset.card_univ]
          exact Finset.card_eq_sum_card_fiberwise (f := encode)
            (fun _ _ ↦ Finset.mem_univ _)
    _ ≤ ∑ _c : BitVec M, Nat.choose (n + f) n := Finset.sum_le_sum fun c _ ↦ hfiber c
    _ = Fintype.card (BitVec M) * Nat.choose (n + f) n := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = 2 ^ M * Nat.choose (n + f) n := by rw [fintype_card_bitVec]

/-- **Information-Theoretic Bits-per-Key Lower Bound** (`main.tex`, lines 125, 151, 176):
under the hypotheses of `staticFilter_card_lower_bound`, if `0 < n + f`, `n + f ≤ |U|`, and the
total acceptance fraction satisfies `(n + f : ℝ) / |U| ≤ ε` for `0 < ε`, then any static `M`-bit
filter requires at least `n * log₂(1 / ε)` bits (i.e. `log₂(1 / ε)` bits per key). -/
theorem staticFilter_bits_lower_bound {U : Type*} [Fintype U] [DecidableEq U]
    {n M f : ℕ} {ε : ℝ}
    (encode : {S : Finset U // S.card = n} → BitVec M)
    (member : BitVec M → U → Bool)
    (hNoFN : ∀ (S : {S : Finset U // S.card = n}) (x : U),
      x ∈ S.1 → member (encode S) x = true)
    (hFP : ∀ (S : {S : Finset U // S.card = n}),
      (Finset.univ.filter (fun x : U ↦ x ∉ S.1 ∧ member (encode S) x = true)).card ≤ f)
    (hnfPos : 0 < n + f) (hnfLe : n + f ≤ Fintype.card U)
    (hεPos : 0 < ε) (hfrac : ((n + f : ℕ) : ℝ) / (Fintype.card U : ℝ) ≤ ε) :
    (n : ℝ) * Real.logb 2 (1 / ε) ≤ (M : ℝ) := by
  have hcomb := staticFilter_card_lower_bound encode member hNoFN hFP
  have hchoosePos : 0 < Nat.choose (n + f) n := Nat.choose_pos (Nat.le_add_right n f)
  have hpow : (Fintype.card U) ^ n ≤ 2 ^ M * (n + f) ^ n := by
    have h1 : (Fintype.card U) ^ n * Nat.choose (n + f) n ≤
        (n + f) ^ n * Nat.choose (Fintype.card U) n := pow_mul_choose_le hnfLe
    have h2 : (n + f) ^ n * Nat.choose (Fintype.card U) n ≤
        (n + f) ^ n * (2 ^ M * Nat.choose (n + f) n) := Nat.mul_le_mul_left _ hcomb
    have h3 : (Fintype.card U) ^ n * Nat.choose (n + f) n ≤
        (2 ^ M * (n + f) ^ n) * Nat.choose (n + f) n := by
      calc
        _ ≤ (n + f) ^ n * (2 ^ M * Nat.choose (n + f) n) := le_trans h1 h2
        _ = (2 ^ M * (n + f) ^ n) * Nat.choose (n + f) n := by ring
    exact Nat.le_of_mul_le_mul_right h3 hchoosePos
  have huPos : (0 : ℝ) < (Fintype.card U : ℝ) := by
    exact_mod_cast lt_of_lt_of_le hnfPos hnfLe
  have hnfPosR : (0 : ℝ) < ((n + f : ℕ) : ℝ) := by exact_mod_cast hnfPos
  have hinvLe : 1 / ε ≤ (Fintype.card U : ℝ) / ((n + f : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hεPos hnfPosR, one_mul]
    exact (div_le_iff₀ huPos).mp hfrac |>.trans_eq (mul_comm ε _)
  have hpowR : ((1 / ε) ^ n : ℝ) ≤ (2 : ℝ) ^ M := by
    have h1 : ((1 / ε) ^ n : ℝ) ≤ ((Fintype.card U : ℝ) / ((n + f : ℕ) : ℝ)) ^ n :=
      pow_le_pow_left₀ (by positivity) hinvLe n
    have h2 : ((Fintype.card U : ℝ) / ((n + f : ℕ) : ℝ)) ^ n ≤ (2 : ℝ) ^ M := by
      rw [div_pow, div_le_iff₀ (pow_pos hnfPosR n)]
      exact_mod_cast hpow
    exact le_trans h1 h2
  have hlog : Real.logb 2 ((1 / ε) ^ n) ≤ Real.logb 2 ((2 : ℝ) ^ M) :=
    Real.logb_le_logb_of_le (by norm_num) (pow_pos (by positivity) n) hpowR
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  exact hlog

/-! ### Static Approximate-Membership Bridge to `Cslib.DataStructure.ApproximateMembership` -/

/-- Execute a static sequence of `Cslib.DataStructure.ApproximateMembership.Op` operations against
a fixed constructed binary fuse filter `bf`: inserts and deletes observe `PUnit.unit`, and
queries observe `bf.query u`. -/
@[expose] def staticTranscript {cfg : FuseConfig} {U k : ℕ}
    (bf : BinaryFuseFilter cfg (Fin U) k)
    (ops : List (Cslib.DataStructure.ApproximateMembership.Op U)) :
    List (Cslib.DataStructure.ApproximateMembership.Label U) :=
  ops.map fun o ↦
    match o with
    | .insert u => ⟨.insert u, PUnit.unit⟩
    | .delete u => ⟨.delete u, PUnit.unit⟩
    | .query u => ⟨.query u, bf.query u⟩

/-- Any static operation sequence whose active set at every query is contained in `S` has zero
false negatives (`Cslib.DataStructure.ApproximateMembership.NoFalseNegatives`) when answered by a
binary fuse filter built for `S`. -/
theorem staticTranscript_noFalseNegatives {cfg : FuseConfig} {U k : ℕ}
    {h : FuseHash cfg (Fin U)} {F : Fin U → BitVec k} {S : Finset (Fin U)}
    {bf : BinaryFuseFilter cfg (Fin U) k} (hbuild : buildFilter h F S = some bf)
    (ops : List (Cslib.DataStructure.ApproximateMembership.Op U))
    (hSub : ∀ idx < ops.length,
      Cslib.DataStructure.ApproximateMembership.activeSetBefore ops idx ⊆ S) :
    Cslib.DataStructure.ApproximateMembership.NoFalseNegatives ops (staticTranscript bf ops) := by
  intro idx hidx u hop hu
  have huS : u ∈ S := hSub idx hidx hu
  have hq : bf.query u = true := (buildFilter_no_false_negatives hbuild huS).2
  dsimp only [staticTranscript]
  rw [List.getElem?_map, hop]
  simp [hq]

/-- Under a uniformly random `k`-bit fingerprint function, the `FalsePositiveAt` event in
`Cslib.DataStructure.ApproximateMembership` at any query of an absent key `u ∉ S` occurs with
exact probability `(2 ^ k : ℝ≥0∞)⁻¹`. -/
theorem staticTranscript_falsePositiveAt_prob {cfg : FuseConfig} {U k : ℕ}
    (h : FuseHash cfg (Fin U)) {S : Finset (Fin U)} (hpeel : IsPeelable h S)
    (ops : List (Cslib.DataStructure.ApproximateMembership.Op U))
    {idx : ℕ} {u : Fin U}
    (hop : ops[idx]? = some (.query u)) (hu : u ∉ S) :
    ((Cslib.Probability.PMF.uniformOfFintype (Fin U → BitVec k)).map
      (fun F ↦ staticTranscript ⟨h, F, assignTable h F (peel h S).2⟩ ops)).toOuterMeasure
        {tr | Cslib.DataStructure.ApproximateMembership.FalsePositiveAt tr idx u} =
      (2 ^ k : ℝ≥0∞)⁻¹ := by
  have : Nonempty (Fin U → BitVec k) := ⟨fun _ ↦ 0#k⟩
  rw [PMF.toOuterMeasure_map_apply]
  have hpre :
      (fun F : Fin U → BitVec k ↦ staticTranscript ⟨h, F, assignTable h F (peel h S).2⟩ ops) ⁻¹'
        {tr | Cslib.DataStructure.ApproximateMembership.FalsePositiveAt tr idx u} =
      {F : Fin U → BitVec k | queryBuilt h F S u = true} := by
    ext F
    simp only [Set.mem_preimage, Set.mem_ofPred_eq,
      Cslib.DataStructure.ApproximateMembership.FalsePositiveAt, staticTranscript,
      List.getElem?_map, hop, Option.map_some, Option.some.injEq, Sigma.mk.inj_iff,
      heq_eq_eq, true_and]
    rw [queryBuilt_eq_true_iff hpeel, BinaryFuseFilter.query_eq_true_iff]
    rfl
  rw [hpre]
  exact falsePositive_prob_uniform h hpeel hu

end Papers.arxiv_2201_01174
