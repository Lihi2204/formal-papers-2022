module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ngoc Hoang Anh Mai, "A symbolic algorithm
   for exact polynomial optimization strengthened with Fritz John conditions", arXiv:2206.02643,
   https://arxiv.org/abs/2206.02643. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.RealAlgebraic.AlgebraicSet
public import PaperLib.Geometry.RealAlgebraic.Dimension
public import PaperLib.Geometry.RealAlgebraic.OneDim
public import Papers.arxiv_2206_02643.Defs
public import Papers.arxiv_2206_02643.RealNullstellensatz
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Basic

import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Closure
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Topology

/-!
# Semialgebraic Images, Dimension Preservation, and Polynomial Optimization Algorithms

Formalizes the semi-algebraic geometry lemmas and the symbolic dimension and optimization
algorithms from Sections 2.3, 3, 4, and 5.1 of Ngoc Hoang Anh Mai, *A symbolic algorithm for exact
polynomial optimization strengthened with Fritz John conditions* (under standard Lean axioms):

- **Semi-algebraic membership of feasible and first-order loci**: semi-algebraicity of `S(g)`,
  real algebraic sets `V(S)`, and the lifted Fritz John / KKT sets `W_1, …, W_4`
  (`isSemialgebraic_zeroLocus_of_finite`, `isSemialgebraic_fjSet`, `isSemialgebraic_fjPlusSet`,
  `isSemialgebraic_kktSet`, `isSemialgebraic_kktPlusSet`).
- **1D real Zariski closure and dimension helpers**: `zariskiClosureReal` and `realSetDim`
  identifying `ℝ` with `Unit → ℝ` and `Fin 1 → ℝ`, together with empty/universe/singleton/finite
  identities and monotonicity.
- **Properties of semi-algebraic sets**: finite union
  of finite intersections presentation (Eq. 20, `isSemialgebraic_iff_exists_finset_union_inter`),
  polynomial images of semi-algebraic sets are semi-algebraic (`isSemialgebraic_image_poly`), and
  semi-algebraic subsets of `ℝ` are finite unions of points and intervals
  (`isSemialgebraic_real_iff_isFiniteUnionOfPointsAndIntervals`,
  `isSemialgebraic_real_finite_union_intervals`).
- **Dimension equality**: finite subsets of `ℝ` equal their real Zariski
  closure (`eq_zariskiClosureReal_of_finite`), infinite subsets of `ℝ` are Zariski dense
  (`zariskiClosureReal_eq_univ_of_infinite`), and `dim(f(A)) = dim(Z(f(A)))` for every
  semi-algebraic set `A` (`realSetDim_image_eq_realSetDim_zariskiClosure`,
  `dim_image_eq_dim_zariskiClosure_of_isClosed`).
- **Algorithm 2 (`\label{alg:dim}`, Remark 9)**: computing `dim(f(V(S)))`
  via Algorithm 1 (`algDim`, `finite_zeroLocus_of_ne_univ`,
  `realSetDim_zeroLocus_eq_zero_of_nonempty_of_ne_univ`,
  `zeroLocus_eq_univ_of_empty_or_singleton_zero`, `algDim_eq_dim_image`).
- **Algorithms 3–4 & Remark 12**: slack-variable
  system `slackSystem`, `IsAlgImageSemiOutput`, `algImageSemi`, `algImageSemi_finite`,
  `zeroLocus_algImageSemi_eq_zariskiClosureReal`, `extract_finite_points_eq`, `algDimSemi`, and
  `algDimSemi_eq_dim_image`.
- **Algorithm 5, Remark 14, Lemma 10, & Remark 15**: `algDimSemiOpt`, boundary cases
  (`algDimSemiOpt_eq_bot_of_zeroLocus_eq_univ`, `algDimSemiOpt_eq_top_of_zeroLocus_eq_empty`),
  exact attainment (`algDimSemiOpt_eq_sInf_of_finite`,
  `isLeast_image_of_algDimSemiOpt_nonempty_finite`), and candidate filtering
  (`filter_candidate_values_eq_image`, `sInf_filter_candidate_values_eq`,
  `minimizer_of_mem_filter_candidate_values`).
-/

public section

open MvPolynomial Set

namespace Papers.arxiv_2206_02643

/-! ### 1. Semi-Algebraicity of Feasible and First-Order Multiplier Sets -/

/-- Every basic closed semi-algebraic set `S(g)` is semi-algebraic. -/
theorem isSemialgebraic_basicSemialgebraicSet {n m : ℕ} (g : Fin m → MvPolynomial (Fin n) ℝ) :
    TauCeti.IsSemialgebraic (basicSemialgebraicSet g) := by
  have heq : basicSemialgebraicSet g = ⋂ j : Fin m, {x : Fin n → ℝ | 0 ≤ eval x (g j)} := by
    ext x
    simp
  rw [heq]
  exact TauCeti.IsSemialgebraic.iInter fun j ↦ TauCeti.isSemialgebraic_eval_nonneg (g j)

/-- Every real algebraic variety `V(S)` on finitely many variables is semi-algebraic. -/
theorem isSemialgebraic_zeroLocus_of_finite {σ : Type*} [Finite σ]
    (S : Set (MvPolynomial σ ℝ)) :
    TauCeti.IsSemialgebraic (zeroLocus ℝ (Ideal.span S) : Set (σ → ℝ)) :=
  (MvPolynomial.IsAlgebraicSet.zeroLocus (Ideal.span S)).isSemialgebraic

/-- The lifted Fritz John set `W_1 = (S(g) × ℝ^{m+1}) ∩ V(h_FJ)` is semi-algebraic. -/
theorem isSemialgebraic_fjSet {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) :
    TauCeti.IsSemialgebraic (fjSet f g) :=
  ((isSemialgebraic_basicSemialgebraicSet g).preimage_comp Sum.inl).inter
    (isSemialgebraic_zeroLocus_of_finite (polyFJ f g))

/-- The lifted squared-multiplier Fritz John set `W_2 = (S(g) × ℝ^{m+1}) ∩ V(h_FJ^+)` is
semi-algebraic. -/
theorem isSemialgebraic_fjPlusSet {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) :
    TauCeti.IsSemialgebraic (fjPlusSet f g) :=
  ((isSemialgebraic_basicSemialgebraicSet g).preimage_comp Sum.inl).inter
    (isSemialgebraic_zeroLocus_of_finite (polyFJPlus f g))

/-- The lifted KKT set `W_3 = (S(g) × ℝ^m) ∩ V(h_KKT)` is semi-algebraic. -/
theorem isSemialgebraic_kktSet {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) :
    TauCeti.IsSemialgebraic (kktSet f g) :=
  ((isSemialgebraic_basicSemialgebraicSet g).preimage_comp Sum.inl).inter
    (isSemialgebraic_zeroLocus_of_finite (polyKKT f g))

/-- The lifted squared-multiplier KKT set `W_4 = (S(g) × ℝ^m) ∩ V(h_KKT^+)` is semi-algebraic. -/
theorem isSemialgebraic_kktPlusSet {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) :
    TauCeti.IsSemialgebraic (kktPlusSet f g) :=
  ((isSemialgebraic_basicSemialgebraicSet g).preimage_comp Sum.inl).inter
    (isSemialgebraic_zeroLocus_of_finite (polyKKTPlus f g))

/-! ### 2. One-Dimensional Real Zariski Closure and Dimension Helpers -/

/-- Real Zariski closure `Z(T) ⊆ ℝ` of a subset `T ⊆ ℝ`, identifying `ℝ` with `Unit → ℝ`. -/
@[expose] noncomputable def zariskiClosureReal (T : Set ℝ) : Set ℝ :=
  {t : ℝ | (fun _ : Unit ↦ t) ∈ zariskiClosure ℝ ((fun y : ℝ ↦ fun _ : Unit ↦ y) '' T)}

/-- Definitional unfolding of `zariskiClosureReal`. -/
theorem zariskiClosureReal_def (T : Set ℝ) :
    zariskiClosureReal T =
      {t : ℝ | (fun _ : Unit ↦ t) ∈ zariskiClosure ℝ ((fun y : ℝ ↦ fun _ : Unit ↦ y) '' T)} :=
  rfl

/-- Membership characterization for `zariskiClosureReal`. -/
@[simp, grind =]
theorem mem_zariskiClosureReal_iff {T : Set ℝ} {t : ℝ} :
    t ∈ zariskiClosureReal T ↔
      (fun _ : Unit ↦ t) ∈ zariskiClosure ℝ ((fun y : ℝ ↦ fun _ : Unit ↦ y) '' T) :=
  Iff.rfl

/-- Semi-algebraic dimension `dim(T) ∈ WithBot ℕ∞` of a subset `T ⊆ ℝ`, identifying `ℝ` with
`Fin 1 → ℝ`. -/
@[expose] noncomputable def realSetDim (T : Set ℝ) : WithBot ℕ∞ :=
  TauCeti.semialgebraicDim ((fun y : ℝ ↦ fun _ : Fin 1 ↦ y) '' T)

/-- Definitional unfolding of `realSetDim`. -/
theorem realSetDim_def (T : Set ℝ) :
    realSetDim T = TauCeti.semialgebraicDim ((fun y : ℝ ↦ fun _ : Fin 1 ↦ y) '' T) :=
  rfl

/-- The real Zariski closure of the empty set is empty. -/
@[simp]
theorem zariskiClosureReal_empty : zariskiClosureReal ∅ = ∅ := by
  ext t
  simp only [mem_zariskiClosureReal_iff, image_empty, mem_zariskiClosure_iff, mem_empty_iff_false,
    IsEmpty.forall_iff, implies_true, forall_true_left, iff_false]
  intro h
  have h1 := h 1
  simp at h1

/-- Every subset of `ℝ` is contained in its real Zariski closure. -/
theorem subset_zariskiClosureReal (T : Set ℝ) : T ⊆ zariskiClosureReal T :=
  fun _ ht ↦ mem_zariskiClosure_iff.2 fun _ hq ↦ hq _ (mem_image_of_mem _ ht)

/-- The real Zariski closure of `ℝ` is `ℝ`. -/
@[simp]
theorem zariskiClosureReal_univ : zariskiClosureReal Set.univ = Set.univ :=
  eq_univ_of_univ_subset (subset_zariskiClosureReal Set.univ)

/-- The empty subset of `ℝ` has dimension `⊥`. -/
@[simp]
theorem realSetDim_empty : realSetDim ∅ = ⊥ := by
  simp [realSetDim]

/-- The whole real line `ℝ` has dimension `1`. -/
@[simp]
theorem realSetDim_univ : realSetDim Set.univ = 1 := by
  have huniv : ((fun y : ℝ ↦ fun _ : Fin 1 ↦ y) '' (Set.univ : Set ℝ)) =
      (Set.univ : Set (Fin 1 → ℝ)) := by
    ext x
    simp only [mem_image, mem_univ, true_and, iff_true]
    exact ⟨x 0, funext fun i ↦ by rw [Subsingleton.elim i 0]⟩
  rw [realSetDim, huniv, TauCeti.semialgebraicDim_univ]
  rfl

/-- Every singleton subset of `ℝ` has semi-algebraic dimension `0`. -/
@[simp]
theorem realSetDim_singleton (t : ℝ) : realSetDim ({t} : Set ℝ) = 0 := by
  rw [realSetDim, image_singleton, TauCeti.semialgebraicDim_singleton]

/-- Every nonempty finite subset of `ℝ` has semi-algebraic dimension `0`. -/
theorem realSetDim_eq_zero_of_nonempty_finite {T : Set ℝ} (hne : T.Nonempty) (hT : T.Finite) :
    realSetDim T = 0 :=
  TauCeti.semialgebraicDim_eq_zero_of_finite (hne.image _) (hT.image _)

/-- One-dimensional semi-algebraic dimension is monotone. -/
theorem realSetDim_mono {S T : Set ℝ} (h : S ⊆ T) : realSetDim S ≤ realSetDim T :=
  TauCeti.semialgebraicDim_mono (image_mono h)

/-- Every subset of `ℝ` has dimension at most `1`. -/
theorem realSetDim_le_one (T : Set ℝ) : realSetDim T ≤ 1 := by
  simpa [realSetDim] using TauCeti.semialgebraicDim_le ((fun y : ℝ ↦ fun _ : Fin 1 ↦ y) '' T)

/-! ### 3. Section 2.3 Eq. (20) and Properties of Semi-Algebraic Sets (Lemma 2) -/

private def signedPolyAtom {σ R : Type*} [CommRing R] [LinearOrder R]
    (c : MvPolynomial σ R × Bool) : Set (σ → R) :=
  if c.2 then {x | 0 < eval x c.1} else {x | eval x c.1 = 0}

private lemma isSemialgebraic_signedPolyAtom {σ R : Type*} [CommRing R] [LinearOrder R]
    (c : MvPolynomial σ R × Bool) : TauCeti.IsSemialgebraic (signedPolyAtom c) := by
  cases hb : c.2 <;> simp [signedPolyAtom, hb, TauCeti.isSemialgebraic_eval_pos,
    TauCeti.isSemialgebraic_eval_eq_zero]

private noncomputable def negSignedPolyAtoms {σ R : Type*} [CommRing R]
    (c : MvPolynomial σ R × Bool) : Finset (MvPolynomial σ R × Bool) := by
  classical
  exact if c.2 then {(c.1, false), (-c.1, true)} else {(c.1, true), (-c.1, true)}

private lemma compl_signedPolyAtom {σ R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (c : MvPolynomial σ R × Bool) :
    (signedPolyAtom c)ᶜ = ⋃ d ∈ negSignedPolyAtoms c, signedPolyAtom d := by
  classical
  rcases c with ⟨p, b⟩
  cases b
  · ext x
    simp only [signedPolyAtom, negSignedPolyAtoms, Bool.false_eq_true, ↓reduceIte,
      mem_compl_iff, mem_ofPred_eq, mem_iUnion, Finset.mem_insert, Finset.mem_singleton,
      exists_prop, exists_eq_or_imp, exists_eq_left, map_neg, neg_pos]
    exact ne_iff_gt_or_lt
  · ext x
    simp only [signedPolyAtom, negSignedPolyAtoms, ↓reduceIte, mem_compl_iff, mem_ofPred_eq,
      not_lt, mem_iUnion, Finset.mem_insert, Finset.mem_singleton, exists_prop,
      exists_eq_or_imp, exists_eq_left, map_neg, neg_pos]
    exact le_iff_eq_or_lt

private lemma isSetAlgebra_finsetUnionInter {σ R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    MeasureTheory.IsSetAlgebra
      {s : Set (σ → R) | ∃ 𝒜 : Finset (Finset (MvPolynomial σ R × Bool)),
        s = ⋃ B ∈ 𝒜, ⋂ c ∈ B, signedPolyAtom c} := by
  classical
  have hinter : ∀ 𝒜₁ 𝒜₂ : Finset (Finset (MvPolynomial σ R × Bool)),
      (⋃ B ∈ 𝒜₁, ⋂ c ∈ B, signedPolyAtom c) ∩ (⋃ B ∈ 𝒜₂, ⋂ c ∈ B, signedPolyAtom c) =
        ⋃ B ∈ (𝒜₁ ×ˢ 𝒜₂).image (fun p ↦ p.1 ∪ p.2), ⋂ c ∈ B, signedPolyAtom c := by
    intro 𝒜₁ 𝒜₂
    ext x
    simp only [mem_inter_iff, mem_iUnion, exists_prop, mem_iInter, Finset.mem_image,
      Finset.mem_product]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨B₁, hB₁, hx₁⟩, ⟨B₂, hB₂, hx₂⟩⟩
      refine ⟨B₁ ∪ B₂, ⟨⟨B₁, B₂⟩, ⟨hB₁, hB₂⟩, rfl⟩, fun c hc ↦ ?_⟩
      rcases Finset.mem_union.1 hc with hc₁ | hc₂
      · exact hx₁ c hc₁
      · exact hx₂ c hc₂
    · rintro ⟨_, ⟨⟨B₁, B₂⟩, ⟨hB₁, hB₂⟩, rfl⟩, hx⟩
      exact ⟨⟨B₁, hB₁, fun c hc ↦ hx c (Finset.mem_union.2 (Or.inl hc))⟩,
        ⟨B₂, hB₂, fun c hc ↦ hx c (Finset.mem_union.2 (Or.inr hc))⟩⟩
  refine
    { empty_mem := ⟨∅, by simp⟩
      compl_mem := ?_
      union_mem := fun _ _ ⟨𝒜₁, h₁⟩ ⟨𝒜₂, h₂⟩ ↦
        ⟨𝒜₁ ∪ 𝒜₂, by rw [h₁, h₂]; ext x; simp [or_and_right, exists_or]⟩ }
  rintro _ ⟨𝒜, rfl⟩
  induction 𝒜 using Finset.induction with
  | empty => exact ⟨{∅}, by ext x; simp⟩
  | insert B 𝒜 _ ih =>
    obtain ⟨𝒜', h𝒜'⟩ := ih
    have hB_compl : (⋂ c ∈ B, signedPolyAtom c)ᶜ =
        ⋃ D ∈ B.biUnion (fun c ↦ (negSignedPolyAtoms c).image fun d ↦ ({d} : Finset _)),
          ⋂ d ∈ D, signedPolyAtom d := by
      ext x
      simp only [mem_compl_iff, mem_iInter, not_forall, mem_iUnion, exists_prop,
        Finset.mem_biUnion, Finset.mem_image]
      simp only [← mem_compl_iff, compl_signedPolyAtom, mem_iUnion, exists_prop]
      refine ⟨?_, ?_⟩
      · rintro ⟨c, hcB, d, hd, hxd⟩
        exact ⟨{d}, ⟨c, hcB, d, hd, rfl⟩, fun d' hd' ↦ Finset.mem_singleton.1 hd' ▸ hxd⟩
      · rintro ⟨_, ⟨c, hcB, d, hd, rfl⟩, hxd⟩
        exact ⟨c, hcB, d, hd, hxd d (Finset.mem_singleton_self d)⟩
    have hsplit : (⋃ B₀ ∈ insert B 𝒜, ⋂ c ∈ B₀, signedPolyAtom c)ᶜ =
        (⋂ c ∈ B, signedPolyAtom c)ᶜ ∩ (⋃ B₀ ∈ 𝒜, ⋂ c ∈ B₀, signedPolyAtom c)ᶜ := by
      ext x
      simp
    rw [hsplit, hB_compl, h𝒜', hinter]
    exact ⟨_, rfl⟩

/-- **Section 2.3 Eq. (20)**: a subset `s ⊆ σ → R` over a linearly
ordered field (or strict ordered ring) is semi-algebraic if and only if it is a finite union of
finite intersections of strict positivity sets `{x | 0 < eval x p}` and zero sets
`{x | eval x p = 0}`. -/
theorem isSemialgebraic_iff_exists_finset_union_inter {σ R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {s : Set (σ → R)} :
    TauCeti.IsSemialgebraic s ↔
      ∃ 𝒜 : Finset (Finset (MvPolynomial σ R × Bool)),
        s = ⋃ B ∈ 𝒜, ⋂ c ∈ B,
          if c.2 then {x : σ → R | 0 < eval x c.1} else {x : σ → R | eval x c.1 = 0} := by
  refine ⟨fun hs ↦ ?_, ?_⟩
  · exact TauCeti.setOf_isSemialgebraic_subset isSetAlgebra_finsetUnionInter
      (fun p ↦ ⟨{{(p, false)}}, by ext x; simp [signedPolyAtom]⟩)
      (fun p ↦ ⟨{{(p, true)}}, by ext x; simp [signedPolyAtom]⟩) hs
  · rintro ⟨𝒜, rfl⟩
    refine TauCeti.IsSemialgebraic.biUnion 𝒜.finite_toSet fun B _ ↦ ?_
    refine TauCeti.IsSemialgebraic.biInter B.finite_toSet fun c _ ↦ ?_
    exact isSemialgebraic_signedPolyAtom c

/-- **Lemma 2(1)**: the image of a semi-algebraic
set `A ⊆ ℝⁿ` under a polynomial `f ∈ ℝ[x_1, …, x_n]` is semi-algebraic in `ℝ`. -/
theorem isSemialgebraic_image_poly {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : TauCeti.IsSemialgebraic A) (f : MvPolynomial (Fin n) ℝ) :
    TauCeti.IsSemialgebraic ((fun y : ℝ ↦ fun _ : Fin 1 ↦ y) '' ((fun x ↦ eval x f) '' A)) := by
  have himg : ((fun y : ℝ ↦ fun _ : Fin 1 ↦ y) '' ((fun x ↦ eval x f) '' A)) =
      (fun x (_ : Fin 1) ↦ eval x f) '' A := by
    ext z
    simp [eq_comm]
  rw [himg]
  exact hA.image_eval (fun _ : Fin 1 ↦ f)

private lemma setOf_apply_zero_mem_eq_image_const (T : Set ℝ) :
    {x : Fin 1 → ℝ | x 0 ∈ T} = (fun y : ℝ ↦ fun _ : Fin 1 ↦ y) '' T := by
  ext x
  simp only [mem_ofPred_eq, mem_image]
  exact ⟨fun hx ↦ ⟨x 0, hx, funext fun i ↦ congrArg x (Subsingleton.elim 0 i)⟩,
    fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy⟩

/-- **Lemma 2(2) (`\label{lem:properties.semi-algebraic.set}`, characterization)**: a subset `T ⊆ ℝ`
is semi-algebraic if and only if it is a finite union of points and open intervals. -/
theorem isSemialgebraic_real_iff_isFiniteUnionOfPointsAndIntervals {T : Set ℝ} :
    TauCeti.IsSemialgebraic ((fun y : ℝ ↦ fun _ : Fin 1 ↦ y) '' T) ↔
      T.IsFiniteUnionOfPointsAndIntervals := by
  rw [← setOf_apply_zero_mem_eq_image_const]
  exact TauCeti.isSemialgebraic_setOf_apply_zero_mem_iff

/-- **Lemma 2(2)**: every semi-algebraic subset of
`ℝ` is a finite union of order-connected sets (points and intervals). -/
theorem isSemialgebraic_real_finite_union_intervals {T : Set ℝ}
    (hT : TauCeti.IsSemialgebraic ((fun y : ℝ ↦ fun _ : Fin 1 ↦ y) '' T)) :
    ∃ 𝒞 : Set (Set ℝ), 𝒞.Finite ∧ (∀ I ∈ 𝒞, I.OrdConnected) ∧ ⋃₀ 𝒞 = T := by
  rcases isSemialgebraic_real_iff_isFiniteUnionOfPointsAndIntervals.1 hT with
    ⟨P, ℐ, hP, hℐ, hI, hTeq⟩
  refine ⟨(fun a : ℝ ↦ ({a} : Set ℝ)) '' P ∪ ℐ, (hP.image _).union hℐ, ?_, ?_⟩
  · rintro I (⟨a, _, rfl⟩ | hImem)
    · exact ordConnected_singleton
    · rcases hI I hImem with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
      exacts [ordConnected_empty, ordConnected_univ, ordConnected_Iio, ordConnected_Ioi,
        ordConnected_Ioo]
  · ext y
    rw [hTeq, mem_sUnion, mem_union, mem_sUnion]
    refine ⟨?_, ?_⟩
    · rintro ⟨I, (⟨a, haP, rfl⟩ | hI), hyI⟩
      · exact Or.inl (by simpa [mem_singleton_iff.1 hyI] using haP)
      · exact Or.inr ⟨I, hI, hyI⟩
    · rintro (hyP | ⟨I, hI, hyI⟩)
      · exact ⟨{y}, Or.inl ⟨y, hyP, rfl⟩, rfl⟩
      · exact ⟨I, Or.inr hI, hyI⟩

/-! ### 4. Zariski Closure and Dimension of Polynomial Images (Lemma 4) -/

private lemma eval_uniqueAlgEquiv_real {t : ℝ} (q : MvPolynomial Unit ℝ) :
    (uniqueAlgEquiv ℝ Unit q).eval t = aeval (fun _ : Unit ↦ t) q := by
  have hhom : (Polynomial.aeval t).comp (uniqueAlgEquiv ℝ Unit).toAlgHom =
      aeval (R := ℝ) (fun _ : Unit ↦ t) := by
    apply MvPolynomial.algHom_ext
    intro u
    cases u
    simp
  simpa [Polynomial.coe_aeval_eq_eval] using AlgHom.congr_fun hhom q

/-- **Lemma 4 (finite case)**: if `T ⊆ ℝ` is finite, then `Z(T) = T`. -/
theorem eq_zariskiClosureReal_of_finite {T : Set ℝ} (hT : T.Finite) :
    zariskiClosureReal T = T := by
  refine Subset.antisymm ?_ (subset_zariskiClosureReal T)
  intro t ht
  rw [mem_zariskiClosureReal_iff, mem_zariskiClosure_iff] at ht
  let s : Finset ℝ := hT.toFinset
  let q : MvPolynomial Unit ℝ := ∏ a ∈ s, (X () - C a)
  have hq_van : ∀ y ∈ (fun y : ℝ ↦ fun _ : Unit ↦ y) '' T, aeval y q = 0 := by
    rintro _ ⟨r, hr, rfl⟩
    have hrs : r ∈ s := hT.mem_toFinset.2 hr
    simp only [q, map_prod, map_sub, aeval_X, aeval_C]
    exact Finset.prod_eq_zero hrs (sub_self r)
  have hqt : aeval (fun _ : Unit ↦ t) q = 0 := ht q hq_van
  simp only [q, map_prod, map_sub, aeval_X, aeval_C, Finset.prod_eq_zero_iff, sub_eq_zero] at hqt
  obtain ⟨a, has, rfl⟩ := hqt
  exact hT.mem_toFinset.1 has

/-- **Lemma 4 (infinite case)**: if `T ⊆ ℝ` is infinite, then `Z(T) = ℝ`. -/
theorem zariskiClosureReal_eq_univ_of_infinite {T : Set ℝ} (hT : T.Infinite) :
    zariskiClosureReal T = Set.univ := by
  refine eq_univ_of_forall fun t ↦ ?_
  rw [mem_zariskiClosureReal_iff, mem_zariskiClosure_iff]
  intro q hq
  let p : Polynomial ℝ := uniqueAlgEquiv ℝ Unit q
  have hp_roots : ∀ r ∈ T, p.eval r = 0 := by
    intro r hr
    rw [eval_uniqueAlgEquiv_real]
    exact hq _ ⟨r, hr, rfl⟩
  have hp0 : p = 0 := by
    by_contra hpne
    have hsub : T ⊆ (p.roots.toFinset : Set ℝ) := by
      intro r hr
      simp [Polynomial.mem_roots hpne, hp_roots r hr]
    exact hT (p.roots.toFinset.finite_toSet.subset hsub)
  rw [← eval_uniqueAlgEquiv_real]
  simp [p, hp0]

/-- **Lemma 4 (general semi-algebraic case)**: for any semi-algebraic
set `A ⊆ ℝⁿ` and polynomial `f ∈ ℝ[x_1, …, x_n]`, `dim(f(A)) = dim(Z(f(A)))`. -/
theorem realSetDim_image_eq_realSetDim_zariskiClosure {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : TauCeti.IsSemialgebraic A) (f : MvPolynomial (Fin n) ℝ) :
    realSetDim ((fun x ↦ eval x f) '' A) =
      realSetDim (zariskiClosureReal ((fun x ↦ eval x f) '' A)) := by
  let T : Set ℝ := (fun x ↦ eval x f) '' A
  let S₁ : Set (Fin 1 → ℝ) := (fun y : ℝ ↦ fun _ : Fin 1 ↦ y) '' T
  have hS₁ : TauCeti.IsSemialgebraic S₁ := isSemialgebraic_image_poly hA f
  by_cases hfin : T.Finite
  · rw [eq_zariskiClosureReal_of_finite hfin]
  · have hinfT : T.Infinite := hfin
    rw [zariskiClosureReal_eq_univ_of_infinite hinfT, realSetDim_univ]
    have hinfS₁ : S₁.Infinite := fun hfinS₁ ↦
      hinfT (hfinS₁.of_finite_image fun a _ b _ hab ↦ congrFun hab 0)
    refine le_antisymm (realSetDim_le_one T) ?_
    rw [realSetDim_def]
    exact hS₁.infinite_iff_one_le_semialgebraicDim.1 hinfS₁

/-- **Lemma 4**: for any closed semi-algebraic subset `A ⊆ ℝⁿ` and
polynomial `f ∈ ℝ[x_1, …, x_n]`, `dim(f(A)) = dim(Z(f(A)))`. -/
theorem dim_image_eq_dim_zariskiClosure_of_isClosed {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA_closed : IsClosed A) (hA : TauCeti.IsSemialgebraic A) (f : MvPolynomial (Fin n) ℝ) :
    realSetDim ((fun x ↦ eval x f) '' A) =
      realSetDim (zariskiClosureReal ((fun x ↦ eval x f) '' A)) := by
  rw [← hA_closed.closure_eq]
  exact realSetDim_image_eq_realSetDim_zariskiClosure hA.closure f

/-! ### 5. Dimension of Polynomial Image of a Real Variety (Algorithm 2, Remark 9, Lemma 7) -/

/-- **Algorithm 2**: computes the dimension of the image `f(V(S))` as the
one-dimensional semi-algebraic dimension of the real zero set `V(ĥ)` returned by Algorithm 1. -/
@[expose] noncomputable def algDim {n : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (S : Set (MvPolynomial (Fin n) ℝ)) : WithBot ℕ∞ :=
  realSetDim {t : ℝ | ∀ p ∈ algImage f S, p.eval t = 0}

/-- **Remark 9 (lines 604–605)**: if `V(Hhat) ≠ ℝ`, then `V(Hhat)` is finite. -/
theorem finite_zeroLocus_of_ne_univ {Hhat : Set (Polynomial ℝ)}
    (hne : {t : ℝ | ∀ p ∈ Hhat, p.eval t = 0} ≠ Set.univ) :
    {t : ℝ | ∀ p ∈ Hhat, p.eval t = 0}.Finite := by
  by_cases hall : ∀ p ∈ Hhat, p = 0
  · exact False.elim (hne (eq_univ_of_forall fun t p hp ↦ by simp [hall p hp]))
  · push Not at hall
    obtain ⟨p, hpH, hp0⟩ := hall
    refine (p.roots.toFinset.finite_toSet).subset fun t ht ↦ ?_
    simp [Polynomial.mem_roots hp0, ht p hpH]

/-- **Remark 9 (lines 604–606)**: if `V(Hhat)` is nonempty and `V(Hhat) ≠ ℝ`, then
`realSetDim V(Hhat) = 0`. -/
theorem realSetDim_zeroLocus_eq_zero_of_nonempty_of_ne_univ {Hhat : Set (Polynomial ℝ)}
    (hne : {t : ℝ | ∀ p ∈ Hhat, p.eval t = 0}.Nonempty)
    (huniv : {t : ℝ | ∀ p ∈ Hhat, p.eval t = 0} ≠ Set.univ) :
    realSetDim {t : ℝ | ∀ p ∈ Hhat, p.eval t = 0} = 0 :=
  realSetDim_eq_zero_of_nonempty_finite hne (finite_zeroLocus_of_ne_univ huniv)

/-- **Remark 9 (line 607)**: if `Hhat = ∅` or `Hhat = {0}`, then `V(Hhat) = ℝ` (and hence
`realSetDim V(Hhat) = 1`). -/
theorem zeroLocus_eq_univ_of_empty_or_singleton_zero {Hhat : Set (Polynomial ℝ)}
    (h : Hhat = ∅ ∨ Hhat = {0}) :
    {t : ℝ | ∀ p ∈ Hhat, p.eval t = 0} = Set.univ := by
  rcases h with rfl | rfl <;> ext t <;> simp

/-- **Lemma 7**: `algDim f S` equals the semi-algebraic dimension of
the image `f(V(S))`. -/
theorem algDim_eq_dim_image {n : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (S : Set (MvPolynomial (Fin n) ℝ)) :
    algDim f S =
      realSetDim ((fun x ↦ eval x f) '' (zeroLocus ℝ (Ideal.span S) : Set (Fin n → ℝ))) := by
  rw [algDim, zeroLocus_algImage_eq_zariskiClosure]
  exact (realSetDim_image_eq_realSetDim_zariskiClosure
    (isSemialgebraic_zeroLocus_of_finite S) f).symm

/-! ### 6. Zariski Closure and Dimension of Image of a Basic Semi-Algebraic Set (Algorithms 3–4) -/

/-- Slack-variable polynomial system `h̃ = (g_1(x) - y_1^2, …, g_m(x) - y_m^2, S)` in
`ℝ[x_1, …, x_n, y_1, …, y_m]` from Step 1 of Algorithm 3. -/
@[expose] noncomputable def slackSystem {n m : ℕ} (g : Fin m → MvPolynomial (Fin n) ℝ)
    (S : Set (MvPolynomial (Fin n) ℝ)) : Set (MvPolynomial (Fin n ⊕ Fin m) ℝ) :=
  range (fun j : Fin m ↦ liftX (g j) - varLam j ^ 2) ∪ (liftX '' S)

/-- Characterization of the real zero locus of `slackSystem g S`. -/
theorem mem_zeroLocus_slackSystem_iff {n m : ℕ} {g : Fin m → MvPolynomial (Fin n) ℝ}
    {S : Set (MvPolynomial (Fin n) ℝ)} {z : Fin n ⊕ Fin m → ℝ} :
    z ∈ zeroLocus ℝ (Ideal.span (slackSystem g S)) ↔
      (∀ j : Fin m, eval (z ∘ Sum.inl) (g j) = z (Sum.inr j) ^ 2) ∧
        z ∘ Sum.inl ∈ zeroLocus ℝ (Ideal.span S) := by
  rw [zeroLocus_span, zeroLocus_span]
  constructor
  · intro hz
    refine ⟨fun j ↦ ?_, fun q hq ↦ ?_⟩
    · have hj := hz _ (Or.inl ⟨j, rfl⟩)
      simp only [map_sub, map_pow, aeval_liftX, aeval_varLam, sub_eq_zero] at hj
      exact hj
    · have hq' := hz _ (Or.inr ⟨q, hq, rfl⟩)
      simpa [aeval_liftX] using hq'
  · rintro ⟨hg, hS⟩ p (⟨j, rfl⟩ | ⟨q, hq, rfl⟩)
    · simp only [map_sub, map_pow, aeval_liftX, aeval_varLam, sub_eq_zero]
      exact hg j
    · simpa [aeval_liftX] using hS q hq

/-- Projecting `V(h̃)` via `f(x)` yields `f(S(g) ∩ V(S))` (proof of Lemma 8). -/
theorem image_zeroLocus_slackSystem_eq {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) (S : Set (MvPolynomial (Fin n) ℝ)) :
    (fun z ↦ eval z (liftX f)) ''
        (zeroLocus ℝ (Ideal.span (slackSystem g S)) : Set (Fin n ⊕ Fin m → ℝ)) =
      (fun x ↦ eval x f) '' (basicSemialgebraicSet g ∩ zeroLocus ℝ (Ideal.span S)) := by
  ext t
  simp only [mem_image, mem_inter_iff, mem_basicSemialgebraicSet_iff,
    mem_zeroLocus_slackSystem_iff, eval_liftX]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, ⟨⟨hg, hS⟩, rfl⟩⟩
    exact ⟨z ∘ Sum.inl, ⟨fun j ↦ hg j ▸ sq_nonneg (z (Sum.inr j)), hS⟩, rfl⟩
  · rintro ⟨x, ⟨⟨hg, hS⟩, rfl⟩⟩
    refine ⟨Sum.elim x (fun j : Fin m ↦ Real.sqrt (eval x (g j))), ⟨⟨fun j ↦ ?_, ?_⟩, ?_⟩⟩
    · simp [Real.sq_sqrt (hg j)]
    · simpa using hS
    · simp

/-- Specification of **Algorithm 3**: running Algorithm 1 on the
slack-variable polynomial system `h̃` (`slackSystem g S`) and lifted objective `f(x)`. -/
@[expose] def IsAlgImageSemiOutput {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) (S : Set (MvPolynomial (Fin n) ℝ))
    (Hhat : Set (Polynomial ℝ)) : Prop :=
  IsAlgImageOutput (rename finSumFinEquiv (liftX f))
    (rename finSumFinEquiv '' slackSystem g S) Hhat

/-- Nonconstructive realization of **Algorithm 3**. -/
@[expose] noncomputable def algImageSemi {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) (S : Set (MvPolynomial (Fin n) ℝ)) :
    Set (Polynomial ℝ) :=
  algImage (rename finSumFinEquiv (liftX f)) (rename finSumFinEquiv '' slackSystem g S)

/-- `algImageSemi f g S` satisfies `IsAlgImageSemiOutput f g S`. -/
theorem algImageSemi_spec {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) (S : Set (MvPolynomial (Fin n) ℝ)) :
    IsAlgImageSemiOutput f g S (algImageSemi f g S) :=
  algImage_spec _ _

/-- The univariate polynomial set `algImageSemi f g S` returned by Algorithm 3 is finite. -/
theorem algImageSemi_finite {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) (S : Set (MvPolynomial (Fin n) ℝ)) :
    (algImageSemi f g S).Finite :=
  (algImageSemi_spec f g S).finite

private lemma image_zeroLocus_rename_finSumFinEquiv {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) (S : Set (MvPolynomial (Fin n) ℝ)) :
    (fun w : Fin (n + m) → ℝ ↦ eval w (rename finSumFinEquiv (liftX f))) ''
        (zeroLocus ℝ (Ideal.span (rename finSumFinEquiv '' slackSystem g S)) :
          Set (Fin (n + m) → ℝ)) =
      (fun x ↦ eval x f) '' (basicSemialgebraicSet g ∩ zeroLocus ℝ (Ideal.span S)) := by
  rw [← image_zeroLocus_slackSystem_eq f g S]
  ext t
  simp only [mem_image, zeroLocus_span, eval_rename]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w ∘ finSumFinEquiv, fun p hp ↦ ?_, rfl⟩
    have hp' := hw (rename finSumFinEquiv p) ⟨p, hp, rfl⟩
    simpa [aeval_rename] using hp'
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z ∘ finSumFinEquiv.symm, ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      have hcomp : (z ∘ finSumFinEquiv.symm) ∘ finSumFinEquiv = z := by
        ext i
        simp
      simpa [aeval_rename, hcomp] using hz p hp
    · have hcomp : (z ∘ finSumFinEquiv.symm) ∘ finSumFinEquiv = z := by
        ext i
        simp
      rw [hcomp]

/-- **Correctness of Algorithm 3**: for any output `Hhat`
satisfying `IsAlgImageSemiOutput f g S Hhat`, `V(Hhat) = Z(f(S(g) ∩ V(S)))`. -/
theorem zeroLocus_of_isAlgImageSemiOutput {n m : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {S : Set (MvPolynomial (Fin n) ℝ)}
    {Hhat : Set (Polynomial ℝ)} (h : IsAlgImageSemiOutput f g S Hhat) :
    {t : ℝ | ∀ p ∈ Hhat, p.eval t = 0} =
      zariskiClosureReal
        ((fun x ↦ eval x f) '' (basicSemialgebraicSet g ∩ zeroLocus ℝ (Ideal.span S))) := by
  have h1 := zeroLocus_of_isAlgImageOutput h
  rw [image_zeroLocus_rename_finSumFinEquiv] at h1
  exact h1

/-- **Lemma 8**: `V(algImageSemi f g S) = Z(f(S(g) ∩ V(S)))`. -/
theorem zeroLocus_algImageSemi_eq_zariskiClosureReal {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) (S : Set (MvPolynomial (Fin n) ℝ)) :
    {t : ℝ | ∀ p ∈ algImageSemi f g S, p.eval t = 0} =
      zariskiClosureReal
        ((fun x ↦ eval x f) '' (basicSemialgebraicSet g ∩ zeroLocus ℝ (Ideal.span S))) :=
  zeroLocus_of_isAlgImageSemiOutput (algImageSemi_spec f g S)

/-- **Remark 12**: when `S(g) ∩ V(S)` is finite, running Algorithm 3
(`algImageSemi (X t) g S`) on each coordinate `x_t` produces a finite candidate box
`∏_t V(algImageSemi (X t) g S)` whose intersection with `S(g) ∩ V(S)` equals `S(g) ∩ V(S)`. -/
theorem extract_finite_points_eq {n m : ℕ} (g : Fin m → MvPolynomial (Fin n) ℝ)
    (S : Set (MvPolynomial (Fin n) ℝ))
    (hfin : (basicSemialgebraicSet g ∩ zeroLocus ℝ (Ideal.span S)).Finite) :
    {a : Fin n → ℝ | ∀ t : Fin n, ∀ p ∈ algImageSemi (X t) g S, p.eval (a t) = 0}.Finite ∧
      basicSemialgebraicSet g ∩ zeroLocus ℝ (Ideal.span S) =
        {a : Fin n → ℝ |
          (∀ t : Fin n, ∀ p ∈ algImageSemi (X t) g S, p.eval (a t) = 0) ∧
          a ∈ basicSemialgebraicSet g ∩ zeroLocus ℝ (Ideal.span S)} := by
  have hcoord (t : Fin n) :
      {r : ℝ | ∀ p ∈ algImageSemi (X t) g S, p.eval r = 0} =
        (fun x : Fin n → ℝ ↦ x t) ''
          (basicSemialgebraicSet g ∩ zeroLocus ℝ (Ideal.span S)) := by
    rw [zeroLocus_algImageSemi_eq_zariskiClosureReal]
    simpa [eval_X] using
      eq_zariskiClosureReal_of_finite (hfin.image (fun x : Fin n → ℝ ↦ x t))
  refine ⟨?_, ?_⟩
  · have hpi : (Set.pi univ fun t : Fin n ↦
        {r : ℝ | ∀ p ∈ algImageSemi (X t) g S, p.eval r = 0}).Finite :=
      Set.Finite.pi fun t ↦ by
        rw [hcoord t]
        exact hfin.image _
    simpa [Set.pi] using hpi
  · ext a
    simp only [mem_ofPred_eq, iff_and_self]
    intro ha t
    have hmem : a t ∈ {r : ℝ | ∀ p ∈ algImageSemi (X t) g S, p.eval r = 0} := by
      rw [hcoord t]
      exact ⟨a, ha, rfl⟩
    exact hmem

/-- **Algorithm 4**: computes the dimension of `f(S(g) ∩ V(S))` as
the one-dimensional semi-algebraic dimension of `V(algImageSemi f g S)`. -/
@[expose] noncomputable def algDimSemi {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) (S : Set (MvPolynomial (Fin n) ℝ)) : WithBot ℕ∞ :=
  realSetDim {t : ℝ | ∀ p ∈ algImageSemi f g S, p.eval t = 0}

/-- **Lemma 9**: `algDimSemi f g S` equals the semi-algebraic
dimension of `f(S(g) ∩ V(S))`. -/
theorem algDimSemi_eq_dim_image {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) (S : Set (MvPolynomial (Fin n) ℝ)) :
    algDimSemi f g S =
      realSetDim
        ((fun x ↦ eval x f) '' (basicSemialgebraicSet g ∩ zeroLocus ℝ (Ideal.span S))) := by
  rw [algDimSemi, zeroLocus_algImageSemi_eq_zariskiClosureReal]
  have hsem : TauCeti.IsSemialgebraic (basicSemialgebraicSet g ∩ zeroLocus ℝ (Ideal.span S)) :=
    (isSemialgebraic_basicSemialgebraicSet g).inter (isSemialgebraic_zeroLocus_of_finite S)
  exact (realSetDim_image_eq_realSetDim_zariskiClosure hsem f).symm

/-! ### 7. Polynomial Optimization Algorithm and Candidate Filtering (Section 5.1) -/

/-- **Algorithm 5**: computes `inf V(algImageSemi f g S)` in
`ℝ ∪ {±∞}` (`EReal`). -/
@[expose] noncomputable def algDimSemiOpt {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) (S : Set (MvPolynomial (Fin n) ℝ)) : EReal :=
  sInf ((fun t : ℝ ↦ (t : EReal)) '' {t : ℝ | ∀ p ∈ algImageSemi f g S, p.eval t = 0})

/-- **Remark 14 (line 716, first part)**: if `V(algImageSemi f g S) = ℝ`, then
`algDimSemiOpt f g S = -∞` (`⊥ : EReal`). -/
theorem algDimSemiOpt_eq_bot_of_zeroLocus_eq_univ {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) (S : Set (MvPolynomial (Fin n) ℝ))
    (h : {t : ℝ | ∀ p ∈ algImageSemi f g S, p.eval t = 0} = Set.univ) :
    algDimSemiOpt f g S = ⊥ := by
  rw [algDimSemiOpt, h, sInf_eq_bot]
  intro b hb
  cases b using EReal.rec with
  | bot => exact False.elim (lt_irrefl _ hb)
  | coe r => exact ⟨((r - 1 : ℝ) : EReal), ⟨r - 1, mem_univ _, rfl⟩,
      EReal.coe_lt_coe_iff.2 (sub_one_lt r)⟩
  | top => exact ⟨(0 : EReal), ⟨0, mem_univ _, rfl⟩, EReal.coe_lt_top 0⟩

/-- **Remark 14 (line 716, second part)**: if `V(algImageSemi f g S) = ∅`, then
`algDimSemiOpt f g S = +∞` (`⊤ : EReal`). -/
theorem algDimSemiOpt_eq_top_of_zeroLocus_eq_empty {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) (S : Set (MvPolynomial (Fin n) ℝ))
    (h : {t : ℝ | ∀ p ∈ algImageSemi f g S, p.eval t = 0} = ∅) :
    algDimSemiOpt f g S = ⊤ := by
  simp [algDimSemiOpt, h]

/-- **Lemma 10**: when `f(S(g) ∩ V(S))` is finite, `algDimSemiOpt f g S`
equals `inf_{x ∈ S(g) ∩ V(S)} f(x)` in `EReal`. -/
theorem algDimSemiOpt_eq_sInf_of_finite {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) (S : Set (MvPolynomial (Fin n) ℝ))
    (hfin : ((fun x ↦ eval x f) '' (basicSemialgebraicSet g ∩ zeroLocus ℝ (Ideal.span S))).Finite) :
    algDimSemiOpt f g S =
      sInf ((fun x ↦ ((eval x f : ℝ) : EReal)) ''
        (basicSemialgebraicSet g ∩ zeroLocus ℝ (Ideal.span S))) := by
  rw [algDimSemiOpt, zeroLocus_algImageSemi_eq_zariskiClosureReal,
    eq_zariskiClosureReal_of_finite hfin]
  congr 1
  ext y
  simp

/-- **Lemma 10 (attainment form)**: when `f(S(g) ∩ V(S))` is nonempty and
finite, `algDimSemiOpt f g S` equals a real minimum `(rStar : EReal)` of `f(S(g) ∩ V(S))`. -/
theorem isLeast_image_of_algDimSemiOpt_nonempty_finite {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) (S : Set (MvPolynomial (Fin n) ℝ))
    (hne : ((fun x ↦ eval x f) '' (basicSemialgebraicSet g ∩ zeroLocus ℝ (Ideal.span S))).Nonempty)
    (hfin : ((fun x ↦ eval x f) '' (basicSemialgebraicSet g ∩ zeroLocus ℝ (Ideal.span S))).Finite) :
    ∃ rStar : ℝ,
      IsLeast ((fun x ↦ eval x f) '' (basicSemialgebraicSet g ∩ zeroLocus ℝ (Ideal.span S)))
        rStar ∧ algDimSemiOpt f g S = (rStar : EReal) := by
  let T : Set ℝ :=
    (fun x ↦ eval x f) '' (basicSemialgebraicSet g ∩ zeroLocus ℝ (Ideal.span S))
  have hfs_ne : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.2 hne
  let rStar : ℝ := hfin.toFinset.min' hfs_ne
  have hleast : IsLeast T rStar := by
    have hl := Finset.isLeast_min' hfin.toFinset hfs_ne
    rwa [hfin.coe_toFinset] at hl
  refine ⟨rStar, hleast, ?_⟩
  rw [algDimSemiOpt_eq_sInf_of_finite f g S hfin]
  have himg : ((fun x ↦ ((eval x f : ℝ) : EReal)) ''
      (basicSemialgebraicSet g ∩ zeroLocus ℝ (Ideal.span S))) =
      (fun t : ℝ ↦ (t : EReal)) '' T := by
    ext y
    simp [T]
  rw [himg]
  refine le_antisymm (sInf_le ⟨rStar, hleast.1, rfl⟩) ?_
  refine le_sInf ?_
  rintro _ ⟨t, htT, rfl⟩
  exact EReal.coe_le_coe_iff.2 (hleast.2 htT)

/-- **Remark 15 (`\label{rem:not.real.radical}`, candidate filtering)**: given any superset
`V ⊆ ℝ` containing `Z(f(S(g) ∩ V(S)))`, filtering `t ∈ V` by nonemptiness of
`S(g) ∩ V(S ∪ {f - t})` recovers the exact image `f(S(g) ∩ V(S))`. -/
theorem filter_candidate_values_eq_image {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) (S : Set (MvPolynomial (Fin n) ℝ)) {V : Set ℝ}
    (hV : zariskiClosureReal
      ((fun x ↦ eval x f) '' (basicSemialgebraicSet g ∩ zeroLocus ℝ (Ideal.span S))) ⊆ V) :
    {t ∈ V | (basicSemialgebraicSet g ∩ zeroLocus ℝ (Ideal.span (S ∪ {f - C t}))).Nonempty} =
      (fun x ↦ eval x f) '' (basicSemialgebraicSet g ∩ zeroLocus ℝ (Ideal.span S)) := by
  have hmem_iff (t : ℝ) :
      (basicSemialgebraicSet g ∩ zeroLocus ℝ (Ideal.span (S ∪ {f - C t}))).Nonempty ↔
        t ∈ (fun x ↦ eval x f) '' (basicSemialgebraicSet g ∩ zeroLocus ℝ (Ideal.span S)) := by
    simp only [Set.Nonempty, mem_inter_iff, zeroLocus_span, mem_union, mem_singleton_iff,
      mem_image]
    constructor
    · rintro ⟨x, hgx, hxS⟩
      refine ⟨x, ⟨hgx, fun p hp ↦ hxS p (Or.inl hp)⟩, ?_⟩
      have hft := hxS (f - C t) (Or.inr rfl)
      simpa [aeval_def, sub_eq_zero] using hft
    · rintro ⟨x, ⟨hgx, hxS⟩, rfl⟩
      refine ⟨x, hgx, ?_⟩
      rintro p (hp | rfl)
      · exact hxS p hp
      · simp [aeval_def]
  ext t
  simp only [mem_ofPred_eq, hmem_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hV (subset_zariskiClosureReal _ h), h⟩⟩

/-- **Remark 15 (`\label{rem:not.real.radical}`, optimal value)**: when `f(S(g) ∩ V(S))` is
finite and `Z(f(S(g) ∩ V(S))) ⊆ V`, taking the `EReal` infimum of the filtered candidate values
recovers `algDimSemiOpt f g S`. -/
theorem sInf_filter_candidate_values_eq {n m : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ) (S : Set (MvPolynomial (Fin n) ℝ)) {V : Set ℝ}
    (hV : zariskiClosureReal
      ((fun x ↦ eval x f) '' (basicSemialgebraicSet g ∩ zeroLocus ℝ (Ideal.span S))) ⊆ V)
    (hfin :
      ((fun x ↦ eval x f) '' (basicSemialgebraicSet g ∩ zeroLocus ℝ (Ideal.span S))).Finite) :
    sInf ((fun t : ℝ ↦ (t : EReal)) ''
      {t ∈ V | (basicSemialgebraicSet g ∩ zeroLocus ℝ (Ideal.span (S ∪ {f - C t}))).Nonempty}) =
      algDimSemiOpt f g S := by
  rw [filter_candidate_values_eq_image f g S hV, algDimSemiOpt_eq_sInf_of_finite f g S hfin]
  congr 1
  ext y
  simp

/-- **Remark 15 (`\label{rem:not.real.radical}`, minimizer recovery)**: any point
`a ∈ S(g) ∩ V(S ∪ {f - rStar})` at the minimum value `rStar` is a global minimizer of `f` on
`S(g) ∩ V(S)`. -/
theorem minimizer_of_mem_filter_candidate_values {n m : ℕ} {f : MvPolynomial (Fin n) ℝ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {S : Set (MvPolynomial (Fin n) ℝ)} {rStar : ℝ}
    {a : Fin n → ℝ}
    (ha : a ∈ basicSemialgebraicSet g ∩ zeroLocus ℝ (Ideal.span (S ∪ {f - C rStar})))
    (hleast :
      IsLeast ((fun x ↦ eval x f) '' (basicSemialgebraicSet g ∩ zeroLocus ℝ (Ideal.span S)))
        rStar) :
    a ∈ basicSemialgebraicSet g ∩ zeroLocus ℝ (Ideal.span S) ∧
      ∀ x ∈ basicSemialgebraicSet g ∩ zeroLocus ℝ (Ideal.span S), eval a f ≤ eval x f := by
  rcases ha with ⟨hga, hSa⟩
  rw [zeroLocus_span] at hSa
  have haS : a ∈ basicSemialgebraicSet g ∩ zeroLocus ℝ (Ideal.span S) := by
    refine ⟨hga, ?_⟩
    rw [zeroLocus_span]
    exact fun p hp ↦ hSa p (Or.inl hp)
  have hfa : eval a f = rStar := by
    have h0 := hSa (f - C rStar) (Or.inr rfl)
    simpa [aeval_def, sub_eq_zero] using h0
  exact ⟨haS, fun x hx ↦ hfa ▸ hleast.2 ⟨x, hx, rfl⟩⟩

end Papers.arxiv_2206_02643
