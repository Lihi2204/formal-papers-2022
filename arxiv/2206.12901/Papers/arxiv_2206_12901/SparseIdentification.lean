module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pongpisit Thanasutives, Takashi Morita,
   Masayuki Numao, Ken-ichi Fukui, "Noise-aware Physics-informed Machine Learning for Robust PDE
   Discovery", arXiv:2206.12901v5, https://arxiv.org/abs/2206.12901, DOI:
   https://doi.org/10.1088/2632-2153/acb1f0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MatrixNormDuality
public import PaperLib.Statistics.Bayesian.RidgePrecision
public import PaperLib.Statistics.HighDimensional.ScadPenalty
public import Mathlib.Algebra.MvPolynomial.Supported
public import Papers.arxiv_2206_12901.CanonicalPDEs
public import Papers.arxiv_2206_12901.SolverPreselector

/-!
# Sparse Identification of PDEs (nPIML Step 2: Library, Normalization, and STRidge)

Formalization of the first half of Step (2) (initial PDE identification via STRidge) of the
noise-aware Physics-Informed Machine Learning (nPIML) framework (`arXiv:2206.12901`,
`method.tex` lines 67–80 and 99–102; `result.tex` line 79; `tables/lambdas_ks.tex` line 28):
1. Lex-indexed unbiased degree-`≤ 2` `MvPolynomial` libraries (`interPoly2Monomials`,
   `fullPoly2Monomials`, `evalPolyLibrary`) with degree, zero-constant, variable-support,
   injectivity, and `C = 3` Burgers / `C = 4` NLS evaluation identities.
2. Metadata grid spacing (`minDistinctGap` vs. literal index-inequality `minIndexGap`, proving
   collapse to `0` on 2D rectangular grids with `Nt ≥ 2`) and canonical column normalization via
   `Matrix.colL2Norm`, `Matrix.colL2Normalize`, `Matrix.colL1Norm`, and `colL1Normalize`.
3. STRidge objective, penalty scale $\lambda_0 = \mu \lambda_{STR} \varepsilon$, and global ridge
   optimality and uniqueness via `ProbabilityTheory.ridgePrecision` / `ridgeMean` / `ridgeRss`.
4. Formalization Note #1 (`eq:apply_stridge` lines 76–80): counterexamples for literal 0-based
   and 1-based shifted positional index sets and the repaired active support compression.
-/

public section

namespace Papers.arxiv_2206_12901

open scoped Matrix

/-! ### 1. Polynomial Feature Library $P_2$ (`MvPolynomial`-backed) -/

section PolynomialLibrary

/-- Ordered list of pairs `(i, j)` in `Fin C × Fin C` satisfying `i.1 + off ≤ j.1`. -/
@[expose] def orderedPairList (off C : ℕ) : List (Fin C × Fin C) :=
  (List.finRange C).flatMap fun i ↦
    (List.finRange (C - off - i.1)).map fun d ↦ (i, ⟨i.1 + off + d.1, by omega⟩)

/-- `orderedPairList off C` has no duplicate entries. -/
lemma orderedPairList_nodup (off C : ℕ) : (orderedPairList off C).Nodup := by
  rw [orderedPairList, List.nodup_flatMap]; refine ⟨fun i _ ↦ ?_, ?_⟩
  · refine (List.nodup_finRange _).map fun d₁ d₂ h ↦ Fin.ext ?_
    have h2 := congrArg (fun x : Fin C × Fin C ↦ x.2.1) h; dsimp at h2; omega
  · refine (List.nodup_finRange C).pairwise_of_forall_ne fun i₁ _ i₂ _ hne p hp₁ hp₂ ↦ ?_
    simp only [List.mem_map, List.mem_finRange, true_and] at hp₁ hp₂
    rcases hp₁ with ⟨d₁, rfl⟩; rcases hp₂ with ⟨d₂, hd₂⟩; exact hne (congrArg Prod.fst hd₂).symm

/-- Every pair satisfying `p.1.1 + off ≤ p.2.1` belongs to `orderedPairList off C`. -/
lemma mem_orderedPairList {off C : ℕ} {p : Fin C × Fin C} (hp : p.1.1 + off ≤ p.2.1) :
    p ∈ orderedPairList off C := by
  rw [orderedPairList, List.mem_flatMap]
  refine ⟨p.1, List.mem_finRange _, List.mem_map.mpr
    ⟨⟨p.2.1 - p.1.1 - off, by have := p.2.2; omega⟩, List.mem_finRange _, ?_⟩⟩
  exact Prod.ext rfl (Fin.ext (by dsimp; omega))

/-- Every entry `p` of `orderedPairList off C` satisfies `p.1.1 + off ≤ p.2.1`. -/
lemma orderedPairList_prop {off C : ℕ} {p : Fin C × Fin C}
    (hp : p ∈ orderedPairList off C) : p.1.1 + off ≤ p.2.1 := by
  rw [orderedPairList, List.mem_flatMap] at hp
  rcases hp with ⟨i, _, hmap⟩; rcases List.mem_map.mp hmap with ⟨d, _, rfl⟩; dsimp; omega

private lemma range_map_full_sum (C : ℕ) :
    ((List.range C).map fun i ↦ C - i).sum = C * (C + 1) / 2 := by
  rw [show C * (C + 1) / 2 = (C + 1).choose 2 by rw [Nat.choose_two_right]; simp [mul_comm]]
  induction C with
  | zero => simp
  | succ C ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, tsub_zero]
    have hmap' : ((List.range C).map ((fun i ↦ C + 1 - i) ∘ Nat.succ)) =
        (List.range C).map fun i ↦ C - i := List.map_congr_left fun i _ ↦ by dsimp; omega
    rw [hmap', ih, Nat.choose_succ_succ (C + 1) 1, Nat.choose_one_right, add_comm]

/-- Exact length `C * (C - 1) / 2` for `orderedPairList 1 C`. -/
lemma orderedPairList_one_length (C : ℕ) : (orderedPairList 1 C).length = C * (C - 1) / 2 := by
  rw [orderedPairList, List.length_flatMap]; simp only [List.length_map, List.length_finRange]
  have hmap : ((List.finRange C).map fun i : Fin C ↦ C - 1 - i.1) =
      (List.range C).map fun i ↦ C - 1 - i := List.ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [hmap]; rcases C with _ | C
  · simp
  · rw [List.range_succ, List.map_append, List.sum_append]
    simpa [Nat.succ_sub_one, mul_comm] using range_map_full_sum C

/-- Exact length `C * (C + 1) / 2` for `orderedPairList 0 C`. -/
lemma orderedPairList_zero_length (C : ℕ) : (orderedPairList 0 C).length = C * (C + 1) / 2 := by
  rw [orderedPairList, List.length_flatMap]
  simp only [List.length_map, List.length_finRange, Nat.sub_zero]
  have hmap : ((List.finRange C).map fun i : Fin C ↦ C - i.1) =
      (List.range C).map fun i ↦ C - i := List.ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [hmap, range_map_full_sum]

/-- Lexicographical equivalence indexing strictly increasing pairs `p.1 < p.2`. -/
noncomputable def interPairEquiv (C : ℕ) :
    Fin (C * (C - 1) / 2) ≃ { p : Fin C × Fin C // p.1 < p.2 } :=
  Equiv.ofBijective
    (fun k ↦ ⟨(orderedPairList 1 C)[k.1]'(by rw [orderedPairList_one_length]; exact k.2),
      Fin.lt_def.mpr (by
        have := orderedPairList_prop
          (List.getElem_mem (by rw [orderedPairList_one_length]; exact k.2)); omega)⟩)
    ⟨fun _ _ h ↦ Fin.ext ((List.Nodup.getElem_inj_iff (orderedPairList_nodup 1 C)).mp
        (congrArg Subtype.val h)),
     fun p ↦ by
       obtain ⟨i, hi, hp⟩ := List.mem_iff_getElem.mp
         (mem_orderedPairList (off := 1) (Nat.succ_le_of_lt p.2))
       exact ⟨⟨i, by rwa [← orderedPairList_one_length]⟩, Subtype.ext hp⟩⟩
lemma interPairEquiv_def (C : ℕ) (k : Fin (C * (C - 1) / 2)) :
    (interPairEquiv C k).1 =
      (orderedPairList 1 C)[k.1]'(by rw [orderedPairList_one_length]; exact k.2) := by rfl

/-- Lexicographical equivalence indexing nondecreasing pairs `p.1 ≤ p.2`. -/
noncomputable def fullPairEquiv (C : ℕ) :
    Fin (C * (C + 1) / 2) ≃ { p : Fin C × Fin C // p.1 ≤ p.2 } :=
  Equiv.ofBijective
    (fun k ↦ ⟨(orderedPairList 0 C)[k.1]'(by rw [orderedPairList_zero_length]; exact k.2),
      Fin.le_def.mpr (by
        have := orderedPairList_prop
          (List.getElem_mem (by rw [orderedPairList_zero_length]; exact k.2)); omega)⟩)
    ⟨fun _ _ h ↦ Fin.ext ((List.Nodup.getElem_inj_iff (orderedPairList_nodup 0 C)).mp
        (congrArg Subtype.val h)),
     fun p ↦ by
       obtain ⟨i, hi, hp⟩ := List.mem_iff_getElem.mp
         (mem_orderedPairList (off := 0) (by simpa using Fin.le_def.mp p.2))
       exact ⟨⟨i, by rwa [← orderedPairList_zero_length]⟩, Subtype.ext hp⟩⟩
lemma fullPairEquiv_def (C : ℕ) (k : Fin (C * (C + 1) / 2)) :
    (fullPairEquiv C k).1 =
      (orderedPairList 0 C)[k.1]'(by rw [orderedPairList_zero_length]; exact k.2) := by rfl

/-- Canonical equivalence indexing the interaction-only degree-`≤ 2` polynomial library. -/
noncomputable def interPoly2Index (C : ℕ) :
    Fin (C + C * (C - 1) / 2) ≃ Fin C ⊕ { p : Fin C × Fin C // p.1 < p.2 } :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl (Fin C)) (interPairEquiv C))
lemma interPoly2Index_def (C : ℕ) :
    interPoly2Index C =
      finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl (Fin C)) (interPairEquiv C)) := by rfl
@[simp, grind =] lemma interPoly2Index_castAdd (C : ℕ) (j : Fin C) :
    interPoly2Index C (Fin.castAdd (C * (C - 1) / 2) j) = Sum.inl j := by simp [interPoly2Index_def]
@[simp, grind =] lemma interPoly2Index_natAdd (C : ℕ) (m : Fin (C * (C - 1) / 2)) :
    interPoly2Index C (Fin.natAdd C m) = Sum.inr (interPairEquiv C m) := by
  simp [interPoly2Index_def]

/-- Monomial associated to an interaction-only degree-`≤ 2` index. -/
noncomputable def interPoly2Monomial {C : ℕ} (R : Type*) [CommSemiring R] :
    Fin C ⊕ { p : Fin C × Fin C // p.1 < p.2 } → MvPolynomial (Fin C) R
  | Sum.inl j => MvPolynomial.X j
  | Sum.inr p => MvPolynomial.X p.1.1 * MvPolynomial.X p.1.2
lemma interPoly2Monomial_def {C : ℕ} (R : Type*) [CommSemiring R]
    (idx : Fin C ⊕ { p : Fin C × Fin C // p.1 < p.2 }) : interPoly2Monomial R idx = match idx with
      | Sum.inl j => MvPolynomial.X j | Sum.inr p => MvPolynomial.X p.1.1 * MvPolynomial.X p.1.2 :=
  by cases idx <;> rfl
@[simp, grind =] lemma interPoly2Monomial_inl {C : ℕ} (R : Type*) [CommSemiring R] (j : Fin C) :
    interPoly2Monomial R (Sum.inl j) = MvPolynomial.X j := by rfl
@[simp, grind =] lemma interPoly2Monomial_inr {C : ℕ} (R : Type*) [CommSemiring R]
    (p : { p : Fin C × Fin C // p.1 < p.2 }) :
    interPoly2Monomial R (Sum.inr p) = MvPolynomial.X p.1.1 * MvPolynomial.X p.1.2 := by rfl

/-- Ordered family of unbiased interaction-only degree-`≤ 2` features (`P_2`, `method.tex`
lines 68–70). -/
noncomputable def interPoly2Monomials (C : ℕ) (R : Type*) [CommSemiring R] :
    Fin (C + C * (C - 1) / 2) → MvPolynomial (Fin C) R :=
  fun k ↦ interPoly2Monomial R (interPoly2Index C k)
lemma interPoly2Monomials_def (C : ℕ) (R : Type*) [CommSemiring R]
    (k : Fin (C + C * (C - 1) / 2)) :
    interPoly2Monomials C R k = interPoly2Monomial R (interPoly2Index C k) := by rfl
@[simp, grind =] lemma interPoly2Monomials_castAdd (C : ℕ) (R : Type*) [CommSemiring R]
    (j : Fin C) :
    interPoly2Monomials C R (Fin.castAdd (C * (C - 1) / 2) j) = MvPolynomial.X j := by
  simp [interPoly2Monomials_def]
@[simp, grind =] lemma interPoly2Monomials_natAdd (C : ℕ) (R : Type*) [CommSemiring R]
    (m : Fin (C * (C - 1) / 2)) :
    interPoly2Monomials C R (Fin.natAdd C m) =
      MvPolynomial.X (interPairEquiv C m).1.1 * MvPolynomial.X (interPairEquiv C m).1.2 := by
  simp [interPoly2Monomials_def]

/-- Canonical equivalence indexing the full degree-`≤ 2` polynomial library (`result.tex`
line 79). -/
noncomputable def fullPoly2Index (C : ℕ) :
    Fin (C + C * (C + 1) / 2) ≃ Fin C ⊕ { p : Fin C × Fin C // p.1 ≤ p.2 } :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl (Fin C)) (fullPairEquiv C))
lemma fullPoly2Index_def (C : ℕ) :
    fullPoly2Index C =
      finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl (Fin C)) (fullPairEquiv C)) := by rfl
@[simp, grind =] lemma fullPoly2Index_castAdd (C : ℕ) (j : Fin C) :
    fullPoly2Index C (Fin.castAdd (C * (C + 1) / 2) j) = Sum.inl j := by simp [fullPoly2Index_def]
@[simp, grind =] lemma fullPoly2Index_natAdd (C : ℕ) (m : Fin (C * (C + 1) / 2)) :
    fullPoly2Index C (Fin.natAdd C m) = Sum.inr (fullPairEquiv C m) := by simp [fullPoly2Index_def]

/-- Monomial associated to a full degree-`≤ 2` index. -/
noncomputable def fullPoly2Monomial {C : ℕ} (R : Type*) [CommSemiring R] :
    Fin C ⊕ { p : Fin C × Fin C // p.1 ≤ p.2 } → MvPolynomial (Fin C) R
  | Sum.inl j => MvPolynomial.X j
  | Sum.inr p => MvPolynomial.X p.1.1 * MvPolynomial.X p.1.2
lemma fullPoly2Monomial_def {C : ℕ} (R : Type*) [CommSemiring R]
    (idx : Fin C ⊕ { p : Fin C × Fin C // p.1 ≤ p.2 }) : fullPoly2Monomial R idx = match idx with
      | Sum.inl j => MvPolynomial.X j | Sum.inr p => MvPolynomial.X p.1.1 * MvPolynomial.X p.1.2 :=
  by cases idx <;> rfl
@[simp, grind =] lemma fullPoly2Monomial_inl {C : ℕ} (R : Type*) [CommSemiring R] (j : Fin C) :
    fullPoly2Monomial R (Sum.inl j) = MvPolynomial.X j := by rfl
@[simp, grind =] lemma fullPoly2Monomial_inr {C : ℕ} (R : Type*) [CommSemiring R]
    (p : { p : Fin C × Fin C // p.1 ≤ p.2 }) :
    fullPoly2Monomial R (Sum.inr p) = MvPolynomial.X p.1.1 * MvPolynomial.X p.1.2 := by rfl

/-- Ordered family of all unbiased degree-`≤ 2` polynomial features (`result.tex` line 79). -/
noncomputable def fullPoly2Monomials (C : ℕ) (R : Type*) [CommSemiring R] :
    Fin (C + C * (C + 1) / 2) → MvPolynomial (Fin C) R :=
  fun k ↦ fullPoly2Monomial R (fullPoly2Index C k)
lemma fullPoly2Monomials_def (C : ℕ) (R : Type*) [CommSemiring R]
    (k : Fin (C + C * (C + 1) / 2)) :
    fullPoly2Monomials C R k = fullPoly2Monomial R (fullPoly2Index C k) := by rfl
@[simp, grind =] lemma fullPoly2Monomials_castAdd (C : ℕ) (R : Type*) [CommSemiring R]
    (j : Fin C) :
    fullPoly2Monomials C R (Fin.castAdd (C * (C + 1) / 2) j) = MvPolynomial.X j := by
  simp [fullPoly2Monomials_def]
@[simp, grind =] lemma fullPoly2Monomials_natAdd (C : ℕ) (R : Type*) [CommSemiring R]
    (m : Fin (C * (C + 1) / 2)) :
    fullPoly2Monomials C R (Fin.natAdd C m) =
      MvPolynomial.X (fullPairEquiv C m).1.1 * MvPolynomial.X (fullPairEquiv C m).1.2 := by
  simp [fullPoly2Monomials_def]

/-- Active variables of a quadratic monomial `X i * X j` over a nontrivial commutative semiring. -/
theorem vars_X_mul_X {σ R : Type*} [CommSemiring R] [Nontrivial R] [DecidableEq σ]
    (i j : σ) : (MvPolynomial.X i * MvPolynomial.X j : MvPolynomial σ R).vars = {i, j} := by
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
    MvPolynomial.vars_monomial one_ne_zero]
  ext x; simp only [Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply,
    Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
  by_cases hxi : i = x <;> by_cases hxj : j = x <;> simp [hxi, hxj, eq_comm]

private lemma X_mul_X_inj {σ R : Type*} [LinearOrder σ] [CommSemiring R] [Nontrivial R]
    {i₁ j₁ i₂ j₂ : σ} (h₁ : i₁ ≤ j₁) (h₂ : i₂ ≤ j₂)
    (heq : (MvPolynomial.X i₁ * MvPolynomial.X j₁ : MvPolynomial σ R) =
      MvPolynomial.X i₂ * MvPolynomial.X j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  simp_rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one] at heq
  rw [MvPolynomial.monomial_left_inj one_ne_zero] at heq
  have hi : i₁ = i₂ := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hv := congrArg (fun f : σ →₀ ℕ ↦ f i₁) heq
      simp [hlt.ne, (lt_of_lt_of_le hlt h₂).ne] at hv
    · have hv := congrArg (fun f : σ →₀ ℕ ↦ f i₂) heq
      simp [hgt.ne', (lt_of_lt_of_le hgt h₁).ne'] at hv; omega
  subst hi; exact ⟨rfl, Finsupp.single_left_injective one_ne_zero (add_left_cancel heq)⟩

private noncomputable def rawPoly2 {C : ℕ} (R : Type*) [CommSemiring R] :
    Fin C ⊕ Fin C × Fin C → MvPolynomial (Fin C) R
  | Sum.inl j => MvPolynomial.X j
  | Sum.inr p => MvPolynomial.X p.1 * MvPolynomial.X p.2

private lemma rawPoly2_totalDegree_le {C : ℕ} (R : Type*) [CommSemiring R]
    (x : Fin C ⊕ Fin C × Fin C) : (rawPoly2 R x).totalDegree ≤ 2 := by
  have h1 : ∀ k : Fin C, (MvPolynomial.X k : MvPolynomial (Fin C) R).totalDegree ≤ 1 := fun k ↦ by
    rw [MvPolynomial.X]; exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
  cases x with
  | inl j => exact (h1 j).trans (by decide)
  | inr p => exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (h1 p.1) (h1 p.2))

private lemma rawPoly2_coeff_zero {C : ℕ} (R : Type*) [CommSemiring R]
    (x : Fin C ⊕ Fin C × Fin C) : (rawPoly2 R x).coeff 0 = 0 := by
  cases x with
  | inl j => simp [rawPoly2, MvPolynomial.coeff_X]
  | inr p =>
    classical
    rw [rawPoly2, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial, ite_eq_right_iff]
    intro h0; have hval := congrArg (fun f : Fin C →₀ ℕ ↦ f p.1) h0; simp at hval

private lemma rawPoly2_vars {C : ℕ} (R : Type*) [CommSemiring R] [Nontrivial R]
    (x : Fin C ⊕ Fin C × Fin C) :
    (rawPoly2 R x).vars = match x with | Sum.inl j => {j} | Sum.inr p => {p.1, p.2} := by
  cases x with
  | inl j => simp [rawPoly2]
  | inr p => simpa [rawPoly2] using vars_X_mul_X p.1 p.2

private lemma rawPoly2_inj {C : ℕ} (R : Type*) [CommSemiring R] [Nontrivial R]
    {x₁ x₂ : Fin C ⊕ Fin C × Fin C}
    (hx₁ : ∀ p, x₁ = Sum.inr p → p.1 ≤ p.2) (hx₂ : ∀ p, x₂ = Sum.inr p → p.1 ≤ p.2)
    (heq : rawPoly2 R x₁ = rawPoly2 R x₂) : x₁ = x₂ := by
  have hne : ∀ k i j : Fin C,
      (MvPolynomial.X k : MvPolynomial (Fin C) R) ≠ MvPolynomial.X i * MvPolynomial.X j := by
    intro k i j h; have hdeg := congrArg MvPolynomial.totalDegree h
    rw [MvPolynomial.totalDegree_X, MvPolynomial.X, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.totalDegree_monomial _ one_ne_zero,
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl] at hdeg; omega
  rcases x₁ with j₁ | p₁ <;> rcases x₂ with j₂ | p₂
  · exact congrArg Sum.inl (by simpa [rawPoly2] using heq)
  · exact absurd heq (hne j₁ p₂.1 p₂.2)
  · exact absurd heq.symm (hne j₂ p₁.1 p₁.2)
  · obtain ⟨h1, h2⟩ := X_mul_X_inj (hx₁ p₁ rfl) (hx₂ p₂ rfl) heq
    exact congrArg Sum.inr (Prod.ext h1 h2)

/-- Every interaction-only degree-`≤ 2` monomial has total degree at most `2`. -/
theorem interPoly2Monomials_totalDegree_le (C : ℕ) (R : Type*) [CommSemiring R]
    (k : Fin (C + C * (C - 1) / 2)) : (interPoly2Monomials C R k).totalDegree ≤ 2 := by
  rw [interPoly2Monomials_def]
  cases interPoly2Index C k with
  | inl j => exact rawPoly2_totalDegree_le R (Sum.inl j)
  | inr p => exact rawPoly2_totalDegree_le R (Sum.inr p.1)

/-- Every full degree-`≤ 2` monomial has total degree at most `2`. -/
theorem fullPoly2Monomials_totalDegree_le (C : ℕ) (R : Type*) [CommSemiring R]
    (k : Fin (C + C * (C + 1) / 2)) : (fullPoly2Monomials C R k).totalDegree ≤ 2 := by
  rw [fullPoly2Monomials_def]
  cases fullPoly2Index C k with
  | inl j => exact rawPoly2_totalDegree_le R (Sum.inl j)
  | inr p => exact rawPoly2_totalDegree_le R (Sum.inr p.1)

/-- Every entry of `interPoly2Monomials C R` has zero constant coefficient (`coeff 0 = 0`). -/
theorem interPoly2Monomials_coeff_zero (C : ℕ) (R : Type*) [CommSemiring R]
    (k : Fin (C + C * (C - 1) / 2)) : (interPoly2Monomials C R k).coeff 0 = 0 := by
  rw [interPoly2Monomials_def]
  cases interPoly2Index C k with
  | inl j => exact rawPoly2_coeff_zero R (Sum.inl j)
  | inr p => exact rawPoly2_coeff_zero R (Sum.inr p.1)

/-- Every entry of `fullPoly2Monomials C R` has zero constant coefficient (`coeff 0 = 0`). -/
theorem fullPoly2Monomials_coeff_zero (C : ℕ) (R : Type*) [CommSemiring R]
    (k : Fin (C + C * (C + 1) / 2)) : (fullPoly2Monomials C R k).coeff 0 = 0 := by
  rw [fullPoly2Monomials_def]
  cases fullPoly2Index C k with
  | inl j => exact rawPoly2_coeff_zero R (Sum.inl j)
  | inr p => exact rawPoly2_coeff_zero R (Sum.inr p.1)

/-- Active variables of `interPoly2Monomial`. -/
theorem interPoly2Monomial_vars {C : ℕ} (R : Type*) [CommSemiring R] [Nontrivial R]
    (idx : Fin C ⊕ { p : Fin C × Fin C // p.1 < p.2 }) :
    (interPoly2Monomial R idx).vars =
      match idx with | Sum.inl j => {j} | Sum.inr p => {p.1.1, p.1.2} := by
  cases idx with | inl j => simp | inr p => exact rawPoly2_vars R (Sum.inr p.1)

/-- Active variables of `fullPoly2Monomial`. -/
theorem fullPoly2Monomial_vars {C : ℕ} (R : Type*) [CommSemiring R] [Nontrivial R]
    (idx : Fin C ⊕ { p : Fin C × Fin C // p.1 ≤ p.2 }) :
    (fullPoly2Monomial R idx).vars =
      match idx with | Sum.inl j => {j} | Sum.inr p => {p.1.1, p.1.2} := by
  cases idx with | inl j => simp | inr p => exact rawPoly2_vars R (Sum.inr p.1)

/-- Support membership characterization via `MvPolynomial.supported` for `interPoly2Monomials`. -/
theorem interPoly2Monomials_mem_supported_iff {C : ℕ} (R : Type*) [CommSemiring R] [Nontrivial R]
    (s : Set (Fin C)) (k : Fin (C + C * (C - 1) / 2)) :
    interPoly2Monomials C R k ∈ MvPolynomial.supported R s ↔
      match interPoly2Index C k with
      | Sum.inl j => j ∈ s | Sum.inr p => p.1.1 ∈ s ∧ p.1.2 ∈ s := by
  rw [interPoly2Monomials_def, MvPolynomial.mem_supported, interPoly2Monomial_vars]
  cases interPoly2Index C k <;> simp [Set.insert_subset_iff]

/-- Support membership characterization via `MvPolynomial.supported` for `fullPoly2Monomials`. -/
theorem fullPoly2Monomials_mem_supported_iff {C : ℕ} (R : Type*) [CommSemiring R] [Nontrivial R]
    (s : Set (Fin C)) (k : Fin (C + C * (C + 1) / 2)) :
    fullPoly2Monomials C R k ∈ MvPolynomial.supported R s ↔
      match fullPoly2Index C k with
      | Sum.inl j => j ∈ s | Sum.inr p => p.1.1 ∈ s ∧ p.1.2 ∈ s := by
  rw [fullPoly2Monomials_def, MvPolynomial.mem_supported, fullPoly2Monomial_vars]
  cases fullPoly2Index C k <;> simp [Set.insert_subset_iff]

private lemma sum_rawPoly2_inj {C K : ℕ} (R : Type*) [CommSemiring R] [Nontrivial R]
    {P : Fin C × Fin C → Prop} (hP : ∀ p, P p → p.1 ≤ p.2)
    (e : Fin K ≃ Fin C ⊕ Subtype P) (f : Fin K → MvPolynomial (Fin C) R)
    (hf : ∀ k, f k = rawPoly2 R ((e k).map id Subtype.val)) : Function.Injective f := by
  intro k₁ k₂ heq; apply e.injective
  have hx : ∀ k p, (e k).map id Subtype.val = Sum.inr p → p.1 ≤ p.2 := fun k p hp ↦ by
    cases hk : e k with
    | inl j => simp [hk] at hp
    | inr q => simp only [hk, Sum.map_inr, Sum.inr.injEq] at hp; cases hp; exact hP q.1 q.2
  exact Function.Injective.sumMap Function.injective_id Subtype.coe_injective
    (rawPoly2_inj R (hx k₁) (hx k₂) (by rw [← hf k₁, ← hf k₂, heq]))

/-- Distinctness of all interaction-only monomials in `interPoly2Monomials C R`. -/
theorem interPoly2Monomials_injective (C : ℕ) (R : Type*) [CommSemiring R] [Nontrivial R] :
    Function.Injective (interPoly2Monomials C R) :=
  sum_rawPoly2_inj R (fun _ hp ↦ hp.le) (interPoly2Index C) (interPoly2Monomials C R) fun k ↦ by
    rw [interPoly2Monomials_def]; cases interPoly2Index C k <;> rfl

/-- Distinctness of all monomials in `fullPoly2Monomials C R`. -/
theorem fullPoly2Monomials_injective (C : ℕ) (R : Type*) [CommSemiring R] [Nontrivial R] :
    Function.Injective (fullPoly2Monomials C R) :=
  sum_rawPoly2_inj R (fun _ hp ↦ hp) (fullPoly2Index C) (fullPoly2Monomials C R) fun k ↦ by
    rw [fullPoly2Monomials_def]; cases fullPoly2Index C k <;> rfl

/-- Design matrix evaluating `P : Fin K → MvPolynomial (Fin C) R` on rows of `Phi`. -/
noncomputable def evalPolyLibrary {N C K : ℕ} {R : Type*} [CommSemiring R]
    (P : Fin K → MvPolynomial (Fin C) R) (Phi : Matrix (Fin N) (Fin C) R) :
    Matrix (Fin N) (Fin K) R := Matrix.of fun i k ↦ MvPolynomial.eval (Phi i) (P k)
lemma evalPolyLibrary_def {N C K : ℕ} {R : Type*} [CommSemiring R]
    (P : Fin K → MvPolynomial (Fin C) R) (Phi : Matrix (Fin N) (Fin C) R) :
    evalPolyLibrary P Phi = Matrix.of fun i k ↦ MvPolynomial.eval (Phi i) (P k) := by rfl
@[simp, grind =] lemma evalPolyLibrary_apply {N C K : ℕ} {R : Type*} [CommSemiring R]
    (P : Fin K → MvPolynomial (Fin C) R) (Phi : Matrix (Fin N) (Fin C) R) (i : Fin N)
    (k : Fin K) : evalPolyLibrary P Phi i k = MvPolynomial.eval (Phi i) (P k) := by rfl

/-- Exact `C = 3` expansion of `interPoly2Monomials`: `[u, u_x, u_{xx}, u u_x, u u_{xx},
u_x u_{xx}]` (`method.tex` line 70). -/
theorem interPoly2Monomials_three_eq (R : Type*) [CommSemiring R] :
    interPoly2Monomials 3 R =
      ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2,
        MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 0 * MvPolynomial.X 2,
        MvPolynomial.X 1 * MvPolynomial.X 2] := by
  have h : ∀ (m : Fin 3) (a b : Fin 3), (interPairEquiv 3 m).1 = (a, b) →
      interPoly2Monomials 3 R (Fin.natAdd 3 m) = MvPolynomial.X a * MvPolynomial.X b :=
    fun m a b hm ↦ by rw [interPoly2Monomials_natAdd, hm]
  funext k; fin_cases k
  · exact interPoly2Monomials_castAdd 3 R 0
  · exact interPoly2Monomials_castAdd 3 R 1
  · exact interPoly2Monomials_castAdd 3 R 2
  · exact h 0 0 1 rfl
  · exact h 1 0 2 rfl
  · exact h 2 1 2 rfl

/-- Row-wise evaluation of `interPoly2Monomials 3 R` on `Phi : Matrix (Fin N) (Fin 3) R`. -/
theorem evalPolyLibrary_interPoly2Monomials_three {N : ℕ} {R : Type*} [CommSemiring R]
    (Phi : Matrix (Fin N) (Fin 3) R) (i : Fin N) :
    evalPolyLibrary (interPoly2Monomials 3 R) Phi i =
      ![Phi i 0, Phi i 1, Phi i 2,
        Phi i 0 * Phi i 1, Phi i 0 * Phi i 2, Phi i 1 * Phi i 2] := by
  funext k; rw [evalPolyLibrary_apply, interPoly2Monomials_three_eq]
  fin_cases k <;> simp [MvPolynomial.eval_mul]

/-- In `fullPoly2Monomials 4 ℂ` for `[u, ‖u‖², u_x, u_{xx}]`, indices `3, 4, 5` evaluate to
`u_{xx}`, `u^2`, and `u ‖u‖²` (`result.tex` line 79). -/
theorem evalPolyLibrary_fullPoly2Monomials_four_complex {N : ℕ}
    (Phi : Matrix (Fin N) (Fin 4) ℂ) (i : Fin N) :
    evalPolyLibrary (fullPoly2Monomials 4 ℂ) Phi i 3 = Phi i 3 ∧
    evalPolyLibrary (fullPoly2Monomials 4 ℂ) Phi i 4 = Phi i 0 * Phi i 0 ∧
    evalPolyLibrary (fullPoly2Monomials 4 ℂ) Phi i 5 = Phi i 0 * Phi i 1 := by
  have hp0 : (fullPairEquiv 4 0).1 = (0, 0) := rfl
  have hp1 : (fullPairEquiv 4 1).1 = (0, 1) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [evalPolyLibrary_apply, show (3 : Fin 14) = Fin.castAdd 10 3 from rfl,
      fullPoly2Monomials_castAdd, MvPolynomial.eval_X]
  · rw [evalPolyLibrary_apply, show (4 : Fin 14) = Fin.natAdd 4 (0 : Fin 10) from rfl,
      fullPoly2Monomials_natAdd, hp0, MvPolynomial.eval_mul, MvPolynomial.eval_X]
  · rw [evalPolyLibrary_apply, show (5 : Fin 14) = Fin.natAdd 4 (1 : Fin 10) from rfl,
      fullPoly2Monomials_natAdd, hp1, MvPolynomial.eval_mul, MvPolynomial.eval_X,
      MvPolynomial.eval_X]

end PolynomialLibrary

/-! ### 2. Metadata Grid Spacing and Canonical Column Normalization -/

section GridAndNormalization

/-- Guarded minimum distinct gap $\min_{x_i \neq x_j} |x_i - x_j|$ (`method.tex` line 72). -/
noncomputable def minDistinctGap {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ := by
  classical
  let S : Finset ℝ :=
    ((Finset.univ : Finset (ι × ι)).filter fun p ↦ x p.1 ≠ x p.2).image fun p ↦ |x p.1 - x p.2|
  exact if h : S.Nonempty then S.min' h else 0
lemma minDistinctGap_def {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    minDistinctGap x =
      let S : Finset ℝ :=
        ((Finset.univ : Finset (ι × ι)).filter fun p ↦ x p.1 ≠ x p.2).image
          fun p ↦ |x p.1 - x p.2|
      if h : S.Nonempty then S.min' h else 0 := by classical rfl

/-- `minDistinctGap x` is always nonnegative. -/
theorem minDistinctGap_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ minDistinctGap x := by
  classical rw [minDistinctGap_def]; dsimp only; split_ifs with h
  · rw [Finset.le_min'_iff]; intro y hy; rcases Finset.mem_image.mp hy with ⟨p, _, rfl⟩
    exact abs_nonneg _
  · exact le_rfl

/-- Degeneracy guard: if all entries of `x` are equal, `minDistinctGap x = 0`. -/
theorem minDistinctGap_eq_zero_of_forall_eq {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hx : ∀ i j : ι, x i = x j) : minDistinctGap x = 0 := by
  classical rw [minDistinctGap_def]; dsimp only; split_ifs with h
  · obtain ⟨y, hy⟩ := h; rcases Finset.mem_image.mp hy with ⟨p, hp, _⟩
    exact absurd (hx p.1 p.2) (Finset.mem_filter.mp hp).2
  · rfl

private lemma gapSet_nonempty {ι : Type*} [Fintype ι] {x : ι → ℝ} {i₀ j₀ : ι}
    (hne : x i₀ ≠ x j₀) :
    |x i₀ - x j₀| ∈ ((Finset.univ : Finset (ι × ι)).filter fun p ↦ x p.1 ≠ x p.2).image
      fun p ↦ |x p.1 - x p.2| := by
  classical
  exact Finset.mem_image.mpr
    ⟨(i₀, j₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩

/-- Whenever `x` takes at least two distinct values, `0 < minDistinctGap x`. -/
theorem minDistinctGap_pos {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : ∃ i j : ι, x i ≠ x j) :
    0 < minDistinctGap x := by
  classical obtain ⟨i₀, j₀, hne⟩ := hx; have hmem := gapSet_nonempty hne
  rw [minDistinctGap_def]; dsimp only; split_ifs
  · rw [Finset.lt_min'_iff]; intro y hy; rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
    exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hp).2)
  · rename_i h; exact absurd ⟨|x i₀ - x j₀|, hmem⟩ h

/-- Upper bound: `minDistinctGap x ≤ |x i - x j|` for any pair with `x i ≠ x j`. -/
theorem minDistinctGap_le {ι : Type*} [Fintype ι] (x : ι → ℝ) {i j : ι} (hij : x i ≠ x j) :
    minDistinctGap x ≤ |x i - x j| := by
  classical have hmem := gapSet_nonempty hij
  rw [minDistinctGap_def]; dsimp only; split_ifs
  · exact Finset.min'_le _ _ hmem
  · rename_i h; exact absurd ⟨|x i - x j|, hmem⟩ h

/-- Lower bound: if `x` is nonconstant and `d ≤ |x i - x j|` whenever `x i ≠ x j`, then
`d ≤ minDistinctGap x`. -/
theorem le_minDistinctGap {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : ∃ i j : ι, x i ≠ x j)
    {d : ℝ} (hd : ∀ i j : ι, x i ≠ x j → d ≤ |x i - x j|) : d ≤ minDistinctGap x := by
  classical obtain ⟨i₀, j₀, hne⟩ := hx; have hmem := gapSet_nonempty hne
  rw [minDistinctGap_def]; dsimp only; split_ifs
  · rw [Finset.le_min'_iff]; intro y hy; rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
    exact hd p.1 p.2 (Finset.mem_filter.mp hp).2
  · rename_i h; exact absurd ⟨|x i₀ - x j₀|, hmem⟩ h

private lemma abs_nat_sub_mul_ge {a b : ℕ} {h : ℝ} (hh : 0 < h) (hab : a ≠ b) :
    h ≤ |(a : ℝ) * h - (b : ℝ) * h| := by
  rw [← sub_mul, abs_mul, abs_of_pos hh]
  have hge : (1 : ℝ) ≤ |(a : ℝ) - b| := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · rw [abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr hlt)), neg_sub]
      have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hlt
      linarith
    · rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hgt))]
      have : (b : ℝ) + 1 ≤ a := by exact_mod_cast hgt
      linarith
  nlinarith

/-- On a 1D equispaced grid `i ↦ a + i * h` (`2 ≤ N`, `0 < h`), `minDistinctGap` equals `h`. -/
theorem minDistinctGap_equispaced {N : ℕ} (hN : 2 ≤ N) (a : ℝ) {h : ℝ} (hh : 0 < h) :
    minDistinctGap (fun i : Fin N ↦ a + (i : ℝ) * h) = h := by
  let x : Fin N → ℝ := fun i ↦ a + (i : ℝ) * h
  let i0 : Fin N := ⟨0, by omega⟩; let i1 : Fin N := ⟨1, by omega⟩
  have h01 : x i0 ≠ x i1 := by dsimp [x, i0, i1]; simp [hh.ne']
  refine le_antisymm ((minDistinctGap_le x h01).trans_eq (by simp [x, i0, i1, abs_of_pos hh]))
    (le_minDistinctGap ⟨i0, i1, h01⟩ fun i j hij ↦ ?_)
  rw [show x i - x j = (i : ℝ) * h - (j : ℝ) * h by dsimp [x]; ring]
  exact abs_nat_sub_mul_ge hh fun heq ↦ hij (by simp [x, heq])

/-- On a 2D rectangular grid `Fin Nx × Fin Nt` (`2 ≤ Nx`, `1 ≤ Nt`, `0 < h`), `minDistinctGap`
equals `h` despite coordinate repetitions along `t` (`method.tex` line 72). -/
theorem minDistinctGap_rectGrid {Nx Nt : ℕ} (hNx : 2 ≤ Nx) (hNt : 1 ≤ Nt) (a : ℝ) {h : ℝ}
    (hh : 0 < h) : minDistinctGap (fun p : Fin Nx × Fin Nt ↦ a + (p.1 : ℝ) * h) = h := by
  let x : Fin Nx × Fin Nt → ℝ := fun p ↦ a + (p.1 : ℝ) * h
  let p0 : Fin Nx × Fin Nt := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let p1 : Fin Nx × Fin Nt := (⟨1, by omega⟩, ⟨0, by omega⟩)
  have h01 : x p0 ≠ x p1 := by dsimp [x, p0, p1]; simp [hh.ne']
  refine le_antisymm ((minDistinctGap_le x h01).trans_eq (by simp [x, p0, p1, abs_of_pos hh]))
    (le_minDistinctGap ⟨p0, p1, h01⟩ fun p q hpq ↦ ?_)
  rw [show x p - x q = (p.1 : ℝ) * h - (q.1 : ℝ) * h by dsimp [x]; ring]
  exact abs_nat_sub_mul_ge hh fun heq ↦ hpq (by simp [x, heq])

/-- Literal index-inequality grid spacing $\min_{i \neq j} |x_i - x_j|$ (`method.tex` line 72),
defaulting to `0` when the index set has at most one element. -/
noncomputable def minIndexGap {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ := by
  classical
  let S : Finset ℝ :=
    ((Finset.univ : Finset (ι × ι)).filter fun p ↦ p.1 ≠ p.2).image fun p ↦ |x p.1 - x p.2|
  exact if h : S.Nonempty then S.min' h else 0
lemma minIndexGap_def {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    minIndexGap x =
      let S : Finset ℝ :=
        ((Finset.univ : Finset (ι × ι)).filter fun p ↦ p.1 ≠ p.2).image fun p ↦ |x p.1 - x p.2|
      if h : S.Nonempty then S.min' h else 0 := by
  unfold minIndexGap; dsimp only; convert rfl

/-- `minIndexGap x` is always nonnegative. -/
theorem minIndexGap_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ minIndexGap x := by
  classical rw [minIndexGap_def]; dsimp only; split_ifs with h
  · rw [Finset.le_min'_iff]; intro y hy; rcases Finset.mem_image.mp hy with ⟨p, _, rfl⟩
    exact abs_nonneg _
  · exact le_rfl

/-- Upper bound: `minIndexGap x ≤ |x i - x j|` for every pair of distinct indices `i ≠ j`. -/
theorem minIndexGap_le {ι : Type*} [Fintype ι] (x : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    minIndexGap x ≤ |x i - x j| := by
  classical
  have hmem : |x i - x j| ∈ ((Finset.univ : Finset (ι × ι)).filter fun p ↦ p.1 ≠ p.2).image
      fun p ↦ |x p.1 - x p.2| :=
    Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩
  rw [minIndexGap_def]; dsimp only; split_ifs
  · exact Finset.min'_le _ _ hmem
  · rename_i h; exact absurd ⟨|x i - x j|, hmem⟩ h

/-- On any 2D rectangular grid `Fin Nx × Fin Nt` (`1 ≤ Nx`, `2 ≤ Nt`), literal `minIndexGap`
collapses to `0` due to repeated spatial coordinates across time slices (`method.tex` line 72),
showing why `minDistinctGap` is needed. -/
theorem minIndexGap_rectGrid_eq_zero {Nx Nt : ℕ} (hNx : 1 ≤ Nx) (hNt : 2 ≤ Nt) (a h : ℝ) :
    minIndexGap (fun p : Fin Nx × Fin Nt ↦ a + (p.1 : ℝ) * h) = 0 := by
  let x : Fin Nx × Fin Nt → ℝ := fun p ↦ a + (p.1 : ℝ) * h
  let p0 : Fin Nx × Fin Nt := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let p1 : Fin Nx × Fin Nt := (⟨0, by omega⟩, ⟨1, by omega⟩)
  have hne : p0 ≠ p1 := fun heq ↦
    Nat.zero_ne_one (congrArg (fun p : Fin Nx × Fin Nt ↦ p.2.1) heq)
  exact le_antisymm (by simpa [x, p0, p1] using minIndexGap_le x hne) (minIndexGap_nonneg x)

/-- Column $L_2$-norm via canonical `Matrix.colL2Norm` (`method.tex` line 80). -/
noncomputable abbrev colL2Norm {m κ : Type*} [Fintype m] (Φ : Matrix m κ ℝ) (k : κ) : ℝ :=
  Matrix.colL2Norm Φ k
/-- Column $L_2$-normalization via canonical `Matrix.colL2Normalize` (`method.tex` line 80). -/
noncomputable abbrev colL2Normalize {m κ : Type*} [Fintype m] (Φ : Matrix m κ ℝ) :
    Matrix m κ ℝ := Matrix.colL2Normalize Φ
/-- Column $L_1$-norm via canonical `Matrix.colL1Norm` (`tables/lambdas_ks.tex` line 28). -/
noncomputable abbrev colL1Norm {m κ : Type*} [Fintype m] (Φ : Matrix m κ ℝ) (k : κ) : ℝ :=
  Matrix.colL1Norm Φ k

/-- Squared column $L_2$-norm as column dot product. -/
theorem sq_colL2Norm_eq_dotProduct {m κ : Type*} [Fintype m] (Φ : Matrix m κ ℝ) (k : κ) :
    Matrix.colL2Norm Φ k ^ 2 = (fun i ↦ Φ i k) ⬝ᵥ (fun i ↦ Φ i k) := by
  rw [Matrix.colL2Norm_sq, dotProduct]; exact Finset.sum_congr rfl fun i _ ↦ sq (Φ i k)

/-- Squared column $L_2$-norm as the $(k, k)$-diagonal entry of the Gram matrix `Φᵀ * Φ`. -/
theorem sq_colL2Norm_eq_transpose_mul {m κ : Type*} [Fintype m] (Φ : Matrix m κ ℝ) (k : κ) :
    Matrix.colL2Norm Φ k ^ 2 = (Φᵀ * Φ) k k := by
  rw [Matrix.colL2Norm_sq, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_apply, sq]

/-- Bridge between canonical `Matrix.colL2Norm` and `Matrix.groupScadNorm` at `Pi.single k 1`. -/
theorem colL2Norm_eq_groupScadNorm {m κ : Type*} [Fintype m] [Fintype κ] [DecidableEq κ]
    (Φ : Matrix m κ ℝ) (k : κ) :
    Matrix.colL2Norm Φ k = Matrix.groupScadNorm Φ (Pi.single k 1) := by
  rw [Matrix.colL2Norm_eq_sqrt_sum, Matrix.groupScadNorm_def]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Matrix.mulVec, dotProduct_single, mul_one]

/-- Zero-column guard: `Matrix.colL2Norm Φ k = 0` iff the $k$-th column vanishes identically. -/
theorem colL2Norm_eq_zero_iff {m κ : Type*} [Fintype m] (Φ : Matrix m κ ℝ) (k : κ) :
    Matrix.colL2Norm Φ k = 0 ↔ ∀ i : m, Φ i k = 0 := by
  rw [Matrix.colL2Norm_eq_sqrt_sum, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]; simp

/-- Zero-column vector guard: `Matrix.colL2Norm Φ k = 0` implies `Φ.col k = 0`. -/
theorem col_eq_zero_of_colL2Norm_eq_zero {m κ : Type*} [Fintype m] {Φ : Matrix m κ ℝ} {k : κ}
    (hk : Matrix.colL2Norm Φ k = 0) : Φ.col k = 0 := by
  ext i; exact (colL2Norm_eq_zero_iff Φ k).mp hk i

/-- Positivity characterization: `0 < Matrix.colL2Norm Φ k` iff column `k` has a nonzero entry. -/
theorem colL2Norm_pos_iff {m κ : Type*} [Fintype m] (Φ : Matrix m κ ℝ) (k : κ) :
    0 < Matrix.colL2Norm Φ k ↔ ∃ i : m, Φ i k ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (Matrix.colL2Norm_nonneg Φ k), ne_comm,
    ne_eq, colL2Norm_eq_zero_iff]; push Not; rfl

/-- Zero-column normalization guard: when `Matrix.colL2Norm Φ k = 0`, column `k` normalizes
to `0`. -/
theorem colL2Normalize_eq_zero_of_colL2Norm_eq_zero {m κ : Type*} [Fintype m]
    {Φ : Matrix m κ ℝ} {k : κ} (hk : Matrix.colL2Norm Φ k = 0) (i : m) :
    Matrix.colL2Normalize Φ i k = 0 := by rw [Matrix.colL2Normalize_apply, hk, div_zero]

/-- Unit-norm theorem: every nonzero column of `Matrix.colL2Normalize Φ` has unit squared
$L_2$-norm. -/
theorem sum_sq_colL2Normalize_eq_one {m κ : Type*} [Fintype m] {Φ : Matrix m κ ℝ} {k : κ}
    (hk : 0 < Matrix.colL2Norm Φ k) : ∑ i : m, Matrix.colL2Normalize Φ i k ^ 2 = 1 := by
  have hsq : ∑ i : m, (Φ i k / Matrix.colL2Norm Φ k) ^ 2 =
      (∑ i : m, Φ i k ^ 2) / Matrix.colL2Norm Φ k ^ 2 := by simp_rw [div_pow, ← Finset.sum_div]
  rw [Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.colL2Normalize_apply], hsq,
    ← Matrix.colL2Norm_sq, div_self (sq_pos_of_pos hk).ne']

/-- Every column with `0 < Matrix.colL2Norm Φ k` has unit `Matrix.colL2Norm` after
`Matrix.colL2Normalize`. -/
theorem colL2Norm_colL2Normalize_eq_one_of_pos {m κ : Type*} [Fintype m] {Φ : Matrix m κ ℝ} {k : κ}
    (hk : 0 < Matrix.colL2Norm Φ k) : Matrix.colL2Norm (Matrix.colL2Normalize Φ) k = 1 :=
  Matrix.colL2Norm_colL2Normalize_eq_one fun hcol ↦
    hk.ne' ((colL2Norm_eq_zero_iff Φ k).mpr fun i ↦ congrFun hcol i)

/-- Explicit absolute-value sum formula for `Matrix.colL1Norm` on real matrices. -/
theorem colL1Norm_eq_sum_abs {m κ : Type*} [Fintype m] (Φ : Matrix m κ ℝ) (k : κ) :
    Matrix.colL1Norm Φ k = ∑ i : m, |Φ i k| := by
  rw [Matrix.colL1Norm_def]; simp_rw [Real.norm_eq_abs]

/-- Zero-column guard: `Matrix.colL1Norm Φ k = 0` iff the $k$-th column vanishes identically. -/
theorem colL1Norm_eq_zero_iff {m κ : Type*} [Fintype m] (Φ : Matrix m κ ℝ) (k : κ) :
    Matrix.colL1Norm Φ k = 0 ↔ ∀ i : m, Φ i k = 0 := by
  rw [colL1Norm_eq_sum_abs, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]; simp

/-- Positivity characterization: `0 < Matrix.colL1Norm Φ k` iff column `k` has a nonzero entry. -/
theorem colL1Norm_pos_iff {m κ : Type*} [Fintype m] (Φ : Matrix m κ ℝ) (k : κ) :
    0 < Matrix.colL1Norm Φ k ↔ ∃ i : m, Φ i k ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (Matrix.colL1Norm_nonneg Φ k), ne_comm,
    ne_eq, colL1Norm_eq_zero_iff]; push Not; rfl

/-- Column $L_1$-normalized matrix $\Phi_{i, k} / \|\Phi_{\cdot, k}\|_1$ (`tables/lambdas_ks.tex`
line 28), built on canonical `Matrix.colL1Norm`. Zero columns normalize to `0`. -/
noncomputable def colL1Normalize {m κ : Type*} [Fintype m] (Φ : Matrix m κ ℝ) : Matrix m κ ℝ :=
  Matrix.of fun i k ↦ Φ i k / Matrix.colL1Norm Φ k
lemma colL1Normalize_def {m κ : Type*} [Fintype m] (Φ : Matrix m κ ℝ) :
    colL1Normalize Φ = Matrix.of fun i k ↦ Φ i k / Matrix.colL1Norm Φ k := by rfl
@[simp, grind =] lemma colL1Normalize_apply {m κ : Type*} [Fintype m] (Φ : Matrix m κ ℝ) (i : m)
    (k : κ) : colL1Normalize Φ i k = Φ i k / Matrix.colL1Norm Φ k := by rfl

/-- Zero-column normalization guard: when `Matrix.colL1Norm Φ k = 0`, column `k` normalizes
to `0`. -/
theorem colL1Normalize_eq_zero_of_colL1Norm_eq_zero {m κ : Type*} [Fintype m]
    {Φ : Matrix m κ ℝ} {k : κ} (hk : Matrix.colL1Norm Φ k = 0) (i : m) :
    colL1Normalize Φ i k = 0 := by rw [colL1Normalize_apply, hk, div_zero]

/-- Unit-norm theorem: every nonzero column of `colL1Normalize Φ` has `Matrix.colL1Norm` `1`. -/
theorem colL1Norm_colL1Normalize_eq_one {m κ : Type*} [Fintype m] {Φ : Matrix m κ ℝ} {k : κ}
    (hk : 0 < Matrix.colL1Norm Φ k) : Matrix.colL1Norm (colL1Normalize Φ) k = 1 := by
  rw [colL1Norm_eq_sum_abs]
  simp_rw [colL1Normalize_apply, abs_div, abs_of_pos hk, ← Finset.sum_div, ← colL1Norm_eq_sum_abs]
  exact div_self hk.ne'

end GridAndNormalization

/-! ### 3. STRidge Objective, $\lambda_0 = \mu \lambda_{STR} \varepsilon$, and Ridge Optimality -/

section STRidgeAndRidge

/-- STRidge $L_0$-penalty scale $\lambda_0 = \mu \lambda_{STR} \varepsilon$
(`method.tex` `eq:apply_stridge`, line 76). -/
def stridgePenaltyScale (μ lamSTR condSig : ℝ) : ℝ := μ * lamSTR * condSig
lemma stridgePenaltyScale_def (μ lamSTR condSig : ℝ) :
    stridgePenaltyScale μ lamSTR condSig = μ * lamSTR * condSig := by rfl
/-- `stridgePenaltyScale` is nonnegative when all three factors are nonnegative. -/
theorem stridgePenaltyScale_nonneg {μ lamSTR condSig : ℝ} (hμ : 0 ≤ μ) (hlam : 0 ≤ lamSTR)
    (hσ : 0 ≤ condSig) : 0 ≤ stridgePenaltyScale μ lamSTR condSig := by
  rw [stridgePenaltyScale_def]; exact mul_nonneg (mul_nonneg hμ hlam) hσ
/-- `stridgePenaltyScale` is strictly positive when `μ > 0`, `λ_STR > 0`, and `ε > 0`. -/
theorem stridgePenaltyScale_pos {μ lamSTR condSig : ℝ} (hμ : 0 < μ) (hlam : 0 < lamSTR)
    (hσ : 0 < condSig) : 0 < stridgePenaltyScale μ lamSTR condSig := by
  rw [stridgePenaltyScale_def]; exact mul_pos (mul_pos hμ hlam) hσ
@[simp, grind =] lemma stridgePenaltyScale_zero_lamSTR (μ condSig : ℝ) :
    stridgePenaltyScale μ 0 condSig = 0 := by rw [stridgePenaltyScale_def, mul_zero, zero_mul]

/-- STRidge sparse regression objective (`eq:apply_stridge`, line 75):
$\|u_t - \Phi \xi\|_2 + \lambda_0 \|\xi\|_0$. -/
noncomputable def stridgeObjective {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ) (u_t : Fin N → ℝ)
    (lam0 : ℝ) (ξ : Fin M → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin N, (u_t i - (Φ *ᵥ ξ) i) ^ 2) + lam0 * (l0Norm ξ : ℝ)
lemma stridgeObjective_def {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ) (u_t : Fin N → ℝ)
    (lam0 : ℝ) (ξ : Fin M → ℝ) :
    stridgeObjective Φ u_t lam0 ξ =
      Real.sqrt (∑ i : Fin N, (u_t i - (Φ *ᵥ ξ) i) ^ 2) + lam0 * (l0Norm ξ : ℝ) := by rfl
/-- `stridgeObjective` is nonnegative whenever `0 ≤ lam0`. -/
theorem stridgeObjective_nonneg {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ) (u_t : Fin N → ℝ)
    {lam0 : ℝ} (hlam : 0 ≤ lam0) (ξ : Fin M → ℝ) : 0 ≤ stridgeObjective Φ u_t lam0 ξ := by
  rw [stridgeObjective_def]
  exact add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hlam (Nat.cast_nonneg _))
@[simp, grind =] lemma stridgeObjective_zero_lam0 {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ)
    (u_t : Fin N → ℝ) (ξ : Fin M → ℝ) :
    stridgeObjective Φ u_t 0 ξ = Real.sqrt (∑ i : Fin N, (u_t i - (Φ *ᵥ ξ) i) ^ 2) := by
  rw [stridgeObjective_def, zero_mul, add_zero]

/-- Relaxed $\lambda_{STR}$-regularized ridge objective (`method.tex` line 80):
$\|u_t - \Phi \xi\|_2^2 + \lambda_{STR} \|\xi\|_2^2$. -/
def stridgeRidgeObjective {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ) (u_t : Fin N → ℝ)
    (lamSTR : ℝ) (ξ : Fin M → ℝ) : ℝ :=
  (u_t - Φ *ᵥ ξ) ⬝ᵥ (u_t - Φ *ᵥ ξ) + lamSTR * (ξ ⬝ᵥ ξ)
lemma stridgeRidgeObjective_def {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ) (u_t : Fin N → ℝ)
    (lamSTR : ℝ) (ξ : Fin M → ℝ) :
    stridgeRidgeObjective Φ u_t lamSTR ξ =
      (u_t - Φ *ᵥ ξ) ⬝ᵥ (u_t - Φ *ᵥ ξ) + lamSTR * (ξ ⬝ᵥ ξ) := by rfl
/-- `stridgeRidgeObjective` is nonnegative whenever `0 ≤ lamSTR`. -/
theorem stridgeRidgeObjective_nonneg {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ) (u_t : Fin N → ℝ)
    {lamSTR : ℝ} (hlam : 0 ≤ lamSTR) (ξ : Fin M → ℝ) :
    0 ≤ stridgeRidgeObjective Φ u_t lamSTR ξ := by
  rw [stridgeRidgeObjective_def]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    (mul_nonneg hlam (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))

/-- Exact completion-of-squares identity connecting `stridgeRidgeObjective` to
`ProbabilityTheory.ridgePrecision`, `ProbabilityTheory.ridgeMean`, and `ridgeRss`. -/
theorem stridgeRidgeObjective_eq_ridge_completion {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ)
    (u_t : Fin N → ℝ) {lamSTR : ℝ} (hlam : 0 < lamSTR) (ξ : Fin M → ℝ) :
    stridgeRidgeObjective Φ u_t lamSTR ξ =
      (ξ - ProbabilityTheory.ridgeMean Φ (fun _ ↦ lamSTR) u_t) ⬝ᵥ
          (ProbabilityTheory.ridgePrecision Φ (fun _ ↦ lamSTR) *ᵥ
            (ξ - ProbabilityTheory.ridgeMean Φ (fun _ ↦ lamSTR) u_t)) +
        ProbabilityTheory.ridgeRss Φ (fun _ ↦ lamSTR) u_t := by
  have hdiag : lamSTR * (ξ ⬝ᵥ ξ) = ξ ⬝ᵥ (Matrix.diagonal (fun _ : Fin M ↦ lamSTR) *ᵥ ξ) := by
    rw [dotProduct, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mulVec_diagonal]; ring
  rw [stridgeRidgeObjective_def, hdiag]
  exact ProbabilityTheory.ridge_completion_of_square Φ (fun _ ↦ hlam) u_t ξ

/-- Unconditional global optimality and uniqueness for the relaxed STRidge ridge subproblem:
when `0 < lamSTR`, `ξ` minimizes `stridgeRidgeObjective` on `Set.univ` iff
`ξ = ProbabilityTheory.ridgeMean Φ (fun _ ↦ lamSTR) u_t`. -/
theorem isMinOn_stridgeRidgeObjective_iff {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ)
    (u_t : Fin N → ℝ) {lamSTR : ℝ} (hlam : 0 < lamSTR) (ξ : Fin M → ℝ) :
    IsMinOn (stridgeRidgeObjective Φ u_t lamSTR) Set.univ ξ ↔
      ξ = ProbabilityTheory.ridgeMean Φ (fun _ ↦ lamSTR) u_t := by
  let μ := ProbabilityTheory.ridgeMean Φ (fun _ ↦ lamSTR) u_t
  let A := ProbabilityTheory.ridgePrecision Φ (fun _ ↦ lamSTR)
  have hA : A.PosDef := ProbabilityTheory.posDef_ridgePrecision Φ (fun _ ↦ hlam)
  have hmin : stridgeRidgeObjective Φ u_t lamSTR μ =
      ProbabilityTheory.ridgeRss Φ (fun _ ↦ lamSTR) u_t := by
    rw [stridgeRidgeObjective_eq_ridge_completion Φ u_t hlam μ, sub_self, Matrix.mulVec_zero,
      dotProduct_zero, zero_add]
  refine ⟨fun hm ↦ by_contra fun hne ↦ ?_, ?_⟩
  · have hle : stridgeRidgeObjective Φ u_t lamSTR ξ ≤ stridgeRidgeObjective Φ u_t lamSTR μ :=
      hm (Set.mem_univ μ)
    rw [stridgeRidgeObjective_eq_ridge_completion Φ u_t hlam ξ, hmin] at hle
    have hpos : 0 < (ξ - μ) ⬝ᵥ (A *ᵥ (ξ - μ)) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    linarith
  · rintro rfl ξ' _; change stridgeRidgeObjective Φ u_t lamSTR μ ≤ _
    rw [hmin, stridgeRidgeObjective_eq_ridge_completion Φ u_t hlam ξ']
    have hnn : 0 ≤ (ξ' - μ) ⬝ᵥ (A *ᵥ (ξ' - μ)) := by
      simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg (ξ' - μ)
    linarith

/-- Strict global optimality gap: any `ξ ≠ ridgeMean` has strictly larger ridge objective. -/
theorem stridgeRidgeObjective_ridgeMean_lt {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℝ)
    (u_t : Fin N → ℝ) {lamSTR : ℝ} (hlam : 0 < lamSTR) {ξ : Fin M → ℝ}
    (hne : ξ ≠ ProbabilityTheory.ridgeMean Φ (fun _ ↦ lamSTR) u_t) :
    stridgeRidgeObjective Φ u_t lamSTR (ProbabilityTheory.ridgeMean Φ (fun _ ↦ lamSTR) u_t) <
      stridgeRidgeObjective Φ u_t lamSTR ξ := by
  let μ := ProbabilityTheory.ridgeMean Φ (fun _ ↦ lamSTR) u_t
  have hmin := (isMinOn_stridgeRidgeObjective_iff Φ u_t hlam μ).mpr rfl
  refine lt_of_le_of_ne (hmin (Set.mem_univ ξ)) fun heq ↦ hne ?_
  exact (isMinOn_stridgeRidgeObjective_iff Φ u_t hlam ξ).mp fun ξ' _ ↦
    heq ▸ hmin (Set.mem_univ ξ')

/-- Sharpness of `0 < lamSTR`: at `lamSTR = 0` on `Φ = !![1, 1]` and `u_t = ![1]`, both `![1, 0]`
and `![0, 1]` minimize `stridgeRidgeObjective`. -/
theorem not_unique_minimizer_stridgeRidgeObjective_zero_lamSTR :
    let Φ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    let u_t : Fin 1 → ℝ := fun _ ↦ 1
    let ξ₁ : Fin 2 → ℝ := ![1, 0]; let ξ₂ : Fin 2 → ℝ := ![0, 1]
    IsMinOn (stridgeRidgeObjective Φ u_t 0) Set.univ ξ₁ ∧
      IsMinOn (stridgeRidgeObjective Φ u_t 0) Set.univ ξ₂ ∧ ξ₁ ≠ ξ₂ := by
  intro Φ u_t ξ₁ ξ₂
  have h0 : ∀ v : Fin 2 → ℝ, v 0 + v 1 = 1 → stridgeRidgeObjective Φ u_t 0 v = 0 := fun v hv ↦ by
    have hmv : Φ *ᵥ v = u_t := by
      ext i; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Φ, u_t] using hv
    rw [stridgeRidgeObjective_def, zero_mul, add_zero, hmv, sub_self, dotProduct_zero]
  refine ⟨fun ξ _ ↦ ?_, fun ξ _ ↦ ?_, fun h ↦ by simpa [ξ₁, ξ₂] using congrFun h 0⟩
  · change stridgeRidgeObjective Φ u_t 0 ξ₁ ≤ _
    rw [h0 ξ₁ (by simp [ξ₁])]; exact stridgeRidgeObjective_nonneg Φ u_t le_rfl ξ
  · change stridgeRidgeObjective Φ u_t 0 ξ₂ ≤ _
    rw [h0 ξ₂ (by simp [ξ₂])]; exact stridgeRidgeObjective_nonneg Φ u_t le_rfl ξ

end STRidgeAndRidge

/-! ### 4. Formalization Note #1 (`eq:apply_stridge` lines 76–80) and Repaired Active Support -/

section FormalizationNoteAndSupport

/-- Literal 0-based positional restriction of `eq:apply_stridge` (line 76):
`{ j : Fin K | j.1 < l0Norm ξ ∧ ξ j ≠ 0 }`. -/
noncomputable def naiveStridgeSupport {K : ℕ} (ξ : Fin K → ℝ) : Finset (Fin K) := by
  classical exact Finset.univ.filter fun j ↦ j.1 < l0Norm ξ ∧ ξ j ≠ 0
lemma naiveStridgeSupport_def {K : ℕ} (ξ : Fin K → ℝ)
    [DecidablePred (fun j : Fin K ↦ j.1 < l0Norm ξ ∧ ξ j ≠ 0)] :
    naiveStridgeSupport ξ = Finset.univ.filter fun j ↦ j.1 < l0Norm ξ ∧ ξ j ≠ 0 := by
  classical simp [naiveStridgeSupport]

/-- Literal 1-based shifted positional restriction of `eq:apply_stridge` (line 76):
`{ j : Fin K | ∃ i < l0Norm ξ, j.1 = i + 1 ∧ ξ j ≠ 0 }`. -/
noncomputable def naiveShiftedStridgeSupport {K : ℕ} (ξ : Fin K → ℝ) : Finset (Fin K) := by
  classical exact Finset.univ.filter fun j ↦ ∃ i < l0Norm ξ, j.1 = i + 1 ∧ ξ j ≠ 0
lemma naiveShiftedStridgeSupport_def {K : ℕ} (ξ : Fin K → ℝ)
    [DecidablePred (fun j : Fin K ↦ ∃ i < l0Norm ξ, j.1 = i + 1 ∧ ξ j ≠ 0)] :
    naiveShiftedStridgeSupport ξ =
      Finset.univ.filter fun j ↦ ∃ i < l0Norm ξ, j.1 = i + 1 ∧ ξ j ≠ 0 := by
  classical simp [naiveShiftedStridgeSupport]

/-- Formalization note counterexample #1 for the source indexing discrepancy in `eq:apply_stridge`
(line 76): on Burgers `ξ := ![0, 0, burgersNu, -1, 0, 0]` (`l0Norm ξ = 2`),
`naiveStridgeSupport ξ = ∅`, dropping both active terms `u_{xx}` (2) and `u u_x` (3). -/
theorem errata_naiveStridgeSupport_burgers_counterexample :
    let ξ : Fin 6 → ℝ := ![0, 0, burgersNu, -1, 0, 0]
    l0Norm ξ = 2 ∧ naiveStridgeSupport ξ = ∅ ∧ (naiveStridgeSupport ξ).card ≠ l0Norm ξ ∧
      (2 : Fin 6) ∉ naiveStridgeSupport ξ ∧ (3 : Fin 6) ∉ naiveStridgeSupport ξ := by
  intro ξ; have hnu : burgersNu ≠ 0 := burgersNu_pos.ne'
  have hl0 : l0Norm ξ = 2 := by
    classical rw [l0Norm_def, show (Finset.univ.filter fun j : Fin 6 ↦ ξ j ≠ 0) = {2, 3} by
      ext j; fin_cases j <;> simp [ξ, hnu]]; decide
  have hemp : naiveStridgeSupport ξ = ∅ := by
    classical rw [naiveStridgeSupport_def, Finset.eq_empty_iff_forall_notMem]
    intro j hj; rcases (Finset.mem_filter.mp hj).2 with ⟨hlt, hne⟩; rw [hl0] at hlt
    fin_cases j <;> simp [ξ] at hlt hne
  refine ⟨hl0, hemp, by simp [hemp, hl0], by simp [hemp], by simp [hemp]⟩

/-- Formalization note counterexample #2 for the source indexing discrepancy in `eq:apply_stridge`
(line 76): under 1-based shifted indexing `j.1 = i + 1`, on `ξ := ![1, 0]` (`l0Norm ξ = 1`),
`naiveShiftedStridgeSupport ξ = ∅`, dropping coordinate `0`. -/
theorem errata_naiveShiftedStridgeSupport_zero_counterexample :
    let ξ : Fin 2 → ℝ := ![1, 0]
    l0Norm ξ = 1 ∧ naiveShiftedStridgeSupport ξ = ∅ ∧
      (naiveShiftedStridgeSupport ξ).card ≠ l0Norm ξ ∧
      (0 : Fin 2) ∉ naiveShiftedStridgeSupport ξ := by
  intro ξ
  have hl0 : l0Norm ξ = 1 := by
    classical rw [l0Norm_def, show (Finset.univ.filter fun j : Fin 2 ↦ ξ j ≠ 0) = {0} by
      ext j; fin_cases j <;> simp [ξ]]; decide
  have hemp : naiveShiftedStridgeSupport ξ = ∅ := by
    classical rw [naiveShiftedStridgeSupport_def, Finset.eq_empty_iff_forall_notMem]
    intro j hj; rcases (Finset.mem_filter.mp hj).2 with ⟨i, hi, heq, hne⟩
    have hi0 : i = 0 := by omega
    subst hi0; fin_cases j <;> simp [ξ] at heq hne
  refine ⟨hl0, hemp, by simp [hemp, hl0], by simp [hemp]⟩

/-- Repaired active STRidge support (`eq:apply_stridge`): `{ j : Fin K | ξ j ≠ 0 }`. -/
noncomputable def stridgeSupport {K : ℕ} {α : Type*} [Zero α] (ξ : Fin K → α) : Finset (Fin K) := by
  classical exact Finset.univ.filter fun j ↦ ξ j ≠ 0
lemma stridgeSupport_def {K : ℕ} {α : Type*} [Zero α] (ξ : Fin K → α)
    [DecidablePred (fun j : Fin K ↦ ξ j ≠ 0)] :
    stridgeSupport ξ = Finset.univ.filter fun j ↦ ξ j ≠ 0 := by classical simp [stridgeSupport]
@[simp, grind =] lemma mem_stridgeSupport {K : ℕ} {α : Type*} [Zero α] (ξ : Fin K → α)
    (j : Fin K) : j ∈ stridgeSupport ξ ↔ ξ j ≠ 0 := by classical simp [stridgeSupport_def]

/-- Exact cardinality theorem for the repaired support: `(stridgeSupport ξ).card = l0Norm ξ`. -/
theorem stridgeSupport_card_eq_l0Norm {K : ℕ} {α : Type*} [Zero α] (ξ : Fin K → α) :
    (stridgeSupport ξ).card = l0Norm ξ := by classical rw [stridgeSupport_def, l0Norm_def]

/-- Canonical strictly increasing order embedding enumerating `stridgeSupport ξ`. -/
noncomputable def stridgeOrderEmb {K : ℕ} {α : Type*} [Zero α] (ξ : Fin K → α) :
    Fin (l0Norm ξ) ↪o Fin K := (stridgeSupport ξ).orderEmbOfFin (stridgeSupport_card_eq_l0Norm ξ)
lemma stridgeOrderEmb_def {K : ℕ} {α : Type*} [Zero α] (ξ : Fin K → α) :
    stridgeOrderEmb ξ = (stridgeSupport ξ).orderEmbOfFin (stridgeSupport_card_eq_l0Norm ξ) := by rfl
/-- `stridgeOrderEmb ξ` is strictly increasing. -/
theorem stridgeOrderEmb_strictMono {K : ℕ} {α : Type*} [Zero α] (ξ : Fin K → α) :
    StrictMono (stridgeOrderEmb ξ) := (stridgeOrderEmb ξ).strictMono
/-- Every index in the image of `stridgeOrderEmb ξ` lies in `stridgeSupport ξ`. -/
theorem stridgeOrderEmb_mem {K : ℕ} {α : Type*} [Zero α] (ξ : Fin K → α)
    (i : Fin (l0Norm ξ)) : stridgeOrderEmb ξ i ∈ stridgeSupport ξ := by
  rw [stridgeOrderEmb_def]
  exact Finset.orderEmbOfFin_mem (stridgeSupport ξ) (stridgeSupport_card_eq_l0Norm ξ) i
/-- Every index in the image of `stridgeOrderEmb ξ` has nonzero coefficient in `ξ`. -/
theorem stridgeOrderEmb_ne_zero {K : ℕ} {α : Type*} [Zero α] (ξ : Fin K → α)
    (i : Fin (l0Norm ξ)) : ξ (stridgeOrderEmb ξ i) ≠ 0 :=
  (mem_stridgeSupport ξ _).mp (stridgeOrderEmb_mem ξ i)
/-- The range of `stridgeOrderEmb ξ` equals `stridgeSupport ξ`. -/
theorem range_stridgeOrderEmb {K : ℕ} {α : Type*} [Zero α] (ξ : Fin K → α) :
    Set.range (stridgeOrderEmb ξ) = (stridgeSupport ξ : Set (Fin K)) := by
  rw [stridgeOrderEmb_def]
  exact Finset.range_orderEmbOfFin (stridgeSupport ξ) (stridgeSupport_card_eq_l0Norm ξ)

/-- Compact coefficient vector $\hat{\xi}$ (`eq:apply_stridge`, line 77) storing nonzero entries
of `ξ` in increasing support order. -/
noncomputable def compactCoeff {K : ℕ} {α : Type*} [Zero α] (ξ : Fin K → α)
    (i : Fin (l0Norm ξ)) : α := ξ (stridgeOrderEmb ξ i)
lemma compactCoeff_def {K : ℕ} {α : Type*} [Zero α] (ξ : Fin K → α) (i : Fin (l0Norm ξ)) :
    compactCoeff ξ i = ξ (stridgeOrderEmb ξ i) := by rfl
@[simp, grind =] lemma compactCoeff_apply {K : ℕ} {α : Type*} [Zero α] (ξ : Fin K → α)
    (i : Fin (l0Norm ξ)) : compactCoeff ξ i = ξ (stridgeOrderEmb ξ i) := by rfl
/-- Every entry of `compactCoeff ξ` is nonzero. -/
theorem compactCoeff_ne_zero {K : ℕ} {α : Type*} [Zero α] (ξ : Fin K → α)
    (i : Fin (l0Norm ξ)) : compactCoeff ξ i ≠ 0 := by
  rw [compactCoeff_apply]; exact stridgeOrderEmb_ne_zero ξ i

/-- Elementary column-selection matrix $\mathcal{E} \in R^{K \times \|\xi\|_0}$
(`eq:apply_stridge`, line 77). -/
noncomputable def selectionMatrix {K : ℕ} {R : Type*} [Semiring R] (ξ : Fin K → R) :
    Matrix (Fin K) (Fin (l0Norm ξ)) R :=
  Matrix.of fun j i ↦ if j = stridgeOrderEmb ξ i then 1 else 0
lemma selectionMatrix_def {K : ℕ} {R : Type*} [Semiring R] (ξ : Fin K → R) :
    selectionMatrix ξ = Matrix.of fun j i ↦ if j = stridgeOrderEmb ξ i then 1 else 0 := by rfl
@[simp, grind =] lemma selectionMatrix_apply {K : ℕ} {R : Type*} [Semiring R] (ξ : Fin K → R)
    (j : Fin K) (i : Fin (l0Norm ξ)) :
    selectionMatrix ξ j i = if j = stridgeOrderEmb ξ i then 1 else 0 := by rfl

/-- Exact reconstruction of `ξ` from `compactCoeff ξ`: $\mathcal{E} \hat{\xi} = \xi$. -/
theorem selectionMatrix_mulVec_compactCoeff {K : ℕ} {R : Type*} [Semiring R] (ξ : Fin K → R) :
    selectionMatrix ξ *ᵥ compactCoeff ξ = ξ := by
  classical ext j; rw [Matrix.mulVec, dotProduct]
  by_cases hj : ξ j = 0
  · rw [hj]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : j ≠ stridgeOrderEmb ξ i := fun h ↦ stridgeOrderEmb_ne_zero ξ i (h ▸ hj)
    simp [selectionMatrix_apply, hne]
  · have hmem : j ∈ (stridgeSupport ξ : Set (Fin K)) := (mem_stridgeSupport ξ j).mpr hj
    rw [← range_stridgeOrderEmb ξ] at hmem; rcases hmem with ⟨i₀, hi₀⟩
    refine (Finset.sum_eq_single i₀ (fun i _ hne ↦ ?_) (fun hnot ↦ ?_)).trans ?_
    · have hne' : j ≠ stridgeOrderEmb ξ i := fun h ↦
        hne ((stridgeOrderEmb ξ).injective (hi₀.trans h).symm)
      simp [selectionMatrix_apply, hne']
    · exact absurd (Finset.mem_univ i₀) hnot
    · simp [selectionMatrix_apply, hi₀]

/-- Effective candidate library matrix $\Phi_{\mathcal{E}} = P \mathcal{E}$
(`method.tex` lines 77–80). -/
noncomputable def effectiveCandidateMatrix {N K : ℕ} {R : Type*} [Semiring R]
    (P : Matrix (Fin N) (Fin K) R) (ξ : Fin K → R) : Matrix (Fin N) (Fin (l0Norm ξ)) R :=
  P * selectionMatrix ξ
lemma effectiveCandidateMatrix_def {N K : ℕ} {R : Type*} [Semiring R]
    (P : Matrix (Fin N) (Fin K) R) (ξ : Fin K → R) :
    effectiveCandidateMatrix P ξ = P * selectionMatrix ξ := by rfl
@[simp, grind =] lemma effectiveCandidateMatrix_apply {N K : ℕ} {R : Type*} [Semiring R]
    (P : Matrix (Fin N) (Fin K) R) (ξ : Fin K → R) (n : Fin N) (i : Fin (l0Norm ξ)) :
    effectiveCandidateMatrix P ξ n i = P n (stridgeOrderEmb ξ i) := by
  rw [effectiveCandidateMatrix_def, Matrix.mul_apply]
  refine (Finset.sum_eq_single (stridgeOrderEmb ξ i) (fun j _ hne ↦ ?_)
    (fun hnot ↦ absurd (Finset.mem_univ _) hnot)).trans ?_
  · simp [selectionMatrix_apply, hne]
  · simp [selectionMatrix_apply]

/-- Exact linear-prediction preservation under support compression:
$(P \mathcal{E}) \hat{\xi} = P \xi$. -/
theorem effectiveCandidateMatrix_mulVec_compactCoeff {N K : ℕ} {R : Type*} [Semiring R]
    (P : Matrix (Fin N) (Fin K) R) (ξ : Fin K → R) :
    effectiveCandidateMatrix P ξ *ᵥ compactCoeff ξ = P *ᵥ ξ := by
  rw [effectiveCandidateMatrix_def, ← Matrix.mulVec_mulVec, selectionMatrix_mulVec_compactCoeff]

/-- Exact Burgers specialization (`method.tex` line 101): on `ξ := ![0, 0, burgersNu, -1, 0, 0]`
and `P := evalPolyLibrary (interPoly2Monomials 3 ℝ) Phi`, `stridgeSupport ξ = {2, 3}`,
`effectiveCandidateMatrix P ξ` selects `[u_{xx}, u u_x]`, and
`(effectiveCandidateMatrix P ξ *ᵥ compactCoeff ξ) i = burgersNu * Phi i 2 - Phi i 0 * Phi i 1`. -/
theorem burgersEffectiveCandidateMatrix_eq {N : ℕ} (Phi : Matrix (Fin N) (Fin 3) ℝ) :
    let ξ : Fin 6 → ℝ := ![0, 0, burgersNu, -1, 0, 0]
    let P : Matrix (Fin N) (Fin 6) ℝ := evalPolyLibrary (interPoly2Monomials 3 ℝ) Phi
    ∃ (hl0 : l0Norm ξ = 2), stridgeSupport ξ = {2, 3} ∧
      stridgeOrderEmb ξ (Fin.cast hl0.symm 0) = 2 ∧
      stridgeOrderEmb ξ (Fin.cast hl0.symm 1) = 3 ∧
      (∀ i : Fin N,
        effectiveCandidateMatrix P ξ i (Fin.cast hl0.symm 0) = Phi i 2 ∧
        effectiveCandidateMatrix P ξ i (Fin.cast hl0.symm 1) = Phi i 0 * Phi i 1 ∧
        (effectiveCandidateMatrix P ξ *ᵥ compactCoeff ξ) i =
          burgersNu * Phi i 2 - Phi i 0 * Phi i 1) := by
  intro ξ P; have hnu : burgersNu ≠ 0 := burgersNu_pos.ne'
  have hsup : stridgeSupport ξ = {2, 3} := by ext j; fin_cases j <;> simp [ξ, hnu]
  have hl0 : l0Norm ξ = 2 := by rw [← stridgeSupport_card_eq_l0Norm, hsup]; decide
  let f : Fin 2 → Fin 6 := ![2, 3]
  have hf_mem : ∀ k : Fin 2, f k ∈ stridgeSupport ξ := fun k ↦ by fin_cases k <;> simp [f, hsup]
  have hf_mono : StrictMono f := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢
  have h2 : ∀ x, f (Fin.cast hl0 x) = stridgeOrderEmb ξ x :=
    congrFun (Finset.orderEmbOfFin_unique (stridgeSupport_card_eq_l0Norm ξ)
      (fun k ↦ hf_mem (Fin.cast hl0 k)) (hf_mono.comp (Fin.cast_strictMono hl0)))
  have he0 : stridgeOrderEmb ξ (Fin.cast hl0.symm 0) = 2 := by
    simpa [f] using (h2 (Fin.cast hl0.symm 0)).symm
  have he1 : stridgeOrderEmb ξ (Fin.cast hl0.symm 1) = 3 := by
    simpa [f] using (h2 (Fin.cast hl0.symm 1)).symm
  refine ⟨hl0, hsup, he0, he1, fun i ↦ ?_⟩; dsimp only [P]; refine ⟨?_, ?_, ?_⟩
  · rw [effectiveCandidateMatrix_apply, he0, evalPolyLibrary_interPoly2Monomials_three]; rfl
  · rw [effectiveCandidateMatrix_apply, he1, evalPolyLibrary_interPoly2Monomials_three]; rfl
  · rw [effectiveCandidateMatrix_mulVec_compactCoeff, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
      evalPolyLibrary_interPoly2Monomials_three]
    simp only [ξ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

end FormalizationNoteAndSupport

end Papers.arxiv_2206_12901
