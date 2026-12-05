module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Couceiro, Erkko Lehtonen, "Galois
   theory for analogical classifiers", arXiv:2205.04593 (v1), https://arxiv.org/abs/2205.04593.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04593.BooleanMinors
import Mathlib.Tactic.FinCases

/-!
# Explicit Description of Boolean Analogical Classifiers

This module formalizes Propositions 15–24 and Table 1 from Section 5 of Miguel Couceiro and Erkko
Lehtonen, *Galois theory for analogical classifiers* (`arXiv:2205.04593v1`), giving the complete
classification of the analogical classifier classes
$\mathsf{AP}(R_i, R_j) = \mathrm{Pol}(R_i, R_j')$ for all $25$ pairs of Antić's five Boolean models
of analogy on $\{0, 1\}^4$. All proofs are carried out under standard Lean axioms.

## Main declarations

- `analogicalClassifiers_boolR1_boolR1` through `analogicalClassifiers_boolR5_boolR5`: explicit
  determinations of $\mathsf{AP}(R_i, R_j)$ for all $i, j \in \{1, 2, 3, 4, 5\}$.
- `isClone_classL`: proof that the linear class $\mathsf{L} = \mathrm{Pol}(R_5, R_5')$ is a clone.
- `analogicalClassifiers_eq_classC_of_mem`, `boolClassifierTable`,
  `analogicalClassifiers_boolAnalogy_table`: Proposition 24 and the complete $5 \times 5$
  classification matrix of Table 1.

## Source correspondence

- Section 5, Propositions 15–24 (`\label{R2R2}`, lines 757–1067) and Table 1
  (`\label{table:summary}`, lines 585–604): `analogicalClassifiers_boolR1_boolR1` ..
  `analogicalClassifiers_boolR5_boolR5`, `isClone_classL`,
  `analogicalClassifiers_eq_classC_of_mem`, `boolClassifierTable`,
  `analogicalClassifiers_boolAnalogy_table`.

## Formalization Notes

- In Proposition 24 (line 1059), the displayed list of pairs $(R, S)$ with
  $\mathsf{AP}(R, S) = \mathsf{C}$ lists seven pairs and omits $(R_3, R_4)$, which appears in
  Table 1 (`\label{table:summary}`, line 595) with value $\mathsf{AP}(R_3, R_4) = \mathsf{C}$; both
  the seven listed pairs (`analogicalClassifiers_eq_classC_of_mem`), $(R_3, R_4)$
  (`analogicalClassifiers_boolR3_boolR4`), and the full $5 \times 5$ table
  (`analogicalClassifiers_boolAnalogy_table`) are proved here.
-/

@[expose] public section

namespace Papers.arxiv_2205_04593

private theorem idOp_not_mem_pol_of_witness {R S : QuatRel Bool} (t : Fin (4 : ℕ+) → Bool)
    (htR : t ∈ R := by decide) (htS : t ∉ S := by decide) :
    idOp ∉ pol {constraintOfQuat R S} :=
  fun h ↦ htS ((idOp_mem_pol_iff R S).mp h htR)

private theorem negOp_not_mem_pol_of_witness {R S : QuatRel Bool} (t : Fin (4 : ℕ+) → Bool)
    (htR : negTuple t ∈ R := by decide) (htS : t ∉ S := by decide) :
    negOp ∉ pol {constraintOfQuat R S} :=
  fun h ↦ htS ((negOp_mem_pol_iff R S).mp h htR)

private theorem ap_eq_classC {R S : QuatRel Bool} (t₁ t₂ : Fin (4 : ℕ+) → Bool)
    (hR0 : (fun _ ↦ false) ∈ R := by decide) (hR1 : (fun _ ↦ true) ∈ R := by decide)
    (hS0 : (fun _ ↦ false) ∈ derivedRel S := by decide)
    (hS1 : (fun _ ↦ true) ∈ derivedRel S := by decide)
    (ht₁ : t₁ ∈ R := by decide) (ht₁S : t₁ ∉ derivedRel S := by decide)
    (ht₂ : negTuple t₂ ∈ R := by decide) (ht₂S : t₂ ∉ derivedRel S := by decide) :
    analogicalClassifiers R S = classC := by
  rw [analogicalClassifiers_eq_pol_derivedRel]
  exact pol_eq_classC_of_idOp_not_mem_of_negOp_not_mem R (derivedRel S) hR0 hR1 hS0 hS1
    (idOp_not_mem_pol_of_witness t₁ ht₁ ht₁S) (negOp_not_mem_pol_of_witness t₂ ht₂ ht₂S)

private theorem binary_not_mem_pol_of_counterexample {R S : QuatRel Bool}
    (f : MultiOp Bool) (hf : f.arity = 2) (c₀ c₁ : Fin (4 : ℕ+) → Bool)
    (hc₀ : c₀ ∈ R := by decide) (hc₁ : c₁ ∈ R := by decide)
    (hout : quatTuple (f.toFun (hf ▸ ![c₀ 0, c₁ 0])) (f.toFun (hf ▸ ![c₀ 1, c₁ 1]))
      (f.toFun (hf ▸ ![c₀ 2, c₁ 2])) (f.toFun (hf ▸ ![c₀ 3, c₁ 3])) ∉ S := by decide) :
    f ∉ pol {constraintOfQuat R S} := by
  rcases f with ⟨n, φ⟩
  dsimp at hf
  subst hf
  intro hpol
  have h : evalMatrix φ ![c₀, c₁] ∈ S :=
    hpol (constraintOfQuat R S) (Set.mem_singleton _) ![c₀, c₁] (by
      intro (i : Fin 2); fin_cases i <;> [exact hc₀; exact hc₁])
  have h_eq : evalMatrix φ ![c₀, c₁] =
      quatTuple (φ ![c₀ 0, c₁ 0]) (φ ![c₀ 1, c₁ 1]) (φ ![c₀ 2, c₁ 2]) (φ ![c₀ 3, c₁ 3]) := by
    funext (j : Fin 4)
    have hj : (fun i : Fin (2 : ℕ+) ↦ (![c₀, c₁] : Fin 2 → Fin (4 : ℕ+) → Bool) i j) =
        ![c₀ j, c₁ j] := by funext (i : Fin 2); fin_cases i <;> rfl
    fin_cases j <;> exact congrArg φ hj
  exact hout (h_eq ▸ h)

private theorem ternary_not_mem_pol_of_counterexample {R S : QuatRel Bool}
    (f : MultiOp Bool) (hf : f.arity = 3) (c₀ c₁ c₂ : Fin (4 : ℕ+) → Bool)
    (hc₀ : c₀ ∈ R := by decide) (hc₁ : c₁ ∈ R := by decide) (hc₂ : c₂ ∈ R := by decide)
    (hout : quatTuple (f.toFun (hf ▸ ![c₀ 0, c₁ 0, c₂ 0]))
      (f.toFun (hf ▸ ![c₀ 1, c₁ 1, c₂ 1])) (f.toFun (hf ▸ ![c₀ 2, c₁ 2, c₂ 2]))
      (f.toFun (hf ▸ ![c₀ 3, c₁ 3, c₂ 3])) ∉ S := by decide) :
    f ∉ pol {constraintOfQuat R S} := by
  rcases f with ⟨n, ψ⟩
  dsimp at hf
  subst hf
  intro hpol
  have h : evalMatrix ψ ![c₀, c₁, c₂] ∈ S :=
    hpol (constraintOfQuat R S) (Set.mem_singleton _) ![c₀, c₁, c₂] (by
      intro (i : Fin 3); fin_cases i <;> [exact hc₀; exact hc₁; exact hc₂])
  have h_eq : evalMatrix ψ ![c₀, c₁, c₂] =
      quatTuple (ψ ![c₀ 0, c₁ 0, c₂ 0]) (ψ ![c₀ 1, c₁ 1, c₂ 1])
        (ψ ![c₀ 2, c₁ 2, c₂ 2]) (ψ ![c₀ 3, c₁ 3, c₂ 3]) := by
    funext (j : Fin 4)
    have hj : (fun i : Fin (3 : ℕ+) ↦ (![c₀, c₁, c₂] : Fin 3 → Fin (4 : ℕ+) → Bool) i j) =
        ![c₀ j, c₁ j, c₂ j] := by funext (i : Fin 3); fin_cases i <;> rfl
    fin_cases j <;> exact congrArg ψ hj
  exact hout (h_eq ▸ h)

private theorem outerNeg_not_mem_pol_of_negRel_eq {R S : QuatRel Bool} (hS : negRel S = S)
    {f : MultiOp Bool} (hf : f ∉ pol {constraintOfQuat R S}) :
    outerNeg f ∉ pol {constraintOfQuat R S} := by
  rcases f with ⟨n, φ⟩; intro hpol; apply hf; intro c hc
  rw [Set.mem_singleton_iff] at hc; subst hc
  intro (cols : Fin n → Fin (4 : ℕ+) → Bool) hcols
  have h : evalMatrix (fun a ↦ !(φ a)) cols ∈ S :=
    hpol (constraintOfQuat R S) (Set.mem_singleton _) cols hcols
  rw [← hS, mem_negRel_iff] at h
  have h_eq : negTuple (evalMatrix (fun a ↦ !(φ a)) cols) = evalMatrix φ cols :=
    funext fun j ↦ Bool.not_not (φ fun i ↦ cols i j)
  exact h_eq ▸ h

/-- Conjunction $\wedge$ does not belong to $\mathrm{Pol}(R_1, R_1')$. -/
theorem andOp_not_mem_pol_boolR1_boolR1 :
    andOp ∉ pol {constraintOfQuat boolR1 (derivedRel boolR1)} :=
  binary_not_mem_pol_of_counterexample andOp andOp_arity
    (quatTuple true false true false) (quatTuple false true true false)

/-- Disjunction $\vee$ does not belong to $\mathrm{Pol}(R_1, R_1')$. -/
theorem orOp_not_mem_pol_boolR1_boolR1 :
    orOp ∉ pol {constraintOfQuat boolR1 (derivedRel boolR1)} :=
  binary_not_mem_pol_of_counterexample orOp orOp_arity
    (quatTuple true false true false) (quatTuple false true true false)

/-- The ternary triple sum $\oplus_3$ does not belong to $\mathrm{Pol}(R_1, R_1')$. -/
theorem tripleSumOp_not_mem_pol_boolR1_boolR1 :
    tripleSumOp ∉ pol {constraintOfQuat boolR1 (derivedRel boolR1)} :=
  ternary_not_mem_pol_of_counterexample tripleSumOp tripleSumOp_arity
    (quatTuple true false true false) (quatTuple false true true true)
    (quatTuple true true true true)

/-- The ternary median operation $\mu$ does not belong to $\mathrm{Pol}(R_1, R_1')$. -/
theorem medianOp_not_mem_pol_boolR1_boolR1 :
    medianOp ∉ pol {constraintOfQuat boolR1 (derivedRel boolR1)} :=
  medianOp_not_mem_of_andOp_or_orOp_not_mem (isRightStable_pol_classI boolR1 (derivedRel boolR1))
    (Or.inl andOp_not_mem_pol_boolR1_boolR1)

/-- Binary addition $+$ does not belong to $\mathrm{Pol}(R_2, R_1')$. -/
theorem xorOp_not_mem_pol_boolR2_boolR1 :
    xorOp ∉ pol {constraintOfQuat boolR2 (derivedRel boolR1)} :=
  binary_not_mem_pol_of_counterexample xorOp xorOp_arity
    (quatTuple true false false false) (quatTuple true false true false)

/-- Non-implication $\nrightarrow$ does not belong to $\mathrm{Pol}(R_2, R_1')$. -/
theorem nimpOp_not_mem_pol_boolR2_boolR1 :
    nimpOp ∉ pol {constraintOfQuat boolR2 (derivedRel boolR1)} :=
  binary_not_mem_pol_of_counterexample nimpOp nimpOp_arity
    (quatTuple true false true false) (quatTuple true true false false)

/-- Conjunction $\wedge$ does not belong to $\mathrm{Pol}(R_2, R_1')$. -/
theorem andOp_not_mem_pol_boolR2_boolR1 :
    andOp ∉ pol {constraintOfQuat boolR2 (derivedRel boolR1)} :=
  binary_not_mem_pol_of_counterexample andOp andOp_arity
    (quatTuple true false true false) (quatTuple false false true true)

/-- Disjunction $\vee$ does not belong to $\mathrm{Pol}(R_2, R_1')$. -/
theorem orOp_not_mem_pol_boolR2_boolR1 :
    orOp ∉ pol {constraintOfQuat boolR2 (derivedRel boolR1)} :=
  binary_not_mem_pol_of_counterexample orOp orOp_arity
    (quatTuple true true false false) (quatTuple true false true false)

/-- The analogical classifier class $\mathsf{AP}(R_2, R_1)$ equals $\mathsf{\Omega(1)}$. -/
@[simp]
theorem analogicalClassifiers_boolR2_boolR1 :
    analogicalClassifiers boolR2 boolR1 = classOmegaOne := by
  rw [analogicalClassifiers_eq_pol_derivedRel]; apply Set.Subset.antisymm
  · intro f hf; by_contra hfO
    have hstab := isRightStable_pol_classI boolR2 (derivedRel boolR1)
    rcases exists_classI_minor_binary_of_not_mem_classOmegaOne hfO with ⟨g, hg, hgf⟩
    have hgnot : g ∉ pol {constraintOfQuat boolR2 (derivedRel boolR1)} := by
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        [exact andOp_not_mem_pol_boolR2_boolR1; exact orOp_not_mem_pol_boolR2_boolR1;
         exact outerNeg_not_mem_pol_of_negRel_eq negRel_derivedRel_boolR1
           andOp_not_mem_pol_boolR2_boolR1;
         exact outerNeg_not_mem_pol_of_negRel_eq negRel_derivedRel_boolR1
           orOp_not_mem_pol_boolR2_boolR1;
         (have h := outerNeg_not_mem_pol_of_negRel_eq negRel_derivedRel_boolR1
            nimpOp_not_mem_pol_boolR2_boolR1
          rwa [← outerNeg_impOp, outerNeg_outerNeg] at h);
         exact nimpOp_not_mem_pol_boolR2_boolR1; exact xorOp_not_mem_pol_boolR2_boolR1;
         exact outerNeg_not_mem_pol_of_negRel_eq negRel_derivedRel_boolR1
           xorOp_not_mem_pol_boolR2_boolR1]
    exact not_mem_of_isCMinor_not_mem hstab hgf hgnot hf
  · exact classOmegaOne_subset_pol boolR2 (derivedRel boolR1) (by decide) (by decide)
      quatRel_subset_of_forall (by rw [negRel_boolR2]; exact quatRel_subset_of_forall)

/-- The analogical classifier class $\mathsf{AP}(R_3, R_1)$ equals $\mathsf{\Omega(1)}$. -/
@[simp]
theorem analogicalClassifiers_boolR3_boolR1 :
    analogicalClassifiers boolR3 boolR1 = classOmegaOne := by
  rw [analogicalClassifiers_eq_dualSet_negRel]; simp

/-- The analogical classifier class $\mathsf{AP}(R_1, R_1)$ equals $\mathsf{\Omega(1)}$. -/
@[simp]
theorem analogicalClassifiers_boolR1_boolR1 :
    analogicalClassifiers boolR1 boolR1 = classOmegaOne := by
  have h21 := analogicalClassifiers_boolR2_boolR1
  rw [analogicalClassifiers_eq_pol_derivedRel] at h21 ⊢
  exact Set.Subset.antisymm (h21 ▸ pol_singleton_mono quatRel_subset_of_forall Set.Subset.rfl)
    (classOmegaOne_subset_pol boolR1 (derivedRel boolR1) (by decide) (by decide)
      (subset_derivedRel boolR1) (by rw [negRel_boolR1]; exact subset_derivedRel boolR1))

/-- Negation $\neg$ does not belong to $\mathrm{Pol}(R_2, R_2')$. -/
theorem negOp_not_mem_pol_boolR2_boolR2 :
    negOp ∉ pol {constraintOfQuat boolR2 (derivedRel boolR2)} :=
  negOp_not_mem_pol_of_witness (quatTuple true false true true)

/-- Conjunction $\wedge$ does not belong to $\mathrm{Pol}(R_2, R_2')$. -/
theorem andOp_not_mem_pol_boolR2_boolR2 :
    andOp ∉ pol {constraintOfQuat boolR2 (derivedRel boolR2)} :=
  binary_not_mem_pol_of_counterexample andOp andOp_arity
    (quatTuple true false true false) (quatTuple false false true true)

/-- Disjunction $\vee$ does not belong to $\mathrm{Pol}(R_2, R_2')$. -/
theorem orOp_not_mem_pol_boolR2_boolR2 :
    orOp ∉ pol {constraintOfQuat boolR2 (derivedRel boolR2)} :=
  binary_not_mem_pol_of_counterexample orOp orOp_arity
    (quatTuple true false true false) (quatTuple false false true true)

/-- Equivalence $\leftrightarrow$ does not belong to $\mathrm{Pol}(R_2, R_2')$. -/
theorem iffOp_not_mem_pol_boolR2_boolR2 :
    iffOp ∉ pol {constraintOfQuat boolR2 (derivedRel boolR2)} :=
  (not_mem_of_idOp_or_negOp_not_mem (isRightStable_pol_classI boolR2 (derivedRel boolR2))
    (Or.inr negOp_not_mem_pol_boolR2_boolR2)).2.1

/-- The analogical classifier class $\mathsf{AP}(R_2, R_2)$ equals $\mathsf{I}$. -/
@[simp]
theorem analogicalClassifiers_boolR2_boolR2 :
    analogicalClassifiers boolR2 boolR2 = classI := by
  rw [analogicalClassifiers_eq_pol_derivedRel]; apply Set.Subset.antisymm
  · intro f hf; by_contra hfI
    have hstab := isRightStable_pol_classI boolR2 (derivedRel boolR2)
    rcases exists_classI_minor_of_not_mem_classI hfI with hmin | hmin | hmin <;>
      [exact not_mem_of_isCMinor_not_mem hstab hmin negOp_not_mem_pol_boolR2_boolR2 hf;
       exact not_mem_of_isCMinor_not_mem hstab hmin andOp_not_mem_pol_boolR2_boolR2 hf;
       exact not_mem_of_isCMinor_not_mem hstab hmin orOp_not_mem_pol_boolR2_boolR2 hf]
  · exact classI_subset_pol_of_subset boolR2 (derivedRel boolR2) (by decide) (by decide)
      (subset_derivedRel boolR2)

/-- The analogical classifier class $\mathsf{AP}(R_3, R_3)$ equals $\mathsf{I}$. -/
@[simp]
theorem analogicalClassifiers_boolR3_boolR3 :
    analogicalClassifiers boolR3 boolR3 = classI := by
  rw [analogicalClassifiers_eq_dualSet_negRel]; simp

open scoped Papers.arxiv_2205_04593

/-- Every linear Boolean operation preserves $(R_5, R_5')$ ($\mathsf{L} \subseteq
\mathrm{Pol}(R_5, R_5')$). -/
theorem classL_subset_pol_boolR5_derivedRel_boolR5 :
    classL ⊆ pol {constraintOfQuat boolR5 (derivedRel boolR5)} := by
  intro f hf c hc
  rw [mem_classL_iff] at hf
  rcases hf with ⟨c₀, S, hS⟩
  rw [Set.mem_singleton_iff] at hc; subst hc
  intro (cols : Fin f.arity → Fin (4 : ℕ+) → Bool) hcols
  change evalMatrix f.toFun cols ∈ derivedRel boolR5
  rw [derivedRel_boolR5, mem_boolR5_iff]
  change xor (f.toFun fun i ↦ cols i 0) (f.toFun fun i ↦ cols i 1) =
    xor (f.toFun fun i ↦ cols i 2) (f.toFun fun i ↦ cols i 3)
  rw [hS, hS, hS, hS]
  exact fold_xor_four S c₀ (fun i ↦ cols i 0) (fun i ↦ cols i 1)
    (fun i ↦ cols i 2) (fun i ↦ cols i 3) fun i ↦ (mem_boolR5_iff (cols i)).mp (hcols i)

/-- Conjunction $\wedge$ does not belong to $\mathrm{Pol}(R_4, R_1')$. -/
theorem andOp_not_mem_pol_boolR4_boolR1 :
    andOp ∉ pol {constraintOfQuat boolR4 (derivedRel boolR1)} :=
  binary_not_mem_pol_of_counterexample andOp andOp_arity
    (quatTuple true false true false) (quatTuple false false true true)

/-- Disjunction $\vee$ does not belong to $\mathrm{Pol}(R_4, R_1')$. -/
theorem orOp_not_mem_pol_boolR4_boolR1 :
    orOp ∉ pol {constraintOfQuat boolR4 (derivedRel boolR1)} :=
  binary_not_mem_pol_of_counterexample orOp orOp_arity
    (quatTuple true true false false) (quatTuple false true false true)

/-- The Sheffer stroke $\uparrow$ does not belong to $\mathrm{Pol}(R_4, R_1')$. -/
theorem nandOp_not_mem_pol_boolR4_boolR1 :
    nandOp ∉ pol {constraintOfQuat boolR4 (derivedRel boolR1)} :=
  binary_not_mem_pol_of_counterexample nandOp nandOp_arity
    (quatTuple false false true true) (quatTuple true false true false)

/-- The Peirce arrow $\downarrow$ does not belong to $\mathrm{Pol}(R_4, R_1')$. -/
theorem norOp_not_mem_pol_boolR4_boolR1 :
    norOp ∉ pol {constraintOfQuat boolR4 (derivedRel boolR1)} :=
  binary_not_mem_pol_of_counterexample norOp norOp_arity
    (quatTuple false true false true) (quatTuple true true false false)

/-- Non-implication $\nrightarrow$ does not belong to $\mathrm{Pol}(R_4, R_1')$. -/
theorem nimpOp_not_mem_pol_boolR4_boolR1 :
    nimpOp ∉ pol {constraintOfQuat boolR4 (derivedRel boolR1)} :=
  binary_not_mem_pol_of_counterexample nimpOp nimpOp_arity
    (quatTuple false false true true) (quatTuple true false true false)

/-- Implication $\rightarrow$ does not belong to $\mathrm{Pol}(R_4, R_1')$. -/
theorem impOp_not_mem_pol_boolR4_boolR1 :
    impOp ∉ pol {constraintOfQuat boolR4 (derivedRel boolR1)} :=
  binary_not_mem_pol_of_counterexample impOp impOp_arity
    (quatTuple false false true true) (quatTuple true false true false)

/-- Every operation in $\mathrm{Pol}(R_4, R_1')$ is linear ($\mathrm{Pol}(R_4, R_1') \subseteq
\mathsf{L}$). -/
theorem pol_boolR4_derivedRel_boolR1_subset_classL :
    pol {constraintOfQuat boolR4 (derivedRel boolR1)} ⊆ classL := by
  intro f hf; by_contra hfL
  have hstab := isRightStable_pol_classI boolR4 (derivedRel boolR1)
  rcases exists_classI_minor_of_not_mem_classL hfL with ⟨g, hg, hgf⟩
  have hgnot : g ∉ pol {constraintOfQuat boolR4 (derivedRel boolR1)} := by
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      [exact andOp_not_mem_pol_boolR4_boolR1; exact orOp_not_mem_pol_boolR4_boolR1;
       exact nandOp_not_mem_pol_boolR4_boolR1; exact norOp_not_mem_pol_boolR4_boolR1;
       exact impOp_not_mem_pol_boolR4_boolR1; exact nimpOp_not_mem_pol_boolR4_boolR1]
  exact not_mem_of_isCMinor_not_mem hstab hgf hgnot hf

private theorem pol_eq_classL_of_sandwich {R S : QuatRel Bool}
    (hR : boolR4 ⊆ R := by exact quatRel_subset_of_forall)
    (hR5 : R ⊆ boolR5 := by exact quatRel_subset_of_forall)
    (hS5 : derivedRel boolR5 ⊆ derivedRel S := by exact quatRel_subset_of_forall)
    (hS1 : derivedRel S ⊆ derivedRel boolR1 := by exact quatRel_subset_of_forall) :
    analogicalClassifiers R S = classL := by
  rw [analogicalClassifiers_eq_pol_derivedRel]
  exact Set.Subset.antisymm
    ((pol_singleton_mono hR hS1).trans pol_boolR4_derivedRel_boolR1_subset_classL)
    (classL_subset_pol_boolR5_derivedRel_boolR5.trans (pol_singleton_mono hR5 hS5))

/-- The analogical classifier class $\mathsf{AP}(R_5, R_5)$ equals $\mathsf{L}$. -/
@[simp]
theorem analogicalClassifiers_boolR5_boolR5 :
    analogicalClassifiers boolR5 boolR5 = classL := pol_eq_classL_of_sandwich

/-- The class $\mathsf{L}$ of linear Boolean operations is a clone on $\{0, 1\}$. -/
theorem isClone_classL : IsClone classL := by
  have h := analogicalClassifiers_boolR5_boolR5
  rw [analogicalClassifiers_eq_pol_derivedRel, derivedRel_boolR5] at h
  have h_eq : pol {constraintOfQuat boolR5 boolR5} = polRel {⟨4, boolR5⟩} := by
    ext f; simp only [mem_pol_iff, mem_polRel_iff, Set.mem_singleton_iff, forall_eq]; rfl
  rw [← h, h_eq]; exact isClone_polRel {⟨4, boolR5⟩}

/-- The analogical classifier class $\mathsf{AP}(R_4, R_4)$ equals $\mathsf{L}$. -/
@[simp]
theorem analogicalClassifiers_boolR4_boolR4 :
    analogicalClassifiers boolR4 boolR4 = classL := pol_eq_classL_of_sandwich

/-- The analogical classifier class $\mathsf{AP}(R_4, R_5)$ equals $\mathsf{L}$. -/
@[simp]
theorem analogicalClassifiers_boolR4_boolR5 :
    analogicalClassifiers boolR4 boolR5 = classL := pol_eq_classL_of_sandwich

/-- The analogical classifier class $\mathsf{AP}(R_5, R_4)$ equals $\mathsf{L}$. -/
@[simp]
theorem analogicalClassifiers_boolR5_boolR4 :
    analogicalClassifiers boolR5 boolR4 = classL := pol_eq_classL_of_sandwich

/-- The analogical classifier class $\mathsf{AP}(R_4, R_1)$ equals $\mathsf{L}$. -/
@[simp]
theorem analogicalClassifiers_boolR4_boolR1 :
    analogicalClassifiers boolR4 boolR1 = classL := pol_eq_classL_of_sandwich

/-- The analogical classifier class $\mathsf{AP}(R_5, R_1)$ equals $\mathsf{L}$. -/
@[simp]
theorem analogicalClassifiers_boolR5_boolR1 :
    analogicalClassifiers boolR5 boolR1 = classL := pol_eq_classL_of_sandwich

/-- The analogical classifier class $\mathsf{AP}(R_1, R_2)$ equals $\mathsf{C}$. -/
@[simp]
theorem analogicalClassifiers_boolR1_boolR2 :
    analogicalClassifiers boolR1 boolR2 = classC :=
  ap_eq_classC (quatTuple true false true true) (quatTuple true false true true)

/-- The analogical classifier class $\mathsf{AP}(R_1, R_3)$ equals $\mathsf{C}$. -/
@[simp]
theorem analogicalClassifiers_boolR1_boolR3 :
    analogicalClassifiers boolR1 boolR3 = classC := by
  rw [analogicalClassifiers_eq_dualSet_negRel]; simp

/-- The identity operation $\mathrm{id}$ does not belong to $\mathrm{Pol}(R_2, R_3')$. -/
theorem idOp_not_mem_pol_boolR2_boolR3 :
    idOp ∉ pol {constraintOfQuat boolR2 (derivedRel boolR3)} :=
  idOp_not_mem_pol_of_witness (quatTuple false true false false)

/-- The Sheffer stroke $\uparrow$ does not belong to $\mathrm{Pol}(R_2, R_3')$. -/
theorem nandOp_not_mem_pol_boolR2_boolR3 :
    nandOp ∉ pol {constraintOfQuat boolR2 (derivedRel boolR3)} :=
  binary_not_mem_pol_of_counterexample nandOp nandOp_arity
    (quatTuple true false true false) (quatTuple false false true true)

/-- The Peirce arrow $\downarrow$ does not belong to $\mathrm{Pol}(R_2, R_3')$. -/
theorem norOp_not_mem_pol_boolR2_boolR3 :
    norOp ∉ pol {constraintOfQuat boolR2 (derivedRel boolR3)} :=
  binary_not_mem_pol_of_counterexample norOp norOp_arity
    (quatTuple true false true false) (quatTuple false false true true)

/-- The analogical classifier class $\mathsf{AP}(R_2, R_3)$ equals $\mathsf{N}$. -/
@[simp]
theorem analogicalClassifiers_boolR2_boolR3 :
    analogicalClassifiers boolR2 boolR3 = classN := by
  rw [analogicalClassifiers_eq_pol_derivedRel]; apply Set.Subset.antisymm
  · intro f hf; by_contra hfN
    have hstab := isRightStable_pol_classI boolR2 (derivedRel boolR3)
    rcases exists_classI_minor_of_not_mem_classN hfN with hmin | hmin | hmin <;>
      [exact not_mem_of_isCMinor_not_mem hstab hmin idOp_not_mem_pol_boolR2_boolR3 hf;
       exact not_mem_of_isCMinor_not_mem hstab hmin nandOp_not_mem_pol_boolR2_boolR3 hf;
       exact not_mem_of_isCMinor_not_mem hstab hmin norOp_not_mem_pol_boolR2_boolR3 hf]
  · refine classN_subset_pol_of_negRel_subset boolR2 (derivedRel boolR3) (by decide) (by decide) ?_
    rw [negRel_boolR2]; exact subset_derivedRel boolR3

/-- The analogical classifier class $\mathsf{AP}(R_3, R_2)$ equals $\mathsf{N}$. -/
@[simp]
theorem analogicalClassifiers_boolR3_boolR2 :
    analogicalClassifiers boolR3 boolR2 = classN := by
  rw [analogicalClassifiers_eq_dualSet_negRel]; simp

/-- Binary addition $+$ does not belong to $\mathrm{Pol}(R_4, R_2')$. -/
theorem xorOp_not_mem_pol_boolR4_boolR2 :
    xorOp ∉ pol {constraintOfQuat boolR4 (derivedRel boolR2)} :=
  binary_not_mem_pol_of_counterexample xorOp xorOp_arity
    (quatTuple true false true false) (quatTuple false false true true)

/-- Equivalence $\leftrightarrow$ does not belong to $\mathrm{Pol}(R_4, R_2')$. -/
theorem iffOp_not_mem_pol_boolR4_boolR2 :
    iffOp ∉ pol {constraintOfQuat boolR4 (derivedRel boolR2)} :=
  binary_not_mem_pol_of_counterexample iffOp iffOp_arity
    (quatTuple false true false true) (quatTuple false false true true)

/-- Implication $\rightarrow$ does not belong to $\mathrm{Pol}(R_4, R_2')$. -/
theorem impOp_not_mem_pol_boolR4_boolR2 :
    impOp ∉ pol {constraintOfQuat boolR4 (derivedRel boolR2)} :=
  binary_not_mem_pol_of_counterexample impOp impOp_arity
    (quatTuple false false true true) (quatTuple false true false true)

/-- Non-implication $\nrightarrow$ does not belong to $\mathrm{Pol}(R_4, R_2')$. -/
theorem nimpOp_not_mem_pol_boolR4_boolR2 :
    nimpOp ∉ pol {constraintOfQuat boolR4 (derivedRel boolR2)} :=
  binary_not_mem_pol_of_counterexample nimpOp nimpOp_arity
    (quatTuple false false true true) (quatTuple false true false true)

/-- Conjunction $\wedge$ does not belong to $\mathrm{Pol}(R_4, R_2')$. -/
theorem andOp_not_mem_pol_boolR4_boolR2 :
    andOp ∉ pol {constraintOfQuat boolR4 (derivedRel boolR2)} :=
  binary_not_mem_pol_of_counterexample andOp andOp_arity
    (quatTuple false false true true) (quatTuple false true false true)

/-- Disjunction $\vee$ does not belong to $\mathrm{Pol}(R_4, R_2')$. -/
theorem orOp_not_mem_pol_boolR4_boolR2 :
    orOp ∉ pol {constraintOfQuat boolR4 (derivedRel boolR2)} :=
  binary_not_mem_pol_of_counterexample orOp orOp_arity
    (quatTuple true false true false) (quatTuple true true false false)

/-- The Sheffer stroke $\uparrow$ does not belong to $\mathrm{Pol}(R_4, R_2')$. -/
theorem nandOp_not_mem_pol_boolR4_boolR2 :
    nandOp ∉ pol {constraintOfQuat boolR4 (derivedRel boolR2)} :=
  binary_not_mem_pol_of_counterexample nandOp nandOp_arity
    (quatTuple false false true true) (quatTuple false true false true)

/-- The Peirce arrow $\downarrow$ does not belong to $\mathrm{Pol}(R_4, R_2')$. -/
theorem norOp_not_mem_pol_boolR4_boolR2 :
    norOp ∉ pol {constraintOfQuat boolR4 (derivedRel boolR2)} :=
  binary_not_mem_pol_of_counterexample norOp norOp_arity
    (quatTuple true false true false) (quatTuple true true false false)

/-- The analogical classifier class $\mathsf{AP}(R_4, R_2)$ equals $\mathsf{\Omega(1)}$. -/
@[simp]
theorem analogicalClassifiers_boolR4_boolR2 :
    analogicalClassifiers boolR4 boolR2 = classOmegaOne := by
  rw [analogicalClassifiers_eq_pol_derivedRel]; apply Set.Subset.antisymm
  · intro f hf; by_contra hfO
    have hstab := isRightStable_pol_classI boolR4 (derivedRel boolR2)
    rcases exists_classI_minor_binary_of_not_mem_classOmegaOne hfO with ⟨g, hg, hgf⟩
    have hgnot : g ∉ pol {constraintOfQuat boolR4 (derivedRel boolR2)} := by
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        [exact andOp_not_mem_pol_boolR4_boolR2; exact orOp_not_mem_pol_boolR4_boolR2;
         exact nandOp_not_mem_pol_boolR4_boolR2; exact norOp_not_mem_pol_boolR4_boolR2;
         exact impOp_not_mem_pol_boolR4_boolR2; exact nimpOp_not_mem_pol_boolR4_boolR2;
         exact xorOp_not_mem_pol_boolR4_boolR2; exact iffOp_not_mem_pol_boolR4_boolR2]
    exact not_mem_of_isCMinor_not_mem hstab hgf hgnot hf
  · exact classOmegaOne_subset_pol boolR4 (derivedRel boolR2) (by decide) (by decide)
      quatRel_subset_of_forall (by rw [negRel_boolR4]; exact quatRel_subset_of_forall)

/-- The analogical classifier class $\mathsf{AP}(R_4, R_3)$ equals $\mathsf{\Omega(1)}$. -/
@[simp]
theorem analogicalClassifiers_boolR4_boolR3 :
    analogicalClassifiers boolR4 boolR3 = classOmegaOne := by
  rw [analogicalClassifiers_eq_dualSet_negRel]; simp

/-- The analogical classifier class $\mathsf{AP}(R_1, R_4)$ equals $\mathsf{C}$. -/
@[simp]
theorem analogicalClassifiers_boolR1_boolR4 :
    analogicalClassifiers boolR1 boolR4 = classC :=
  ap_eq_classC (quatTuple false true false false) (quatTuple false true false false)

/-- The analogical classifier class $\mathsf{AP}(R_1, R_5)$ equals $\mathsf{C}$. -/
@[simp]
theorem analogicalClassifiers_boolR1_boolR5 :
    analogicalClassifiers boolR1 boolR5 = classC :=
  ap_eq_classC (quatTuple false true false false) (quatTuple false true false false)

/-- The analogical classifier class $\mathsf{AP}(R_2, R_4)$ equals $\mathsf{C}$. -/
@[simp]
theorem analogicalClassifiers_boolR2_boolR4 :
    analogicalClassifiers boolR2 boolR4 = classC :=
  ap_eq_classC (quatTuple false true false false) (quatTuple true false true true)

/-- The analogical classifier class $\mathsf{AP}(R_2, R_5)$ equals $\mathsf{C}$. -/
@[simp]
theorem analogicalClassifiers_boolR2_boolR5 :
    analogicalClassifiers boolR2 boolR5 = classC :=
  ap_eq_classC (quatTuple false true false false) (quatTuple true false true true)

/-- The analogical classifier class $\mathsf{AP}(R_3, R_4)$ equals $\mathsf{C}$. -/
@[simp]
theorem analogicalClassifiers_boolR3_boolR4 :
    analogicalClassifiers boolR3 boolR4 = classC := by
  rw [analogicalClassifiers_eq_dualSet_negRel]; simp

/-- The analogical classifier class $\mathsf{AP}(R_3, R_5)$ equals $\mathsf{C}$. -/
@[simp]
theorem analogicalClassifiers_boolR3_boolR5 :
    analogicalClassifiers boolR3 boolR5 = classC := by
  rw [analogicalClassifiers_eq_dualSet_negRel]; simp

/-- The analogical classifier class $\mathsf{AP}(R_5, R_2)$ equals $\mathsf{C}$. -/
@[simp]
theorem analogicalClassifiers_boolR5_boolR2 :
    analogicalClassifiers boolR5 boolR2 = classC :=
  ap_eq_classC (quatTuple true false false true) (quatTuple true false false true)

/-- The analogical classifier class $\mathsf{AP}(R_5, R_3)$ equals $\mathsf{C}$. -/
@[simp]
theorem analogicalClassifiers_boolR5_boolR3 :
    analogicalClassifiers boolR5 boolR3 = classC := by
  rw [analogicalClassifiers_eq_dualSet_negRel]; simp

/-- Bundled form of Proposition 24: for every pair $(R, S)$ in
$\{(R_1, R_4), (R_1, R_5), (R_2, R_4), (R_2, R_5), (R_3, R_5), (R_5, R_2), (R_5, R_3)\}$ (as well
as $(R_3, R_4)$ from Table 1), the class of analogical classifiers $\mathsf{AP}(R, S)$ equals
$\mathsf{C}$. -/
theorem analogicalClassifiers_eq_classC_of_mem {R S : QuatRel Bool}
    (h : (R, S) ∈ ({(boolR1, boolR4), (boolR1, boolR5), (boolR2, boolR4), (boolR2, boolR5),
      (boolR3, boolR4), (boolR3, boolR5), (boolR5, boolR2), (boolR5, boolR3)} :
      Set (QuatRel Bool × QuatRel Bool))) :
    analogicalClassifiers R S = classC := by
  rcases h with h | h | h | h | h | h | h | h <;>
    (rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp)

/-- The $5 \times 5$ classification matrix of Boolean analogical classifier classes. -/
def boolClassifierTable : Fin 5 → Fin 5 → Set (MultiOp Bool) :=
  ![![classOmegaOne, classC, classC, classC, classC],
    ![classOmegaOne, classI, classN, classC, classC],
    ![classOmegaOne, classN, classI, classC, classC],
    ![classL, classOmegaOne, classOmegaOne, classL, classL],
    ![classL, classC, classC, classL, classL]]

/-- Complete classification of Boolean analogical classifiers $\mathsf{AP}(R_i, R_j)$ for all
$i, j \in \{1, 2, 3, 4, 5\}$. -/
theorem analogicalClassifiers_boolAnalogy_table (i j : Fin 5) :
    analogicalClassifiers (boolAnalogy i) (boolAnalogy j) = boolClassifierTable i j := by
  fin_cases i <;> fin_cases j <;> simp [boolClassifierTable]

end Papers.arxiv_2205_04593
