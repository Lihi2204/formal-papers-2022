module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Stewart Fabila-Carrasco, Fernando
   Lledó, Olaf Post, "Isospectral graphs via spectral bracketing", arXiv:2207.03924,
   https://arxiv.org/abs/2207.03924, DOI: https://doi.org/10.1016/j.laa.2024.04.027. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_03924.FuzzyBall

/-!
# The Fuzzy Complete Bipartite Construction

Formalizes Section 4.2 of Fabila-Carrasco, Lledó, and Post
(`arXiv:2207.03924v1`): the partially pendant-decorated complete bipartite graph
$\widehat{K}_{p,r}$, the complete bipartite auxiliary graph $K_{p+1,r}$, the fuzzy complete
bipartite quotient graphs $\widehat{K}_{p,r}(A) = \widehat{K}_{p,r} / {\sim}_A$ for
$s$-partitions $A$ of $r$, their exact spectra for both $\Delta$ and $\Delta^+$, non-isomorphism
and isospectrality of $\widehat{K}_{p,r}(A)$ and $\widehat{K}_{p,r}(B)$ and their equilateral
metric realizations $\overline{K}_{p,r}(A)$ and $\overline{K}_{p,r}(B)$, the concrete example
$p = 2, r = 5, s = 2$ (`A = {4, 1}`, `B = {2, 3}`, Figure 2), and the counterexample correcting
the $\{1/2, 3/2, 1/3\}$ slip in Section 4.2.

## Main declarations

- `Papers.arxiv_2207_03924.decoratedCompleteBipartite`,
  `Papers.arxiv_2207_03924.completeBipartiteGraph`,
  `Papers.arxiv_2207_03924.fuzzyCompleteBipartite`
- `Papers.arxiv_2207_03924.fuzzyCompleteBipartite_laplacianSpectrum_multiset`,
  `Papers.arxiv_2207_03924.fuzzyCompleteBipartite_signlessSpectrum_multiset`,
  `Papers.arxiv_2207_03924.fuzzyCompleteBipartite_not_iso_and_isospectral`,
  `Papers.arxiv_2207_03924.fuzzyCompleteBipartite_equilateralMetricGraph_not_iso_and_isospectral`
- `Papers.arxiv_2207_03924.fuzzyCompleteBipartite_two_five_example`,
  `Papers.arxiv_2207_03924.fuzzyCompleteBipartite_two_five_metric_example`,
  `Papers.arxiv_2207_03924.fuzzyCompleteBipartite_two_five_erratum_counterexample`,
  `Papers.arxiv_2207_03924.decoratedCompleteBipartite_two_five_erratum_counterexample`

## Source correspondence

Corresponds to `main.tex` Section 4.2
(`\label{subsec:complete-bipartite}`, Figure `\label{fig:complete-bipartite.ex}`), together with
the metric-graph corollary at lines 2152–2159.

## Source notes

In Section 4.2 (`\label{subsec:complete-bipartite}`, `arXiv:2207.03924v1`, lines 2030, 2058,
2110–2129, 2145), the paper states that $G_1 = \widehat{K}_{2,5}$ has eigenvalues
$\Lambda_1 = \{1/2, 3/2\}$ of multiplicity $4$ and concludes
$\sigma(\widehat{K}_{2,5}(A)) = \{0, 1/2, 1^{(5)}, 3/2, 2\}$ (also writing $1/3$ at line 2058).
In fact, for $\widehat{K}_{p,r}$ with $p = 2, r = 5$, the eigenvalues of multiplicity
$r - 1 = 4$ are $1 \pm 1 / \sqrt{p + 1} = 1 \pm 1 / \sqrt{3}$, not $1/2$, $3/2$, or $1/3$
(see `decoratedCompleteBipartite_two_five_erratum_counterexample` and
`fuzzyCompleteBipartite_two_five_erratum_counterexample`), so
$\sigma(\widehat{K}_{2,5}(A)) = \sigma(\widehat{K}_{2,5}(B)) =
\{0, 1 - 1/\sqrt{3}, 1^{(5)}, 1 + 1/\sqrt{3}, 2\}$.
-/

@[expose] public section

namespace Papers.arxiv_2207_03924

open Finset Matrix SimpleGraph
open scoped Function

section FuzzyCompleteBipartite

/-- Complete bipartite graph `K_{p,q}` on `(Σ i : Fin 2, Fin (![p, q] i))`. -/
abbrev completeBipartiteGraph (p q : ℕ) : SimpleGraph (Σ i : Fin 2, Fin (![p, q] i)) :=
  completeMultipartiteGraphFin ![p, q]

/-- Partially pendant-decorated complete bipartite graph `\widehat{K}_{p,r}` obtained from
`K_{p,r}` by attaching one pendant edge to each of the `r` vertices in the second part. -/
abbrev decoratedCompleteBipartite (p r : ℕ) :
    SimpleGraph ((Σ i : Fin 2, Fin (![p, r] i)) ⊕ Fin r) :=
  pendantCompleteBipartite p r

/-- Multiplicity `r - 1` of `1 ± 1 / √(p + 1)` in `σ(\widehat{K}_{p,r})` and
`σ(\widehat{K}_{p,r}^+)`. -/
theorem decoratedCompleteBipartite_eigenvalues_multiplicity {p r : ℕ} (hp : 1 ≤ p) (hr : 1 ≤ r) :
    let m1 := 1 - 1 / Real.sqrt ((p : ℝ) + 1)
    let p1 := 1 + 1 / Real.sqrt ((p : ℝ) + 1)
    HasMultiplicityInSpec ({m1, p1} : Finset ℝ).val (r - 1) (decoratedCompleteBipartite p r) ∧
      HasMultiplicityInSignlessSpec ({m1, p1} : Finset ℝ).val (r - 1)
        (decoratedCompleteBipartite p r) := by
  intro m1 p1
  have hsq : 0 < Real.sqrt ((p : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hne : m1 ≠ p1 := by
    dsimp only [m1, p1]; intro h
    linarith [one_div_pos.mpr hsq]
  have hpair : ({m1, p1} : Finset ℝ).val = {m1} + {p1} := by
    simp [Finset.insert_val_of_notMem (Finset.notMem_singleton.mpr hne)]
  refine ⟨?_, ?_⟩
  · rw [hasMultiplicityInSpec_def, coe_laplacianSpectrum_eq_roots_charpoly,
      roots_charpoly_normLapMatrix_pendantCompleteBipartite hp hr, hpair,
      nsmul_add, Multiset.nsmul_singleton, Multiset.nsmul_singleton, add_assoc]
    dsimp only [m1, p1]
    exact Multiset.le_add_left _ _
  · rw [hasMultiplicityInSignlessSpec_def, coe_signlessSpectrum_eq_roots_charpoly,
      roots_charpoly_normSignlessLapMatrix_pendantCompleteBipartite hp hr, hpair,
      nsmul_add, Multiset.nsmul_singleton, Multiset.nsmul_singleton, add_assoc]
    dsimp only [m1, p1]
    exact Multiset.le_add_left _ _

/-- Multiplicity `p + q - 2` of eigenvalue `1` in `σ(K_{p,q})` and `σ(K_{p,q}^+)`. -/
theorem completeBipartiteGraph_one_multiplicity {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    HasMultiplicityInSpec ({(1 : ℝ)} : Finset ℝ).val (p + q - 2) (completeBipartiteGraph p q) ∧
      HasMultiplicityInSignlessSpec ({(1 : ℝ)} : Finset ℝ).val (p + q - 2)
        (completeBipartiteGraph p q) := by
  refine ⟨?_, ?_⟩
  · rw [hasMultiplicityInSpec_def, coe_laplacianSpectrum_eq_roots_charpoly,
      roots_charpoly_normLapMatrix_completeBipartiteFin hp hq,
      Finset.singleton_val, Multiset.nsmul_singleton, add_comm]
    exact Multiset.le_add_left _ _
  · rw [hasMultiplicityInSignlessSpec_def, coe_signlessSpectrum_eq_roots_charpoly,
      roots_charpoly_normSignlessLapMatrix_completeBipartiteFin hp hq,
      Finset.singleton_val, Multiset.nsmul_singleton, add_comm]
    exact Multiset.le_add_left _ _

/-- Projection contracting the `r` pendant vertices of `\widehat{K}_{p,r}` according to an
`s`-partition `A` of `r`. -/
def fuzzyCompleteBipartiteProj (p : ℕ) {r s : ℕ} (A : SPartition r s) :
    ((Σ i : Fin 2, Fin (![p, r] i)) ⊕ Fin r) → Fin p ⊕ Fin r ⊕ Fin s
  | .inl ⟨⟨0, _⟩, i⟩ => .inl i
  | .inl ⟨⟨1, _⟩, j⟩ => .inr (.inl j)
  | .inl ⟨⟨_ + 2, h⟩, _⟩ => by omega
  | .inr j => .inr (.inr (A.blockMap j))

lemma fuzzyCompleteBipartiteProj_surjective (p : ℕ) {r s : ℕ} (A : SPartition r s) :
    Function.Surjective (fuzzyCompleteBipartiteProj p A) := by
  rintro (i | (j | k))
  · exact ⟨.inl ⟨0, i⟩, rfl⟩
  · exact ⟨.inl ⟨1, j⟩, rfl⟩
  · obtain ⟨j, rfl⟩ := A.blockMap_surjective k
    exact ⟨.inr j, rfl⟩

/-- Equivalence relation `~_A` on `\widehat{K}_{p,r}` contracting the `r` pendant vertices into `s`
blocks of sizes given by `A`. -/
def fuzzyCompleteBipartiteSetoid (p : ℕ) {r s : ℕ} (A : SPartition r s) :
    Setoid ((Σ i : Fin 2, Fin (![p, r] i)) ⊕ Fin r) :=
  Setoid.ker (fuzzyCompleteBipartiteProj p A)

/-- The **fuzzy complete bipartite graph** `\widehat{K}_{p,r}(A) = \widehat{K}_{p,r} / ~_A`. -/
abbrev fuzzyCompleteBipartite (p r : ℕ) {s : ℕ} (A : SPartition r s) :
    SimpleGraph (Quotient (fuzzyCompleteBipartiteSetoid p A)) :=
  contractGraph (decoratedCompleteBipartite p r) (fuzzyCompleteBipartiteSetoid p A)

/-- Canonical vertex bijection
`Quotient (fuzzyCompleteBipartiteSetoid p A) ≃ Fin p ⊕ Fin r ⊕ Fin s`. -/
noncomputable def fuzzyCompleteBipartiteVertexEquiv (p : ℕ) {r s : ℕ} (A : SPartition r s) :
    Quotient (fuzzyCompleteBipartiteSetoid p A) ≃ Fin p ⊕ Fin r ⊕ Fin s :=
  Equiv.ofBijective (Quotient.lift (fuzzyCompleteBipartiteProj p A) fun _ _ h ↦ h)
    ⟨fun q₁ q₂ h ↦ Quotient.inductionOn₂ q₁ q₂ (fun _ _ h' ↦ Quotient.sound h') h,
      fun y ↦ let ⟨x, hx⟩ := fuzzyCompleteBipartiteProj_surjective p A y; ⟨Quotient.mk _ x, hx⟩⟩

noncomputable instance instFintypeQuotientFuzzyCompleteBipartiteSetoid (p : ℕ) {r s : ℕ}
    (A : SPartition r s) : Fintype (Quotient (fuzzyCompleteBipartiteSetoid p A)) :=
  Fintype.ofEquiv (Fin p ⊕ Fin r ⊕ Fin s) (fuzzyCompleteBipartiteVertexEquiv p A).symm

noncomputable instance instDecidableEqQuotientFuzzyCompleteBipartiteSetoid (p : ℕ) {r s : ℕ}
    (A : SPartition r s) : DecidableEq (Quotient (fuzzyCompleteBipartiteSetoid p A)) :=
  Classical.decEq _

noncomputable instance instDecidableRelFuzzyCompleteBipartiteAdj (p r : ℕ) {s : ℕ}
    (A : SPartition r s) : DecidableRel (fuzzyCompleteBipartite p r A).Adj :=
  Classical.decRel _

lemma fuzzyCompleteBipartiteVertexEquiv_mk (p : ℕ) {r s : ℕ} (A : SPartition r s)
    (x : (Σ i : Fin 2, Fin (![p, r] i)) ⊕ Fin r) :
    fuzzyCompleteBipartiteVertexEquiv p A (Quotient.mk (fuzzyCompleteBipartiteSetoid p A) x) =
      fuzzyCompleteBipartiteProj p A x := rfl

lemma isAdmissibleContraction_fuzzyCompleteBipartiteSetoid (p : ℕ) {r s : ℕ}
    (A : SPartition r s) :
    IsAdmissibleContraction (decoratedCompleteBipartite p r)
      (fuzzyCompleteBipartiteSetoid p A) := by
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i ↦ by fin_cases i <;> simp
  rw [isAdmissibleContraction_def, SimpleGraph.isSimpleContraction_iff]
  refine ⟨?_, ?_⟩
  · intro x y hrel hadj
    have hrel' : fuzzyCompleteBipartiteProj p A x = fuzzyCompleteBipartiteProj p A y := hrel
    clear hrel
    rcases x with ⟨ix, i⟩ | j <;> rcases y with ⟨iy, k⟩ | l
    · rcases hfin2 ix with rfl | rfl <;> rcases hfin2 iy with rfl | rfl <;>
        simp only [fuzzyCompleteBipartiteProj, decoratedCompleteBipartite,
          attachPendantsBy_adj_inl_inl, completeMultipartiteGraphFin_adj,
          Sum.inr.injEq, reduceCtorEq] at *
      · exact hadj rfl
      · exact hadj rfl
    · rcases hfin2 ix with rfl | rfl <;>
        simp only [fuzzyCompleteBipartiteProj, Sum.inr.injEq, reduceCtorEq] at hrel'
    · rcases hfin2 iy with rfl | rfl <;>
        simp only [fuzzyCompleteBipartiteProj, Sum.inr.injEq, reduceCtorEq] at hrel'
    · exact attachPendantsBy_adj_inr_inr hadj
  · intro u₁ v₁ u₂ v₂ hadj₁ hadj₂ hu hv
    have hu' : fuzzyCompleteBipartiteProj p A u₁ = fuzzyCompleteBipartiteProj p A u₂ := hu
    have hv' : fuzzyCompleteBipartiteProj p A v₁ = fuzzyCompleteBipartiteProj p A v₂ := hv
    clear hu hv
    rcases u₁ with ⟨iu₁_idx, iu₁⟩ | ju₁ <;>
      rcases v₁ with ⟨iv₁_idx, iv₁⟩ | jv₁ <;>
      rcases u₂ with ⟨iu₂_idx, iu₂⟩ | ju₂ <;>
      rcases v₂ with ⟨iv₂_idx, iv₂⟩ | jv₂
    all_goals try rcases hfin2 iu₁_idx with rfl | rfl
    all_goals try rcases hfin2 iv₁_idx with rfl | rfl
    all_goals try rcases hfin2 iu₂_idx with rfl | rfl
    all_goals try rcases hfin2 iv₂_idx with rfl | rfl
    all_goals
      simp only [fuzzyCompleteBipartiteProj, decoratedCompleteBipartite,
        attachPendantsBy_adj_inl_inl, attachPendantsBy_adj_inl_inr,
        attachPendantsBy_adj_inr_inl, attachPendantsBy_adj_inr_inr,
        completeMultipartiteGraphFin_adj,
        Sum.inl.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq,
        Fin.ext_iff, ne_self_iff_false, reduceCtorEq, true_and] at *
    · cases Sum.inl.inj hu'; cases Sum.inl.inj hv'; exact ⟨rfl, rfl⟩
    · cases Sum.inl.inj hu'; cases Sum.inl.inj hv'; exact ⟨rfl, rfl⟩
    · exact absurd (congrArg Sigma.fst hadj₁) Fin.zero_ne_one
    · cases Sum.inl.inj hu'; cases hadj₁; cases hadj₂; exact ⟨rfl, rfl⟩
    · exact absurd (congrArg Sigma.fst hadj₁).symm Fin.zero_ne_one
    · cases Sum.inl.inj hv'; cases hadj₁; cases hadj₂; exact ⟨rfl, rfl⟩

/-- Explicit simple graph model on `Fin p ⊕ Fin r ⊕ Fin s` isomorphic to
`fuzzyCompleteBipartite p r A`. -/
def fuzzyCompleteBipartiteExplicit (p : ℕ) {r s : ℕ} (A : SPartition r s) :
    SimpleGraph (Fin p ⊕ Fin r ⊕ Fin s) where
  Adj | .inl _, .inr (.inl _) => True
      | .inr (.inl _), .inl _ => True
      | .inr (.inl j), .inr (.inr k) => A.blockMap j = k
      | .inr (.inr k), .inr (.inl j) => A.blockMap j = k
      | _, _ => False
  symm.symm | .inl _, .inl _ => id
            | .inl _, .inr (.inl _) => id
            | .inl _, .inr (.inr _) => id
            | .inr (.inl _), .inl _ => id
            | .inr (.inl _), .inr (.inl _) => id
            | .inr (.inl _), .inr (.inr _) => id
            | .inr (.inr _), .inl _ => id
            | .inr (.inr _), .inr (.inl _) => id
            | .inr (.inr _), .inr (.inr _) => id
  loopless.irrefl | .inl _ => id | .inr (.inl _) => id | .inr (.inr _) => id

instance instDecidableRelFuzzyCompleteBipartiteExplicitAdj (p : ℕ) {r s : ℕ} (A : SPartition r s) :
    DecidableRel (fuzzyCompleteBipartiteExplicit p A).Adj
  | .inl _, .inl _ => instDecidableFalse
  | .inl _, .inr (.inl _) => instDecidableTrue
  | .inl _, .inr (.inr _) => instDecidableFalse
  | .inr (.inl _), .inl _ => instDecidableTrue
  | .inr (.inl _), .inr (.inl _) => instDecidableFalse
  | .inr (.inl j), .inr (.inr k) => inferInstanceAs (Decidable (A.blockMap j = k))
  | .inr (.inr _), .inl _ => instDecidableFalse
  | .inr (.inr k), .inr (.inl j) => inferInstanceAs (Decidable (A.blockMap j = k))
  | .inr (.inr _), .inr (.inr _) => instDecidableFalse

private lemma fuzzyCompleteBipartite_adj_iff (p : ℕ) {r s : ℕ} (A : SPartition r s)
    (q₁ q₂ : Quotient (fuzzyCompleteBipartiteSetoid p A)) :
    (fuzzyCompleteBipartiteExplicit p A).Adj
        (fuzzyCompleteBipartiteVertexEquiv p A q₁)
        (fuzzyCompleteBipartiteVertexEquiv p A q₂) ↔
      (fuzzyCompleteBipartite p r A).Adj q₁ q₂ := by
  classical
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i ↦ by fin_cases i <;> simp
  induction q₁ using Quotient.inductionOn with | _ x =>
  induction q₂ using Quotient.inductionOn with | _ y =>
  simp only [fuzzyCompleteBipartiteVertexEquiv_mk, fuzzyCompleteBipartite, contractGraph_def,
    contractVertices_adj]
  refine ⟨?_, ?_⟩
  · intro hadj
    rcases x with ⟨ix, i⟩ | j <;> rcases y with ⟨iy, k⟩ | l
    · (revert hadj
       rcases hfin2 ix with rfl | rfl <;> rcases hfin2 iy with rfl | rfl <;> intro hadj
       all_goals simp only [fuzzyCompleteBipartiteProj, fuzzyCompleteBipartiteExplicit] at hadj
       · refine ⟨(fun h ↦ nomatch Quotient.exact h), .inl ⟨0, i⟩, .inl ⟨1, k⟩, rfl, rfl, ?_⟩
         simp [decoratedCompleteBipartite, attachPendantsBy_adj_inl_inl]
       · refine ⟨(fun h ↦ nomatch Quotient.exact h), .inl ⟨1, i⟩, .inl ⟨0, k⟩, rfl, rfl, ?_⟩
         simp [decoratedCompleteBipartite, attachPendantsBy_adj_inl_inl])
    · (revert hadj
       rcases hfin2 ix with rfl | rfl <;> intro hadj
       all_goals simp only [fuzzyCompleteBipartiteProj, fuzzyCompleteBipartiteExplicit] at hadj
       exact ⟨(fun h ↦ nomatch Quotient.exact h), .inl ⟨1, i⟩, .inr i,
         rfl, Quotient.sound (show fuzzyCompleteBipartiteSetoid p A _ _ from
           congrArg (Sum.inr ∘ Sum.inr) hadj), rfl⟩)
    · (revert hadj
       rcases hfin2 iy with rfl | rfl <;> intro hadj
       all_goals simp only [fuzzyCompleteBipartiteProj, fuzzyCompleteBipartiteExplicit] at hadj
       exact ⟨(fun h ↦ nomatch Quotient.exact h), .inr k, .inl ⟨1, k⟩,
         Quotient.sound (show fuzzyCompleteBipartiteSetoid p A _ _ from
           congrArg (Sum.inr ∘ Sum.inr) hadj), rfl, rfl⟩)
    · simp only [fuzzyCompleteBipartiteProj, fuzzyCompleteBipartiteExplicit] at hadj
  · rintro ⟨_, x', y', hx', hy', hadj⟩
    have hx_eq : fuzzyCompleteBipartiteProj p A x' = fuzzyCompleteBipartiteProj p A x :=
      Quotient.exact hx'
    have hy_eq : fuzzyCompleteBipartiteProj p A y' = fuzzyCompleteBipartiteProj p A y :=
      Quotient.exact hy'
    rw [← hx_eq, ← hy_eq]
    rcases x' with ⟨ix, i⟩ | j <;> rcases y' with ⟨iy, k⟩ | l
    · (revert hadj
       rcases hfin2 ix with rfl | rfl <;> rcases hfin2 iy with rfl | rfl <;> intro hadj
       all_goals simp only [decoratedCompleteBipartite, attachPendantsBy_adj_inl_inl,
         completeMultipartiteGraphFin_adj] at hadj
       · exact absurd rfl hadj
       · trivial
       · trivial
       · exact absurd rfl hadj)
    · (revert hadj
       rcases hfin2 ix with rfl | rfl <;> intro hadj
       all_goals simp only [decoratedCompleteBipartite, attachPendantsBy_adj_inl_inr] at hadj
       · cases hadj
       · cases hadj; rfl)
    · (revert hadj
       rcases hfin2 iy with rfl | rfl <;> intro hadj
       all_goals simp only [decoratedCompleteBipartite, attachPendantsBy_adj_inr_inl] at hadj
       · cases hadj
       · cases hadj; rfl)
    · exact False.elim (attachPendantsBy_adj_inr_inr hadj)

lemma fuzzyCompleteBipartite_isIso_explicit (p : ℕ) {r s : ℕ} (A : SPartition r s) :
    Nonempty (fuzzyCompleteBipartite p r A ≃g fuzzyCompleteBipartiteExplicit p A) :=
  ⟨{ toEquiv := fuzzyCompleteBipartiteVertexEquiv p A
     map_rel_iff' := fun {q₁ q₂} ↦ fuzzyCompleteBipartite_adj_iff p A q₁ q₂ }⟩

lemma isBipartite_fuzzyCompleteBipartite (p r : ℕ) {s : ℕ} (A : SPartition r s) :
    (fuzzyCompleteBipartite p r A).IsBipartite := by
  obtain ⟨φ⟩ := fuzzyCompleteBipartite_isIso_explicit p A
  let c : (Fin p ⊕ Fin r ⊕ Fin s) → Fin 2
    | .inl _ => 0
    | .inr (.inl _) => 1
    | .inr (.inr _) => 0
  refine ⟨Coloring.mk (fun q ↦ c (φ q)) fun {q₁ q₂} hadj ↦ ?_⟩
  have h := φ.map_rel_iff.mpr hadj
  rcases hq1 : φ q₁ with i₁ | (j₁ | k₁) <;> rcases hq2 : φ q₂ with i₂ | (j₂ | k₂) <;>
    rw [hq1, hq2] at h <;> simp [c, fuzzyCompleteBipartiteExplicit] at h ⊢

lemma degree_fuzzyCompleteBipartiteExplicit_inl (p : ℕ) {r s : ℕ} (A : SPartition r s)
    (i : Fin p) : (fuzzyCompleteBipartiteExplicit p A).degree (Sum.inl i) = r := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hnf : (fuzzyCompleteBipartiteExplicit p A).neighborFinset (Sum.inl i) =
      Finset.univ.image (fun j : Fin r ↦ (Sum.inr (Sum.inl j) : Fin p ⊕ Fin r ⊕ Fin s)) := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    rcases x with i' | (j | k) <;> simp [fuzzyCompleteBipartiteExplicit]
  rw [hnf, Finset.card_image_of_injective _ fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h),
    Finset.card_fin]

lemma degree_fuzzyCompleteBipartiteExplicit_inr_inl (p : ℕ) {r s : ℕ} (A : SPartition r s)
    (j : Fin r) : (fuzzyCompleteBipartiteExplicit p A).degree (Sum.inr (Sum.inl j)) = p + 1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let s₁ : Finset (Fin p ⊕ Fin r ⊕ Fin s) := Finset.univ.map Function.Embedding.inl
  let s₂ : Finset (Fin p ⊕ Fin r ⊕ Fin s) := {Sum.inr (Sum.inr (A.blockMap j))}
  have hnf : (fuzzyCompleteBipartiteExplicit p A).neighborFinset (Sum.inr (Sum.inl j)) =
      s₁ ∪ s₂ := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    rcases x with i | (j' | k) <;> simp [s₁, s₂, fuzzyCompleteBipartiteExplicit, eq_comm]
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
    simp only [s₁, Finset.mem_map] at h1
    obtain ⟨_, _, rfl⟩ := h1; simp only [s₂, Finset.mem_singleton] at h2; cases h2
  rw [hnf, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_fin,
    Finset.card_singleton]

lemma degree_fuzzyCompleteBipartiteExplicit_inr_inr (p : ℕ) {r s : ℕ} (A : SPartition r s)
    (k : Fin s) :
    (fuzzyCompleteBipartiteExplicit p A).degree (Sum.inr (Sum.inr k)) = A.part k := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← A.card_fiber_blockMap k]
  refine (Finset.card_bij
    (fun (j : Fin r) (_ : j ∈ Finset.univ.filter fun j ↦ A.blockMap j = k) ↦
      Sum.inr (Sum.inl j))
    (fun j hj ↦ by
      rw [SimpleGraph.mem_neighborFinset]
      simpa [fuzzyCompleteBipartiteExplicit] using (Finset.mem_filter.mp hj).2)
    (fun _ _ _ _ h ↦ Sum.inl.inj (Sum.inr.inj h))
    (fun x hx ↦ by
      rw [SimpleGraph.mem_neighborFinset] at hx
      rcases x with _ | (j | _)
      · simp [fuzzyCompleteBipartiteExplicit] at hx
      · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
      · simp [fuzzyCompleteBipartiteExplicit] at hx)).symm

lemma graphOrder_fuzzyCompleteBipartite (p r : ℕ) {s : ℕ} (A : SPartition r s) :
    graphOrder (fuzzyCompleteBipartite p r A) = p + r + s := by
  rw [graphOrder_def, Fintype.card_congr (fuzzyCompleteBipartiteVertexEquiv p A),
    Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    add_assoc]

lemma hasNoIsolatedVertices_decoratedCompleteBipartite {p r : ℕ} (hr : 1 ≤ r) :
    HasNoIsolatedVertices (decoratedCompleteBipartite p r) := by
  intro v; rcases v with ⟨⟨_ | _ | _, hv⟩, k⟩ | j
  · exact hr.trans_eq (degree_pendantCompleteBipartite_inl_zero p r k).symm
  · exact (Nat.succ_pos p).trans_eq (degree_pendantCompleteBipartite_inl_one p r k).symm
  · omega
  · rw [degree_pendantCompleteBipartite_inr]; exact Nat.one_pos

lemma hasNoIsolatedVertices_fuzzyCompleteBipartite {p r s : ℕ} (hr : 1 ≤ r) (A : SPartition r s) :
    HasNoIsolatedVertices (fuzzyCompleteBipartite p r A) := by
  intro q
  convert (isAdmissibleContraction_fuzzyCompleteBipartiteSetoid p A).degree_pos_contractVertices
    (hasNoIsolatedVertices_decoratedCompleteBipartite hr) q
  exact rfl

lemma connected_fuzzyCompleteBipartite {p r s : ℕ} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (A : SPartition r s) : (fuzzyCompleteBipartite p r A).Connected := by
  obtain ⟨φ⟩ := fuzzyCompleteBipartite_isIso_explicit p A
  let v₀ : Fin p ⊕ Fin r ⊕ Fin s := .inl ⟨0, hp⟩
  let j₀ : Fin r := ⟨0, hr⟩
  have hreach : ∀ x : Fin p ⊕ Fin r ⊕ Fin s,
      (fuzzyCompleteBipartiteExplicit p A).Reachable v₀ x := by
    have h_inr_inl : ∀ j : Fin r,
        (fuzzyCompleteBipartiteExplicit p A).Reachable v₀ (.inr (.inl j)) :=
      fun j ↦ SimpleGraph.Adj.reachable (by simp [v₀, fuzzyCompleteBipartiteExplicit])
    rintro (i | (j | k))
    · exact (h_inr_inl j₀).trans
        (SimpleGraph.Adj.reachable (by simp [fuzzyCompleteBipartiteExplicit]))
    · exact h_inr_inl j
    · obtain ⟨j, hj⟩ := A.blockMap_surjective k
      exact (h_inr_inl j).trans
        (SimpleGraph.Adj.reachable (by simp [fuzzyCompleteBipartiteExplicit, hj]))
  have : Nonempty (Quotient (fuzzyCompleteBipartiteSetoid p A)) := ⟨φ.symm v₀⟩
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have hu : (fuzzyCompleteBipartite p r A).Reachable (φ.symm v₀) u := by
    obtain ⟨w⟩ := hreach (φ u)
    simpa using (w.map φ.symm.toHom).reachable
  have hv : (fuzzyCompleteBipartite p r A).Reachable (φ.symm v₀) v := by
    obtain ⟨w⟩ := hreach (φ v)
    simpa using (w.map φ.symm.toHom).reachable
  exact hu.symm.trans hv

lemma card_edgeFinset_fuzzyCompleteBipartite (p r : ℕ) {s : ℕ} (A : SPartition r s) :
    #(fuzzyCompleteBipartite p r A).edgeFinset = #(decoratedCompleteBipartite p r).edgeFinset := by
  classical
  rw [← (isAdmissibleContraction_fuzzyCompleteBipartiteSetoid p A).card_edgeFinset_contractVertices]
  congr 1
  ext e
  rcases e with ⟨u, v⟩
  simp only [SimpleGraph.mem_edgeFinset]
  rfl

/-- Degree multiset of `\widehat{K}_{p,r}(A)` equals
`Multiset.replicate p r + Multiset.replicate r (p + 1) + A.multiset`. -/
theorem degree_multiset_fuzzyCompleteBipartite (p r : ℕ) {s : ℕ} (A : SPartition r s) :
    (Finset.univ.val.map fun v ↦ (fuzzyCompleteBipartite p r A).degree v) =
      Multiset.replicate p r + Multiset.replicate r (p + 1) + A.multiset := by
  classical
  obtain ⟨φ⟩ := fuzzyCompleteBipartite_isIso_explicit p A
  have hmap : (Finset.univ.val.map fun v ↦ (fuzzyCompleteBipartite p r A).degree v) =
      (Finset.univ.val.map fun v ↦ (fuzzyCompleteBipartiteExplicit p A).degree v) := by
    have huniv : (Finset.univ : Finset (Fin p ⊕ Fin r ⊕ Fin s)).val = Finset.univ.val.map φ := by
      have hm : (Finset.univ.map φ.toEquiv.toEmbedding : Finset (Fin p ⊕ Fin r ⊕ Fin s)) =
          Finset.univ :=
        Finset.eq_univ_of_forall fun w ↦ Finset.mem_map.mpr
          ⟨φ.symm w, Finset.mem_univ _, φ.apply_symm_apply w⟩
      exact (congrArg Finset.val hm).symm
    rw [huniv, Multiset.map_map]
    exact Multiset.map_congr rfl fun v _ ↦ (φ.degree_eq v).symm
  have huniv_sum : ∀ (α β : Type) [Fintype α] [Fintype β],
      (Finset.univ : Finset (α ⊕ β)).val =
        Finset.univ.val.map Sum.inl + Finset.univ.val.map Sum.inr := by
    intro α β _ _
    have h : (Finset.univ : Finset (α ⊕ β)) =
        (Finset.univ.map Function.Embedding.inl).disjUnion
          (Finset.univ.map Function.Embedding.inr)
          (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
            rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
            rcases Finset.mem_map.mp h2 with ⟨_, _, h⟩; cases h) := by
      ext (a | b) <;> simp
    rw [h, Finset.disjUnion_val, Finset.map_val, Finset.map_val]
    rfl
  have hrep : ∀ (n c : ℕ), Multiset.map (fun _ : Fin n ↦ c) Finset.univ.val =
      Multiset.replicate n c := fun n c ↦ by
    rw [Finset.val_univ_fin, Multiset.map_coe, List.map_const', List.length_finRange,
      Multiset.coe_replicate]
  rw [hmap, huniv_sum (Fin p) (Fin r ⊕ Fin s), Multiset.map_add,
    huniv_sum (Fin r) (Fin s), Multiset.map_add, Multiset.map_add, ← add_assoc]
  congr 1
  · congr 1
    · simp only [Multiset.map_map, Function.comp_apply, degree_fuzzyCompleteBipartiteExplicit_inl]
      exact hrep p r
    · simp only [Multiset.map_map, Function.comp_apply,
        degree_fuzzyCompleteBipartiteExplicit_inr_inl]
      exact hrep r (p + 1)
  · simp only [Multiset.map_map, Function.comp_apply, degree_fuzzyCompleteBipartiteExplicit_inr_inr]
    exact A.map_part_eq_multiset

lemma degreeList_fuzzyCompleteBipartite_ne_of_ne (p r : ℕ) {s : ℕ} {A B : SPartition r s}
    (hne : A ≠ B) :
    degreeList (fuzzyCompleteBipartite p r A) ≠ degreeList (fuzzyCompleteBipartite p r B) := by
  intro heq
  have hmult : (Finset.univ.val.map fun v ↦ (fuzzyCompleteBipartite p r A).degree v) =
      (Finset.univ.val.map fun v ↦ (fuzzyCompleteBipartite p r B).degree v) := by
    rw [← coe_degreeList, ← coe_degreeList, heq]
  rw [degree_multiset_fuzzyCompleteBipartite, degree_multiset_fuzzyCompleteBipartite] at hmult
  exact hne (SPartition.ext (add_left_cancel hmult))

/-! ### 4.2.1 Second Contraction `\widehat{K}_{p,r}(A) → K_{p+1,r}` and Spectral Determination -/

/-- Projection collapsing all `s` contracted pendant vertices of `\widehat{K}_{p,r}(A)` into a
single vertex `(0, p)` of `K_{p+1,r}`. -/
noncomputable def fuzzyCompleteBipartiteToApex (p : ℕ) {r s : ℕ} (A : SPartition r s) :
    Quotient (fuzzyCompleteBipartiteSetoid p A) → Σ i : Fin 2, Fin (![p + 1, r] i) :=
  fun q ↦ match fuzzyCompleteBipartiteVertexEquiv p A q with
    | .inl i => ⟨0, ⟨i.1, Nat.lt_succ_of_lt i.2⟩⟩
    | .inr (.inl j) => ⟨1, j⟩
    | .inr (.inr _) => ⟨0, ⟨p, Nat.lt_succ_self p⟩⟩

lemma fuzzyCompleteBipartiteToApex_surjective (p : ℕ) {r s : ℕ} (hs : 1 ≤ s) (A : SPartition r s) :
    Function.Surjective (fuzzyCompleteBipartiteToApex p A) := by
  rintro ⟨⟨_ | _ | _, hi⟩, idx⟩
  · by_cases hlt : idx.1 < p
    · refine ⟨(fuzzyCompleteBipartiteVertexEquiv p A).symm (.inl ⟨idx.1, hlt⟩), ?_⟩
      simp only [fuzzyCompleteBipartiteToApex, Equiv.apply_symm_apply]
      ext <;> rfl
    · refine ⟨(fuzzyCompleteBipartiteVertexEquiv p A).symm (.inr (.inr ⟨0, hs⟩)), ?_⟩
      simp only [fuzzyCompleteBipartiteToApex, Equiv.apply_symm_apply]
      have hidx : idx.1 < ![p + 1, r] 0 := idx.2
      simp only [Matrix.cons_val_zero] at hidx
      exact Sigma.ext rfl (heq_of_eq (Fin.ext
        (Nat.le_antisymm (Nat.le_of_lt_succ hidx) (Nat.not_lt.mp hlt)).symm))
  · refine ⟨(fuzzyCompleteBipartiteVertexEquiv p A).symm (.inr (.inl idx)), ?_⟩
    simp [fuzzyCompleteBipartiteToApex]
  · omega

/-- Equivalence relation identifying the `s` contracted pendant vertices of
`\widehat{K}_{p,r}(A)`. -/
noncomputable def fuzzyCompleteBipartiteApexSetoid (p : ℕ) {r s : ℕ} (A : SPartition r s) :
    Setoid (Quotient (fuzzyCompleteBipartiteSetoid p A)) :=
  Setoid.ker (fuzzyCompleteBipartiteToApex p A)

noncomputable instance instFintypeQuotientFuzzyCompleteBipartiteApexSetoid (p : ℕ) {r s : ℕ}
    (A : SPartition r s) : Fintype (Quotient (fuzzyCompleteBipartiteApexSetoid p A)) := by
  classical
  exact Quotient.fintype (fuzzyCompleteBipartiteApexSetoid p A)

noncomputable instance instDecidableEqQuotientFuzzyCompleteBipartiteApexSetoid (p : ℕ) {r s : ℕ}
    (A : SPartition r s) : DecidableEq (Quotient (fuzzyCompleteBipartiteApexSetoid p A)) :=
  Classical.decEq _

lemma isAdmissibleContraction_fuzzyCompleteBipartiteApexSetoid (p : ℕ) {r s : ℕ}
    (A : SPartition r s) :
    IsAdmissibleContraction (fuzzyCompleteBipartite p r A)
      (fuzzyCompleteBipartiteApexSetoid p A) := by
  classical
  rw [isAdmissibleContraction_def, SimpleGraph.isSimpleContraction_iff]
  refine ⟨?_, ?_⟩
  · intro q₁ q₂ hrel hadj
    have h1 : fuzzyCompleteBipartiteToApex p A q₁ = fuzzyCompleteBipartiteToApex p A q₂ := hrel
    have hadj_exp := (fuzzyCompleteBipartite_adj_iff p A q₁ q₂).mpr hadj
    dsimp only [fuzzyCompleteBipartiteToApex] at h1
    rcases hq1 : fuzzyCompleteBipartiteVertexEquiv p A q₁ with i₁ | (j₁ | k₁) <;>
      rcases hq2 : fuzzyCompleteBipartiteVertexEquiv p A q₂ with i₂ | (j₂ | k₂) <;>
      rw [hq1, hq2] at h1 hadj_exp
    all_goals first | exact False.elim hadj_exp | cases h1
  · intro u₁ v₁ u₂ v₂ hadj₁ hadj₂ hu hv
    have he₁ := (fuzzyCompleteBipartite_adj_iff p A u₁ v₁).mpr hadj₁
    have he₂ := (fuzzyCompleteBipartite_adj_iff p A u₂ v₂).mpr hadj₂
    have hu' : fuzzyCompleteBipartiteToApex p A u₁ = fuzzyCompleteBipartiteToApex p A u₂ := hu
    have hv' : fuzzyCompleteBipartiteToApex p A v₁ = fuzzyCompleteBipartiteToApex p A v₂ := hv
    dsimp only [fuzzyCompleteBipartiteToApex] at hu' hv'
    rcases h_u1 : fuzzyCompleteBipartiteVertexEquiv p A u₁ with i₁ | (j₁ | k₁) <;>
      rcases h_v1 : fuzzyCompleteBipartiteVertexEquiv p A v₁ with i₂ | (j₂ | k₂) <;>
      rcases h_u2 : fuzzyCompleteBipartiteVertexEquiv p A u₂ with i₃ | (j₃ | k₃) <;>
      rcases h_v2 : fuzzyCompleteBipartiteVertexEquiv p A v₂ with i₄ | (j₄ | k₄)
    all_goals
      rw [h_u1, h_v1] at he₁
      rw [h_u2, h_v2] at he₂
      rw [h_u1, h_u2] at hu'
      rw [h_v1, h_v2] at hv'
      dsimp only at hu' hv'
    all_goals try first
      | exact False.elim he₁
      | exact False.elim he₂
      | (have := Fin.ext_iff.mp (congrArg Sigma.fst hu'); dsimp at this; omega)
      | (have := Fin.ext_iff.mp (congrArg Sigma.fst hv'); dsimp at this; omega)
      | (have := Fin.ext_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp hu').2); dsimp at this;
         first | omega | (have := i₁.isLt; omega) | (have := i₃.isLt; omega))
      | (have := Fin.ext_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp hv').2); dsimp at this;
         first | omega | (have := i₂.isLt; omega) | (have := i₄.isLt; omega))
    · have hi13 : i₁ = i₃ := Fin.ext (congrArg (fun x ↦ x.2.1) hu')
      have hj24 : j₂ = j₄ := eq_of_heq (Sigma.mk.inj_iff.mp hv').2
      subst hi13 hj24
      exact ⟨(fuzzyCompleteBipartiteVertexEquiv p A).injective (h_u1.trans h_u2.symm),
        (fuzzyCompleteBipartiteVertexEquiv p A).injective (h_v1.trans h_v2.symm)⟩
    · have hj13 : j₁ = j₃ := eq_of_heq (Sigma.mk.inj_iff.mp hu').2
      have hi24 : i₂ = i₄ := Fin.ext (congrArg (fun x ↦ x.2.1) hv')
      subst hj13 hi24
      exact ⟨(fuzzyCompleteBipartiteVertexEquiv p A).injective (h_u1.trans h_u2.symm),
        (fuzzyCompleteBipartiteVertexEquiv p A).injective (h_v1.trans h_v2.symm)⟩
    · have hj13 : j₁ = j₃ := eq_of_heq (Sigma.mk.inj_iff.mp hu').2
      subst hj13
      change A.blockMap j₁ = k₂ at he₁
      change A.blockMap j₁ = k₄ at he₂
      subst he₁ he₂
      exact ⟨(fuzzyCompleteBipartiteVertexEquiv p A).injective (h_u1.trans h_u2.symm),
        (fuzzyCompleteBipartiteVertexEquiv p A).injective (h_v1.trans h_v2.symm)⟩
    · have hj24 : j₂ = j₄ := eq_of_heq (Sigma.mk.inj_iff.mp hv').2
      subst hj24
      change A.blockMap j₂ = k₁ at he₁
      change A.blockMap j₂ = k₃ at he₂
      subst he₁ he₂
      exact ⟨(fuzzyCompleteBipartiteVertexEquiv p A).injective (h_u1.trans h_u2.symm),
        (fuzzyCompleteBipartiteVertexEquiv p A).injective (h_v1.trans h_v2.symm)⟩

lemma contractGraph_fuzzyCompleteBipartiteApexSetoid_iso_completeBipartite (p : ℕ) {r s : ℕ}
    (hs : 1 ≤ s) (A : SPartition r s) :
    Nonempty (contractGraph (fuzzyCompleteBipartite p r A)
      (fuzzyCompleteBipartiteApexSetoid p A) ≃g completeBipartiteGraph (p + 1) r) := by
  classical
  let e : Quotient (fuzzyCompleteBipartiteApexSetoid p A) ≃
      Σ i : Fin 2, Fin (![p + 1, r] i) :=
    Equiv.ofBijective (Quotient.lift (fuzzyCompleteBipartiteToApex p A) fun _ _ h ↦ h)
      ⟨fun q₁ q₂ h ↦ Quotient.inductionOn₂ q₁ q₂ (fun _ _ h' ↦ Quotient.sound h') h,
        fun y ↦ let ⟨x, hx⟩ := fuzzyCompleteBipartiteToApex_surjective p hs A y;
          ⟨Quotient.mk _ x, hx⟩⟩
  refine ⟨{ toEquiv := e, map_rel_iff' := fun {c₁ c₂} ↦ ?_ }⟩
  induction c₁ using Quotient.inductionOn with | _ q₁ =>
  induction c₂ using Quotient.inductionOn with | _ q₂ =>
  have he_mk : ∀ q, e (Quotient.mk (fuzzyCompleteBipartiteApexSetoid p A) q) =
      fuzzyCompleteBipartiteToApex p A q := fun _ ↦ rfl
  simp only [he_mk, contractGraph_def, contractVertices_adj, completeBipartiteGraph,
    completeMultipartiteGraphFin_adj]
  refine ⟨?_, ?_⟩
  · intro hne
    have hq_ne : Quotient.mk (fuzzyCompleteBipartiteApexSetoid p A) q₁ ≠
        Quotient.mk (fuzzyCompleteBipartiteApexSetoid p A) q₂ :=
      fun h ↦ hne (congrArg Sigma.fst (Quotient.exact h))
    refine ⟨hq_ne, ?_⟩
    dsimp only [fuzzyCompleteBipartiteToApex] at hne
    rcases h1 : fuzzyCompleteBipartiteVertexEquiv p A q₁ with i₁ | (j₁ | k₁) <;>
      rcases h2 : fuzzyCompleteBipartiteVertexEquiv p A q₂ with i₂ | (j₂ | k₂)
    all_goals try (exfalso; apply hne; simp [h1, h2]; done)
    · refine ⟨q₁, q₂, rfl, rfl, (fuzzyCompleteBipartite_adj_iff p A q₁ q₂).mp ?_⟩
      rw [h1, h2]; trivial
    · refine ⟨q₁, q₂, rfl, rfl, (fuzzyCompleteBipartite_adj_iff p A q₁ q₂).mp ?_⟩
      rw [h1, h2]; trivial
    · let q_r := (fuzzyCompleteBipartiteVertexEquiv p A).symm (.inr (.inl j₁))
      let q_p := (fuzzyCompleteBipartiteVertexEquiv p A).symm (.inr (.inr (A.blockMap j₁)))
      refine ⟨q_r, q_p, Quotient.sound ?_, Quotient.sound ?_,
        (fuzzyCompleteBipartite_adj_iff p A q_r q_p).mp ?_⟩
      · change fuzzyCompleteBipartiteToApex p A q_r = fuzzyCompleteBipartiteToApex p A q₁
        simp [q_r, fuzzyCompleteBipartiteToApex, h1]
      · change fuzzyCompleteBipartiteToApex p A q_p = fuzzyCompleteBipartiteToApex p A q₂
        simp [q_p, fuzzyCompleteBipartiteToApex, h2]
      · simp [q_r, q_p, fuzzyCompleteBipartiteExplicit]
    · let q_p := (fuzzyCompleteBipartiteVertexEquiv p A).symm (.inr (.inr (A.blockMap j₂)))
      let q_r := (fuzzyCompleteBipartiteVertexEquiv p A).symm (.inr (.inl j₂))
      refine ⟨q_p, q_r, Quotient.sound ?_, Quotient.sound ?_,
        (fuzzyCompleteBipartite_adj_iff p A q_p q_r).mp ?_⟩
      · change fuzzyCompleteBipartiteToApex p A q_p = fuzzyCompleteBipartiteToApex p A q₁
        simp [q_p, fuzzyCompleteBipartiteToApex, h1]
      · change fuzzyCompleteBipartiteToApex p A q_r = fuzzyCompleteBipartiteToApex p A q₂
        simp [q_r, fuzzyCompleteBipartiteToApex, h2]
      · simp [q_p, q_r, fuzzyCompleteBipartiteExplicit]
  · rintro ⟨_, q₁', q₂', hq₁', hq₂', hadj⟩
    have h1 : fuzzyCompleteBipartiteToApex p A q₁' = fuzzyCompleteBipartiteToApex p A q₁ :=
      Quotient.exact hq₁'
    have h2 : fuzzyCompleteBipartiteToApex p A q₂' = fuzzyCompleteBipartiteToApex p A q₂ :=
      Quotient.exact hq₂'
    rw [← h1, ← h2]
    have hadj_exp := (fuzzyCompleteBipartite_adj_iff p A q₁' q₂').mpr hadj
    dsimp only [fuzzyCompleteBipartiteToApex]
    rcases h_u1 : fuzzyCompleteBipartiteVertexEquiv p A q₁' with i₁ | (j₁ | k₁) <;>
      rcases h_u2 : fuzzyCompleteBipartiteVertexEquiv p A q₂' with i₂ | (j₂ | k₂) <;>
      rw [h_u1, h_u2] at hadj_exp
    all_goals first | exact False.elim hadj_exp | simp

/-- Exact multiset spectrum of `\Delta_{\widehat{K}_{p,r}(A)}`. -/
theorem fuzzyCompleteBipartite_laplacianSpectrum_multiset {p r s : ℕ} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (A : SPartition r s) :
    ((laplacianSpectrum (fuzzyCompleteBipartite p r A) : List ℝ) : Multiset ℝ) =
      Multiset.replicate (s - 1) (1 - 1 / Real.sqrt ((p : ℝ) + 1)) +
        Multiset.replicate (s - 1) (1 + 1 / Real.sqrt ((p : ℝ) + 1)) +
        Multiset.replicate (p + r - s) 1 + {(0 : ℝ), 2} := by
  classical
  obtain ⟨hs1, hsr⟩ := A.one_le_of_pos (by omega : 0 < r)
  have hdegG : HasNoIsolatedVertices (fuzzyCompleteBipartite p r A) :=
    hasNoIsolatedVertices_fuzzyCompleteBipartite hr A
  have hbipG : (fuzzyCompleteBipartite p r A).IsBipartite :=
    isBipartite_fuzzyCompleteBipartite p r A
  obtain ⟨φ_apex⟩ := contractGraph_fuzzyCompleteBipartiteApexSetoid_iso_completeBipartite p hs1 A
  have hchar_apex :
      (contractGraph (fuzzyCompleteBipartite p r A)
        (fuzzyCompleteBipartiteApexSetoid p A)).normLapMatrix.charpoly =
        (completeBipartiteGraph (p + 1) r).normLapMatrix.charpoly :=
    φ_apex.charpoly_normLapMatrix_eq
  have hmult_apex : HasMultiplicityInSpec ({(1 : ℝ)} : Finset ℝ).val (p + r - 1)
      (contractGraph (fuzzyCompleteBipartite p r A) (fuzzyCompleteBipartiteApexSetoid p A)) := by
    rw [hasMultiplicityInSpec_def, coe_laplacianSpectrum_eq_roots_charpoly, hchar_apex,
      roots_charpoly_normLapMatrix_completeBipartiteFin (by omega : 1 ≤ p + 1) hr,
      show p + 1 + r - 2 = p + r - 1 by omega, Finset.singleton_val, Multiset.nsmul_singleton,
      add_comm]
    exact Multiset.le_add_left _ _
  have hshrink1 : shrinkingNumber (decoratedCompleteBipartite p r)
      (fuzzyCompleteBipartiteSetoid p A) = r - s := by
    rw [shrinkingNumber_def, Fintype.card_sum, Fintype.card_sigma, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fintype.card_congr (fuzzyCompleteBipartiteVertexEquiv p A),
      Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin]
    omega
  have hshrink2 : shrinkingNumber (fuzzyCompleteBipartite p r A)
      (fuzzyCompleteBipartiteApexSetoid p A) = s - 1 := by
    rw [shrinkingNumber_def, ← graphOrder_def, graphOrder_fuzzyCompleteBipartite,
      Fintype.card_congr φ_apex.toEquiv, Fintype.card_sigma, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fintype.card_fin, Fintype.card_fin]
    omega
  let m1 := 1 - 1 / Real.sqrt ((p : ℝ) + 1)
  let p1 := 1 + 1 / Real.sqrt ((p : ℝ) + 1)
  have hsq_pos : 0 < Real.sqrt ((p : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hsq_gt_one : 1 < Real.sqrt ((p : ℝ) + 1) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt ((p : ℝ) + 1) :=
        Real.sqrt_lt_sqrt zero_le_one (by linarith [show (1 : ℝ) ≤ p by exact_mod_cast hp])
  have hinv_pos : 0 < 1 / Real.sqrt ((p : ℝ) + 1) := one_div_pos.mpr hsq_pos
  have hinv_lt_one : 1 / Real.sqrt ((p : ℝ) + 1) < 1 := (div_lt_one hsq_pos).mpr hsq_gt_one
  have hm1_ne_p1 : m1 ≠ p1 := by dsimp only [m1, p1]; linarith
  have hm1_ne_one : m1 ≠ 1 := by dsimp only [m1]; linarith
  have hp1_ne_one : p1 ≠ 1 := by dsimp only [p1]; linarith
  have hm1_ne_zero : m1 ≠ 0 := by dsimp only [m1]; linarith
  have hm1_ne_two : m1 ≠ 2 := by dsimp only [m1]; linarith
  have hp1_ne_zero : p1 ≠ 0 := by dsimp only [p1]; linarith
  have hp1_ne_two : p1 ≠ 2 := by dsimp only [p1]; linarith
  have h0_ne_2 : (0 : ℝ) ≠ 2 := by norm_num
  have hpair_mp1 : ({m1, p1} : Finset ℝ).val = {m1} + {p1} := by
    simp [Finset.insert_val_of_notMem (Finset.notMem_singleton.mpr hm1_ne_p1)]
  have hpair_02 : ({(0 : ℝ), 2} : Finset ℝ).val = {(0 : ℝ)} + {(2 : ℝ)} := by
    simp [Finset.insert_val_of_notMem (Finset.notMem_singleton.mpr h0_ne_2)]
  have hneV : Nonempty (Quotient (fuzzyCompleteBipartiteSetoid p A)) :=
    ⟨(fuzzyCompleteBipartiteVertexEquiv p A).symm (.inl ⟨0, hp⟩)⟩
  have h0_mem : (0 : ℝ) ∈ laplacianSpectrum (fuzzyCompleteBipartite p r A) :=
    zero_mem_laplacianSpectrum (fuzzyCompleteBipartite p r A)
  have h2_mem : (2 : ℝ) ∈ laplacianSpectrum (fuzzyCompleteBipartite p r A) := by
    have h := (bipartite_mem_laplacianSpectrum_iff_two_sub (fuzzyCompleteBipartite p r A)
      hdegG hbipG 0).mp h0_mem
    simpa using h
  have hmult02 : HasMultiplicityInSpec ({(0 : ℝ), 2} : Finset ℝ).val 1
      (fuzzyCompleteBipartite p r A) := by
    rw [hasMultiplicityInSpec_def, one_smul, hpair_02, Multiset.le_iff_count]
    intro x
    rw [Multiset.count_add, Multiset.count_singleton, Multiset.count_singleton]
    split_ifs with hx0 hx2 hx2
    · subst hx0; norm_num at hx2
    · rw [add_zero]; exact Nat.one_le_iff_ne_zero.mpr (Multiset.count_ne_zero.mpr
        (Multiset.mem_coe.mpr (hx0 ▸ h0_mem)))
    · rw [zero_add]; exact Nat.one_le_iff_ne_zero.mpr (Multiset.count_ne_zero.mpr
        (Multiset.mem_coe.mpr (hx2 ▸ h2_mem)))
    · simp
  let W : Fin 3 → Type := fun j ↦ match j with
    | ⟨0, _⟩ => (Σ i : Fin 2, Fin (![p, r] i)) ⊕ Fin r
    | ⟨1, _⟩ => Quotient (fuzzyCompleteBipartiteApexSetoid p A)
    | ⟨2, _⟩ => Quotient (fuzzyCompleteBipartiteSetoid p A)
  let _ : ∀ j : Fin 3, Fintype (W j) := fun j ↦ match j with
    | ⟨0, _⟩ => inferInstance
    | ⟨1, _⟩ => inferInstance
    | ⟨2, _⟩ => inferInstance
  let _ : ∀ j : Fin 3, DecidableEq (W j) := fun j ↦ match j with
    | ⟨0, _⟩ => inferInstance
    | ⟨1, _⟩ => inferInstance
    | ⟨2, _⟩ => inferInstance
  let G_aux : ∀ j : Fin 3, SimpleGraph (W j) := fun j ↦ match j with
    | ⟨0, _⟩ => decoratedCompleteBipartite p r
    | ⟨1, _⟩ => contractGraph (fuzzyCompleteBipartite p r A) (fuzzyCompleteBipartiteApexSetoid p A)
    | ⟨2, _⟩ => fuzzyCompleteBipartite p r A
  let _ : ∀ j : Fin 3, DecidableRel (G_aux j).Adj := fun j ↦ match j with
    | ⟨0, _⟩ => inferInstance
    | ⟨1, _⟩ => inferInstance
    | ⟨2, _⟩ => inferInstance
  let Λ : Fin 3 → Finset ℝ := fun j ↦ match j with
    | ⟨0, _⟩ => {m1, p1}
    | ⟨1, _⟩ => {1}
    | ⟨2, _⟩ => {0, 2}
  let t' : Fin 3 → ℕ := fun j ↦ match j with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => s - 1 | ⟨2, _⟩ => 0
  let t'' : Fin 3 → ℕ := fun j ↦ match j with | ⟨0, _⟩ => r - s | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 0
  let mu : Fin 3 → ℕ := fun j ↦ match j with | ⟨0, _⟩ => r - 1 | ⟨1, _⟩ => p + r - 1 | ⟨2, _⟩ => 1
  have hbr : ∀ j : Fin 3, SpectralBracketing (G_aux j) (fuzzyCompleteBipartite p r A)
      (t' j) (t'' j) := by
    intro j; fin_cases j
    · dsimp only [G_aux, t', t'']
      rw [← hshrink1]
      exact contraction_spectralBracketing (decoratedCompleteBipartite p r)
        (fuzzyCompleteBipartiteSetoid p A)
        (hasNoIsolatedVertices_decoratedCompleteBipartite hr)
        (isAdmissibleContraction_fuzzyCompleteBipartiteSetoid p A)
    · dsimp only [G_aux, t', t'']
      rw [← hshrink2]
      exact contraction_spectralBracketing_symm (fuzzyCompleteBipartite p r A)
        (fuzzyCompleteBipartiteApexSetoid p A) hdegG
        (isAdmissibleContraction_fuzzyCompleteBipartiteApexSetoid p A)
    · exact ⟨spectralPreorder_refl _, spectralPreorder_refl _⟩
  have hmult : ∀ j : Fin 3, HasMultiplicityInSpec (Λ j).val (mu j) (G_aux j) := by
    intro j; fin_cases j
    · exact (decoratedCompleteBipartite_eigenvalues_multiplicity hp hr).1
    · exact hmult_apex
    · exact hmult02
  have hdisj : Pairwise (Disjoint on Λ) := by
    intro j₁ j₂ hne
    fin_cases j₁ <;> fin_cases j₂ <;> try exact (hne rfl).elim
    all_goals
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Λ, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2 <;>
        (dsimp only [m1, p1] at *; linarith)
  have hcard0 : (Λ 0).card = 2 := Finset.card_pair hm1_ne_p1
  have hcard1 : (Λ 1).card = 1 := Finset.card_singleton 1
  have hcard2 : (Λ 2).card = 2 := Finset.card_pair h0_ne_2
  have hcard : graphOrder (fuzzyCompleteBipartite p r A) =
      ∑ j : Fin 3, (mu j - (t' j + t'' j)) * (Λ j).card := by
    rw [graphOrder_fuzzyCompleteBipartite, Fin.sum_univ_three]
    dsimp only [mu, t', t'']
    rw [hcard0, hcard1, hcard2]
    omega
  have hspec := laplacianSpectrum_eq_biUnion_of_spectralBracketing (fuzzyCompleteBipartite p r A)
    G_aux Λ t' t'' mu hbr hmult hdisj hcard
  rw [Fin.sum_univ_three] at hspec
  dsimp only [mu, t', t'', Λ] at hspec
  rw [hpair_mp1, Finset.singleton_val, hpair_02] at hspec
  have hsub0 : r - 1 - (0 + (r - s)) = s - 1 := by omega
  have hsub1 : p + r - 1 - (s - 1 + 0) = p + r - s := by omega
  rw [hsub0, hsub1, add_zero, Nat.sub_zero, one_smul, nsmul_add, Multiset.nsmul_singleton,
    Multiset.nsmul_singleton, Multiset.nsmul_singleton, ← add_assoc] at hspec
  rw [Multiset.insert_eq_cons, ← Multiset.singleton_add, ← add_assoc]
  exact hspec

/-- Exact multiset spectrum of `\Delta_{\widehat{K}_{p,r}(A)^+}` (coincides with
`\Delta_{\widehat{K}_{p,r}(A)}` by bipartiteness). -/
theorem fuzzyCompleteBipartite_signlessSpectrum_multiset {p r s : ℕ} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (A : SPartition r s) :
    ((signlessSpectrum (fuzzyCompleteBipartite p r A) : List ℝ) : Multiset ℝ) =
      Multiset.replicate (s - 1) (1 - 1 / Real.sqrt ((p : ℝ) + 1)) +
        Multiset.replicate (s - 1) (1 + 1 / Real.sqrt ((p : ℝ) + 1)) +
        Multiset.replicate (p + r - s) 1 + {(0 : ℝ), 2} := by
  rw [coe_signlessSpectrum_eq_roots_charpoly,
    (isBipartite_fuzzyCompleteBipartite p r A).charpoly_normSignlessLapMatrix_eq,
    ← coe_laplacianSpectrum_eq_roots_charpoly,
    fuzzyCompleteBipartite_laplacianSpectrum_multiset hp hr A]

private lemma laplacianSpectrum_eq_of_coe_eq {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj]
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj]
    (h : ((laplacianSpectrum G₁ : List ℝ) : Multiset ℝ) =
      ((laplacianSpectrum G₂ : List ℝ) : Multiset ℝ)) :
    laplacianSpectrum G₁ = laplacianSpectrum G₂ :=
  (Multiset.coe_eq_coe.mp h).eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
    (List.pairwise_ofFn.mpr fun _ _ hij ↦ G₁.isHermitian_normLapMatrix.eigenvaluesInc_mono hij.le)
    (List.pairwise_ofFn.mpr fun _ _ hij ↦ G₂.isHermitian_normLapMatrix.eigenvaluesInc_mono hij.le)

private lemma signlessSpectrum_eq_of_coe_eq {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj]
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj]
    (h : ((signlessSpectrum G₁ : List ℝ) : Multiset ℝ) =
      ((signlessSpectrum G₂ : List ℝ) : Multiset ℝ)) :
    signlessSpectrum G₁ = signlessSpectrum G₂ :=
  (Multiset.coe_eq_coe.mp h).eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
    (List.pairwise_ofFn.mpr fun _ _ hij ↦
      G₁.isHermitian_normSignlessLapMatrix.eigenvaluesInc_mono hij.le)
    (List.pairwise_ofFn.mpr fun _ _ hij ↦
      G₂.isHermitian_normSignlessLapMatrix.eigenvaluesInc_mono hij.le)

/-- **Fuzzy complete bipartite isospectrality theorem**:
for any `p ≥ 1` and two distinct `s`-partitions `A ≠ B` of `r`, `\widehat{K}_{p,r}(A)` and
`\widehat{K}_{p,r}(B)` are non-isomorphic and isospectral for both `\Delta` and `\Delta^+`. -/
theorem fuzzyCompleteBipartite_not_iso_and_isospectral {p r s : ℕ} (hp : 1 ≤ p)
    {A B : SPartition r s} (hne : A ≠ B) :
    IsEmpty (fuzzyCompleteBipartite p r A ≃g fuzzyCompleteBipartite p r B) ∧
      laplacianSpectrum (fuzzyCompleteBipartite p r A) =
        laplacianSpectrum (fuzzyCompleteBipartite p r B) ∧
      signlessSpectrum (fuzzyCompleteBipartite p r A) =
        signlessSpectrum (fuzzyCompleteBipartite p r B) := by
  obtain ⟨hs2, hsr⟩ := SPartition.two_le_parts_of_ne hne
  have hr1 : 1 ≤ r := by omega
  have hniso : IsEmpty (fuzzyCompleteBipartite p r A ≃g fuzzyCompleteBipartite p r B) := ⟨fun φ ↦ by
    have hmult : (Finset.univ.val.map fun v ↦ (fuzzyCompleteBipartite p r A).degree v) =
        (Finset.univ.val.map fun v ↦ (fuzzyCompleteBipartite p r B).degree v) := by
      have huniv :
          (Finset.univ : Finset (Quotient (fuzzyCompleteBipartiteSetoid p B))).val =
            Finset.univ.val.map φ := by
        have hm : (Finset.univ.map φ.toEquiv.toEmbedding :
            Finset (Quotient (fuzzyCompleteBipartiteSetoid p B))) = Finset.univ :=
          Finset.eq_univ_of_forall fun w ↦ Finset.mem_map.mpr
            ⟨φ.symm w, Finset.mem_univ _, φ.apply_symm_apply w⟩
        exact (congrArg Finset.val hm).symm
      rw [huniv, Multiset.map_map]
      exact Multiset.map_congr rfl fun v _ ↦ (φ.degree_eq v).symm
    apply degreeList_fuzzyCompleteBipartite_ne_of_ne p r hne
    rw [degreeList_def, degreeList_def, hmult]⟩
  exact ⟨hniso,
    laplacianSpectrum_eq_of_coe_eq (fuzzyCompleteBipartite p r A) (fuzzyCompleteBipartite p r B)
      ((fuzzyCompleteBipartite_laplacianSpectrum_multiset hp hr1 A).trans
        (fuzzyCompleteBipartite_laplacianSpectrum_multiset hp hr1 B).symm),
    signlessSpectrum_eq_of_coe_eq (fuzzyCompleteBipartite p r A) (fuzzyCompleteBipartite p r B)
      ((fuzzyCompleteBipartite_signlessSpectrum_multiset hp hr1 A).trans
        (fuzzyCompleteBipartite_signlessSpectrum_multiset hp hr1 B).symm)⟩

/-- **Metric-graph corollary for fuzzy complete bipartite graphs**
(`\label{subsec:complete-bipartite}`, lines 2152–2159): for `p ≥ 1`, `A ≠ B`, and `L > 0`, the
equilateral metric realizations `\overline{K}_{p,r}(A)` and `\overline{K}_{p,r}(B)` are
combinatorially, topologically, and isometrically non-isomorphic, yet Kirchhoff-isospectral. -/
theorem fuzzyCompleteBipartite_equilateralMetricGraph_not_iso_and_isospectral {p r s : ℕ}
    (hp : 1 ≤ p) {A B : SPartition r s} (hne : A ≠ B) (L : ℝ) (hL : 0 < L) :
    have _ : Fact ((fuzzyCompleteBipartite p r A).toEquilateralMetricGraph L
        hL).IsPreconnected :=
      ⟨((connected_fuzzyCompleteBipartite hp
        (by obtain ⟨_, hsr⟩ := SPartition.two_le_parts_of_ne hne; omega) A
        ).toEquilateralMetricGraph_isConnected L hL).2⟩
    have _ : Fact ((fuzzyCompleteBipartite p r B).toEquilateralMetricGraph L
        hL).IsPreconnected :=
      ⟨((connected_fuzzyCompleteBipartite hp
        (by obtain ⟨_, hsr⟩ := SPartition.two_le_parts_of_ne hne; omega) B
        ).toEquilateralMetricGraph_isConnected L hL).2⟩
    let GA := (fuzzyCompleteBipartite p r A).toEquilateralMetricGraph L hL
    let GB := (fuzzyCompleteBipartite p r B).toEquilateralMetricGraph L hL
    IsEmpty (MetricGraph.CombIso GA GB) ∧
      IsEmpty (GA.Point ≃ₜ GB.Point) ∧
      IsEmpty (GA.Point ≃ᵢ GB.Point) ∧
      GA.schrodingerEigval ∅ 0 0 = GB.schrodingerEigval ∅ 0 0 := by
  classical
  obtain ⟨hs2, hsr⟩ := SPartition.two_le_parts_of_ne hne
  have hr1 : 1 ≤ r := by omega
  have _ : Fact ((fuzzyCompleteBipartite p r A).toEquilateralMetricGraph L hL).IsPreconnected :=
    ⟨((connected_fuzzyCompleteBipartite hp hr1 A).toEquilateralMetricGraph_isConnected L hL).2⟩
  have _ : Fact ((fuzzyCompleteBipartite p r B).toEquilateralMetricGraph L hL).IsPreconnected :=
    ⟨((connected_fuzzyCompleteBipartite hp hr1 B).toEquilateralMetricGraph_isConnected L hL).2⟩
  have hdegA : ∀ v, 0 < (fuzzyCompleteBipartite p r A).degree v :=
    hasNoIsolatedVertices_fuzzyCompleteBipartite hr1 A
  have hdegB : ∀ v, 0 < (fuzzyCompleteBipartite p r B).degree v :=
    hasNoIsolatedVertices_fuzzyCompleteBipartite hr1 B
  have hmset_ne : (Finset.univ.val.map fun v ↦ (fuzzyCompleteBipartite p r A).degree v) ≠
      (Finset.univ.val.map fun v ↦ (fuzzyCompleteBipartite p r B).degree v) := by
    rw [degree_multiset_fuzzyCompleteBipartite, degree_multiset_fuzzyCompleteBipartite]
    exact fun h ↦ hne (SPartition.ext (add_left_cancel h))
  obtain ⟨d, hd_ne2, hcount_ne⟩ := SPartition.exists_ne_two_count_ne_of_ne hne
  have hncard_ne : {v | (fuzzyCompleteBipartite p r A).degree v = d}.ncard ≠
      {w | (fuzzyCompleteBipartite p r B).degree w = d}.ncard := by
    have hcount_eq : ∀ {C : SPartition r s},
        {v | (fuzzyCompleteBipartite p r C).degree v = d}.ncard =
          Multiset.count d
            (Multiset.replicate p r + Multiset.replicate r (p + 1) + C.multiset) := by
      intro C
      rw [show {v | (fuzzyCompleteBipartite p r C).degree v = d} =
          ((Finset.univ.filter fun v ↦ (fuzzyCompleteBipartite p r C).degree v = d) : Finset _) by
          ext; simp,
        ← degree_multiset_fuzzyCompleteBipartite, Set.ncard_coe_finset, Multiset.count_map,
        ← Finset.filter_val, Finset.card_def]
      congr 1; ext v; simp [eq_comm]
    rw [hcount_eq, hcount_eq,
      Multiset.count_add d (Multiset.replicate p r + Multiset.replicate r (p + 1)) A.multiset,
      Multiset.count_add d (Multiset.replicate p r + Multiset.replicate r (p + 1)) B.multiset]
    omega
  have hchar : (fuzzyCompleteBipartite p r A).normLapMatrix.charpoly =
      (fuzzyCompleteBipartite p r B).normLapMatrix.charpoly :=
    laplacianSpectrum_eq_iff_charpoly_eq.mp
      (fuzzyCompleteBipartite_not_iso_and_isospectral hp hne).2.1
  have hedges : #(fuzzyCompleteBipartite p r A).edgeFinset =
      #(fuzzyCompleteBipartite p r B).edgeFinset :=
    (card_edgeFinset_fuzzyCompleteBipartite p r A).trans
      (card_edgeFinset_fuzzyCompleteBipartite p r B).symm
  have : Nonempty (Quotient (fuzzyCompleteBipartiteSetoid p A)) :=
    ⟨(fuzzyCompleteBipartiteVertexEquiv p A).symm (.inl ⟨0, hp⟩)⟩
  exact ⟨SimpleGraph.isEmpty_combIso_toEquilateralMetricGraph_of_degree_multiset_ne
      L L hL hL hmset_ne,
    MetricGraph.isEmpty_homeomorph_toEquilateralMetricGraph_of_ncard_degree_ne
      L L hL hL hd_ne2 hncard_ne,
    MetricGraph.isEmpty_isometryEquiv_toEquilateralMetricGraph_of_ncard_degree_ne
      L L hL hL hd_ne2 hncard_ne,
    SimpleGraph.schrodingerEigval_toEquilateralMetricGraph_eq hdegA hdegB hchar hedges L hL⟩

/-! ### 4.2.2 Concrete Example `p = 2, r = 5, s = 2` and Spectral Counterexample -/

/-- **Section 4.2 concrete example (`p = 2, r = 5, s = 2`,
Figure `\ref{fig:complete-bipartite.ex}`)**: for `A = {4, 1}` and `B = {2, 3}`,
`\widehat{K}_{2,5}(A)` and `\widehat{K}_{2,5}(B)` have sorted degree lists
`[1, 3, 3, 3, 3, 3, 4, 5, 5]` and `[2, 3, 3, 3, 3, 3, 3, 5, 5]`, are non-isomorphic, and have
common sorted spectrum `[0, 1 - 1/√3, 1, 1, 1, 1, 1, 1 + 1/√3, 2]` for both `\Delta` and
`\Delta^+`. -/
theorem fuzzyCompleteBipartite_two_five_example :
    ∃ (A B : SPartition 5 2),
      A.multiset = {4, 1} ∧ B.multiset = {2, 3} ∧ A ≠ B ∧
      degreeList (fuzzyCompleteBipartite 2 5 A) = [1, 3, 3, 3, 3, 3, 4, 5, 5] ∧
      degreeList (fuzzyCompleteBipartite 2 5 B) = [2, 3, 3, 3, 3, 3, 3, 5, 5] ∧
      IsEmpty (fuzzyCompleteBipartite 2 5 A ≃g fuzzyCompleteBipartite 2 5 B) ∧
      laplacianSpectrum (fuzzyCompleteBipartite 2 5 A) =
        [0, 1 - 1 / Real.sqrt 3, 1, 1, 1, 1, 1, 1 + 1 / Real.sqrt 3, 2] ∧
      laplacianSpectrum (fuzzyCompleteBipartite 2 5 B) =
        [0, 1 - 1 / Real.sqrt 3, 1, 1, 1, 1, 1, 1 + 1 / Real.sqrt 3, 2] ∧
      signlessSpectrum (fuzzyCompleteBipartite 2 5 A) =
        [0, 1 - 1 / Real.sqrt 3, 1, 1, 1, 1, 1, 1 + 1 / Real.sqrt 3, 2] ∧
      signlessSpectrum (fuzzyCompleteBipartite 2 5 B) =
        [0, 1 - 1 / Real.sqrt 3, 1, 1, 1, 1, 1, 1 + 1 / Real.sqrt 3, 2] := by
  let A : SPartition 5 2 := ⟨⟨({4, 1} : Multiset ℕ), by decide, by decide⟩, by decide⟩
  let B : SPartition 5 2 := ⟨⟨({2, 3} : Multiset ℕ), by decide, by decide⟩, by decide⟩
  have hA_mset : A.multiset = {4, 1} := rfl
  have hB_mset : B.multiset = {2, 3} := rfl
  have hne : A ≠ B := fun h ↦ by
    have : ({4, 1} : Multiset ℕ) = {2, 3} := congrArg SPartition.multiset h
    revert this; decide
  have hdegA : degreeList (fuzzyCompleteBipartite 2 5 A) = [1, 3, 3, 3, 3, 3, 4, 5, 5] := by
    rw [degreeList_def, degree_multiset_fuzzyCompleteBipartite]
    have hpermA : ((Multiset.replicate 2 5 + Multiset.replicate 5 (2 + 1) + A.multiset).sort
        (· ≤ ·)).Perm [1, 3, 3, 3, 3, 3, 4, 5, 5] := by
      rw [← Multiset.coe_eq_coe, Multiset.sort_eq, hA_mset]
      simp only [← Multiset.coe_replicate, List.replicate_succ, List.replicate_zero,
        Multiset.insert_eq_cons, ← Multiset.singleton_add]
      decide
    exact hpermA.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
      (Multiset.pairwise_sort _ _) (by decide)
  have hdegB : degreeList (fuzzyCompleteBipartite 2 5 B) = [2, 3, 3, 3, 3, 3, 3, 5, 5] := by
    rw [degreeList_def, degree_multiset_fuzzyCompleteBipartite]
    have hpermB : ((Multiset.replicate 2 5 + Multiset.replicate 5 (2 + 1) + B.multiset).sort
        (· ≤ ·)).Perm [2, 3, 3, 3, 3, 3, 3, 5, 5] := by
      rw [← Multiset.coe_eq_coe, Multiset.sort_eq, hB_mset]
      simp only [← Multiset.coe_replicate, List.replicate_succ, List.replicate_zero,
        Multiset.insert_eq_cons, ← Multiset.singleton_add]
      decide
    exact hpermB.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
      (Multiset.pairwise_sort _ _) (by decide)
  let target : List ℝ := [0, 1 - 1 / Real.sqrt 3, 1, 1, 1, 1, 1, 1 + 1 / Real.sqrt 3, 2]
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hgt1 : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hinv_pos : 0 < 1 / Real.sqrt 3 := one_div_pos.mpr hs3
  have hinv_lt1 : 1 / Real.sqrt 3 < 1 := (div_lt_one hs3).mpr hgt1
  have hmset : ((laplacianSpectrum (fuzzyCompleteBipartite 2 5 A) : List ℝ) : Multiset ℝ) =
      (target : Multiset ℝ) := by
    rw [fuzzyCompleteBipartite_laplacianSpectrum_multiset (by norm_num) (by norm_num) A]
    norm_num [target]
    let f : Fin 5 → ℝ := ![0, 1 - (Real.sqrt 3)⁻¹, 1, 1 + (Real.sqrt 3)⁻¹, 2]
    have hperm : ([0, 2, 2, 2, 2, 1, 3, 2, 4] : List (Fin 5)).Perm
        [0, 1, 2, 2, 2, 2, 2, 3, 4] := by decide
    exact congrArg (Multiset.map f) (Multiset.coe_eq_coe.mpr hperm)
  have hlist_lapA : laplacianSpectrum (fuzzyCompleteBipartite 2 5 A) = target := by
    have hs1 : (laplacianSpectrum (fuzzyCompleteBipartite 2 5 A)).Pairwise (· ≤ ·) :=
      List.pairwise_ofFn.mpr fun _ _ hij ↦
        (fuzzyCompleteBipartite 2 5 A).isHermitian_normLapMatrix.eigenvaluesInc_mono hij.le
    have hs2 : target.Pairwise (· ≤ ·) := by
      dsimp only [target]
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil,
        and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro y hy <;>
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        linarith
    exact (Multiset.coe_eq_coe.mp hmset).eq_of_pairwise
      (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) hs1 hs2
  obtain ⟨hniso, hlap_eq, hsign_eq⟩ :=
    fuzzyCompleteBipartite_not_iso_and_isospectral (p := 2) (by norm_num) hne
  have hmset_sign : ((signlessSpectrum (fuzzyCompleteBipartite 2 5 A) : List ℝ) : Multiset ℝ) =
      (target : Multiset ℝ) := by
    rw [coe_signlessSpectrum_eq_roots_charpoly,
      (isBipartite_fuzzyCompleteBipartite 2 5 A).charpoly_normSignlessLapMatrix_eq,
      ← coe_laplacianSpectrum_eq_roots_charpoly, hlist_lapA]
  have hsignA : signlessSpectrum (fuzzyCompleteBipartite 2 5 A) = target := by
    have hs1 : (signlessSpectrum (fuzzyCompleteBipartite 2 5 A)).Pairwise (· ≤ ·) :=
      List.pairwise_ofFn.mpr fun _ _ hij ↦
        (fuzzyCompleteBipartite 2 5 A).isHermitian_normSignlessLapMatrix.eigenvaluesInc_mono hij.le
    have hs2 : target.Pairwise (· ≤ ·) := by
      dsimp only [target]
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil,
        and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro y hy <;>
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        linarith
    exact (Multiset.coe_eq_coe.mp hmset_sign).eq_of_pairwise
      (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) hs1 hs2
  exact ⟨A, B, hA_mset, hB_mset, hne, hdegA, hdegB, hniso, hlist_lapA,
    hlap_eq.symm.trans hlist_lapA, hsignA, hsign_eq.symm.trans hsignA⟩

/-- **Section 4.2 concrete equilateral metric-graph example (`p = 2, r = 5, s = 2`)**:
for `A = {4, 1}`, `B = {2, 3}`, and any `L > 0`, `\overline{K}_{2,5}(A)` and
`\overline{K}_{2,5}(B)` are combinatorially, topologically, and isometrically non-isomorphic,
yet Kirchhoff-isospectral. -/
theorem fuzzyCompleteBipartite_two_five_metric_example (L : ℝ) (hL : 0 < L) :
    ∃ (A B : SPartition 5 2),
      A.multiset = {4, 1} ∧ B.multiset = {2, 3} ∧ A ≠ B ∧
      have _ : Fact ((fuzzyCompleteBipartite 2 5 A).toEquilateralMetricGraph L
          hL).IsPreconnected :=
        ⟨((connected_fuzzyCompleteBipartite (by decide) (by decide) A
          ).toEquilateralMetricGraph_isConnected L hL).2⟩
      have _ : Fact ((fuzzyCompleteBipartite 2 5 B).toEquilateralMetricGraph L
          hL).IsPreconnected :=
        ⟨((connected_fuzzyCompleteBipartite (by decide) (by decide) B
          ).toEquilateralMetricGraph_isConnected L hL).2⟩
      let GA := (fuzzyCompleteBipartite 2 5 A).toEquilateralMetricGraph L hL
      let GB := (fuzzyCompleteBipartite 2 5 B).toEquilateralMetricGraph L hL
      IsEmpty (MetricGraph.CombIso GA GB) ∧
        IsEmpty (GA.Point ≃ₜ GB.Point) ∧
        IsEmpty (GA.Point ≃ᵢ GB.Point) ∧
        GA.schrodingerEigval ∅ 0 0 = GB.schrodingerEigval ∅ 0 0 := by
  let A : SPartition 5 2 := ⟨⟨({4, 1} : Multiset ℕ), by decide, by decide⟩, by decide⟩
  let B : SPartition 5 2 := ⟨⟨({2, 3} : Multiset ℕ), by decide, by decide⟩, by decide⟩
  have hne : A ≠ B := fun h ↦ by
    have : ({4, 1} : Multiset ℕ) = {2, 3} := congrArg SPartition.multiset h
    revert this; decide
  obtain ⟨hc, ht, hi, hs⟩ :=
    fuzzyCompleteBipartite_equilateralMetricGraph_not_iso_and_isospectral
      (p := 2) (by decide) hne L hL
  exact ⟨A, B, rfl, rfl, hne, hc, ht, hi, hs⟩

/-- **Section 4.2 counterexample**:
none of `1 / 2`, `3 / 2`, or `1 / 3` is an eigenvalue of `\Delta_{\widehat{K}_{2,5}(A)}`,
contrasting with the spectral values reported in Section 4.2 (`main.tex` lines 2030, 2058,
2110–2129, 2145). -/
theorem fuzzyCompleteBipartite_two_five_erratum_counterexample {s : ℕ} (A : SPartition 5 s) :
    (1 / 2 : ℝ) ∉ laplacianSpectrum (fuzzyCompleteBipartite 2 5 A) ∧
      (3 / 2 : ℝ) ∉ laplacianSpectrum (fuzzyCompleteBipartite 2 5 A) ∧
      (1 / 3 : ℝ) ∉ laplacianSpectrum (fuzzyCompleteBipartite 2 5 A) := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hgt1 : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hgt_three_halves : (3 / 2 : ℝ) < Real.sqrt 3 := by
    rw [show (3 / 2 : ℝ) = Real.sqrt (9 / 4) by
      rw [show (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt2 : Real.sqrt 3 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hinv_gt_half : (1 / 2 : ℝ) < (Real.sqrt 3)⁻¹ := by
    simpa [one_div] using one_div_lt_one_div_of_lt hs3 hlt2
  have hinv_lt_two_thirds : (Real.sqrt 3)⁻¹ < 2 / 3 := by
    have h := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 3 / 2) hgt_three_halves
    norm_num [one_div] at h
    exact h
  have hinv_lt_one : (Real.sqrt 3)⁻¹ < 1 := by
    simpa [one_div] using (div_lt_one hs3).mpr hgt1
  have hmset := fuzzyCompleteBipartite_laplacianSpectrum_multiset (p := 2) (r := 5)
    (by norm_num) (by norm_num) A
  norm_num at hmset
  have hnot : ∀ x : ℝ, x ∈ ([1 / 2, 3 / 2, 1 / 3] : List ℝ) →
      x ∉ laplacianSpectrum (fuzzyCompleteBipartite 2 5 A) := by
    intro x hx hmem
    have hm : x ∈ ((laplacianSpectrum (fuzzyCompleteBipartite 2 5 A) : List ℝ) : Multiset ℝ) :=
      Multiset.mem_coe.mpr hmem
    rw [hmset, Multiset.mem_cons, Multiset.mem_add, Multiset.mem_add, Multiset.mem_add,
      Multiset.mem_singleton] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;>
      rcases hm with h0 | (((h1 | h2) | h3) | h4)
    all_goals first
      | norm_num at h0
      | norm_num at h4
      | (obtain ⟨_, h'⟩ := Multiset.mem_replicate.mp h1; linarith)
      | (obtain ⟨_, h'⟩ := Multiset.mem_replicate.mp h2; linarith)
      | (obtain ⟨_, h'⟩ := Multiset.mem_replicate.mp h3; linarith)
  exact ⟨hnot _ (by simp), hnot _ (by simp), hnot _ (by simp)⟩

/-- **Companion counterexample for the auxiliary graph `\widehat{K}_{2,5}`**:
neither `1 / 2` nor `3 / 2` lies in `\sigma(\widehat{K}_{2,5})`, contrasting with the claim in
`main.tex` lines 2030 and 2145 that `\Lambda_1 = \{1/2, 3/2\}` is an eigenvalue set of
`G_1 = \widehat{K}_{2,5}`. -/
theorem decoratedCompleteBipartite_two_five_erratum_counterexample :
    (1 / 2 : ℝ) ∉ laplacianSpectrum (decoratedCompleteBipartite 2 5) ∧
      (3 / 2 : ℝ) ∉ laplacianSpectrum (decoratedCompleteBipartite 2 5) := by
  have hhalf : (1 / 2 : ℝ) ∉ laplacianSpectrum (decoratedCompleteBipartite 2 5) := by
    rw [← Multiset.mem_coe, coe_laplacianSpectrum_eq_roots_charpoly]
    exact SimpleGraph.not_half_mem_roots_charpoly_normLapMatrix_pendantCompleteBipartite_two_five
  refine ⟨hhalf, fun hthree ↦ hhalf ?_⟩
  have hsym := (bipartite_mem_laplacianSpectrum_iff_two_sub (decoratedCompleteBipartite 2 5)
    (hasNoIsolatedVertices_decoratedCompleteBipartite (by decide))
    (SimpleGraph.isBipartite_pendantCompleteBipartite 2 5) (3 / 2 : ℝ)).mp hthree
  norm_num at hsym
  exact hsym

end FuzzyCompleteBipartite

end Papers.arxiv_2207_03924

end
