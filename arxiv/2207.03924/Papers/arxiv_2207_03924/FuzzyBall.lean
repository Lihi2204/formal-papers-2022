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

public import PaperLib.Analysis.MetricGraph.EquilateralSpectrum
public import Papers.arxiv_2207_03924.Defs
public import Papers.arxiv_2207_03924.Bracketing

/-!
# The Fuzzy Ball Construction

Formalizes Section 4.1 of Fabila-Carrasco, Lledó, and Post
(`arXiv:2207.03924v1`): $s$-partitions of $r$ (imported from `Papers.arxiv_2207_03924.Defs`),
the pendant-decorated complete graph $\widehat{K}_r$, spectra of the auxiliary graphs $K_r^\mp$ and
$\widehat{K}_r^\mp$, the fuzzy ball quotients
$\widehat{K}_r(A) = \widehat{K}_r / {\sim}_A$, the Fuzzy Ball Theorem,
the explicit multiset spectrum, isospectrality and non-isomorphism of
the associated equilateral metric graphs $\overline{K}_r(A)$ and $\overline{K}_r(B)$, and the
concrete examples $r = 4, s = 2$ and $r = 6, s = 3$.

## Main declarations

- `Papers.arxiv_2207_03924.completeGraph_eigenvalue_multiplicity`,
  `Papers.arxiv_2207_03924.decoratedCompleteGraph_eigenvalues_multiplicity`,
  `Papers.arxiv_2207_03924.decoratedCompleteGraph_eigenvalues_count`
- `Papers.arxiv_2207_03924.decoratedCompleteGraph`,
  `Papers.arxiv_2207_03924.fuzzyBall`,
  `Papers.arxiv_2207_03924.fuzzyBall_laplacianSpectrum_multiset`,
  `Papers.arxiv_2207_03924.fuzzyBall_signlessSpectrum_multiset`,
  `Papers.arxiv_2207_03924.fuzzyBall_not_iso_and_isospectral`,
  `Papers.arxiv_2207_03924.fuzzyBall_equilateralMetricGraph_not_iso_and_isospectral`,
  `Papers.arxiv_2207_03924.fuzzyBall_four_two_remark`,
  `Papers.arxiv_2207_03924.fuzzyBall_six_three_example`

## Source correspondence

Corresponds to `main.tex` Section 4: `\label{lem:lambda.mult}`,
Remark 4.5 ($r = 4, s = 2$), and Example 4.6 ($r = 6, s = 3$).

## Source notes

None. (`SPartition` and its partition API are imported from `Papers.arxiv_2207_03924.Defs`.)
-/

@[expose] public section

namespace Papers.arxiv_2207_03924

open Finset Matrix SimpleGraph
open scoped Function

/-! ### 4.1 Auxiliary Spectra, Fuzzy Balls, and Equilateral Metric Realizations -/

section FuzzyBall

/-- Pendant-decorated complete graph `\widehat{K}_r = K_r ∘ \overline{K}_1` on `2r` vertices:
`Sum.inl i` (`i : Fin r`) are core vertices of degree `r`, and `Sum.inr (i, ())` are pendant
vertices of degree `1`. -/
def decoratedCompleteGraph (r : ℕ) : SimpleGraph (Fin r ⊕ (Fin r × Unit)) :=
  (⊤ : SimpleGraph (Fin r)).corona (⊥ : SimpleGraph Unit)

instance instDecidableRelDecoratedCompleteGraph (r : ℕ) :
    DecidableRel (decoratedCompleteGraph r).Adj := by
  unfold decoratedCompleteGraph
  infer_instance

/-- **Lemma 4.1(a) (`\label{lem:lambda.mult}` item `\label{lambda.mult.c}`)**:
`1 + 1/(r - 1)` has multiplicity `r - 1` in `σ(K_r)` and `1 - 1/(r - 1)` has multiplicity
`r - 1` in `σ(K_r^+)`. -/
theorem completeGraph_eigenvalue_multiplicity {r : ℕ} (hr : 2 ≤ r) :
    (laplacianSpectrum (⊤ : SimpleGraph (Fin r))).count (1 + 1 / ((r : ℝ) - 1)) = r - 1 ∧
      (signlessSpectrum (⊤ : SimpleGraph (Fin r))).count (1 - 1 / ((r : ℝ) - 1)) = r - 1 := by
  have hrm1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ r by exact_mod_cast hr]
  refine ⟨?_, ?_⟩
  · rw [← Multiset.coe_count, coe_laplacianSpectrum_eq_roots_charpoly,
      roots_charpoly_normLapMatrix_top hr, Multiset.count_add, Multiset.count_replicate_self,
      Multiset.count_singleton]
    split_ifs with h
    · linarith [one_div_pos.mpr hrm1]
    · simp
  · rw [← Multiset.coe_count, coe_signlessSpectrum_eq_roots_charpoly,
      roots_charpoly_normSignlessLapMatrix_top hr, Multiset.count_add,
      Multiset.count_replicate_self, Multiset.count_singleton]
    split_ifs with h
    · linarith [one_div_pos.mpr hrm1]
    · simp

/-- **Lemma 4.1(b) (`\label{lem:lambda.mult}` item `\label{lambda.mult.d}`)**:
`(2r ± 1 ± √(4r + 1)) / (2r)` have multiplicity `r - 1` in `σ(\widehat{K}_r^\mp)`. -/
theorem decoratedCompleteGraph_eigenvalues_multiplicity {r : ℕ} (hr : 2 ≤ r) :
    let m1 := (2 * (r : ℝ) + 1 - Real.sqrt (4 * r + 1)) / (2 * r)
    let p1 := (2 * (r : ℝ) + 1 + Real.sqrt (4 * r + 1)) / (2 * r)
    let m2 := (2 * (r : ℝ) - 1 - Real.sqrt (4 * r + 1)) / (2 * r)
    let p2 := (2 * (r : ℝ) - 1 + Real.sqrt (4 * r + 1)) / (2 * r)
    HasMultiplicityInSpec ({m1, p1} : Finset ℝ).val (r - 1) (decoratedCompleteGraph r) ∧
      HasMultiplicityInSignlessSpec ({m2, p2} : Finset ℝ).val (r - 1)
        (decoratedCompleteGraph r) := by
  intro m1 p1 m2 p2
  dsimp only [decoratedCompleteGraph]
  have hsq : 0 < Real.sqrt ((r : ℝ) * 4 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hrpos : (0 : ℝ) < 2 * r := by positivity
  have hne1 : m1 ≠ p1 := by
    dsimp only [m1, p1]
    intro heq
    have := congrArg (· * (2 * (r : ℝ))) heq
    field_simp [hrpos.ne'] at this
    linarith
  have hne2 : m2 ≠ p2 := by
    dsimp only [m2, p2]
    intro heq
    have := congrArg (· * (2 * (r : ℝ))) heq
    field_simp [hrpos.ne'] at this
    linarith
  have hp1 : ({m1, p1} : Finset ℝ).val = {m1} + {p1} := by
    simp [Finset.insert_val_of_notMem (Finset.notMem_singleton.mpr hne1)]
  have hp2 : ({m2, p2} : Finset ℝ).val = {m2} + {p2} := by
    simp [Finset.insert_val_of_notMem (Finset.notMem_singleton.mpr hne2)]
  refine ⟨?_, ?_⟩
  · rw [hasMultiplicityInSpec_def, coe_laplacianSpectrum_eq_roots_charpoly,
      roots_charpoly_normLapMatrix_corona_top_bot hr, hp1,
      nsmul_add, Multiset.nsmul_singleton, Multiset.nsmul_singleton, add_assoc]
    exact Multiset.le_add_left _ _
  · rw [hasMultiplicityInSignlessSpec_def, coe_signlessSpectrum_eq_roots_charpoly,
      roots_charpoly_normSignlessLapMatrix_corona_top_bot hr, hp2,
      nsmul_add, Multiset.nsmul_singleton, Multiset.nsmul_singleton, add_assoc]
    exact Multiset.le_add_left _ _

/-- **Lemma 4.1(b) (`\label{lem:lambda.mult}` item `\label{lambda.mult.d}`, exact multiplicities)**:
each of the four eigenvalues `(2r ± 1 ± √(4r + 1)) / (2r)` has exact multiplicity `r - 1` in
`σ(\widehat{K}_r^\mp)` for `r ≥ 2`. -/
theorem decoratedCompleteGraph_eigenvalues_count {r : ℕ} (hr : 2 ≤ r) :
    let m1 := (2 * (r : ℝ) + 1 - Real.sqrt (4 * r + 1)) / (2 * r)
    let p1 := (2 * (r : ℝ) + 1 + Real.sqrt (4 * r + 1)) / (2 * r)
    let m2 := (2 * (r : ℝ) - 1 - Real.sqrt (4 * r + 1)) / (2 * r)
    let p2 := (2 * (r : ℝ) - 1 + Real.sqrt (4 * r + 1)) / (2 * r)
    (laplacianSpectrum (decoratedCompleteGraph r)).count m1 = r - 1 ∧
      (laplacianSpectrum (decoratedCompleteGraph r)).count p1 = r - 1 ∧
      (signlessSpectrum (decoratedCompleteGraph r)).count m2 = r - 1 ∧
      (signlessSpectrum (decoratedCompleteGraph r)).count p2 = r - 1 := by
  intro m1 p1 m2 p2
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hrpos : (0 : ℝ) < 2 * r := by positivity
  have hsq_gt : 1 < Real.sqrt (4 * (r : ℝ) + 1) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (4 * (r : ℝ) + 1) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hsq_lt : Real.sqrt (4 * (r : ℝ) + 1) < 2 * r + 1 := by
    calc Real.sqrt (4 * (r : ℝ) + 1)
        < Real.sqrt ((2 * (r : ℝ) + 1) ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
      _ = 2 * r + 1 := Real.sqrt_sq (by positivity)
  have hcomm : (r : ℝ) * 4 + 1 = 4 * (r : ℝ) + 1 := by ring
  have hm1_ne_0 : m1 ≠ 0 := by
    dsimp only [m1]
    intro h
    have := congrArg (· * (2 * (r : ℝ))) h
    field_simp [hrpos.ne'] at this
    rw [hcomm] at this
    linarith
  have hp1_ne_0 : p1 ≠ 0 := by
    dsimp only [p1]
    intro h
    have := congrArg (· * (2 * (r : ℝ))) h
    field_simp [hrpos.ne'] at this
    rw [hcomm] at this
    linarith
  have hm1_ne_q1 : m1 ≠ ((r : ℝ) + 1) / r := by
    dsimp only [m1]
    intro h
    have := congrArg (· * (2 * (r : ℝ))) h
    field_simp [hrpos.ne'] at this
    rw [hcomm] at this
    linarith
  have hp1_ne_q1 : p1 ≠ ((r : ℝ) + 1) / r := by
    dsimp only [p1]
    intro h
    have := congrArg (· * (2 * (r : ℝ))) h
    field_simp [hrpos.ne'] at this
    rw [hcomm] at this
    linarith
  have hm1_ne_p1 : m1 ≠ p1 := by
    dsimp only [m1, p1]
    intro h
    have := congrArg (· * (2 * (r : ℝ))) h
    field_simp [hrpos.ne'] at this
    rw [hcomm] at this
    linarith
  have hm2_ne_2 : m2 ≠ 2 := by
    dsimp only [m2]
    intro h
    have := congrArg (· * (2 * (r : ℝ))) h
    field_simp [hrpos.ne'] at this
    rw [hcomm] at this
    linarith
  have hp2_ne_2 : p2 ≠ 2 := by
    dsimp only [p2]
    intro h
    have := congrArg (· * (2 * (r : ℝ))) h
    field_simp [hrpos.ne'] at this
    rw [hcomm] at this
    linarith
  have hm2_ne_q2 : m2 ≠ ((r : ℝ) - 1) / r := by
    dsimp only [m2]
    intro h
    have := congrArg (· * (2 * (r : ℝ))) h
    field_simp [hrpos.ne'] at this
    rw [hcomm] at this
    linarith
  have hp2_ne_q2 : p2 ≠ ((r : ℝ) - 1) / r := by
    dsimp only [p2]
    intro h
    have := congrArg (· * (2 * (r : ℝ))) h
    field_simp [hrpos.ne'] at this
    rw [hcomm] at this
    linarith
  have hm2_ne_p2 : m2 ≠ p2 := by
    dsimp only [m2, p2]
    intro h
    have := congrArg (· * (2 * (r : ℝ))) h
    field_simp [hrpos.ne'] at this
    rw [hcomm] at this
    linarith
  have hpair_count : ∀ (x a b : ℝ),
      x ≠ a → x ≠ b → Multiset.count x ({a, b} : Multiset ℝ) = 0 := by
    intro x a b hxa hxb
    rw [Multiset.insert_eq_cons, Multiset.count_cons_of_ne hxa, Multiset.count_singleton,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hxb h))]
  dsimp only [decoratedCompleteGraph]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Multiset.coe_count, coe_laplacianSpectrum_eq_roots_charpoly,
      roots_charpoly_normLapMatrix_corona_top_bot hr, Multiset.count_add, Multiset.count_add]
    have h0 := hpair_count m1 0 (((r : ℝ) + 1) / r) hm1_ne_0 hm1_ne_q1
    change Multiset.count m1 ({0, ((r : ℝ) + 1) / r} : Multiset ℝ) +
      Multiset.count m1 (Multiset.replicate (r - 1) m1) +
      Multiset.count m1 (Multiset.replicate (r - 1) p1) = r - 1
    rw [h0, zero_add, Multiset.count_replicate_self, Multiset.count_replicate,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hm1_ne_p1 h.symm)), add_zero]
  · rw [← Multiset.coe_count, coe_laplacianSpectrum_eq_roots_charpoly,
      roots_charpoly_normLapMatrix_corona_top_bot hr, Multiset.count_add, Multiset.count_add]
    have h0 := hpair_count p1 0 (((r : ℝ) + 1) / r) hp1_ne_0 hp1_ne_q1
    change Multiset.count p1 ({0, ((r : ℝ) + 1) / r} : Multiset ℝ) +
      Multiset.count p1 (Multiset.replicate (r - 1) m1) +
      Multiset.count p1 (Multiset.replicate (r - 1) p1) = r - 1
    rw [h0, zero_add, Multiset.count_replicate,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hm1_ne_p1 h)),
      Multiset.count_replicate_self, zero_add]
  · rw [← Multiset.coe_count, coe_signlessSpectrum_eq_roots_charpoly,
      roots_charpoly_normSignlessLapMatrix_corona_top_bot hr, Multiset.count_add,
      Multiset.count_add]
    have h0 := hpair_count m2 2 (((r : ℝ) - 1) / r) hm2_ne_2 hm2_ne_q2
    change Multiset.count m2 ({2, ((r : ℝ) - 1) / r} : Multiset ℝ) +
      Multiset.count m2 (Multiset.replicate (r - 1) m2) +
      Multiset.count m2 (Multiset.replicate (r - 1) p2) = r - 1
    rw [h0, zero_add, Multiset.count_replicate_self, Multiset.count_replicate,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hm2_ne_p2 h.symm)), add_zero]
  · rw [← Multiset.coe_count, coe_signlessSpectrum_eq_roots_charpoly,
      roots_charpoly_normSignlessLapMatrix_corona_top_bot hr, Multiset.count_add,
      Multiset.count_add]
    have h0 := hpair_count p2 2 (((r : ℝ) - 1) / r) hp2_ne_2 hp2_ne_q2
    change Multiset.count p2 ({2, ((r : ℝ) - 1) / r} : Multiset ℝ) +
      Multiset.count p2 (Multiset.replicate (r - 1) m2) +
      Multiset.count p2 (Multiset.replicate (r - 1) p2) = r - 1
    rw [h0, zero_add, Multiset.count_replicate,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hm2_ne_p2 h)),
      Multiset.count_replicate_self, zero_add]

/-- Projection map `Fin r ⊕ (Fin r × Unit) → Fin r ⊕ Fin s` contracting the pendant vertices of
`\widehat{K}_r` according to an `s`-partition `A`. -/
def fuzzyBallProj {r s : ℕ} (A : SPartition r s) :
    Fin r ⊕ (Fin r × Unit) → Fin r ⊕ Fin s
  | .inl i => .inl i
  | .inr p => .inr (A.blockMap p.1)

lemma fuzzyBallProj_surjective {r s : ℕ} (A : SPartition r s) :
    Function.Surjective (fuzzyBallProj A) := by
  rintro (i | j)
  · exact ⟨.inl i, rfl⟩
  · obtain ⟨x, rfl⟩ := A.blockMap_surjective j
    exact ⟨.inr (x, ()), rfl⟩

/-- Equivalence relation `~_A` on the vertices of `\widehat{K}_r` contracting pendant vertices into
`s` blocks of sizes given by `A`. -/
def fuzzyBallSetoid (r : ℕ) {s : ℕ} (A : SPartition r s) :
    Setoid (Fin r ⊕ (Fin r × Unit)) :=
  Setoid.ker (fuzzyBallProj A)

/-- The **fuzzy ball** `\widehat{K}_r(A) = \widehat{K}_r / ~_A` obtained by contracting the `r`
pendant vertices of `\widehat{K}_r` according to an `s`-partition `A`. -/
def fuzzyBall (r : ℕ) {s : ℕ} (A : SPartition r s) :
    SimpleGraph (Quotient (fuzzyBallSetoid r A)) :=
  contractGraph (decoratedCompleteGraph r) (fuzzyBallSetoid r A)

/-- Canonical bijection `Quotient (fuzzyBallSetoid r A) ≃ Fin r ⊕ Fin s`. -/
noncomputable def fuzzyBallVertexEquiv {r s : ℕ} (A : SPartition r s) :
    Quotient (fuzzyBallSetoid r A) ≃ Fin r ⊕ Fin s :=
  Equiv.ofBijective (Quotient.lift (fuzzyBallProj A) fun _ _ h ↦ h)
    ⟨fun q₁ q₂ h ↦ Quotient.inductionOn₂ q₁ q₂ (fun _ _ h' ↦ Quotient.sound h') h,
      fun y ↦ let ⟨x, hx⟩ := fuzzyBallProj_surjective A y; ⟨Quotient.mk _ x, hx⟩⟩

noncomputable instance instFintypeQuotientFuzzyBallSetoid {r s : ℕ} (A : SPartition r s) :
    Fintype (Quotient (fuzzyBallSetoid r A)) :=
  Fintype.ofEquiv (Fin r ⊕ Fin s) (fuzzyBallVertexEquiv A).symm

noncomputable instance instDecidableEqQuotientFuzzyBallSetoid {r s : ℕ} (A : SPartition r s) :
    DecidableEq (Quotient (fuzzyBallSetoid r A)) :=
  Classical.decEq _

noncomputable instance instDecidableRelFuzzyBallAdj {r s : ℕ} (A : SPartition r s) :
    DecidableRel (fuzzyBall r A).Adj :=
  Classical.decRel _

lemma fuzzyBallVertexEquiv_mk {r s : ℕ} (A : SPartition r s)
    (x : Fin r ⊕ (Fin r × Unit)) :
    fuzzyBallVertexEquiv A (Quotient.mk (fuzzyBallSetoid r A) x) = fuzzyBallProj A x := rfl

lemma isAdmissibleContraction_fuzzyBallSetoid {r s : ℕ} (A : SPartition r s) :
    IsAdmissibleContraction (decoratedCompleteGraph r) (fuzzyBallSetoid r A) := by
  simp only [isAdmissibleContraction_def, SimpleGraph.isSimpleContraction_iff,
    decoratedCompleteGraph]
  refine ⟨?_, ?_⟩
  · intro x y hrel hadj
    rcases x with i | ⟨i, ⟨⟩⟩ <;> rcases y with j | ⟨j, ⟨⟩⟩
    · simp only [SimpleGraph.corona_adj_inl_inl, SimpleGraph.top_adj, ne_eq] at hadj
      exact hadj (Sum.inl.inj hrel)
    · cases hrel
    · cases hrel
    · simp at hadj
  · intro u₁ v₁ u₂ v₂ hadj₁ hadj₂ hu hv
    rcases u₁ with i₁ | ⟨i₁, ⟨⟩⟩ <;> rcases v₁ with j₁ | ⟨j₁, ⟨⟩⟩ <;>
      rcases u₂ with i₂ | ⟨i₂, ⟨⟩⟩ <;> rcases v₂ with j₂ | ⟨j₂, ⟨⟩⟩
    · cases Sum.inl.inj hu; cases Sum.inl.inj hv; exact ⟨rfl, rfl⟩
    · cases hv
    · cases hu
    · cases hu
    · cases hv
    · cases Sum.inl.inj hu; clear hu hv
      simp only [SimpleGraph.corona_adj_inl_inr] at hadj₁ hadj₂
      exact ⟨rfl, by rw [← hadj₁, ← hadj₂]⟩
    · cases hu
    · cases hu
    · cases hu
    · cases hu
    · cases Sum.inl.inj hv; clear hu hv
      simp only [SimpleGraph.corona_adj_inr_inl] at hadj₁ hadj₂
      exact ⟨by rw [hadj₁, hadj₂], rfl⟩
    · simp at hadj₂
    · simp at hadj₁
    · simp at hadj₁
    · simp at hadj₁
    · simp at hadj₁

/-- Explicit simple graph model on `Fin r ⊕ Fin s` isomorphic to `fuzzyBall r A`:
`Sum.inl i` (`i : Fin r`) form a complete graph `K_r`, and `Sum.inr j` (`j : Fin s`) is joined
to each `Sum.inl i` with `A.blockMap i = j`. -/
def fuzzyBallExplicit {r s : ℕ} (A : SPartition r s) : SimpleGraph (Fin r ⊕ Fin s) where
  Adj | .inl i, .inl i' => i ≠ i'
      | .inl i, .inr j => A.blockMap i = j
      | .inr j, .inl i => A.blockMap i = j
      | .inr _, .inr _ => False
  symm.symm | .inl _, .inl _ => Ne.symm
            | .inl _, .inr _ => id
            | .inr _, .inl _ => id
            | .inr _, .inr _ => id
  loopless.irrefl | .inl _ => fun h ↦ h rfl | .inr _ => id

instance instDecidableRelFuzzyBallExplicitAdj {r s : ℕ} (A : SPartition r s) :
    DecidableRel (fuzzyBallExplicit A).Adj
  | .inl i, .inl i' => inferInstanceAs (Decidable (i ≠ i'))
  | .inl i, .inr j => inferInstanceAs (Decidable (A.blockMap i = j))
  | .inr j, .inl i => inferInstanceAs (Decidable (A.blockMap i = j))
  | .inr _, .inr _ => instDecidableFalse

lemma fuzzyBall_isIso_explicit {r s : ℕ} (A : SPartition r s) :
    Nonempty (fuzzyBall r A ≃g fuzzyBallExplicit A) := by
  classical
  let e := fuzzyBallVertexEquiv A
  refine ⟨{ toEquiv := e, map_rel_iff' := fun {q₁ q₂} ↦ ?_ }⟩
  induction q₁ using Quotient.inductionOn with | _ x =>
  induction q₂ using Quotient.inductionOn with | _ y =>
  simp only [e, fuzzyBallVertexEquiv_mk, fuzzyBall, contractGraph_def, contractVertices_adj,
    decoratedCompleteGraph]
  refine ⟨?_, ?_⟩
  · intro hadj
    rcases x with i | ⟨i, ⟨⟩⟩ <;> rcases y with j | ⟨j, ⟨⟩⟩
    · exact ⟨fun h ↦ hadj (Sum.inl.inj (Quotient.exact h)),
        ⟨.inl i, .inl j, rfl, rfl, hadj⟩⟩
    · dsimp [fuzzyBallProj, fuzzyBallExplicit] at hadj
      refine ⟨?_, ⟨.inl i, .inr (i, ()), rfl,
        Quotient.sound (show @HasEquiv.Equiv _
          (@instHasEquivOfSetoid _ (fuzzyBallSetoid r A)) (.inr (i, ())) (.inr (j, ())) from
          congrArg Sum.inr hadj),
        by simp⟩⟩
      intro h; cases (Quotient.exact h)
    · dsimp [fuzzyBallProj, fuzzyBallExplicit] at hadj
      refine ⟨?_, ⟨.inr (j, ()), .inl j,
        Quotient.sound (show @HasEquiv.Equiv _
          (@instHasEquivOfSetoid _ (fuzzyBallSetoid r A)) (.inr (j, ())) (.inr (i, ())) from
          congrArg Sum.inr hadj),
        rfl, by simp⟩⟩
      intro h; cases (Quotient.exact h)
    · exact False.elim hadj
  · rintro ⟨_, x', y', hx', hy', hadj⟩
    have hx_eq : fuzzyBallProj A x' = fuzzyBallProj A x := Quotient.exact hx'
    have hy_eq : fuzzyBallProj A y' = fuzzyBallProj A y := Quotient.exact hy'
    rw [← hx_eq, ← hy_eq]
    rcases x' with i | ⟨i, ⟨⟩⟩ <;> rcases y' with j | ⟨j, ⟨⟩⟩
    · simp only [SimpleGraph.corona_adj_inl_inl, SimpleGraph.top_adj, ne_eq] at hadj
      exact hadj
    · simp only [SimpleGraph.corona_adj_inl_inr] at hadj
      subst hadj; rfl
    · simp only [SimpleGraph.corona_adj_inr_inl] at hadj
      subst hadj; rfl
    · simp only [SimpleGraph.corona_adj_inr_inr, SimpleGraph.bot_adj] at hadj
      exact False.elim hadj.2

lemma degree_fuzzyBallExplicit_inl {r s : ℕ} (A : SPartition r s) (i : Fin r) :
    (fuzzyBallExplicit A).degree (Sum.inl i) = r := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsplit : (fuzzyBallExplicit A).neighborFinset (Sum.inl i) =
      ((Finset.univ.erase i).map Function.Embedding.inl) ∪
        ({Sum.inr (A.blockMap i)} : Finset (Fin r ⊕ Fin s)) := by
    ext x
    rcases x with i' | j
    · rw [SimpleGraph.mem_neighborFinset]; simp [fuzzyBallExplicit, ne_comm]
    · rw [SimpleGraph.mem_neighborFinset]; simp [fuzzyBallExplicit, eq_comm]
  have hdisj : Disjoint ((Finset.univ.erase i).map Function.Embedding.inl)
      ({Sum.inr (A.blockMap i)} : Finset (Fin r ⊕ Fin s)) := by
    simp
  rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, Finset.card_singleton]
  have hi := i.2
  omega

lemma degree_fuzzyBallExplicit_inr {r s : ℕ} (A : SPartition r s) (j : Fin s) :
    (fuzzyBallExplicit A).degree (Sum.inr j) = A.part j := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← A.card_fiber_blockMap j]
  refine (Finset.card_bij
    (fun (i : Fin r) (_ : i ∈ Finset.univ.filter fun i ↦ A.blockMap i = j) ↦ Sum.inl i)
    (fun i hi ↦ by rw [SimpleGraph.mem_neighborFinset]; exact (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h ↦ Sum.inl.inj h)
    (fun x hx ↦ by
      rw [SimpleGraph.mem_neighborFinset] at hx
      rcases x with i | j'
      · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
      · simp [fuzzyBallExplicit] at hx)).symm

lemma graphOrder_fuzzyBall {r s : ℕ} (A : SPartition r s) :
    graphOrder (fuzzyBall r A) = r + s := by
  rw [graphOrder_def, Fintype.card_congr (fuzzyBallVertexEquiv A), Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin]

lemma hasNoIsolatedVertices_decoratedCompleteGraph {r : ℕ} (hr : 2 ≤ r) :
    HasNoIsolatedVertices (decoratedCompleteGraph r) := by
  dsimp only [decoratedCompleteGraph]
  intro v; rcases v with i | p
  · rw [degree_corona_top_bot_inl]; omega
  · rw [degree_corona_top_bot_inr]; exact Nat.one_pos

lemma hasNoIsolatedVertices_fuzzyBall {r s : ℕ} (hr : 2 ≤ r) (A : SPartition r s) :
    HasNoIsolatedVertices (fuzzyBall r A) := by
  dsimp only [fuzzyBall]
  intro q
  convert (isAdmissibleContraction_fuzzyBallSetoid A).degree_pos_contractVertices
    (hasNoIsolatedVertices_decoratedCompleteGraph hr) q
  apply SimpleGraph.ext; funext u v; rfl

lemma connected_fuzzyBall {r s : ℕ} (hr : 2 ≤ r) (A : SPartition r s) :
    (fuzzyBall r A).Connected := by
  obtain ⟨φ⟩ := fuzzyBall_isIso_explicit A
  let v₀ : Fin r ⊕ Fin s := .inl ⟨0, by omega⟩
  have hreach : ∀ x : Fin r ⊕ Fin s, (fuzzyBallExplicit A).Reachable v₀ x := by
    have h_inl : ∀ i : Fin r, (fuzzyBallExplicit A).Reachable v₀ (.inl i) := by
      intro i
      by_cases hi : (⟨0, by omega⟩ : Fin r) = i
      · subst hi; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable hi
    rintro (i | j)
    · exact h_inl i
    · obtain ⟨i, hi⟩ := A.blockMap_surjective j
      exact (h_inl i).trans (SimpleGraph.Adj.reachable (by simp [fuzzyBallExplicit, hi]))
  have : Nonempty (Quotient (fuzzyBallSetoid r A)) := ⟨φ.symm v₀⟩
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have hu : (fuzzyBall r A).Reachable (φ.symm v₀) u := by
    obtain ⟨w⟩ := hreach (φ u)
    simpa using (w.map φ.symm.toHom).reachable
  have hv : (fuzzyBall r A).Reachable (φ.symm v₀) v := by
    obtain ⟨w⟩ := hreach (φ v)
    simpa using (w.map φ.symm.toHom).reachable
  exact hu.symm.trans hv

lemma card_edgeFinset_fuzzyBall {r s : ℕ} (A : SPartition r s) :
    #(fuzzyBall r A).edgeFinset = #(decoratedCompleteGraph r).edgeFinset := by
  classical
  rw [← (isAdmissibleContraction_fuzzyBallSetoid A).card_edgeFinset_contractVertices]
  congr 1
  ext e
  rcases e with ⟨u, v⟩
  simp only [SimpleGraph.mem_edgeFinset]
  rfl

/-- Degree multiset of `fuzzyBall r A` equals `Multiset.replicate r r + A.multiset`
(Proof of Theorem 4.2, Eq. at line 1590). -/
theorem degree_multiset_fuzzyBall {r s : ℕ} (A : SPartition r s) :
    (Finset.univ.val.map fun v ↦ (fuzzyBall r A).degree v) =
      Multiset.replicate r r + A.multiset := by
  classical
  obtain ⟨φ⟩ := fuzzyBall_isIso_explicit A
  have hmap : (Finset.univ.val.map fun v ↦ (fuzzyBall r A).degree v) =
      (Finset.univ.val.map fun v ↦ (fuzzyBallExplicit A).degree v) := by
    have huniv : (Finset.univ : Finset (Fin r ⊕ Fin s)).val = Finset.univ.val.map φ := by
      have hm : (Finset.univ.map φ.toEquiv.toEmbedding : Finset (Fin r ⊕ Fin s)) = Finset.univ :=
        Finset.eq_univ_of_forall fun w ↦ Finset.mem_map.mpr
          ⟨φ.symm w, Finset.mem_univ _, φ.apply_symm_apply w⟩
      exact (congrArg Finset.val hm).symm
    rw [huniv, Multiset.map_map]
    exact Multiset.map_congr rfl fun v _ ↦ (φ.degree_eq v).symm
  have huniv_val : (Finset.univ : Finset (Fin r ⊕ Fin s)).val =
      Finset.univ.val.map Sum.inl + Finset.univ.val.map Sum.inr := by
    refine Multiset.ext.mpr fun x ↦ ?_
    rcases x with i | j <;> simp [Finset.filter_eq']
  rw [hmap, huniv_val, Multiset.map_add, Multiset.map_map, Multiset.map_map]
  congr 1
  · simp only [Function.comp_apply, degree_fuzzyBallExplicit_inl]
    change Multiset.map (Function.const (Fin r) r) Finset.univ.val = Multiset.replicate r r
    rw [Finset.val_univ_fin, Multiset.map_coe, ← Multiset.coe_replicate, Multiset.coe_eq_coe]
    exact List.Perm.of_eq (List.ext_getElem (by simp) fun i h1 h2 ↦ by simp)
  · simp only [Function.comp_apply, degree_fuzzyBallExplicit_inr]
    exact A.map_part_eq_multiset

lemma degreeList_fuzzyBall_ne_of_ne {r s : ℕ} {A B : SPartition r s} (hne : A ≠ B) :
    degreeList (fuzzyBall r A) ≠ degreeList (fuzzyBall r B) := by
  intro heq
  have hmult : (Finset.univ.val.map fun v ↦ (fuzzyBall r A).degree v) =
      (Finset.univ.val.map fun v ↦ (fuzzyBall r B).degree v) := by
    rw [← coe_degreeList, ← coe_degreeList, heq]
  rw [degree_multiset_fuzzyBall, degree_multiset_fuzzyBall] at hmult
  exact hne (SPartition.ext (add_left_cancel hmult))

/-! ### 4.1.2 Second Contraction `fuzzyBall r A → K_{r+1}` and Spectral Determination -/

/-- Projection collapsing all `s` contracted pendant vertices of `fuzzyBall r A` into a single
apex vertex (`Sum.inr ()`), producing `K_{r+1}` on `Fin r ⊕ Unit`. -/
noncomputable def fuzzyBallToApex {r s : ℕ} (A : SPartition r s) :
    Quotient (fuzzyBallSetoid r A) → Fin r ⊕ Unit :=
  fun q ↦ match fuzzyBallVertexEquiv A q with
    | .inl i => .inl i
    | .inr _ => .inr ()

lemma fuzzyBallToApex_surjective {r s : ℕ} (hs : 1 ≤ s) (A : SPartition r s) :
    Function.Surjective (fuzzyBallToApex A) := by
  rintro (i | ⟨⟩)
  · refine ⟨(fuzzyBallVertexEquiv A).symm (.inl i), ?_⟩
    simp [fuzzyBallToApex]
  · let j₀ : Fin s := ⟨0, hs⟩
    refine ⟨(fuzzyBallVertexEquiv A).symm (.inr j₀), ?_⟩
    simp [fuzzyBallToApex]

/-- Equivalence relation identifying the `s` contracted pendant vertices of `fuzzyBall r A`. -/
noncomputable def fuzzyBallApexSetoid (r : ℕ) {s : ℕ} (A : SPartition r s) :
    Setoid (Quotient (fuzzyBallSetoid r A)) :=
  Setoid.ker (fuzzyBallToApex A)

lemma isAdmissibleContraction_fuzzyBallApexSetoid {r s : ℕ} (A : SPartition r s) :
    IsAdmissibleContraction (fuzzyBall r A) (fuzzyBallApexSetoid r A) := by
  classical
  have hadj_to_exp : ∀ {q₁ q₂ : Quotient (fuzzyBallSetoid r A)},
      (fuzzyBall r A).Adj q₁ q₂ →
        (fuzzyBallExplicit A).Adj (fuzzyBallVertexEquiv A q₁) (fuzzyBallVertexEquiv A q₂) := by
    intro q₁ q₂ hadj
    induction q₁ using Quotient.inductionOn with | _ x =>
    induction q₂ using Quotient.inductionOn with | _ y =>
    simp only [fuzzyBall, contractGraph_def, contractVertices_adj] at hadj
    rcases hadj with ⟨_, x', y', hx', hy', hxy⟩
    have hx_eq : fuzzyBallProj A x' = fuzzyBallProj A x := Quotient.exact hx'
    have hy_eq : fuzzyBallProj A y' = fuzzyBallProj A y := Quotient.exact hy'
    simp only [fuzzyBallVertexEquiv_mk, ← hx_eq, ← hy_eq]
    rcases x' with i | ⟨i, ⟨⟩⟩ <;> rcases y' with j | ⟨j, ⟨⟩⟩
    · simp only [decoratedCompleteGraph, SimpleGraph.corona_adj_inl_inl, SimpleGraph.top_adj,
        ne_eq] at hxy
      exact hxy
    · simp only [decoratedCompleteGraph, SimpleGraph.corona_adj_inl_inr] at hxy
      subst hxy; rfl
    · simp only [decoratedCompleteGraph, SimpleGraph.corona_adj_inr_inl] at hxy
      subst hxy; rfl
    · simp only [decoratedCompleteGraph, SimpleGraph.corona_adj_inr_inr,
        SimpleGraph.bot_adj] at hxy
      exact False.elim hxy.2
  rw [isAdmissibleContraction_def, SimpleGraph.isSimpleContraction_iff]
  refine ⟨?_, ?_⟩
  · intro q₁ q₂ hrel hadj
    have h1 : fuzzyBallToApex A q₁ = fuzzyBallToApex A q₂ := hrel
    have hadj_exp := hadj_to_exp hadj
    dsimp only [fuzzyBallToApex] at h1
    rcases hq1 : fuzzyBallVertexEquiv A q₁ with i₁ | j₁ <;>
      rcases hq2 : fuzzyBallVertexEquiv A q₂ with i₂ | j₂
    · rw [hq1, hq2] at h1 hadj_exp
      exact hadj_exp (Sum.inl.inj h1)
    · rw [hq1, hq2] at h1; cases h1
    · rw [hq1, hq2] at h1; cases h1
    · rw [hq1, hq2] at hadj_exp; exact hadj_exp
  · intro u₁ v₁ u₂ v₂ hadj₁ hadj₂ hu hv
    have he₁ := hadj_to_exp hadj₁
    have he₂ := hadj_to_exp hadj₂
    have hu' : fuzzyBallToApex A u₁ = fuzzyBallToApex A u₂ := hu
    have hv' : fuzzyBallToApex A v₁ = fuzzyBallToApex A v₂ := hv
    dsimp only [fuzzyBallToApex] at hu' hv'
    rcases h_u1 : fuzzyBallVertexEquiv A u₁ with i₁ | k₁ <;>
      rcases h_v1 : fuzzyBallVertexEquiv A v₁ with j₁ | l₁ <;>
      rcases h_u2 : fuzzyBallVertexEquiv A u₂ with i₂ | k₂ <;>
      rcases h_v2 : fuzzyBallVertexEquiv A v₂ with j₂ | l₂
    · rw [h_u1, h_u2] at hu'; cases Sum.inl.inj hu'
      rw [h_v1, h_v2] at hv'; cases Sum.inl.inj hv'
      exact ⟨(fuzzyBallVertexEquiv A).injective (h_u1.trans h_u2.symm),
        (fuzzyBallVertexEquiv A).injective (h_v1.trans h_v2.symm)⟩
    · rw [h_v1, h_v2] at hv'; cases hv'
    · rw [h_u1, h_u2] at hu'; cases hu'
    · rw [h_u1, h_u2] at hu'; cases hu'
    · rw [h_v1, h_v2] at hv'; cases hv'
    · rw [h_u1, h_u2] at hu'; cases Sum.inl.inj hu'
      rw [h_u1, h_v1] at he₁; dsimp [fuzzyBallExplicit] at he₁
      rw [h_u2, h_v2] at he₂; dsimp [fuzzyBallExplicit] at he₂
      subst he₁ he₂
      exact ⟨(fuzzyBallVertexEquiv A).injective (h_u1.trans h_u2.symm),
        (fuzzyBallVertexEquiv A).injective (h_v1.trans h_v2.symm)⟩
    · rw [h_u1, h_u2] at hu'; cases hu'
    · rw [h_u1, h_u2] at hu'; cases hu'
    · rw [h_u1, h_u2] at hu'; cases hu'
    · rw [h_u1, h_u2] at hu'; cases hu'
    · rw [h_v1, h_v2] at hv'; cases Sum.inl.inj hv'
      rw [h_u1, h_v1] at he₁; dsimp [fuzzyBallExplicit] at he₁
      rw [h_u2, h_v2] at he₂; dsimp [fuzzyBallExplicit] at he₂
      subst he₁ he₂
      exact ⟨(fuzzyBallVertexEquiv A).injective (h_u1.trans h_u2.symm),
        (fuzzyBallVertexEquiv A).injective (h_v1.trans h_v2.symm)⟩
    · rw [h_v1, h_v2] at hv'; cases hv'
    · rw [h_u1, h_v1] at he₁; exact False.elim he₁
    · rw [h_u1, h_v1] at he₁; exact False.elim he₁
    · rw [h_u1, h_v1] at he₁; exact False.elim he₁
    · rw [h_u1, h_v1] at he₁; exact False.elim he₁

lemma contractGraph_fuzzyBallApexSetoid_iso_completeGraph {r s : ℕ} (hs : 1 ≤ s)
    (A : SPartition r s) :
    Nonempty (contractGraph (fuzzyBall r A) (fuzzyBallApexSetoid r A) ≃g
      (⊤ : SimpleGraph (Fin (r + 1)))) := by
  classical
  let e1 : Quotient (fuzzyBallApexSetoid r A) ≃ Fin r ⊕ Unit :=
    Equiv.ofBijective (Quotient.lift (fuzzyBallToApex A) fun _ _ h ↦ h)
      ⟨fun q₁ q₂ h ↦ Quotient.inductionOn₂ q₁ q₂ (fun _ _ h' ↦ Quotient.sound h') h,
        fun y ↦ let ⟨x, hx⟩ := fuzzyBallToApex_surjective hs A y; ⟨Quotient.mk _ x, hx⟩⟩
  let e2 : Fin r ⊕ Unit ≃ Fin (r + 1) :=
    ((Equiv.refl (Fin r)).sumCongr (Equiv.equivPUnit (Fin 1)).symm).trans finSumFinEquiv
  refine ⟨{ toEquiv := e1.trans e2, map_rel_iff' := fun {c₁ c₂} ↦ ?_ }⟩
  induction c₁ using Quotient.inductionOn with | _ q₁ =>
  induction c₂ using Quotient.inductionOn with | _ q₂ =>
  have he1_mk : ∀ q, e1 (Quotient.mk (fuzzyBallApexSetoid r A) q) = fuzzyBallToApex A q :=
    fun _ ↦ rfl
  simp only [Equiv.trans_apply, he1_mk, top_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq,
    contractGraph_def, contractVertices_adj]
  refine ⟨?_, ?_⟩
  · intro hne
    have hq_ne : Quotient.mk (fuzzyBallApexSetoid r A) q₁ ≠
        Quotient.mk (fuzzyBallApexSetoid r A) q₂ :=
      fun h ↦ hne (Quotient.exact h)
    refine ⟨hq_ne, ?_⟩
    dsimp only [fuzzyBallToApex] at hne
    rcases h1 : fuzzyBallVertexEquiv A q₁ with i₁ | j₁ <;>
      rcases h2 : fuzzyBallVertexEquiv A q₂ with i₂ | j₂
    · refine ⟨q₁, q₂, rfl, rfl, ?_⟩
      have hi_ne : i₁ ≠ i₂ := fun h ↦ hne (by simp [h1, h2, h])
      induction q₁ using Quotient.inductionOn with | _ x =>
      induction q₂ using Quotient.inductionOn with | _ y =>
      simp only [fuzzyBallVertexEquiv_mk] at h1 h2
      refine ⟨fun h ↦ hi_ne (Sum.inl.inj (h1.symm.trans ((Quotient.exact h).trans h2))),
        x, y, rfl, rfl, ?_⟩
      rcases x with ix | ⟨ix, ⟨⟩⟩ <;> rcases y with iy | ⟨iy, ⟨⟩⟩
      · simp only [fuzzyBallProj, Sum.inl.injEq] at h1 h2; subst h1 h2; exact hi_ne
      · simp [fuzzyBallProj] at h2
      · simp [fuzzyBallProj] at h1
      · simp [fuzzyBallProj] at h1
    · let q_core := (fuzzyBallVertexEquiv A).symm (.inl i₁)
      let q_pend := (fuzzyBallVertexEquiv A).symm (.inr (A.blockMap i₁))
      refine ⟨q_core, q_pend, Quotient.sound ?_, Quotient.sound ?_, ?_⟩
      · change fuzzyBallToApex A q_core = fuzzyBallToApex A q₁
        dsimp only [fuzzyBallToApex, q_core]; simp [h1]
      · change fuzzyBallToApex A q_pend = fuzzyBallToApex A q₂
        dsimp only [fuzzyBallToApex, q_pend]; simp [h2]
      · refine ⟨fun h ↦ by
            have := congrArg (fuzzyBallVertexEquiv A) h
            simp [q_core, q_pend] at this,
          .inl i₁, .inr (i₁, ()), ?_, ?_, by simp [decoratedCompleteGraph]⟩
        · apply (fuzzyBallVertexEquiv A).injective
          simp [q_core, fuzzyBallVertexEquiv_mk, fuzzyBallProj]
        · apply (fuzzyBallVertexEquiv A).injective
          simp [q_pend, fuzzyBallVertexEquiv_mk, fuzzyBallProj]
    · let q_pend := (fuzzyBallVertexEquiv A).symm (.inr (A.blockMap i₂))
      let q_core := (fuzzyBallVertexEquiv A).symm (.inl i₂)
      refine ⟨q_pend, q_core, Quotient.sound ?_, Quotient.sound ?_, ?_⟩
      · change fuzzyBallToApex A q_pend = fuzzyBallToApex A q₁
        dsimp only [fuzzyBallToApex, q_pend]; simp [h1]
      · change fuzzyBallToApex A q_core = fuzzyBallToApex A q₂
        dsimp only [fuzzyBallToApex, q_core]; simp [h2]
      · refine ⟨fun h ↦ by
            have := congrArg (fuzzyBallVertexEquiv A) h
            simp [q_pend, q_core] at this,
          .inr (i₂, ()), .inl i₂, ?_, ?_, by simp [decoratedCompleteGraph]⟩
        · apply (fuzzyBallVertexEquiv A).injective
          simp [q_pend, fuzzyBallVertexEquiv_mk, fuzzyBallProj]
        · apply (fuzzyBallVertexEquiv A).injective
          simp [q_core, fuzzyBallVertexEquiv_mk, fuzzyBallProj]
    · exfalso; apply hne; simp [h1, h2]
  · rintro ⟨hne, q₁', q₂', hq₁', hq₂', _⟩ h_eq
    have hrel : (fuzzyBallApexSetoid r A).r q₁' q₂' :=
      (Quotient.exact hq₁').trans (h_eq.trans (Quotient.exact hq₂').symm)
    exact hne (hq₁'.symm.trans ((Quotient.sound (show @HasEquiv.Equiv _
      (@instHasEquivOfSetoid _ (fuzzyBallApexSetoid r A)) q₁' q₂' from hrel)).trans hq₂'))

/-- **Corollary 4.3 (`\label{cor:fuzzy-ball}`, standard Laplacian)**:
exact multiset spectrum of `\Delta_{\widehat{K}_r(A)}`. -/
theorem fuzzyBall_laplacianSpectrum_multiset {r s : ℕ} (hr : 2 ≤ r) (A : SPartition r s) :
    ((laplacianSpectrum (fuzzyBall r A) : List ℝ) : Multiset ℝ) =
      Multiset.replicate (s - 1) ((2 * (r : ℝ) + 1 - Real.sqrt (4 * r + 1)) / (2 * r)) +
        Multiset.replicate (s - 1) ((2 * (r : ℝ) + 1 + Real.sqrt (4 * r + 1)) / (2 * r)) +
        Multiset.replicate (r - s + 1) (1 + 1 / (r : ℝ)) + {(0 : ℝ)} := by
  classical
  obtain ⟨hs1, hsr⟩ := A.one_le_of_pos (by omega : 0 < r)
  have hrpos : (0 : ℝ) < r := by positivity
  obtain ⟨φ_apex⟩ := contractGraph_fuzzyBallApexSetoid_iso_completeGraph hs1 A
  have hchar_apex :
      (contractGraph (fuzzyBall r A) (fuzzyBallApexSetoid r A)).normLapMatrix.charpoly =
        (⊤ : SimpleGraph (Fin (r + 1))).normLapMatrix.charpoly :=
    φ_apex.charpoly_normLapMatrix_eq
  have hmult_apex : HasMultiplicityInSpec ({1 + 1 / (r : ℝ)} : Finset ℝ).val r
      (contractGraph (fuzzyBall r A) (fuzzyBallApexSetoid r A)) := by
    rw [hasMultiplicityInSpec_def, coe_laplacianSpectrum_eq_roots_charpoly, hchar_apex,
      roots_charpoly_normLapMatrix_top (by omega : 2 ≤ r + 1)]
    have hr1 : ((r + 1 : ℕ) : ℝ) - 1 = (r : ℝ) := by push_cast; ring
    rw [hr1, Nat.add_sub_cancel, Finset.singleton_val, Multiset.nsmul_singleton]
    exact Multiset.le_add_left _ _
  have hshrink1 : shrinkingNumber (decoratedCompleteGraph r) (fuzzyBallSetoid r A) = r - s := by
    rw [shrinkingNumber_def, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_unit, mul_one, Fintype.card_congr (fuzzyBallVertexEquiv A), Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin]
    omega
  have hshrink2 : shrinkingNumber (fuzzyBall r A) (fuzzyBallApexSetoid r A) = s - 1 := by
    rw [shrinkingNumber_def, ← graphOrder_def, graphOrder_fuzzyBall,
      Fintype.card_congr φ_apex.toEquiv, Fintype.card_fin]
    omega
  let m1 := (2 * (r : ℝ) + 1 - Real.sqrt (4 * r + 1)) / (2 * r)
  let p1 := (2 * (r : ℝ) + 1 + Real.sqrt (4 * r + 1)) / (2 * r)
  let q1 := 1 + 1 / (r : ℝ)
  have hsq_pos : 0 < Real.sqrt ((r : ℝ) * 4 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hsq_gt_one : 1 < Real.sqrt ((r : ℝ) * 4 + 1) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt ((r : ℝ) * 4 + 1) :=
        Real.sqrt_lt_sqrt zero_le_one (by linarith [show (2 : ℝ) ≤ r by exact_mod_cast hr])
  have hm1_ne_p1 : m1 ≠ p1 := by
    dsimp only [m1, p1]; intro h
    have := congrArg (· * (2 * (r : ℝ))) h; field_simp [hrpos.ne'] at this; linarith
  have hm1_ne_q1 : m1 ≠ q1 := by
    dsimp only [m1, q1]; intro h
    have := congrArg (· * (2 * (r : ℝ))) h; field_simp [hrpos.ne'] at this; linarith
  have hp1_ne_q1 : p1 ≠ q1 := by
    dsimp only [p1, q1]; intro h
    have := congrArg (· * (2 * (r : ℝ))) h; field_simp [hrpos.ne'] at this; linarith
  let W : Bool → Type := Bool.rec (Fin r ⊕ (Fin r × Unit)) (Quotient (fuzzyBallApexSetoid r A))
  let instW : ∀ b : Bool, Fintype (W b) := Bool.rec inferInstance inferInstance
  let instDecW : ∀ b : Bool, DecidableEq (W b) := Bool.rec inferInstance inferInstance
  let G_aux : ∀ b : Bool, SimpleGraph (W b) :=
    Bool.rec (decoratedCompleteGraph r) (contractGraph (fuzzyBall r A) (fuzzyBallApexSetoid r A))
  let instRelG : ∀ b : Bool, DecidableRel (G_aux b).Adj := Bool.rec inferInstance inferInstance
  let Λ : Bool → Finset ℝ := Bool.rec {m1, p1} {q1}
  let t' : Bool → ℕ := Bool.rec 0 (s - 1)
  let t'' : Bool → ℕ := Bool.rec (r - s) 0
  let mu : Bool → ℕ := Bool.rec (r - 1) r
  have hbr : ∀ b : Bool, @SpectralBracketing _ (W b) _ _ (instW b) (instDecW b)
      (G_aux b) (fuzzyBall r A) (instRelG b) _ (t' b) (t'' b) := by
    intro b; cases b
    · dsimp only [G_aux, t', t'', instW, instDecW, instRelG]
      rw [← hshrink1]
      exact contraction_spectralBracketing (decoratedCompleteGraph r) (fuzzyBallSetoid r A)
        (hasNoIsolatedVertices_decoratedCompleteGraph hr)
        (isAdmissibleContraction_fuzzyBallSetoid A)
    · dsimp only [G_aux, t', t'', instW, instDecW, instRelG]
      rw [← hshrink2]
      exact contraction_spectralBracketing_symm (fuzzyBall r A) (fuzzyBallApexSetoid r A)
        (hasNoIsolatedVertices_fuzzyBall hr A)
        (isAdmissibleContraction_fuzzyBallApexSetoid A)
  have hmult : ∀ b : Bool, @HasMultiplicityInSpec (W b) (instW b) (instDecW b)
      (Λ b).val (mu b) (G_aux b) (instRelG b) := by
    intro b; cases b
    · exact (decoratedCompleteGraph_eigenvalues_multiplicity hr).1
    · exact hmult_apex
  have hdisj : Pairwise (Disjoint on Λ) := by
    intro b₁ b₂ hne
    cases b₁ <;> cases b₂
    · exact (hne rfl).elim
    · rw [Function.onFun, Finset.disjoint_singleton_right]
      simp [Λ, hm1_ne_q1.symm, hp1_ne_q1.symm]
    · rw [Function.onFun, Finset.disjoint_singleton_left]
      simp [Λ, hm1_ne_q1.symm, hp1_ne_q1.symm]
    · exact (hne rfl).elim
  have hcard1 : (Λ false).card = 2 := Finset.card_pair hm1_ne_p1
  have hcard2 : (Λ true).card = 1 := Finset.card_singleton q1
  have hcard : graphOrder (fuzzyBall r A) =
      (∑ b : Bool, (mu b - (t' b + t'' b)) * (Λ b).card) + 1 := by
    rw [graphOrder_fuzzyBall, Fintype.sum_bool]
    dsimp only [mu, t', t'']
    rw [hcard1, hcard2]
    omega
  have hspec := @laplacianSpectrum_eq_of_one_missing _ _ _ (fuzzyBall r A) _
    (hasNoIsolatedVertices_fuzzyBall hr A) Bool _ W instW instDecW G_aux instRelG
    Λ t' t'' mu hbr hmult hdisj hcard
  rw [Fintype.sum_bool, Fintype.sum_bool] at hspec
  dsimp only [mu, t', t'', Λ] at hspec
  have hpair_mp1 : ({m1, p1} : Finset ℝ).val = {m1} + {p1} := by
    simp [Finset.insert_val_of_notMem (Finset.notMem_singleton.mpr hm1_ne_p1)]
  rw [hpair_mp1, Finset.singleton_val, Finset.sum_pair hm1_ne_p1,
    Finset.sum_singleton, graphOrder_fuzzyBall] at hspec
  have hsub1 : r - 1 - (0 + (r - s)) = s - 1 := by omega
  have hsub2 : r - (s - 1 + 0) = r - s + 1 := by omega
  rw [hsub1, hsub2, nsmul_add, Multiset.nsmul_singleton, Multiset.nsmul_singleton,
    Multiset.nsmul_singleton] at hspec
  have htr_zero : ((r + s : ℕ) : ℝ) -
      (((r - s + 1 : ℕ) : ℝ) * q1 + ((s - 1 : ℕ) : ℝ) * (m1 + p1)) = 0 := by
    have hs_cast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub hs1, Nat.cast_one]
    have hrs_cast : ((r - s + 1 : ℕ) : ℝ) = (r : ℝ) - (s : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hsr]; push_cast; ring
    rw [hs_cast, hrs_cast]
    dsimp only [m1, p1, q1]
    push_cast
    field_simp [hrpos.ne']
    ring
  rw [htr_zero] at hspec
  exact hspec.trans (by abel)

/-- **Corollary 4.3 (`\label{cor:fuzzy-ball}`, signless standard Laplacian)**:
exact multiset spectrum of `\Delta_{\widehat{K}_r(A)^+}`. -/
theorem fuzzyBall_signlessSpectrum_multiset {r s : ℕ} (hr : 2 ≤ r) (A : SPartition r s) :
    ((signlessSpectrum (fuzzyBall r A) : List ℝ) : Multiset ℝ) =
      Multiset.replicate (s - 1) ((2 * (r : ℝ) - 1 - Real.sqrt (4 * r + 1)) / (2 * r)) +
        Multiset.replicate (s - 1) ((2 * (r : ℝ) - 1 + Real.sqrt (4 * r + 1)) / (2 * r)) +
        Multiset.replicate (r - s + 1) (1 - 1 / (r : ℝ)) + {(2 : ℝ)} := by
  classical
  obtain ⟨hs1, hsr⟩ := A.one_le_of_pos (by omega : 0 < r)
  have hrpos : (0 : ℝ) < r := by positivity
  obtain ⟨φ_apex⟩ := contractGraph_fuzzyBallApexSetoid_iso_completeGraph hs1 A
  have hchar_apex :
      (contractGraph (fuzzyBall r A) (fuzzyBallApexSetoid r A)).normSignlessLapMatrix.charpoly =
        (⊤ : SimpleGraph (Fin (r + 1))).normSignlessLapMatrix.charpoly :=
    φ_apex.charpoly_normSignlessLapMatrix_eq
  have hmult_apex : HasMultiplicityInSignlessSpec ({1 - 1 / (r : ℝ)} : Finset ℝ).val r
      (contractGraph (fuzzyBall r A) (fuzzyBallApexSetoid r A)) := by
    rw [hasMultiplicityInSignlessSpec_def, coe_signlessSpectrum_eq_roots_charpoly, hchar_apex,
      roots_charpoly_normSignlessLapMatrix_top (by omega : 2 ≤ r + 1)]
    have hr1 : ((r + 1 : ℕ) : ℝ) - 1 = (r : ℝ) := by push_cast; ring
    rw [hr1, Nat.add_sub_cancel, Finset.singleton_val, Multiset.nsmul_singleton]
    exact Multiset.le_add_left _ _
  have hshrink1 : shrinkingNumber (decoratedCompleteGraph r) (fuzzyBallSetoid r A) = r - s := by
    rw [shrinkingNumber_def, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_unit, mul_one, Fintype.card_congr (fuzzyBallVertexEquiv A), Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin]
    omega
  have hshrink2 : shrinkingNumber (fuzzyBall r A) (fuzzyBallApexSetoid r A) = s - 1 := by
    rw [shrinkingNumber_def, ← graphOrder_def, graphOrder_fuzzyBall,
      Fintype.card_congr φ_apex.toEquiv, Fintype.card_fin]
    omega
  let m2 := (2 * (r : ℝ) - 1 - Real.sqrt (4 * r + 1)) / (2 * r)
  let p2 := (2 * (r : ℝ) - 1 + Real.sqrt (4 * r + 1)) / (2 * r)
  let q2 := 1 - 1 / (r : ℝ)
  have hsq_pos : 0 < Real.sqrt ((r : ℝ) * 4 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hsq_gt_one : 1 < Real.sqrt ((r : ℝ) * 4 + 1) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt ((r : ℝ) * 4 + 1) :=
        Real.sqrt_lt_sqrt zero_le_one (by linarith [show (2 : ℝ) ≤ r by exact_mod_cast hr])
  have hm2_ne_p2 : m2 ≠ p2 := by
    dsimp only [m2, p2]; intro h
    have := congrArg (· * (2 * (r : ℝ))) h; field_simp [hrpos.ne'] at this; linarith
  have hm2_ne_q2 : m2 ≠ q2 := by
    dsimp only [m2, q2]; intro h
    have := congrArg (· * (2 * (r : ℝ))) h; field_simp [hrpos.ne'] at this; linarith
  have hp2_ne_q2 : p2 ≠ q2 := by
    dsimp only [p2, q2]; intro h
    have := congrArg (· * (2 * (r : ℝ))) h; field_simp [hrpos.ne'] at this; linarith
  let W : Bool → Type := Bool.rec (Fin r ⊕ (Fin r × Unit)) (Quotient (fuzzyBallApexSetoid r A))
  let instW : ∀ b : Bool, Fintype (W b) := Bool.rec inferInstance inferInstance
  let instDecW : ∀ b : Bool, DecidableEq (W b) := Bool.rec inferInstance inferInstance
  let G_aux : ∀ b : Bool, SimpleGraph (W b) :=
    Bool.rec (decoratedCompleteGraph r) (contractGraph (fuzzyBall r A) (fuzzyBallApexSetoid r A))
  let instRelG : ∀ b : Bool, DecidableRel (G_aux b).Adj := Bool.rec inferInstance inferInstance
  let Λ : Bool → Finset ℝ := Bool.rec {m2, p2} {q2}
  let t' : Bool → ℕ := Bool.rec 0 (s - 1)
  let t'' : Bool → ℕ := Bool.rec (r - s) 0
  let mu : Bool → ℕ := Bool.rec (r - 1) r
  have hbr : ∀ b : Bool, @SignlessSpectralBracketing _ (W b) _ _ (instW b) (instDecW b)
      (G_aux b) (fuzzyBall r A) (instRelG b) _ (t' b) (t'' b) := by
    intro b; cases b
    · dsimp only [G_aux, t', t'', instW, instDecW, instRelG]
      rw [← hshrink1]
      exact contraction_signlessSpectralBracketing (decoratedCompleteGraph r) (fuzzyBallSetoid r A)
        (hasNoIsolatedVertices_decoratedCompleteGraph hr)
        (isAdmissibleContraction_fuzzyBallSetoid A)
    · dsimp only [G_aux, t', t'', instW, instDecW, instRelG]
      rw [← hshrink2]
      exact contraction_signlessSpectralBracketing_symm (fuzzyBall r A) (fuzzyBallApexSetoid r A)
        (hasNoIsolatedVertices_fuzzyBall hr A)
        (isAdmissibleContraction_fuzzyBallApexSetoid A)
  have hmult : ∀ b : Bool, @HasMultiplicityInSignlessSpec (W b) (instW b) (instDecW b)
      (Λ b).val (mu b) (G_aux b) (instRelG b) := by
    intro b; cases b
    · exact (decoratedCompleteGraph_eigenvalues_multiplicity hr).2
    · exact hmult_apex
  have hdisj : Pairwise (Disjoint on Λ) := by
    intro b₁ b₂ hne
    cases b₁ <;> cases b₂
    · exact (hne rfl).elim
    · rw [Function.onFun, Finset.disjoint_singleton_right]
      simp [Λ, hm2_ne_q2.symm, hp2_ne_q2.symm]
    · rw [Function.onFun, Finset.disjoint_singleton_left]
      simp [Λ, hm2_ne_q2.symm, hp2_ne_q2.symm]
    · exact (hne rfl).elim
  have hcard1 : (Λ false).card = 2 := Finset.card_pair hm2_ne_p2
  have hcard2 : (Λ true).card = 1 := Finset.card_singleton q2
  have hcard : graphOrder (fuzzyBall r A) =
      (∑ b : Bool, (mu b - (t' b + t'' b)) * (Λ b).card) + 1 := by
    rw [graphOrder_fuzzyBall, Fintype.sum_bool]
    dsimp only [mu, t', t'']
    rw [hcard1, hcard2]
    omega
  have hspec := @signlessSpectrum_eq_of_one_missing _ _ _ (fuzzyBall r A) _
    (hasNoIsolatedVertices_fuzzyBall hr A) Bool _ W instW instDecW G_aux instRelG
    Λ t' t'' mu hbr hmult hdisj hcard
  rw [Fintype.sum_bool, Fintype.sum_bool] at hspec
  dsimp only [mu, t', t'', Λ] at hspec
  have hpair_mp2 : ({m2, p2} : Finset ℝ).val = {m2} + {p2} := by
    simp [Finset.insert_val_of_notMem (Finset.notMem_singleton.mpr hm2_ne_p2)]
  rw [hpair_mp2, Finset.singleton_val, Finset.sum_pair hm2_ne_p2,
    Finset.sum_singleton, graphOrder_fuzzyBall] at hspec
  have hsub1 : r - 1 - (0 + (r - s)) = s - 1 := by omega
  have hsub2 : r - (s - 1 + 0) = r - s + 1 := by omega
  rw [hsub1, hsub2, nsmul_add, Multiset.nsmul_singleton, Multiset.nsmul_singleton,
    Multiset.nsmul_singleton] at hspec
  have htr_two : ((r + s : ℕ) : ℝ) -
      (((r - s + 1 : ℕ) : ℝ) * q2 + ((s - 1 : ℕ) : ℝ) * (m2 + p2)) = 2 := by
    have hs_cast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub hs1, Nat.cast_one]
    have hrs_cast : ((r - s + 1 : ℕ) : ℝ) = (r : ℝ) - (s : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hsr]; push_cast; ring
    rw [hs_cast, hrs_cast]
    dsimp only [m2, p2, q2]
    push_cast
    field_simp [hrpos.ne']
    ring
  rw [htr_two] at hspec
  exact hspec.trans (by abel)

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

/-- **Theorem 4.2**: if `A` and `B` are two different `s`-partitions of
`r`, then the fuzzy balls `\widehat{K}_r(A)` and `\widehat{K}_r(B)` are non-isomorphic and
isospectral with respect to both `\Delta` and `\Delta^+`. -/
theorem fuzzyBall_not_iso_and_isospectral {r s : ℕ} {A B : SPartition r s} (hne : A ≠ B) :
    IsEmpty (fuzzyBall r A ≃g fuzzyBall r B) ∧
      laplacianSpectrum (fuzzyBall r A) = laplacianSpectrum (fuzzyBall r B) ∧
      signlessSpectrum (fuzzyBall r A) = signlessSpectrum (fuzzyBall r B) := by
  obtain ⟨hs2, hsr⟩ := SPartition.two_le_parts_of_ne hne
  have hr2 : 2 ≤ r := by omega
  have hniso : IsEmpty (fuzzyBall r A ≃g fuzzyBall r B) := ⟨fun φ ↦ by
    have hmult : (Finset.univ.val.map fun v ↦ (fuzzyBall r A).degree v) =
        (Finset.univ.val.map fun v ↦ (fuzzyBall r B).degree v) := by
      have huniv : (Finset.univ : Finset (Quotient (fuzzyBallSetoid r B))).val =
          Finset.univ.val.map φ := by
        have hm : (Finset.univ.map φ.toEquiv.toEmbedding :
            Finset (Quotient (fuzzyBallSetoid r B))) = Finset.univ :=
          Finset.eq_univ_of_forall fun w ↦ Finset.mem_map.mpr
            ⟨φ.symm w, Finset.mem_univ _, φ.apply_symm_apply w⟩
        exact (congrArg Finset.val hm).symm
      rw [huniv, Multiset.map_map]
      exact Multiset.map_congr rfl fun v _ ↦ (φ.degree_eq v).symm
    apply degreeList_fuzzyBall_ne_of_ne hne
    rw [degreeList_def, degreeList_def, hmult]⟩
  exact ⟨hniso,
    laplacianSpectrum_eq_of_coe_eq (fuzzyBall r A) (fuzzyBall r B)
      ((fuzzyBall_laplacianSpectrum_multiset hr2 A).trans
        (fuzzyBall_laplacianSpectrum_multiset hr2 B).symm),
    signlessSpectrum_eq_of_coe_eq (fuzzyBall r A) (fuzzyBall r B)
      ((fuzzyBall_signlessSpectrum_multiset hr2 A).trans
        (fuzzyBall_signlessSpectrum_multiset hr2 B).symm)⟩

/-- **Corollary 4.4**: for any two different `s`-partitions `A ≠ B` of `r`
and any edge length `L > 0`, the associated equilateral metric graphs `\overline{K}_r(A)` and
`\overline{K}_r(B)` are combinatorially, topologically, and isometrically non-isomorphic, yet
isospectral for the standard Kirchhoff Laplacian. -/
theorem fuzzyBall_equilateralMetricGraph_not_iso_and_isospectral {r s : ℕ}
    {A B : SPartition r s} (hne : A ≠ B) (L : ℝ) (hL : 0 < L) :
    have _ : Fact ((fuzzyBall r A).toEquilateralMetricGraph L hL).IsPreconnected :=
      ⟨((connected_fuzzyBall (by obtain ⟨_, hsr⟩ := SPartition.two_le_parts_of_ne hne; omega)
        A).toEquilateralMetricGraph_isConnected L hL).2⟩
    have _ : Fact ((fuzzyBall r B).toEquilateralMetricGraph L hL).IsPreconnected :=
      ⟨((connected_fuzzyBall (by obtain ⟨_, hsr⟩ := SPartition.two_le_parts_of_ne hne; omega)
        B).toEquilateralMetricGraph_isConnected L hL).2⟩
    IsEmpty (MetricGraph.CombIso ((fuzzyBall r A).toEquilateralMetricGraph L hL)
        ((fuzzyBall r B).toEquilateralMetricGraph L hL)) ∧
      IsEmpty (((fuzzyBall r A).toEquilateralMetricGraph L hL).Point ≃ₜ
        ((fuzzyBall r B).toEquilateralMetricGraph L hL).Point) ∧
      IsEmpty (((fuzzyBall r A).toEquilateralMetricGraph L hL).Point ≃ᵢ
        ((fuzzyBall r B).toEquilateralMetricGraph L hL).Point) ∧
      ((fuzzyBall r A).toEquilateralMetricGraph L hL).schrodingerEigval ∅ 0 0 =
        ((fuzzyBall r B).toEquilateralMetricGraph L hL).schrodingerEigval ∅ 0 0 := by
  classical
  obtain ⟨hs2, hsr⟩ := SPartition.two_le_parts_of_ne hne
  have hr2 : 2 ≤ r := by omega
  have _ : Fact ((fuzzyBall r A).toEquilateralMetricGraph L hL).IsPreconnected :=
    ⟨((connected_fuzzyBall hr2 A).toEquilateralMetricGraph_isConnected L hL).2⟩
  have _ : Fact ((fuzzyBall r B).toEquilateralMetricGraph L hL).IsPreconnected :=
    ⟨((connected_fuzzyBall hr2 B).toEquilateralMetricGraph_isConnected L hL).2⟩
  have hdegA : ∀ v, 0 < (fuzzyBall r A).degree v := hasNoIsolatedVertices_fuzzyBall hr2 A
  have hdegB : ∀ v, 0 < (fuzzyBall r B).degree v := hasNoIsolatedVertices_fuzzyBall hr2 B
  have hmset_ne : (Finset.univ.val.map fun v ↦ (fuzzyBall r A).degree v) ≠
      (Finset.univ.val.map fun v ↦ (fuzzyBall r B).degree v) := by
    rw [degree_multiset_fuzzyBall, degree_multiset_fuzzyBall]
    exact fun h ↦ hne (SPartition.ext (add_left_cancel h))
  obtain ⟨d, hd_ne2, hcount_ne⟩ := SPartition.exists_ne_two_count_ne_of_ne hne
  have hncard_ne : {v | (fuzzyBall r A).degree v = d}.ncard ≠
      {w | (fuzzyBall r B).degree w = d}.ncard := by
    have hcount_add : ∀ (M N : Multiset ℕ),
        Multiset.count d (M + N) = Multiset.count d M + Multiset.count d N :=
      fun M N ↦ Multiset.count_add d M N
    have hcount_eq : ∀ {C : SPartition r s},
        {v | (fuzzyBall r C).degree v = d}.ncard =
          Multiset.count d (Multiset.replicate r r + C.multiset) := by
      intro C
      rw [show {v | (fuzzyBall r C).degree v = d} =
          ((Finset.univ.filter fun v ↦ (fuzzyBall r C).degree v = d) : Finset _) by ext; simp,
        ← degree_multiset_fuzzyBall, Set.ncard_coe_finset, Multiset.count_map,
        Finset.card_def, Finset.filter_val]
      congr 1
      exact Multiset.filter_congr fun _ _ ↦ eq_comm
    rw [hcount_eq, hcount_eq, hcount_add (Multiset.replicate r r) A.multiset,
      hcount_add (Multiset.replicate r r) B.multiset]
    omega
  have hchar : (fuzzyBall r A).normLapMatrix.charpoly =
      (fuzzyBall r B).normLapMatrix.charpoly :=
    laplacianSpectrum_eq_iff_charpoly_eq.mp (fuzzyBall_not_iso_and_isospectral hne).2.1
  have hedges : #(fuzzyBall r A).edgeFinset = #(fuzzyBall r B).edgeFinset :=
    (card_edgeFinset_fuzzyBall A).trans (card_edgeFinset_fuzzyBall B).symm
  have : Nonempty (Quotient (fuzzyBallSetoid r A)) :=
    ⟨(fuzzyBallVertexEquiv A).symm (.inl ⟨0, by omega⟩)⟩
  exact ⟨SimpleGraph.isEmpty_combIso_toEquilateralMetricGraph_of_degree_multiset_ne
      L L hL hL hmset_ne,
    MetricGraph.isEmpty_homeomorph_toEquilateralMetricGraph_of_ncard_degree_ne
      L L hL hL hd_ne2 hncard_ne,
    MetricGraph.isEmpty_isometryEquiv_toEquilateralMetricGraph_of_ncard_degree_ne
      L L hL hL hd_ne2 hncard_ne,
    SimpleGraph.schrodingerEigval_toEquilateralMetricGraph_eq hdegA hdegB hchar hedges L hL⟩

/-! ### 4.1.3 Remark 4.5 (`r = 4, s = 2`) and Example 4.6 (`r = 6, s = 3`) -/

/-- **Remark 4.5**: for `r = 4, s = 2` and the two partitions `A = {2, 2}` and `B = {1, 3}` of `4`,
`\widehat{K}_4(A)` and `\widehat{K}_4(B)` (and their equilateral metric realizations) are
non-isomorphic and isospectral. -/
theorem fuzzyBall_four_two_remark (L : ℝ) (hL : 0 < L) :
    ∃ (A B : SPartition 4 2),
      A.multiset = {2, 2} ∧ B.multiset = {1, 3} ∧ A ≠ B ∧
      IsEmpty (fuzzyBall 4 A ≃g fuzzyBall 4 B) ∧
      laplacianSpectrum (fuzzyBall 4 A) = laplacianSpectrum (fuzzyBall 4 B) ∧
      signlessSpectrum (fuzzyBall 4 A) = signlessSpectrum (fuzzyBall 4 B) ∧
      have _ : Fact ((fuzzyBall 4 A).toEquilateralMetricGraph L hL).IsPreconnected :=
        ⟨((connected_fuzzyBall (by decide) A).toEquilateralMetricGraph_isConnected L hL).2⟩
      have _ : Fact ((fuzzyBall 4 B).toEquilateralMetricGraph L hL).IsPreconnected :=
        ⟨((connected_fuzzyBall (by decide) B).toEquilateralMetricGraph_isConnected L hL).2⟩
      IsEmpty (MetricGraph.CombIso ((fuzzyBall 4 A).toEquilateralMetricGraph L hL)
        ((fuzzyBall 4 B).toEquilateralMetricGraph L hL)) ∧
      IsEmpty (((fuzzyBall 4 A).toEquilateralMetricGraph L hL).Point ≃ₜ
        ((fuzzyBall 4 B).toEquilateralMetricGraph L hL).Point) ∧
      IsEmpty (((fuzzyBall 4 A).toEquilateralMetricGraph L hL).Point ≃ᵢ
        ((fuzzyBall 4 B).toEquilateralMetricGraph L hL).Point) ∧
      ((fuzzyBall 4 A).toEquilateralMetricGraph L hL).schrodingerEigval ∅ 0 0 =
        ((fuzzyBall 4 B).toEquilateralMetricGraph L hL).schrodingerEigval ∅ 0 0 := by
  let A : SPartition 4 2 := ⟨⟨({2, 2} : Multiset ℕ), by decide, by decide⟩, by decide⟩
  let B : SPartition 4 2 := ⟨⟨({1, 3} : Multiset ℕ), by decide, by decide⟩, by decide⟩
  have hne : A ≠ B := fun h ↦ by
    have : ({2, 2} : Multiset ℕ) = {1, 3} := congrArg SPartition.multiset h
    revert this; decide
  obtain ⟨hniso, hlap, hsign⟩ := fuzzyBall_not_iso_and_isospectral hne
  obtain ⟨hcomb, hhomeo, hisom, heig⟩ :=
    fuzzyBall_equilateralMetricGraph_not_iso_and_isospectral hne L hL
  exact ⟨A, B, rfl, rfl, hne, hniso, hlap, hsign, hcomb, hhomeo, hisom, heig⟩

/-- **Example 4.6**: for `r = 6, s = 3` and the two partitions `A = {2, 2, 2}` and `B = {1, 2, 3}`
of `6`, `\widehat{K}_6(A)` and `\widehat{K}_6(B)` have degree lists `[2, 2, 2, 6, 6, 6, 6, 6, 6]`
and `[1, 2, 3, 6, 6, 6, 6, 6, 6]`, are non-isomorphic, and have common spectrum
`σ(\widehat{K}_6(A)) = σ(\widehat{K}_6(B)) = {0, 2/3, 2/3, 7/6, 7/6, 7/6, 7/6, 3/2, 3/2}` and
`σ(\widehat{K}_6(A)^+) = σ(\widehat{K}_6(B)^+) = {1/2, 1/2, 5/6, 5/6, 5/6, 5/6, 4/3, 4/3, 2}`. -/
theorem fuzzyBall_six_three_example :
    ∃ (A B : SPartition 6 3),
      A.multiset = {2, 2, 2} ∧ B.multiset = {1, 2, 3} ∧ A ≠ B ∧
      degreeList (fuzzyBall 6 A) = [2, 2, 2, 6, 6, 6, 6, 6, 6] ∧
      degreeList (fuzzyBall 6 B) = [1, 2, 3, 6, 6, 6, 6, 6, 6] ∧
      IsEmpty (fuzzyBall 6 A ≃g fuzzyBall 6 B) ∧
      laplacianSpectrum (fuzzyBall 6 A) =
        [0, 2 / 3, 2 / 3, 7 / 6, 7 / 6, 7 / 6, 7 / 6, 3 / 2, 3 / 2] ∧
      laplacianSpectrum (fuzzyBall 6 B) =
        [0, 2 / 3, 2 / 3, 7 / 6, 7 / 6, 7 / 6, 7 / 6, 3 / 2, 3 / 2] ∧
      signlessSpectrum (fuzzyBall 6 A) =
        [1 / 2, 1 / 2, 5 / 6, 5 / 6, 5 / 6, 5 / 6, 4 / 3, 4 / 3, 2] ∧
      signlessSpectrum (fuzzyBall 6 B) =
        [1 / 2, 1 / 2, 5 / 6, 5 / 6, 5 / 6, 5 / 6, 4 / 3, 4 / 3, 2] := by
  let A : SPartition 6 3 := ⟨⟨({2, 2, 2} : Multiset ℕ), by decide, by decide⟩, by decide⟩
  let B : SPartition 6 3 := ⟨⟨({1, 2, 3} : Multiset ℕ), by decide, by decide⟩, by decide⟩
  have hne : A ≠ B := fun h ↦ by
    have : ({2, 2, 2} : Multiset ℕ) = {1, 2, 3} := congrArg SPartition.multiset h
    revert this; decide
  have hdegA : degreeList (fuzzyBall 6 A) = [2, 2, 2, 6, 6, 6, 6, 6, 6] := by
    have hmset : ((degreeList (fuzzyBall 6 A) : List ℕ) : Multiset ℕ) =
        (([2, 2, 2, 6, 6, 6, 6, 6, 6] : List ℕ) : Multiset ℕ) := by
      rw [coe_degreeList, degree_multiset_fuzzyBall]
      decide
    exact (Multiset.coe_eq_coe.mp hmset).eq_of_pairwise
      (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
      (by convert degreeList_pairwise_le (fuzzyBall 6 A))
      (by decide)
  have hdegB : degreeList (fuzzyBall 6 B) = [1, 2, 3, 6, 6, 6, 6, 6, 6] := by
    have hmset : ((degreeList (fuzzyBall 6 B) : List ℕ) : Multiset ℕ) =
        (([1, 2, 3, 6, 6, 6, 6, 6, 6] : List ℕ) : Multiset ℕ) := by
      rw [coe_degreeList, degree_multiset_fuzzyBall]
      decide
    exact (Multiset.coe_eq_coe.mp hmset).eq_of_pairwise
      (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
      (by convert degreeList_pairwise_le (fuzzyBall 6 B))
      (by decide)
  have hsqrt25 : Real.sqrt (4 * ((6 : ℕ) : ℝ) + 1) = 5 := by
    rw [show 4 * ((6 : ℕ) : ℝ) + 1 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmset_lap : ((laplacianSpectrum (fuzzyBall 6 A) : List ℝ) : Multiset ℝ) =
      (([0, 2 / 3, 2 / 3, 7 / 6, 7 / 6, 7 / 6, 7 / 6, 3 / 2, 3 / 2] : List ℝ) : Multiset ℝ) := by
    rw [fuzzyBall_laplacianSpectrum_multiset (by norm_num) A, hsqrt25]
    refine Multiset.ext.mpr fun x ↦ ?_
    simp only [Nat.reduceSub, Nat.reduceAdd, Nat.cast_ofNat, Multiset.count_add,
      Multiset.count_replicate, Multiset.count_singleton, Multiset.coe_count,
      List.count_cons, List.count_nil, beq_iff_eq]
    norm_num
    by_cases h0 : x = 0
    · subst h0; norm_num
    by_cases h1 : x = 2 / 3
    · subst h1; norm_num
    by_cases h2 : x = 7 / 6
    · subst h2; norm_num
    by_cases h3 : x = 3 / 2
    · subst h3; norm_num
    simp [h0, Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3]
  have hlist_lapA : laplacianSpectrum (fuzzyBall 6 A) =
      [0, 2 / 3, 2 / 3, 7 / 6, 7 / 6, 7 / 6, 7 / 6, 3 / 2, 3 / 2] := by
    have hs1 : (laplacianSpectrum (fuzzyBall 6 A)).Pairwise (· ≤ ·) :=
      List.pairwise_ofFn.mpr fun _ _ hij ↦
        (fuzzyBall 6 A).isHermitian_normLapMatrix.eigenvaluesInc_mono hij.le
    have hs2 : ([0, 2 / 3, 2 / 3, 7 / 6, 7 / 6, 7 / 6, 7 / 6, 3 / 2, 3 / 2] : List ℝ).Pairwise
        (· ≤ ·) := by
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil,
        and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro y hy <;>
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    exact (Multiset.coe_eq_coe.mp hmset_lap).eq_of_pairwise
      (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) hs1 hs2
  have hmset_sign : ((signlessSpectrum (fuzzyBall 6 A) : List ℝ) : Multiset ℝ) =
      (([1 / 2, 1 / 2, 5 / 6, 5 / 6, 5 / 6, 5 / 6, 4 / 3, 4 / 3, 2] : List ℝ) : Multiset ℝ) := by
    rw [fuzzyBall_signlessSpectrum_multiset (by norm_num) A, hsqrt25]
    refine Multiset.ext.mpr fun x ↦ ?_
    simp only [Nat.reduceSub, Nat.reduceAdd, Nat.cast_ofNat, Multiset.count_add,
      Multiset.count_replicate, Multiset.count_singleton, Multiset.coe_count,
      List.count_cons, List.count_nil, beq_iff_eq]
    norm_num
    by_cases h0 : x = 1 / 2
    · subst h0; norm_num
    by_cases h1 : x = 5 / 6
    · subst h1; norm_num
    by_cases h2 : x = 4 / 3
    · subst h2; norm_num
    by_cases h3 : x = 2
    · subst h3; norm_num
    have h0' : ¬((2 : ℝ)⁻¹ = x) := fun h ↦ h0 (by linarith)
    simp [h0', h3, Ne.symm h3, Ne.symm h1, Ne.symm h2]
  have hlist_signA : signlessSpectrum (fuzzyBall 6 A) =
      [1 / 2, 1 / 2, 5 / 6, 5 / 6, 5 / 6, 5 / 6, 4 / 3, 4 / 3, 2] := by
    have hs1 : (signlessSpectrum (fuzzyBall 6 A)).Pairwise (· ≤ ·) :=
      List.pairwise_ofFn.mpr fun _ _ hij ↦
        (fuzzyBall 6 A).isHermitian_normSignlessLapMatrix.eigenvaluesInc_mono hij.le
    have hs2 : ([1 / 2, 1 / 2, 5 / 6, 5 / 6, 5 / 6, 5 / 6, 4 / 3, 4 / 3, 2] : List ℝ).Pairwise
        (· ≤ ·) := by
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil,
        and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro y hy <;>
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    exact (Multiset.coe_eq_coe.mp hmset_sign).eq_of_pairwise
      (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) hs1 hs2
  obtain ⟨hniso, hlap_eq, hsign_eq⟩ := fuzzyBall_not_iso_and_isospectral hne
  exact ⟨A, B, rfl, rfl, hne, hdegA, hdegB, hniso, hlist_lapA, hlap_eq.symm.trans hlist_lapA,
    hlist_signA, hsign_eq.symm.trans hlist_signA⟩

end FuzzyBall

end Papers.arxiv_2207_03924

end
