module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob van den Berg, Henk Don, "An OSSS-type
   inequality for uniformly drawn subsets of fixed size", arXiv:2210.16100,
   https://arxiv.org/abs/2210.16100. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_16100.Coupling

/-!
# Key Coupling Involution, Conditional Laws, and `TERM(1)`/`TERM(2)` Bounds

Formalization of Section 2.1–2.2 (through Eq. 19) of van den Berg and Don (`arXiv:2210.16100`):
measure-preserving involution $\Psi_t$ on `CouplingSpace E`, Claim 2.4,
Lemma 2.3, Lemma 2.2, Eq. (8),
and the `TERM(1)` and `TERM(2)` bounds (Eqs. 9–19).

## Main declarations

- `couplingInvolution`, `couplingProb_coupledZ_eq_of_claim24`,
  `couplingProb_coupledZ_eq_of_lemma23`: involution $\Psi_t$, Claim 2.4, and Lemma 2.3.
- `couplingProb_coupledZ_eq_mul_of_le_stoppingTime`, `couplingProb_coupledZ_card_indep_stopped`,
  `couplingProb_fst_mem_and_coupledZ_card_mem`,
  `two_mul_prob_mul_one_sub_eq_couplingProb_exclusivelyIn`: Lemma 2.2 and Eq. (8).
- `term1_couplingProb_le`, `term2_couplingProb_le`,
  `two_mul_prob_mul_one_sub_le_combined`: Eqs. (9)–(19).
-/

@[expose] public section

namespace Papers.arxiv_2210_16100

open MeasureTheory ProbabilityTheory
open scoped ENNReal Nat

/-- Local discrete measurable space on `E`. -/
local instance instMeasurableSpaceDiscreteCouplingLemmas (E : Type*) : MeasurableSpace E := ⊤

private lemma couplingProb_union_of_disjoint {E : Type*} [Fintype E] (k : ℕ)
    {S₁ S₂ : Set (CouplingSpace E)} (hd : Disjoint S₁ S₂) :
    couplingProb E k (S₁ ∪ S₂) = couplingProb E k S₁ + couplingProb E k S₂ := by
  rw [couplingProb_def, measureReal_union hd (Set.toFinite S₂).measurableSet]; rfl

/-! ### Measure-preserving involution $\Psi_t$, Claim 2.4, and Lemma 2.3 -/

section CouplingInvolution

/-- Measure-preserving involution $\Psi_t(x, y, \sigma) = (x', y', \sigma)$ on `CouplingSpace E`:
on $U_t = {\bf e}_{[t]}(x) \cup \sigma({\bf e}_{[t]}(x))$ and on singletons ($\sigma(s) = s$),
$x'(e) = x(e)$ and $y'(e) = y(e)$, while outside $U_t \cup \{s \mid \sigma(s) = s\}$,
$x'(e) = y(e)$ and $y'(e) = x(e)$. -/
noncomputable def couplingInvolution {E : Type*} [Fintype E]
    (T : DecisionTree E) (t : ℕ) (ω : CouplingSpace E) : CouplingSpace E :=
  let U : Set E :=
    (queriedFinset T ω.1 t : Set E) ∪ ω.2.2 '' (queriedFinset T ω.1 t : Set E)
  (fun e ↦ @ite _ (e ∈ U ∨ ω.2.2 e = e) (Classical.propDecidable _) (ω.1 e) (ω.2.1 e),
   fun e ↦ @ite _ (e ∈ U ∨ ω.2.2 e = e) (Classical.propDecidable _) (ω.2.1 e) (ω.1 e),
   ω.2.2)

/-- Definitional expansion of `couplingInvolution`. -/
theorem couplingInvolution_def {E : Type*} [Fintype E]
    (T : DecisionTree E) (t : ℕ) (ω : CouplingSpace E) :
    couplingInvolution T t ω =
      let U : Set E :=
        (queriedFinset T ω.1 t : Set E) ∪ ω.2.2 '' (queriedFinset T ω.1 t : Set E)
      (fun e ↦ @ite _ (e ∈ U ∨ ω.2.2 e = e) (Classical.propDecidable _) (ω.1 e) (ω.2.1 e),
       fun e ↦ @ite _ (e ∈ U ∨ ω.2.2 e = e) (Classical.propDecidable _) (ω.2.1 e) (ω.1 e),
       ω.2.2) := rfl

private lemma mem_queriedUnion_iff_sigma {E : Type*} [Fintype E] (T : DecisionTree E)
    (x : E → Bool) (t : ℕ) {σ : E → E} (hσ : Function.Involutive σ) (e : E) :
    (e ∈ (queriedFinset T x t : Set E) ∪ σ '' (queriedFinset T x t : Set E)) ↔
      (σ e ∈ (queriedFinset T x t : Set E) ∪ σ '' (queriedFinset T x t : Set E)) := by
  simp only [Set.mem_union, Set.mem_image, Finset.mem_coe]
  refine ⟨?_, ?_⟩
  · rintro (he | ⟨u, hu, rfl⟩)
    · exact Or.inr ⟨e, he, rfl⟩
    · rw [hσ u]; exact Or.inl hu
  · rintro (hse | ⟨u, hu, hsu⟩)
    · exact Or.inr ⟨σ e, hse, hσ e⟩
    · exact Or.inl ((by have := congrArg σ hsu; rwa [hσ u, hσ e] at this : u = e) ▸ hu)

private lemma couplingInvolution_eq_comp_equiv {E : Type*} [Fintype E] {k : ℕ}
    (T : DecisionTree E) (t : ℕ) {ω : CouplingSpace E}
    (hx : ω.1 ∈ sliceSet E k) (hy : ω.2.1 ∈ sliceSet E k)
    (hσ : IsDisagreementMatching ω.1 ω.2.1 ω.2.2) :
    ∃ π : Equiv.Perm E,
      (couplingInvolution T t ω).1 = ω.1 ∘ π ∧ (couplingInvolution T t ω).2.1 = ω.2.1 ∘ π := by
  let U : Set E := (queriedFinset T ω.1 t : Set E) ∪ ω.2.2 '' (queriedFinset T ω.1 t : Set E)
  let f : E → E := fun e ↦
    @ite _ (e ∈ U ∨ ω.2.2 e = e) (Classical.propDecidable _) e (ω.2.2 e)
  have hf_inv : Function.Involutive f := fun e ↦ by
    by_cases h : e ∈ U ∨ ω.2.2 e = e
    · have h1 : f e = e := ite_eq_left h; rw [h1, h1]
    · have hσe : ¬(ω.2.2 e ∈ U ∨ ω.2.2 (ω.2.2 e) = ω.2.2 e) := by
        rintro (hu | hfix)
        · exact h (Or.inl ((mem_queriedUnion_iff_sigma T ω.1 t hσ.1 e).mpr hu))
        · rw [hσ.1 e] at hfix; exact h (Or.inr hfix.symm)
      dsimp only [f]; rw [ite_eq_right h, ite_eq_right hσe, hσ.1 e]
  refine ⟨Equiv.ofBijective f hf_inv.bijective, ?_, ?_⟩ <;>
  · ext e; rw [couplingInvolution_def, Function.comp_apply, Equiv.ofBijective_apply]; dsimp only [f]
    by_cases h : e ∈ U ∨ ω.2.2 e = e
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
      first | exact (hσ.val_apply hx hy e).1.symm | exact (hσ.val_apply hx hy e).2.symm

/-- `couplingInvolution` preserves membership of the first configuration in `sliceSet E k`. -/
theorem couplingInvolution_fst_mem_sliceSet {E : Type*} [Fintype E] {k : ℕ}
    (T : DecisionTree E) (t : ℕ) {ω : CouplingSpace E}
    (hx : ω.1 ∈ sliceSet E k) (hy : ω.2.1 ∈ sliceSet E k)
    (hσ : IsDisagreementMatching ω.1 ω.2.1 ω.2.2) :
    (couplingInvolution T t ω).1 ∈ sliceSet E k := by
  rcases couplingInvolution_eq_comp_equiv T t hx hy hσ with ⟨π, h1, _⟩
  rw [mem_sliceSet_iff, h1, hammingWeight_comp_equiv]; exact mem_sliceSet_iff.mp hx

/-- `couplingInvolution` preserves membership of the second configuration in `sliceSet E k`. -/
theorem couplingInvolution_snd_fst_mem_sliceSet {E : Type*} [Fintype E] {k : ℕ}
    (T : DecisionTree E) (t : ℕ) {ω : CouplingSpace E}
    (hx : ω.1 ∈ sliceSet E k) (hy : ω.2.1 ∈ sliceSet E k)
    (hσ : IsDisagreementMatching ω.1 ω.2.1 ω.2.2) :
    (couplingInvolution T t ω).2.1 ∈ sliceSet E k := by
  rcases couplingInvolution_eq_comp_equiv T t hx hy hσ with ⟨π, _, h2⟩
  rw [mem_sliceSet_iff, h2, hammingWeight_comp_equiv]; exact mem_sliceSet_iff.mp hy

/-- `couplingInvolution` preserves the disagreement-matching predicate `IsDisagreementMatching`. -/
theorem couplingInvolution_isDisagreementMatching {E : Type*} [Fintype E] {k : ℕ}
    (T : DecisionTree E) (t : ℕ) {ω : CouplingSpace E}
    (hx : ω.1 ∈ sliceSet E k) (hy : ω.2.1 ∈ sliceSet E k)
    (hσ : IsDisagreementMatching ω.1 ω.2.1 ω.2.2) :
    IsDisagreementMatching (couplingInvolution T t ω).1 (couplingInvolution T t ω).2.1
      (couplingInvolution T t ω).2.2 := by
  rw [couplingInvolution_def, isDisagreementMatching_iff]; dsimp only
  let U : Set E := (queriedFinset T ω.1 t : Set E) ∪ ω.2.2 '' (queriedFinset T ω.1 t : Set E)
  refine ⟨hσ.1, fun f hf ↦ hσ.2.1 f ?_, fun e he ↦ ?_⟩
  · by_cases h : f ∈ U ∨ ω.2.2 f = f
    · rw [ite_eq_left h, ite_eq_left h] at hf; exact hf
    · rw [ite_eq_right h, ite_eq_right h] at hf; exact hf.symm
  · have hU_iff : (ω.2.2 e ∈ U ∨ ω.2.2 (ω.2.2 e) = ω.2.2 e) ↔ (e ∈ U ∨ ω.2.2 e = e) := by
      rw [hσ.1 e, ← mem_queriedUnion_iff_sigma T ω.1 t hσ.1 e]
      exact ⟨Or.imp_right Eq.symm, Or.imp_right Eq.symm⟩
    by_cases h : e ∈ U ∨ ω.2.2 e = e
    · have hσe := hU_iff.mpr h
      rw [ite_eq_left h, ite_eq_left h] at he; rw [ite_eq_left hσe, ite_eq_left hσe]
      exact hσ.2.2 e he
    · have hσe : ¬(ω.2.2 e ∈ U ∨ ω.2.2 (ω.2.2 e) = ω.2.2 e) := fun h' ↦ h (hU_iff.mp h')
      rw [ite_eq_right h, ite_eq_right h] at he; rw [ite_eq_right hσe, ite_eq_right hσe]
      rcases hσ.maps_disagree01 hx hy ⟨he.2, he.1⟩ with ⟨h1, h2⟩; exact ⟨h2, h1⟩

/-- `couplingInvolution` preserves `disagreeSet` and hence the matching count
`(matchingFinset x y).card`. -/
theorem card_matchingFinset_couplingInvolution {E : Type*} [Fintype E] {k : ℕ}
    (T : DecisionTree E) (t : ℕ) {ω : CouplingSpace E}
    (hx : ω.1 ∈ sliceSet E k) (hy : ω.2.1 ∈ sliceSet E k)
    (hσ : IsDisagreementMatching ω.1 ω.2.1 ω.2.2) :
    (matchingFinset (couplingInvolution T t ω).1 (couplingInvolution T t ω).2.1).card =
      (matchingFinset ω.1 ω.2.1).card := by
  have hx' := couplingInvolution_fst_mem_sliceSet T t hx hy hσ
  have hy' := couplingInvolution_snd_fst_mem_sliceSet T t hx hy hσ
  have h1 := disagreeDist_eq_two_mul_card_disagree10 hx' hy'
  have h2 := disagreeDist_eq_two_mul_card_disagree10 hx hy
  have hdis : disagreeSet (couplingInvolution T t ω).1 (couplingInvolution T t ω).2.1 =
      disagreeSet ω.1 ω.2.1 := by
    ext e; rw [mem_disagreeSet_iff, mem_disagreeSet_iff, couplingInvolution_def]; dsimp only
    by_cases h : e ∈ (queriedFinset T ω.1 t : Set E) ∪ ω.2.2 '' (queriedFinset T ω.1 t : Set E) ∨
        ω.2.2 e = e
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, ne_comm]
  rw [disagreeDist_def, hdis] at h1; rw [disagreeDist_def] at h2
  rw [card_matchingFinset hx' hy', card_matchingFinset hx hy]; congr 1; omega

/-- `couplingInvolution` leaves `queriedFinset T ω.1 t` invariant when $t \le |E|$. -/
theorem queriedFinset_couplingInvolution_eq {E : Type*} [Fintype E]
    (T : DecisionTree E) {t : ℕ} (ht : t ≤ Fintype.card E) (ω : CouplingSpace E) :
    queriedFinset T (couplingInvolution T t ω).1 t = queriedFinset T ω.1 t :=
  queriedFinset_eq_of_eqOn T ht fun _ he ↦ by
    rw [couplingInvolution_def]; exact ite_eq_left (Or.inl (Or.inl (Finset.mem_coe.mpr he)))

/-- `couplingInvolution` preserves `{ω | t ≤ stoppingTime A T ω.1}` when $t \le |E|$. -/
theorem le_stoppingTime_couplingInvolution_iff {E : Type*} [Fintype E]
    (A : Set (E → Bool)) (T : DecisionTree E) {t : ℕ} (ht : t ≤ Fintype.card E)
    (ω : CouplingSpace E) :
    t ≤ stoppingTime A T (couplingInvolution T t ω).1 ↔ t ≤ stoppingTime A T ω.1 :=
  le_stoppingTime_iff_of_eqOn A T ht fun _ he ↦ by
    rw [couplingInvolution_def]
    exact ite_eq_left (Or.inl (Or.inl (Finset.mem_coe.mpr
      (queriedFinset_mono T ω.1 (Nat.sub_le t 1) he))))

/-- `couplingInvolution T t` is an involution whenever $t \le |E|$. -/
theorem couplingInvolution_involutive {E : Type*} [Fintype E]
    (T : DecisionTree E) {t : ℕ} (ht : t ≤ Fintype.card E) (ω : CouplingSpace E) :
    couplingInvolution T t (couplingInvolution T t ω) = ω := by
  have hq := queriedFinset_couplingInvolution_eq T ht ω
  refine Prod.ext (funext fun e ↦ ?_) (Prod.ext (funext fun e ↦ ?_) rfl) <;>
  · rw [couplingInvolution_def, hq, couplingInvolution_def]; dsimp only
    by_cases h : e ∈ (queriedFinset T ω.1 t : Set E) ∪ ω.2.2 '' (queriedFinset T ω.1 t : Set E) ∨
        ω.2.2 e = e
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h]

/-- Applying `coupledZ A T · t` after `couplingInvolution T t` recovers `ω.2.1` when
$t \le \tau(x)$. -/
theorem coupledZ_couplingInvolution_eq {E : Type*} [Fintype E] {k : ℕ}
    (A : Set (E → Bool)) (T : DecisionTree E) {t : ℕ} {ω : CouplingSpace E}
    (hx : ω.1 ∈ sliceSet E k) (hy : ω.2.1 ∈ sliceSet E k)
    (hσ : IsDisagreementMatching ω.1 ω.2.1 ω.2.2) (ht : t ≤ stoppingTime A T ω.1) :
    coupledZ A T (couplingInvolution T t ω) t = ω.2.1 := by
  have htc : t ≤ Fintype.card E := ht.trans (stoppingTime_le_card A T ω.1)
  have ht' := (le_stoppingTime_couplingInvolution_iff A T htc ω).mpr ht
  ext e
  rw [coupledZ_apply_of_le_stoppingTime A T _ ht' e,
    queriedFinset_couplingInvolution_eq T htc ω, couplingInvolution_def]; dsimp only
  by_cases hU : e ∈ (queriedFinset T ω.1 t : Set E) ∪ ω.2.2 '' (queriedFinset T ω.1 t : Set E)
  · rw [ite_eq_left hU, ite_eq_left (Or.inl hU)]
  · by_cases hfix : ω.2.2 e = e
    · rw [ite_eq_right hU, ite_eq_left (Or.inr hfix), (hσ.apply_eq_self_iff hx hy e).mp hfix]
    · rw [ite_eq_right hU, ite_eq_right (not_or.mpr ⟨hU, hfix⟩)]

/-- The second coordinate of `couplingInvolution T t ω` equals `coupledZ A T ω t` for
$t \le \tau(x)$. -/
theorem couplingInvolution_snd_fst_eq_coupledZ {E : Type*} [Fintype E] {k : ℕ}
    (A : Set (E → Bool)) (T : DecisionTree E) {t : ℕ} {ω : CouplingSpace E}
    (hx : ω.1 ∈ sliceSet E k) (hy : ω.2.1 ∈ sliceSet E k)
    (hσ : IsDisagreementMatching ω.1 ω.2.1 ω.2.2) (ht : t ≤ stoppingTime A T ω.1) :
    (couplingInvolution T t ω).2.1 = coupledZ A T ω t := by
  have htc : t ≤ Fintype.card E := ht.trans (stoppingTime_le_card A T ω.1)
  have h := coupledZ_couplingInvolution_eq A T
    (couplingInvolution_fst_mem_sliceSet T t hx hy hσ)
    (couplingInvolution_snd_fst_mem_sliceSet T t hx hy hσ)
    (couplingInvolution_isDisagreementMatching T t hx hy hσ)
    ((le_stoppingTime_couplingInvolution_iff A T htc ω).mpr ht)
  rw [couplingInvolution_involutive T htc ω] at h; exact h.symm

private lemma couplingProb_eq_fintype_sum {E : Type*} [Fintype E] [Fintype (CouplingSpace E)]
    (k : ℕ) (S : Set (CouplingSpace E)) :
    couplingProb E k S = ∑ ω : CouplingSpace E,
      @ite _ (ω.1 ∈ sliceSet E k ∧ ω.2.1 ∈ sliceSet E k ∧
        IsDisagreementMatching ω.1 ω.2.1 ω.2.2 ∧ ω ∈ S) (Classical.propDecidable _)
        ((((Fintype.card E).choose k : ℝ)⁻¹ * ((Fintype.card E).choose k : ℝ)⁻¹) *
          ((matchingFinset ω.1 ω.2.1).card : ℝ)⁻¹) 0 := by
  classical
  have hsum_sig :
      (∑ x ∈ sliceFinset E k, ∑ y ∈ sliceFinset E k, ∑ σ ∈ matchingFinset x y,
        @ite _ ((x, y, σ) ∈ S) (Classical.propDecidable _)
          ((((Fintype.card E).choose k : ℝ)⁻¹ * ((Fintype.card E).choose k : ℝ)⁻¹) *
            ((matchingFinset x y).card : ℝ)⁻¹) 0) =
      ∑ s ∈ ((sliceFinset E k ×ˢ sliceFinset E k).sigma (fun p ↦ matchingFinset p.1 p.2)).filter
        (fun s ↦ (s.1.1, s.1.2, s.2) ∈ S),
        ((((Fintype.card E).choose k : ℝ)⁻¹ * ((Fintype.card E).choose k : ℝ)⁻¹) *
          ((matchingFinset s.1.1 s.1.2).card : ℝ)⁻¹) := by
    rw [Finset.sum_filter, Finset.sum_sigma]; dsimp only; rw [← Finset.sum_product']
  let P : CouplingSpace E → Prop := fun ω ↦
    ω.1 ∈ sliceSet E k ∧ ω.2.1 ∈ sliceSet E k ∧ IsDisagreementMatching ω.1 ω.2.1 ω.2.2 ∧ ω ∈ S
  have hsub :
      (∑ ω ∈ Finset.univ.filter P,
        ((((Fintype.card E).choose k : ℝ)⁻¹ * ((Fintype.card E).choose k : ℝ)⁻¹) *
          ((matchingFinset ω.1 ω.2.1).card : ℝ)⁻¹)) =
      ∑ ω : CouplingSpace E,
        @ite _ (P ω) (Classical.propDecidable _)
          ((((Fintype.card E).choose k : ℝ)⁻¹ * ((Fintype.card E).choose k : ℝ)⁻¹) *
            ((matchingFinset ω.1 ω.2.1).card : ℝ)⁻¹) 0 := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun ω _ ↦ by
      by_cases h : P ω <;> (dsimp only [P] at h ⊢; simp only [h, ↓reduceIte])
  rw [couplingProb_eq_sum_pairs, hsum_sig, ← hsub]
  symm
  refine Finset.sum_bij (fun (ω : CouplingSpace E) _ ↦ (⟨(ω.1, ω.2.1), ω.2.2⟩ :
      (i : (E → Bool) × (E → Bool)) × (E → E)))
    (fun ω hω ↦ by
      rcases (Finset.mem_filter.mp hω).2 with ⟨hx, hy, hσ, hS⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr
        ⟨(mem_sliceFinset_iff (E := E) (k := k)).mpr hx,
          (mem_sliceFinset_iff (E := E) (k := k)).mpr hy⟩,
        (mem_matchingFinset_iff (x := ω.1) (y := ω.2.1)).mpr hσ⟩, hS⟩)
    (fun a _ b _ h ↦ by
      rcases a with ⟨a1, a21, a22⟩; rcases b with ⟨b1, b21, b22⟩
      simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq] at h
      rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl)
    (fun s hs ↦ by
      rcases Finset.mem_filter.mp hs with ⟨hpσ, hS⟩
      rcases Finset.mem_sigma.mp hpσ with ⟨hp, hσ⟩
      rcases Finset.mem_product.mp hp with ⟨hx, hy⟩
      exact ⟨(s.1.1, s.1.2, s.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        mem_sliceFinset_iff.mp hx, mem_sliceFinset_iff.mp hy, mem_matchingFinset_iff.mp hσ, hS⟩,
        rfl⟩)
    fun _ _ ↦ rfl

/-- **Claim 2.4**: conditioned on $t \le \tau({\bf X})$, the queried prefix
and values ${\bf X}_{{\bf e}_{[t]}}$, the disagreement matching $\sigma$, and the singleton values
${\bf X}_s$ ($\sigma(s) = s$), ${\bf Z}^{(t)}$ and ${\bf Y}$ have identical conditional laws. -/
theorem couplingProb_coupledZ_eq_of_claim24 {E : Type*} [Fintype E] (k : ℕ)
    (A : Set (E → Bool)) (T : DecisionTree E) (t : ℕ)
    (S : Set (CouplingSpace E))
    (hS_le : ∀ ω ∈ S, t ≤ stoppingTime A T ω.1)
    (hS_meas : ∀ ⦃ω ω' : CouplingSpace E⦄,
      ω.1 ∈ sliceSet E k → ω.2.1 ∈ sliceSet E k → IsDisagreementMatching ω.1 ω.2.1 ω.2.2 →
      ω'.1 ∈ sliceSet E k → ω'.2.1 ∈ sliceSet E k → IsDisagreementMatching ω'.1 ω'.2.1 ω'.2.2 →
      t ≤ stoppingTime A T ω.1 → t ≤ stoppingTime A T ω'.1 →
      queriedFinset T ω'.1 t = queriedFinset T ω.1 t →
      (∀ e ∈ queriedFinset T ω.1 t, ω'.1 e = ω.1 e) →
      ω'.2.2 = ω.2.2 →
      (∀ s, ω.2.2 s = s → ω'.1 s = ω.1 s) →
      (ω ∈ S ↔ ω' ∈ S))
    (B : Set (E → Bool)) :
    couplingProb E k (S ∩ {ω | coupledZ A T ω t ∈ B}) =
      couplingProb E k (S ∩ {ω | ω.2.1 ∈ B}) := by
  classical
  by_cases htc : t ≤ Fintype.card E
  · let _ : Fintype (CouplingSpace E) := Fintype.ofFinite (CouplingSpace E)
    let Ψ : CouplingSpace E → CouplingSpace E := fun ω ↦
      if t ≤ stoppingTime A T ω.1 then couplingInvolution T t ω else ω
    let valid : CouplingSpace E → Prop := fun ω ↦
      ω.1 ∈ sliceSet E k ∧ ω.2.1 ∈ sliceSet E k ∧ IsDisagreementMatching ω.1 ω.2.1 ω.2.2
    have hΨ_valid : ∀ ω, valid ω → valid (Ψ ω) := fun ω ⟨hx, hy, hσ⟩ ↦ by
      by_cases ht : t ≤ stoppingTime A T ω.1
      · simp only [Ψ, ht, ↓reduceIte]
        exact ⟨couplingInvolution_fst_mem_sliceSet T t hx hy hσ,
          couplingInvolution_snd_fst_mem_sliceSet T t hx hy hσ,
          couplingInvolution_isDisagreementMatching T t hx hy hσ⟩
      · simp only [Ψ, ht, ↓reduceIte]; exact ⟨hx, hy, hσ⟩
    have hΨ_inv : Function.Involutive Ψ := fun ω ↦ by
      by_cases ht : t ≤ stoppingTime A T ω.1
      · simp only [Ψ, ht, (le_stoppingTime_couplingInvolution_iff A T htc ω).mpr ht,
          ↓reduceIte, couplingInvolution_involutive T htc ω]
      · simp only [Ψ, ht, ↓reduceIte]
    have hΨ_mem : ∀ ω, valid ω →
        (Ψ ω ∈ S ∩ {ω' | coupledZ A T ω' t ∈ B} ↔ ω ∈ S ∩ {ω' | ω'.2.1 ∈ B}) :=
      fun ω ⟨hx, hy, hσ⟩ ↦ by
        by_cases ht : t ≤ stoppingTime A T ω.1
        · have hq_eq : ∀ e ∈ queriedFinset T ω.1 t, (couplingInvolution T t ω).1 e = ω.1 e :=
            fun _ he ↦ by
              rw [couplingInvolution_def]
              exact ite_eq_left (Or.inl (Or.inl (Finset.mem_coe.mpr he)))
          have hs_eq : ∀ s, ω.2.2 s = s → (couplingInvolution T t ω).1 s = ω.1 s := fun _ hs ↦ by
            rw [couplingInvolution_def]; exact ite_eq_left (Or.inr hs)
          simp only [Ψ, ht, ↓reduceIte, Set.mem_inter_iff, Set.mem_ofPred_eq]
          rw [← hS_meas hx hy hσ (couplingInvolution_fst_mem_sliceSet T t hx hy hσ)
              (couplingInvolution_snd_fst_mem_sliceSet T t hx hy hσ)
              (couplingInvolution_isDisagreementMatching T t hx hy hσ)
              ht ((le_stoppingTime_couplingInvolution_iff A T htc ω).mpr ht)
              (queriedFinset_couplingInvolution_eq T htc ω) hq_eq rfl hs_eq,
            coupledZ_couplingInvolution_eq A T hx hy hσ ht]
        · simp only [Ψ, ht, ↓reduceIte, Set.mem_inter_iff, Set.mem_ofPred_eq]
          exact ⟨fun h ↦ absurd (hS_le ω h.1) ht, fun h ↦ absurd (hS_le ω h.1) ht⟩
    rw [couplingProb_eq_fintype_sum, couplingProb_eq_fintype_sum]
    refine (Fintype.sum_equiv (Equiv.ofBijective Ψ hΨ_inv.bijective) _ _ fun ω ↦ ?_).symm
    simp only [Equiv.ofBijective_apply]
    by_cases hv : valid ω
    · by_cases ht : t ≤ stoppingTime A T ω.1
      · have hΨ_eq : Ψ ω = couplingInvolution T t ω := ite_eq_left ht
        have hvΨ : valid (couplingInvolution T t ω) := hΨ_eq ▸ hΨ_valid ω hv
        by_cases h1 : ω ∈ S ∩ {ω' | ω'.2.1 ∈ B}
        · rw [ite_eq_left ⟨hv.1, hv.2.1, hv.2.2, h1⟩, hΨ_eq,
            ite_eq_left ⟨hvΨ.1, hvΨ.2.1, hvΨ.2.2, hΨ_eq ▸ (hΨ_mem ω hv).mpr h1⟩,
            card_matchingFinset_couplingInvolution T t hv.1 hv.2.1 hv.2.2]
        · rw [ite_eq_right fun h ↦ h1 h.2.2.2,
            ite_eq_right fun h ↦ h1 ((hΨ_mem ω hv).mp h.2.2.2)]
      · have hno1 : ¬(Ψ ω ∈ S ∩ {ω' | coupledZ A T ω' t ∈ B}) := fun h ↦ by
          have h' := h.1; dsimp only [Ψ] at h'; rw [ite_eq_right ht] at h'; exact ht (hS_le ω h')
        rw [ite_eq_right fun h ↦ ht (hS_le ω h.2.2.2.1), ite_eq_right fun h ↦ hno1 h.2.2.2]
    · have hvΨ : ¬valid (Ψ ω) := fun h ↦ hv (hΨ_inv ω ▸ hΨ_valid (Ψ ω) h)
      rw [ite_eq_right fun h ↦ hv ⟨h.1, h.2.1, h.2.2.1⟩,
        ite_eq_right fun h ↦ hvΨ ⟨h.1, h.2.1, h.2.2.1⟩]
  · simp [Set.eq_empty_of_forall_notMem fun ω h ↦
      htc ((hS_le ω h).trans (stoppingTime_le_card A T ω.1))]

/-- **Lemma 2.3**: conditioned on $t \le \tau({\bf X})$, the queried prefix and
values ${\bf X}_{{\bf e}_{[t]}}$, and the disagreement matching $\sigma$, ${\bf Z}^{(t)}$ and
${\bf Y}$ have identical conditional distributions. -/
theorem couplingProb_coupledZ_eq_of_lemma23 {E : Type*} [Fintype E] (k : ℕ)
    (A : Set (E → Bool)) (T : DecisionTree E) (t : ℕ)
    (S : Set (CouplingSpace E))
    (hS_le : ∀ ω ∈ S, t ≤ stoppingTime A T ω.1)
    (hS_meas : ∀ ⦃ω ω' : CouplingSpace E⦄,
      ω.1 ∈ sliceSet E k → ω.2.1 ∈ sliceSet E k → IsDisagreementMatching ω.1 ω.2.1 ω.2.2 →
      ω'.1 ∈ sliceSet E k → ω'.2.1 ∈ sliceSet E k → IsDisagreementMatching ω'.1 ω'.2.1 ω'.2.2 →
      t ≤ stoppingTime A T ω.1 → t ≤ stoppingTime A T ω'.1 →
      queriedFinset T ω'.1 t = queriedFinset T ω.1 t →
      (∀ e ∈ queriedFinset T ω.1 t, ω'.1 e = ω.1 e) →
      ω'.2.2 = ω.2.2 →
      (ω ∈ S ↔ ω' ∈ S))
    (B : Set (E → Bool)) :
    couplingProb E k (S ∩ {ω | coupledZ A T ω t ∈ B}) =
      couplingProb E k (S ∩ {ω | ω.2.1 ∈ B}) :=
  couplingProb_coupledZ_eq_of_claim24 k A T t S hS_le
    (fun _ _ hx hy hσ hx' hy' hσ' ht ht' hq heq hσ_eq _ ↦
      hS_meas hx hy hσ hx' hy' hσ' ht ht' hq heq hσ_eq) B

end CouplingInvolution

/-! ### Conditional law and independence of ${\bf Z}^{(n)}$ (Lemma 2.2 & Eq. 8) -/

section Lemma22

private lemma couplingProb_eq_sum_stoppingTime {E : Type*} [Fintype E] (k : ℕ)
    (A : Set (E → Bool)) (T : DecisionTree E) (E₀ : Set (CouplingSpace E)) :
    couplingProb E k E₀ = ∑ t ∈ Finset.Icc 1 (Fintype.card E),
      couplingProb E k (E₀ ∩ {ω | stoppingTime A T ω.1 = t}) := by
  have huniv : E₀ = ⋃ t ∈ Finset.Icc 1 (Fintype.card E),
      (E₀ ∩ {ω | stoppingTime A T ω.1 = t}) := by
    ext ω; simp only [Finset.mem_Icc, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨stoppingTime A T ω.1,
      ⟨one_le_stoppingTime A T ω.1, stoppingTime_le_card A T ω.1⟩, h, rfl⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
  have hsum : ∀ s : Finset ℕ,
      couplingProb E k (⋃ t ∈ s, (E₀ ∩ {ω | stoppingTime A T ω.1 = t})) =
        ∑ t ∈ s, couplingProb E k (E₀ ∩ {ω | stoppingTime A T ω.1 = t}) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Finset.sum_empty]
        rw [couplingProb_def, measureReal_empty]
    | insert a s ha ih =>
        rw [show (⋃ t ∈ insert a s, (E₀ ∩ {ω | stoppingTime A T ω.1 = t})) =
            (E₀ ∩ {ω | stoppingTime A T ω.1 = a}) ∪
              ⋃ t ∈ s, (E₀ ∩ {ω | stoppingTime A T ω.1 = t}) from by ext _; simp,
          couplingProb_union_of_disjoint k (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
            simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq] at h1 h2
            rcases h2 with ⟨t, ht, _, ht_eq⟩; exact ha ((h1.2.symm.trans ht_eq) ▸ ht)),
          Finset.sum_insert ha, ih]
  conv_lhs => rw [huniv]
  exact hsum (Finset.Icc 1 (Fintype.card E))

/-- **Lemma 2.2(a)**: conditioned on $t \le \tau({\bf X})$ and
${\bf X}_{{\bf e}_{[t]}}$, ${\bf Z}^{(t)}$ has law $P_{k,E}$. -/
theorem couplingProb_coupledZ_eq_mul_of_le_stoppingTime {E : Type*} [Fintype E] {k : ℕ}
    (hk : k ≤ Fintype.card E) (A : Set (E → Bool)) (T : DecisionTree E) (t : ℕ)
    (S : Set (CouplingSpace E))
    (hS_le : ∀ ω ∈ S, t ≤ stoppingTime A T ω.1)
    (hS_meas : ∀ ⦃ω ω' : CouplingSpace E⦄,
      queriedFinset T ω'.1 t = queriedFinset T ω.1 t →
      (∀ e ∈ queriedFinset T ω.1 t, ω'.1 e = ω.1 e) →
      (ω ∈ S ↔ ω' ∈ S))
    (B : Set (E → Bool)) :
    couplingProb E k (S ∩ {ω | coupledZ A T ω t ∈ B}) =
      couplingProb E k S * kOutOfEProb E k B := by
  rw [couplingProb_coupledZ_eq_of_lemma23 k A T t S hS_le
    (fun _ _ _ _ _ _ _ _ _ _ hq heq _ ↦ hS_meas hq heq) B]
  let S₁ : Set (E → Bool) := {x | ∃ y σ, (x, y, σ) ∈ S}
  have hS_eq : S = {ω : CouplingSpace E | ω.1 ∈ S₁} := by
    ext ω; exact ⟨fun h ↦ ⟨ω.2.1, ω.2.2, h⟩,
      fun ⟨y, σ, h⟩ ↦ (hS_meas (ω := (ω.1, y, σ)) (ω' := ω) rfl (fun _ _ ↦ rfl)).mp h⟩
  rw [show S ∩ {ω | ω.2.1 ∈ B} = {ω | ω.1 ∈ S₁ ∧ ω.2.1 ∈ B} from by ext ω; rw [hS_eq]; rfl,
    hS_eq, couplingProb_xy_mem_prod hk S₁ B, couplingProb_fst_mem hk S₁]

/-- **Lemma 2.2(b) (first part)**: for $n = |E|$, ${\bf Z}^{(n)}$ is
independent of ${\bf X}_{{\bf e}_{[\tau]}}$ and has law $P_{k,E}$. -/
theorem couplingProb_coupledZ_card_indep_stopped {E : Type*} [Fintype E] {k : ℕ}
    (hk : k ≤ Fintype.card E) (A : Set (E → Bool)) (T : DecisionTree E)
    (S : Set (CouplingSpace E))
    (hS_meas : ∀ ⦃ω ω' : CouplingSpace E⦄,
      queriedFinset T ω'.1 (stoppingTime A T ω'.1) =
        queriedFinset T ω.1 (stoppingTime A T ω.1) →
      (∀ e ∈ queriedFinset T ω.1 (stoppingTime A T ω.1), ω'.1 e = ω.1 e) →
      (ω ∈ S ↔ ω' ∈ S))
    (B : Set (E → Bool)) :
    couplingProb E k (S ∩ {ω | coupledZ A T ω (Fintype.card E) ∈ B}) =
      couplingProb E k S * kOutOfEProb E k B := by
  let n := Fintype.card E
  let St : ℕ → Set (CouplingSpace E) := fun t ↦ S ∩ {ω | stoppingTime A T ω.1 = t}
  rw [couplingProb_eq_sum_stoppingTime k A T, couplingProb_eq_sum_stoppingTime k A T S,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htn : t ≤ n := (Finset.mem_Icc.mp ht).2
  rw [show (S ∩ {ω | coupledZ A T ω n ∈ B}) ∩ {ω | stoppingTime A T ω.1 = t} =
      St t ∩ {ω | coupledZ A T ω t ∈ B} from by
    ext ω; simp only [St, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨⟨hS, hB⟩, hτ⟩ ↦ ⟨⟨hS, hτ⟩, ?_⟩, fun ⟨⟨hS, hτ⟩, hB⟩ ↦ ⟨⟨hS, ?_⟩, hτ⟩⟩
    · rw [coupledZ_eq_of_ge_stoppingTime A T ω (stoppingTime_le_card A T ω.1), hτ] at hB; exact hB
    · rw [coupledZ_eq_of_ge_stoppingTime A T ω (stoppingTime_le_card A T ω.1), hτ]; exact hB]
  refine couplingProb_coupledZ_eq_mul_of_le_stoppingTime hk A T t (St t)
    (fun _ h ↦ h.2.ge) (fun ω ω' hq heq ↦ ?_) B
  simp only [St, Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hS, hτ⟩ ↦ ?_, fun ⟨hS, hτ'⟩ ↦ ?_⟩
  · have hτ' : stoppingTime A T ω'.1 = t := (stoppingTime_eq_iff_of_eqOn A T htn (hτ ▸ heq)).mpr hτ
    exact ⟨(hS_meas (hτ'.symm ▸ hτ.symm ▸ hq) (fun e he ↦ heq e (hτ ▸ he))).mp hS, hτ'⟩
  · have hτ : stoppingTime A T ω.1 = t :=
      (stoppingTime_eq_iff_of_eqOn A T htn (fun e he ↦ (heq e (hq ▸ he)).symm)).mpr hτ'
    exact ⟨(hS_meas (hτ'.symm ▸ hτ.symm ▸ hq) (fun e he ↦ heq e (hτ ▸ he))).mpr hS, hτ⟩

/-- **Lemma 2.2(b) (second part)**: ${\bf Z}^{(n)}$ is independent of ${\bf X}$
and has distribution $P_{k,E}$. -/
theorem couplingProb_fst_mem_and_coupledZ_card_mem {E : Type*} [Fintype E] {k : ℕ}
    (hk : k ≤ Fintype.card E) (A B : Set (E → Bool)) (T : DecisionTree E) :
    couplingProb E k {ω | ω.1 ∈ A ∧ coupledZ A T ω (Fintype.card E) ∈ B} =
      kOutOfEProb E k A * kOutOfEProb E k B := by
  change couplingProb E k ({ω | ω.1 ∈ A} ∩ {ω | coupledZ A T ω (Fintype.card E) ∈ B}) = _
  rw [couplingProb_coupledZ_card_indep_stopped hk A T {ω | ω.1 ∈ A}
    (fun _ _ _ heq_q ↦ (mem_iff_of_eqOn_stoppingTime heq_q).symm) B, couplingProb_fst_mem hk A]

/-- Marginal law of ${\bf Z}^{(n)}$ under `couplingProb E k` equals $P_{k,E}$. -/
theorem couplingProb_coupledZ_card_mem {E : Type*} [Fintype E] {k : ℕ}
    (hk : k ≤ Fintype.card E) (A B : Set (E → Bool)) (T : DecisionTree E) :
    couplingProb E k {ω | coupledZ A T ω (Fintype.card E) ∈ B} = kOutOfEProb E k B := by
  rw [show {ω : CouplingSpace E | coupledZ A T ω (Fintype.card E) ∈ B} =
      {ω | ω.1 ∈ Set.univ} ∩ {ω | coupledZ A T ω (Fintype.card E) ∈ B} from by ext _; simp,
    couplingProb_coupledZ_card_indep_stopped hk A T {ω | ω.1 ∈ Set.univ}
      (fun _ _ _ _ ↦ Iff.rfl) B, couplingProb_fst_mem hk Set.univ, kOutOfEProb_univ hk, one_mul]

private lemma coupledZ_compl_left {E : Type*} [Fintype E]
    (A : Set (E → Bool)) (T : DecisionTree E) (ω : CouplingSpace E) (j : ℕ) :
    coupledZ Aᶜ T ω j = coupledZ A T ω j := by
  have hτ : stoppingTime Aᶜ T ω.1 = stoppingTime A T ω.1 := by
    have hdet : ∀ m, DeterminesAt Aᶜ T ω.1 m ↔ DeterminesAt A T ω.1 m := fun m ↦ by
      rw [determinesAt_iff, determinesAt_iff]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun z hz ↦ not_iff_not.mp (h3 z hz)⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun z hz ↦ not_iff_not.mpr (h3 z hz)⟩⟩
    exact le_antisymm
      (stoppingTime_le_of_determinesAt ((hdet _).mpr (determinesAt_stoppingTime A T ω.1)))
      (stoppingTime_le_of_determinesAt ((hdet _).mp (determinesAt_stoppingTime Aᶜ T ω.1)))
  induction j with
  | zero => simp
  | succ r ih =>
      by_cases hr : r + 1 ≤ stoppingTime A T ω.1
      · have hr' : r + 1 ≤ stoppingTime Aᶜ T ω.1 := hτ ▸ hr
        rw [coupledZ_succ_of_le Aᶜ T ω hr', coupledZ_succ_of_le A T ω hr, ih]
      · have hr' : ¬(r + 1 ≤ stoppingTime Aᶜ T ω.1) := fun h ↦ hr (hτ ▸ h)
        rw [coupledZ_succ_of_gt Aᶜ T ω (Nat.lt_of_not_ge hr'),
          coupledZ_succ_of_gt A T ω (Nat.lt_of_not_ge hr), ih]

/-- **Eq. (8)**: variance identity
$2 P_{k,E}(A)(1 - P_{k,E}(A)) = \mathbb{P}(!({\bf X}, {\bf Z}^{(n)}, A))$. -/
theorem two_mul_prob_mul_one_sub_eq_couplingProb_exclusivelyIn {E : Type*} [Fintype E] {k : ℕ}
    (hk : k ≤ Fintype.card E) (A : Set (E → Bool)) (T : DecisionTree E) :
    2 * kOutOfEProb E k A * (1 - kOutOfEProb E k A) =
      couplingProb E k {ω | ExclusivelyIn ω.1 (coupledZ A T ω (Fintype.card E)) A} := by
  let S₁ : Set (CouplingSpace E) := {ω | ω.1 ∈ A ∧ coupledZ A T ω (Fintype.card E) ∈ Aᶜ}
  let S₂ : Set (CouplingSpace E) := {ω | ω.1 ∈ Aᶜ ∧ coupledZ A T ω (Fintype.card E) ∈ A}
  have h1 := couplingProb_fst_mem_and_coupledZ_card_mem hk A Aᶜ T
  have h2 := couplingProb_fst_mem_and_coupledZ_card_mem hk Aᶜ A T
  simp_rw [coupledZ_compl_left] at h2
  rw [show {ω : CouplingSpace E | ExclusivelyIn ω.1 (coupledZ A T ω (Fintype.card E)) A} =
      S₁ ∪ S₂ from by ext ω; rfl,
    couplingProb_union_of_disjoint k (S₁ := S₁) (S₂ := S₂)
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1 h1.1)]
  dsimp only [S₁, S₂]; rw [h1, h2, kOutOfEProb_compl hk A]; ring

end Lemma22

/-! ### `TERM(1)` and `TERM(2)` bounds (Eqs. 9–19) -/

section Term1AndTerm2

/-- **Eq. (9)**: decomposition of
$\mathbb{P}(!({\bf X}, {\bf Z}^{(n)}, A))$ into `TERM(1)` ($d({\bf X}, {\bf Y}) < c_1 n$) and
`TERM(2)` ($d({\bf X}, {\bf Y}) \ge c_1 n$). -/
theorem couplingProb_exclusivelyIn_split {E : Type*} [Fintype E] (k : ℕ)
    (A : Set (E → Bool)) (T : DecisionTree E) (c₁ : ℝ) :
    couplingProb E k {ω | ExclusivelyIn ω.1 (coupledZ A T ω (Fintype.card E)) A} =
      couplingProb E k {ω | ExclusivelyIn ω.1 (coupledZ A T ω (Fintype.card E)) A ∧
        (disagreeDist ω.1 ω.2.1 : ℝ) < c₁ * (Fintype.card E : ℝ)} +
      couplingProb E k {ω | ExclusivelyIn ω.1 (coupledZ A T ω (Fintype.card E)) A ∧
        c₁ * (Fintype.card E : ℝ) ≤ (disagreeDist ω.1 ω.2.1 : ℝ)} := by
  let S₁ : Set (CouplingSpace E) :=
    {ω | ExclusivelyIn ω.1 (coupledZ A T ω (Fintype.card E)) A ∧
      (disagreeDist ω.1 ω.2.1 : ℝ) < c₁ * (Fintype.card E : ℝ)}
  let S₂ : Set (CouplingSpace E) :=
    {ω | ExclusivelyIn ω.1 (coupledZ A T ω (Fintype.card E)) A ∧
      c₁ * (Fintype.card E : ℝ) ≤ (disagreeDist ω.1 ω.2.1 : ℝ)}
  rw [show {ω : CouplingSpace E | ExclusivelyIn ω.1 (coupledZ A T ω (Fintype.card E)) A} =
      S₁ ∪ S₂ from by
        ext ω; simp only [S₁, S₂, Set.mem_union, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ (lt_or_ge _ _).imp (⟨h, ·⟩) (⟨h, ·⟩), fun h ↦ h.elim And.left And.left⟩,
    couplingProb_union_of_disjoint k (S₁ := S₁) (S₂ := S₂)
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2.2)]

private lemma exists_perm_eq_comp_of_hammingWeight_eq {E : Type*} [Fintype E]
    {x₁ x₂ : E → Bool} (hw : hammingWeight x₁ = hammingWeight x₂) :
    ∃ π : Equiv.Perm E, x₂ = x₁ ∘ π := by
  classical
  have h1 : Fintype.card {e : E // x₂ e = true} = Fintype.card {e : E // x₁ e = true} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]; exact hw.symm
  have h2 : Fintype.card {e : E // ¬(x₂ e = true)} = Fintype.card {e : E // ¬(x₁ e = true)} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h1]
  let π : Equiv.Perm E :=
    ((Equiv.sumCompl (fun e ↦ x₂ e = true)).symm.trans
      (Equiv.sumCongr (Fintype.equivOfCardEq h1) (Fintype.equivOfCardEq h2))).trans
      (Equiv.sumCompl (fun e ↦ x₁ e = true))
  refine ⟨π, funext fun e ↦ ?_⟩
  by_cases he : x₂ e = true
  · have hπ := (Fintype.equivOfCardEq h1 ⟨e, he⟩).2
    simp only [Function.comp_apply, π, Equiv.trans_apply,
      Equiv.sumCompl_symm_apply_of_pos (p := fun g ↦ x₂ g = true) he, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.sumCompl_apply_inl]; rw [he, hπ]
  · have hπ := (Fintype.equivOfCardEq h2 ⟨e, he⟩).2
    simp only [Function.comp_apply, π, Equiv.trans_apply,
      Equiv.sumCompl_symm_apply_of_neg (p := fun g ↦ x₂ g = true) he, Equiv.sumCongr_apply,
      Sum.map_inr, Equiv.sumCompl_apply_inr] at hπ ⊢
    cases h2v : x₂ e <;> cases h1v : x₁ _ <;> simp_all

private lemma disagreeDist_comp_equiv {E : Type*} [Fintype E]
    (x y : E → Bool) (π : Equiv.Perm E) : disagreeDist (x ∘ π) (y ∘ π) = disagreeDist x y := by
  rw [disagreeDist_def, disagreeDist_def]
  refine Finset.card_bij (fun e _ ↦ π e)
    (fun _ he ↦ by rw [mem_disagreeSet_iff] at he ⊢; exact he)
    (fun _ _ _ _ h ↦ π.injective h) fun f hf ↦ ⟨π.symm f, ?_, π.apply_symm_apply f⟩
  rw [mem_disagreeSet_iff] at hf ⊢; simpa using hf

private lemma disagreeDist_eq_of_isDisagreementMatching {E : Type*} [Fintype E] {k : ℕ}
    {ω ω' : CouplingSpace E}
    (hx : ω.1 ∈ sliceSet E k) (hy : ω.2.1 ∈ sliceSet E k)
    (hσ : IsDisagreementMatching ω.1 ω.2.1 ω.2.2)
    (hx' : ω'.1 ∈ sliceSet E k) (hy' : ω'.2.1 ∈ sliceSet E k)
    (hσ' : IsDisagreementMatching ω'.1 ω'.2.1 ω'.2.2) (hσ_eq : ω'.2.2 = ω.2.2) :
    disagreeDist ω'.1 ω'.2.1 = disagreeDist ω.1 ω.2.1 := by
  rw [disagreeDist_def, disagreeDist_def]; congr 1; ext e
  rw [mem_disagreeSet_iff, mem_disagreeSet_iff, not_iff_not,
    ← hσ.apply_eq_self_iff hx hy e, ← hσ'.apply_eq_self_iff hx' hy' e, hσ_eq]

/-- Independence of ${\bf X}$ and $d({\bf X}, {\bf Y})$ under `couplingProb E k`: for any event
$B \subseteq \{0,1\}^E$, $\mathbb{P}({\bf X} \in B, d({\bf X}, {\bf Y}) < c_1 n) =
P_{k,E}(B) \cdot \mathbb{P}(d({\bf X}, {\bf Y}) < c_1 n)$. -/
theorem couplingProb_fst_mem_and_disagreeDist_lt {E : Type*} [Fintype E] {k : ℕ}
    (hk : k ≤ Fintype.card E) (B : Set (E → Bool)) (c₁ : ℝ) :
    couplingProb E k {ω | ω.1 ∈ B ∧
        (disagreeDist ω.1 ω.2.1 : ℝ) < c₁ * (Fintype.card E : ℝ)} =
      kOutOfEProb E k B *
        couplingProb E k {ω | (disagreeDist ω.1 ω.2.1 : ℝ) < c₁ * (Fintype.card E : ℝ)} := by
  classical
  let n := Fintype.card E
  let P : (E → Bool) → (E → Bool) → Prop := fun x y ↦ (disagreeDist x y : ℝ) < c₁ * (n : ℝ)
  have hconst_cnt : ∀ x₁ ∈ sliceFinset E k, ∀ x₂ ∈ sliceFinset E k,
      ((sliceFinset E k).filter fun y ↦ P x₁ y).card =
        ((sliceFinset E k).filter fun y ↦ P x₂ y).card := by
    intro x₁ hx₁ x₂ hx₂
    rcases exists_perm_eq_comp_of_hammingWeight_eq
      ((mem_sliceFinset_iff.mp hx₁).trans (mem_sliceFinset_iff.mp hx₂).symm) with ⟨π, rfl⟩
    refine Finset.card_bij (fun y _ ↦ y ∘ π) (fun y hy ↦ ?_)
      (fun _ _ _ _ h ↦ funext fun e ↦ by have := congrFun h (π.symm e); simpa using this)
      fun y hy ↦ ⟨y ∘ π.symm, ?_, funext fun e ↦ by simp⟩
    · rcases Finset.mem_filter.mp hy with ⟨hy_sl, hy_p⟩
      refine Finset.mem_filter.mpr ⟨mem_sliceFinset_iff.mpr
        (by rw [hammingWeight_comp_equiv]; exact mem_sliceFinset_iff.mp hy_sl), ?_⟩
      dsimp only [P] at hy_p ⊢; rwa [disagreeDist_comp_equiv]
    · rcases Finset.mem_filter.mp hy with ⟨hy_sl, hy_p⟩
      refine Finset.mem_filter.mpr ⟨mem_sliceFinset_iff.mpr
        (by rw [hammingWeight_comp_equiv]; exact mem_sliceFinset_iff.mp hy_sl), ?_⟩
      dsimp only [P] at hy_p ⊢
      have h1 : disagreeDist (x₁ ∘ π) y = disagreeDist x₁ (y ∘ π.symm) := by
        simpa [Function.comp_def] using (disagreeDist_comp_equiv (x₁ ∘ π) y π.symm).symm
      rwa [← h1]
  rcases sliceSet_nonempty hk with ⟨x₀, hx₀⟩
  let M : ℕ := ((sliceFinset E k).filter fun y ↦ P x₀ y).card
  have hcount : ∀ C : Set (E → Bool), couplingProb E k {ω | ω.1 ∈ C ∧ P ω.1 ω.2.1} =
      ((((sliceFinset E k).filter (· ∈ C)).card : ℝ) * (M : ℝ)) / ((n.choose k : ℝ) ^ 2) := by
    intro C
    rw [show {ω : CouplingSpace E | ω.1 ∈ C ∧ P ω.1 ω.2.1} =
        {ω | (ω.1, ω.2.1) ∈ {p : (E → Bool) × (E → Bool) | p.1 ∈ C ∧ P p.1 p.2}} from rfl,
      couplingProb_xy_mem_card, ← Nat.cast_mul, Finset.filter_congr_decidable]; congr 2
    simp_rw [Finset.card_filter, Finset.sum_product]
    have hrow_sum : ∀ x ∈ sliceFinset E k,
        (∑ y ∈ sliceFinset E k, if x ∈ C ∧ P x y then 1 else 0) = if x ∈ C then M else 0 := by
      intro x hx
      by_cases hxC : x ∈ C
      · simp only [hxC, true_and, ↓reduceIte, ← Finset.card_filter]
        exact hconst_cnt x hx x₀ (mem_sliceFinset_iff.mpr hx₀)
      · simp [hxC]
    change (∑ x ∈ sliceFinset E k, ∑ y ∈ sliceFinset E k, if x ∈ C ∧ P x y then 1 else 0) = _
    rw [Finset.sum_congr rfl hrow_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  have hc_ne : ((Fintype.card E).choose k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  rw [hcount B, show {ω : CouplingSpace E | P ω.1 ω.2.1} =
      {ω | ω.1 ∈ (Set.univ : Set (E → Bool)) ∧ P ω.1 ω.2.1} from by ext _; simp,
    hcount Set.univ]; dsimp only [n]
  rw [show (@Finset.filter _ (· ∈ (Set.univ : Set (E → Bool)))
        (fun _ ↦ Classical.propDecidable _) (sliceFinset E k)).card =
      (Fintype.card E).choose k from by rw [← card_sliceFinset E k]; congr 1; ext _; simp,
    kOutOfEProb_eq_card_filter_div]; field_simp

/-- **Eqs. (11)–(14)**: upper bound on `TERM(1)`,
$\mathbb{P}(!({\bf X}, {\bf Z}^{(n)}, A), d({\bf X}, {\bf Y}) < c_1 n) \le
4 P_{k,E}(A)(1 - P_{k,E}(A)) \mathbb{P}(d({\bf X}, {\bf Y}) < c_1 n)$. -/
theorem term1_couplingProb_le {E : Type*} [Fintype E] {k : ℕ}
    (hk : k ≤ Fintype.card E) (A : Set (E → Bool)) (T : DecisionTree E) (c₁ : ℝ) :
    couplingProb E k {ω | ExclusivelyIn ω.1 (coupledZ A T ω (Fintype.card E)) A ∧
        (disagreeDist ω.1 ω.2.1 : ℝ) < c₁ * (Fintype.card E : ℝ)} ≤
      4 * kOutOfEProb E k A * (1 - kOutOfEProb E k A) *
        couplingProb E k {ω | (disagreeDist ω.1 ω.2.1 : ℝ) < c₁ * (Fintype.card E : ℝ)} := by
  let n := Fintype.card E
  let D : Set (CouplingSpace E) := {ω | (disagreeDist ω.1 ω.2.1 : ℝ) < c₁ * (n : ℝ)}
  have hreplace : ∀ (B₁ B₂ : Set (E → Bool)),
      (∀ ⦃x x' : E → Bool⦄,
        (∀ e ∈ queriedFinset T x (stoppingTime A T x), x' e = x e) → (x ∈ B₁ ↔ x' ∈ B₁)) →
      couplingProb E k {ω | ω.1 ∈ B₁ ∧ coupledZ A T ω n ∈ B₂ ∧ ω ∈ D} =
        couplingProb E k {ω | ω.1 ∈ B₁ ∧ ω.2.1 ∈ B₂ ∧ ω ∈ D} := by
    intro B₁ B₂ hB₁
    rw [couplingProb_eq_sum_stoppingTime k A T, couplingProb_eq_sum_stoppingTime k A T]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htn : t ≤ n := (Finset.mem_Icc.mp ht).2
    let St : Set (CouplingSpace E) := {ω | stoppingTime A T ω.1 = t ∧ ω.1 ∈ B₁ ∧ ω ∈ D}
    rw [show ({ω : CouplingSpace E | ω.1 ∈ B₁ ∧ coupledZ A T ω n ∈ B₂ ∧ ω ∈ D} ∩
          {ω | stoppingTime A T ω.1 = t}) = St ∩ {ω | coupledZ A T ω t ∈ B₂} from by
        ext ω; simp only [St, Set.mem_inter_iff, Set.mem_ofPred_eq]
        refine ⟨fun ⟨⟨h1, h2, h3⟩, hτ⟩ ↦ ⟨⟨hτ, h1, h3⟩, ?_⟩,
          fun ⟨⟨hτ, h1, h3⟩, h2⟩ ↦ ⟨⟨h1, ?_, h3⟩, hτ⟩⟩
        · rw [coupledZ_eq_of_ge_stoppingTime A T ω (stoppingTime_le_card A T ω.1), hτ] at h2
          exact h2
        · rw [coupledZ_eq_of_ge_stoppingTime A T ω (stoppingTime_le_card A T ω.1), hτ]
          exact h2,
      show ({ω : CouplingSpace E | ω.1 ∈ B₁ ∧ ω.2.1 ∈ B₂ ∧ ω ∈ D} ∩
          {ω | stoppingTime A T ω.1 = t}) = St ∩ {ω | ω.2.1 ∈ B₂} from by
        ext ω; simp only [St, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto]
    refine couplingProb_coupledZ_eq_of_lemma23 k A T t St (fun _ h ↦ h.1.ge)
      (fun ω ω' hx hy hσ hx' hy' hσ' _ _ _ heq hσ_eq ↦ ?_) B₂
    simp only [St, D, Set.mem_ofPred_eq,
      disagreeDist_eq_of_isDisagreementMatching hx hy hσ hx' hy' hσ' hσ_eq]
    refine ⟨fun ⟨hτ, hB, hD⟩ ↦ ⟨(stoppingTime_eq_iff_of_eqOn A T htn (hτ ▸ heq)).mpr hτ,
        (hB₁ fun e he ↦ heq e (hτ ▸ he)).mp hB, hD⟩, fun ⟨hτ', hB', hD'⟩ ↦ ?_⟩
    have hτ : stoppingTime A T ω.1 = t := (stoppingTime_eq_iff_of_eqOn A T htn (hτ' ▸ heq)).mp hτ'
    exact ⟨hτ, (hB₁ fun e he ↦ heq e (hτ ▸ he)).mpr hB', hD'⟩
  have hmeas_A : ∀ ⦃x x' : E → Bool⦄,
      (∀ e ∈ queriedFinset T x (stoppingTime A T x), x' e = x e) → (x ∈ A ↔ x' ∈ A) :=
    fun _ _ heq ↦ (mem_iff_of_eqOn_stoppingTime heq).symm
  let L₁ : Set (CouplingSpace E) := {ω | ω.1 ∈ A ∧ coupledZ A T ω n ∈ Aᶜ ∧ ω ∈ D}
  let L₂ : Set (CouplingSpace E) := {ω | ω.1 ∈ Aᶜ ∧ coupledZ A T ω n ∈ A ∧ ω ∈ D}
  let R₁ : Set (CouplingSpace E) := {ω | ω.1 ∈ A ∧ ω.2.1 ∈ Aᶜ ∧ ω ∈ D}
  let R₂ : Set (CouplingSpace E) := {ω | ω.1 ∈ Aᶜ ∧ ω.2.1 ∈ A ∧ ω ∈ D}
  have hR_swap : couplingProb E k R₂ = couplingProb E k R₁ := by
    rw [show R₂ = {ω : CouplingSpace E | (ω.2.1, ω.1) ∈
        {p : (E → Bool) × (E → Bool) | p.1 ∈ A ∧ p.2 ∈ Aᶜ ∧
          (disagreeDist p.1 p.2 : ℝ) < c₁ * (n : ℝ)}} from by
        ext ω; simp only [R₂, D, Set.mem_ofPred_eq, disagreeDist_comm]; tauto,
      couplingProb_xy_swap hk]; rfl
  let p : ℝ := kOutOfEProb E k A
  have hp0 : 0 ≤ p := kOutOfEProb_nonneg k A
  have hp1 : p ≤ 1 := kOutOfEProb_le_one k A
  have hmin_quad : min p (1 - p) ≤ 2 * p * (1 - p) := by
    by_cases hph : p ≤ 1 / 2
    · exact (min_le_left _ _).trans (by nlinarith)
    · push Not at hph; exact (min_le_right _ _).trans (by nlinarith)
  change couplingProb E k {ω | ExclusivelyIn ω.1 (coupledZ A T ω n) A ∧ ω ∈ D} ≤ _
  rw [show {ω : CouplingSpace E | ExclusivelyIn ω.1 (coupledZ A T ω n) A ∧ ω ∈ D} = L₁ ∪ L₂ from by
      ext ω; simp only [L₁, L₂, exclusivelyIn_def, Set.mem_union, Set.mem_ofPred_eq]; tauto,
    couplingProb_union_of_disjoint k (S₁ := L₁) (S₂ := L₂)
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1 h1.1),
    hreplace A Aᶜ hmeas_A, hreplace Aᶜ A (fun _ _ heq ↦ not_congr (hmeas_A heq)), hR_swap]
  have hmin_prob : couplingProb E k R₁ ≤
      min (couplingProb E k {ω | ω.1 ∈ A ∧ ω ∈ D}) (couplingProb E k {ω | ω.1 ∈ Aᶜ ∧ ω ∈ D}) :=
    le_min (couplingProb_mono k fun _ h ↦ ⟨h.1, h.2.2⟩)
      (hR_swap ▸ couplingProb_mono k fun _ h ↦ ⟨h.1, h.2.2⟩)
  dsimp only [n, D, Set.mem_ofPred_eq] at hmin_prob
  rw [couplingProb_fst_mem_and_disagreeDist_lt hk A c₁,
    couplingProb_fst_mem_and_disagreeDist_lt hk Aᶜ c₁, kOutOfEProb_compl hk A,
    ← min_mul_of_nonneg p (1 - p) (couplingProb_nonneg k D)] at hmin_prob
  have hquad_mul := mul_le_mul_of_nonneg_right hmin_quad (couplingProb_nonneg k D)
  linarith

/-- Pointwise pivotal-pair domination for increasing events: if $A$ is increasing, $y \notin A$,
and $y^{(e,f)} \in A$ with $e \ne f$, then either $e$ or $f$ is $0$-pivotal for $A$ in $y$. -/
theorem isZeroPivotal_or_of_isPivotalPair_of_not_mem {E : Type*} {A : Set (E → Bool)}
    (hA : IsUpperSet A) {y : E → Bool} (hy : y ∉ A) {e f : E} (_hef : e ≠ f)
    (hswap : swapSites y e f ∈ A) :
    IsZeroPivotal A y e ∨ IsZeroPivotal A y f := by
  have hsame : y e = y f → swapSites y e f = y := fun h ↦ by
    ext g; by_cases hge : g = e
    · subst hge; simp [h]
    · by_cases hgf : g = f
      · subst hgf; simp [h]
      · rw [swapSites_of_ne _ hge hgf]
  cases hye : y e <;> cases hyf : y f
  · exact absurd (hsame (hye.trans hyf.symm) ▸ hswap) hy
  · exact Or.inl ((isZeroPivotal_of_isUpperSet_iff hA).mpr
      ⟨hy, hA (swapSites_le_flipSite_of_false_true hye hyf) hswap, hye⟩)
  · rw [swapSites_comm] at hswap
    exact Or.inr ((isZeroPivotal_of_isUpperSet_iff hA).mpr
      ⟨hy, hA (swapSites_le_flipSite_of_false_true hyf hye) hswap, hyf⟩)
  · exact absurd (hsame (hye.trans hyf.symm) ▸ hswap) hy

/-- Pair-pivotality probability bound for increasing events under $P_{k,E}$:
$P_{k,E}((e, f)\text{ is pivotal}) \le 2(I_{k,E}^A(e) + I_{k,E}^A(f))$. -/
theorem kOutOfEProb_isPivotalPair_le {E : Type*} [Fintype E] (k : ℕ)
    {A : Set (E → Bool)} (hA : IsUpperSet A) {e f : E} (hef : e ≠ f) :
    kOutOfEProb E k {y | IsPivotalPair A y e f} ≤
      2 * (zeroPivotalInfluence k A e + zeroPivotalInfluence k A f) := by
  let S₁ : Set (E → Bool) := {y | y ∉ A ∧ swapSites y e f ∈ A}
  let S₂ : Set (E → Bool) := {y | y ∈ A ∧ swapSites y e f ∉ A}
  have hS₂_eq : kOutOfEProb E k S₂ = kOutOfEProb E k S₁ := by
    rw [show S₂ = (fun y : E → Bool ↦ swapSites y e f) ⁻¹' S₁ from by
      ext y; simp [S₁, S₂, and_comm], kOutOfEProb_preimage_swapSites]
  calc
    kOutOfEProb E k {y | IsPivotalPair A y e f}
      = kOutOfEProb E k (S₁ ∪ S₂) := by
          congr 1; ext y; simp only [S₁, S₂, isPivotalPair_iff_exclusivelyIn, exclusivelyIn_def,
            Set.mem_union, Set.mem_ofPred_eq]; tauto
    _ ≤ kOutOfEProb E k S₁ + kOutOfEProb E k S₂ := kOutOfEProb_union_le k S₁ S₂
    _ = 2 * kOutOfEProb E k S₁ := by rw [hS₂_eq]; ring
    _ ≤ 2 * kOutOfEProb E k ({y | IsZeroPivotal A y e} ∪ {y | IsZeroPivotal A y f}) :=
        mul_le_mul_of_nonneg_left (kOutOfEProb_mono k fun _ hy ↦
          isZeroPivotal_or_of_isPivotalPair_of_not_mem hA hy.1 hef hy.2) (by norm_num)
    _ ≤ 2 * (zeroPivotalInfluence k A e + zeroPivotalInfluence k A f) := by
        rw [zeroPivotalInfluence_def, zeroPivotalInfluence_def]
        exact mul_le_mul_of_nonneg_left (kOutOfEProb_union_le k _ _) (by norm_num)

private lemma couplingProb_biUnion_le {E : Type*} [Fintype E] (k : ℕ)
    {ι : Type*} (s : Finset ι) (f : ι → Set (CouplingSpace E)) :
    couplingProb E k (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, couplingProb E k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Finset.sum_empty]
      rw [couplingProb_def, measureReal_empty]
  | insert a s ha ih =>
      rw [show (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i from by ext _; simp,
        Finset.sum_insert ha]
      exact (couplingProb_union_le k _ _).trans (add_le_add_right ih _)

/-- **Eqs. (15)–(18)**: upper bound on `TERM(2)`,
$\mathbb{P}(!({\bf X}, {\bf Z}^{(n)}, A), d({\bf X}, {\bf Y}) \ge c_1 n) \le
\frac{4}{c_1}\left(\sum_e I(e)\delta_e + \sum_e I(e)\bar\delta\right)$. -/
theorem term2_couplingProb_le {E : Type*} [Fintype E] {k : ℕ}
    (hk : k ≤ Fintype.card E) {A : Set (E → Bool)} (hA : IsUpperSet A)
    (T : DecisionTree E) {c₁ : ℝ} (hc₁ : 0 < c₁) :
    couplingProb E k {ω | ExclusivelyIn ω.1 (coupledZ A T ω (Fintype.card E)) A ∧
        c₁ * (Fintype.card E : ℝ) ≤ (disagreeDist ω.1 ω.2.1 : ℝ)} ≤
      (4 / c₁) * (∑ e : E, zeroPivotalInfluence k A e * revealment k A T e +
        ∑ e : E, zeroPivotalInfluence k A e * avgRevealment k A T) := by
  classical
  let n := Fintype.card E
  have hn_pos : 0 < n := T.card_pos
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  let I : Finset ℕ := Finset.Icc 1 n
  let Dge : Set (CouplingSpace E) := {ω | c₁ * (n : ℝ) ≤ (disagreeDist ω.1 ω.2.1 : ℝ)}
  let Valid : Set (CouplingSpace E) :=
    {ω | ω.1 ∈ sliceSet E k ∧ ω.2.1 ∈ sliceSet E k ∧ IsDisagreementMatching ω.1 ω.2.1 ω.2.2}
  let TermEvent : ℕ → E → E → Set (CouplingSpace E) := fun t e f ↦
    {ω | t ≤ stoppingTime A T ω.1 ∧
      (∃ ht : t - 1 < n, querySeq T ω.1 ⟨t - 1, ht⟩ = e) ∧
      IsPivotalPair A (coupledZ A T ω t) e f ∧ ω.2.2 e = f ∧ ω ∈ Dge}
  have hsub_union :
      ({ω : CouplingSpace E | ExclusivelyIn ω.1 (coupledZ A T ω n) A ∧ ω ∈ Dge} ∩ Valid) ⊆
        ⋃ t ∈ I, ⋃ e ∈ (Finset.univ : Finset E),
          ⋃ f ∈ Finset.univ.filter (· ≠ e), TermEvent t e f := by
    intro ω ⟨⟨hex, hD⟩, ⟨hx, hy, hσ⟩⟩
    have hstep_ex : ∃ t ∈ I, t ≤ stoppingTime A T ω.1 ∧
        ExclusivelyIn (coupledZ A T ω (t - 1)) (coupledZ A T ω t) A := by
      by_contra hno; push Not at hno
      have hinv : ∀ m ≤ stoppingTime A T ω.1, (coupledZ A T ω m ∈ A ↔ ω.1 ∈ A) := fun m hm ↦ by
        induction m with
        | zero => simp
        | succ r ih =>
            have hnot_ex := hno (r + 1) (Finset.mem_Icc.mpr
              ⟨Nat.succ_pos r, hm.trans (stoppingTime_le_card A T ω.1)⟩) hm
            rw [exclusivelyIn_iff_not_iff, not_not] at hnot_ex
            exact hnot_ex.symm.trans (ih (Nat.le_of_succ_le hm))
      have hfin := hinv (stoppingTime A T ω.1) le_rfl
      rw [← coupledZ_eq_of_ge_stoppingTime A T ω (stoppingTime_le_card A T ω.1)] at hfin
      exact exclusivelyIn_iff_not_iff.mp hex hfin.symm
    rcases hstep_ex with ⟨t, htI, htτ, hex_t⟩
    rcases Finset.mem_Icc.mp htI with ⟨ht1, htn⟩
    have ht1_le : (t - 1) + 1 ≤ stoppingTime A T ω.1 := by omega
    have hlt_n : t - 1 < n := by omega
    let e := querySeq T ω.1 ⟨t - 1, hlt_n⟩
    have hstep' : coupledZ A T ω t = coupledZ A T ω (t - 1) ∨
        coupledZ A T ω t = swapSites (coupledZ A T ω (t - 1)) e (ω.2.2 e) := by
      have h0 := coupledZ_succ_eq_self_or_swapSites A T hx hy hσ ht1_le
      simpa only [(by omega : (t - 1) + 1 = t),
        (rfl : (⟨t - 1, ht1_le.trans (stoppingTime_le_card A T ω.1)⟩ : Fin n) = ⟨t - 1, hlt_n⟩),
        e] using h0
    have hex_t' := exclusivelyIn_symm.mp hex_t
    have hpiv : IsPivotalPair A (coupledZ A T ω t) e (ω.2.2 e) := by
      rcases hstep' with heq | hswap
      · rw [heq] at hex_t'; exact absurd hex_t' (not_exclusivelyIn_self _ _)
      · exact isPivotalPair_iff_exclusivelyIn.mpr
          ((by rw [hswap, swapSites_swapSites] :
            swapSites (coupledZ A T ω t) e (ω.2.2 e) = coupledZ A T ω (t - 1)).symm ▸ hex_t')
    refine Set.mem_iUnion₂.mpr ⟨t, htI, Set.mem_iUnion₂.mpr ⟨e, Finset.mem_univ e,
      Set.mem_iUnion₂.mpr ⟨ω.2.2 e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpiv.1.symm⟩,
        ⟨htτ, ⟨hlt_n, rfl⟩, hpiv, rfl, hD⟩⟩⟩⟩
  let qStep : ℕ → E → ℝ := fun t e ↦
    kOutOfEProb E k {x | t ≤ stoppingTime A T x ∧ ∃ ht : t - 1 < n, querySeq T x ⟨t - 1, ht⟩ = e}
  have hterm_bound : ∀ t ∈ I, ∀ e : E, ∀ f ∈ Finset.univ.filter (· ≠ e),
      couplingProb E k (TermEvent t e f) ≤ (4 / (c₁ * (n : ℝ))) * qStep t e *
        (zeroPivotalInfluence k A e + zeroPivotalInfluence k A f) := by
    intro t htI e f hf
    have hef : e ≠ f := (Finset.mem_filter.mp hf).2.symm
    rcases Finset.mem_Icc.mp htI with ⟨ht1, htn⟩
    have hlt_n : t - 1 < n := by omega
    let St : Set (CouplingSpace E) :=
      {ω | t ≤ stoppingTime A T ω.1 ∧
        (∃ ht : t - 1 < n, querySeq T ω.1 ⟨t - 1, ht⟩ = e) ∧ ω.2.2 e = f ∧ ω ∈ Dge}
    have hreplace_t : couplingProb E k (TermEvent t e f) =
        couplingProb E k (St ∩ {ω | ω.2.1 ∈ {y | IsPivotalPair A y e f}}) := by
      rw [show TermEvent t e f = St ∩ {ω | coupledZ A T ω t ∈ {y | IsPivotalPair A y e f}} from by
        ext ω; simp only [TermEvent, St, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto]
      refine couplingProb_coupledZ_eq_of_lemma23 k A T t St (fun _ h ↦ h.1)
        (fun ω ω' hx hy hσ hx' hy' hσ' ht ht' _ heq hσ_eq ↦ ?_) _
      have hq_step : querySeq T ω'.1 ⟨t - 1, hlt_n⟩ = querySeq T ω.1 ⟨t - 1, hlt_n⟩ :=
        querySeq_eq_of_eqOn T hlt_n fun g hg ↦ heq g (queriedFinset_mono T ω.1 (Nat.sub_le t 1) hg)
      simp only [St, Dge, Set.mem_ofPred_eq,
        disagreeDist_eq_of_isDisagreementMatching hx hy hσ hx' hy' hσ' hσ_eq]
      exact ⟨fun ⟨_, ⟨_, hq1⟩, hσ1, hD1⟩ ↦ ⟨ht', ⟨hlt_n, hq_step.trans hq1⟩, hσ_eq ▸ hσ1, hD1⟩,
        fun ⟨_, ⟨_, hq1'⟩, hσ1', hD1'⟩ ↦
          ⟨ht, ⟨hlt_n, hq_step.symm.trans hq1'⟩, hσ_eq.symm ▸ hσ1', hD1'⟩⟩
    let Sxy : Set ((E → Bool) × (E → Bool)) :=
      {p | (t ≤ stoppingTime A T p.1 ∧ ∃ ht : t - 1 < n, querySeq T p.1 ⟨t - 1, ht⟩ = e) ∧
        IsPivotalPair A p.2 e f}
    have hdrop : couplingProb E k
        {ω | (ω.1, ω.2.1) ∈ Sxy ∧ c₁ * (n : ℝ) ≤ (disagreeDist ω.1 ω.2.1 : ℝ)} ≤
        qStep t e * kOutOfEProb E k {y | IsPivotalPair A y e f} := by
      rw [← couplingProb_xy_mem_prod hk]; exact couplingProb_mono k fun _ h ↦ h.1
    rw [hreplace_t, show St ∩ {ω | ω.2.1 ∈ {y | IsPivotalPair A y e f}} =
        {ω | (ω.1, ω.2.1) ∈ Sxy ∧ c₁ * (n : ℝ) ≤ (disagreeDist ω.1 ω.2.1 : ℝ) ∧ ω.2.2 e = f} from by
        ext ω; simp only [St, Sxy, Dge, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto]
    calc
      couplingProb E k {ω | (ω.1, ω.2.1) ∈ Sxy ∧
          c₁ * (n : ℝ) ≤ (disagreeDist ω.1 ω.2.1 : ℝ) ∧ ω.2.2 e = f}
        ≤ (2 / (c₁ * (n : ℝ))) * couplingProb E k
            {ω | (ω.1, ω.2.1) ∈ Sxy ∧ c₁ * (n : ℝ) ≤ (disagreeDist ω.1 ω.2.1 : ℝ)} :=
          couplingProb_pair_match_le Sxy (mul_pos hc₁ (Nat.cast_pos.mpr hn_pos)) hef
      _ ≤ (2 / (c₁ * (n : ℝ))) * (qStep t e * kOutOfEProb E k {y | IsPivotalPair A y e f}) :=
          mul_le_mul_of_nonneg_left hdrop (by positivity)
      _ ≤ (2 / (c₁ * (n : ℝ))) *
            (qStep t e * (2 * (zeroPivotalInfluence k A e + zeroPivotalInfluence k A f))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (kOutOfEProb_isPivotalPair_le k hA hef) (kOutOfEProb_nonneg k _)) (by positivity)
      _ = (4 / (c₁ * (n : ℝ))) * qStep t e *
            (zeroPivotalInfluence k A e + zeroPivotalInfluence k A f) := by ring
  have hrev_sum : ∀ e : E, ∑ t ∈ I, qStep t e = revealment k A T e := fun e ↦ by
    rw [revealment_eq_sum_step]
    refine Finset.sum_bij (fun t ht ↦
        (⟨t - 1, by have := (Finset.mem_Icc.mp ht).1; have := (Finset.mem_Icc.mp ht).2; omega⟩ :
          Fin n))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb h ↦ by
        have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1
        have := congrArg Fin.val h; dsimp at this; omega)
      (fun i _ ↦ ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos i.1, Nat.succ_le_of_lt i.2⟩,
        Fin.ext (Nat.add_sub_cancel i.1 1)⟩) fun t ht ↦ ?_
    rcases Finset.mem_Icc.mp ht with ⟨ht1, htn⟩
    dsimp only [qStep]; congr 1; ext x; simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨hτ, ⟨_, hq⟩⟩ ↦ ⟨by omega, hq⟩, fun ⟨hτ, hq⟩ ↦ ⟨by omega, ⟨by omega, hq⟩⟩⟩
  have hsum_eq :
      (∑ t ∈ I, ∑ e : E, ∑ f : E,
        (4 / (c₁ * (n : ℝ))) * qStep t e *
          (zeroPivotalInfluence k A e + zeroPivotalInfluence k A f)) =
      (4 / c₁) * (∑ e : E, zeroPivotalInfluence k A e * revealment k A T e +
        ∑ e : E, zeroPivotalInfluence k A e * avgRevealment k A T) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    have h1' : (∑ t ∈ I, ∑ e : E, ∑ f : E,
        (4 / (c₁ * (n : ℝ))) * qStep t e * zeroPivotalInfluence k A e) =
        (4 / c₁) * ∑ e : E, zeroPivotalInfluence k A e * revealment k A T e := by
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp_rw [show ∀ x : ℕ, (Fintype.card E : ℝ) *
          (4 / (c₁ * (n : ℝ)) * qStep x e * zeroPivotalInfluence k A e) =
          qStep x e * ((Fintype.card E : ℝ) * (4 / (c₁ * (n : ℝ))) *
            zeroPivotalInfluence k A e) from fun _ ↦ by ring]
      rw [← Finset.sum_mul, hrev_sum]
      change (Fintype.card E : ℝ) ≠ 0 at hn_ne; field_simp [hc₁.ne', hn_ne]; dsimp only [n]
    have h2' : (∑ t ∈ I, ∑ e : E, ∑ f : E,
        (4 / (c₁ * (n : ℝ))) * qStep t e * zeroPivotalInfluence k A f) =
        (4 / c₁) * ∑ f : E, zeroPivotalInfluence k A f * avgRevealment k A T := by
      have hfac : (∑ t ∈ I, ∑ e : E, ∑ f : E,
          (4 / (c₁ * (n : ℝ))) * qStep t e * zeroPivotalInfluence k A f) =
          (4 / (c₁ * (n : ℝ))) * (∑ e : E, revealment k A T e) *
            ∑ f : E, zeroPivotalInfluence k A f := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        refine congrArg (· * ∑ f : E, zeroPivotalInfluence k A f) ?_
        rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
        exact congrArg _ (Finset.sum_congr rfl fun e _ ↦ hrev_sum e)
      rw [hfac, avgRevealment_def, ← Finset.sum_mul]; dsimp only [n]; field_simp [hc₁.ne', hn_ne]
    rw [h1', h2', ← mul_add]
  change couplingProb E k {ω | ExclusivelyIn ω.1 (coupledZ A T ω n) A ∧ ω ∈ Dge} ≤ _
  rw [show couplingProb E k {ω | ExclusivelyIn ω.1 (coupledZ A T ω n) A ∧ ω ∈ Dge} =
      couplingProb E k ({ω | ExclusivelyIn ω.1 (coupledZ A T ω n) A ∧ ω ∈ Dge} ∩ Valid) from by
    rw [couplingProb_eq_sum_pairs, couplingProb_eq_sum_pairs]
    refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦
      Finset.sum_congr rfl fun σ hσ ↦ ?_
    have hv : (x, y, σ) ∈ Valid :=
      ⟨mem_sliceFinset_iff.mp hx, mem_sliceFinset_iff.mp hy, mem_matchingFinset_iff.mp hσ⟩
    split_ifs with h1 h2 h2 <;> simp_all]
  calc
    couplingProb E k ({ω | ExclusivelyIn ω.1 (coupledZ A T ω n) A ∧ ω ∈ Dge} ∩ Valid)
      ≤ couplingProb E k (⋃ t ∈ I, ⋃ e ∈ (Finset.univ : Finset E),
          ⋃ f ∈ Finset.univ.filter (· ≠ e), TermEvent t e f) := couplingProb_mono k hsub_union
    _ ≤ ∑ t ∈ I, couplingProb E k (⋃ e ∈ (Finset.univ : Finset E),
          ⋃ f ∈ Finset.univ.filter (· ≠ e), TermEvent t e f) := couplingProb_biUnion_le k I _
    _ ≤ ∑ t ∈ I, ∑ e : E, couplingProb E k (⋃ f ∈ Finset.univ.filter (· ≠ e), TermEvent t e f) :=
        Finset.sum_le_sum fun _ _ ↦ couplingProb_biUnion_le k Finset.univ _
    _ ≤ ∑ t ∈ I, ∑ e : E, ∑ f ∈ Finset.univ.filter (· ≠ e), couplingProb E k (TermEvent t e f) :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ couplingProb_biUnion_le k _ _
    _ ≤ ∑ t ∈ I, ∑ e : E, ∑ f ∈ Finset.univ.filter (· ≠ e),
          (4 / (c₁ * (n : ℝ))) * qStep t e *
            (zeroPivotalInfluence k A e + zeroPivotalInfluence k A f) :=
        Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum fun e _ ↦
          Finset.sum_le_sum fun f hf ↦ hterm_bound t ht e f hf
    _ ≤ (4 / c₁) * (∑ e : E, zeroPivotalInfluence k A e * revealment k A T e +
          ∑ e : E, zeroPivotalInfluence k A e * avgRevealment k A T) := by
        rw [← hsum_eq]
        refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun e _ ↦
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun f _ _ ↦ ?_
        have := kOutOfEProb_nonneg k
          {x | t ≤ stoppingTime A T x ∧ ∃ ht : t - 1 < n, querySeq T x ⟨t - 1, ht⟩ = e}
        have := zeroPivotalInfluence_nonneg k A e; have := zeroPivotalInfluence_nonneg k A f
        positivity

/-- **Eq. (19)**: combined upper bound on
$2 P_{k,E}(A)(1 - P_{k,E}(A))$ for any $c_1 > 0$ and increasing event $A$. -/
theorem two_mul_prob_mul_one_sub_le_combined {E : Type*} [Fintype E] {k : ℕ}
    (hk : k ≤ Fintype.card E) {A : Set (E → Bool)} (hA : IsUpperSet A)
    (T : DecisionTree E) {c₁ : ℝ} (hc₁ : 0 < c₁) :
    2 * kOutOfEProb E k A * (1 - kOutOfEProb E k A) ≤
      4 * kOutOfEProb E k A * (1 - kOutOfEProb E k A) *
          couplingProb E k {ω | (disagreeDist ω.1 ω.2.1 : ℝ) < c₁ * (Fintype.card E : ℝ)} +
        (4 / c₁) * (∑ e : E, zeroPivotalInfluence k A e * revealment k A T e +
          ∑ e : E, zeroPivotalInfluence k A e * avgRevealment k A T) := by
  rw [two_mul_prob_mul_one_sub_eq_couplingProb_exclusivelyIn hk A T,
    couplingProb_exclusivelyIn_split k A T c₁]
  exact add_le_add (term1_couplingProb_le hk A T c₁) (term2_couplingProb_le hk hA T hc₁)

end Term1AndTerm2

end Papers.arxiv_2210_16100
