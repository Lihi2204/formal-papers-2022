module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Escoffier, Olivier Spanjaard,
   Magdaléna Tydrichová, "Euclidean preferences in the plane under $\ell_1$, $\ell_2$ and
   $\ell_\infty$ norms", arXiv:2202.03185 (v2), https://arxiv.org/abs/2202.03185. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03185.Defs

/-!
# Characterization of Four-Candidate $\ell_2$-Euclidean Profiles in the Plane

Formalization of Section 5.1 (, line 943) and Section 5.2
(, lines 1219–1655) of `arXiv:2202.03185v2` under standard Lean axioms:
* The three maximal 18-ranking profiles `profileP1`, `profileP2`, and `profileP3` on four
  candidates (`Fin 4`), their cardinalities (`card_profileP1`, `card_profileP2`, `card_profileP3`),
  pairwise non-isomorphism (`not_areIsomorphicProfiles_profileP1_profileP2`,
  `not_areIsomorphicProfiles_profileP1_profileP3`,
  `not_areIsomorphicProfiles_profileP2_profileP3`), and explicit $\ell_2$-Euclidean realizations in
  `PlaneL2` (`isEuclideanProfile_planeL2_profileP1`, `isEuclideanProfile_planeL2_profileP2`,
  `isEuclideanProfile_planeL2_profileP3`).
* Characterization of 4-candidate $\ell_2$-Euclidean profiles in the plane: a profile on 4
  candidates is Euclidean in `PlaneL2` iff it is isomorphic to a subprofile of `profileP1`,
  `profileP2`, or `profileP3` (`isEuclideanProfile_planeL2_iff_isoToSubprofile`,
  `isEuclideanProfile_planeL2_fin4_iff`).
* Upper bound and maximality: any $\ell_2$-Euclidean profile on 4 candidates in `PlaneL2` has at
  most 18 rankings (`card_le_eighteen_of_isEuclideanProfile_planeL2`), and 18 is the maximum
  cardinality (`isGreatest_card_isEuclideanProfile_planeL2_fin4`).

## Main declarations

- `Papers.arxiv_2202_03185.profileP1`, `Papers.arxiv_2202_03185.profileP2`,
  `Papers.arxiv_2202_03185.profileP3`.
- `Papers.arxiv_2202_03185.card_profileP1`, `Papers.arxiv_2202_03185.card_profileP2`,
  `Papers.arxiv_2202_03185.card_profileP3`.
- `Papers.arxiv_2202_03185.not_areIsomorphicProfiles_profileP1_profileP2`,
  `Papers.arxiv_2202_03185.not_areIsomorphicProfiles_profileP1_profileP3`,
  `Papers.arxiv_2202_03185.not_areIsomorphicProfiles_profileP2_profileP3`.
- `Papers.arxiv_2202_03185.isEuclideanProfile_planeL2_profileP1`,
  `Papers.arxiv_2202_03185.isEuclideanProfile_planeL2_profileP2`,
  `Papers.arxiv_2202_03185.isEuclideanProfile_planeL2_profileP3`.
- `Papers.arxiv_2202_03185.isEuclideanProfile_planeL2_fin4_iff`,
  `Papers.arxiv_2202_03185.isEuclideanProfile_planeL2_iff_isoToSubprofile`.
- `Papers.arxiv_2202_03185.card_le_eighteen_of_isEuclideanProfile_planeL2`,
  `Papers.arxiv_2202_03185.isGreatest_card_isEuclideanProfile_planeL2_fin4`.

## Source correspondence

- `main.tex`:
  -  (line 943):
    `card_le_eighteen_of_isEuclideanProfile_planeL2`,
    `isGreatest_card_isEuclideanProfile_planeL2_fin4`.
  -  (lines 1219–1655): `profileP1`, `profileP2`, `profileP3`,
    `card_profileP1`, `card_profileP2`, `card_profileP3`,
    `not_areIsomorphicProfiles_profileP1_profileP2`,
    `not_areIsomorphicProfiles_profileP1_profileP3`,
    `not_areIsomorphicProfiles_profileP2_profileP3`,
    `isEuclideanProfile_planeL2_profileP1`, `isEuclideanProfile_planeL2_profileP2`,
    `isEuclideanProfile_planeL2_profileP3`.
  -  (line 1264): `isEuclideanProfile_planeL2_fin4_iff`,
    `isEuclideanProfile_planeL2_iff_isoToSubprofile`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_03185

/-! ### The Three Maximal Profiles $\mathcal{P}^*_1, \mathcal{P}^*_2, \mathcal{P}^*_3$ -/

/-- The 18 preference tuples on `Fin 4` forming `profileP1`. -/
def tupleP1 : Fin 18 → (Fin 4 → Fin 4) :=
  ![ ![0, 1, 2, 3], ![0, 1, 3, 2], ![0, 3, 1, 2],
     ![1, 0, 2, 3], ![1, 0, 3, 2], ![1, 2, 0, 3],
     ![1, 2, 3, 0], ![1, 3, 0, 2], ![1, 3, 2, 0],
     ![2, 1, 0, 3], ![2, 1, 3, 0], ![2, 3, 1, 0],
     ![3, 0, 1, 2], ![3, 0, 2, 1], ![3, 1, 0, 2],
     ![3, 1, 2, 0], ![3, 2, 0, 1], ![3, 2, 1, 0] ]

/-- The 18 preference tuples on `Fin 4` forming `profileP2`. -/
def tupleP2 : Fin 18 → (Fin 4 → Fin 4) :=
  ![ ![0, 1, 2, 3], ![0, 1, 3, 2], ![0, 2, 1, 3],
     ![0, 2, 3, 1], ![0, 3, 1, 2], ![0, 3, 2, 1],
     ![1, 0, 2, 3], ![1, 2, 0, 3], ![2, 0, 1, 3],
     ![2, 0, 3, 1], ![2, 1, 0, 3], ![2, 1, 3, 0],
     ![2, 3, 0, 1], ![2, 3, 1, 0], ![3, 0, 1, 2],
     ![3, 0, 2, 1], ![3, 2, 0, 1], ![3, 2, 1, 0] ]

/-- The 18 preference tuples on `Fin 4` forming `profileP3`. -/
def tupleP3 : Fin 18 → (Fin 4 → Fin 4) :=
  ![ ![0, 1, 2, 3], ![0, 1, 3, 2], ![0, 2, 1, 3],
     ![0, 3, 1, 2], ![1, 0, 2, 3], ![1, 0, 3, 2],
     ![1, 2, 0, 3], ![1, 2, 3, 0], ![1, 3, 0, 2],
     ![1, 3, 2, 0], ![2, 0, 1, 3], ![2, 1, 0, 3],
     ![2, 1, 3, 0], ![2, 3, 1, 0], ![3, 0, 1, 2],
     ![3, 1, 0, 2], ![3, 1, 2, 0], ![3, 2, 1, 0] ]

private def invOfTuple (t : Fin 18 → (Fin 4 → Fin 4)) (x : Fin 4 × Fin 4 × Fin 4) : Fin 18 :=
  ((List.finRange 18).find? (fun i ↦ (t i 0, t i 1, t i 2) == x)).getD 0

private lemma tupleP1_outer_inj : Function.Injective tupleP1 := by
  have h : ∀ i : Fin 18, invOfTuple tupleP1 (tupleP1 i 0, tupleP1 i 1, tupleP1 i 2) = i := by
    decide
  intro i j hij; rw [← h i, ← h j, hij]

private lemma tupleP2_outer_inj : Function.Injective tupleP2 := by
  have h : ∀ i : Fin 18, invOfTuple tupleP2 (tupleP2 i 0, tupleP2 i 1, tupleP2 i 2) = i := by
    decide
  intro i j hij; rw [← h i, ← h j, hij]

private lemma tupleP3_outer_inj : Function.Injective tupleP3 := by
  have h : ∀ i : Fin 18, invOfTuple tupleP3 (tupleP3 i 0, tupleP3 i 1, tupleP3 i 2) = i := by
    decide
  intro i j hij; rw [← h i, ← h j, hij]

/-- The 18 strict rankings on `Fin 4` forming `profileP1`. -/
noncomputable def rankP1 (i : Fin 18) : StrictRanking (Fin 4) :=
  rankingOfTuple (tupleP1 i) (by fin_cases i <;> decide)

/-- The 18 strict rankings on `Fin 4` forming `profileP2`. -/
noncomputable def rankP2 (i : Fin 18) : StrictRanking (Fin 4) :=
  rankingOfTuple (tupleP2 i) (by fin_cases i <;> decide)

/-- The 18 strict rankings on `Fin 4` forming `profileP3`. -/
noncomputable def rankP3 (i : Fin 18) : StrictRanking (Fin 4) :=
  rankingOfTuple (tupleP3 i) (by fin_cases i <;> decide)

/-- Injectivity of `rankP1`. -/
theorem rankP1_injective : Function.Injective rankP1 := fun _ _ h ↦
  tupleP1_outer_inj ((rankingOfTuple_eq_iff _ _).mp h)

/-- Injectivity of `rankP2`. -/
theorem rankP2_injective : Function.Injective rankP2 := fun _ _ h ↦
  tupleP2_outer_inj ((rankingOfTuple_eq_iff _ _).mp h)

/-- Injectivity of `rankP3`. -/
theorem rankP3_injective : Function.Injective rankP3 := fun _ _ h ↦
  tupleP3_outer_inj ((rankingOfTuple_eq_iff _ _).mp h)

/-- The first maximal $\ell_2$-Euclidean profile $\mathcal{P}^*_1$ on 4 candidates (`Fin 4`),
consisting of 18 strict rankings. -/
noncomputable def profileP1 : Finset (StrictRanking (Fin 4)) :=
  Finset.univ.map ⟨rankP1, rankP1_injective⟩

/-- The second maximal $\ell_2$-Euclidean profile $\mathcal{P}^*_2$ on 4 candidates (`Fin 4`),
consisting of 18 strict rankings. -/
noncomputable def profileP2 : Finset (StrictRanking (Fin 4)) :=
  Finset.univ.map ⟨rankP2, rankP2_injective⟩

/-- The third maximal $\ell_2$-Euclidean profile $\mathcal{P}^*_3$ on 4 candidates (`Fin 4`),
consisting of 18 strict rankings. -/
noncomputable def profileP3 : Finset (StrictRanking (Fin 4)) :=
  Finset.univ.map ⟨rankP3, rankP3_injective⟩

/-- Membership characterization for `profileP1`. -/
@[simp] theorem mem_profileP1_iff (r : StrictRanking (Fin 4)) :
    r ∈ profileP1 ↔ ∃ i : Fin 18, rankP1 i = r := by
  simp only [profileP1, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]

/-- Membership characterization for `profileP2`. -/
@[simp] theorem mem_profileP2_iff (r : StrictRanking (Fin 4)) :
    r ∈ profileP2 ↔ ∃ i : Fin 18, rankP2 i = r := by
  simp only [profileP2, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]

/-- Membership characterization for `profileP3`. -/
@[simp] theorem mem_profileP3_iff (r : StrictRanking (Fin 4)) :
    r ∈ profileP3 ↔ ∃ i : Fin 18, rankP3 i = r := by
  simp only [profileP3, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]

/-- `profileP1` has cardinality 18. -/
theorem card_profileP1 : profileP1.card = 18 := by
  simp only [profileP1, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- `profileP2` has cardinality 18. -/
theorem card_profileP2 : profileP2.card = 18 := by
  simp only [profileP2, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- `profileP3` has cardinality 18. -/
theorem card_profileP3 : profileP3.card = 18 := by
  simp only [profileP3, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private noncomputable def firstPlaceSet {C : Type*} (R : Finset (StrictRanking C)) (c : C) :
    Finset (StrictRanking C) := by
  classical exact R.filter fun r ↦ ∀ c' ≠ c, r.prefers c c'

private lemma mem_firstPlaceSet_iff {C : Type*} (R : Finset (StrictRanking C)) (c : C)
    (r : StrictRanking C) :
    r ∈ firstPlaceSet R c ↔ r ∈ R ∧ ∀ c' ≠ c, r.prefers c c' := by
  classical simp only [firstPlaceSet, Finset.mem_filter]

private noncomputable def firstPlaceCount {C : Type*} (R : Finset (StrictRanking C)) (c : C) :
    ℕ :=
  (firstPlaceSet R c).card

private lemma firstPlaceCount_congr_eq {C₁ C₂ : Type*}
    {R₁ : Finset (StrictRanking C₁)} {R₂ : Finset (StrictRanking C₂)}
    (hiso : AreIsomorphicProfiles R₁ R₂) (c : C₁) :
    ∃ e : C₁ ≃ C₂, firstPlaceCount R₁ c = firstPlaceCount R₂ (e c) := by
  rcases hiso with ⟨e, he⟩
  refine ⟨e, ?_⟩
  simp only [firstPlaceCount]
  refine Finset.card_bij (fun r _ ↦ StrictRanking.congr e r) ?_ ?_ ?_
  · intro r hr
    rw [mem_firstPlaceSet_iff] at hr ⊢
    refine ⟨(he r).mp hr.1, fun d hd ↦ ?_⟩
    rw [StrictRanking.congr_prefers_iff, Equiv.symm_apply_apply]
    exact hr.2 (e.symm d) fun heq ↦ hd (by rw [← heq, Equiv.apply_symm_apply])
  · intro r₁ _ r₂ _ h
    exact (StrictRanking.congr e).injective h
  · intro r' hr'
    rw [mem_firstPlaceSet_iff] at hr'
    refine ⟨StrictRanking.congr e.symm r', ?_, ?_⟩
    · have hinv : StrictRanking.congr e (StrictRanking.congr e.symm r') = r' := by
        rw [← StrictRanking.congr_symm]; exact (StrictRanking.congr e).apply_symm_apply r'
      rw [mem_firstPlaceSet_iff]
      refine ⟨(he _).mpr (hinv.symm ▸ hr'.1), fun c' hc' ↦ ?_⟩
      rw [StrictRanking.congr_prefers_iff, Equiv.symm_symm]
      exact hr'.2 (e c') (fun heq ↦ hc' (e.injective heq))
    · rw [← StrictRanking.congr_symm]; exact (StrictRanking.congr e).apply_symm_apply r'

private lemma prefers_first_iff_eq_zero (t : Fin 4 → Fin 4) (ht : Function.Injective t)
    (c : Fin 4) : (∀ c' ≠ c, (rankingOfTuple t ht).prefers c c') ↔ t 0 = c := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨i, j, _, hj, hij⟩ := (prefers_rankingOfTuple_iff t ht c (t 0)).mp (h _ hne)
    have hj0 : j = 0 := ht hj
    subst hj0
    exact absurd hij (Fin.not_lt_zero i)
  · intro h c' hc'
    have hbij : Function.Bijective t := (Finite.injective_iff_bijective).mp ht
    obtain ⟨j, rfl⟩ := hbij.2 c'
    have hj0 : (0 : Fin 4) ≠ j := fun heq ↦ hc' (by rw [← h, heq])
    have hlt : (0 : Fin 4) < j := Fin.pos_of_ne_zero hj0.symm
    rw [← h]
    exact (prefers_rankingOfTuple_apply t ht 0 j).mpr hlt

private lemma firstPlaceCount_eq_filter_card {R : Finset (StrictRanking (Fin 4))}
    {tup : Fin 18 → (Fin 4 → Fin 4)} {rank : Fin 18 → StrictRanking (Fin 4)}
    (ht : ∀ i, Function.Injective (tup i)) (hrank : ∀ i, rank i = rankingOfTuple (tup i) (ht i))
    (hinj : Function.Injective rank) (hmem : ∀ r, r ∈ R ↔ ∃ i : Fin 18, rank i = r)
    (c : Fin 4) :
    firstPlaceCount R c = (Finset.univ.filter fun i : Fin 18 ↦ tup i 0 = c).card := by
  classical
  simp only [firstPlaceCount]
  refine Finset.card_bij (fun r hr ↦ ((hmem r).mp (mem_firstPlaceSet_iff R c r |>.mp hr).1).choose)
    ?_ ?_ ?_
  · intro r hr
    rw [mem_firstPlaceSet_iff] at hr
    rw [Finset.mem_filter]
    have hspec : rank ((hmem r).mp hr.1).choose = r := ((hmem r).mp hr.1).choose_spec
    have hpref := hr.2
    rw [← hspec, hrank] at hpref
    exact ⟨Finset.mem_univ _, (prefers_first_iff_eq_zero (tup _) (ht _) c).mp hpref⟩
  · intro r₁ hr₁ r₂ hr₂ hch
    have h1 := ((hmem r₁).mp ((mem_firstPlaceSet_iff R c r₁).mp hr₁).1).choose_spec
    have h2 := ((hmem r₂).mp ((mem_firstPlaceSet_iff R c r₂).mp hr₂).1).choose_spec
    rw [← h1, ← h2, hch]
  · intro i hi
    rw [Finset.mem_filter] at hi
    refine ⟨rank i, ?_, ?_⟩
    · rw [mem_firstPlaceSet_iff]
      refine ⟨(hmem (rank i)).mpr ⟨i, rfl⟩, ?_⟩
      rw [hrank i]
      exact (prefers_first_iff_eq_zero (tup i) (ht i) c).mpr hi.2
    · exact hinj ((hmem (rank i)).mp ((hmem (rank i)).mpr ⟨i, rfl⟩)).choose_spec

private lemma firstPlaceCount_profileP1 (c : Fin 4) :
    firstPlaceCount profileP1 c = 3 ∨ firstPlaceCount profileP1 c = 6 := by
  rw [firstPlaceCount_eq_filter_card (fun i ↦ by fin_cases i <;> decide)
    (fun _ ↦ rfl) rankP1_injective mem_profileP1_iff c]
  fin_cases c <;> decide

private lemma firstPlaceCount_profileP2_one : firstPlaceCount profileP2 1 = 2 := by
  rw [firstPlaceCount_eq_filter_card (fun i ↦ by fin_cases i <;> decide)
    (fun _ ↦ rfl) rankP2_injective mem_profileP2_iff 1]
  decide

private lemma firstPlaceCount_profileP3 (c : Fin 4) :
    firstPlaceCount profileP3 c = 4 ∨ firstPlaceCount profileP3 c = 6 := by
  rw [firstPlaceCount_eq_filter_card (fun i ↦ by fin_cases i <;> decide)
    (fun _ ↦ rfl) rankP3_injective mem_profileP3_iff c]
  fin_cases c <;> decide

private lemma firstPlaceCount_profileP3_zero : firstPlaceCount profileP3 0 = 4 := by
  rw [firstPlaceCount_eq_filter_card (fun i ↦ by fin_cases i <;> decide)
    (fun _ ↦ rfl) rankP3_injective mem_profileP3_iff 0]
  decide

/-- `profileP1` and `profileP2` are not isomorphic. -/
theorem not_areIsomorphicProfiles_profileP1_profileP2 :
    ¬ AreIsomorphicProfiles profileP1 profileP2 := by
  intro hiso
  obtain ⟨e, he⟩ := firstPlaceCount_congr_eq hiso.symm 1
  rw [firstPlaceCount_profileP2_one] at he
  rcases firstPlaceCount_profileP1 (e 1) with h | h <;> omega

/-- `profileP1` and `profileP3` are not isomorphic. -/
theorem not_areIsomorphicProfiles_profileP1_profileP3 :
    ¬ AreIsomorphicProfiles profileP1 profileP3 := by
  intro hiso
  obtain ⟨e, he⟩ := firstPlaceCount_congr_eq hiso.symm 0
  rw [firstPlaceCount_profileP3_zero] at he
  rcases firstPlaceCount_profileP1 (e 0) with h | h <;> omega

/-- `profileP2` and `profileP3` are not isomorphic. -/
theorem not_areIsomorphicProfiles_profileP2_profileP3 :
    ¬ AreIsomorphicProfiles profileP2 profileP3 := by
  intro hiso
  obtain ⟨e, he⟩ := firstPlaceCount_congr_eq hiso 1
  rw [firstPlaceCount_profileP2_one] at he
  rcases firstPlaceCount_profileP3 (e 1) with h | h <;> omega

private lemma rankingArea_nonempty_of_int
    (cx cy : Fin 4 → ℤ) (vx vy : ℤ) (t : Fin 4 → Fin 4) (ht : Function.Injective t)
    (h01 : (vx - cx (t 0)) ^ 2 + (vy - cy (t 0)) ^ 2 <
      (vx - cx (t 1)) ^ 2 + (vy - cy (t 1)) ^ 2)
    (h12 : (vx - cx (t 1)) ^ 2 + (vy - cy (t 1)) ^ 2 <
      (vx - cx (t 2)) ^ 2 + (vy - cy (t 2)) ^ 2)
    (h23 : (vx - cx (t 2)) ^ 2 + (vy - cy (t 2)) ^ 2 <
      (vx - cx (t 3)) ^ 2 + (vy - cy (t 3)) ^ 2) :
    (rankingArea (fun c ↦ planeL2Pt (cx c) (cy c)) (rankingOfTuple t ht)).Nonempty := by
  refine ⟨planeL2Pt vx vy, fun c₁ c₂ hpref ↦ ?_⟩
  rw [prefers_rankingOfTuple_iff] at hpref
  obtain ⟨i, j, rfl, rfl, hij⟩ := hpref
  have h01r : ((vx : ℝ) - cx (t 0)) ^ 2 + ((vy : ℝ) - cy (t 0)) ^ 2 <
      ((vx : ℝ) - cx (t 1)) ^ 2 + ((vy : ℝ) - cy (t 1)) ^ 2 := by exact_mod_cast h01
  have h12r : ((vx : ℝ) - cx (t 1)) ^ 2 + ((vy : ℝ) - cy (t 1)) ^ 2 <
      ((vx : ℝ) - cx (t 2)) ^ 2 + ((vy : ℝ) - cy (t 2)) ^ 2 := by exact_mod_cast h12
  have h23r : ((vx : ℝ) - cx (t 2)) ^ 2 + ((vy : ℝ) - cy (t 2)) ^ 2 <
      ((vx : ℝ) - cx (t 3)) ^ 2 + ((vy : ℝ) - cy (t 3)) ^ 2 := by exact_mod_cast h23
  have h02r : ((vx : ℝ) - cx (t 0)) ^ 2 + ((vy : ℝ) - cy (t 0)) ^ 2 <
      ((vx : ℝ) - cx (t 2)) ^ 2 + ((vy : ℝ) - cy (t 2)) ^ 2 := h01r.trans h12r
  have h03r : ((vx : ℝ) - cx (t 0)) ^ 2 + ((vy : ℝ) - cy (t 0)) ^ 2 <
      ((vx : ℝ) - cx (t 3)) ^ 2 + ((vy : ℝ) - cy (t 3)) ^ 2 := h02r.trans h23r
  have h13r : ((vx : ℝ) - cx (t 1)) ^ 2 + ((vy : ℝ) - cy (t 1)) ^ 2 <
      ((vx : ℝ) - cx (t 3)) ^ 2 + ((vy : ℝ) - cy (t 3)) ^ 2 := h12r.trans h23r
  have hsq : ‖planeL2Pt vx vy - planeL2Pt (cx (t i)) (cy (t i))‖ ^ 2 <
      ‖planeL2Pt vx vy - planeL2Pt (cx (t j)) (cy (t j))‖ ^ 2 := by
    rw [norm_sq_sub_planeL2, norm_sq_sub_planeL2]
    simp only [planeL2Pt_zero, planeL2Pt_one]
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | exact h01r | exact h02r | exact h03r | exact h12r | exact h13r | exact h23r
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma isEuclideanProfile_planeL2_of_int
    {R : Finset (StrictRanking (Fin 4))}
    (cx cy : Fin 4 → ℤ) (vx vy : Fin 18 → ℤ)
    (tup : Fin 18 → (Fin 4 → Fin 4)) (rank : Fin 18 → StrictRanking (Fin 4))
    (ht : ∀ i, Function.Injective (tup i))
    (hrank : ∀ i, rank i = rankingOfTuple (tup i) (ht i))
    (hmem : ∀ r, r ∈ R ↔ ∃ i : Fin 18, rank i = r)
    (h01 : ∀ i : Fin 18, (vx i - cx (tup i 0)) ^ 2 + (vy i - cy (tup i 0)) ^ 2 <
      (vx i - cx (tup i 1)) ^ 2 + (vy i - cy (tup i 1)) ^ 2)
    (h12 : ∀ i : Fin 18, (vx i - cx (tup i 1)) ^ 2 + (vy i - cy (tup i 1)) ^ 2 <
      (vx i - cx (tup i 2)) ^ 2 + (vy i - cy (tup i 2)) ^ 2)
    (h23 : ∀ i : Fin 18, (vx i - cx (tup i 2)) ^ 2 + (vy i - cy (tup i 2)) ^ 2 <
      (vx i - cx (tup i 3)) ^ 2 + (vy i - cy (tup i 3)) ^ 2) :
    IsEuclideanProfile PlaneL2 R := by
  rw [isEuclideanProfile_iff_exists_isCandidateRep]
  refine ⟨fun c ↦ planeL2Pt (cx c) (cy c), fun r hr ↦ ?_⟩
  obtain ⟨i, rfl⟩ := (hmem r).mp hr
  rw [hrank i]
  exact rankingArea_nonempty_of_int cx cy (vx i) (vy i) (tup i) (ht i) (h01 i) (h12 i) (h23 i)

/-- `profileP1` is $\ell_2$-Euclidean in `PlaneL2`. -/
theorem isEuclideanProfile_planeL2_profileP1 : IsEuclideanProfile PlaneL2 profileP1 :=
  isEuclideanProfile_planeL2_of_int
    ![80, 50, 40, 90] ![50, 30, 20, 10]
    ![-74, 70, 75, -101, 68, -150, 50, 68, 64, -150, -150, -14, 74, 139, 71, 64, 140, 33]
    ![249, 33, 28, 250, 26, 221, 21, 25, 9, -28, -150, -150, 27, -70, 21, 7, -72, -150]
    tupleP1 rankP1 _ (fun _ ↦ rfl) mem_profileP1_iff (by decide) (by decide) (by decide)

/-- `profileP2` is $\ell_2$-Euclidean in `PlaneL2`. -/
theorem isEuclideanProfile_planeL2_profileP2 : IsEuclideanProfile PlaneL2 profileP2 :=
  isEuclideanProfile_planeL2_of_int
    ![10, 20, 30, 20] ![100, 110, 100, 40]
    ![-150, -150, -3, 2, -150, -13, -129, 21, 21, 21, 21, 52, 22, 47, -150, -150, 21, 57]
    ![100, 76, 76, 74, 43, 66, 250, 102, 76, 72, 100, 76, 71, 74, -69, -150, -150, 64]
    tupleP2 rankP2 _ (fun _ ↦ rfl) mem_profileP2_iff (by decide) (by decide) (by decide)

/-- `profileP3` is $\ell_2$-Euclidean in `PlaneL2`. -/
theorem isEuclideanProfile_planeL2_profileP3 : IsEuclideanProfile PlaneL2 profileP3 :=
  isEuclideanProfile_planeL2_of_int
    ![60, 50, 0, 80] ![100, 20, 10, 10]
    ![-21, 41, -150, 80, 17, 41, 16, 20, 41, 41, -150, -150, -150, 11, 80, 70, 41, 41]
    ![246, 62, 176, 58, 64, 49, 61, 41, 48, -56, 86, 7, -150, -150, 57, 29, -64, -150]
    tupleP3 rankP3 _ (fun _ ↦ rfl) mem_profileP3_iff (by decide) (by decide) (by decide)

/-! ### Characterization of 4-Candidate $\ell_2$-Euclidean Profiles -/

private lemma strictRanking_eq_rankingOfTuple (r : StrictRanking (Fin 4)) :
    ∃ (t : Fin 4 → Fin 4) (ht : Function.Injective t), r = rankingOfTuple t ht := by
  let σ : Fin 4 ≃ Fin 4 := strictRankingEquiv r
  refine ⟨fun i ↦ σ i, σ.injective, ?_⟩
  ext c₁ c₂
  rw [← strictRankingEquiv.symm_apply_apply r]
  simp only [strictRankingEquiv_symm_apply, prefers_rankingOfEquiv_iff,
    prefers_rankingOfTuple_iff]
  constructor
  · intro hlt
    exact ⟨σ.symm c₁, σ.symm c₂, σ.apply_symm_apply c₁, σ.apply_symm_apply c₂, hlt⟩
  · rintro ⟨i, j, hi, hj, hlt⟩
    have hi' : σ.symm c₁ = i := σ.symm_apply_eq.mpr hi.symm
    have hj' : σ.symm c₂ = j := σ.symm_apply_eq.mpr hj.symm
    rw [← hi', ← hj'] at hlt
    exact hlt

private def matchTupleP1 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 18
  | 0, 1, 2, 3 => 0  | 0, 1, 3, 2 => 1  | 0, 3, 1, 2 => 2
  | 1, 0, 2, 3 => 3  | 1, 0, 3, 2 => 4  | 1, 2, 0, 3 => 5
  | 1, 2, 3, 0 => 6  | 1, 3, 0, 2 => 7  | 1, 3, 2, 0 => 8
  | 2, 1, 0, 3 => 9  | 2, 1, 3, 0 => 10 | 2, 3, 1, 0 => 11
  | 3, 0, 1, 2 => 12 | 3, 0, 2, 1 => 13 | 3, 1, 0, 2 => 14
  | 3, 1, 2, 0 => 15 | 3, 2, 0, 1 => 16 | 3, 2, 1, 0 => 17
  | _, _, _, _ => 0

private def matchTupleP2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 18
  | 0, 1, 2, 3 => 0  | 0, 1, 3, 2 => 1  | 0, 2, 1, 3 => 2
  | 0, 2, 3, 1 => 3  | 0, 3, 1, 2 => 4  | 0, 3, 2, 1 => 5
  | 1, 0, 2, 3 => 6  | 1, 2, 0, 3 => 7  | 2, 0, 1, 3 => 8
  | 2, 0, 3, 1 => 9  | 2, 1, 0, 3 => 10 | 2, 1, 3, 0 => 11
  | 2, 3, 0, 1 => 12 | 2, 3, 1, 0 => 13 | 3, 0, 1, 2 => 14
  | 3, 0, 2, 1 => 15 | 3, 2, 0, 1 => 16 | 3, 2, 1, 0 => 17
  | _, _, _, _ => 0

private def matchTupleP3 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 18
  | 0, 1, 2, 3 => 0  | 0, 1, 3, 2 => 1  | 0, 2, 1, 3 => 2
  | 0, 3, 1, 2 => 3  | 1, 0, 2, 3 => 4  | 1, 0, 3, 2 => 5
  | 1, 2, 0, 3 => 6  | 1, 2, 3, 0 => 7  | 1, 3, 0, 2 => 8
  | 1, 3, 2, 0 => 9  | 2, 0, 1, 3 => 10 | 2, 1, 0, 3 => 11
  | 2, 1, 3, 0 => 12 | 2, 3, 1, 0 => 13 | 3, 0, 1, 2 => 14
  | 3, 1, 0, 2 => 15 | 3, 1, 2, 0 => 16 | 3, 2, 1, 0 => 17
  | _, _, _, _ => 0

private lemma matchTupleP1_eq (a b c d : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : ¬ ((a = 0 ∨ a = 2) ∧ (b = 0 ∨ b = 2)))
    (h2 : ¬ (a = 0 ∧ b = 3 ∧ c = 2 ∧ d = 1))
    (h3 : ¬ (a = 2 ∧ b = 3 ∧ c = 0 ∧ d = 1)) :
    tupleP1 (matchTupleP1 a b c d) = ![a, b, c, d] := by
  fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
  all_goals fin_cases c <;> try first | exact absurd rfl hac | exact absurd rfl hbc
  all_goals fin_cases d <;>
    first
    | exact absurd rfl had | exact absurd rfl hbd | exact absurd rfl hcd
    | exact absurd (by decide) h1 | exact absurd (by decide) h2
    | exact absurd (by decide) h3 | rfl

private lemma matchTupleP2_eq (a b c d : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : ¬ ((a = 1 ∨ a = 3) ∧ (b = 1 ∨ b = 3)))
    (h2 : ¬ (a = 1 ∧ b = 0 ∧ c = 3 ∧ d = 2))
    (h3 : ¬ (a = 1 ∧ b = 2 ∧ c = 3 ∧ d = 0)) :
    tupleP2 (matchTupleP2 a b c d) = ![a, b, c, d] := by
  fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
  all_goals fin_cases c <;> try first | exact absurd rfl hac | exact absurd rfl hbc
  all_goals fin_cases d <;>
    first
    | exact absurd rfl had | exact absurd rfl hbd | exact absurd rfl hcd
    | exact absurd (by decide) h1 | exact absurd (by decide) h2
    | exact absurd (by decide) h3 | rfl

private lemma matchTupleP3_eq (a b c d : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hd1 : d ≠ 1) :
    tupleP3 (matchTupleP3 a b c d) = ![a, b, c, d] := by
  fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
  all_goals fin_cases c <;> try first | exact absurd rfl hac | exact absurd rfl hbc
  all_goals fin_cases d <;>
    first
    | exact absurd rfl had | exact absurd rfl hbd | exact absurd rfl hcd
    | exact absurd rfl hd1 | rfl

private lemma prefers_of_mem_pair {t : Fin 4 → Fin 4} (ht : Function.Injective t)
    {a b x y : Fin 4} (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y)
    (h0 : t 0 = a ∨ t 0 = b) (h1 : t 1 = a ∨ t 1 = b) :
    (rankingOfTuple t ht).prefers a x ∧ (rankingOfTuple t ht).prefers a y ∧
      (rankingOfTuple t ht).prefers b x ∧ (rankingOfTuple t ht).prefers b y := by
  have h01 : t 0 ≠ t 1 := ht.ne (by decide)
  have hpair : (t 0 = a ∧ t 1 = b) ∨ (t 0 = b ∧ t 1 = a) := by
    rcases h0 with ha | hb <;> rcases h1 with hc | hd
    · exact absurd (ha.trans hc.symm) h01
    · exact Or.inl ⟨ha, hd⟩
    · exact Or.inr ⟨hb, hc⟩
    · exact absurd (hb.trans hd.symm) h01
  have hmem : ∀ z, z = x ∨ z = y → ∃ j : Fin 4, t j = z ∧ (j = 2 ∨ j = 3) := by
    intro z hz
    obtain ⟨j, hj⟩ := ((Finite.injective_iff_bijective).mp ht).2 z
    refine ⟨j, hj, ?_⟩
    fin_cases j
    · exfalso; change t 0 = z at hj; rcases hz with hzx | hzy <;> rcases h0 with h | h <;>
        rw [h] at hj <;> first
        | exact hax (hj.trans hzx) | exact hay (hj.trans hzy)
        | exact hbx (hj.trans hzx) | exact hby (hj.trans hzy)
    · exfalso; change t 1 = z at hj; rcases hz with hzx | hzy <;> rcases h1 with h | h <;>
        rw [h] at hj <;> first
        | exact hax (hj.trans hzx) | exact hay (hj.trans hzy)
        | exact hbx (hj.trans hzx) | exact hby (hj.trans hzy)
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨jx, hjx, hxj⟩ := hmem x (Or.inl rfl)
  obtain ⟨jy, hjy, hyj⟩ := hmem y (Or.inr rfl)
  have hlt_pref : ∀ i j : Fin 4, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) →
      (rankingOfTuple t ht).prefers (t i) (t j) := by
    intro i j hi hj
    refine (prefers_rankingOfTuple_apply t ht i j).mpr ?_
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> decide
  rcases hpair with ⟨ha0, hb1⟩ | ⟨hb0, ha1⟩
  · exact ⟨ha0 ▸ hjx ▸ hlt_pref 0 jx (Or.inl rfl) hxj,
      ha0 ▸ hjy ▸ hlt_pref 0 jy (Or.inl rfl) hyj,
      hb1 ▸ hjx ▸ hlt_pref 1 jx (Or.inr rfl) hxj,
      hb1 ▸ hjy ▸ hlt_pref 1 jy (Or.inr rfl) hyj⟩
  · exact ⟨ha1 ▸ hjx ▸ hlt_pref 1 jx (Or.inr rfl) hxj,
      ha1 ▸ hjy ▸ hlt_pref 1 jy (Or.inr rfl) hyj,
      hb0 ▸ hjx ▸ hlt_pref 0 jx (Or.inl rfl) hxj,
      hb0 ▸ hjy ▸ hlt_pref 0 jy (Or.inl rfl) hyj⟩

private lemma chain_of_tuple {t : Fin 4 → Fin 4} (ht : Function.Injective t)
    {a b c d : Fin 4} (h0 : t 0 = a) (h1 : t 1 = b) (h2 : t 2 = c) (h3 : t 3 = d) :
    (rankingOfTuple t ht).prefers a b ∧ (rankingOfTuple t ht).prefers b c ∧
      (rankingOfTuple t ht).prefers c d := by
  subst h0 h1 h2 h3
  exact ⟨(prefers_rankingOfTuple_apply t ht 0 1).mpr (by decide),
    (prefers_rankingOfTuple_apply t ht 1 2).mpr (by decide),
    (prefers_rankingOfTuple_apply t ht 2 3).mpr (by decide)⟩

private lemma mem_profileP1_of_not_forbidden (r : StrictRanking (Fin 4))
    (h1 : ¬ (r.prefers 0 1 ∧ r.prefers 0 3 ∧ r.prefers 2 1 ∧ r.prefers 2 3))
    (h2 : ¬ (r.prefers 0 3 ∧ r.prefers 3 2 ∧ r.prefers 2 1))
    (h3 : ¬ (r.prefers 2 3 ∧ r.prefers 3 0 ∧ r.prefers 0 1)) :
    r ∈ profileP1 := by
  obtain ⟨t, ht, rfl⟩ := strictRanking_eq_rankingOfTuple r
  have hf1 : ¬ ((t 0 = 0 ∨ t 0 = 2) ∧ (t 1 = 0 ∨ t 1 = 2)) := fun ⟨ha, hb⟩ ↦
    h1 (prefers_of_mem_pair ht (by decide) (by decide) (by decide) (by decide) ha hb)
  have hf2 : ¬ (t 0 = 0 ∧ t 1 = 3 ∧ t 2 = 2 ∧ t 3 = 1) := fun ⟨ha, hb, hc, hd⟩ ↦
    h2 (chain_of_tuple ht ha hb hc hd)
  have hf3 : ¬ (t 0 = 2 ∧ t 1 = 3 ∧ t 2 = 0 ∧ t 3 = 1) := fun ⟨ha, hb, hc, hd⟩ ↦
    h3 (chain_of_tuple ht ha hb hc hd)
  have heq := matchTupleP1_eq (t 0) (t 1) (t 2) (t 3)
    (ht.ne (by decide)) (ht.ne (by decide)) (ht.ne (by decide))
    (ht.ne (by decide)) (ht.ne (by decide)) (ht.ne (by decide)) hf1 hf2 hf3
  have ht_eq : ![t 0, t 1, t 2, t 3] = t := funext fun i ↦ by fin_cases i <;> rfl
  exact (mem_profileP1_iff _).mpr ⟨matchTupleP1 (t 0) (t 1) (t 2) (t 3),
    (rankingOfTuple_eq_iff _ ht).mpr (heq.trans ht_eq)⟩

private lemma mem_profileP2_of_not_forbidden (r : StrictRanking (Fin 4))
    (h1 : ¬ (r.prefers 1 0 ∧ r.prefers 1 2 ∧ r.prefers 3 0 ∧ r.prefers 3 2))
    (h2 : ¬ (r.prefers 1 0 ∧ r.prefers 0 3 ∧ r.prefers 3 2))
    (h3 : ¬ (r.prefers 1 2 ∧ r.prefers 2 3 ∧ r.prefers 3 0)) :
    r ∈ profileP2 := by
  obtain ⟨t, ht, rfl⟩ := strictRanking_eq_rankingOfTuple r
  have hf1 : ¬ ((t 0 = 1 ∨ t 0 = 3) ∧ (t 1 = 1 ∨ t 1 = 3)) := fun ⟨ha, hb⟩ ↦
    h1 (prefers_of_mem_pair ht (by decide) (by decide) (by decide) (by decide) ha hb)
  have hf2 : ¬ (t 0 = 1 ∧ t 1 = 0 ∧ t 2 = 3 ∧ t 3 = 2) := fun ⟨ha, hb, hc, hd⟩ ↦
    h2 (chain_of_tuple ht ha hb hc hd)
  have hf3 : ¬ (t 0 = 1 ∧ t 1 = 2 ∧ t 2 = 3 ∧ t 3 = 0) := fun ⟨ha, hb, hc, hd⟩ ↦
    h3 (chain_of_tuple ht ha hb hc hd)
  have heq := matchTupleP2_eq (t 0) (t 1) (t 2) (t 3)
    (ht.ne (by decide)) (ht.ne (by decide)) (ht.ne (by decide))
    (ht.ne (by decide)) (ht.ne (by decide)) (ht.ne (by decide)) hf1 hf2 hf3
  have ht_eq : ![t 0, t 1, t 2, t 3] = t := funext fun i ↦ by fin_cases i <;> rfl
  exact (mem_profileP2_iff _).mpr ⟨matchTupleP2 (t 0) (t 1) (t 2) (t 3),
    (rankingOfTuple_eq_iff _ ht).mpr (heq.trans ht_eq)⟩

private lemma mem_profileP3_of_not_isRankedLast (r : StrictRanking (Fin 4))
    (hnot : ¬ r.IsRankedLast 1) : r ∈ profileP3 := by
  obtain ⟨t, ht, rfl⟩ := strictRanking_eq_rankingOfTuple r
  have hd1 : t 3 ≠ 1 := by
    intro h3
    apply hnot
    intro c hc
    obtain ⟨j, hj⟩ := ((Finite.injective_iff_bijective).mp ht).2 c
    have hj3 : j < 3 := by
      have hne : j ≠ 3 := fun heq ↦ hc (by rw [← hj, heq, h3])
      omega
    rw [← hj, ← h3]
    exact (prefers_rankingOfTuple_apply t ht j 3).mpr hj3
  have heq := matchTupleP3_eq (t 0) (t 1) (t 2) (t 3)
    (ht.ne (by decide)) (ht.ne (by decide)) (ht.ne (by decide))
    (ht.ne (by decide)) (ht.ne (by decide)) (ht.ne (by decide)) hd1
  have ht_eq : ![t 0, t 1, t 2, t 3] = t := funext fun i ↦ by fin_cases i <;> rfl
  exact (mem_profileP3_iff _).mpr ⟨matchTupleP3 (t 0) (t 1) (t 2) (t 3),
    (rankingOfTuple_eq_iff _ ht).mpr (heq.trans ht_eq)⟩

private lemma exists_radon_weights (f : Fin 4 → PlaneL2) :
    ∃ α : Fin 4 → ℝ, α ≠ 0 ∧ (∑ i, α i = 0) ∧ (∑ i, α i * f i 0 = 0) ∧
      (∑ i, α i * f i 1 = 0) ∧ (0 ≤ ∑ i, α i * ‖f i‖ ^ 2) := by
  let L : (Fin 4 → ℝ) →ₗ[ℝ] ℝ × (ℝ × ℝ) :=
    { toFun := fun α ↦ (∑ i, α i, ∑ i, α i * f i 0, ∑ i, α i * f i 1)
      map_add' := fun α β ↦ by
        ext <;>
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c α ↦ by
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
  have hrank : Module.finrank ℝ (LinearMap.range L) ≤ 3 := by
    refine (Submodule.finrank_le (LinearMap.range L)).trans_eq ?_
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
  have hker : 0 < Module.finrank ℝ (LinearMap.ker L) := by
    have hsum := LinearMap.finrank_range_add_finrank_ker L
    rw [Module.finrank_fin_fun] at hsum
    omega
  have hbot : LinearMap.ker L ≠ ⊥ := fun h ↦ by
    rw [h, finrank_bot] at hker; exact lt_irrefl 0 hker
  obtain ⟨α₀, hα₀_ker, hα₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hL0 : L α₀ = 0 := LinearMap.mem_ker.mp hα₀_ker
  have h0_sum : ∑ i, α₀ i = 0 := congrArg Prod.fst hL0
  have h0_x : ∑ i, α₀ i * f i 0 = 0 := congrArg (fun p ↦ p.2.1) hL0
  have h0_y : ∑ i, α₀ i * f i 1 = 0 := congrArg (fun p ↦ p.2.2) hL0
  by_cases hΔ : 0 ≤ ∑ i, α₀ i * ‖f i‖ ^ 2
  · exact ⟨α₀, hα₀_ne, h0_sum, h0_x, h0_y, hΔ⟩
  · refine ⟨-α₀, neg_ne_zero.mpr hα₀_ne, ?_, ?_, ?_, ?_⟩
    · simp only [Pi.neg_apply, Finset.sum_neg_distrib, h0_sum, neg_zero]
    · simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, h0_x, neg_zero]
    · simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, h0_y, neg_zero]
    · simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
      linarith

private lemma radon_norm_sq_identity (f : Fin 4 → PlaneL2) (α : Fin 4 → ℝ)
    (hsum : ∑ i, α i = 0) (hx : ∑ i, α i * f i 0 = 0) (hy : ∑ i, α i * f i 1 = 0)
    (p : PlaneL2) :
    ∑ i : Fin 4, α i * ‖p - f i‖ ^ 2 = ∑ i : Fin 4, α i * ‖f i‖ ^ 2 := by
  have hterm : ∀ i : Fin 4, α i * ‖p - f i‖ ^ 2 =
      (p 0 ^ 2 + p 1 ^ 2) * α i - 2 * p 0 * (α i * f i 0) - 2 * p 1 * (α i * f i 1) +
        α i * ‖f i‖ ^ 2 := fun i ↦ by
    rw [norm_sq_sub_planeL2, norm_sq_l2Space (f i), Fin.sum_univ_two]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hsum, hx, hy, mul_zero, sub_zero, zero_add]

private lemma variance_three_identity {w₁ w₂ w₃ x₀ x₁ x₂ x₃ : ℝ}
    (hw : w₁ + w₂ + w₃ = 1) (hx : x₀ = w₁ * x₁ + w₂ * x₂ + w₃ * x₃) :
    w₁ * x₁ ^ 2 + w₂ * x₂ ^ 2 + w₃ * x₃ ^ 2 - x₀ ^ 2 =
      w₁ * w₂ * (x₁ - x₂) ^ 2 + w₁ * w₃ * (x₁ - x₃) ^ 2 + w₂ * w₃ * (x₂ - x₃) ^ 2 := by
  have hw1 : w₁ = 1 - w₂ - w₃ := by linarith
  rw [hx, hw1]; ring

private lemma strict_convex_three {w₁ w₂ w₃ : ℝ} {g₀ g₁ g₂ g₃ : PlaneL2}
    (hw1 : 0 ≤ w₁) (hw2 : 0 ≤ w₂) (hw3 : 0 ≤ w₃) (hw : w₁ + w₂ + w₃ = 1)
    (hx : g₀ 0 = w₁ * g₁ 0 + w₂ * g₂ 0 + w₃ * g₃ 0)
    (hy : g₀ 1 = w₁ * g₁ 1 + w₂ * g₂ 1 + w₃ * g₃ 1)
    (hgn : w₁ * ‖g₁‖ ^ 2 + w₂ * ‖g₂‖ ^ 2 + w₃ * ‖g₃‖ ^ 2 ≤ ‖g₀‖ ^ 2)
    (h01 : g₀ ≠ g₁) (h02 : g₀ ≠ g₂) (h03 : g₀ ≠ g₃)
    (h12 : g₁ ≠ g₂) (h13 : g₁ ≠ g₃) (h23 : g₂ ≠ g₃) : False := by
  have hvar0 := variance_three_identity hw hx
  have hvar1 := variance_three_identity hw hy
  have hgn_eq : ∀ p : PlaneL2, ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := fun p ↦ by
    rw [norm_sq_l2Space p, Fin.sum_univ_two]
  have hd_eq : ∀ p q : PlaneL2, ‖p - q‖ ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 :=
    norm_sq_sub_planeL2
  have hgn' : w₁ * ((g₁ 0) ^ 2 + (g₁ 1) ^ 2) + w₂ * ((g₂ 0) ^ 2 + (g₂ 1) ^ 2) +
      w₃ * ((g₃ 0) ^ 2 + (g₃ 1) ^ 2) ≤ (g₀ 0) ^ 2 + (g₀ 1) ^ 2 := by
    simpa only [hgn_eq] using hgn
  have hcomb : w₁ * w₂ * ‖g₁ - g₂‖ ^ 2 + w₁ * w₃ * ‖g₁ - g₃‖ ^ 2 +
      w₂ * w₃ * ‖g₂ - g₃‖ ^ 2 ≤ 0 := by
    rw [hd_eq g₁ g₂, hd_eq g₁ g₃, hd_eq g₂ g₃]
    linarith
  have hd12 : 0 < ‖g₁ - g₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h12))
  have hd13 : 0 < ‖g₁ - g₃‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h13))
  have hd23 : 0 < ‖g₂ - g₃‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h23))
  have hp12 : 0 ≤ w₁ * w₂ * ‖g₁ - g₂‖ ^ 2 := mul_nonneg (mul_nonneg hw1 hw2) hd12.le
  have hp13 : 0 ≤ w₁ * w₃ * ‖g₁ - g₃‖ ^ 2 := mul_nonneg (mul_nonneg hw1 hw3) hd13.le
  have hp23 : 0 ≤ w₂ * w₃ * ‖g₂ - g₃‖ ^ 2 := mul_nonneg (mul_nonneg hw2 hw3) hd23.le
  have hz12 : w₁ * w₂ = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hd12.ne'
  have hz13 : w₁ * w₃ = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hd13.ne'
  have hz23 : w₂ * w₃ = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hd23.ne'
  rcases mul_eq_zero.mp hz12 with hw1z | hw2z
  · rcases mul_eq_zero.mp hz23 with hw2z' | hw3z
    · rw [hw1z, hw2z'] at hw hx hy
      have hw3' : w₃ = 1 := by linarith
      subst hw3'; simp only [one_mul, zero_mul, zero_add, add_zero] at hx hy
      exact h03 (PiLp.ext (Fin.forall_fin_two.mpr ⟨hx, hy⟩))
    · rw [hw1z, hw3z] at hw hx hy
      have hw2' : w₂ = 1 := by linarith
      subst hw2'; simp only [one_mul, zero_mul, zero_add, add_zero] at hx hy
      exact h02 (PiLp.ext (Fin.forall_fin_two.mpr ⟨hx, hy⟩))
  · rcases mul_eq_zero.mp hz13 with hw1z | hw3z
    · rw [hw1z, hw2z] at hw hx hy
      have hw3' : w₃ = 1 := by linarith
      subst hw3'; simp only [one_mul, zero_mul, zero_add, add_zero] at hx hy
      exact h03 (PiLp.ext (Fin.forall_fin_two.mpr ⟨hx, hy⟩))
    · rw [hw2z, hw3z] at hw hx hy
      have hw1' : w₁ = 1 := by linarith
      subst hw1'; simp only [one_mul, zero_mul, add_zero] at hx hy
      exact h01 (PiLp.ext (Fin.forall_fin_two.mpr ⟨hx, hy⟩))

private lemma not_unique_pos_of_radon (f : Fin 4 → PlaneL2) (hf : Function.Injective f)
    (α : Fin 4 → ℝ) (hsum : ∑ i, α i = 0) (hx : ∑ i, α i * f i 0 = 0)
    (hy : ∑ i, α i * f i 1 = 0) (hΔ : 0 ≤ ∑ i, α i * ‖f i‖ ^ 2)
    {i₀ : Fin 4} (hi₀ : 0 < α i₀) (hnonpos : ∀ j ≠ i₀, α j ≤ 0) : False := by
  let e : Fin 4 ≃ Fin 4 := Equiv.swap 0 i₀
  have he0 : e 0 = i₀ := Equiv.swap_apply_left 0 i₀
  have hβ0 : 0 < α (e 0) := by simpa only [he0] using hi₀
  have hβ_sum : α (e 0) + α (e 1) + α (e 2) + α (e 3) = 0 := by
    rw [← Fin.sum_univ_four (fun k ↦ α (e k)), Equiv.sum_comp e α, hsum]
  have hβ_x : α (e 0) * f (e 0) 0 + α (e 1) * f (e 1) 0 + α (e 2) * f (e 2) 0 +
      α (e 3) * f (e 3) 0 = 0 := by
    rw [← Fin.sum_univ_four (fun k ↦ α (e k) * f (e k) 0),
      Equiv.sum_comp e (fun i ↦ α i * f i 0), hx]
  have hβ_y : α (e 0) * f (e 0) 1 + α (e 1) * f (e 1) 1 + α (e 2) * f (e 2) 1 +
      α (e 3) * f (e 3) 1 = 0 := by
    rw [← Fin.sum_univ_four (fun k ↦ α (e k) * f (e k) 1),
      Equiv.sum_comp e (fun i ↦ α i * f i 1), hy]
  have hβ_Δ : 0 ≤ α (e 0) * ‖f (e 0)‖ ^ 2 + α (e 1) * ‖f (e 1)‖ ^ 2 +
      α (e 2) * ‖f (e 2)‖ ^ 2 + α (e 3) * ‖f (e 3)‖ ^ 2 := by
    rw [← Fin.sum_univ_four (fun k ↦ α (e k) * ‖f (e k)‖ ^ 2),
      Equiv.sum_comp e (fun i ↦ α i * ‖f i‖ ^ 2)]
    exact hΔ
  have hle1 : α (e 1) ≤ 0 := hnonpos (e 1) (fun h ↦
    absurd (e.injective (h.trans he0.symm)) (by decide))
  have hle2 : α (e 2) ≤ 0 := hnonpos (e 2) (fun h ↦
    absurd (e.injective (h.trans he0.symm)) (by decide))
  have hle3 : α (e 3) ≤ 0 := hnonpos (e 3) (fun h ↦
    absurd (e.injective (h.trans he0.symm)) (by decide))
  have hβ0_ne : α (e 0) ≠ 0 := hβ0.ne'
  refine strict_convex_three (w₁ := -α (e 1) / α (e 0)) (w₂ := -α (e 2) / α (e 0))
    (w₃ := -α (e 3) / α (e 0)) (g₀ := f (e 0)) (g₁ := f (e 1)) (g₂ := f (e 2))
    (g₃ := f (e 3))
    (div_nonneg (neg_nonneg.mpr hle1) hβ0.le)
    (div_nonneg (neg_nonneg.mpr hle2) hβ0.le)
    (div_nonneg (neg_nonneg.mpr hle3) hβ0.le)
    (by field_simp; linarith) (by field_simp; linarith) (by field_simp; linarith) ?_
    (hf.ne (e.injective.ne (by decide))) (hf.ne (e.injective.ne (by decide)))
    (hf.ne (e.injective.ne (by decide))) (hf.ne (e.injective.ne (by decide)))
    (hf.ne (e.injective.ne (by decide))) (hf.ne (e.injective.ne (by decide)))
  rw [← sub_nonneg]; field_simp; linarith

private lemma equiv_of_four_distinct {a₀ a₁ a₂ a₃ : Fin 4}
    (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂) (h03 : a₀ ≠ a₃)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) :
    ∃ e : Fin 4 ≃ Fin 4,
      e.symm 0 = a₀ ∧ e.symm 1 = a₁ ∧ e.symm 2 = a₂ ∧ e.symm 3 = a₃ := by
  let t : Fin 4 → Fin 4 := ![a₀, a₁, a₂, a₃]
  have ht : Function.Injective t := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [t] at hij <;>
      first
      | rfl | exact absurd hij h01 | exact absurd hij h01.symm
      | exact absurd hij h02 | exact absurd hij h02.symm
      | exact absurd hij h03 | exact absurd hij h03.symm
      | exact absurd hij h12 | exact absurd hij h12.symm
      | exact absurd hij h13 | exact absurd hij h13.symm
      | exact absurd hij h23 | exact absurd hij h23.symm
  exact ⟨(Equiv.ofBijective t ((Finite.injective_iff_bijective).mp ht)).symm, rfl, rfl, rfl, rfl⟩

private lemma case_one_neg_arith {β₀ β₁ β₂ β₃ d₀ d₁ d₂ d₃ : ℝ}
    (hβ₀ : 0 ≤ β₀) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) (hβ₁ : β₁ < 0)
    (hsum : β₀ + β₁ + β₂ + β₃ = 0) (hd0 : d₀ < d₁) (hd2 : d₂ < d₁) (hd3 : d₃ < d₁)
    (hΔ : 0 ≤ β₀ * d₀ + β₁ * d₁ + β₂ * d₂ + β₃ * d₃) : False := by
  have heq : β₀ * d₀ + β₁ * d₁ + β₂ * d₂ + β₃ * d₃ =
      β₀ * (d₀ - d₁) + β₂ * (d₂ - d₁) + β₃ * (d₃ - d₁) := by
    rw [show β₁ = -(β₀ + β₂ + β₃) by linarith]; ring
  have h0le : β₀ * (d₀ - d₁) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ₀ (sub_nonpos.mpr hd0.le)
  have h2le : β₂ * (d₂ - d₁) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ₂ (sub_nonpos.mpr hd2.le)
  have h3le : β₃ * (d₃ - d₁) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ₃ (sub_nonpos.mpr hd3.le)
  have hpos_sum : 0 < β₀ + β₂ + β₃ := by linarith
  rcases hβ₀.lt_or_eq with h0 | rfl
  · have : β₀ * (d₀ - d₁) < 0 := mul_neg_of_pos_of_neg h0 (sub_neg.mpr hd0)
    linarith
  · rcases hβ₂.lt_or_eq with h2 | rfl
    · have : β₂ * (d₂ - d₁) < 0 := mul_neg_of_pos_of_neg h2 (sub_neg.mpr hd2)
      linarith
    · have h3 : 0 < β₃ := by linarith
      have : β₃ * (d₃ - d₁) < 0 := mul_neg_of_pos_of_neg h3 (sub_neg.mpr hd3)
      linarith

private lemma radon_relabel_sum_and_norm (f : Fin 4 → PlaneL2) (α : Fin 4 → ℝ)
    (hsum : ∑ i, α i = 0) (hx : ∑ i, α i * f i 0 = 0) (hy : ∑ i, α i * f i 1 = 0)
    (hΔ : 0 ≤ ∑ i, α i * ‖f i‖ ^ 2) (e : Fin 4 ≃ Fin 4) (p : PlaneL2) :
    α (e.symm 0) + α (e.symm 1) + α (e.symm 2) + α (e.symm 3) = 0 ∧
      0 ≤ α (e.symm 0) * ‖p - f (e.symm 0)‖ ^ 2 +
        α (e.symm 1) * ‖p - f (e.symm 1)‖ ^ 2 + α (e.symm 2) * ‖p - f (e.symm 2)‖ ^ 2 +
        α (e.symm 3) * ‖p - f (e.symm 3)‖ ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [← Fin.sum_univ_four (fun k ↦ α (e.symm k)), Equiv.sum_comp e.symm α, hsum]
  · rw [← Fin.sum_univ_four (fun k ↦ α (e.symm k) * ‖p - f (e.symm k)‖ ^ 2),
      Equiv.sum_comp e.symm (fun i ↦ α i * ‖p - f i‖ ^ 2),
      radon_norm_sq_identity f α hsum hx hy p]
    exact hΔ

private lemma case_one_neg_iso_profileP3 {f : Fin 4 → PlaneL2} {R : Finset (StrictRanking (Fin 4))}
    (hf : IsCandidateRep PlaneL2 R f) {α : Fin 4 → ℝ}
    (hsum : ∑ i, α i = 0) (hx : ∑ i, α i * f i 0 = 0) (hy : ∑ i, α i * f i 1 = 0)
    (hΔ : 0 ≤ ∑ i, α i * ‖f i‖ ^ 2) {b : Fin 4} (hb : α b < 0)
    (hnonneg : ∀ j ≠ b, 0 ≤ α j) : IsIsoToSubprofile R profileP3 := by
  let e : Fin 4 ≃ Fin 4 := Equiv.swap b 1
  have he1 : e.symm 1 = b := Equiv.swap_apply_right b 1
  have he0 : e.symm 0 ≠ b := fun h ↦ absurd (e.symm.injective (h.trans he1.symm)) (by decide)
  have he2 : e.symm 2 ≠ b := fun h ↦ absurd (e.symm.injective (h.trans he1.symm)) (by decide)
  have he3 : e.symm 3 ≠ b := fun h ↦ absurd (e.symm.injective (h.trans he1.symm)) (by decide)
  refine ⟨e, fun r hr ↦ mem_profileP3_of_not_isRankedLast _ fun hlast ↦ ?_⟩
  obtain ⟨p, hp⟩ := hf r hr
  have hsq : ∀ k : Fin 4, k ≠ 1 →
      ‖p - f (e.symm k)‖ ^ 2 < ‖p - f (e.symm 1)‖ ^ 2 := fun k hk ↦
    (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (hp _ _ ((StrictRanking.congr_prefers_iff e r k 1).mp
        ((StrictRanking.isRankedLast_iff _ _).mp hlast k hk)))
  obtain ⟨hβ_sum, hp_id⟩ := radon_relabel_sum_and_norm f α hsum hx hy hΔ e p
  exact case_one_neg_arith (hnonneg _ he0) (hnonneg _ he2) (hnonneg _ he3)
    (he1 ▸ hb) hβ_sum (hsq 0 (by decide)) (hsq 2 (by decide)) (hsq 3 (by decide)) hp_id

private lemma case_two_two_pos_max_arith {a₁ a₃ b₀ b₂ d₀ d₁ d₂ d₃ : ℝ}
    (ha1 : 0 < a₁) (ha3 : 0 < a₃) (hb0 : 0 < b₀) (hb2 : 0 < b₂)
    (hsum : a₁ + a₃ = b₀ + b₂) (hmax0 : b₀ ≤ a₁) (hmax2 : b₂ ≤ a₁)
    (hΔ : 0 ≤ a₁ * d₁ + a₃ * d₃ - b₀ * d₀ - b₂ * d₂) :
    ¬ (d₁ < d₀ ∧ d₁ < d₂ ∧ d₃ < d₀ ∧ d₃ < d₂) ∧
      ¬ (d₁ < d₀ ∧ d₀ < d₃ ∧ d₃ < d₂) ∧ ¬ (d₁ < d₂ ∧ d₂ < d₃ ∧ d₃ < d₀) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h10, h12, h30, h32⟩
    rcases le_total d₀ d₂ with hd02 | hd20
    · have heq : a₁ * d₁ + a₃ * d₃ - b₀ * d₀ - b₂ * d₂ =
          a₁ * (d₁ - d₀) + a₃ * (d₃ - d₀) + b₂ * (d₀ - d₂) := by
        rw [show b₀ = a₁ + a₃ - b₂ by linarith]; ring
      have hA : a₁ * (d₁ - d₀) < 0 := mul_neg_of_pos_of_neg ha1 (sub_neg.mpr h10)
      have hB : a₃ * (d₃ - d₀) < 0 := mul_neg_of_pos_of_neg ha3 (sub_neg.mpr h30)
      have hC : b₂ * (d₀ - d₂) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb2.le (sub_nonpos.mpr hd02)
      linarith
    · have heq : a₁ * d₁ + a₃ * d₃ - b₀ * d₀ - b₂ * d₂ =
          a₁ * (d₁ - d₂) + a₃ * (d₃ - d₂) + b₀ * (d₂ - d₀) := by
        rw [show b₂ = a₁ + a₃ - b₀ by linarith]; ring
      have hA : a₁ * (d₁ - d₂) < 0 := mul_neg_of_pos_of_neg ha1 (sub_neg.mpr h12)
      have hB : a₃ * (d₃ - d₂) < 0 := mul_neg_of_pos_of_neg ha3 (sub_neg.mpr h32)
      have hC : b₀ * (d₂ - d₀) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb0.le (sub_nonpos.mpr hd20)
      linarith
  · rintro ⟨h10, h03, h32⟩
    have heq : a₁ * d₁ + a₃ * d₃ - b₀ * d₀ - b₂ * d₂ =
        b₀ * (d₁ - d₀) + (b₂ - a₃) * (d₁ - d₂) + a₃ * (d₃ - d₂) := by
      rw [show a₁ = b₀ + b₂ - a₃ by linarith]; ring
    have hA : b₀ * (d₁ - d₀) < 0 := mul_neg_of_pos_of_neg hb0 (sub_neg.mpr h10)
    have hB : (b₂ - a₃) * (d₁ - d₂) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr (by linarith))
    have hC : a₃ * (d₃ - d₂) < 0 := mul_neg_of_pos_of_neg ha3 (sub_neg.mpr h32)
    linarith
  · rintro ⟨h12, h23, h30⟩
    have heq : a₁ * d₁ + a₃ * d₃ - b₀ * d₀ - b₂ * d₂ =
        b₂ * (d₁ - d₂) + (b₀ - a₃) * (d₁ - d₀) + a₃ * (d₃ - d₀) := by
      rw [show a₁ = b₀ + b₂ - a₃ by linarith]; ring
    have hA : b₂ * (d₁ - d₂) < 0 := mul_neg_of_pos_of_neg hb2 (sub_neg.mpr h12)
    have hB : (b₀ - a₃) * (d₁ - d₀) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr (by linarith))
    have hC : a₃ * (d₃ - d₀) < 0 := mul_neg_of_pos_of_neg ha3 (sub_neg.mpr h30)
    linarith

private lemma case_two_two_pos_max_iso_profileP2
    {f : Fin 4 → PlaneL2} {R : Finset (StrictRanking (Fin 4))}
    (hf : IsCandidateRep PlaneL2 R f) {α : Fin 4 → ℝ}
    (hsum : ∑ i, α i = 0) (hx : ∑ i, α i * f i 0 = 0) (hy : ∑ i, α i * f i 1 = 0)
    (hΔ : 0 ≤ ∑ i, α i * ‖f i‖ ^ 2)
    {j₀ i₁ j₂ i₃ : Fin 4}
    (h01 : j₀ ≠ i₁) (h02 : j₀ ≠ j₂) (h03 : j₀ ≠ i₃)
    (h12 : i₁ ≠ j₂) (h13 : i₁ ≠ i₃) (h23 : j₂ ≠ i₃)
    (hi1 : 0 < α i₁) (hi3 : 0 < α i₃) (hj0 : α j₀ < 0) (hj2 : α j₂ < 0)
    (hmax0 : -α j₀ ≤ α i₁) (hmax2 : -α j₂ ≤ α i₁) :
    IsIsoToSubprofile R profileP2 := by
  obtain ⟨e, he0, he1, he2, he3⟩ := equiv_of_four_distinct h01 h02 h03 h12 h13 h23
  refine ⟨e, fun r hr ↦ ?_⟩
  obtain ⟨p, hp⟩ := hf r hr
  have hpref : ∀ a b : Fin 4, (StrictRanking.congr e r).prefers a b →
      ‖p - f (e.symm a)‖ ^ 2 < ‖p - f (e.symm b)‖ ^ 2 := fun a b hab ↦
    (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (hp _ _ ((StrictRanking.congr_prefers_iff e r a b).mp hab))
  obtain ⟨hβ_sum, hp_id⟩ := radon_relabel_sum_and_norm f α hsum hx hy hΔ e p
  rw [he0, he1, he2, he3] at hβ_sum hp_id
  have hforb := case_two_two_pos_max_arith
    (d₀ := ‖p - f j₀‖ ^ 2) (d₁ := ‖p - f i₁‖ ^ 2)
    (d₂ := ‖p - f j₂‖ ^ 2) (d₃ := ‖p - f i₃‖ ^ 2)
    hi1 hi3 (neg_pos.mpr hj0) (neg_pos.mpr hj2)
    (by linarith) hmax0 hmax2 (by linarith)
  refine mem_profileP2_of_not_forbidden _ ?_ ?_ ?_
  · rintro ⟨a, b, c, d⟩; exact hforb.1 ⟨by simpa [he1, he0] using hpref 1 0 a,
      by simpa [he1, he2] using hpref 1 2 b, by simpa [he3, he0] using hpref 3 0 c,
      by simpa [he3, he2] using hpref 3 2 d⟩
  · rintro ⟨a, b, c⟩; exact hforb.2.1 ⟨by simpa [he1, he0] using hpref 1 0 a,
      by simpa [he0, he3] using hpref 0 3 b, by simpa [he3, he2] using hpref 3 2 c⟩
  · rintro ⟨a, b, c⟩; exact hforb.2.2 ⟨by simpa [he1, he2] using hpref 1 2 a,
      by simpa [he2, he3] using hpref 2 3 b, by simpa [he3, he0] using hpref 3 0 c⟩

private lemma case_two_two_neg_max_iso_profileP1
    {f : Fin 4 → PlaneL2} {R : Finset (StrictRanking (Fin 4))}
    (hf : IsCandidateRep PlaneL2 R f) {α : Fin 4 → ℝ}
    (hsum : ∑ i, α i = 0) (hx : ∑ i, α i * f i 0 = 0) (hy : ∑ i, α i * f i 1 = 0)
    (hΔ : 0 ≤ ∑ i, α i * ‖f i‖ ^ 2)
    {i₀ j₁ i₂ j₃ : Fin 4}
    (h01 : i₀ ≠ j₁) (h02 : i₀ ≠ i₂) (h03 : i₀ ≠ j₃)
    (h12 : j₁ ≠ i₂) (h13 : j₁ ≠ j₃) (h23 : i₂ ≠ j₃)
    (hi0 : 0 < α i₀) (hi2 : 0 < α i₂) (hj1 : α j₁ < 0) (hj3 : α j₃ < 0)
    (hmax0 : α i₀ ≤ -α j₁) (hmax2 : α i₂ ≤ -α j₁) :
    IsIsoToSubprofile R profileP1 := by
  obtain ⟨e, he0, he1, he2, he3⟩ := equiv_of_four_distinct h01 h02 h03 h12 h13 h23
  refine ⟨e, fun r hr ↦ ?_⟩
  obtain ⟨p, hp⟩ := hf r hr
  have hpref : ∀ a b : Fin 4, (StrictRanking.congr e r).prefers a b →
      ‖p - f (e.symm a)‖ ^ 2 < ‖p - f (e.symm b)‖ ^ 2 := fun a b hab ↦
    (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (hp _ _ ((StrictRanking.congr_prefers_iff e r a b).mp hab))
  obtain ⟨hβ_sum, hp_id⟩ := radon_relabel_sum_and_norm f α hsum hx hy hΔ e p
  rw [he0, he1, he2, he3] at hβ_sum hp_id
  have hforb := case_two_two_pos_max_arith
    (d₀ := -‖p - f i₀‖ ^ 2) (d₁ := -‖p - f j₁‖ ^ 2)
    (d₂ := -‖p - f i₂‖ ^ 2) (d₃ := -‖p - f j₃‖ ^ 2)
    (neg_pos.mpr hj1) (neg_pos.mpr hj3) hi0 hi2
    (by linarith) hmax0 hmax2 (by linarith)
  refine mem_profileP1_of_not_forbidden _ ?_ ?_ ?_
  · rintro ⟨a, b, c, d⟩; exact hforb.1 ⟨by simpa [he0, he1] using neg_lt_neg (hpref 0 1 a),
      by simpa [he1, he2] using neg_lt_neg (hpref 2 1 c),
      by simpa [he0, he3] using neg_lt_neg (hpref 0 3 b),
      by simpa [he2, he3] using neg_lt_neg (hpref 2 3 d)⟩
  · rintro ⟨a, b, c⟩; exact hforb.2.2 ⟨by simpa [he2, he1] using neg_lt_neg (hpref 2 1 c),
      by simpa [he3, he2] using neg_lt_neg (hpref 3 2 b),
      by simpa [he0, he3] using neg_lt_neg (hpref 0 3 a)⟩
  · rintro ⟨a, b, c⟩; exact hforb.2.1 ⟨by simpa [he0, he1] using neg_lt_neg (hpref 0 1 c),
      by simpa [he3, he0] using neg_lt_neg (hpref 3 0 b),
      by simpa [he2, he3] using neg_lt_neg (hpref 2 3 a)⟩

private lemma isEuclideanProfile_planeL2_fin4_mp
    (R : Finset (StrictRanking (Fin 4))) (hR : IsEuclideanProfile PlaneL2 R) :
    IsIsoToSubprofile R profileP1 ∨ IsIsoToSubprofile R profileP2 ∨
      IsIsoToSubprofile R profileP3 := by
  rw [isEuclideanProfile_iff_exists_isCandidateRep] at hR
  obtain ⟨f, hf⟩ := hR
  by_cases hinj : Function.Injective f
  · obtain ⟨α, hne, hsum, hx, hy, hΔ⟩ := exists_radon_weights f
    let posSet : Finset (Fin 4) := Finset.univ.filter fun i ↦ 0 < α i
    let negSet : Finset (Fin 4) := Finset.univ.filter fun i ↦ α i < 0
    have hpos_ne : posSet.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hle : ∀ i : Fin 4, α i ≤ 0 := fun i ↦ by
        by_contra hlt
        have hmem : i ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_le.mp hlt⟩
        rw [hempty] at hmem; exact absurd hmem (Finset.notMem_empty i)
      have hzero : ∀ i ∈ (Finset.univ : Finset (Fin 4)), α i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonpos (fun i _ ↦ hle i)).mp hsum
      exact hne (funext fun i ↦ hzero i (Finset.mem_univ i))
    have hneg_ne : negSet.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hge : ∀ i : Fin 4, 0 ≤ α i := fun i ↦ by
        by_contra hlt
        have hmem : i ∈ negSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_le.mp hlt⟩
        rw [hempty] at hmem; exact absurd hmem (Finset.notMem_empty i)
      have hzero : ∀ i ∈ (Finset.univ : Finset (Fin 4)), α i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hge i)).mp hsum
      exact hne (funext fun i ↦ hzero i (Finset.mem_univ i))
    have hpos_ne_one : posSet.card ≠ 1 := by
      intro hcard1
      obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hcard1
      have hi₀_mem : i₀ ∈ posSet := hi₀_eq ▸ Finset.mem_singleton_self i₀
      have hi₀ : 0 < α i₀ := (Finset.mem_filter.mp hi₀_mem).2
      have hnonpos : ∀ j ≠ i₀, α j ≤ 0 := fun j hj ↦ by
        by_contra hgt
        have hmem : j ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_le.mp hgt⟩
        rw [hi₀_eq, Finset.mem_singleton] at hmem; exact hj hmem
      exact not_unique_pos_of_radon f hinj α hsum hx hy hΔ hi₀ hnonpos
    have hdisj : Disjoint posSet negSet :=
      Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ absurd (h1.trans h2) (lt_irrefl 0)
    have hsum_le : posSet.card + negSet.card ≤ 4 := by
      have hu := Finset.card_le_univ (posSet ∪ negSet)
      rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hu
      exact hu
    have hpos_ge1 : 1 ≤ posSet.card := Finset.Nonempty.card_pos hpos_ne
    have hneg_ge1 : 1 ≤ negSet.card := Finset.Nonempty.card_pos hneg_ne
    have hpos_ge2 : 2 ≤ posSet.card := by omega
    by_cases hneg1 : negSet.card = 1
    · obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hneg1
      have hb_mem : b ∈ negSet := hb_eq ▸ Finset.mem_singleton_self b
      have hb : α b < 0 := (Finset.mem_filter.mp hb_mem).2
      have hnonneg : ∀ j ≠ b, 0 ≤ α j := fun j hj ↦ by
        by_contra hlt
        have hmem : j ∈ negSet := Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_le.mp hlt⟩
        rw [hb_eq, Finset.mem_singleton] at hmem; exact hj hmem
      exact Or.inr (Or.inr (case_one_neg_iso_profileP3 hf hsum hx hy hΔ hb hnonneg))
    · have hpos2 : posSet.card = 2 := by omega
      have hneg2 : negSet.card = 2 := by omega
      obtain ⟨x, y, hxy, hpos_eq⟩ := Finset.card_eq_two.mp hpos2
      obtain ⟨u, v, huv, hneg_eq⟩ := Finset.card_eq_two.mp hneg2
      have hx_mem : x ∈ posSet := by rw [hpos_eq]; exact Finset.mem_insert_self x {y}
      have hy_mem : y ∈ posSet := by
        rw [hpos_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
      have hu_mem : u ∈ negSet := by rw [hneg_eq]; exact Finset.mem_insert_self u {v}
      have hv_mem : v ∈ negSet := by
        rw [hneg_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
      have hx_pos : 0 < α x := (Finset.mem_filter.mp hx_mem).2
      have hy_pos : 0 < α y := (Finset.mem_filter.mp hy_mem).2
      have hu_neg : α u < 0 := (Finset.mem_filter.mp hu_mem).2
      have hv_neg : α v < 0 := (Finset.mem_filter.mp hv_mem).2
      have hxu : x ≠ u := fun h ↦ absurd (h ▸ hx_pos) (not_lt.mpr hu_neg.le)
      have hxv : x ≠ v := fun h ↦ absurd (h ▸ hx_pos) (not_lt.mpr hv_neg.le)
      have hyu : y ≠ u := fun h ↦ absurd (h ▸ hy_pos) (not_lt.mpr hu_neg.le)
      have hyv : y ≠ v := fun h ↦ absurd (h ▸ hy_pos) (not_lt.mpr hv_neg.le)
      obtain ⟨m, _, hm_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4))
        (fun i ↦ |α i|) Finset.univ_nonempty
      have hm_ne : α m ≠ 0 := by
        intro h0
        have h1 : |α x| ≤ |α m| := hm_max x (Finset.mem_univ x)
        rw [h0, abs_zero, abs_of_pos hx_pos] at h1; linarith
      rcases lt_or_gt_of_ne hm_ne with hm_neg | hm_pos
      · have hm_mem : m ∈ negSet := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm_neg⟩
        rw [hneg_eq, Finset.mem_insert, Finset.mem_singleton] at hm_mem
        have hmax_x : α x ≤ -α m := by
          have := hm_max x (Finset.mem_univ x)
          rwa [abs_of_pos hx_pos, abs_of_neg hm_neg] at this
        have hmax_y : α y ≤ -α m := by
          have := hm_max y (Finset.mem_univ y)
          rwa [abs_of_pos hy_pos, abs_of_neg hm_neg] at this
        rcases hm_mem with rfl | rfl
        · exact Or.inl (case_two_two_neg_max_iso_profileP1 hf hsum hx hy hΔ
            hxu hxy hxv hyu.symm huv hyv hx_pos hy_pos hu_neg hv_neg hmax_x hmax_y)
        · exact Or.inl (case_two_two_neg_max_iso_profileP1 hf hsum hx hy hΔ
            hxv hxy hxu hyv.symm huv.symm hyu hx_pos hy_pos hv_neg hu_neg hmax_x hmax_y)
      · have hm_mem : m ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm_pos⟩
        rw [hpos_eq, Finset.mem_insert, Finset.mem_singleton] at hm_mem
        have hmax_u : -α u ≤ α m := by
          have := hm_max u (Finset.mem_univ u)
          rwa [abs_of_neg hu_neg, abs_of_pos hm_pos] at this
        have hmax_v : -α v ≤ α m := by
          have := hm_max v (Finset.mem_univ v)
          rwa [abs_of_neg hv_neg, abs_of_pos hm_pos] at this
        rcases hm_mem with rfl | rfl
        · exact Or.inr (Or.inl (case_two_two_pos_max_iso_profileP2 hf hsum hx hy hΔ
            hxu.symm huv hyu.symm hxv hxy hyv.symm hx_pos hy_pos hu_neg hv_neg hmax_u hmax_v))
        · exact Or.inr (Or.inl (case_two_two_pos_max_iso_profileP2 hf hsum hx hy hΔ
            hyu.symm huv hxu.symm hyv hxy.symm hxv.symm hy_pos hx_pos hu_neg hv_neg hmax_u
            hmax_v))
  · rw [Function.not_injective_iff] at hinj
    obtain ⟨i, j, heq, hne⟩ := hinj
    have hR_empty : R = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun r hr ↦ by
      obtain ⟨p, hp⟩ := hf r hr
      rcases r.prefers_trichotomous i j with hij | rfl | hji
      · have hlt := hp i j hij; rw [heq] at hlt; exact lt_irrefl _ hlt
      · exact hne rfl
      · have hlt := hp j i hji; rw [heq] at hlt; exact lt_irrefl _ hlt
    exact Or.inl ⟨Equiv.refl _, fun r hr ↦ absurd (hR_empty ▸ hr) (Finset.notMem_empty r)⟩

/-- A profile on `Fin 4` is $\ell_2$-Euclidean in `PlaneL2` iff it is isomorphic to a subprofile
of `profileP1`, `profileP2`, or `profileP3`. -/
theorem isEuclideanProfile_planeL2_fin4_iff (R : Finset (StrictRanking (Fin 4))) :
    IsEuclideanProfile PlaneL2 R ↔
      IsIsoToSubprofile R profileP1 ∨ IsIsoToSubprofile R profileP2 ∨
        IsIsoToSubprofile R profileP3 := by
  refine ⟨isEuclideanProfile_planeL2_fin4_mp R, ?_⟩
  rintro (h1 | h2 | h3)
  · exact IsEuclideanProfile.of_isIsoToSubprofile h1 isEuclideanProfile_planeL2_profileP1
  · exact IsEuclideanProfile.of_isIsoToSubprofile h2 isEuclideanProfile_planeL2_profileP2
  · exact IsEuclideanProfile.of_isIsoToSubprofile h3 isEuclideanProfile_planeL2_profileP3

private lemma areIsomorphicProfiles_map_congr {C₁ C₂ : Type*}
    (R : Finset (StrictRanking C₁)) (e : C₁ ≃ C₂) :
    AreIsomorphicProfiles R (R.map (StrictRanking.congr e).toEmbedding) := by
  refine ⟨e, fun r ↦ ?_⟩
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
  exact ⟨fun hr ↦ ⟨r, hr, rfl⟩, fun ⟨r', hr', heq⟩ ↦ (StrictRanking.congr e).injective heq ▸ hr'⟩

/-- A profile on any 4-element candidate set `C` is $\ell_2$-Euclidean in `PlaneL2` iff it is
isomorphic to a subprofile of `profileP1`, `profileP2`, or `profileP3`. -/
theorem isEuclideanProfile_planeL2_iff_isoToSubprofile {C : Type*} [Fintype C]
    (hC : Fintype.card C = 4) (R : Finset (StrictRanking C)) :
    IsEuclideanProfile PlaneL2 R ↔
      IsIsoToSubprofile R profileP1 ∨ IsIsoToSubprofile R profileP2 ∨
        IsIsoToSubprofile R profileP3 := by
  let e : C ≃ Fin 4 := Fintype.equivOfCardEq (by rw [hC, Fintype.card_fin])
  let R' : Finset (StrictRanking (Fin 4)) := R.map (StrictRanking.congr e).toEmbedding
  have hiso : AreIsomorphicProfiles R R' := areIsomorphicProfiles_map_congr R e
  rw [hiso.isEuclideanProfile_iff, isEuclideanProfile_planeL2_fin4_iff]
  have hiff : ∀ P : Finset (StrictRanking (Fin 4)),
      IsIsoToSubprofile R' P ↔ IsIsoToSubprofile R P := fun P ↦
    ⟨fun h ↦ hiso.isIsoToSubprofile.trans h, fun h ↦ hiso.symm.isIsoToSubprofile.trans h⟩
  simp only [hiff]

/-! ### Maximum Size of an $\ell_2$-Euclidean Profile on 4 Candidates -/

private lemma card_le_of_isIsoToSubprofile {C₁ C₂ : Type*}
    {R₁ : Finset (StrictRanking C₁)} {R₂ : Finset (StrictRanking C₂)}
    (h : IsIsoToSubprofile R₁ R₂) : R₁.card ≤ R₂.card := by
  rcases h with ⟨e, he⟩
  exact Finset.card_le_card_of_injOn (StrictRanking.congr e) (fun r hr ↦ he r hr)
    (fun _ _ _ _ heq ↦ (StrictRanking.congr e).injective heq)

/-- Any $\ell_2$-Euclidean profile on 4 candidates in `PlaneL2` has cardinality at most 18. -/
theorem card_le_eighteen_of_isEuclideanProfile_planeL2 {C : Type*} [Fintype C]
    (hC : Fintype.card C = 4) (R : Finset (StrictRanking C))
    (hR : IsEuclideanProfile PlaneL2 R) : R.card ≤ 18 := by
  rcases (isEuclideanProfile_planeL2_iff_isoToSubprofile hC R).mp hR with h1 | h2 | h3
  · exact (card_le_of_isIsoToSubprofile h1).trans card_profileP1.le
  · exact (card_le_of_isIsoToSubprofile h2).trans card_profileP2.le
  · exact (card_le_of_isIsoToSubprofile h3).trans card_profileP3.le

/-- The maximum cardinality of an $\ell_2$-Euclidean profile on 4 candidates in `PlaneL2` is 18.
-/
theorem isGreatest_card_isEuclideanProfile_planeL2_fin4 {C : Type*} [Fintype C]
    (hC : Fintype.card C = 4) :
    IsGreatest
      { n : ℕ | ∃ R : Finset (StrictRanking C), IsEuclideanProfile PlaneL2 R ∧ R.card = n } 18 := by
  refine ⟨?_, ?_⟩
  · let e : Fin 4 ≃ C := (Fintype.equivOfCardEq (by rw [hC, Fintype.card_fin])).symm
    let R : Finset (StrictRanking C) := profileP1.map (StrictRanking.congr e).toEmbedding
    have hiso : AreIsomorphicProfiles profileP1 R := areIsomorphicProfiles_map_congr profileP1 e
    refine ⟨R, hiso.isEuclideanProfile_iff.mp isEuclideanProfile_planeL2_profileP1, ?_⟩
    simp only [R, Finset.card_map, card_profileP1]
  · rintro n ⟨R, hR, rfl⟩
    exact card_le_eighteen_of_isEuclideanProfile_planeL2 hC R hR

end Papers.arxiv_2202_03185
