module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nan Li, Chuan-Shi Dong, Dong-Hui Du, Fu-Wen
   Shu, "Improved proof-by-contraction method and relative homologous entropy inequalities",
   arXiv:2204.03192 (v1), https://arxiv.org/abs/2204.03192, DOI:
   https://doi.org/10.1007/JHEP06(2022)153. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03192.TopologyConnectivity

/-!
# Concrete Relative Homologous Entropy Inequalities (Section 5)

Formalizes the four concrete relative homologous entropy (RHE) examples of `RHE_revised.tex`
(`arXiv:2204.03192v1`) Section 5:

* §5.1 Strong Subadditivity (SSA, Table 1, `RHE_revised.tex:1147-1174`): `rhe_ssa`.
* §5.2 Monogamy of Mutual Information (MMI, Table 2, `RHE_revised.tex:1178-1222`):
  explicit step-by-step narrowing derivation on `[100, 010, 001, 111]`
  (`mmi_narrowing_steps`) and `rhe_mmi`.
* §5.3 Inequality of Four Regions (Tables 3–4, `RHE_revised.tex:1224-1288`):
  18 admissible bitstrings (`fourRegion_admissibleBitstrings_card`), contraction on `B`, and
  `rhe_fourRegion` via a full `{0, 1}^5` contraction extension without `IsUniqueMinCut`.
* §5.4 Inequality of Five Regions (Tables 5–6, `RHE_revised.tex:1296-1352`):
  all 32 admissible bitstrings, Table 6 contraction map, and `rhe_fiveRegion`.

-/

public section

open MeasureTheory Set

namespace Papers.arxiv_2204_03192

private lemma weightedHammingDist_one_le_iff {L R : ℕ} (y y' : Bitstring R) (x x' : Bitstring L) :
    weightedHammingDist (fun _ ↦ 1) y y' ≤ weightedHammingDist (fun _ ↦ 1) x x' ↔
      hammingDist y y' ≤ hammingDist x x' := by
  rw [weightedHammingDist_one_eq_hammingDist, weightedHammingDist_one_eq_hammingDist, Nat.cast_le]

private lemma mem_admissible_iff_disjoint {n L : ℕ} (I : Fin L → Finset (Fin n))
    (x : Bitstring L) :
    x ∈ admissibleBitstrings I ↔
      ∀ p : Fin L × Fin L,
        ¬Disjoint (if x p.1 then I p.1 else Finset.univ \ I p.1)
          (if x p.2 then I p.2 else Finset.univ \ I p.2) := by
  simp only [mem_admissibleBitstrings, exclusionMap_eq_true_iff, regionSigned_def]

private lemma forall_bit5_iff (P : Bitstring 5 → Prop) :
    (∀ x : Bitstring 5, P x) ↔ ∀ b0 b1 b2 b3 b4 : Bool, P ![b0, b1, b2, b3, b4] :=
  ⟨fun h _ _ _ _ _ ↦ h _, fun h x ↦ by
    have hx : x = ![x 0, x 1, x 2, x 3, x 4] := by ext i; fin_cases i <;> rfl
    rw [hx]; exact h _ _ _ _ _⟩

/-! ### Section 5.1: Strong Subadditivity (SSA) -/

section SSA

/-- Left boundary regions for SSA (`I_1 = AC = {0, 2}`, `I_2 = BC = {1, 2}`). -/
@[nolint defsWithUnderscore]
def ssaI : Fin 2 → Finset (Fin 4) := ![{0, 2}, {1, 2}]
lemma ssaI_def : ssaI = ![{0, 2}, {1, 2}] := by rfl

/-- Right boundary regions for SSA (`J_1 = C = {2}`, `J_2 = ABC = {0, 1, 2}`). -/
@[nolint defsWithUnderscore]
def ssaJ : Fin 2 → Finset (Fin 4) := ![{2}, {0, 1, 2}]
lemma ssaJ_def : ssaJ = ![{2}, {0, 1, 2}] := by rfl

/-- Contraction map for SSA (Table 1, `RHE_revised.tex:1158-1170`):
`(x_0, x_1) ↦ (x_0 ∧ x_1, x_0 ∨ x_1)`. -/
@[nolint defsWithUnderscore]
def ssaMap (x : Bitstring 2) : Bitstring 2 := ![x 0 && x 1, x 0 || x 1]
lemma ssaMap_def (x : Bitstring 2) : ssaMap x = ![x 0 && x 1, x 0 || x 1] := by rfl

/-- All 4 bitstrings of length 2 are admissible for `ssaI`. -/
theorem ssa_admissibleBitstrings : admissibleBitstrings ssaI = Finset.univ := by
  ext x; simp only [mem_admissible_iff_disjoint, Finset.mem_univ, iff_true]; revert x; decide

/-- Table 1 (`RHE_revised.tex:1158-1170`) boundary constraints for `ssaMap`. -/
theorem ssaMap_boundary (i : Fin 4) (r : Fin 2) :
    ssaMap (charBitstring ssaI i) r = decide (i ∈ ssaJ r) := by
  rw [charBitstring_def]; revert i r; decide

/-- `ssaMap` contracts unweighted Hamming distance on all pairs in `{0, 1}^2`. -/
theorem ssaMap_contraction (x x' : Bitstring 2) :
    weightedHammingDist (fun _ ↦ 1) (ssaMap x) (ssaMap x') ≤
      weightedHammingDist (fun _ ↦ 1) x x' := by
  rw [weightedHammingDist_one_le_iff]; revert x x'; decide

/-- Section 5.1 SSA of RHE: `\tilde{S}_C + \tilde{S}_{ABC} ≤ \tilde{S}_{AC} + \tilde{S}_{BC}`. -/
theorem rhe_ssa {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] {M' : Set M}
    (hM' : IsOpen M') {W : Fin 4 → Set M} (hW : ∀ i, IsOpen (W i)) {σ : Fin 2 → Set M}
    (hCut : ∀ l, IsRelHomCut M' W (ssaI l) (σ l)) {d : ℝ}
    (hmin : ∀ l, relHomEEntropy M' W d (ssaI l) = eArea d (interiorFrontier M' (σ l)))
    (hreg : ∀ l, IsRegularIn M' (σ l)) (hfin : ∀ l, eArea d (interiorFrontier M' (σ l)) ≠ ⊤)
    (hnull : ∀ i j : Fin 2, i ≠ j →
      eArea d (interiorFrontier M' (σ i) ∩ interiorFrontier M' (σ j)) = 0) :
    relHomEntropy M' W d {2} + relHomEntropy M' W d {0, 1, 2} ≤
      relHomEntropy M' W d {0, 2} + relHomEntropy M' W d {1, 2} := by
  have h := contraction_inequality hM' hW hCut hmin hreg hfin hnull (α := fun _ ↦ 1)
    (β := fun _ ↦ 1) (fun _ ↦ zero_le_one) ssaMap_boundary (fun x x' _ ↦ ssaMap_contraction x x')
  simpa [Fin.sum_univ_two, ssaI_def, ssaJ_def] using h

end SSA

/-! ### Section 5.2: Monogamy of Mutual Information (MMI) -/

section MMI

/-- Left boundary regions for MMI (`I_1 = AB, I_2 = AC, I_3 = BC`). -/
@[nolint defsWithUnderscore]
def mmiI : Fin 3 → Finset (Fin 4) := ![{0, 1}, {0, 2}, {1, 2}]
lemma mmiI_def : mmiI = ![{0, 1}, {0, 2}, {1, 2}] := by rfl

/-- Right boundary regions for MMI (`J_1 = A, J_2 = B, J_3 = C, J_4 = ABC`). -/
@[nolint defsWithUnderscore]
def mmiJ : Fin 4 → Finset (Fin 4) := ![{0}, {1}, {2}, {0, 1, 2}]
lemma mmiJ_def : mmiJ = ![{0}, {1}, {2}, {0, 1, 2}] := by rfl

/-- Contraction map for MMI (`RHE_revised.tex:1198-1220`, Table 2 + `0001`). -/
@[nolint defsWithUnderscore]
def mmiMap (x : Bitstring 3) : Bitstring 4 :=
  ![x 0 && x 1 && !x 2, x 0 && !x 1 && x 2, !x 0 && x 1 && x 2, x 0 || x 1 || x 2]
lemma mmiMap_def (x : Bitstring 3) : mmiMap x =
    ![x 0 && x 1 && !x 2, x 0 && !x 1 && x 2, !x 0 && x 1 && x 2, x 0 || x 1 || x 2] := by rfl

/-- All 8 bitstrings of length 3 are admissible for `mmiI`. -/
theorem mmi_admissibleBitstrings : admissibleBitstrings mmiI = Finset.univ := by
  ext x; simp only [mem_admissible_iff_disjoint, Finset.mem_univ, iff_true]; revert x; decide

/-- The Section 5.2 narrowing order `[100, 010, 001, 111]` on uncertain bitstrings. -/
@[nolint defsWithUnderscore]
def mmiOrder : List (Bitstring 3) :=
  [![true, false, false], ![false, true, false], ![false, false, true], ![true, true, true]]
lemma mmiOrder_def : mmiOrder =
    [![true, false, false], ![false, true, false], ![false, false, true], ![true, true, true]] :=
  by rfl

private lemma narrowAt_one_eq_of_eq {L R : ℕ} {B' : Finset (Bitstring L)}
    {cand cand0 : Bitstring L → Finset (Bitstring R)} {x : Bitstring L}
    (hx : cand x = cand0 x) (hB' : ∀ x' ∈ B', cand x' = cand0 x') :
    narrowAt (fun _ ↦ 1) (fun _ ↦ 1) B' cand x =
      (cand0 x).filter
        (fun y ↦ ∀ x' ∈ B', ∃ y' ∈ cand0 x', hammingDist y y' ≤ hammingDist x x') := by
  ext y
  rw [mem_narrowAt, Finset.mem_filter, hx]
  refine and_congr_right fun _ ↦ forall₂_congr fun x' hx' ↦ ?_
  simp only [hB' x' hx', weightedHammingDist_one_eq_hammingDist, Nat.cast_le]

private def mmiX1 : Bitstring 3 := ![true, false, false]
private def mmiX2 : Bitstring 3 := ![false, true, false]
private def mmiX3 : Bitstring 3 := ![false, false, true]
private def mmiX4 : Bitstring 3 := ![true, true, true]
private def mmiF0 : Bitstring 4 := ![false, false, false, true]

private def mmiB0 : Finset (Bitstring 3) :=
  {![true, true, false], ![true, false, true], ![false, true, true], ![false, false, false]}

private lemma initialBitstrings_mmi_eq : initialBitstrings mmiI = mmiB0 := by
  ext x; rw [mem_initialBitstrings]
  simp only [charBitstring_def, mmiB0, Finset.mem_insert, Finset.mem_singleton]
  revert x; decide

private def mmiCandPred (k : ℕ) (x : Bitstring 3) (y : Bitstring 4) : Bool :=
  match x 0, x 1, x 2 with
  | true, true, false => decide (y = ![true, false, false, true])
  | true, false, true => decide (y = ![false, true, false, true])
  | false, true, true => decide (y = ![false, false, true, true])
  | false, false, false => decide (y = ![false, false, false, false])
  | true, false, false => if 1 ≤ k then decide (y = mmiF0) else true
  | false, true, false => if 2 ≤ k then decide (y = mmiF0) else true
  | false, false, true => if 3 ≤ k then decide (y = mmiF0) else true
  | true, true, true => if 4 ≤ k then decide (y = mmiF0) else true

private def mmiCandAt (k : ℕ) (x : Bitstring 3) : Finset (Bitstring 4) :=
  Finset.univ.filter (fun y ↦ mmiCandPred k x y = true)

private lemma mmiCandAt_zero (x : Bitstring 3) :
    initialCandidateMap mmiI mmiJ x = mmiCandAt 0 x := by
  ext y
  simp only [mem_initialCandidateMap, charBitstring_def, mmiCandAt, Finset.mem_filter,
    Finset.mem_univ, true_and]
  revert x y; decide

private lemma update_mmiCandAt_step (k : ℕ) (z : Bitstring 3)
    (hk : (k = 0 ∧ z = mmiX1) ∨ (k = 1 ∧ z = mmiX2) ∨
      (k = 2 ∧ z = mmiX3) ∨ (k = 3 ∧ z = mmiX4)) :
    Function.update (mmiCandAt k) z {mmiF0} = mmiCandAt (k + 1) := by
  funext x; ext y
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (rw [Function.update_apply]; split_ifs with hx
     · subst hx
       simp only [Finset.mem_singleton, mmiCandAt, Finset.mem_filter, Finset.mem_univ, true_and]
       revert y; decide
     · simp only [mmiCandAt, Finset.mem_filter, Finset.mem_univ, true_and]
       revert hx y; revert x; decide)

private lemma narrowAt_mmi_step1 :
    narrowAt (fun _ ↦ 1) (fun _ ↦ 1) mmiB0 (mmiCandAt 0) mmiX1 = {mmiF0} := by
  rw [narrowAt_one_eq_of_eq rfl (fun _ _ ↦ rfl)]
  ext y
  simp only [Finset.mem_filter, Finset.mem_singleton, mmiCandAt, Finset.mem_univ, true_and]
  revert y; decide

private lemma narrowAt_mmi_step2 :
    narrowAt (fun _ ↦ 1) (fun _ ↦ 1) (insert mmiX1 mmiB0) (mmiCandAt 1) mmiX2 = {mmiF0} := by
  rw [narrowAt_one_eq_of_eq rfl (fun _ _ ↦ rfl)]
  ext y
  simp only [Finset.mem_filter, Finset.mem_singleton, mmiCandAt, Finset.mem_univ, true_and]
  revert y; decide

private lemma narrowAt_mmi_step3 :
    narrowAt (fun _ ↦ 1) (fun _ ↦ 1) (insert mmiX2 (insert mmiX1 mmiB0)) (mmiCandAt 2) mmiX3 =
      {mmiF0} := by
  rw [narrowAt_one_eq_of_eq rfl (fun _ _ ↦ rfl)]
  ext y
  simp only [Finset.mem_filter, Finset.mem_singleton, mmiCandAt, Finset.mem_univ, true_and]
  revert y; decide

private lemma narrowAt_mmi_step4 :
    narrowAt (fun _ ↦ 1) (fun _ ↦ 1) (insert mmiX3 (insert mmiX2 (insert mmiX1 mmiB0)))
      (mmiCandAt 3) mmiX4 = {mmiF0} := by
  rw [narrowAt_one_eq_of_eq rfl (fun _ _ ↦ rfl)]
  ext y
  simp only [Finset.mem_filter, Finset.mem_singleton, mmiCandAt, Finset.mem_univ, true_and]
  revert y; decide

private lemma greedyNarrowState_snoc {n L R : ℕ} (I : Fin L → Finset (Fin n))
    (J : Fin R → Finset (Fin n)) (α : Fin L → ℝ) (β : Fin R → ℝ)
    (xs : List (Bitstring L)) (y : Bitstring L) :
    greedyNarrowState I J α β (xs ++ [y]) =
      let st := greedyNarrowState I J α β xs
      if y ∈ admissibleBitstrings I ∧ y ∉ st.1 then
        (insert y st.1, Function.update st.2 y (narrowAt α β st.1 st.2 y)) else st := by
  simp only [greedyNarrowState_def, List.foldl_append, List.foldl_cons, List.foldl_nil]

private lemma greedyNarrowState_mmi_steps :
    greedyNarrowState mmiI mmiJ (fun _ ↦ 1) (fun _ ↦ 1) [mmiX1] =
      (insert mmiX1 mmiB0, mmiCandAt 1) ∧
    greedyNarrowState mmiI mmiJ (fun _ ↦ 1) (fun _ ↦ 1) [mmiX1, mmiX2] =
      (insert mmiX2 (insert mmiX1 mmiB0), mmiCandAt 2) ∧
    greedyNarrowState mmiI mmiJ (fun _ ↦ 1) (fun _ ↦ 1) [mmiX1, mmiX2, mmiX3] =
      (insert mmiX3 (insert mmiX2 (insert mmiX1 mmiB0)), mmiCandAt 3) ∧
    greedyNarrowState mmiI mmiJ (fun _ ↦ 1) (fun _ ↦ 1) [mmiX1, mmiX2, mmiX3, mmiX4] =
      (insert mmiX4 (insert mmiX3 (insert mmiX2 (insert mmiX1 mmiB0))), mmiCandAt 4) := by
  have hm1 : mmiX1 ∈ admissibleBitstrings mmiI ∧ mmiX1 ∉ mmiB0 := by
    simp only [mem_admissible_iff_disjoint]; decide
  have hm2 : mmiX2 ∈ admissibleBitstrings mmiI ∧ mmiX2 ∉ insert mmiX1 mmiB0 := by
    simp only [mem_admissible_iff_disjoint]; decide
  have hm3 : mmiX3 ∈ admissibleBitstrings mmiI ∧
      mmiX3 ∉ insert mmiX2 (insert mmiX1 mmiB0) := by
    simp only [mem_admissible_iff_disjoint]; decide
  have hm4 : mmiX4 ∈ admissibleBitstrings mmiI ∧
      mmiX4 ∉ insert mmiX3 (insert mmiX2 (insert mmiX1 mmiB0)) := by
    simp only [mem_admissible_iff_disjoint]; decide
  have h0 : greedyNarrowState mmiI mmiJ (fun _ ↦ 1) (fun _ ↦ 1) [] = (mmiB0, mmiCandAt 0) := by
    simp only [greedyNarrowState_def, List.foldl_nil, initialBitstrings_mmi_eq,
      funext mmiCandAt_zero]
  have h1 : greedyNarrowState mmiI mmiJ (fun _ ↦ 1) (fun _ ↦ 1) [mmiX1] =
      (insert mmiX1 mmiB0, mmiCandAt 1) := by
    change greedyNarrowState mmiI mmiJ (fun _ ↦ 1) (fun _ ↦ 1) ([] ++ [mmiX1]) = _
    rw [greedyNarrowState_snoc, h0, ite_eq_left_of_eq_true _ _ (eq_true hm1),
      narrowAt_mmi_step1, update_mmiCandAt_step 0 mmiX1 (Or.inl ⟨rfl, rfl⟩)]
  have h2 : greedyNarrowState mmiI mmiJ (fun _ ↦ 1) (fun _ ↦ 1) [mmiX1, mmiX2] =
      (insert mmiX2 (insert mmiX1 mmiB0), mmiCandAt 2) := by
    change greedyNarrowState mmiI mmiJ (fun _ ↦ 1) (fun _ ↦ 1) ([mmiX1] ++ [mmiX2]) = _
    rw [greedyNarrowState_snoc, h1, ite_eq_left_of_eq_true _ _ (eq_true hm2),
      narrowAt_mmi_step2, update_mmiCandAt_step 1 mmiX2 (Or.inr (Or.inl ⟨rfl, rfl⟩))]
  have h3 : greedyNarrowState mmiI mmiJ (fun _ ↦ 1) (fun _ ↦ 1) [mmiX1, mmiX2, mmiX3] =
      (insert mmiX3 (insert mmiX2 (insert mmiX1 mmiB0)), mmiCandAt 3) := by
    change greedyNarrowState mmiI mmiJ (fun _ ↦ 1) (fun _ ↦ 1)
      ([mmiX1, mmiX2] ++ [mmiX3]) = _
    rw [greedyNarrowState_snoc, h2, ite_eq_left_of_eq_true _ _ (eq_true hm3),
      narrowAt_mmi_step3, update_mmiCandAt_step 2 mmiX3 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))]
  have h4 : greedyNarrowState mmiI mmiJ (fun _ ↦ 1) (fun _ ↦ 1) [mmiX1, mmiX2, mmiX3, mmiX4] =
      (insert mmiX4 (insert mmiX3 (insert mmiX2 (insert mmiX1 mmiB0))), mmiCandAt 4) := by
    change greedyNarrowState mmiI mmiJ (fun _ ↦ 1) (fun _ ↦ 1)
      ([mmiX1, mmiX2, mmiX3] ++ [mmiX4]) = _
    rw [greedyNarrowState_snoc, h3, ite_eq_left_of_eq_true _ _ (eq_true hm4),
      narrowAt_mmi_step4, update_mmiCandAt_step 3 mmiX4 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))]
  exact ⟨h1, h2, h3, h4⟩

/-- Explicit step-by-step verification of Section 5.2 (`RHE_revised.tex:1208-1220`):
running `greedyNarrowPass` along `mmiOrder = [100, 010, 001, 111]` uniquely determines
`{![false, false, false, true]}` on all four uncertain bitstrings and matches `{mmiMap x}`
everywhere on `admissibleBitstrings mmiI`. -/
theorem mmi_narrowing_steps :
    (∀ x ∈ mmiOrder,
      greedyNarrowPass mmiI mmiJ (fun _ ↦ 1) (fun _ ↦ 1) mmiOrder x =
        {![false, false, false, true]}) ∧
    (∀ x ∈ admissibleBitstrings mmiI,
      greedyNarrowPass mmiI mmiJ (fun _ ↦ 1) (fun _ ↦ 1) mmiOrder x = {mmiMap x}) := by
  have h4 := congrArg Prod.snd greedyNarrowState_mmi_steps.2.2.2
  have hpass : greedyNarrowPass mmiI mmiJ (fun _ ↦ 1) (fun _ ↦ 1) mmiOrder = mmiCandAt 4 := by
    rw [greedyNarrowPass_def, mmiOrder_def]; exact h4
  rw [hpass]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · ext y; simp only [mmiCandAt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    revert hx y; revert x; decide
  · clear hx
    ext y; simp only [mmiCandAt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    revert y; revert x; decide

/-- Table 2 (`RHE_revised.tex:1192-1204`) boundary constraints for `mmiMap`. -/
theorem mmiMap_boundary (i : Fin 4) (r : Fin 4) :
    mmiMap (charBitstring mmiI i) r = decide (i ∈ mmiJ r) := by
  rw [charBitstring_def]; revert i r; decide

/-- `mmiMap` contracts unweighted Hamming distance on all pairs in `{0, 1}^3`. -/
theorem mmiMap_contraction (x x' : Bitstring 3) :
    weightedHammingDist (fun _ ↦ 1) (mmiMap x) (mmiMap x') ≤
      weightedHammingDist (fun _ ↦ 1) x x' := by
  rw [weightedHammingDist_one_le_iff]; revert x x'; decide

/-- Section 5.2 MMI of RHE:
`\tilde{S}_A + \tilde{S}_B + \tilde{S}_C + \tilde{S}_{ABC}` is bounded by
`\tilde{S}_{AB} + \tilde{S}_{AC} + \tilde{S}_{BC}`. -/
theorem rhe_mmi {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] {M' : Set M}
    (hM' : IsOpen M') {W : Fin 4 → Set M} (hW : ∀ i, IsOpen (W i)) {σ : Fin 3 → Set M}
    (hCut : ∀ l, IsRelHomCut M' W (mmiI l) (σ l)) {d : ℝ}
    (hmin : ∀ l, relHomEEntropy M' W d (mmiI l) = eArea d (interiorFrontier M' (σ l)))
    (hreg : ∀ l, IsRegularIn M' (σ l)) (hfin : ∀ l, eArea d (interiorFrontier M' (σ l)) ≠ ⊤)
    (hnull : ∀ i j : Fin 3, i ≠ j →
      eArea d (interiorFrontier M' (σ i) ∩ interiorFrontier M' (σ j)) = 0) :
    relHomEntropy M' W d {0} + relHomEntropy M' W d {1} +
        relHomEntropy M' W d {2} + relHomEntropy M' W d {0, 1, 2} ≤
      relHomEntropy M' W d {0, 1} + relHomEntropy M' W d {0, 2} +
        relHomEntropy M' W d {1, 2} := by
  have h := contraction_inequality hM' hW hCut hmin hreg hfin hnull (α := fun _ ↦ 1)
    (β := fun _ ↦ 1) (fun _ ↦ zero_le_one) mmiMap_boundary (fun x x' _ ↦ mmiMap_contraction x x')
  simpa [Fin.sum_univ_three, Fin.sum_univ_four, mmiI_def, mmiJ_def, add_assoc] using h

end MMI

/-! ### Section 5.3: Inequality of Four Regions -/

section FourRegions

/-- Left boundary regions for the 4-region inequality
(`AB, AC, AD, BC, BD`). -/
@[nolint defsWithUnderscore]
def fourRegionI : Fin 5 → Finset (Fin 5) := ![{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}]
lemma fourRegionI_def : fourRegionI = ![{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}] := by rfl

/-- Right boundary regions for the 4-region inequality (`A, B, CD, ABC, ABD`). -/
@[nolint defsWithUnderscore]
def fourRegionJ : Fin 5 → Finset (Fin 5) := ![{0}, {1}, {2, 3}, {0, 1, 2}, {0, 1, 3}]
lemma fourRegionJ_def : fourRegionJ = ![{0}, {1}, {2, 3}, {0, 1, 2}, {0, 1, 3}] := by rfl

/-- The 18 admissible bitstrings of Table 4 (`RHE_revised.tex:1266-1284`). -/
@[nolint defsWithUnderscore]
def fourRegionAdmissible : Finset (Bitstring 5) :=
  { ![true, true, true, false, false], ![true, true, false, true, false],
    ![true, true, false, false, false], ![true, false, true, false, true],
    ![true, false, true, false, false], ![true, false, false, true, true],
    ![true, false, false, true, false], ![true, false, false, false, true],
    ![true, false, false, false, false], ![false, true, true, false, false],
    ![false, true, false, true, false], ![false, true, false, false, false],
    ![false, false, true, false, true], ![false, false, true, false, false],
    ![false, false, false, true, true], ![false, false, false, true, false],
    ![false, false, false, false, true], ![false, false, false, false, false] }

/-- Contraction map for the 4-region inequality (Tables 3 and 4, `RHE_revised.tex:1247-1284`),
sending the 18 admissible bitstrings to Table 4 entries and off-`B` bitstrings to `00000`. -/
@[nolint defsWithUnderscore]
def fourRegionMap (x : Bitstring 5) : Bitstring 5 :=
  match x 0, x 1, x 2, x 3, x 4 with
  | true, true, true, false, false => ![true, false, false, true, true]
  | true, true, false, true, false => ![false, false, false, true, false]
  | true, true, false, false, false => ![true, false, false, true, false]
  | true, false, true, false, true => ![false, false, true, true, true]
  | true, false, true, false, false => ![false, false, false, true, true]
  | true, false, false, true, true => ![false, true, false, true, true]
  | true, false, false, true, false => ![false, true, false, true, false]
  | true, false, false, false, true => ![false, false, false, true, true]
  | true, false, false, false, false => ![false, false, false, true, false]
  | false, true, true, false, false => ![false, false, false, true, true]
  | false, true, false, true, false => ![false, false, true, true, false]
  | false, true, false, false, false => ![false, false, false, true, false]
  | false, false, true, false, true => ![false, false, true, false, true]
  | false, false, true, false, false => ![false, false, false, false, true]
  | false, false, false, true, true => ![false, false, false, true, true]
  | false, false, false, true, false => ![false, false, false, true, false]
  | false, false, false, false, true => ![false, false, false, false, true]
  | false, false, false, false, false => ![false, false, false, false, false]
  | _, _, _, _, _ => ![false, false, false, false, false]

private def fourRegionMapFull (x : Bitstring 5) : Bitstring 5 :=
  match x 0, x 1, x 2, x 3, x 4 with
  | false, false, true, true, false => ![false, false, false, false, false]
  | false, false, true, true, true => ![false, false, false, false, true]
  | false, true, false, false, true => ![false, false, false, false, false]
  | false, true, false, true, true => ![false, false, false, true, false]
  | false, true, true, false, true => ![false, false, false, false, true]
  | false, true, true, true, false => ![false, false, false, true, false]
  | false, true, true, true, true => ![false, false, false, false, false]
  | true, false, true, true, false => ![false, false, false, true, false]
  | true, false, true, true, true => ![false, false, false, true, true]
  | true, true, false, false, true => ![false, false, false, true, false]
  | true, true, false, true, true => ![false, false, false, true, true]
  | true, true, true, false, true => ![false, false, false, true, true]
  | true, true, true, true, false => ![false, false, false, true, true]
  | true, true, true, true, true => ![false, false, false, false, true]
  | _, _, _, _, _ => fourRegionMap x

private def fourRegionInB (x : Bitstring 5) : Bool :=
  match x 0, x 1, x 2, x 3, x 4 with
  | true, true, true, false, false => true
  | true, true, false, true, false => true
  | true, true, false, false, false => true
  | true, false, true, false, true => true
  | true, false, true, false, false => true
  | true, false, false, true, true => true
  | true, false, false, true, false => true
  | true, false, false, false, true => true
  | true, false, false, false, false => true
  | false, true, true, false, false => true
  | false, true, false, true, false => true
  | false, true, false, false, false => true
  | false, false, true, false, true => true
  | false, false, true, false, false => true
  | false, false, false, true, true => true
  | false, false, false, true, false => true
  | false, false, false, false, true => true
  | false, false, false, false, false => true
  | _, _, _, _, _ => false

private lemma fourRegion_mem_iff_inB (x : Bitstring 5) :
    x ∈ admissibleBitstrings fourRegionI ↔ fourRegionInB x = true := by
  rw [mem_admissible_iff_disjoint]; revert x; rw [forall_bit5_iff]
  intro b0 b1 b2; cases b0 <;> cases b1 <;> cases b2 <;> decide

/-- Exact identification of `admissibleBitstrings fourRegionI` with the 18 entries of Table 4. -/
theorem fourRegion_admissibleBitstrings_eq :
    admissibleBitstrings fourRegionI = fourRegionAdmissible := by
  ext x; rw [fourRegion_mem_iff_inB]
  simp only [fourRegionAdmissible, Finset.mem_insert, Finset.mem_singleton]
  revert x; rw [forall_bit5_iff]
  intro b0 b1 b2; cases b0 <;> cases b1 <;> cases b2 <;> decide

/-- Cardinality of `admissibleBitstrings fourRegionI` is `18`. -/
theorem fourRegion_admissibleBitstrings_card :
    (admissibleBitstrings fourRegionI).card = 18 := by
  rw [fourRegion_admissibleBitstrings_eq]; decide

/-- Membership characterization matching Table 4 (`RHE_revised.tex:1266-1284`). -/
theorem fourRegion_mem_admissibleBitstrings (x : Bitstring 5) :
    x ∈ admissibleBitstrings fourRegionI ↔ x ∈ fourRegionAdmissible := by
  rw [fourRegion_admissibleBitstrings_eq]

/-- Table 3 (`RHE_revised.tex:1247-1260`) boundary constraints for `fourRegionMap`. -/
theorem fourRegionMap_boundary (i : Fin 5) (r : Fin 5) :
    fourRegionMap (charBitstring fourRegionI i) r = decide (i ∈ fourRegionJ r) := by
  rw [charBitstring_def]; revert i r; decide

private lemma fourRegionMapFull_boundary (i : Fin 5) (r : Fin 5) :
    fourRegionMapFull (charBitstring fourRegionI i) r = decide (i ∈ fourRegionJ r) := by
  rw [charBitstring_def]; revert i r; decide

/-- `fourRegionMap` contracts unweighted Hamming distance on all pairs in `B × B`. -/
theorem fourRegionMap_contraction_on_admissible {x x' : Bitstring 5}
    (hx : x ∈ admissibleBitstrings fourRegionI) (hx' : x' ∈ admissibleBitstrings fourRegionI) :
    weightedHammingDist (fun _ ↦ 1) (fourRegionMap x) (fourRegionMap x') ≤
      weightedHammingDist (fun _ ↦ 1) x x' := by
  rw [fourRegion_mem_iff_inB] at hx hx'; rw [weightedHammingDist_one_le_iff]
  revert hx' hx; revert x' x; rw [forall_bit5_iff]
  intro b0 b1 b2; cases b0 <;> cases b1 <;> cases b2 <;> decide

/-- Corollary on directly connected pairs for `fourRegionMap`. -/
theorem fourRegionMap_contraction_on_directlyConnected {x x' : Bitstring 5}
    (hdc : IsDirectlyConnected fourRegionI x x') :
    weightedHammingDist (fun _ ↦ 1) (fourRegionMap x) (fourRegionMap x') ≤
      weightedHammingDist (fun _ ↦ 1) x x' := by
  rw [isDirectlyConnected_iff] at hdc
  exact fourRegionMap_contraction_on_admissible hdc.1 hdc.2.1

private lemma fourRegionMapFull_contraction (x x' : Bitstring 5) :
    weightedHammingDist (fun _ ↦ 1) (fourRegionMapFull x) (fourRegionMapFull x') ≤
      weightedHammingDist (fun _ ↦ 1) x x' := by
  rw [weightedHammingDist_one_le_iff]; revert x' x; rw [forall_bit5_iff]
  intro b0 b1 b2; cases b0 <;> cases b1 <;> cases b2 <;> decide

/-- Section 5.3 inequality of four regions (`RHE_revised.tex:1235-1236`) via
`contraction_inequality` and the full `{0, 1}^5` extension `fourRegionMapFull`. -/
theorem rhe_fourRegion {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] {M' : Set M}
    (hM' : IsOpen M') {W : Fin 5 → Set M} (hW : ∀ i, IsOpen (W i)) {σ : Fin 5 → Set M}
    (hCut : ∀ l, IsRelHomCut M' W (fourRegionI l) (σ l)) {d : ℝ}
    (hmin : ∀ l, relHomEEntropy M' W d (fourRegionI l) = eArea d (interiorFrontier M' (σ l)))
    (hreg : ∀ l, IsRegularIn M' (σ l)) (hfin : ∀ l, eArea d (interiorFrontier M' (σ l)) ≠ ⊤)
    (hnull : ∀ i j : Fin 5, i ≠ j →
      eArea d (interiorFrontier M' (σ i) ∩ interiorFrontier M' (σ j)) = 0) :
    relHomEntropy M' W d {0} + relHomEntropy M' W d {1} +
        relHomEntropy M' W d {2, 3} + relHomEntropy M' W d {0, 1, 2} +
        relHomEntropy M' W d {0, 1, 3} ≤
      ∑ l : Fin 5, relHomEntropy M' W d (fourRegionI l) := by
  have h := contraction_inequality hM' hW hCut hmin hreg hfin hnull (α := fun _ ↦ 1)
    (β := fun _ ↦ 1) (fun _ ↦ zero_le_one) fourRegionMapFull_boundary
    (fun x x' _ ↦ fourRegionMapFull_contraction x x')
  simpa [Fin.sum_univ_five, fourRegionJ_def, add_assoc] using h

end FourRegions

/-! ### Section 5.4: Inequality of Five Regions -/

section FiveRegions

/-- Left boundary regions for the 5-region inequality (`ABC, ABD, ACE, BDE, CDE`). -/
@[nolint defsWithUnderscore]
def fiveRegionI : Fin 5 → Finset (Fin 6) :=
  ![{0, 1, 2}, {0, 1, 3}, {0, 2, 4}, {1, 3, 4}, {2, 3, 4}]
lemma fiveRegionI_def : fiveRegionI =
    ![{0, 1, 2}, {0, 1, 3}, {0, 2, 4}, {1, 3, 4}, {2, 3, 4}] := by rfl

/-- Right boundary regions for the 5-region inequality (`AB, AC, BD, CE, DE, ABCDE`). -/
@[nolint defsWithUnderscore]
def fiveRegionJ : Fin 6 → Finset (Fin 6) :=
  ![{0, 1}, {0, 2}, {1, 3}, {2, 4}, {3, 4}, {0, 1, 2, 3, 4}]
lemma fiveRegionJ_def : fiveRegionJ =
    ![{0, 1}, {0, 2}, {1, 3}, {2, 4}, {3, 4}, {0, 1, 2, 3, 4}] := by rfl

/-- Contraction map for the 5-region inequality (Tables 5 and 6, `RHE_revised.tex:1311-1349`). -/
@[nolint defsWithUnderscore]
def fiveRegionMap (x : Bitstring 5) : Bitstring 6 :=
  match x 0, x 1, x 2, x 3, x 4 with
  | true, true, true, true, true => ![false, false, false, false, false, true]
  | true, true, true, true, false => ![true, false, false, false, false, true]
  | true, true, true, false, true => ![false, true, false, false, false, true]
  | true, true, true, false, false => ![true, true, false, false, false, true]
  | true, true, false, true, true => ![false, false, true, false, false, true]
  | true, true, false, true, false => ![true, false, true, false, false, true]
  | true, true, false, false, true => ![false, false, false, false, false, true]
  | true, true, false, false, false => ![true, false, false, false, false, true]
  | true, false, true, true, true => ![false, false, false, true, false, true]
  | true, false, true, true, false => ![false, false, false, false, false, true]
  | true, false, true, false, true => ![false, true, false, true, false, true]
  | true, false, true, false, false => ![false, true, false, false, false, true]
  | true, false, false, true, true => ![false, false, false, false, false, true]
  | true, false, false, true, false => ![true, false, false, false, false, true]
  | true, false, false, false, true => ![false, true, false, false, false, true]
  | true, false, false, false, false => ![false, false, false, false, false, true]
  | false, true, true, true, true => ![false, false, false, false, true, true]
  | false, true, true, true, false => ![false, false, false, false, false, true]
  | false, true, true, false, true => ![false, false, false, false, false, true]
  | false, true, true, false, false => ![true, false, false, false, false, true]
  | false, true, false, true, true => ![false, false, true, false, true, true]
  | false, true, false, true, false => ![false, false, true, false, false, true]
  | false, true, false, false, true => ![false, false, true, false, false, true]
  | false, true, false, false, false => ![false, false, false, false, false, true]
  | false, false, true, true, true => ![false, false, false, true, true, true]
  | false, false, true, true, false => ![false, false, false, true, false, true]
  | false, false, true, false, true => ![false, false, false, true, false, true]
  | false, false, true, false, false => ![false, false, false, false, false, true]
  | false, false, false, true, true => ![false, false, false, false, true, true]
  | false, false, false, true, false => ![false, false, false, false, false, true]
  | false, false, false, false, true => ![false, false, false, false, false, true]
  | false, false, false, false, false => ![false, false, false, false, false, false]

/-- All 32 bitstrings of length 5 are admissible for `fiveRegionI`. -/
theorem fiveRegion_admissibleBitstrings : admissibleBitstrings fiveRegionI = Finset.univ := by
  ext x; simp only [mem_admissible_iff_disjoint, Finset.mem_univ, iff_true]
  revert x; rw [forall_bit5_iff]
  intro b0 b1 b2; cases b0 <;> cases b1 <;> cases b2 <;> decide

/-- Cardinality of `admissibleBitstrings fiveRegionI` is `32`. -/
theorem fiveRegion_admissibleBitstrings_card :
    (admissibleBitstrings fiveRegionI).card = 32 := by
  rw [fiveRegion_admissibleBitstrings, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]; norm_num

/-- Table 5 (`RHE_revised.tex:1311-1325`) boundary constraints for `fiveRegionMap`. -/
theorem fiveRegionMap_boundary (i : Fin 6) (r : Fin 6) :
    fiveRegionMap (charBitstring fiveRegionI i) r = decide (i ∈ fiveRegionJ r) := by
  rw [charBitstring_def]; revert i r; decide

/-- `fiveRegionMap` contracts unweighted Hamming distance on all pairs in `{0, 1}^5`. -/
theorem fiveRegionMap_contraction (x x' : Bitstring 5) :
    weightedHammingDist (fun _ ↦ 1) (fiveRegionMap x) (fiveRegionMap x') ≤
      weightedHammingDist (fun _ ↦ 1) x x' := by
  rw [weightedHammingDist_one_le_iff]; revert x' x; rw [forall_bit5_iff]
  intro b0 b1 b2; cases b0 <;> cases b1 <;> cases b2 <;> decide

/-- Section 5.4 inequality of five regions (`RHE_revised.tex:1300-1301`). -/
theorem rhe_fiveRegion {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] {M' : Set M}
    (hM' : IsOpen M') {W : Fin 6 → Set M} (hW : ∀ i, IsOpen (W i)) {σ : Fin 5 → Set M}
    (hCut : ∀ l, IsRelHomCut M' W (fiveRegionI l) (σ l)) {d : ℝ}
    (hmin : ∀ l, relHomEEntropy M' W d (fiveRegionI l) = eArea d (interiorFrontier M' (σ l)))
    (hreg : ∀ l, IsRegularIn M' (σ l)) (hfin : ∀ l, eArea d (interiorFrontier M' (σ l)) ≠ ⊤)
    (hnull : ∀ i j : Fin 5, i ≠ j →
      eArea d (interiorFrontier M' (σ i) ∩ interiorFrontier M' (σ j)) = 0) :
    relHomEntropy M' W d {0, 1} + relHomEntropy M' W d {0, 2} +
        relHomEntropy M' W d {1, 3} + relHomEntropy M' W d {2, 4} +
        relHomEntropy M' W d {3, 4} + relHomEntropy M' W d {0, 1, 2, 3, 4} ≤
      relHomEntropy M' W d {0, 1, 2} + relHomEntropy M' W d {0, 1, 3} +
        relHomEntropy M' W d {0, 2, 4} + relHomEntropy M' W d {1, 3, 4} +
        relHomEntropy M' W d {2, 3, 4} := by
  have h := contraction_inequality hM' hW hCut hmin hreg hfin hnull (α := fun _ ↦ 1)
    (β := fun _ ↦ 1) (fun _ ↦ zero_le_one) fiveRegionMap_boundary
    (fun x x' _ ↦ fiveRegionMap_contraction x x')
  simpa [Fin.sum_univ_five, Fin.sum_univ_six, fiveRegionI_def, fiveRegionJ_def, add_assoc] using h

end FiveRegions

end Papers.arxiv_2204_03192
