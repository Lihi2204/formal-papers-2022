module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eldon Chung, Kasper Green Larsen, "Stronger
   3SUM-Indexing Lower Bounds", arXiv:2203.09334, https://arxiv.org/abs/2203.09334, DOI:
   https://doi.org/10.1137/1.9781611977554.ch19. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2203_09334.Defs

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Full Sumset Independence for $3\mathrm{SUM}$-Indexing

This module formalizes Lemma 3 (, `nonadaptive.tex:12-35`) of Eldon
Chung and Kasper Green Larsen, *Stronger 3SUM-Indexing Lower Bounds* (`arXiv:2203.09334`), strictly
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. **Pointwise subset realization (`exists_threeSumInput_inter_eq`)**: for any finite abelian group
   `G` with `2 * n ^ 2 ≤ |G|`, any query set `Q ⊆ G` of size `|Q| ≤ n`, and any target subset
   `P ⊆ Q`, an iterative conflict-avoidance construction builds `x : ThreeSumInput G n` satisfying
   `(x.fst + x.snd) ∩ Q = P`. At step `k ≤ n - 1`, at most
   `2 * k + 2 * k * |Q \ P| ≤ 2 * (n - 1) * (n + 1) = 2 * n ^ 2 - 2 < 2 * n ^ 2 ≤ |G|` shifts
   `t ∈ G` are forbidden.
2. **Restricted answer-profile surjectivity (`exists_threeSumInput_profile_eq`,
   `card_restrictedProfiles_threeSumIndexing_eq`)**: all `2 ^ |Q|` Boolean assignments on `Q` arise
   as restricted query profiles `q ↦ threeSumIndexing G n x q`.
3. **Measure-theoretic full independence (`exists_probabilityMeasure_threeSumIndexing_indep`)**:
   the uniform mixture `μ = (1 / 2) ^ |Q| • ∑ P ∈ Q.powerset, Measure.dirac (w P)` is a probability
   measure on `ThreeSumInput G n` under which the indicator variables
   `(x ↦ threeSumIndexing G n x q)_{q ∈ Q}` satisfy `ProbabilityTheory.iIndepFun`, factorize over
   arbitrary sign patterns on every `S ⊆ Q`, and have exact marginal probabilities `1 / 2`.

## Main results

* `Papers.arxiv_2203_09334.exists_threeSumInput_inter_eq`: exact realization of any `P ⊆ Q`
  (`|Q| ≤ n`) as `Q ∩ (A₁ + A₂)` when `2 * n ^ 2 ≤ |G|`.
* `Papers.arxiv_2203_09334.exists_threeSumInput_profile_eq`,
  `Papers.arxiv_2203_09334.card_restrictedProfiles_threeSumIndexing_eq`: surjectivity and exact
  cardinality `2 ^ |Q|` of restricted $3\mathrm{SUM}$-Indexing answer profiles on `Q`.
* `Papers.arxiv_2203_09334.exists_probabilityMeasure_threeSumIndexing_indep`: Lemma 3
  (, `nonadaptive.tex:12-14`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2203_09334

/-! ### 1. Iterative Conflict-Avoiding Sumset Realization -/

section SubsetRealization

/-- **Subset Realization Lemma (`nonadaptive.tex:20-25`)**: in any finite abelian group `G` with
`2 * n ^ 2 ≤ |G|`, for every query set `Q ⊆ G` with `|Q| ≤ n` and every `P ⊆ Q`, there exists
`x : ThreeSumInput G n` such that for all `q ∈ Q`, `threeSumIndexing G n x q = true ↔ q ∈ P`. -/
theorem exists_threeSumInput_inter_eq
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {n : ℕ} (hG : 2 * n ^ 2 ≤ Fintype.card G)
    {Q P : Finset G} (hQ : Q.card ≤ n) (hPQ : P ⊆ Q) :
    ∃ x : ThreeSumInput G n, ∀ q ∈ Q, (threeSumIndexing G n x q = true ↔ q ∈ P) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hQ_empty : Q = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hQ)
    refine ⟨⟨∅, ∅, rfl, rfl⟩, fun q hq ↦ ?_⟩
    rw [hQ_empty] at hq
    exact False.elim (Finset.notMem_empty q hq)
  · let R : Finset G := Q \ P
    have hR_card : R.card ≤ n := (Finset.card_le_card Finset.sdiff_subset).trans hQ
    have hR_lt_G : R.card < Fintype.card G := by nlinarith only [hR_card, hn_pos, hG]
    have huniv_sdiff_R : 0 < ((Finset.univ : Finset G) \ R).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      omega
    obtain ⟨g₀, hg₀_mem⟩ := Finset.card_pos.mp huniv_sdiff_R
    have hg₀_notMem : g₀ ∉ R := (Finset.mem_sdiff.mp hg₀_mem).2
    let L : List G := P.toList
    have hL_len : L.length ≤ n := by
      rw [Finset.length_toList]
      exact (Finset.card_le_card hPQ).trans hQ
    have hbuild : ∀ k : ℕ, k ≤ n →
        ∃ A₁ A₂ : Finset G,
          A₁.card = k ∧ A₂.card = k ∧
          (∀ a₁ ∈ A₁, ∀ a₂ ∈ A₂, a₁ + a₂ ∉ R) ∧
          (∀ i : ℕ, (hi : i < min k L.length) →
            ∃ a₁ ∈ A₁, ∃ a₂ ∈ A₂, a₁ + a₂ = L[i]'(lt_of_lt_of_le hi (min_le_right _ _))) := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨∅, ∅, rfl, rfl, by simp, fun i hi ↦ by simp at hi⟩
      | succ k ih =>
        intro hk
        obtain ⟨A₁, A₂, hc₁, hc₂, hdisj, hcov⟩ := ih (Nat.le_of_succ_le hk)
        let s : G := if hkl : k < L.length then L[k] else g₀
        have hs_notMem : s ∉ R := by
          dsimp [s]
          split_ifs with hkl
          · have hmemP : L[k] ∈ P := Finset.mem_toList.mp (List.getElem_mem hkl)
            exact fun hmemR ↦ (Finset.mem_sdiff.mp hmemR).2 hmemP
          · exact hg₀_notMem
        let B₁ : Finset G := A₁.image (fun a₁ ↦ s - a₁)
        let B₂ : Finset G := A₂
        let B₃ : Finset G := A₂.biUnion (fun a₂ ↦ R.image (fun r ↦ s + a₂ - r))
        let B₄ : Finset G := A₁.biUnion (fun a₁ ↦ R.image (fun r ↦ r - a₁))
        let Bad : Finset G := ((B₁ ∪ B₂) ∪ B₃) ∪ B₄
        have hB₁ : B₁.card ≤ k := Finset.card_image_le.trans_eq hc₁
        have hB₂ : B₂.card ≤ k := hc₂.le
        have hB₃ : B₃.card ≤ k * n := by
          calc
            B₃.card ≤ ∑ a₂ ∈ A₂, (R.image (fun r ↦ s + a₂ - r)).card := Finset.card_biUnion_le
            _ ≤ ∑ _a₂ ∈ A₂, n := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le.trans hR_card
            _ = k * n := by simp [hc₂]
        have hB₄ : B₄.card ≤ k * n := by
          calc
            B₄.card ≤ ∑ a₁ ∈ A₁, (R.image (fun r ↦ r - a₁)).card := Finset.card_biUnion_le
            _ ≤ ∑ _a₁ ∈ A₁, n := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le.trans hR_card
            _ = k * n := by simp [hc₁]
        have hBad_le : Bad.card ≤ k + k + k * n + k * n := by
          calc
            Bad.card ≤ ((B₁ ∪ B₂) ∪ B₃).card + B₄.card := Finset.card_union_le _ _
            _ ≤ (B₁ ∪ B₂).card + B₃.card + B₄.card :=
              Nat.add_le_add_right (Finset.card_union_le _ _) _
            _ ≤ B₁.card + B₂.card + B₃.card + B₄.card :=
              Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
            _ ≤ k + k + k * n + k * n := by omega
        have hBad_lt : Bad.card < Fintype.card G := by nlinarith only [hBad_le, hk, hG]
        have hgood_pos : 0 < ((Finset.univ : Finset G) \ Bad).card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
          omega
        obtain ⟨t, ht_mem⟩ := Finset.card_pos.mp hgood_pos
        have ht_notBad : t ∉ Bad := (Finset.mem_sdiff.mp ht_mem).2
        have ht_notB₁ : t ∉ B₁ := fun h ↦
          ht_notBad (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
        have ht_notB₂ : t ∉ B₂ := fun h ↦
          ht_notBad (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
        have ht_notB₃ : t ∉ B₃ := fun h ↦
          ht_notBad (Finset.mem_union_left _ (Finset.mem_union_right _ h))
        have ht_notB₄ : t ∉ B₄ := fun h ↦
          ht_notBad (Finset.mem_union_right _ h)
        have hst_notA₁ : s - t ∉ A₁ := by
          intro hmem
          apply ht_notB₁
          exact Finset.mem_image.mpr ⟨s - t, hmem, sub_sub_cancel s t⟩
        refine ⟨insert (s - t) A₁, insert t A₂, ?_, ?_, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hst_notA₁, hc₁]
        · rw [Finset.card_insert_of_notMem ht_notB₂, hc₂]
        · intro x₁ hx₁ x₂ hx₂ hsumR
          rcases Finset.mem_insert.mp hx₁ with hx₁_eq | hx₁A
          · rw [hx₁_eq] at hsumR
            rcases Finset.mem_insert.mp hx₂ with hx₂_eq | hx₂A
            · rw [hx₂_eq, sub_add_cancel] at hsumR
              exact hs_notMem hsumR
            · apply ht_notB₃
              refine Finset.mem_biUnion.mpr
                ⟨x₂, hx₂A, Finset.mem_image.mpr ⟨s - t + x₂, hsumR, ?_⟩⟩
              abel_nf
          · rcases Finset.mem_insert.mp hx₂ with hx₂_eq | hx₂A
            · rw [hx₂_eq] at hsumR
              apply ht_notB₄
              refine Finset.mem_biUnion.mpr
                ⟨x₁, hx₁A, Finset.mem_image.mpr ⟨x₁ + t, hsumR, add_sub_cancel_left x₁ t⟩⟩
            · exact hdisj x₁ hx₁A x₂ hx₂A hsumR
        · intro i hi
          by_cases hik : i < k
          · have hi_min : i < min k L.length := lt_min hik (lt_of_lt_of_le hi (min_le_right _ _))
            obtain ⟨a₁, ha₁, a₂, ha₂, hsum⟩ := hcov i hi_min
            exact ⟨a₁, Finset.mem_insert_of_mem ha₁, a₂, Finset.mem_insert_of_mem ha₂, hsum⟩
          · have hi_eq : i = k := by omega
            subst hi_eq
            have hkl : i < L.length := lt_of_lt_of_le hi (min_le_right _ _)
            refine ⟨s - t, Finset.mem_insert_self _ _, t, Finset.mem_insert_self _ _, ?_⟩
            rw [sub_add_cancel]
            simp [s, hkl]
    obtain ⟨A₁, A₂, hc₁, hc₂, hdisj, hcov⟩ := hbuild n le_rfl
    refine ⟨⟨A₁, A₂, hc₁, hc₂⟩, fun q hq ↦ ?_⟩
    rw [threeSumIndexing_eq_true_iff]
    constructor
    · rintro ⟨a₁, ha₁, a₂, ha₂, rfl⟩
      by_contra hnotP
      exact hdisj a₁ ha₁ a₂ ha₂ (Finset.mem_sdiff.mpr ⟨hq, hnotP⟩)
    · intro hqP
      have hqL : q ∈ L := Finset.mem_toList.mpr hqP
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hqL
      exact hcov i (lt_min (lt_of_lt_of_le hi hL_len) hi)

/-- For any finite abelian group `G` with `2 * n ^ 2 ≤ |G|`, any `Q ⊆ G` with `|Q| ≤ n`, and any
Boolean assignment `f : Q → Bool`, some input `x : ThreeSumInput G n` realizes `f` on `Q`. -/
theorem exists_threeSumInput_profile_eq
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {n : ℕ} (hG : 2 * n ^ 2 ≤ Fintype.card G)
    {Q : Finset G} (hQ : Q.card ≤ n) (f : Q → Bool) :
    ∃ x : ThreeSumInput G n, ∀ q : Q, threeSumIndexing G n x q.1 = f q := by
  classical
  let P : Finset G := Q.filter fun q ↦ if hq : q ∈ Q then f ⟨q, hq⟩ = true else False
  have hP_sub : P ⊆ Q := Finset.filter_subset _ Q
  obtain ⟨x, hx⟩ := exists_threeSumInput_inter_eq hG hQ hP_sub
  refine ⟨x, fun ⟨q, hq⟩ ↦ Bool.eq_iff_iff.mpr ?_⟩
  rw [hx q hq]
  simp [P, hq]

/-- Under `2 * n ^ 2 ≤ |G|` and `|Q| ≤ n`, the set of restricted $3\mathrm{SUM}$-Indexing answer
profiles on `Q` has cardinality `2 ^ |Q|`. -/
theorem card_restrictedProfiles_threeSumIndexing_eq
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {n : ℕ} (hG : 2 * n ^ 2 ≤ Fintype.card G)
    {Q : Finset G} (hQ : Q.card ≤ n) :
    (Finset.univ.image (fun (x : ThreeSumInput G n) (q : Q) ↦
      threeSumIndexing G n x q.1)).card = 2 ^ Q.card := by
  have himg_eq : Finset.univ.image (fun (x : ThreeSumInput G n) (q : Q) ↦
      threeSumIndexing G n x q.1) = Finset.univ := by
    ext f
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    obtain ⟨x, hx⟩ := exists_threeSumInput_profile_eq hG hQ f
    exact ⟨x, funext hx⟩
  rw [himg_eq, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

end SubsetRealization

/-! ### 2. Measure-Theoretic Full Sumset Independence -/

section MeasureIndependence

private lemma card_powerset_filter_inter_eq {G : Type*} [DecidableEq G]
    {Q S S₀ : Finset G} (hSQ : S ⊆ Q) (hS₀ : S₀ ⊆ S) :
    (Q.powerset.filter (fun P ↦ P ∩ S = S₀)).card = 2 ^ (Q.card - S.card) := by
  have himg : ((Q \ S).powerset.image (fun T ↦ S₀ ∪ T)) =
      Q.powerset.filter (fun P ↦ P ∩ S = S₀) := by
    ext P
    simp only [Finset.mem_image, Finset.mem_powerset, Finset.mem_filter]
    constructor
    · rintro ⟨T, hT, rfl⟩
      refine ⟨Finset.union_subset (hS₀.trans hSQ) (hT.trans Finset.sdiff_subset), ?_⟩
      ext g
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hg₀ | hgT, hgS⟩
        · exact hg₀
        · exact False.elim ((Finset.mem_sdiff.mp (hT hgT)).2 hgS)
      · intro hg₀
        exact ⟨Or.inl hg₀, hS₀ hg₀⟩
    · rintro ⟨hPQ, rfl⟩
      refine ⟨P \ S, Finset.sdiff_subset_sdiff hPQ (Finset.Subset.refl S), ?_⟩
      ext g
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
  have hinj : Set.InjOn (fun T ↦ S₀ ∪ T) ↑((Q \ S).powerset) := by
    intro T₁ hT₁ T₂ hT₂ heq
    dsimp only at heq
    have h₁ : T₁ ⊆ Q \ S := Finset.mem_powerset.mp hT₁
    have h₂ : T₂ ⊆ Q \ S := Finset.mem_powerset.mp hT₂
    have hsdiff : ∀ T : Finset G, T ⊆ Q \ S → (S₀ ∪ T) \ S = T := by
      intro T hT
      ext g
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hg₀ | hgT, hgS⟩
        · exact False.elim (hgS (hS₀ hg₀))
        · exact hgT
      · intro hgT
        exact ⟨Or.inr hgT, (Finset.mem_sdiff.mp (hT hgT)).2⟩
    rw [← hsdiff T₁ h₁, ← hsdiff T₂ h₂, heq]
  rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_powerset, Finset.card_sdiff,
    Finset.inter_eq_left.mpr hSQ]

private lemma half_pow_mul_two_pow_sub {k m : ℕ} (h : m ≤ k) :
    ((1 / 2 : ENNReal) ^ k) * ((2 : ENNReal) ^ (k - m)) = (1 / 2 : ENNReal) ^ m := by
  have hk : k = (k - m) + m := (Nat.sub_add_cancel h).symm
  have hhalf_two : (1 / 2 : ENNReal) * 2 = 1 := by
    rw [one_div]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  calc
    ((1 / 2 : ENNReal) ^ k) * ((2 : ENNReal) ^ (k - m))
      = ((1 / 2 : ENNReal) ^ ((k - m) + m)) * ((2 : ENNReal) ^ (k - m)) := by rw [← hk]
    _ = ((1 / 2 : ENNReal) ^ (k - m) * (2 : ENNReal) ^ (k - m)) * (1 / 2 : ENNReal) ^ m := by
      rw [pow_add]
      ring
    _ = ((1 / 2 : ENNReal) * 2) ^ (k - m) * (1 / 2 : ENNReal) ^ m := by rw [← mul_pow]
    _ = (1 / 2 : ENNReal) ^ m := by rw [hhalf_two, one_pow, one_mul]

instance instMeasurableSpaceThreeSumInput {G : Type*} {n : ℕ} :
    MeasurableSpace (ThreeSumInput G n) := ⊤

instance instDiscreteMeasurableSpaceThreeSumInput {G : Type*} {n : ℕ} :
    DiscreteMeasurableSpace (ThreeSumInput G n) := ⟨fun _ ↦ trivial⟩

/-- **Lemma 3 (, `nonadaptive.tex:12-14`)**: let `G` be a finite
abelian group with `2 * n ^ 2 ≤ |G|` and let `Q ⊆ G` have cardinality `|Q| ≤ n`. Then there exists
a probability measure `μ` on `ThreeSumInput G n` such that:
1. the family `(x ↦ threeSumIndexing G n x q)_{q ∈ Q}` is mutually independent
   (`ProbabilityTheory.iIndepFun`),
2. for every `S ⊆ Q` and sign pattern `sign : G → Bool`,
   `μ {x | ∀ s ∈ S, threeSumIndexing G n x s = sign s} =
   ∏ s ∈ S, μ {x | threeSumIndexing G n x s = sign s}`, and
3. for every `q ∈ Q`, both `{x | threeSumIndexing G n x q = true}` and
   `{x | threeSumIndexing G n x q = false}` have probability `1 / 2`. -/
theorem exists_probabilityMeasure_threeSumIndexing_indep
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}
    (hG : 2 * n ^ 2 ≤ Fintype.card G) {Q : Finset G} (hQ : Q.card ≤ n) :
    ∃ μ : MeasureTheory.Measure (ThreeSumInput G n),
      MeasureTheory.IsProbabilityMeasure μ ∧
      ProbabilityTheory.iIndepFun
        (fun (q : ↥(Q : Set G)) (x : ThreeSumInput G n) ↦ threeSumIndexing G n x q.1) μ ∧
      (∀ S ⊆ Q, ∀ sign : G → Bool,
        μ {x | ∀ s ∈ S, threeSumIndexing G n x s = sign s} =
          ∏ s ∈ S, μ {x | threeSumIndexing G n x s = sign s}) ∧
      (∀ q ∈ Q,
        μ {x | threeSumIndexing G n x q = true} = 1 / 2 ∧
        μ {x | threeSumIndexing G n x q = false} = 1 / 2) := by
  classical
  obtain ⟨x₀, _⟩ := exists_threeSumInput_inter_eq hG hQ (Finset.empty_subset Q)
  let w : Finset G → ThreeSumInput G n := fun P ↦
    if hPQ : P ⊆ Q then Classical.choose (exists_threeSumInput_inter_eq hG hQ hPQ) else x₀
  have hw : ∀ {P : Finset G}, P ⊆ Q → ∀ q ∈ Q, (threeSumIndexing G n (w P) q = true ↔ q ∈ P) := by
    intro P hPQ q hq
    simp only [w, hPQ, ↓reduceDIte]
    exact Classical.choose_spec (exists_threeSumInput_inter_eq hG hQ hPQ) q hq
  let μ : MeasureTheory.Measure (ThreeSumInput G n) :=
    ((1 / 2 : ENNReal) ^ Q.card) • ∑ P ∈ Q.powerset, MeasureTheory.Measure.dirac (w P)
  have hmeas_event : ∀ {S : Finset G}, S ⊆ Q → ∀ sign : G → Bool,
      μ {x | ∀ s ∈ S, threeSumIndexing G n x s = sign s} = (1 / 2 : ENNReal) ^ S.card := by
    intro S hSQ sign
    let E : Set (ThreeSumInput G n) := {x | ∀ s ∈ S, threeSumIndexing G n x s = sign s}
    let S₀ : Finset G := S.filter (fun s ↦ sign s = true)
    have hmem_iff : ∀ P ∈ Q.powerset, w P ∈ E ↔ P ∩ S = S₀ := by
      intro P hP
      have hPQ : P ⊆ Q := Finset.mem_powerset.mp hP
      constructor
      · intro hE
        ext g
        simp only [Finset.mem_inter, S₀, Finset.mem_filter]
        constructor
        · rintro ⟨hgP, hgS⟩
          refine ⟨hgS, ?_⟩
          have hgtrue : threeSumIndexing G n (w P) g = true := (hw hPQ g (hSQ hgS)).mpr hgP
          exact (hgtrue.symm.trans (hE g hgS)).symm
        · rintro ⟨hgS, hsign⟩
          refine ⟨(hw hPQ g (hSQ hgS)).mp ((hE g hgS).trans hsign), hgS⟩
      · intro hinter s hs
        apply Bool.eq_iff_iff.mpr
        rw [hw hPQ s (hSQ hs)]
        have hmem_inter : s ∈ P ∩ S ↔ s ∈ S₀ := by rw [hinter]
        simpa [S₀, hs] using hmem_inter
    have hsum : ∑ P ∈ Q.powerset, E.indicator (1 : ThreeSumInput G n → ENNReal) (w P) =
        ((Q.powerset.filter (fun P ↦ P ∩ S = S₀)).card : ENNReal) := by
      have hcongr : ∑ P ∈ Q.powerset, E.indicator (1 : ThreeSumInput G n → ENNReal) (w P) =
          ∑ P ∈ Q.powerset, if P ∩ S = S₀ then (1 : ENNReal) else 0 := by
        refine Finset.sum_congr rfl fun P hP ↦ ?_
        by_cases hPS : P ∩ S = S₀
        · simp [hPS, Set.indicator_of_mem ((hmem_iff P hP).mpr hPS)]
        · simp [hPS, Set.indicator_of_notMem (mt (hmem_iff P hP).mp hPS)]
      rw [hcongr, Finset.sum_boole]
    have hfinset_apply :
        (∑ P ∈ Q.powerset, MeasureTheory.Measure.dirac (w P)) E =
          ∑ P ∈ Q.powerset, MeasureTheory.Measure.dirac (w P) E := by simp
    change μ E = (1 / 2 : ENNReal) ^ S.card
    rw [show μ E = ((1 / 2 : ENNReal) ^ Q.card) *
        (∑ P ∈ Q.powerset, MeasureTheory.Measure.dirac (w P)) E by simp [μ, smul_apply]]
    rw [hfinset_apply]
    simp_rw [MeasureTheory.Measure.dirac_apply]
    rw [hsum, card_powerset_filter_inter_eq hSQ (Finset.filter_subset _ S), Nat.cast_pow,
      Nat.cast_ofNat]
    exact half_pow_mul_two_pow_sub (Finset.card_le_card hSQ)
  have hprob : MeasureTheory.IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    have huniv : (Set.univ : Set (ThreeSumInput G n)) =
        {x | ∀ s ∈ (∅ : Finset G), threeSumIndexing G n x s = true} := by
      ext x
      simp
    rw [huniv, hmeas_event (Finset.empty_subset Q) (fun _ ↦ true), Finset.card_empty, pow_zero]
  have hmarg : ∀ q ∈ Q, ∀ b : Bool,
      μ {x | threeSumIndexing G n x q = b} = 1 / 2 := by
    intro q hq b
    have hset : {x : ThreeSumInput G n | threeSumIndexing G n x q = b} =
        {x | ∀ s ∈ ({q} : Finset G), threeSumIndexing G n x s = (fun _ ↦ b) s} := by
      ext x
      simp
    rw [hset, hmeas_event (Finset.singleton_subset_iff.mpr hq) (fun _ ↦ b),
      Finset.card_singleton, pow_one]
  have hprod : ∀ S ⊆ Q, ∀ sign : G → Bool,
      μ {x | ∀ s ∈ S, threeSumIndexing G n x s = sign s} =
        ∏ s ∈ S, μ {x | threeSumIndexing G n x s = sign s} := by
    intro S hSQ sign
    rw [hmeas_event hSQ sign]
    have hfactors : ∏ s ∈ S, μ {x | threeSumIndexing G n x s = sign s} =
        ∏ _s ∈ S, (1 / 2 : ENNReal) :=
      Finset.prod_congr rfl fun s hs ↦ hmarg s (hSQ hs) (sign s)
    rw [hfactors, Finset.prod_const]
  have hindep : ProbabilityTheory.iIndepFun
      (fun (q : ↥(Q : Set G)) (x : ThreeSumInput G n) ↦ threeSumIndexing G n x q.1) μ := by
    rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro T sets _
    by_cases hempty : ∃ i ∈ T, sets i = ∅
    · obtain ⟨i₀, hi₀T, hi₀_empty⟩ := hempty
      have hlhs : (⋂ i ∈ T, (fun x ↦ threeSumIndexing G n x i.1) ⁻¹' sets i) = ∅ := by
        ext x
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_forall]
        exact ⟨i₀, hi₀T, by simp [hi₀_empty]⟩
      have hrhs : ∏ i ∈ T, μ ((fun x ↦ threeSumIndexing G n x i.1) ⁻¹' sets i) = 0 :=
        Finset.prod_eq_zero hi₀T (by simp [hi₀_empty])
      rw [hlhs, MeasureTheory.measure_empty, hrhs]
    · push Not at hempty
      let T' : Finset ↥(Q : Set G) := T.filter (fun i ↦ sets i ≠ Set.univ)
      let S : Finset G := T'.map ⟨Subtype.val, Subtype.val_injective⟩
      have hSQ : S ⊆ Q := by
        intro g hg
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hg
        exact i.2
      let sign : G → Bool := fun g ↦
        if hg : g ∈ Q then decide (true ∈ sets ⟨g, hg⟩) else false
      have hsets_char : ∀ i ∈ T', ∀ b : Bool, b ∈ sets i ↔ b = sign i.1 := by
        intro i hiT' b
        have hiT : i ∈ T := (Finset.mem_filter.mp hiT').1
        obtain ⟨b₀, hb₀⟩ := hempty i hiT
        have hne_univ : sets i ≠ Set.univ := (Finset.mem_filter.mp hiT').2
        have htrue_false : ¬ (true ∈ sets i ∧ false ∈ sets i) := by
          rintro ⟨ht, hf⟩
          apply hne_univ
          ext x
          cases x <;> simpa
        have hor : true ∈ sets i ∨ false ∈ sets i := by
          cases b₀
          · exact Or.inr hb₀
          · exact Or.inl hb₀
        have hsign_i : sign i.1 = decide (true ∈ sets i) := by
          simp [sign]
        rw [hsign_i]
        cases b
        · rcases hor with ht | hf
          · have hnf : false ∉ sets i := fun hf ↦ htrue_false ⟨ht, hf⟩
            simp [ht, hnf]
          · have hnt : true ∉ sets i := fun ht ↦ htrue_false ⟨ht, hf⟩
            simp [hf, hnt]
        · simp
      have hlhs : (⋂ i ∈ T, (fun x ↦ threeSumIndexing G n x i.1) ⁻¹' sets i) =
          {x | ∀ s ∈ S, threeSumIndexing G n x s = sign s} := by
        ext x
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred, S, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro hx _ ⟨i, hiT', hi_eq⟩
          subst hi_eq
          exact (hsets_char i hiT' _).mp (hx i (Finset.mem_filter.mp hiT').1)
        · intro hx i hiT
          by_cases huniv_i : sets i = Set.univ
          · simp only [huniv_i, Set.mem_univ]
          · have hiT' : i ∈ T' := Finset.mem_filter.mpr ⟨hiT, huniv_i⟩
            exact (hsets_char i hiT' _).mpr (hx i.1 ⟨i, hiT', rfl⟩)
      have hcard_S : S.card = T'.card := Finset.card_map _
      rw [hlhs, hmeas_event hSQ sign, hcard_S]
      have hprod_split : ∏ i ∈ T, μ ((fun x ↦ threeSumIndexing G n x i.1) ⁻¹' sets i) =
          ∏ i ∈ T', μ ((fun x ↦ threeSumIndexing G n x i.1) ⁻¹' sets i) := by
        rw [← Finset.prod_filter_mul_prod_filter_not T (fun i ↦ sets i ≠ Set.univ)]
        have hones : ∏ i ∈ T.filter (fun i ↦ ¬ sets i ≠ Set.univ),
            μ ((fun x ↦ threeSumIndexing G n x i.1) ⁻¹' sets i) = 1 := by
          refine Finset.prod_eq_one fun i hi ↦ ?_
          have hu : sets i = Set.univ := not_not.mp (Finset.mem_filter.mp hi).2
          rw [hu, Set.preimage_univ, MeasureTheory.measure_univ]
        rw [hones, mul_one]
      rw [hprod_split]
      have hfactors : ∏ i ∈ T', μ ((fun x ↦ threeSumIndexing G n x i.1) ⁻¹' sets i) =
          ∏ _i ∈ T', (1 / 2 : ENNReal) := by
        refine Finset.prod_congr rfl fun i hiT' ↦ ?_
        have hpre : ((fun x ↦ threeSumIndexing G n x i.1) ⁻¹' sets i) =
            {x | threeSumIndexing G n x i.1 = sign i.1} := by
          ext x
          exact hsets_char i hiT' (threeSumIndexing G n x i.1)
        rw [hpre, hmarg i.1 i.2 (sign i.1)]
      rw [hfactors, Finset.prod_const]
  exact ⟨μ, hprob, hindep, hprod, fun q hq ↦ ⟨hmarg q hq true, hmarg q hq false⟩⟩

end MeasureIndependence

end Papers.arxiv_2203_09334
