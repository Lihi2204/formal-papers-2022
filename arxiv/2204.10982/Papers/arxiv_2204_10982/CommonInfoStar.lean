module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Rauh, Pradeep Kr. Banerjee,
   Eckehard Olbrich, Guido Montúfar, and Jürgen Jost, "Continuity and Additivity Properties
   of Information Decompositions", arXiv:2204.10982 (v2), https://arxiv.org/abs/2204.10982.
   Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10982.CommonInfoMeasures

/-!
# Kolchinsky Common-Information Decomposition $I_\cap^*$ and Common-Information Hierarchy

Formalizes Kolchinsky's shared-information bivariate decomposition $I_\cap^*$ (`\eqref{eq:def-SI*}`)
and the ordering hierarchy $0 \le SI_\cap^\wedge \le SI_\cap^{\mathrm{GH}} \le SI_\cap^* \le
\min\{I(S; Y), I(S; Z)\}$ from Section 2 of `arXiv:2204.10982v2`.

## Main declarations

- **Kolchinsky common information $I_\cap^*$ (`\eqref{eq:def-SI*}`)**: `IsCommonStar`,
  `commonStarJointSQ`, `sICapStar`, `uIYCapStar`, `uIZCapStar`, `cICapStar`, `pidCapStar`,
  `isBivariatePID_capStar`, `sICapStar_nonneg`, `uIYCapStar_nonneg`, `uIZCapStar_nonneg`.
- **Ordering hierarchy**: `sICapGH_le_sICapStar`,
  `sICapStar_le_min_mi`, `sICap_hierarchy`.

## Source correspondence

- `CAD-PID.tex` (Section 2 ,
  `\eqref{eq:def-SI*}`).

## Formalization Notes

- None in this module.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set InformationTheory

namespace Papers.arxiv_2204_10982

section KolchinskyStar

/-- Consistency condition `∑_y P(s, y) λ_{q|y} = ∑_z P(s, z) λ'_{q|z}`. -/
def IsCommonStar {S Y Z Q : Type*} [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) (lamY : Y → PMF Q) (lamZ : Z → PMF Q) : Prop :=
  ∀ s : S, ∀ q : Q,
    (∑ y : Y, prob (margSY P) (s, y) * prob (lamY y) q) =
      ∑ z : Z, prob (margSZ P) (s, z) * prob (lamZ z) q

lemma IsCommonStar.swapYZ {S Y Z Q : Type*} [Fintype Y] [Fintype Z]
    {P : PMF (S × Y × Z)} {lamY : Y → PMF Q} {lamZ : Z → PMF Q}
    (h : IsCommonStar P lamY lamZ) :
    IsCommonStar (Papers.arxiv_2204_10982.swapYZ P) lamZ lamY := by
  intro s q
  rw [margSY_swapYZ, margSZ_swapYZ]
  exact (h s q).symm

/-- Joint distribution `P(s, q) = ∑_y P(s, y) λ_{q|y}` induced by `lamY : Y → PMF Q`. -/
def commonStarJointSQ {S Y Z Q : Type*} [Fintype S] [Fintype Y] [Fintype Q]
    (P : PMF (S × Y × Z)) (lamY : Y → PMF Q) : PMF (S × Q) :=
  pmfOfReal (fun x : S × Q ↦ ∑ y : Y, prob (margSY P) (x.1, y) * prob (lamY y) x.2)
    (fun x ↦ Finset.sum_nonneg fun y _ ↦ mul_nonneg (prob_nonneg _ _) (prob_nonneg _ _))
    (by
      rw [Fintype.sum_prod_type]
      calc ∑ s : S, ∑ q : Q, ∑ y : Y, prob (margSY P) (s, y) * prob (lamY y) q
          = ∑ s : S, ∑ y : Y, ∑ q : Q, prob (margSY P) (s, y) * prob (lamY y) q :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ y : Y, ∑ s : S, prob (margSY P) (s, y) * (∑ q : Q, prob (lamY y) q) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
              rw [← Finset.mul_sum]
        _ = ∑ y : Y, (∑ s : S, prob (margSY P) (s, y)) * 1 := by
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [← Finset.sum_mul, sum_prob_eq_one]
        _ = 1 := by
              simp_rw [mul_one, ← prob_map_snd (margSY P)]
              exact sum_prob_eq_one _)

@[simp, grind =]
lemma prob_commonStarJointSQ {S Y Z Q : Type*} [Fintype S] [Fintype Y] [Fintype Q]
    (P : PMF (S × Y × Z)) (lamY : Y → PMF Q) (s : S) (q : Q) :
    prob (commonStarJointSQ P lamY) (s, q) =
      ∑ y : Y, prob (margSY P) (s, y) * prob (lamY y) q := by
  rw [commonStarJointSQ, prob_pmfOfReal]

/-- Kolchinsky common shared information `SI_∩^*(S; Y, Z)`. -/
def sICapStar {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) : ℝ :=
  sSup { r : ℝ | ∃ (Q : Type) (_ : Fintype Q) (lamY : Y → PMF Q) (lamZ : Z → PMF Q),
    IsCommonStar P lamY lamZ ∧ r = mutualInfo (commonStarJointSQ P lamY) }

lemma sICapStar_def {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) :
    sICapStar P = sSup { r : ℝ | ∃ (Q : Type) (_ : Fintype Q)
      (lamY : Y → PMF Q) (lamZ : Z → PMF Q),
      IsCommonStar P lamY lamZ ∧ r = mutualInfo (commonStarJointSQ P lamY) } := rfl

private lemma mutualInfo_commonStar_le_miSY {S Y Z Q : Type*} [Fintype S] [Fintype Y] [Fintype Q]
    (P : PMF (S × Y × Z)) (lamY : Y → PMF Q) :
    mutualInfo (commonStarJointSQ P lamY) ≤ miSY P := by
  let M : PMF (S × Y × Q) :=
    pmfOfReal (fun x : S × Y × Q ↦ prob (margSY P) (x.1, x.2.1) * prob (lamY x.2.1) x.2.2)
      (fun x ↦ mul_nonneg (prob_nonneg _ _) (prob_nonneg _ _))
      (by
        rw [Fintype.sum_prod_type]
        calc ∑ s : S, ∑ x : Y × Q, prob (margSY P) (s, x.1) * prob (lamY x.1) x.2
            = ∑ s : S, ∑ y : Y, prob (margSY P) (s, y) * (∑ q : Q, prob (lamY y) q) := by
                refine Finset.sum_congr rfl fun s _ ↦ ?_
                rw [Fintype.sum_prod_type]
                refine Finset.sum_congr rfl fun y _ ↦ ?_
                dsimp only
                rw [← Finset.mul_sum]
          _ = ∑ s : S, ∑ y : Y, prob (margSY P) (s, y) := by
                refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
                rw [sum_prob_eq_one, mul_one]
          _ = 1 := by
                rw [← Fintype.sum_prod_type]
                exact sum_prob_eq_one _)
  have hmSY : margSY M = margSY P := by
    refine pmf_ext_prob fun ⟨s, y⟩ ↦ ?_
    rw [prob_margSY]
    dsimp only [M]
    simp_rw [prob_pmfOfReal, ← Finset.mul_sum, sum_prob_eq_one, mul_one]
  have hmSZ : margSZ M = commonStarJointSQ P lamY := by
    refine pmf_ext_prob fun ⟨s, q⟩ ↦ ?_
    rw [prob_margSZ, prob_commonStarJointSQ]
    exact Finset.sum_congr rfl fun y _ ↦ prob_pmfOfReal _ _ _ (s, y, q)
  have hmY : margY M = margY P := by rw [← margSY_snd M, hmSY, margSY_snd P]
  have hcmi : cmiSZY M = 0 := by
    rw [cmiSZY_eq_zero_iff]
    intro s y q
    have hyq : prob (margYZ M) (y, q) = prob (margY P) y * prob (lamY y) q := by
      rw [prob_margYZ]
      calc ∑ s' : S, prob M (s', y, q)
          = ∑ s' : S, prob (margSY P) (s', y) * prob (lamY y) q :=
              Finset.sum_congr rfl fun s' _ ↦ prob_pmfOfReal _ _ _ (s', y, q)
        _ = (∑ s' : S, prob (margSY P) (s', y)) * prob (lamY y) q := (Finset.sum_mul _ _ _).symm
        _ = prob (margY P) y * prob (lamY y) q := by rw [← prob_map_snd (margSY P), margSY_snd P]
    rw [prob_pmfOfReal, hmY, hmSY, hyq]
    ring
  have h1 := miSYZ_eq_miSZ_add_cmiSYZ M
  have h2 := miSYZ_eq_miSY_add_cmiSZY M
  rw [miSZ_def, hmSZ] at h1
  rw [miSY_def, hmSY, hcmi, add_zero] at h2
  rw [miSY_def]
  linarith [cmiSYZ_nonneg M]

private lemma mutualInfo_commonStar_le_miSZ {S Y Z Q : Type*}
    [Fintype S] [Fintype Y] [Fintype Z] [Fintype Q]
    {P : PMF (S × Y × Z)} {lamY : Y → PMF Q} {lamZ : Z → PMF Q} (h : IsCommonStar P lamY lamZ) :
    mutualInfo (commonStarJointSQ P lamY) ≤ miSZ P := by
  have heq : commonStarJointSQ P lamY = commonStarJointSQ (swapYZ P) lamZ := by
    refine pmf_ext_prob fun ⟨s, q⟩ ↦ ?_
    rw [prob_commonStarJointSQ, prob_commonStarJointSQ, margSY_swapYZ]
    exact h s q
  rw [heq, ← miSY_swapYZ]
  exact mutualInfo_commonStar_le_miSY (swapYZ P) lamZ

lemma bddAbove_sICapStar {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) :
    BddAbove { r : ℝ | ∃ (Q : Type) (_ : Fintype Q)
      (lamY : Y → PMF Q) (lamZ : Z → PMF Q),
      IsCommonStar P lamY lamZ ∧ r = mutualInfo (commonStarJointSQ P lamY) } :=
  ⟨min (miSY P) (miSZ P), by
    rintro _ ⟨Q, _, lamY, lamZ, hstar, rfl⟩
    exact le_min (mutualInfo_commonStar_le_miSY P lamY)
      (mutualInfo_commonStar_le_miSZ hstar)⟩

private lemma exists_commonStar_of_commonGH {S Y Z Q : Type*}
    [Fintype S] [Fintype Y] [Fintype Z] [Fintype Q]
    {P : PMF (S × Y × Z)} {R : PMF (S × Y × Z × Q)} (hR : IsCommonGH P R) :
    ∃ (lamY : Y → PMF Q) (lamZ : Z → PMF Q),
      IsCommonStar P lamY lamZ ∧
      commonStarJointSQ P lamY = R.map (fun x : S × Y × Z × Q ↦ (x.1, x.2.2.2)) := by
  classical
  have hQne : Nonempty Q := ⟨R.support_nonempty.some.2.2.2⟩
  let q₀ : Q := Classical.arbitrary Q
  let R_YQ : PMF (Y × Q) := R.map fun x : S × Y × Z × Q ↦ (x.2.1, x.2.2.2)
  let R_ZQ : PMF (Z × Q) := R.map fun x : S × Y × Z × Q ↦ (x.2.2.1, x.2.2.2)
  have hmargY : R_YQ.map Prod.fst = margY P := by
    dsimp only [R_YQ]
    rw [PMF.map_comp, ← hR.1, margY, PMF.map_comp]; rfl
  have hmargZ : R_ZQ.map Prod.fst = margZ P := by
    dsimp only [R_ZQ]
    rw [PMF.map_comp, ← hR.1, margZ, PMF.map_comp]; rfl
  let lamY : Y → PMF Q := fun y ↦
    if hy : 0 < prob (margY P) y then
      pmfOfReal (fun q ↦ prob R_YQ (y, q) / prob (margY P) y)
        (fun q ↦ div_nonneg (prob_nonneg _ _) hy.le)
        (by
          rw [← Finset.sum_div, ← prob_map_fst R_YQ y, hmargY, div_self hy.ne'])
    else PMF.pure q₀
  let lamZ : Z → PMF Q := fun z ↦
    if hz : 0 < prob (margZ P) z then
      pmfOfReal (fun q ↦ prob R_ZQ (z, q) / prob (margZ P) z)
        (fun q ↦ div_nonneg (prob_nonneg _ _) hz.le)
        (by
          rw [← Finset.sum_div, ← prob_map_fst R_ZQ z, hmargZ, div_self hz.ne'])
    else PMF.pure q₀
  have hlamY_eq : ∀ s y q,
      prob (margSY P) (s, y) * prob (lamY y) q =
        prob (R.map fun x : S × Y × Z × Q ↦ (x.1, x.2.2.2, x.2.1)) (s, q, y) := by
    intro s y q
    let T : PMF (S × Q × Y) := R.map fun x : S × Y × Z × Q ↦ (x.1, x.2.2.2, x.2.1)
    have hcmi := (condMutualInfo_eq_zero_iff T).1 hR.2.1 s q y
    have hmZ : T.map (fun x ↦ x.2.2) = margY P := by
      dsimp only [T]
      rw [PMF.map_comp, ← hR.1, margY, PMF.map_comp]; rfl
    have hmXZ : T.map (fun x ↦ (x.1, x.2.2)) = margSY P := by
      dsimp only [T]
      rw [PMF.map_comp, ← hR.1, margSY, PMF.map_comp]; rfl
    have hmYZ : prob (T.map fun x ↦ (x.2.1, x.2.2)) (q, y) = prob R_YQ (y, q) := by
      have hmap : T.map (fun x : S × Q × Y ↦ (x.2.1, x.2.2)) = R_YQ.map Prod.swap := by
        dsimp only [T, R_YQ]
        rw [PMF.map_comp, PMF.map_comp]; rfl
      rw [hmap, prob_map, Fintype.sum_prod_type, Finset.sum_eq_single y,
        Finset.sum_eq_single q]
      · simp
      · intro q' _ hq'
        rw [ite_eq_right]
        exact fun h ↦ hq' (congrArg Prod.fst h).symm
      · simp
      · intro y' _ hy'
        refine Finset.sum_eq_zero fun q' _ ↦ ?_
        rw [ite_eq_right]
        exact fun h ↦ hy' (congrArg Prod.snd h).symm
      · simp
    rw [hmZ, hmXZ, hmYZ] at hcmi
    by_cases hy : 0 < prob (margY P) y
    · simp only [lamY, hy, ↓reduceDIte, prob_pmfOfReal]
      dsimp only [T] at hcmi ⊢
      rw [mul_div_assoc', ← hcmi, mul_div_cancel_right₀ _ hy.ne']
    · push Not at hy
      have hy0 : prob (margY P) y = 0 := le_antisymm hy (prob_nonneg _ y)
      have hsy0 : prob (margSY P) (s, y) = 0 := by
        rw [← margSY_snd P] at hy0
        exact prob_eq_zero_of_map_snd_eq_zero hy0 s
      have hT0 : prob T (s, q, y) = 0 := by
        have hle : prob T (s, q, y) ≤ prob (T.map fun x : S × Q × Y ↦ x.2.2) y := by
          have hmap : (T.map Prod.snd).map Prod.snd = T.map fun x : S × Q × Y ↦ x.2.2 := by
            rw [PMF.map_comp]; rfl
          rw [← hmap]
          exact (prob_le_prob_map_snd T s (q, y)).trans
            (prob_le_prob_map_snd (T.map Prod.snd) q y)
        rw [hmZ, hy0] at hle
        exact le_antisymm hle (prob_nonneg T _)
      dsimp only [T] at hT0
      rw [hsy0, zero_mul, hT0]
  have hlamZ_eq : ∀ s z q,
      prob (margSZ P) (s, z) * prob (lamZ z) q =
        prob (R.map fun x : S × Y × Z × Q ↦ (x.1, x.2.2.2, x.2.2.1)) (s, q, z) := by
    intro s z q
    let T : PMF (S × Q × Z) := R.map fun x : S × Y × Z × Q ↦ (x.1, x.2.2.2, x.2.2.1)
    have hcmi := (condMutualInfo_eq_zero_iff T).1 hR.2.2 s q z
    have hmZ : T.map (fun x ↦ x.2.2) = margZ P := by
      dsimp only [T]
      rw [PMF.map_comp, ← hR.1, margZ, PMF.map_comp]; rfl
    have hmXZ : T.map (fun x ↦ (x.1, x.2.2)) = margSZ P := by
      dsimp only [T]
      rw [PMF.map_comp, ← hR.1, margSZ, PMF.map_comp]; rfl
    have hmYZ : prob (T.map fun x ↦ (x.2.1, x.2.2)) (q, z) = prob R_ZQ (z, q) := by
      have hmap : T.map (fun x : S × Q × Z ↦ (x.2.1, x.2.2)) = R_ZQ.map Prod.swap := by
        dsimp only [T, R_ZQ]
        rw [PMF.map_comp, PMF.map_comp]; rfl
      rw [hmap, prob_map, Fintype.sum_prod_type, Finset.sum_eq_single z,
        Finset.sum_eq_single q]
      · simp
      · intro q' _ hq'
        rw [ite_eq_right]
        exact fun h ↦ hq' (congrArg Prod.fst h).symm
      · simp
      · intro z' _ hz'
        refine Finset.sum_eq_zero fun q' _ ↦ ?_
        rw [ite_eq_right]
        exact fun h ↦ hz' (congrArg Prod.snd h).symm
      · simp
    rw [hmZ, hmXZ, hmYZ] at hcmi
    by_cases hz : 0 < prob (margZ P) z
    · simp only [lamZ, hz, ↓reduceDIte, prob_pmfOfReal]
      dsimp only [T] at hcmi ⊢
      rw [mul_div_assoc', ← hcmi, mul_div_cancel_right₀ _ hz.ne']
    · push Not at hz
      have hz0 : prob (margZ P) z = 0 := le_antisymm hz (prob_nonneg _ z)
      have hsz0 : prob (margSZ P) (s, z) = 0 := by
        rw [← margSZ_snd P] at hz0
        exact prob_eq_zero_of_map_snd_eq_zero hz0 s
      have hT0 : prob T (s, q, z) = 0 := by
        have hle : prob T (s, q, z) ≤ prob (T.map fun x : S × Q × Z ↦ x.2.2) z := by
          have hmap : (T.map Prod.snd).map Prod.snd = T.map fun x : S × Q × Z ↦ x.2.2 := by
            rw [PMF.map_comp]; rfl
          rw [← hmap]
          exact (prob_le_prob_map_snd T s (q, z)).trans
            (prob_le_prob_map_snd (T.map Prod.snd) q z)
        rw [hmZ, hz0] at hle
        exact le_antisymm hle (prob_nonneg T _)
      dsimp only [T] at hT0
      rw [hsz0, zero_mul, hT0]
  have hjoint : commonStarJointSQ P lamY = R.map (fun x : S × Y × Z × Q ↦ (x.1, x.2.2.2)) := by
    refine pmf_ext_prob fun ⟨s, q⟩ ↦ ?_
    rw [prob_commonStarJointSQ]
    simp_rw [hlamY_eq s _ q]
    have hmap : (R.map fun x : S × Y × Z × Q ↦ (x.1, x.2.2.2, x.2.1)).map
        (fun t : S × Q × Y ↦ (t.1, t.2.1)) =
        R.map (fun x : S × Y × Z × Q ↦ (x.1, x.2.2.2)) := by
      rw [PMF.map_comp]; rfl
    rw [← hmap, prob_map, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Prod.mk.injEq, ite_and]
    simp
  have hstar : IsCommonStar P lamY lamZ := by
    intro s q
    rw [← prob_commonStarJointSQ P lamY s q, hjoint]
    simp_rw [hlamZ_eq s _ q]
    have hmap : (R.map fun x : S × Y × Z × Q ↦ (x.1, x.2.2.2, x.2.2.1)).map
        (fun t : S × Q × Z ↦ (t.1, t.2.1)) =
        R.map (fun x : S × Y × Z × Q ↦ (x.1, x.2.2.2)) := by
      rw [PMF.map_comp]; rfl
    rw [← hmap, prob_map, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Prod.mk.injEq, ite_and]
    simp
  exact ⟨lamY, lamZ, hstar, hjoint⟩

lemma zero_mem_sICapStar_set {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) :
    (0 : ℝ) ∈ { r : ℝ | ∃ (Q : Type) (_ : Fintype Q)
      (lamY : Y → PMF Q) (lamZ : Z → PMF Q),
      IsCommonStar P lamY lamZ ∧ r = mutualInfo (commonStarJointSQ P lamY) } := by
  obtain ⟨Q, _, R, hR, h0⟩ := zero_mem_sICapGH_set P
  obtain ⟨lamY, lamZ, hstar, hjoint⟩ := exists_commonStar_of_commonGH hR
  exact ⟨Q, inferInstance, lamY, lamZ, hstar, hjoint ▸ h0⟩

lemma sICapGH_le_sICapStar {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) : sICapGH P ≤ sICapStar P := by
  refine csSup_le ⟨0, zero_mem_sICapGH_set P⟩ ?_
  rintro _ ⟨Q, _, R, hR, rfl⟩
  obtain ⟨lamY, lamZ, hstar, hjoint⟩ := exists_commonStar_of_commonGH hR
  exact le_csSup (bddAbove_sICapStar P) ⟨Q, inferInstance, lamY, lamZ, hstar, hjoint ▸ rfl⟩

lemma sICapStar_le_min_mi {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) : sICapStar P ≤ min (miSY P) (miSZ P) := by
  refine csSup_le ⟨0, zero_mem_sICapStar_set P⟩ ?_
  rintro _ ⟨Q, _, lamY, lamZ, hstar, rfl⟩
  exact le_min (mutualInfo_commonStar_le_miSY (Q := Q) P lamY)
    (mutualInfo_commonStar_le_miSZ hstar)

lemma sICapStar_nonneg {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) : 0 ≤ sICapStar P :=
  (sICapGH_nonneg P).trans (sICapGH_le_sICapStar P)

private lemma sICapStar_le_swapYZ {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) : sICapStar P ≤ sICapStar (swapYZ P) := by
  refine csSup_le ⟨0, zero_mem_sICapStar_set P⟩ ?_
  rintro _ ⟨Q, _, lamY, lamZ, hstar, rfl⟩
  refine le_csSup (bddAbove_sICapStar (swapYZ P))
    ⟨Q, inferInstance, lamZ, lamY, hstar.swapYZ, ?_⟩
  exact congrArg mutualInfo (pmf_ext_prob fun ⟨s, q⟩ ↦ by
    rw [prob_commonStarJointSQ, prob_commonStarJointSQ, margSY_swapYZ]
    exact hstar s q)

@[simp]
lemma sICapStar_swapYZ {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) : sICapStar (swapYZ P) = sICapStar P := by
  refine le_antisymm ?_ (sICapStar_le_swapYZ P)
  simpa using sICapStar_le_swapYZ (swapYZ P)

/-- Unique information `UI_∩^*(S; Y \ Z) = I(S; Y) - SI_∩^*(S; Y, Z)`. -/
def uIYCapStar {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) : ℝ :=
  miSY P - sICapStar P

/-- Unique information `UI_∩^*(S; Z \ Y) = I(S; Z) - SI_∩^*(S; Y, Z)`. -/
def uIZCapStar {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) : ℝ :=
  miSZ P - sICapStar P

/-- Complementary information `CI_∩^*(S; Y, Z)` for `I_∩^*`. -/
def cICapStar {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) : ℝ :=
  miSYZ P - miSY P - miSZ P + sICapStar P

lemma uIYCapStar_nonneg {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) : 0 ≤ uIYCapStar P :=
  sub_nonneg.2 ((sICapStar_le_min_mi P).trans (min_le_left _ _))

lemma uIZCapStar_nonneg {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) : 0 ≤ uIZCapStar P :=
  sub_nonneg.2 ((sICapStar_le_min_mi P).trans (min_le_right _ _))

lemma uIYCapGH_nonneg {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) : 0 ≤ uIYCapGH P :=
  sub_nonneg.2 ((sICapGH_le_sICapStar P).trans
    ((sICapStar_le_min_mi P).trans (min_le_left _ _)))

lemma uIZCapGH_nonneg {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) : 0 ≤ uIZCapGH P :=
  sub_nonneg.2 ((sICapGH_le_sICapStar P).trans
    ((sICapStar_le_min_mi P).trans (min_le_right _ _)))

lemma uIYCapWedge_nonneg {S Y Z : Type*} [Fintype S] [Fintype Y] [Finite Z]
    (P : PMF (S × Y × Z)) : 0 ≤ uIYCapWedge P := by
  let _ := Fintype.ofFinite Z
  exact sub_nonneg.2 ((sICapWedge_le_sICapGH P).trans
    ((sICapGH_le_sICapStar P).trans ((sICapStar_le_min_mi P).trans (min_le_left _ _))))

lemma uIZCapWedge_nonneg {S Y Z : Type*} [Fintype S] [Finite Y] [Fintype Z]
    (P : PMF (S × Y × Z)) : 0 ≤ uIZCapWedge P := by
  let _ := Fintype.ofFinite Y
  exact sub_nonneg.2 ((sICapWedge_le_sICapGH P).trans
    ((sICapGH_le_sICapStar P).trans ((sICapStar_le_min_mi P).trans (min_le_right _ _))))

/-- Ordering hierarchy: `0 ≤ SI_∩^∧ ≤ SI_∩^GH ≤ SI_∩^* ≤ min(I(S; Y), I(S; Z))`. -/
theorem sICap_hierarchy {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) :
    0 ≤ sICapWedge P ∧ sICapWedge P ≤ sICapGH P ∧ sICapGH P ≤ sICapStar P ∧
      sICapStar P ≤ min (miSY P) (miSZ P) :=
  ⟨sICapWedge_nonneg P, sICapWedge_le_sICapGH P, sICapGH_le_sICapStar P, sICapStar_le_min_mi P⟩

/-- Bundled Kolchinsky common-information bivariate decomposition `I_∩^*`. -/
def pidCapStar (S Y Z : Type*) [Fintype S] [Fintype Y] [Fintype Z] : BivariatePID S Y Z where
  sI := sICapStar
  cI := cICapStar
  uIY := uIYCapStar
  uIZ := uIZCapStar

theorem isBivariatePID_capStar (S Y Z : Type*) [Fintype S] [Fintype Y] [Fintype Z] :
    IsBivariatePID S Y Z sICapStar cICapStar uIYCapStar uIZCapStar :=
  isBivariatePID_of_sI sICapStar

end KolchinskyStar

end Papers.arxiv_2204_10982
