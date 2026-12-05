module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Rauh, Pradeep Kr. Banerjee,
   Eckehard Olbrich, Guido Montúfar, and Jürgen Jost, "Continuity and Additivity Properties
   of Information Decompositions", arXiv:2204.10982 (v1), https://arxiv.org/abs/2204.10982.
   Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10982.CommonInfoMeasures
public import Papers.arxiv_2204_10982.CommonInfoStar
public import Papers.arxiv_2204_10982.RedundantInfo

/-!
# Discontinuity Counterexamples for $I_{\red}$ and $I_\cap$ Measures

Formalizes the discontinuity results and explicit counterexamples from Section 3 of
`arXiv:2204.10982v1`:

- **Lemma 2 & Example 3**:
  `not_continuous_sIRed` via `example3Dist`.
- **Lemma 4 & Example 5 (`\eqref{eq:consistency_Icap}`)**:
  `not_continuous_sICapStar`, `not_continuous_sICapWedge`, `not_continuous_sICapGH`, and
  `not_continuous_sICapStar_gacsKorner` via `example5Dist` and `gacsKornerFamily`.

## Main declarations

- `example3Dist`, `sIRed_example3Dist_eq_miSY`, `sIRed_example3Dist_zero_lt_miSY`,
  `not_continuous_sIRed`.
- `example5Dist`, `sICapStar_example5Dist_zero_pos`, `sICapStar_example5Dist_eq_zero`,
  `not_continuous_sICapStar`.
- `gacsKornerFamily`, `not_continuous_sICapWedge`, `not_continuous_sICapGH`,
  `not_continuous_sICapStar_gacsKorner`.

## Source correspondence

- `CAD-PID.tex` (Section 3, Lemmas 2 & 4, Examples 3 & 5).

## Formalization Notes

- None in this module.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set InformationTheory

namespace Papers.arxiv_2204_10982

section DiscontinuityCounterexamples

/-- Marginal `(S, Y)` weight table for the `I_red` discontinuity family `P_a`. -/
def example3SY (a : ℝ) (x : Fin 2 × Fin 3) : ℝ :=
  if x.1 = 1 ∧ x.2 = 0 then a / 2
  else if x.1 = 1 ∧ x.2 = 1 then 1 / 2 - a / 2
  else if x.1 = 0 ∧ x.2 = 1 then 1 / 4
  else if x.1 = 0 ∧ x.2 = 2 then 1 / 4
  else 0

/-- Marginal `(S, Z)` weight table for the `I_red` discontinuity family `P_a`. -/
def example3SZ (a : ℝ) (x : Fin 2 × Fin 3) : ℝ :=
  if x.1 = 0 ∧ x.2 = 0 then a / 2
  else if x.1 = 0 ∧ x.2 = 1 then 1 / 2 - a / 2
  else if x.1 = 1 ∧ x.2 = 1 then 1 / 4
  else if x.1 = 1 ∧ x.2 = 2 then 1 / 4
  else 0

lemma example3SY_nonneg {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (x : Fin 2 × Fin 3) :
    0 ≤ example3SY a x := by
  rcases x with ⟨s, y⟩
  fin_cases s <;> fin_cases y <;> simp [example3SY] <;> linarith

lemma example3SZ_nonneg {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (x : Fin 2 × Fin 3) :
    0 ≤ example3SZ a x := by
  rcases x with ⟨s, z⟩
  fin_cases s <;> fin_cases z <;> simp [example3SZ] <;> linarith

lemma sum_example3SY_z (a : ℝ) (s : Fin 2) :
    ∑ y : Fin 3, example3SY a (s, y) = 1 / 2 := by
  fin_cases s <;> simp [Fin.sum_univ_three, example3SY]; ring

lemma sum_example3SZ_y (a : ℝ) (s : Fin 2) :
    ∑ z : Fin 3, example3SZ a (s, z) = 1 / 2 := by
  fin_cases s <;> simp [Fin.sum_univ_three, example3SZ]; ring

/-- Family of joint distributions `P_a` on `Fin 2 × Fin 3 × Fin 3` for `a ∈ [0, 1]`
demonstrating discontinuity of `SI_red` at `a = 0`. -/
def example3Dist (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : PMF (Fin 2 × Fin 3 × Fin 3) :=
  pmfOfReal (fun x : Fin 2 × Fin 3 × Fin 3 ↦
      2 * example3SY a (x.1, x.2.1) * example3SZ a (x.1, x.2.2))
    (fun x ↦ mul_nonneg (mul_nonneg (by norm_num) (example3SY_nonneg ha0 ha1 _))
      (example3SZ_nonneg ha0 ha1 _))
    (by
      simp [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
        example3SY, example3SZ]
      ring)

@[simp, grind =]
lemma prob_example3Dist (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (s : Fin 2) (y z : Fin 3) :
    prob (example3Dist a ha0 ha1) (s, y, z) =
      2 * example3SY a (s, y) * example3SZ a (s, z) :=
  prob_pmfOfReal _ _ _ (s, y, z)

private lemma prob_margSY_example3Dist (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (s : Fin 2) (y : Fin 3) :
    prob (margSY (example3Dist a ha0 ha1)) (s, y) = example3SY a (s, y) := by
  rw [prob_margSY]
  simp_rw [prob_example3Dist, mul_assoc, ← Finset.mul_sum, sum_example3SZ_y]
  ring

private lemma prob_margSZ_example3Dist (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (s : Fin 2) (z : Fin 3) :
    prob (margSZ (example3Dist a ha0 ha1)) (s, z) = example3SZ a (s, z) := by
  rw [prob_margSZ, Fin.sum_univ_three]
  simp_rw [prob_example3Dist, example3SY]
  fin_cases s <;> fin_cases z <;> simp [example3SZ] <;> ring

private lemma prob_margS_example3Dist (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (s : Fin 2) :
    prob (margS (example3Dist a ha0 ha1)) s = 1 / 2 := by
  rw [← margSY_fst, prob_map_fst]
  simp_rw [prob_margSY_example3Dist, sum_example3SY_z]

private lemma prob_margY_example3Dist (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (y : Fin 3) :
    prob (margY (example3Dist a ha0 ha1)) y = ∑ s : Fin 2, example3SY a (s, y) := by
  rw [← margSY_snd, prob_map_snd]
  exact Finset.sum_congr rfl fun s _ ↦ prob_margSY_example3Dist a ha0 ha1 s y

private lemma prob_margZ_example3Dist (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (z : Fin 3) :
    prob (margZ (example3Dist a ha0 ha1)) z = ∑ s : Fin 2, example3SZ a (s, z) := by
  rw [← margSZ_snd, prob_map_snd]
  exact Finset.sum_congr rfl fun s _ ↦ prob_margSZ_example3Dist a ha0 ha1 s z

private lemma swapYZ_example3Dist_eq_mapS (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    swapYZ (example3Dist a ha0 ha1) =
      (example3Dist a ha0 ha1).map (fun x : Fin 2 × Fin 3 × Fin 3 ↦ (1 - x.1, x.2.1, x.2.2)) := by
  refine pmf_ext_prob fun ⟨s, y, z⟩ ↦ ?_
  rw [prob_swapYZ, prob_example3Dist]
  have hmap : prob ((example3Dist a ha0 ha1).map
      (fun x : Fin 2 × Fin 3 × Fin 3 ↦ (1 - x.1, x.2.1, x.2.2))) (s, y, z) =
      prob (example3Dist a ha0 ha1) (1 - s, y, z) := by
    rw [prob_map, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Prod.mk.injEq, ite_and]
    fin_cases s <;> simp [Fin.sum_univ_two]
  rw [hmap, prob_example3Dist]
  fin_cases s <;> fin_cases y <;> fin_cases z <;> simp [example3SY, example3SZ] <;> ring

private lemma iSZY_example3Dist_eq_iSYZ (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    iSZY (example3Dist a ha0 ha1) = iSYZ (example3Dist a ha0 ha1) := by
  let eS : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  have heS2 : ∀ s : Fin 2, eS (eS s) = s := fun s ↦ by fin_cases s <;> rfl
  have hmap_eS : ∀ (R : PMF (Fin 2)) (s : Fin 2), prob (R.map eS) s = prob R (eS s) := fun R s ↦ by
    rw [prob_map, Fin.sum_univ_two]
    fin_cases s <;> simp [eS]
  let P := example3Dist a ha0 ha1
  have hprob_swap : ∀ s : Fin 2, ∀ y z : Fin 3,
      prob (swapYZ P) (s, y, z) = prob P (eS s, y, z) := fun s y z ↦ by
    rw [prob_swapYZ, prob_example3Dist, prob_example3Dist]
    fin_cases s <;> fin_cases y <;> fin_cases z <;> simp [eS, example3SY, example3SZ] <;> ring
  have hmY : margY (swapYZ P) = margY P := by
    refine pmf_ext_prob fun y ↦ ?_
    rw [prob_margY, prob_margY]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp_rw [hprob_swap]
    exact eS.sum_comp (fun s : Fin 2 ↦ prob P (s, y, z))
  have hmZ : margZ (swapYZ P) = margZ P := by
    refine pmf_ext_prob fun z ↦ ?_
    rw [prob_margZ, prob_margZ]
    simp_rw [hprob_swap]
    exact eS.sum_comp (fun s : Fin 2 ↦ ∑ y : Fin 3, prob P (s, y, z))
  have hmS : ∀ s : Fin 2, prob (margS (swapYZ P)) s = prob (margS P) (eS s) := fun s ↦ by
    rw [margS_swapYZ, prob_margS_example3Dist, prob_margS_example3Dist]
  have hmSY : ∀ s : Fin 2, ∀ y : Fin 3,
      prob (margSY (swapYZ P)) (s, y) = prob (margSY P) (eS s, y) := fun s y ↦ by
    rw [margSY_swapYZ, prob_margSZ_example3Dist, prob_margSY_example3Dist]
    fin_cases s <;> fin_cases y <;> simp [eS, example3SY, example3SZ]
  have hmSZ : ∀ s : Fin 2, ∀ z : Fin 3,
      prob (margSZ (swapYZ P)) (s, z) = prob (margSZ P) (eS s, z) := fun s z ↦ by
    rw [margSZ_swapYZ, prob_margSY_example3Dist, prob_margSZ_example3Dist]
    fin_cases s <;> fin_cases z <;> simp [eS, example3SY, example3SZ]
  have hconv : ∀ Q : PMF (Fin 2), Q ∈ convCondZ P ↔ Q.map eS ∈ convCondZ (swapYZ P) := by
    intro Q
    refine ⟨?_, ?_⟩
    · rintro ⟨w, hw0, hw1, hwz, hQ⟩
      refine ⟨w, hw0, hw1, fun z hz ↦ hwz z (by simpa [hmZ] using hz), fun s ↦ ?_⟩
      rw [hmap_eS, hQ (eS s)]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [hmSZ s z, hmZ]
    · rintro ⟨w, hw0, hw1, hwz, hQ⟩
      refine ⟨w, hw0, hw1, fun z hz ↦ hwz z (by simpa [hmZ] using hz), fun s ↦ ?_⟩
      rw [← heS2 s, ← hmap_eS Q (eS s), heS2 s, hQ (eS s)]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [hmSZ (eS s) z, heS2, hmZ]
  rw [iSZY_def, iSYZ_def, iSYZ_def]
  change ∑ y : Fin 3, prob (margY (swapYZ P)) y * iSArrowY (swapYZ P) y =
    ∑ y : Fin 3, prob (margY P) y * iSArrowY P y
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [iSArrowY_def, iSArrowY_def]
  by_cases hy : 0 < prob (margY P) y
  · have hy' : 0 < prob (margY (swapYZ P)) y := by rwa [hmY]
    simp only [hy, hmY, ↓reduceDIte]
    refine congrArg (prob (margY P) y * ·) (congrArg₂ (· - ·) ?_ ?_)
    · rw [klDivReal_def, klDivReal_def]
      calc ∑ s : Fin 2, prob (condSgivenY (swapYZ P) y hy') s *
              Real.log (prob (condSgivenY (swapYZ P) y hy') s / prob (margS (swapYZ P)) s)
          = ∑ s : Fin 2, prob (condSgivenY P y hy) (eS s) *
              Real.log (prob (condSgivenY P y hy) (eS s) / prob (margS P) (eS s)) := by
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [prob_condSgivenY, prob_condSgivenY, hmSY, hmS, hmY]
        _ = ∑ s : Fin 2, prob (condSgivenY P y hy) s *
              Real.log (prob (condSgivenY P y hy) s / prob (margS P) s) :=
              eS.sum_comp fun s ↦ prob (condSgivenY P y hy) s *
                Real.log (prob (condSgivenY P y hy) s / prob (margS P) s)
    · rw [projDivSYZ_def, projDivSYZ_def]
      congr 1
      ext d
      refine ⟨?_, ?_⟩
      · rintro ⟨Q, hQconv, hQac, rfl⟩
        let Q' := Q.map eS
        have hQ'map : Q'.map eS = Q := by
          dsimp [Q']
          rw [PMF.map_comp]
          have hid : (eS ∘ eS) = id := funext heS2
          rw [hid]
          exact PMF.map_id Q
        refine ⟨Q', (hconv Q').2 (hQ'map ▸ hQconv), fun s hQs ↦ ?_, ?_⟩
        · have hmapQ : prob Q (eS s) = prob Q' s := (hmap_eS Q s).symm
          rw [← hmapQ] at hQs
          have h1 := hQac (eS s) hQs
          rw [prob_condSgivenY, hmSY, hmY, heS2] at h1
          rw [prob_condSgivenY]
          exact h1
        · rw [klDivReal_def, klDivReal_def]
          calc ∑ s : Fin 2, prob (condSgivenY (swapYZ P) y hy') s *
                  Real.log (prob (condSgivenY (swapYZ P) y hy') s / prob Q s)
              = ∑ s : Fin 2, prob (condSgivenY P y hy) (eS s) *
                  Real.log (prob (condSgivenY P y hy) (eS s) / prob Q' (eS s)) := by
                  refine Finset.sum_congr rfl fun s _ ↦ ?_
                  have hmapQ : prob Q' (eS s) = prob Q s := by
                    dsimp [Q']
                    rw [hmap_eS, heS2]
                  rw [prob_condSgivenY, prob_condSgivenY, hmSY, hmY, hmapQ]
            _ = ∑ s : Fin 2, prob (condSgivenY P y hy) s *
                  Real.log (prob (condSgivenY P y hy) s / prob Q' s) :=
                  eS.sum_comp fun s ↦ prob (condSgivenY P y hy) s *
                    Real.log (prob (condSgivenY P y hy) s / prob Q' s)
      · rintro ⟨Q, hQconv, hQac, rfl⟩
        refine ⟨Q.map eS, (hconv Q).1 hQconv, fun s hQs ↦ ?_, ?_⟩
        · rw [hmap_eS] at hQs
          rw [prob_condSgivenY, hmSY, hmY, ← prob_condSgivenY P y hy (eS s)]
          exact hQac (eS s) hQs
        · rw [klDivReal_def, klDivReal_def]
          symm
          calc ∑ s : Fin 2, prob (condSgivenY (swapYZ P) y hy') s *
                  Real.log (prob (condSgivenY (swapYZ P) y hy') s / prob (Q.map eS) s)
              = ∑ s : Fin 2, prob (condSgivenY P y hy) (eS s) *
                  Real.log (prob (condSgivenY P y hy) (eS s) / prob Q (eS s)) := by
                  refine Finset.sum_congr rfl fun s _ ↦ ?_
                  rw [prob_condSgivenY, prob_condSgivenY, hmSY, hmY, hmap_eS]
            _ = ∑ s : Fin 2, prob (condSgivenY P y hy) s *
                  Real.log (prob (condSgivenY P y hy) s / prob Q s) :=
                  eS.sum_comp fun s ↦ prob (condSgivenY P y hy) s *
                    Real.log (prob (condSgivenY P y hy) s / prob Q s)
  · have hy' : ¬ 0 < prob (margY (swapYZ P)) y := by rwa [hmY]
    simp only [hy, ↓reduceDIte, hmY, mul_zero]

/-- For `0 < a ≤ 1` in `example3Dist`, `SI_red(P_a) = I_{P_a}(S; Y)`. -/
theorem sIRed_example3Dist_eq_miSY {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    sIRed (example3Dist a ha0.le ha1) = miSY (example3Dist a ha0.le ha1) := by
  let P := example3Dist a ha0.le ha1
  have hproj0 : ∀ y : Fin 3, ∀ hy : 0 < prob (margY P) y, projDivSYZ P y hy = 0 := by
    intro y hy
    let q := condSgivenY P y hy
    let w : Fin 3 → ℝ := fun z ↦
      if z = 0 then prob q 0 else if z = 2 then prob q 1 else 0
    have hw0 : ∀ z, 0 ≤ w z := fun z ↦ by
      fin_cases z <;> simp [w, prob_nonneg]
    have hw1 : ∑ z : Fin 3, w z = 1 := by
      simp [Fin.sum_univ_three, w, ← Fin.sum_univ_two, sum_prob_eq_one]
    have hwz : ∀ z, prob (margZ P) z = 0 → w z = 0 := fun z hz ↦ by
      rw [prob_margZ_example3Dist, Fin.sum_univ_two] at hz
      fin_cases z <;> simp [example3SZ] at hz <;> linarith
    have hq_conv : q ∈ convCondZ P := by
      refine ⟨w, hw0, hw1, hwz, fun s ↦ ?_⟩
      rw [Fin.sum_univ_three]
      have hz0 : prob (margZ P) 0 = a / 2 := by
        rw [prob_margZ_example3Dist, Fin.sum_univ_two]; simp [example3SZ]
      have hz2 : prob (margZ P) 2 = 1 / 4 := by
        rw [prob_margZ_example3Dist, Fin.sum_univ_two]; simp [example3SZ]
      have hsz00 : prob (margSZ P) (0, 0) = a / 2 := prob_margSZ_example3Dist _ _ _ 0 0
      have hsz10 : prob (margSZ P) (1, 0) = 0 := prob_margSZ_example3Dist _ _ _ 1 0
      have hsz02 : prob (margSZ P) (0, 2) = 0 := prob_margSZ_example3Dist _ _ _ 0 2
      have hsz12 : prob (margSZ P) (1, 2) = 1 / 4 := prob_margSZ_example3Dist _ _ _ 1 2
      fin_cases s
      · simp [w, hz0, hz2, hsz00, hsz02, ha0.ne']
      · simp [w, hz0, hz2, hsz10, hsz12]
    have hle : projDivSYZ P y hy ≤ klDivReal q q :=
      projDivSYZ_le_klDivReal P y hy hq_conv fun _ h ↦ h
    rw [klDivReal_self] at hle
    exact le_antisymm hle (projDivSYZ_nonneg P y hy)
  have hdelta0 : deltaRedY P = 0 := by
    rw [deltaRedY_eq_sum]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    split_ifs with hy
    · rw [hproj0 y hy, mul_zero]
    · rfl
  have hiSYZ_eq : iSYZ P = miSY P := by
    have h := deltaRedY_def P
    linarith
  rw [sIRed_def, iSZY_example3Dist_eq_iSYZ, hiSYZ_eq, min_self]

/-- At `a = 0` in `example3Dist`, `SI_red(P_0) < I_{P_0}(S; Y)`. -/
theorem sIRed_example3Dist_zero_lt_miSY :
    sIRed (example3Dist 0 le_rfl zero_le_one) < miSY (example3Dist 0 le_rfl zero_le_one) := by
  let P := example3Dist 0 le_rfl zero_le_one
  have hy2 : 0 < prob (margY P) 2 := by
    rw [prob_margY_example3Dist, Fin.sum_univ_two]
    simp [example3SY]
  have hproj_lb : Real.log (3 / 2 : ℝ) ≤ projDivSYZ P 2 hy2 := by
    rw [projDivSYZ_def]
    refine le_csInf ⟨klDivReal (condSgivenY P 2 hy2) (margS P),
      ⟨margS P, margS_mem_convCondZ P, margS_ac_condSgivenY P 2 hy2, rfl⟩⟩ ?_
    rintro d ⟨Q, ⟨w, hw0, hw1, hwz, hQ⟩, hQac, rfl⟩
    have hz0 : prob (margZ P) 0 = 0 := by
      rw [prob_margZ_example3Dist, Fin.sum_univ_two]; simp [example3SZ]
    have hz1 : prob (margZ P) 1 = 3 / 4 := by
      rw [prob_margZ_example3Dist, Fin.sum_univ_two]; simp [example3SZ]; norm_num
    have hz2 : prob (margZ P) 2 = 1 / 4 := by
      rw [prob_margZ_example3Dist, Fin.sum_univ_two]; simp [example3SZ]
    have hw0_eq : w 0 = 0 := hwz 0 hz0
    have hsum12 : w 1 + w 2 = 1 := by
      have htot := hw1
      rw [Fin.sum_univ_three, hw0_eq, zero_add] at htot
      exact htot
    have hQ0_le : prob Q 0 ≤ 2 / 3 := by
      rw [hQ 0, Fin.sum_univ_three, hw0_eq, zero_mul, zero_add,
        prob_margSZ_example3Dist, prob_margSZ_example3Dist, hz1, hz2]
      simp [example3SZ]
      have hw1_le : w 1 ≤ 1 := by linarith [hw0 2]
      linarith
    have hq0_eq : prob (condSgivenY P 2 hy2) 0 = 1 := by
      rw [prob_condSgivenY, prob_margSY_example3Dist, prob_margY_example3Dist, Fin.sum_univ_two]
      simp [example3SY]
    have hq1_eq : prob (condSgivenY P 2 hy2) 1 = 0 := by
      rw [prob_condSgivenY, prob_margSY_example3Dist]
      simp [example3SY]
    have hQ0_pos : 0 < prob Q 0 := by
      by_contra hle
      push Not at hle
      have hQ00 : prob Q 0 = 0 := le_antisymm hle (prob_nonneg Q 0)
      have h := hQac 0 hQ00
      linarith
    rw [klDivReal_def, Fin.sum_univ_two, hq0_eq, hq1_eq, zero_mul, add_zero, one_mul]
    have hdiv : (3 / 2 : ℝ) ≤ 1 / prob Q 0 := by
      rw [le_div_iff₀ hQ0_pos]
      linarith
    exact Real.log_le_log (by norm_num) hdiv
  have hdelta_pos : 0 < deltaRedY P := by
    rw [deltaRedY_eq_sum]
    have hterm2 : 0 < prob (margY P) 2 * projDivSYZ P 2 hy2 :=
      mul_pos hy2 (lt_of_lt_of_le (Real.log_pos (by norm_num)) hproj_lb)
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun y : Fin 3 ↦
      if hy : 0 < prob (margY P) y then prob (margY P) y * projDivSYZ P y hy else 0)
      (fun y _ ↦ ?_) (Finset.mem_univ 2))
    · simp only [hy2, ↓reduceDIte]
      exact hterm2
    · split_ifs with hy
      · exact mul_nonneg hy.le (projDivSYZ_nonneg P y hy)
      · exact le_rfl
  have hiSYZ_lt : iSYZ P < miSY P := by
    have h := deltaRedY_def P
    linarith
  exact (min_le_left _ _).trans_lt hiSYZ_lt

/-- Shared information `SI_red` is not continuous on `PMF (Fin 2 × Fin 3 × Fin 3)`. -/
theorem not_continuous_sIRed :
    ¬ Continuous (sIRed (S := Fin 2) (Y := Fin 3) (Z := Fin 3)) := by
  intro hcont
  let u : ℕ → PMF (Fin 2 × Fin 3 × Fin 3) := fun n ↦
    example3Dist (1 / (n + 1 : ℝ)) (by positivity)
      (div_le_one_of_le₀ (by linarith) (by positivity))
  let P₀ : PMF (Fin 2 × Fin 3 × Fin 3) := example3Dist 0 le_rfl zero_le_one
  have hu_lim : Tendsto u atTop (𝓝 P₀) := by
    rw [tendsto_iff_forall_prob_tendsto]
    intro ⟨s, y, z⟩
    simp_rw [u, P₀, prob_example3Dist]
    have ha_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hSY : Tendsto (fun n : ℕ ↦ example3SY (1 / (n + 1 : ℝ)) (s, y)) atTop
        (𝓝 (example3SY 0 (s, y))) := by
      fin_cases s <;> fin_cases y <;> simp only [example3SY]
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
      · simpa using ha_lim.div_const 2
      · simpa using tendsto_const_nhds.sub (ha_lim.div_const 2)
      · exact tendsto_const_nhds
    have hSZ : Tendsto (fun n : ℕ ↦ example3SZ (1 / (n + 1 : ℝ)) (s, z)) atTop
        (𝓝 (example3SZ 0 (s, z))) := by
      fin_cases s <;> fin_cases z <;> simp only [example3SZ]
      · simpa using ha_lim.div_const 2
      · simpa using tendsto_const_nhds.sub (ha_lim.div_const 2)
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
    exact (tendsto_const_nhds.mul hSY).mul hSZ
  have hsI_lim : Tendsto (fun n ↦ sIRed (u n)) atTop (𝓝 (sIRed P₀)) :=
    hcont.continuousAt.tendsto.comp hu_lim
  have hmi_lim : Tendsto (fun n ↦ miSY (u n)) atTop (𝓝 (miSY P₀)) :=
    continuous_miSY.continuousAt.tendsto.comp hu_lim
  have heq_n : ∀ n : ℕ, sIRed (u n) = miSY (u n) := fun n ↦
    sIRed_example3Dist_eq_miSY (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
  have hsI_eq : sIRed P₀ = miSY P₀ :=
    tendsto_nhds_unique hsI_lim (hmi_lim.congr fun n ↦ (heq_n n).symm)
  exact sIRed_example3Dist_zero_lt_miSY.ne hsI_eq

/-- Marginal `(S, Y)` weight table for the `SI_∩^*` constant-support discontinuity family. -/
def example5SY (a : ℝ) (x : Fin 3 × Fin 2) : ℝ :=
  if x.1 = 0 ∧ x.2 = 0 then 1 / 3
  else if x.1 = 1 ∧ x.2 = 0 then 1 / 6 - a / 6
  else if x.1 = 1 ∧ x.2 = 1 then 1 / 6 + a / 6
  else if x.1 = 2 ∧ x.2 = 1 then 1 / 3
  else 0

/-- Marginal `(S, Z)` weight table for the `SI_∩^*` constant-support discontinuity family. -/
def example5SZ (x : Fin 3 × Fin 2) : ℝ :=
  if x.1 = 0 ∧ x.2 = 0 then 1 / 3
  else if x.1 = 1 ∧ x.2 = 0 then 1 / 6
  else if x.1 = 1 ∧ x.2 = 1 then 1 / 6
  else if x.1 = 2 ∧ x.2 = 1 then 1 / 3
  else 0

lemma example5SY_nonneg {a : ℝ} (ha0 : -1 ≤ a) (ha1 : a ≤ 1) (x : Fin 3 × Fin 2) :
    0 ≤ example5SY a x := by
  rcases x with ⟨s, y⟩
  fin_cases s <;> fin_cases y <;> simp [example5SY] <;> linarith

lemma example5SZ_nonneg (x : Fin 3 × Fin 2) : 0 ≤ example5SZ x := by
  rcases x with ⟨s, z⟩
  fin_cases s <;> fin_cases z <;> simp [example5SZ]

lemma sum_example5SY_y (a : ℝ) (s : Fin 3) :
    ∑ y : Fin 2, example5SY a (s, y) = 1 / 3 := by
  fin_cases s <;> simp [Fin.sum_univ_two, example5SY]; ring

lemma sum_example5SZ_z (s : Fin 3) :
    ∑ z : Fin 2, example5SZ (s, z) = 1 / 3 := by
  fin_cases s <;> simp [Fin.sum_univ_two, example5SZ]; ring

/-- Constant-support family `P_a` on `Fin 3 × Fin 2 × Fin 2` for `a ∈ [-1, 1]`
demonstrating discontinuity of `SI_∩^*` at `a = 0`. -/
def example5Dist (a : ℝ) (ha0 : -1 ≤ a) (ha1 : a ≤ 1) : PMF (Fin 3 × Fin 2 × Fin 2) :=
  pmfOfReal (fun x : Fin 3 × Fin 2 × Fin 2 ↦
      3 * example5SY a (x.1, x.2.1) * example5SZ (x.1, x.2.2))
    (fun x ↦ mul_nonneg (mul_nonneg (by norm_num) (example5SY_nonneg ha0 ha1 _))
      (example5SZ_nonneg _))
    (by
      simp_rw [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
        example5SY, example5SZ]
      norm_num
      ring)

@[simp, grind =]
lemma prob_example5Dist (a : ℝ) (ha0 : -1 ≤ a) (ha1 : a ≤ 1) (s : Fin 3) (y z : Fin 2) :
    prob (example5Dist a ha0 ha1) (s, y, z) =
      3 * example5SY a (s, y) * example5SZ (s, z) :=
  prob_pmfOfReal _ _ _ (s, y, z)

private lemma prob_margSY_example5Dist (a : ℝ) (ha0 : -1 ≤ a) (ha1 : a ≤ 1)
    (s : Fin 3) (y : Fin 2) :
    prob (margSY (example5Dist a ha0 ha1)) (s, y) = example5SY a (s, y) := by
  rw [prob_margSY]
  simp_rw [prob_example5Dist, mul_assoc, ← Finset.mul_sum, sum_example5SZ_z]
  ring

private lemma prob_margSZ_example5Dist (a : ℝ) (ha0 : -1 ≤ a) (ha1 : a ≤ 1)
    (s : Fin 3) (z : Fin 2) :
    prob (margSZ (example5Dist a ha0 ha1)) (s, z) = example5SZ (s, z) := by
  rw [prob_margSZ, Fin.sum_univ_two]
  simp_rw [prob_example5Dist, example5SY]
  fin_cases s <;> fin_cases z <;> simp [example5SZ] <;> ring

private lemma mutualInfo_prod_pmf {A B : Type*} [Fintype A] [Fintype B]
    (p : PMF A) (q : PMF B) : mutualInfo (p.prod q) = 0 := by
  rw [mutualInfo_eq_klDiv_prod, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  have hpab : ∀ a' b', prob (p.prod q) (a', b') = prob p a' * prob q b' := fun a' b' ↦ by
    rw [prob_def, prob_def, prob_def, PMF.prod_apply, ENNReal.toReal_mul]
  have hfst : prob ((p.prod q).map Prod.fst) a = prob p a := by
    rw [prob_map_fst]
    simp_rw [hpab a, ← Finset.mul_sum, sum_prob_eq_one, mul_one]
  have hsnd : prob ((p.prod q).map Prod.snd) b = prob q b := by
    rw [prob_map_snd]
    simp_rw [hpab _ b, ← Finset.sum_mul, sum_prob_eq_one, one_mul]
  rw [hpab a b, hfst, hsnd]
  by_cases ha : prob p a = 0
  · simp [ha]
  · by_cases hb : prob q b = 0
    · simp [hb]
    · rw [div_self (mul_ne_zero ha hb), Real.log_one, mul_zero]

/-- At `a = 0` in `example5Dist`, `SI_∩^*(P_0) > 0`. -/
theorem sICapStar_example5Dist_zero_pos :
    0 < sICapStar (example5Dist 0 (by norm_num) (by norm_num)) := by
  set P₀ := example5Dist 0 (by norm_num) (by norm_num)
  have hstar : IsCommonStar P₀ (fun y : Fin 2 ↦ PMF.pure y) (fun z : Fin 2 ↦ PMF.pure z) := by
    intro s q
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp_rw [P₀, prob_margSY_example5Dist, prob_margSZ_example5Dist, prob_def, PMF.pure_apply]
    fin_cases s <;> fin_cases q <;> simp [example5SY, example5SZ]
  have hjoint : commonStarJointSQ P₀ (fun y : Fin 2 ↦ PMF.pure y) = margSY P₀ := by
    refine pmf_ext_prob fun ⟨s, y⟩ ↦ ?_
    rw [prob_commonStarJointSQ]
    simp_rw [P₀, prob_margSY_example5Dist, Fin.sum_univ_two, prob_def, PMF.pure_apply]
    fin_cases s <;> fin_cases y <;> simp
  have hmi_eq : mutualInfo (margSY P₀) = (2 / 3 : ℝ) * Real.log 2 := by
    rw [mutualInfo_eq_klDiv_prod, Fintype.sum_prod_type]
    have hfst : ∀ s : Fin 3, prob ((margSY P₀).map Prod.fst) s = 1 / 3 := fun s ↦ by
      rw [prob_map_fst, Fin.sum_univ_two]
      simp_rw [P₀, prob_margSY_example5Dist]
      fin_cases s <;> simp [example5SY]
      norm_num
    have hsnd : ∀ y : Fin 2, prob ((margSY P₀).map Prod.snd) y = 1 / 2 := fun y ↦ by
      rw [prob_map_snd, Fin.sum_univ_three]
      simp_rw [P₀, prob_margSY_example5Dist]
      fin_cases y <;> simp [example5SY] <;> norm_num
    simp_rw [Fin.sum_univ_three, Fin.sum_univ_two, hfst, hsnd, P₀, prob_margSY_example5Dist]
    simp [example5SY]
    norm_num
    ring
  have hle : mutualInfo (commonStarJointSQ P₀ (fun y : Fin 2 ↦ PMF.pure y)) ≤ sICapStar P₀ :=
    le_csSup (bddAbove_sICapStar P₀)
      ⟨Fin 2, inferInstance, fun y ↦ PMF.pure y, fun z ↦ PMF.pure z, hstar, rfl⟩
  rw [hjoint, hmi_eq] at hle
  have hpos : (0 : ℝ) < (2 / 3 : ℝ) * Real.log 2 :=
    mul_pos (by norm_num) (Real.log_pos (by norm_num))
  exact lt_of_lt_of_le hpos hle

/-- For all `a ∈ [-1, 1]` with `a ≠ 0` in `example5Dist`, `SI_∩^*(P_a) = 0`. -/
theorem sICapStar_example5Dist_eq_zero {a : ℝ} (ha0 : -1 ≤ a) (ha1 : a ≤ 1) (hane : a ≠ 0) :
    sICapStar (example5Dist a ha0 ha1) = 0 := by
  set P := example5Dist a ha0 ha1
  refine le_antisymm ?_ (sICapStar_nonneg P)
  refine csSup_le ⟨0, zero_mem_sICapStar_set P⟩ ?_
  rintro _ ⟨Q, _, lamY, lamZ, hstar, rfl⟩
  have hlam : ∀ q : Q, prob (lamY 0) q = prob (lamY 1) q := by
    intro q
    have hs0 := hstar 0 q
    have hs1 := hstar 1 q
    have hs2 := hstar 2 q
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hs0 hs1 hs2
    simp_rw [P, prob_margSY_example5Dist, prob_margSZ_example5Dist] at hs0 hs1 hs2
    simp only [example5SY, example5SZ, Fin.isValue, Fin.reduceEq, and_self, and_true, and_false,
      ↓reduceIte, zero_mul, add_zero, zero_add] at hs0 hs1 hs2
    have hZ0 : prob (lamZ 0) q = prob (lamY 0) q := by linarith
    have hZ1 : prob (lamZ 1) q = prob (lamY 1) q := by linarith
    rw [hZ0, hZ1] at hs1
    have hmul : (a / 6 : ℝ) * (prob (lamY 1) q - prob (lamY 0) q) = 0 := by linarith
    rcases mul_eq_zero.1 hmul with ha6 | hdiff
    · exact absurd (by linarith : a = 0) hane
    · linarith
  have hjoint : commonStarJointSQ P lamY = (margS P).prod (lamY 0) := by
    refine pmf_ext_prob fun ⟨s, q⟩ ↦ ?_
    rw [prob_commonStarJointSQ, prob_def, PMF.prod_apply, ENNReal.toReal_mul, ← prob_def,
      ← prob_def, Fin.sum_univ_two]
    simp_rw [P, prob_margSY_example5Dist, hlam q, ← add_mul]
    have hs_eq : prob (margS P) s = 1 / 3 := by
      rw [← margSY_fst, prob_map_fst]
      simp_rw [P, prob_margSY_example5Dist]
      exact sum_example5SY_y a s
    have hsum := sum_example5SY_y a s
    rw [Fin.sum_univ_two] at hsum
    rw [hsum, hs_eq]
  rw [hjoint, mutualInfo_prod_pmf]

/-- Shared information `SI_∩^*` is not continuous on `PMF (Fin 3 × Fin 2 × Fin 2)`, even
along constant-support sequences. -/
theorem not_continuous_sICapStar :
    ¬ Continuous (sICapStar (S := Fin 3) (Y := Fin 2) (Z := Fin 2)) := by
  intro hcont
  let u : ℕ → PMF (Fin 3 × Fin 2 × Fin 2) := fun n ↦
    example5Dist (1 / (n + 1 : ℝ)) (by linarith [show (0 : ℝ) ≤ 1 / (n + 1 : ℝ) by positivity])
      (div_le_one_of_le₀ (by linarith) (by positivity))
  let P₀ : PMF (Fin 3 × Fin 2 × Fin 2) := example5Dist 0 (by norm_num) (by norm_num)
  have hu_lim : Tendsto u atTop (𝓝 P₀) := by
    rw [tendsto_iff_forall_prob_tendsto]
    intro ⟨s, y, z⟩
    simp_rw [u, P₀, prob_example5Dist]
    have ha_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hSY : Tendsto (fun n : ℕ ↦ example5SY (1 / (n + 1 : ℝ)) (s, y)) atTop
        (𝓝 (example5SY 0 (s, y))) := by
      fin_cases s <;> fin_cases y <;> simp only [example5SY]
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
      · simpa using tendsto_const_nhds.sub (ha_lim.div_const 6)
      · simpa using tendsto_const_nhds.add (ha_lim.div_const 6)
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
    exact (tendsto_const_nhds.mul hSY).mul tendsto_const_nhds
  have hsI_lim : Tendsto (fun n ↦ sICapStar (u n)) atTop (𝓝 (sICapStar P₀)) :=
    hcont.continuousAt.tendsto.comp hu_lim
  have hzero_n : ∀ n : ℕ, sICapStar (u n) = 0 := fun n ↦
    sICapStar_example5Dist_eq_zero _ _ (by positivity)
  have hsI_zero : sICapStar P₀ = 0 :=
    tendsto_nhds_unique hsI_lim (tendsto_const_nhds.congr fun n ↦ (hzero_n n).symm)
  exact sICapStar_example5Dist_zero_pos.ne' hsI_zero

/-- Joint probability weight table for the coupled Gács–Körner family. -/
def gkWeight (a : ℝ) (x : (Fin 2 × Fin 2) × Fin 2 × Fin 2) : ℝ :=
  if x.1.1 = x.2.1 ∧ x.1.2 = x.2.2 then
    if x.1.1 = x.1.2 then (1 - a) / 2 else a / 2
  else 0

lemma gkWeight_nonneg {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (x : (Fin 2 × Fin 2) × Fin 2 × Fin 2) : 0 ≤ gkWeight a x := by
  rcases x with ⟨⟨s₁, s₂⟩, y, z⟩
  fin_cases s₁ <;> fin_cases s₂ <;> fin_cases y <;> fin_cases z <;> simp [gkWeight] <;> linarith

/-- Coupled Gács–Körner family on `(Fin 2 × Fin 2) × Fin 2 × Fin 2` for `a ∈ [0, 1]`. -/
def gacsKornerFamily (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    PMF ((Fin 2 × Fin 2) × Fin 2 × Fin 2) :=
  pmfOfReal (gkWeight a) (gkWeight_nonneg ha0 ha1) (by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two, gkWeight]
    norm_num
    ring)

@[simp, grind =]
lemma prob_gacsKornerFamily (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (s₁ s₂ y z : Fin 2) :
    prob (gacsKornerFamily a ha0 ha1) ((s₁, s₂), y, z) = gkWeight a ((s₁, s₂), y, z) :=
  prob_pmfOfReal _ _ _ ((s₁, s₂), y, z)

lemma real_log_two_le_sICapWedge_gacsKornerFamily_zero :
    Real.log 2 ≤ sICapWedge (gacsKornerFamily 0 le_rfl zero_le_one) := by
  let P₀ := gacsKornerFamily 0 le_rfl zero_le_one
  have hdet : IsCommonDeterministic P₀ (id : Fin 2 → Fin 2) (id : Fin 2 → Fin 2) := by
    rintro ⟨s₁, s₂⟩ y z hp
    rw [prob_gacsKornerFamily, gkWeight] at hp
    split_ifs at hp with h1 h2
    · exact h1.1.symm.trans (h2.trans h1.2)
    · simp at hp
    · simp at hp
  have hmi : mutualInfo (P₀.map fun x : (Fin 2 × Fin 2) × Fin 2 × Fin 2 ↦ (x.1, x.2.1)) =
      Real.log 2 := by
    let J := P₀.map fun x : (Fin 2 × Fin 2) × Fin 2 × Fin 2 ↦ (x.1, x.2.1)
    have hJ : ∀ s₁ s₂ y : Fin 2, prob J ((s₁, s₂), y) =
        if s₁ = s₂ ∧ s₂ = y then 1 / 2 else 0 := fun s₁ s₂ y ↦ by
      rw [prob_map, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Prod.mk.injEq, ite_and]
      fin_cases s₁ <;> fin_cases s₂ <;> fin_cases y <;>
        simp [Fin.sum_univ_two, P₀, prob_gacsKornerFamily, gkWeight]
    have hfst : ∀ s₁ s₂ : Fin 2, prob (J.map Prod.fst) (s₁, s₂) =
        if s₁ = s₂ then 1 / 2 else 0 := fun s₁ s₂ ↦ by
      rw [prob_map_fst, Fin.sum_univ_two]
      fin_cases s₁ <;> fin_cases s₂ <;> simp [hJ]
    have hsnd : ∀ y : Fin 2, prob (J.map Prod.snd) y = 1 / 2 := fun y ↦ by
      rw [prob_map_snd, Fintype.sum_prod_type]
      simp_rw [Fin.sum_univ_two, hJ]
      fin_cases y <;> simp
    change mutualInfo J = Real.log 2
    rw [mutualInfo_eq_klDiv_prod]
    simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two, hJ, hfst, hsnd]
    simp
    norm_num
    ring
  exact hmi ▸ le_csSup (bddAbove_sICapWedge P₀)
    ⟨Fin 2, inferInstance, id, id, hdet, rfl⟩

lemma sICapStar_gacsKornerFamily_eq_zero {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    sICapStar (gacsKornerFamily a ha0.le ha1.le) = 0 := by
  set P := gacsKornerFamily a ha0.le ha1.le
  refine le_antisymm ?_ (sICapStar_nonneg P)
  refine csSup_le ⟨0, zero_mem_sICapStar_set P⟩ ?_
  rintro _ ⟨Q, _, lamY, lamZ, hstar, rfl⟩
  have hmargSY : ∀ s₁ s₂ y : Fin 2, prob (margSY P) ((s₁, s₂), y) =
      if s₁ = y then (if s₁ = s₂ then (1 - a) / 2 else a / 2) else 0 := fun s₁ s₂ y ↦ by
    rw [prob_margSY, Fin.sum_univ_two]
    fin_cases s₁ <;> fin_cases s₂ <;> fin_cases y <;>
      simp [P, prob_gacsKornerFamily, gkWeight]
  have hmargSZ : ∀ s₁ s₂ z : Fin 2, prob (margSZ P) ((s₁, s₂), z) =
      if s₂ = z then (if s₁ = s₂ then (1 - a) / 2 else a / 2) else 0 := fun s₁ s₂ z ↦ by
    rw [prob_margSZ, Fin.sum_univ_two]
    fin_cases s₁ <;> fin_cases s₂ <;> fin_cases z <;>
      simp [P, prob_gacsKornerFamily, gkWeight]
  have hlam : ∀ q : Q, prob (lamY 0) q = prob (lamY 1) q := by
    intro q
    have h00 := hstar (0, 0) q
    have h01 := hstar (0, 1) q
    have h10 := hstar (1, 0) q
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at h00 h01 h10
    simp_rw [hmargSY, hmargSZ] at h00 h01 h10
    simp at h00 h01 h10
    have h1 : prob (lamY 0) q = prob (lamZ 0) q := h00.resolve_right (by linarith)
    have h2 : prob (lamY 0) q = prob (lamZ 1) q := h01.resolve_right (by linarith)
    have h3 : prob (lamY 1) q = prob (lamZ 0) q := h10.resolve_right (by linarith)
    linarith
  have hjoint : commonStarJointSQ P lamY = (margS P).prod (lamY 0) := by
    refine pmf_ext_prob fun ⟨⟨s₁, s₂⟩, q⟩ ↦ ?_
    rw [prob_commonStarJointSQ, prob_def, PMF.prod_apply, ENNReal.toReal_mul, ← prob_def,
      ← prob_def, Fin.sum_univ_two]
    simp_rw [hmargSY, hlam q, ← add_mul]
    have hs_eq : prob (margS P) (s₁, s₂) = if s₁ = s₂ then (1 - a) / 2 else a / 2 := by
      rw [← margSY_fst, prob_map_fst, Fin.sum_univ_two]
      simp_rw [hmargSY]
      fin_cases s₁ <;> fin_cases s₂ <;> simp
    rw [hs_eq]
    fin_cases s₁ <;> fin_cases s₂ <;> simp
  rw [hjoint, mutualInfo_prod_pmf]

private lemma tendsto_gacsKornerFamily_zero :
    Tendsto
      (fun n : ℕ ↦ gacsKornerFamily (1 / (n + 2 : ℝ)) (by positivity)
        (div_le_one_of_le₀ (by linarith) (by positivity)))
      atTop (𝓝 (gacsKornerFamily 0 le_rfl zero_le_one)) := by
  rw [tendsto_iff_forall_prob_tendsto]
  intro ⟨⟨s₁, s₂⟩, y, z⟩
  simp_rw [prob_gacsKornerFamily, gkWeight]
  have ha_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  have ha_lim' : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 0) :=
    ha_lim.congr fun n ↦ by push_cast; ring_nf
  split_ifs
  · exact (tendsto_const_nhds.sub ha_lim').div_const (2 : ℝ)
  · exact ha_lim'.div_const (2 : ℝ)
  · exact tendsto_const_nhds

/-- Deterministic common information `SI_∩^∧` is not continuous. -/
theorem not_continuous_sICapWedge :
    ¬ Continuous (sICapWedge (S := Fin 2 × Fin 2) (Y := Fin 2) (Z := Fin 2)) := by
  intro hcont
  let P₀ : PMF ((Fin 2 × Fin 2) × Fin 2 × Fin 2) := gacsKornerFamily 0 le_rfl zero_le_one
  have hsI_lim := hcont.continuousAt.tendsto.comp tendsto_gacsKornerFamily_zero
  have hzero_n : ∀ n : ℕ, sICapWedge (gacsKornerFamily (1 / (n + 2 : ℝ)) (by positivity)
      (div_le_one_of_le₀ (by linarith) (by positivity))) = 0 := fun n ↦ by
    have hlt1 : (1 : ℝ) / (n + 2 : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    exact le_antisymm ((sICapWedge_le_sICapGH _).trans ((sICapGH_le_sICapStar _).trans_eq
      (sICapStar_gacsKornerFamily_eq_zero (by positivity) hlt1))) (sICapWedge_nonneg _)
  have hsI_zero : sICapWedge P₀ = 0 :=
    tendsto_nhds_unique hsI_lim (tendsto_const_nhds.congr fun n ↦ (hzero_n n).symm)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith [real_log_two_le_sICapWedge_gacsKornerFamily_zero]

/-- Griffith–Ho common information `SI_∩^GH` is not continuous. -/
theorem not_continuous_sICapGH :
    ¬ Continuous (sICapGH (S := Fin 2 × Fin 2) (Y := Fin 2) (Z := Fin 2)) := by
  intro hcont
  let P₀ : PMF ((Fin 2 × Fin 2) × Fin 2 × Fin 2) := gacsKornerFamily 0 le_rfl zero_le_one
  have hsI_lim := hcont.continuousAt.tendsto.comp tendsto_gacsKornerFamily_zero
  have hzero_n : ∀ n : ℕ, sICapGH (gacsKornerFamily (1 / (n + 2 : ℝ)) (by positivity)
      (div_le_one_of_le₀ (by linarith) (by positivity))) = 0 := fun n ↦ by
    have hlt1 : (1 : ℝ) / (n + 2 : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    exact le_antisymm ((sICapGH_le_sICapStar _).trans_eq
      (sICapStar_gacsKornerFamily_eq_zero (by positivity) hlt1)) (sICapGH_nonneg _)
  have hsI_zero : sICapGH P₀ = 0 :=
    tendsto_nhds_unique hsI_lim (tendsto_const_nhds.congr fun n ↦ (hzero_n n).symm)
  have hpos : Real.log 2 ≤ sICapGH P₀ :=
    real_log_two_le_sICapWedge_gacsKornerFamily_zero.trans (sICapWedge_le_sICapGH P₀)
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

/-- Kolchinsky common information `SI_∩^*` is not continuous on
`PMF ((Fin 2 × Fin 2) × Fin 2 × Fin 2)`. -/
theorem not_continuous_sICapStar_gacsKorner :
    ¬ Continuous (sICapStar (S := Fin 2 × Fin 2) (Y := Fin 2) (Z := Fin 2)) := by
  intro hcont
  let P₀ : PMF ((Fin 2 × Fin 2) × Fin 2 × Fin 2) := gacsKornerFamily 0 le_rfl zero_le_one
  have hsI_lim := hcont.continuousAt.tendsto.comp tendsto_gacsKornerFamily_zero
  have hzero_n : ∀ n : ℕ, sICapStar (gacsKornerFamily (1 / (n + 2 : ℝ)) (by positivity)
      (div_le_one_of_le₀ (by linarith) (by positivity))) = 0 := fun n ↦
    sICapStar_gacsKornerFamily_eq_zero (by positivity)
      (by rw [div_lt_one (by positivity)]; linarith)
  have hsI_zero : sICapStar P₀ = 0 :=
    tendsto_nhds_unique hsI_lim (tendsto_const_nhds.congr fun n ↦ (hzero_n n).symm)
  have hpos : Real.log 2 ≤ sICapStar P₀ :=
    real_log_two_le_sICapWedge_gacsKornerFamily_zero.trans
      ((sICapWedge_le_sICapGH P₀).trans (sICapGH_le_sICapStar P₀))
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

private lemma not_continuous_components_of_not_continuous_sI
    {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    {sI cI uIY uIZ : PMF (S × Y × Z) → ℝ}
    (hpid : IsBivariatePID S Y Z sI cI uIY uIZ)
    (hns : ¬ Continuous sI) :
    ¬ Continuous uIY ∧ ¬ Continuous uIZ ∧ ¬ Continuous cI := by
  refine ⟨fun h ↦ hns ?_, fun h ↦ hns ?_, fun h ↦ hns ?_⟩
  · have heq : sI = fun P ↦ miSY P - uIY P := funext fun P ↦ by
      obtain ⟨_, h2, _⟩ := hpid P; linarith
    rw [heq]
    exact continuous_miSY.sub h
  · have heq : sI = fun P ↦ miSZ P - uIZ P := funext fun P ↦ by
      obtain ⟨_, _, h3⟩ := hpid P; linarith
    rw [heq]
    exact continuous_miSZ.sub h
  · have heq : sI = fun P ↦ miSY P + miSZ P - miSYZ P + cI P := funext fun P ↦ by
      obtain ⟨h1, h2, h3⟩ := hpid P; linarith
    rw [heq]
    exact ((continuous_miSY.add continuous_miSZ).sub continuous_miSYZ).add h

/-- Unique and complementary components `(UI_red(S; Y \ Z), UI_red(S; Z \ Y), CI_red)`
are not continuous on `PMF (Fin 2 × Fin 3 × Fin 3)`. -/
theorem not_continuous_components_red :
    ¬ Continuous (uIYRed (S := Fin 2) (Y := Fin 3) (Z := Fin 3)) ∧
    ¬ Continuous (uIZRed (S := Fin 2) (Y := Fin 3) (Z := Fin 3)) ∧
    ¬ Continuous (cIRed (S := Fin 2) (Y := Fin 3) (Z := Fin 3)) :=
  not_continuous_components_of_not_continuous_sI
    (isNonnegBivariatePID_red (Fin 2) (Fin 3) (Fin 3)).1 not_continuous_sIRed

/-- Unique and complementary components `(UI_∩^*(S; Y \ Z), UI_∩^*(S; Z \ Y), CI_∩^*)`
are not continuous on `PMF (Fin 3 × Fin 2 × Fin 2)`. -/
theorem not_continuous_components_capStar :
    ¬ Continuous (uIYCapStar (S := Fin 3) (Y := Fin 2) (Z := Fin 2)) ∧
    ¬ Continuous (uIZCapStar (S := Fin 3) (Y := Fin 2) (Z := Fin 2)) ∧
    ¬ Continuous (cICapStar (S := Fin 3) (Y := Fin 2) (Z := Fin 2)) :=
  not_continuous_components_of_not_continuous_sI
    (isBivariatePID_capStar (Fin 3) (Fin 2) (Fin 2)) not_continuous_sICapStar

/-- Unique and complementary components `(UI_∩^∧(S; Y \ Z), UI_∩^∧(S; Z \ Y), CI_∩^∧)`
are not continuous on `PMF ((Fin 2 × Fin 2) × Fin 2 × Fin 2)`. -/
theorem not_continuous_components_capWedge :
    ¬ Continuous (uIYCapWedge (S := Fin 2 × Fin 2) (Y := Fin 2) (Z := Fin 2)) ∧
    ¬ Continuous (uIZCapWedge (S := Fin 2 × Fin 2) (Y := Fin 2) (Z := Fin 2)) ∧
    ¬ Continuous (cICapWedge (S := Fin 2 × Fin 2) (Y := Fin 2) (Z := Fin 2)) :=
  not_continuous_components_of_not_continuous_sI
    (isBivariatePID_capWedge (Fin 2 × Fin 2) (Fin 2) (Fin 2)) not_continuous_sICapWedge

/-- Unique and complementary components `(UI_∩^GH(S; Y \ Z), UI_∩^GH(S; Z \ Y), CI_∩^GH)`
are not continuous on `PMF ((Fin 2 × Fin 2) × Fin 2 × Fin 2)`. -/
theorem not_continuous_components_capGH :
    ¬ Continuous (uIYCapGH (S := Fin 2 × Fin 2) (Y := Fin 2) (Z := Fin 2)) ∧
    ¬ Continuous (uIZCapGH (S := Fin 2 × Fin 2) (Y := Fin 2) (Z := Fin 2)) ∧
    ¬ Continuous (cICapGH (S := Fin 2 × Fin 2) (Y := Fin 2) (Z := Fin 2)) :=
  not_continuous_components_of_not_continuous_sI
    (isBivariatePID_capGH (Fin 2 × Fin 2) (Fin 2) (Fin 2)) not_continuous_sICapGH

end DiscontinuityCounterexamples

end Papers.arxiv_2204_10982
