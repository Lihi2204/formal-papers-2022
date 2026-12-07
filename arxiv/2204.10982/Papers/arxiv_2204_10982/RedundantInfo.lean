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

public import Papers.arxiv_2204_10982.MeasuresBasic

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity

/-!
# Redundant Information Decomposition $I_{\red}$

Formalizes the Harder–Salge–Polani redundant information decomposition $I_{\red}$
(, `\eqref{eq:defIsearrow}`) from Section 2 of `arXiv:2204.10982v2`, including
existence of the convex-hull KL projection, equivalence with the UI construction, and
nonnegativity of all four PID components.

## Main declarations

- `condSgivenY`, `condSgivenZ`, `convCondZ`, `projDivSYZ`, `exists_isMin_projDivSYZ`,
  `iSArrowY`, `iSYZ`, `iSZY`, `sIRed`, `uIYRed`, `uIZRed`, `cIRed`, `pidRed`,
  `deltaRedY`, `pidRed_eq_pidConstr`, `isNonnegBivariatePID_red`.

## Source correspondence

- `CAD-PID.tex` (Section 2 ,
  `\eqref{eq:defIsearrow}`).

## Formalization Notes

- None in this module.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set InformationTheory

namespace Papers.arxiv_2204_10982

section RedundantInfo

section

variable {S Y Z : Type*}

/-- Conditional distribution `P(S | Z = z)` on `S` for `z` with `P(Z = z) > 0`. -/
def condSgivenZ [Fintype S] [Finite Z]
    (P : PMF (S × Y × Z)) (z : Z) (hz : 0 < prob (margZ P) z) : PMF S :=
  pmfOfReal (fun s ↦ prob (margSZ P) (s, z) / prob (margZ P) z)
    (fun s ↦ div_nonneg (prob_nonneg _ _) hz.le)
    (by
      rw [← Finset.sum_div, ← prob_map_snd (margSZ P) z, margSZ_snd P, div_self hz.ne'])

@[simp, grind =]
lemma prob_condSgivenZ [Fintype S] [Finite Z]
    (P : PMF (S × Y × Z)) (z : Z) (hz : 0 < prob (margZ P) z) (s : S) :
    prob (condSgivenZ P z hz) s = prob (margSZ P) (s, z) / prob (margZ P) z := by
  rw [condSgivenZ, prob_pmfOfReal]

/-- Conditional distribution `P(S | Y = y)` on `S` for `y` with `P(Y = y) > 0`. -/
def condSgivenY [Fintype S] [Finite Y]
    (P : PMF (S × Y × Z)) (y : Y) (hy : 0 < prob (margY P) y) : PMF S :=
  pmfOfReal (fun s ↦ prob (margSY P) (s, y) / prob (margY P) y)
    (fun s ↦ div_nonneg (prob_nonneg _ _) hy.le)
    (by
      rw [← Finset.sum_div, ← prob_map_snd (margSY P) y, margSY_snd P, div_self hy.ne'])

@[simp, grind =]
lemma prob_condSgivenY [Fintype S] [Finite Y]
    (P : PMF (S × Y × Z)) (y : Y) (hy : 0 < prob (margY P) y) (s : S) :
    prob (condSgivenY P y hy) s = prob (margSY P) (s, y) / prob (margY P) y := by
  rw [condSgivenY, prob_pmfOfReal]

/-- Convex hull `conv{P(S | z) : P(Z = z) > 0}` in `PMF S`. -/
def convCondZ [Fintype Z] (P : PMF (S × Y × Z)) : Set (PMF S) :=
  { Q : PMF S | ∃ w : Z → ℝ, (∀ z, 0 ≤ w z) ∧ (∑ z : Z, w z = 1) ∧
    (∀ z, prob (margZ P) z = 0 → w z = 0) ∧
    ∀ s : S, prob Q s = ∑ z : Z, w z * (prob (margSZ P) (s, z) / prob (margZ P) z) }

lemma convCondZ_def [Fintype Z] (P : PMF (S × Y × Z)) :
    convCondZ P = { Q : PMF S | ∃ w : Z → ℝ, (∀ z, 0 ≤ w z) ∧ (∑ z : Z, w z = 1) ∧
      (∀ z, prob (margZ P) z = 0 → w z = 0) ∧
      ∀ s : S, prob Q s = ∑ z : Z, w z * (prob (margSZ P) (s, z) / prob (margZ P) z) } := rfl

lemma margS_mem_convCondZ [Finite S] [Fintype Z] (P : PMF (S × Y × Z)) :
    margS P ∈ convCondZ P := by
  let _ : Fintype S := Fintype.ofFinite S
  refine ⟨fun z ↦ prob (margZ P) z, fun z ↦ prob_nonneg _ z, sum_prob_eq_one _,
    fun _ hz ↦ hz, fun s ↦ ?_⟩
  rw [← margSZ_fst P, prob_map_fst]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : prob (margZ P) z = 0
  · have hsz0 : prob (margSZ P) (s, z) = 0 := by
      rw [← margSZ_snd P] at hz
      exact prob_eq_zero_of_map_snd_eq_zero hz s
    simp [hz, hsz0]
  · rw [mul_div_cancel₀ _ hz]

lemma prob_ge_of_klDivReal_le {α : Type*} [Fintype α] {p q : PMF α}
    (hac : ∀ a, prob q a = 0 → prob p a = 0) {M : ℝ} (hM : klDivReal p q ≤ M)
    {a₀ : α} (ha₀ : 0 < prob p a₀) :
    prob p a₀ * Real.exp (-((M + 1) / prob p a₀)) ≤ prob q a₀ := by
  classical
  have hqa₀ : 0 < prob q a₀ := by
    by_contra hle
    push Not at hle
    have hq0 : prob q a₀ = 0 := le_antisymm hle (prob_nonneg q a₀)
    exact ha₀.ne' (hac a₀ hq0)
  have hterm : ∀ a : α, prob p a - prob q a ≤ prob p a * Real.log (prob p a / prob q a) := by
    intro a
    rcases (prob_nonneg p a).eq_or_lt with hpa0 | hpa_pos
    · simp [← hpa0]
    · have hqa_pos : 0 < prob q a := by
        by_contra hle
        push Not at hle
        exact hpa_pos.ne' (hac a (le_antisymm hle (prob_nonneg q a)))
      have hlog : Real.log (prob q a / prob p a) ≤ prob q a / prob p a - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hqa_pos hpa_pos)
      have hneg : -Real.log (prob q a / prob p a) = Real.log (prob p a / prob q a) := by
        rw [← Real.log_inv, inv_div]
      have hmul := mul_le_mul_of_nonneg_left (neg_le_neg hlog) hpa_pos.le
      rw [hneg, mul_neg, mul_sub, mul_one, mul_div_cancel₀ _ hpa_pos.ne'] at hmul
      linarith
  have hsum_erase : ∑ a ∈ Finset.univ.erase a₀, (prob p a - prob q a) ≤
      ∑ a ∈ Finset.univ.erase a₀, prob p a * Real.log (prob p a / prob q a) :=
    Finset.sum_le_sum fun a _ ↦ hterm a
  have htot_sub : ∑ a : α, (prob p a - prob q a) = 0 := by
    rw [Finset.sum_sub_distrib, sum_prob_eq_one, sum_prob_eq_one, sub_self]
  have hlhs : ∑ a ∈ Finset.univ.erase a₀, (prob p a - prob q a) = prob q a₀ - prob p a₀ := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun a ↦ prob p a - prob q a)
      (Finset.mem_univ a₀)
    linarith
  have hrhs : ∑ a ∈ Finset.univ.erase a₀, prob p a * Real.log (prob p a / prob q a) =
      klDivReal p q - prob p a₀ * Real.log (prob p a₀ / prob q a₀) := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun a ↦ prob p a * Real.log (prob p a / prob q a)) (Finset.mem_univ a₀)
    rw [← klDivReal_def] at hsplit
    linarith
  have hlog_bound : Real.log (prob p a₀ / prob q a₀) ≤ (M + 1) / prob p a₀ := by
    rw [le_div_iff₀ ha₀, mul_comm]
    have hp_le1 : prob p a₀ ≤ 1 := prob_le_one p a₀
    have hq_nn : 0 ≤ prob q a₀ := prob_nonneg q a₀
    linarith
  have hexp : prob p a₀ / prob q a₀ ≤ Real.exp ((M + 1) / prob p a₀) := by
    simpa [Real.exp_log (div_pos ha₀ hqa₀)] using Real.exp_le_exp.2 hlog_bound
  rw [div_le_iff₀ hqa₀] at hexp
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), mul_comm]
  exact hexp

lemma isClosed_convCondZ [Fintype S] [Fintype Z] (P : PMF (S × Y × Z)) :
    IsClosed (convCondZ P) := by
  let W : Set (Z → ℝ) := { w : Z → ℝ | (∀ z, 0 ≤ w z) ∧ (∑ z : Z, w z = 1) ∧
    (∀ z, prob (margZ P) z = 0 → w z = 0) }
  have hW_closed : IsClosed W := by
    have h1 : IsClosed { w : Z → ℝ | ∀ z, 0 ≤ w z } := by
      have heq : { w : Z → ℝ | ∀ z, 0 ≤ w z } = ⋂ z : Z, { w : Z → ℝ | (0 : ℝ) ≤ w z } := by
        ext w; simp
      rw [heq]
      exact isClosed_iInter fun z : Z ↦
        isClosed_le (continuous_const (y := (0 : ℝ))) (continuous_apply z)
    have h2 : IsClosed { w : Z → ℝ | ∑ z : Z, w z = 1 } :=
      isClosed_eq (continuous_iff_continuousAt.2 fun _ ↦
        tendsto_sum_univ fun z ↦ (continuous_apply z).continuousAt) continuous_const
    have h3 : IsClosed { w : Z → ℝ | ∀ z, prob (margZ P) z = 0 → w z = 0 } := by
      have heq : { w : Z → ℝ | ∀ z, prob (margZ P) z = 0 → w z = 0 } =
          ⋂ z : Z, if prob (margZ P) z = 0 then { w : Z → ℝ | w z = 0 } else Set.univ := by
        ext w
        simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        refine forall_congr' fun z ↦ ?_
        split_ifs with hz
        · simp [hz]
        · simp [hz]
      rw [heq]
      refine isClosed_iInter fun z : Z ↦ ?_
      split_ifs
      · exact isClosed_eq (continuous_apply z) continuous_const
      · exact isClosed_univ
    exact h1.inter (h2.inter h3)
  have hW_comp : IsCompact W :=
    IsCompact.of_isClosed_subset (s := Set.pi Set.univ fun _ : Z ↦ Set.Icc (0 : ℝ) 1)
      (isCompact_univ_pi fun _ ↦ isCompact_Icc) hW_closed fun w ⟨hw0, hw1, _⟩ z _ ↦
      ⟨hw0 z, hw1 ▸ Finset.single_le_sum (fun z' _ ↦ hw0 z') (Finset.mem_univ z)⟩
  let φ : (Z → ℝ) → PMF S := fun w ↦
    if hw : w ∈ W then
      pmfOfReal (fun s ↦ ∑ z : Z, w z * (prob (margSZ P) (s, z) / prob (margZ P) z))
        (fun s ↦ Finset.sum_nonneg fun z _ ↦
          mul_nonneg (hw.1 z) (div_nonneg (prob_nonneg _ _) (prob_nonneg _ _)))
        (by
          rw [Finset.sum_comm]
          calc ∑ z : Z, ∑ s : S, w z * (prob (margSZ P) (s, z) / prob (margZ P) z)
              = ∑ z : Z, w z * ((∑ s : S, prob (margSZ P) (s, z)) / prob (margZ P) z) := by
                  refine Finset.sum_congr rfl fun z _ ↦ ?_
                  rw [← Finset.mul_sum, ← Finset.sum_div]
            _ = ∑ z : Z, w z := by
                  refine Finset.sum_congr rfl fun z _ ↦ ?_
                  by_cases hz : prob (margZ P) z = 0
                  · simp [hw.2.2 z hz]
                  · have hsum_s : ∑ s : S, prob (margSZ P) (s, z) = prob (margZ P) z := by
                      rw [← prob_map_snd (margSZ P) z, margSZ_snd P]
                    rw [hsum_s, div_self hz, mul_one]
            _ = 1 := hw.2.1)
    else margS P
  have himg : convCondZ P = φ '' W := by
    ext Q
    rw [convCondZ_def, Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨w, hw0, hw1, hwz, hQ⟩
      have hw : w ∈ W := ⟨hw0, hw1, hwz⟩
      refine ⟨w, hw, pmf_ext_prob fun s ↦ ?_⟩
      simp only [φ, hw, ↓reduceDIte, prob_pmfOfReal, hQ s]
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w, hw.1, hw.2.1, hw.2.2, fun s ↦ ?_⟩
      simp only [φ, hw, ↓reduceDIte, prob_pmfOfReal]
  have hcont : ContinuousOn φ W := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_iff_continuousAt.2 fun ⟨w, hw⟩ ↦ ?_
    rw [ContinuousAt, tendsto_iff_forall_prob_tendsto]
    intro s
    have hfun : (fun x : W ↦ prob (W.domRestrict φ x) s) =
        fun x : W ↦ ∑ z : Z, x.1 z * (prob (margSZ P) (s, z) / prob (margZ P) z) := by
      ext ⟨x, hx⟩
      simp [φ, hx, ↓reduceDIte]
    have hval : prob (W.domRestrict φ ⟨w, hw⟩) s =
        ∑ z : Z, w z * (prob (margSZ P) (s, z) / prob (margZ P) z) := by
      simp [φ, hw, ↓reduceDIte]
    rw [hfun, hval]
    refine tendsto_sum_univ fun z ↦
      ((continuous_apply z).comp continuous_subtype_val).continuousAt.mul continuousAt_const
  rw [himg]
  exact (hW_comp.image_of_continuousOn hcont).isClosed

/-- Minimum relative entropy `min_{Q ∈ conv{P(S | z) : P(z) > 0}} D(P(S | y) ‖ Q)`. -/
def projDivSYZ [Fintype S] [Finite Y] [Fintype Z] (P : PMF (S × Y × Z)) (y : Y)
    (hy : 0 < prob (margY P) y) : ℝ :=
  sInf { d : ℝ | ∃ Q ∈ convCondZ P,
    (∀ s : S, prob Q s = 0 → prob (condSgivenY P y hy) s = 0) ∧
    d = klDivReal (condSgivenY P y hy) Q }

lemma projDivSYZ_def [Fintype S] [Finite Y] [Fintype Z] (P : PMF (S × Y × Z)) (y : Y)
    (hy : 0 < prob (margY P) y) :
    projDivSYZ P y hy = sInf { d : ℝ | ∃ Q ∈ convCondZ P,
      (∀ s : S, prob Q s = 0 → prob (condSgivenY P y hy) s = 0) ∧
      d = klDivReal (condSgivenY P y hy) Q } := rfl

lemma margS_ac_condSgivenY [Fintype S] [Finite Y]
    (P : PMF (S × Y × Z)) (y : Y) (hy : 0 < prob (margY P) y) :
    ∀ s : S, prob (margS P) s = 0 → prob (condSgivenY P y hy) s = 0 := by
  intro s hs
  rw [prob_condSgivenY]
  have hsy0 : prob (margSY P) (s, y) = 0 := by
    rw [← margSY_fst P] at hs
    exact prob_eq_zero_of_map_fst_eq_zero hs y
  simp [hsy0]

/-- Attainment of the minimum KL divergence in `projDivSYZ` over `convCondZ P`. -/
theorem exists_isMin_projDivSYZ [Fintype S] [Finite Y] [Fintype Z]
    (P : PMF (S × Y × Z)) (y : Y) (hy : 0 < prob (margY P) y) :
    ∃ Q ∈ convCondZ P, (∀ s : S, prob Q s = 0 → prob (condSgivenY P y hy) s = 0) ∧
      klDivReal (condSgivenY P y hy) Q = projDivSYZ P y hy := by
  let p := condSgivenY P y hy
  let M := klDivReal p (margS P)
  let c : S → ℝ := fun s ↦ prob p s * Real.exp (-((M + 1) / prob p s))
  let B : Set (PMF S) := { Q : PMF S | ∀ s : S, 0 < prob p s → c s ≤ prob Q s }
  have hB_closed : IsClosed B := by
    have heq : B = ⋂ s : S, if 0 < prob p s then { Q : PMF S | c s ≤ prob Q s } else Set.univ := by
      ext Q
      simp only [B, Set.mem_ofPred_eq, Set.mem_iInter]
      refine forall_congr' fun s ↦ ?_
      split_ifs with hs <;> simp [hs]
    rw [heq]
    refine isClosed_iInter fun s : S ↦ ?_
    split_ifs
    · exact isClosed_le continuous_const (continuous_prob s)
    · exact isClosed_univ
  let K : Set (PMF S) := convCondZ P ∩ B
  have hK_comp : IsCompact K := ((isClosed_convCondZ P).inter hB_closed).isCompact
  have hmS_mem : margS P ∈ K := by
    refine ⟨margS_mem_convCondZ P, fun s hs ↦ ?_⟩
    exact prob_ge_of_klDivReal_le (margS_ac_condSgivenY P y hy) le_rfl hs
  have hcont : ContinuousOn (fun Q : PMF S ↦ klDivReal p Q) K := by
    simp_rw [klDivReal_def]
    intro Q hQ
    refine tendsto_sum_univ fun s ↦ ?_
    rcases (prob_nonneg p s).eq_or_lt with hps0 | hps_pos
    · have hfun : (fun R : PMF S ↦ prob p s * Real.log (prob p s / prob R s)) = fun _ ↦ 0 := by
        ext R; simp [← hps0]
      change ContinuousWithinAt _ K Q
      rw [hfun]
      exact continuousWithinAt_const
    · have hc_pos : 0 < c s := mul_pos hps_pos (Real.exp_pos _)
      have hQs_pos : 0 < prob Q s := lt_of_lt_of_le hc_pos (hQ.2 s hps_pos)
      have hf : ContinuousAt (fun R : PMF S ↦ prob p s / prob R s) Q :=
        continuousAt_const.div (continuous_prob s).continuousAt hQs_pos.ne'
      exact (continuousAt_const.mul
        (hf.log (div_pos hps_pos hQs_pos).ne')).continuousWithinAt
  obtain ⟨Qstar, hQstarK, hQstarmin⟩ := hK_comp.exists_isMinOn ⟨margS P, hmS_mem⟩ hcont
  have hQstarac : ∀ s : S, prob Qstar s = 0 → prob p s = 0 := by
    intro s hQs0
    by_contra hps0
    have hps_pos : 0 < prob p s := lt_of_le_of_ne (prob_nonneg p s) (Ne.symm hps0)
    have hc_pos : 0 < c s := mul_pos hps_pos (Real.exp_pos _)
    linarith [hQstarK.2 s hps_pos]
  refine ⟨Qstar, hQstarK.1, hQstarac, le_antisymm ?_ ?_⟩
  · refine le_csInf ?_ ?_
    · exact ⟨M, margS P, margS_mem_convCondZ P, margS_ac_condSgivenY P y hy, rfl⟩
    · rintro d ⟨Q, hQconv, hQac, rfl⟩
      by_cases hle : klDivReal p Q ≤ M
      · exact hQstarmin ⟨hQconv, fun s hs ↦ prob_ge_of_klDivReal_le hQac hle hs⟩
      · push Not at hle
        exact (hQstarmin hmS_mem).trans hle.le
  · exact csInf_le ⟨0, by rintro d ⟨Q, _, hQac, rfl⟩; exact klDivReal_nonneg_of_ac p Q hQac⟩
      ⟨Qstar, hQstarK.1, hQstarac, rfl⟩

lemma projDivSYZ_nonneg [Fintype S] [Finite Y] [Fintype Z]
    (P : PMF (S × Y × Z)) (y : Y) (hy : 0 < prob (margY P) y) :
    0 ≤ projDivSYZ P y hy := by
  obtain ⟨Q, _, hQac, hQeq⟩ := exists_isMin_projDivSYZ P y hy
  rw [← hQeq]
  exact klDivReal_nonneg_of_ac _ Q hQac

lemma projDivSYZ_le_klDivReal [Fintype S] [Finite Y] [Fintype Z]
    (P : PMF (S × Y × Z)) (y : Y) (hy : 0 < prob (margY P) y)
    {Q : PMF S} (hQconv : Q ∈ convCondZ P)
    (hQac : ∀ s : S, prob Q s = 0 → prob (condSgivenY P y hy) s = 0) :
    projDivSYZ P y hy ≤ klDivReal (condSgivenY P y hy) Q := by
  rw [projDivSYZ_def]
  exact csInf_le ⟨0, by rintro d ⟨R, _, hRac, rfl⟩; exact klDivReal_nonneg_of_ac _ R hRac⟩
    ⟨Q, hQconv, hQac, rfl⟩

private lemma sum_prob_div_le_one_of_isMin_klDivReal [Fintype S]
    {p Q : PMF S} (hQac : ∀ s : S, prob Q s = 0 → prob p s = 0) (R : PMF S)
    (hmin : ∀ t : ℝ, (ht0 : 0 < t) → (ht1 : t < 1) →
      klDivReal p Q ≤ klDivReal p (pmfConvexComb t ht0.le ht1.le Q R)) :
    ∑ s : S, prob p s * (prob R s / prob Q s) ≤ 1 := by
  have hstep : ∀ n : ℕ, ∑ s : S, (if prob p s = 0 then 0 else
      prob p s * (prob R s / prob Q s - 1) /
        (1 + ((n : ℝ) + 2)⁻¹ * (prob R s / prob Q s - 1))) ≤ 0 := fun n ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    let t : ℝ := ((n : ℝ) + 2)⁻¹
    have ht0 : 0 < t := inv_pos.2 hn_pos
    have ht1 : t < 1 := inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hle := hmin t ht0 ht1
    rw [klDivReal_def, klDivReal_def] at hle
    have hsum_log : ∑ s : S, (if prob p s = 0 then 0 else
        prob p s * Real.log (1 + t * (prob R s / prob Q s - 1))) ≤ 0 := by
      have heq : ∑ s : S, (if prob p s = 0 then 0 else
          prob p s * Real.log (1 + t * (prob R s / prob Q s - 1))) =
          (∑ s : S, prob p s * Real.log (prob p s / prob Q s)) -
          (∑ s : S, prob p s *
            Real.log (prob p s / prob (pmfConvexComb t ht0.le ht1.le Q R) s)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases hps0 : prob p s = 0
        · simp [hps0]
        · have hps_pos : 0 < prob p s := lt_of_le_of_ne (prob_nonneg p s) (Ne.symm hps0)
          have hQs_pos : 0 < prob Q s :=
            lt_of_le_of_ne (prob_nonneg Q s) fun h0 ↦ hps0 (hQac s h0.symm)
          have h1t_pos : 0 < 1 + t * (prob R s / prob Q s - 1) := by
            have : 1 + t * (prob R s / prob Q s - 1) =
                (1 - t) + t * (prob R s / prob Q s) := by ring
            rw [this]
            exact add_pos_of_pos_of_nonneg (sub_pos.2 ht1)
              (mul_nonneg ht0.le (div_nonneg (prob_nonneg R s) hQs_pos.le))
          have hcomb_eq : prob (pmfConvexComb t ht0.le ht1.le Q R) s =
              prob Q s * (1 + t * (prob R s / prob Q s - 1)) := by
            rw [prob_pmfConvexComb]; field_simp [hQs_pos.ne']; ring
          simp only [hps0, ↓reduceIte, hcomb_eq]
          rw [Real.log_div hps_pos.ne' hQs_pos.ne',
            Real.log_div hps_pos.ne' (mul_pos hQs_pos h1t_pos).ne',
            Real.log_mul hQs_pos.ne' h1t_pos.ne']; ring
      linarith
    have hbound : ∑ s : S, (if prob p s = 0 then 0 else
        prob p s * (t * (prob R s / prob Q s - 1)) /
          (1 + t * (prob R s / prob Q s - 1))) ≤
        ∑ s : S, (if prob p s = 0 then 0 else
          prob p s * Real.log (1 + t * (prob R s / prob Q s - 1))) := by
      refine Finset.sum_le_sum fun s _ ↦ ?_
      by_cases hps0 : prob p s = 0
      · simp [hps0]
      · simp only [hps0, ↓reduceIte]
        have hps_pos : 0 < prob p s := lt_of_le_of_ne (prob_nonneg p s) (Ne.symm hps0)
        have hQs_pos : 0 < prob Q s :=
          lt_of_le_of_ne (prob_nonneg Q s) fun h0 ↦ hps0 (hQac s h0.symm)
        let u : ℝ := 1 + t * (prob R s / prob Q s - 1)
        have hu_pos : 0 < u := by
          have : u = (1 - t) + t * (prob R s / prob Q s) := by dsimp [u]; ring
          rw [this]
          exact add_pos_of_pos_of_nonneg (sub_pos.2 ht1)
            (mul_nonneg ht0.le (div_nonneg (prob_nonneg R s) hQs_pos.le))
        have hlog_inv := Real.log_le_sub_one_of_pos (inv_pos.2 hu_pos)
        rw [Real.log_inv] at hlog_inv
        have hlog_ge : (u - 1) / u ≤ Real.log u := by
          have h1 : 1 - u⁻¹ = (u - 1) / u := by field_simp [hu_pos.ne']
          linarith
        have hu_sub : t * (prob R s / prob Q s - 1) = u - 1 := by dsimp [u]; ring
        change prob p s * (t * (prob R s / prob Q s - 1)) / u ≤ prob p s * Real.log u
        rw [hu_sub, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hlog_ge hps_pos.le
    have htot := hbound.trans hsum_log
    have hfactor : ∑ s : S, (if prob p s = 0 then 0 else
        prob p s * (t * (prob R s / prob Q s - 1)) /
          (1 + t * (prob R s / prob Q s - 1))) =
        t * ∑ s : S, (if prob p s = 0 then 0 else
          prob p s * (prob R s / prob Q s - 1) /
            (1 + t * (prob R s / prob Q s - 1))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_; split_ifs <;> ring
    rw [hfactor] at htot
    exact nonpos_of_mul_nonpos_right htot ht0
  have hlim : Tendsto (fun n : ℕ ↦ ∑ s : S, (if prob p s = 0 then 0 else
      prob p s * (prob R s / prob Q s - 1) /
        (1 + ((n : ℝ) + 2)⁻¹ * (prob R s / prob Q s - 1))))
      atTop (𝓝 (∑ s : S, (if prob p s = 0 then 0 else
        prob p s * (prob R s / prob Q s - 1)))) := by
    refine tendsto_sum_univ fun s ↦ ?_
    by_cases hps0 : prob p s = 0
    · simp [hps0]
    · simp only [hps0, ↓reduceIte]
      have ht0 : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 2)⁻¹ : ℝ)) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hden : Tendsto (fun n : ℕ ↦ 1 + ((n : ℝ) + 2)⁻¹ * (prob R s / prob Q s - 1))
          atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add (ht0.mul tendsto_const_nhds)
      simpa [Pi.div_def] using
        Tendsto.div (tendsto_const_nhds (x := prob p s * (prob R s / prob Q s - 1)))
          hden one_ne_zero
  have hle0 : ∑ s : S, (if prob p s = 0 then 0 else
      prob p s * (prob R s / prob Q s - 1)) ≤ 0 :=
    le_of_tendsto hlim (Eventually.of_forall hstep)
  have heq : ∑ s : S, (if prob p s = 0 then 0 else prob p s * (prob R s / prob Q s - 1)) =
      (∑ s : S, prob p s * (prob R s / prob Q s)) - 1 := by
    have h1 : ∑ s : S, (if prob p s = 0 then 0 else prob p s * (prob R s / prob Q s - 1)) =
        ∑ s : S, prob p s * (prob R s / prob Q s - 1) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_; split_ifs with h <;> simp [h]
    rw [h1]; simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, sum_prob_eq_one]
  linarith

/-- Reverse-I-projection lower bound: if `∑_s p(s) (R(s) / Q(s)) ≤ 1`, then
`D(p ‖ Q) ≤ D(p ‖ R)`. -/
lemma klDivReal_le_of_sum_prob_div_le_one [Fintype S]
    {p Q R : PMF S} (hQac : ∀ s : S, prob Q s = 0 → prob p s = 0)
    (hRac : ∀ s : S, prob R s = 0 → prob p s = 0)
    (hsum : ∑ s : S, prob p s * (prob R s / prob Q s) ≤ 1) :
    klDivReal p Q ≤ klDivReal p R := by
  have hdiff : klDivReal p Q - klDivReal p R ≤
      ∑ s : S, prob p s * (prob R s / prob Q s - 1) := by
    rw [klDivReal_def, klDivReal_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rcases eq_or_lt_of_le (prob_nonneg p s) with hps0 | hps_pos
    · simp [← hps0]
    · have hQs_pos : 0 < prob Q s :=
        lt_of_le_of_ne (prob_nonneg Q s) fun h0 ↦ hps_pos.ne' (hQac s h0.symm)
      have hRs_pos : 0 < prob R s :=
        lt_of_le_of_ne (prob_nonneg R s) fun h0 ↦ hps_pos.ne' (hRac s h0.symm)
      have hlog : Real.log (prob p s / prob Q s) - Real.log (prob p s / prob R s) =
          Real.log (prob R s / prob Q s) := by
        rw [Real.log_div hps_pos.ne' hQs_pos.ne', Real.log_div hps_pos.ne' hRs_pos.ne',
          Real.log_div hRs_pos.ne' hQs_pos.ne']; ring
      rw [← mul_sub, hlog]
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos hRs_pos hQs_pos)) hps_pos.le
  have hsplit : ∑ s : S, prob p s * (prob R s / prob Q s - 1) =
      (∑ s : S, prob p s * (prob R s / prob Q s)) - 1 := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, sum_prob_eq_one]
  linarith

private lemma pmfConvexComb_mem_convCondZ [Fintype S] [Fintype Z]
    {P : PMF (S × Y × Z)} {Q R : PMF S} (hQ : Q ∈ convCondZ P) (hR : R ∈ convCondZ P)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    pmfConvexComb t ht0 ht1 Q R ∈ convCondZ P := by
  obtain ⟨wQ, hwQ0, hwQ1, hwQz, hQp⟩ := hQ
  obtain ⟨wR, hwR0, hwR1, hwRz, hRp⟩ := hR
  refine ⟨fun z ↦ (1 - t) * wQ z + t * wR z,
    fun z ↦ add_nonneg (mul_nonneg (sub_nonneg.2 ht1) (hwQ0 z)) (mul_nonneg ht0 (hwR0 z)),
    by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hwQ1, hwR1]; ring,
    fun z hz ↦ by simp [hwQz z hz, hwRz z hz],
    fun s ↦ by
      rw [prob_pmfConvexComb, hQp s, hRp s, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ ↦ by ring⟩

private lemma condSgivenZ_mem_convCondZ [Fintype S] [Fintype Z]
    (P : PMF (S × Y × Z)) (z₀ : Z) (hz₀ : 0 < prob (margZ P) z₀) :
    condSgivenZ P z₀ hz₀ ∈ convCondZ P := by
  classical
  refine ⟨fun z ↦ if z = z₀ then 1 else 0, fun z ↦ by dsimp only; split_ifs <;> norm_num, by simp,
    fun z hz ↦ by dsimp only; split_ifs with h; · subst h; linarith
                  · rfl,
    fun s ↦ by simp [prob_condSgivenZ]⟩

/-- First-order optimality condition for a minimizer `Q ∈ convCondZ P` of `projDivSYZ P y hy`
against each extreme generator `P(S | Z = z)` (`P(Z = z) > 0`). -/
lemma sum_condSgivenY_div_le_one_of_isMin_projDivSYZ [Fintype S] [Finite Y] [Fintype Z]
    (P : PMF (S × Y × Z)) {y : Y} (hy : 0 < prob (margY P) y) {Q : PMF S}
    (hQconv : Q ∈ convCondZ P)
    (hQac : ∀ s : S, prob Q s = 0 → prob (condSgivenY P y hy) s = 0)
    (hQmin : klDivReal (condSgivenY P y hy) Q = projDivSYZ P y hy)
    {z : Z} (hz : 0 < prob (margZ P) z) :
    ∑ s : S, prob (condSgivenY P y hy) s *
      ((prob (margSZ P) (s, z) / prob (margZ P) z) / prob Q s) ≤ 1 := by
  let R := condSgivenZ P z hz
  have hle := sum_prob_div_le_one_of_isMin_klDivReal hQac R fun t ht0 ht1 ↦ by
    rw [hQmin]
    refine projDivSYZ_le_klDivReal P y hy
      (pmfConvexComb_mem_convCondZ hQconv (condSgivenZ_mem_convCondZ P z hz) ht0.le ht1.le)
      fun s hs0 ↦ hQac s ?_
    rw [prob_pmfConvexComb] at hs0
    have h1 : 0 ≤ (1 - t) * prob Q s := mul_nonneg (sub_nonneg.2 ht1.le) (prob_nonneg Q s)
    have h2 : 0 ≤ t * prob R s := mul_nonneg ht0.le (prob_nonneg R s)
    have hmul0 : (1 - t) * prob Q s = 0 := by linarith
    exact (mul_eq_zero.1 hmul0).resolve_left (sub_pos.2 ht1).ne'
  simpa only [R, prob_condSgivenZ] using hle

/-- Pointwise redundant information `I_S(y ↘ Z) = D(P(S | y) ‖ P(S)) - projDivSYZ P y`. -/
def iSArrowY [Fintype S] [Finite Y] [Fintype Z] (P : PMF (S × Y × Z)) (y : Y) : ℝ :=
  if hy : 0 < prob (margY P) y then
    klDivReal (condSgivenY P y hy) (margS P) - projDivSYZ P y hy
  else 0

lemma iSArrowY_def [Fintype S] [Finite Y] [Fintype Z] (P : PMF (S × Y × Z)) (y : Y) :
    iSArrowY P y = if hy : 0 < prob (margY P) y then
      klDivReal (condSgivenY P y hy) (margS P) - projDivSYZ P y hy
    else 0 := rfl

lemma iSArrowY_nonneg [Fintype S] [Finite Y] [Fintype Z] (P : PMF (S × Y × Z)) (y : Y) :
    0 ≤ iSArrowY P y := by
  rw [iSArrowY_def]
  split_ifs with hy
  · exact sub_nonneg.2 (projDivSYZ_le_klDivReal P y hy (margS_mem_convCondZ P)
      (margS_ac_condSgivenY P y hy))
  · exact le_rfl

end

section

variable {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]

/-- Directional redundant information `I_S(Y ↘ Z) = ∑ y, P(y) I_S(y ↘ Z)`. -/
def iSYZ (P : PMF (S × Y × Z)) : ℝ := ∑ y : Y, prob (margY P) y * iSArrowY P y

lemma iSYZ_def (P : PMF (S × Y × Z)) :
    iSYZ P = ∑ y : Y, prob (margY P) y * iSArrowY P y := rfl

/-- Directional redundant information `I_S(Z ↘ Y)`. -/
def iSZY (P : PMF (S × Y × Z)) : ℝ := iSYZ (swapYZ P)

lemma iSZY_def (P : PMF (S × Y × Z)) : iSZY P = iSYZ (swapYZ P) := rfl

@[simp]
lemma iSYZ_swapYZ (P : PMF (S × Y × Z)) : iSYZ (swapYZ P) = iSZY P := rfl

@[simp]
lemma iSZY_swapYZ (P : PMF (S × Y × Z)) : iSZY (swapYZ P) = iSYZ P := by
  rw [iSZY_def, swapYZ_swapYZ]

/-- Shared information `SI_red(S; Y, Z) = min(I_S(Y ↘ Z), I_S(Z ↘ Y))`. -/
def sIRed (P : PMF (S × Y × Z)) : ℝ := min (iSYZ P) (iSZY P)

lemma sIRed_def (P : PMF (S × Y × Z)) : sIRed P = min (iSYZ P) (iSZY P) := rfl

/-- Unique information `UI_red(S; Y \ Z) = I(S; Y) - SI_red(S; Y, Z)`. -/
def uIYRed (P : PMF (S × Y × Z)) : ℝ := miSY P - sIRed P

lemma uIYRed_def (P : PMF (S × Y × Z)) : uIYRed P = miSY P - sIRed P := rfl

/-- Unique information `UI_red(S; Z \ Y) = I(S; Z) - SI_red(S; Y, Z)`. -/
def uIZRed (P : PMF (S × Y × Z)) : ℝ := miSZ P - sIRed P

lemma uIZRed_def (P : PMF (S × Y × Z)) : uIZRed P = miSZ P - sIRed P := rfl

/-- Complementary information `CI_red(S; Y, Z)` for `I_red`. -/
def cIRed (P : PMF (S × Y × Z)) : ℝ := miSYZ P - miSY P - miSZ P + sIRed P

lemma cIRed_def (P : PMF (S × Y × Z)) :
    cIRed P = miSYZ P - miSY P - miSZ P + sIRed P := rfl

end

/-- Bundled Harder–Salge–Polani `I_red` bivariate information decomposition. -/
def pidRed (S Y Z : Type*) [Fintype S] [Fintype Y] [Fintype Z] : BivariatePID S Y Z where
  sI := sIRed
  cI := cIRed
  uIY := uIYRed
  uIZ := uIZRed

section

variable {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]

@[simp]
lemma sIRed_swapYZ (P : PMF (S × Y × Z)) : sIRed (swapYZ P) = sIRed P := by
  rw [sIRed_def, sIRed_def, iSYZ_swapYZ, iSZY_swapYZ, min_comm]

@[simp]
lemma uIYRed_swapYZ (P : PMF (S × Y × Z)) : uIYRed (swapYZ P) = uIZRed P := by
  rw [uIYRed_def, uIZRed_def, miSY_swapYZ, sIRed_swapYZ]

@[simp]
lemma uIZRed_swapYZ (P : PMF (S × Y × Z)) : uIZRed (swapYZ P) = uIYRed P := by
  rw [uIZRed_def, uIYRed_def, miSZ_swapYZ, sIRed_swapYZ]

@[simp]
lemma cIRed_swapYZ (P : PMF (S × Y × Z)) : cIRed (swapYZ P) = cIRed P := by
  rw [cIRed_def, cIRed_def, miSYZ_swapYZ, miSY_swapYZ, miSZ_swapYZ, sIRed_swapYZ]
  ring

end

private lemma sum_prob_mul_klDivReal_condSgivenY {S Y Z : Type*}
    [Fintype S] [Fintype Y] (P : PMF (S × Y × Z)) :
    (∑ y : Y, if hy : 0 < prob (margY P) y then
      prob (margY P) y * klDivReal (condSgivenY P y hy) (margS P) else 0) = miSY P := by
  rw [miSY_def, mutualInfo_eq_klDiv_prod, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs with hy
  · rw [klDivReal_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [prob_condSgivenY, ← mul_assoc, mul_div_cancel₀ _ hy.ne', div_div,
      mul_comm (prob (margY P) y) (prob (margS P) s), margSY_fst, margSY_snd]
  · push Not at hy
    have hy0 : prob (margY P) y = 0 := le_antisymm hy (prob_nonneg _ y)
    rw [← margSY_snd P] at hy0
    symm
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    simp [prob_eq_zero_of_map_snd_eq_zero hy0 s]

section

variable {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]

/-- Deficit `δ_red(S; Y \ Z) = I(S; Y) - I_S(Y ↘ Z)` realizing `I_red` via the UI construction. -/
def deltaRedY (P : PMF (S × Y × Z)) : ℝ := miSY P - iSYZ P

lemma deltaRedY_def (P : PMF (S × Y × Z)) : deltaRedY P = miSY P - iSYZ P := rfl

lemma deltaRedY_eq_sum (P : PMF (S × Y × Z)) :
    deltaRedY P = ∑ y : Y, if hy : 0 < prob (margY P) y then
      prob (margY P) y * projDivSYZ P y hy else 0 := by
  rw [deltaRedY_def, ← sum_prob_mul_klDivReal_condSgivenY P, iSYZ_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [iSArrowY_def]
  by_cases hy : 0 < prob (margY P) y
  · simp only [hy, ↓reduceDIte]
    ring
  · simp only [hy, ↓reduceDIte, mul_zero, sub_self]

lemma deltaRedY_nonneg (P : PMF (S × Y × Z)) : 0 ≤ deltaRedY P := by
  rw [deltaRedY_eq_sum]
  refine Finset.sum_nonneg fun y _ ↦ ?_
  split_ifs with hy
  · exact mul_nonneg hy.le (projDivSYZ_nonneg P y hy)
  · exact le_rfl

lemma iSYZ_nonneg (P : PMF (S × Y × Z)) : 0 ≤ iSYZ P := by
  rw [iSYZ_def]
  exact Finset.sum_nonneg fun y _ ↦ mul_nonneg (prob_nonneg _ y) (iSArrowY_nonneg P y)

lemma deltaRedY_le_miSY (P : PMF (S × Y × Z)) : deltaRedY P ≤ miSY P := by
  rw [deltaRedY_def]
  linarith [iSYZ_nonneg P]

private lemma cmiSYZ_eq_sum_log (P : PMF (S × Y × Z)) :
    cmiSYZ P = ∑ z : Z, ∑ y : Y, ∑ s : S, prob P (s, y, z) *
      Real.log (prob P (s, y, z) * prob (margZ P) z /
        (prob (margSZ P) (s, z) * prob (margYZ P) (y, z))) := by
  rw [cmiSYZ_def, condMutualInfo_def, condEntropy_def, condEntropy_def, condEntropy_def]
  have hmap1 : (P.map fun x : S × Y × Z ↦ (x.1, x.2.2)).map Prod.snd = margZ P := by
    rw [PMF.map_comp]; rfl
  have hmap2 : (P.map fun x : S × Y × Z ↦ (x.2.1, x.2.2)).map Prod.snd = margZ P := by
    rw [PMF.map_comp]; rfl
  have hmap12 : (P.map fun x : S × Y × Z ↦ ((x.1, x.2.1), x.2.2)).map Prod.snd = margZ P := by
    rw [PMF.map_comp]; rfl
  have hp1 : P.map (fun x : S × Y × Z ↦ (x.1, x.2.2)) = margSZ P := rfl
  have hp2 : P.map (fun x : S × Y × Z ↦ (x.2.1, x.2.2)) = margYZ P := rfl
  rw [hmap1, hmap2, hmap12, hp1, hp2]
  have hs1 : ∑ z : Z, ∑ s : S, prob (margSZ P) (s, z) *
      Real.log (prob (margZ P) z / prob (margSZ P) (s, z)) =
      ∑ z : Z, ∑ y : Y, ∑ s : S, prob P (s, y, z) *
        Real.log (prob (margZ P) z / prob (margSZ P) (s, z)) := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_mul, ← prob_margSZ P s z]
  have hs2 : ∑ z : Z, ∑ y : Y, prob (margYZ P) (y, z) *
      Real.log (prob (margZ P) z / prob (margYZ P) (y, z)) =
      ∑ z : Z, ∑ y : Y, ∑ s : S, prob P (s, y, z) *
        Real.log (prob (margZ P) z / prob (margYZ P) (y, z)) := by
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_mul, ← prob_margYZ P y z]
  have hs12 : ∑ z : Z, ∑ x : S × Y,
      prob (P.map fun w : S × Y × Z ↦ ((w.1, w.2.1), w.2.2)) (x, z) *
      Real.log (prob (margZ P) z /
        prob (P.map fun w : S × Y × Z ↦ ((w.1, w.2.1), w.2.2)) (x, z)) =
      ∑ z : Z, ∑ y : Y, ∑ s : S, prob P (s, y, z) *
        Real.log (prob (margZ P) z / prob P (s, y, z)) := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    have heq : prob (P.map fun w : S × Y × Z ↦ ((w.1, w.2.1), w.2.2)) ((s, y), z) =
        prob P (s, y, z) := by
      classical
      rw [prob_map, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Prod.mk.injEq, ite_and]
      simp
    rw [heq]
  rw [hs1, hs2, hs12]
  simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦
    Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hp0 : prob P (s, y, z) = 0
  · simp [hp0]
  · have hp_pos : 0 < prob P (s, y, z) := lt_of_le_of_ne (prob_nonneg P _) (Ne.symm hp0)
    have hsz_pos : 0 < prob (margSZ P) (s, z) := by
      rw [prob_margSZ]
      exact lt_of_lt_of_le hp_pos (Finset.single_le_sum (fun y' _ ↦ prob_nonneg P (s, y', z))
        (Finset.mem_univ y))
    have hyz_pos : 0 < prob (margYZ P) (y, z) := by
      rw [prob_margYZ]
      exact lt_of_lt_of_le hp_pos (Finset.single_le_sum (fun s' _ ↦ prob_nonneg P (s', y, z))
        (Finset.mem_univ s))
    have hz_pos : 0 < prob (margZ P) z := by
      rw [← margSZ_snd P]
      exact lt_of_lt_of_le hsz_pos (prob_le_prob_map_snd (margSZ P) s z)
    rw [Real.log_div hz_pos.ne' hsz_pos.ne', Real.log_div hz_pos.ne' hyz_pos.ne',
      Real.log_div hz_pos.ne' hp0,
      Real.log_div (mul_pos hp_pos hz_pos).ne' (mul_pos hsz_pos hyz_pos).ne',
      Real.log_mul hp0 hz_pos.ne', Real.log_mul hsz_pos.ne' hyz_pos.ne']
    ring

lemma deltaRedY_le_cmiSYZ (P : PMF (S × Y × Z)) : deltaRedY P ≤ cmiSYZ P := by
  classical
  rw [deltaRedY_eq_sum, cmiSYZ_eq_sum_log, Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  split_ifs with hy
  · let w : Z → ℝ := fun z ↦ prob (margYZ P) (y, z) / prob (margY P) y
    have hw0 : ∀ z, 0 ≤ w z := fun z ↦ div_nonneg (prob_nonneg _ _) hy.le
    have hw1 : ∑ z : Z, w z = 1 := by
      dsimp [w]
      rw [← Finset.sum_div, ← prob_map_fst (margYZ P) y, margYZ_fst P, div_self hy.ne']
    have hwz : ∀ z, prob (margZ P) z = 0 → w z = 0 := fun z hz ↦ by
      dsimp [w]
      have hyz0 : prob (margYZ P) (y, z) = 0 := by
        rw [← margYZ_snd P] at hz
        exact prob_eq_zero_of_map_snd_eq_zero hz y
      simp [hyz0]
    let qFun : S → ℝ := fun s ↦ ∑ z : Z, w z * (prob (margSZ P) (s, z) / prob (margZ P) z)
    have hq0 : ∀ s, 0 ≤ qFun s := fun s ↦
      Finset.sum_nonneg fun z _ ↦
        mul_nonneg (hw0 z) (div_nonneg (prob_nonneg _ _) (prob_nonneg _ _))
    have hq1 : ∑ s : S, qFun s = 1 := by
      dsimp [qFun]
      rw [Finset.sum_comm]
      calc ∑ z : Z, ∑ s : S, w z * (prob (margSZ P) (s, z) / prob (margZ P) z)
          = ∑ z : Z, w z * ((∑ s : S, prob (margSZ P) (s, z)) / prob (margZ P) z) := by
              refine Finset.sum_congr rfl fun z _ ↦ ?_
              rw [← Finset.mul_sum, ← Finset.sum_div]
        _ = ∑ z : Z, w z := by
              refine Finset.sum_congr rfl fun z _ ↦ ?_
              by_cases hz : prob (margZ P) z = 0
              · simp [hwz z hz]
              · have hsum_s : ∑ s : S, prob (margSZ P) (s, z) = prob (margZ P) z := by
                  rw [← prob_map_snd (margSZ P) z, margSZ_snd P]
                rw [hsum_s, div_self hz, mul_one]
        _ = 1 := hw1
    let Qy : PMF S := pmfOfReal qFun hq0 hq1
    have hQy_conv : Qy ∈ convCondZ P := ⟨w, hw0, hw1, hwz, fun s ↦ prob_pmfOfReal qFun hq0 hq1 s⟩
    have hQy_ac : ∀ s : S, prob Qy s = 0 → prob (condSgivenY P y hy) s = 0 := by
      intro s hQs0
      rw [prob_pmfOfReal] at hQs0
      have hterm0 : ∀ z ∈ (Finset.univ : Finset Z),
          w z * (prob (margSZ P) (s, z) / prob (margZ P) z) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦
          mul_nonneg (hw0 z) (div_nonneg (prob_nonneg _ _) (prob_nonneg _ _))).1 hQs0
      have hsy0 : prob (margSY P) (s, y) = 0 := by
        rw [prob_margSY]
        refine Finset.sum_eq_zero fun z _ ↦ ?_
        have htz := hterm0 z (Finset.mem_univ z)
        dsimp [w] at htz
        rcases mul_eq_zero.1 htz with hwyz | hsz
        · rw [div_eq_zero_iff, or_iff_left hy.ne'] at hwyz
          rw [prob_margYZ] at hwyz
          exact (Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦ prob_nonneg P (s', y, z)).1
            hwyz s (Finset.mem_univ s)
        · rw [div_eq_zero_iff] at hsz
          rcases hsz with hsz0 | hz0
          · rw [prob_margSZ] at hsz0
            exact (Finset.sum_eq_zero_iff_of_nonneg fun y' _ ↦ prob_nonneg P (s, y', z)).1
              hsz0 y (Finset.mem_univ y)
          · rw [prob_margZ] at hz0
            have hy0 := (Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦
              Finset.sum_nonneg fun y' _ ↦ prob_nonneg P (s', y', z)).1 hz0 s (Finset.mem_univ s)
            exact (Finset.sum_eq_zero_iff_of_nonneg fun y' _ ↦ prob_nonneg P (s, y', z)).1
              hy0 y (Finset.mem_univ y)
      rw [prob_condSgivenY, hsy0, zero_div]
    have hproj : prob (margY P) y * projDivSYZ P y hy ≤
        prob (margY P) y * klDivReal (condSgivenY P y hy) Qy :=
      mul_le_mul_of_nonneg_left (projDivSYZ_le_klDivReal P y hy hQy_conv hQy_ac) hy.le
    refine hproj.trans ?_
    rw [klDivReal_def, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    let fZ : Finset Z := Finset.univ.filter fun z : Z ↦
      0 < prob (margYZ P) (y, z) * (prob (margSZ P) (s, z) / prob (margZ P) z)
    have hsum_num : ∑ z ∈ fZ, prob P (s, y, z) = prob (margSY P) (s, y) := by
      rw [prob_margSY]
      refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ ?_
      rw [Finset.mem_filter, not_and, not_lt] at hz
      have h0 : prob (margYZ P) (y, z) * (prob (margSZ P) (s, z) / prob (margZ P) z) = 0 :=
        le_antisymm (hz (Finset.mem_univ z))
          (mul_nonneg (prob_nonneg _ _) (div_nonneg (prob_nonneg _ _) (prob_nonneg _ _)))
      rcases mul_eq_zero.1 h0 with hyz0 | hsz
      · rw [prob_margYZ] at hyz0
        exact (Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦ prob_nonneg P (s', y, z)).1 hyz0 s
          (Finset.mem_univ s)
      · rw [div_eq_zero_iff] at hsz
        rcases hsz with hsz0 | hz0
        · rw [prob_margSZ] at hsz0
          exact (Finset.sum_eq_zero_iff_of_nonneg fun y' _ ↦ prob_nonneg P (s, y', z)).1 hsz0 y
            (Finset.mem_univ y)
        · rw [prob_margZ] at hz0
          have hs0 := (Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦
            Finset.sum_nonneg fun y' _ ↦ prob_nonneg P (s', y', z)).1 hz0 s (Finset.mem_univ s)
          exact (Finset.sum_eq_zero_iff_of_nonneg fun y' _ ↦ prob_nonneg P (s, y', z)).1 hs0 y
            (Finset.mem_univ y)
    have hsum_den : ∑ z ∈ fZ, prob (margYZ P) (y, z) *
        (prob (margSZ P) (s, z) / prob (margZ P) z) = prob (margY P) y * prob Qy s := by
      rw [prob_pmfOfReal]
      dsimp [qFun, w]
      rw [Finset.mul_sum]
      have htot : ∑ z : Z, prob (margY P) y *
          (prob (margYZ P) (y, z) / prob (margY P) y *
            (prob (margSZ P) (s, z) / prob (margZ P) z)) =
          ∑ z : Z, prob (margYZ P) (y, z) * (prob (margSZ P) (s, z) / prob (margZ P) z) := by
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [← mul_assoc, mul_div_cancel₀ _ hy.ne']
      rw [htot]
      refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ ?_
      rw [Finset.mem_filter, not_and, not_lt] at hz
      exact le_antisymm (hz (Finset.mem_univ z))
        (mul_nonneg (prob_nonneg _ _) (div_nonneg (prob_nonneg _ _) (prob_nonneg _ _)))
    by_cases hfZ : fZ.Nonempty
    · have hls := sum_mul_log_div_le (s := fZ)
        (a := fun z ↦ prob P (s, y, z))
        (b := fun z ↦ prob (margYZ P) (y, z) * (prob (margSZ P) (s, z) / prob (margZ P) z)) hfZ
        (fun z _ ↦ prob_nonneg P (s, y, z))
        (fun z hz ↦ (Finset.mem_filter.1 hz).2)
      rw [hsum_num, hsum_den] at hls
      have hleft : prob (margY P) y * (prob (condSgivenY P y hy) s *
          Real.log (prob (condSgivenY P y hy) s / prob Qy s)) =
          prob (margSY P) (s, y) * Real.log (prob (margSY P) (s, y) /
            (prob (margY P) y * prob Qy s)) := by
        rw [prob_condSgivenY, ← mul_assoc, mul_div_cancel₀ _ hy.ne', div_div]
      rw [hleft]
      refine hls.trans_eq (Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _)
        (fun z hz ↦ ?_) (fun z hz ↦ ?_))
      · rw [Finset.mem_sdiff, Finset.mem_filter, not_and, not_lt] at hz
        have h0 : prob (margYZ P) (y, z) * (prob (margSZ P) (s, z) / prob (margZ P) z) = 0 :=
          le_antisymm (hz.2 (Finset.mem_univ z))
            (mul_nonneg (prob_nonneg _ _) (div_nonneg (prob_nonneg _ _) (prob_nonneg _ _)))
        have hp0 : prob P (s, y, z) = 0 := by
          rcases mul_eq_zero.1 h0 with hyz0 | hsz
          · rw [prob_margYZ] at hyz0
            exact (Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦ prob_nonneg P (s', y, z)).1 hyz0 s
              (Finset.mem_univ s)
          · rw [div_eq_zero_iff] at hsz
            rcases hsz with hsz0 | hz0
            · rw [prob_margSZ] at hsz0
              exact (Finset.sum_eq_zero_iff_of_nonneg fun y' _ ↦ prob_nonneg P (s, y', z)).1
                hsz0 y (Finset.mem_univ y)
            · rw [prob_margZ] at hz0
              have hs0 := (Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦
                Finset.sum_nonneg fun y' _ ↦ prob_nonneg P (s', y', z)).1 hz0 s (Finset.mem_univ s)
              exact (Finset.sum_eq_zero_iff_of_nonneg fun y' _ ↦ prob_nonneg P (s, y', z)).1
                hs0 y (Finset.mem_univ y)
        simp [hp0]
      · congr 2
        rw [← mul_div_assoc, div_div_eq_mul_div, mul_comm (prob (margYZ P) (y, z))
          (prob (margSZ P) (s, z))]
    · rw [Finset.not_nonempty_iff_eq_empty] at hfZ
      have hsy0 : prob (margSY P) (s, y) = 0 := by simpa [hfZ] using hsum_num.symm
      rw [prob_condSgivenY, hsy0, zero_div, zero_mul, mul_zero]
      refine Finset.sum_nonneg fun z _ ↦ ?_
      rw [prob_margSY] at hsy0
      have hp0 := (Finset.sum_eq_zero_iff_of_nonneg fun z' _ ↦ prob_nonneg P (s, y, z')).1 hsy0 z
        (Finset.mem_univ z)
      simp [hp0]
  · push Not at hy
    have hy0 : prob (margY P) y = 0 := le_antisymm hy (prob_nonneg _ y)
    rw [← margYZ_fst P] at hy0
    refine Finset.sum_nonneg fun z _ ↦ ?_
    have hyz0 := prob_eq_zero_of_map_fst_eq_zero hy0 z
    rw [prob_margYZ] at hyz0
    refine Finset.sum_nonneg fun s _ ↦ ?_
    have hp0 := (Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦ prob_nonneg P (s', y, z)).1 hyz0 s
      (Finset.mem_univ s)
    simp [hp0]

private lemma sIConstr_deltaRedY (P : PMF (S × Y × Z)) :
    sIConstr deltaRedY (fun Q ↦ deltaRedY (swapYZ Q)) P = sIRed P := by
  rw [sIConstr_def, deltaRedY_def, deltaRedY_def, miSY_swapYZ, sIRed_def, iSZY_def]
  simp only [sub_sub_cancel]

end

/-- `I_red` arises from the UI construction applied to `deltaRedY`. -/
theorem pidRed_eq_pidConstr (S Y Z : Type*) [Fintype S] [Fintype Y] [Fintype Z] :
    pidRed S Y Z = pidConstr deltaRedY (fun P ↦ deltaRedY (swapYZ P)) := by
  ext P
  · rw [pidRed, pidConstr_sI]
    exact (sIConstr_deltaRedY P).symm
  · rw [pidRed, pidConstr_cI]; dsimp only
    rw [cIRed_def, cIConstr_eq_cmiSYZ_sub_uiConstrY]
    have h1 := sIConstr_eq_miSY_sub_uiConstrY deltaRedY (fun Q ↦ deltaRedY (swapYZ Q)) P
    rw [sIConstr_deltaRedY] at h1
    linarith [miSYZ_eq_miSZ_add_cmiSYZ P]
  · rw [pidRed, pidConstr_uIY]; dsimp only
    rw [uIYRed_def]
    have h1 := sIConstr_eq_miSY_sub_uiConstrY deltaRedY (fun Q ↦ deltaRedY (swapYZ Q)) P
    rw [sIConstr_deltaRedY] at h1
    linarith
  · rw [pidRed, pidConstr_uIZ]; dsimp only
    rw [uIZRed_def]
    have hcons := isConsistentUI_uiConstr deltaRedY (fun Q ↦ deltaRedY (swapYZ Q)) P
    have h1 := sIConstr_eq_miSY_sub_uiConstrY deltaRedY (fun Q ↦ deltaRedY (swapYZ Q)) P
    rw [sIConstr_deltaRedY] at h1
    linarith

/-- The Harder–Salge–Polani decomposition `I_red` forms a valid nonnegative bivariate PID. -/
theorem isNonnegBivariatePID_red (S Y Z : Type*) [Fintype S] [Fintype Y] [Fintype Z] :
    IsNonnegBivariatePID S Y Z sIRed cIRed uIYRed uIZRed := by
  have hconstr := isNonnegBivariatePID_uiConstr
    (deltaRedY (S := S) (Y := Y) (Z := Z)) (fun P ↦ deltaRedY (swapYZ P))
    deltaRedY_nonneg (fun P ↦ deltaRedY_nonneg (swapYZ P))
    (fun P ↦ le_min (deltaRedY_le_miSY P) (deltaRedY_le_cmiSYZ P))
    (fun P ↦ le_min (by simpa using deltaRedY_le_miSY (swapYZ P))
      (by rw [cmiSZY_def]; exact deltaRedY_le_cmiSYZ (swapYZ P)))
  have heq := pidRed_eq_pidConstr S Y Z
  have hsI : (pidRed S Y Z).sI = (pidConstr deltaRedY (fun P ↦ deltaRedY (swapYZ P))).sI :=
    congrArg BivariatePID.sI heq
  have hcI : (pidRed S Y Z).cI = (pidConstr deltaRedY (fun P ↦ deltaRedY (swapYZ P))).cI :=
    congrArg BivariatePID.cI heq
  have huIY : (pidRed S Y Z).uIY = (pidConstr deltaRedY (fun P ↦ deltaRedY (swapYZ P))).uIY :=
    congrArg BivariatePID.uIY heq
  have huIZ : (pidRed S Y Z).uIZ = (pidConstr deltaRedY (fun P ↦ deltaRedY (swapYZ P))).uIZ :=
    congrArg BivariatePID.uIZ heq
  change sIRed = sIConstr deltaRedY (fun P ↦ deltaRedY (swapYZ P)) at hsI
  change cIRed = cIConstr deltaRedY (fun P ↦ deltaRedY (swapYZ P)) at hcI
  change uIYRed = uiConstrY deltaRedY (fun P ↦ deltaRedY (swapYZ P)) at huIY
  change uIZRed = uiConstrZ deltaRedY (fun P ↦ deltaRedY (swapYZ P)) at huIZ
  rwa [hsI, hcI, huIY, huIZ]

end RedundantInfo

end Papers.arxiv_2204_10982
