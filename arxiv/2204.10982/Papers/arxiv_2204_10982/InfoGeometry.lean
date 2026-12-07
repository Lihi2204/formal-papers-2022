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

public import Papers.arxiv_2204_10982.Framework

/-!
# Exponential Geodesic Family and Generalized Pythagorean Theorem

Formalizes the Markov projections, exponential geodesic family $P^{(t)}$, uniqueness of the
minimizer $P^* = \arg\min_{t \in \mathbb{R}} D(P \Vert P^{(t)})$, and the Generalized Pythagorean
Theorem $D(P \Vert P_{S-Z-Y}) = D(P \Vert P^*) + D(P^* \Vert P_{S-Z-Y})$ from Section 2 of
`arXiv:2204.10982v2`.

## Main declarations

- **Markov projections & exponential geodesic family**: `markovSZY`, `markovSYZ`, `igWeight`,
  `igNorm`, `igCurve`, `igCurve_zero`, `igCurve_one`, `igCurve_swapYZ`.
- **Geodesic KL minimization & Generalized Pythagorean Theorem**: `exists_isMin_klDivReal_igCurve`,
  `igCurve_eq_of_isMin`, `pStarIG`, `pStarIG_swapYZ`, `pythagorean_ig_right`,
  `pythagorean_ig_left`.

## Source correspondence

- `CAD-PID.tex` (Section 2 ).

## Formalization Notes

- None in this module.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set InformationTheory

namespace Papers.arxiv_2204_10982

section GeodesicFamily

variable {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]

/-- Markov distribution `P_{S-Z-Y}(s, y, z) = P(y, z) P(s | z)`. -/
def markovSZY (P : PMF (S × Y × Z)) : PMF (S × Y × Z) :=
  pmfOfReal (fun x : S × Y × Z ↦
      prob (margYZ P) (x.2.1, x.2.2) * (prob (margSZ P) (x.1, x.2.2) / prob (margZ P) x.2.2))
    (fun x ↦ mul_nonneg (prob_nonneg _ _) (div_nonneg (prob_nonneg _ _) (prob_nonneg _ _)))
    (by
      rw [Fintype.sum_prod_type]
      calc ∑ s : S, ∑ x : Y × Z,
              prob (margYZ P) (x.1, x.2) * (prob (margSZ P) (s, x.2) / prob (margZ P) x.2)
          = ∑ z : Z, (∑ y : Y, prob (margYZ P) (y, z)) *
              ((∑ s : S, prob (margSZ P) (s, z)) / prob (margZ P) z) := by
                rw [Finset.sum_comm]
                simp_rw [Fintype.sum_prod_type]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun z _ ↦ ?_
                rw [Finset.sum_comm]
                simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div]
        _ = ∑ z : Z, prob (margZ P) z := by
                refine Finset.sum_congr rfl fun z _ ↦ ?_
                have hy : ∑ y : Y, prob (margYZ P) (y, z) = prob (margZ P) z := by
                  rw [← margYZ_snd P, prob_map_snd]
                have hs : ∑ s : S, prob (margSZ P) (s, z) = prob (margZ P) z := by
                  rw [← margSZ_snd P, prob_map_snd]
                rw [hy, hs]
                by_cases hz : prob (margZ P) z = 0
                · simp [hz]
                · rw [div_self hz, mul_one]
        _ = 1 := sum_prob_eq_one _)

@[simp, grind =]
lemma prob_markovSZY (P : PMF (S × Y × Z)) (s : S) (y : Y) (z : Z) :
    prob (markovSZY P) (s, y, z) =
      prob (margYZ P) (y, z) * (prob (margSZ P) (s, z) / prob (margZ P) z) :=
  prob_pmfOfReal _ _ _ (s, y, z)

/-- Markov distribution `P_{S-Y-Z}(s, y, z) = P(y, z) P(s | y)`. -/
def markovSYZ (P : PMF (S × Y × Z)) : PMF (S × Y × Z) :=
  swapYZ (markovSZY (swapYZ P))

omit [Fintype S] [Fintype Y] [Fintype Z] in
private lemma prob_margYZ_swapYZ {S Y Z : Type*} [Finite S] [Finite Y] [Finite Z]
    (P : PMF (S × Y × Z)) (z : Z) (y : Y) :
    prob (margYZ (swapYZ P)) (z, y) = prob (margYZ P) (y, z) := by
  let _ := Fintype.ofFinite S
  let _ := Fintype.ofFinite Y
  let _ := Fintype.ofFinite Z
  rw [prob_margYZ, prob_margYZ]
  exact Finset.sum_congr rfl fun s _ ↦ prob_swapYZ P s z y

@[simp, grind =]
lemma prob_markovSYZ (P : PMF (S × Y × Z)) (s : S) (y : Y) (z : Z) :
    prob (markovSYZ P) (s, y, z) =
      prob (margYZ P) (y, z) * (prob (margSY P) (s, y) / prob (margY P) y) := by
  rw [markovSYZ, prob_swapYZ, prob_markovSZY, prob_margYZ_swapYZ, margSZ_swapYZ, margZ_swapYZ]

@[simp]
lemma markovSZY_swapYZ (P : PMF (S × Y × Z)) :
    markovSZY (swapYZ P) = swapYZ (markovSYZ P) := by
  rw [markovSYZ, swapYZ_swapYZ]

@[simp]
lemma markovSYZ_swapYZ (P : PMF (S × Y × Z)) :
    markovSYZ (swapYZ P) = swapYZ (markovSZY P) := by
  rw [markovSYZ, swapYZ_swapYZ]

lemma IsFullSupport.markovSZY {P : PMF (S × Y × Z)} (hP : IsFullSupport P) :
    IsFullSupport (Papers.arxiv_2204_10982.markovSZY P) := fun ⟨s, y, z⟩ ↦ by
  rw [prob_markovSZY]
  exact mul_pos (hP.margYZ (y, z)) (div_pos (hP.margSZ (s, z)) (hP.margZ z))

lemma IsFullSupport.markovSYZ {P : PMF (S × Y × Z)} (hP : IsFullSupport P) :
    IsFullSupport (Papers.arxiv_2204_10982.markovSYZ P) := by
  rw [Papers.arxiv_2204_10982.markovSYZ]
  exact hP.swapYZ.markovSZY.swapYZ

lemma klDivReal_markovSZY {P : PMF (S × Y × Z)} (hP : IsFullSupport P) :
    klDivReal P (markovSZY P) = cmiSYZ P := by
  rw [klDivReal_def, cmiSYZ_def, condMutualInfo_def, condEntropy_def, condEntropy_def,
    condEntropy_def]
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
  simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2; ext y
    rw [Finset.sum_comm]
  conv_lhs =>
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun s _ ↦
    Finset.sum_congr rfl fun z _ ↦ ?_
  have hp_pos := hP (s, y, z)
  have hsz_pos := hP.margSZ (s, z)
  have hyz_pos := hP.margYZ (y, z)
  have hz_pos := hP.margZ z
  rw [prob_markovSZY, Real.log_div hz_pos.ne' hsz_pos.ne', Real.log_div hz_pos.ne' hyz_pos.ne',
    Real.log_div hz_pos.ne' hp_pos.ne',
    Real.log_div hp_pos.ne' (mul_pos hyz_pos (div_pos hsz_pos hz_pos)).ne',
    Real.log_mul hyz_pos.ne' (div_pos hsz_pos hz_pos).ne', Real.log_div hsz_pos.ne' hz_pos.ne']
  ring

lemma klDivReal_swapYZ {P Q : PMF (S × Y × Z)} :
    klDivReal (swapYZ P) (swapYZ Q) = klDivReal P Q := by
  rw [klDivReal_def, klDivReal_def, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  rw [prob_swapYZ, prob_swapYZ]

lemma klDivReal_markovSYZ {P : PMF (S × Y × Z)} (hP : IsFullSupport P) :
    klDivReal P (markovSYZ P) = cmiSZY P := by
  rw [← klDivReal_swapYZ (P := P) (Q := markovSYZ P), ← markovSZY_swapYZ,
    klDivReal_markovSZY hP.swapYZ]
  rfl

end GeodesicFamily

section GeodesicWeights

/-- Unnormalized weight `P(y, z) P(s | y)^t P(s | z)^(1 - t)` along the exponential geodesic. -/
def igWeight {S Y Z : Type*} (P : PMF (S × Y × Z)) (t : ℝ) (x : S × Y × Z) : ℝ :=
  prob (margYZ P) (x.2.1, x.2.2) *
    (prob (margSY P) (x.1, x.2.1) / prob (margY P) x.2.1) ^ t *
    (prob (margSZ P) (x.1, x.2.2) / prob (margZ P) x.2.2) ^ (1 - t)

lemma igWeight_nonneg {S Y Z : Type*} (P : PMF (S × Y × Z)) (t : ℝ) (x : S × Y × Z) :
    0 ≤ igWeight P t x :=
  mul_nonneg (mul_nonneg (prob_nonneg _ _) (Real.rpow_nonneg (div_nonneg (prob_nonneg _ _)
    (prob_nonneg _ _)) _)) (Real.rpow_nonneg (div_nonneg (prob_nonneg _ _) (prob_nonneg _ _)) _)

lemma igWeight_pos {S Y Z : Type*} [Finite S] [Finite Y] [Finite Z]
    {P : PMF (S × Y × Z)} (hP : IsFullSupport P)
    (t : ℝ) (x : S × Y × Z) : 0 < igWeight P t x :=
  mul_pos
    (mul_pos (hP.margYZ (x.2.1, x.2.2))
      (Real.rpow_pos_of_pos (div_pos (hP.margSY (x.1, x.2.1)) (hP.margY x.2.1)) _))
    (Real.rpow_pos_of_pos (div_pos (hP.margSZ (x.1, x.2.2)) (hP.margZ x.2.2)) _)

end GeodesicWeights

section GeodesicCurve

variable {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]

/-- Partition function `c_t = ∑_{s, y, z} P(y, z) P(s | y)^t P(s | z)^(1 - t)`. -/
def igNorm (P : PMF (S × Y × Z)) (t : ℝ) : ℝ := ∑ x : S × Y × Z, igWeight P t x

lemma igNorm_pos {P : PMF (S × Y × Z)} (hP : IsFullSupport P) (t : ℝ) : 0 < igNorm P t := by
  obtain ⟨x₀, _⟩ := P.support_nonempty
  exact lt_of_lt_of_le (igWeight_pos hP t x₀)
    (Finset.single_le_sum (fun x _ ↦ igWeight_nonneg P t x) (Finset.mem_univ x₀))

/-- Exponential geodesic family
`P^{(t)}(s, y, z) = (1 / c_t) P(y, z) P(s | y)^t P(s | z)^(1 - t)`. -/
def igCurve (P : PMF (S × Y × Z)) (t : ℝ) : PMF (S × Y × Z) :=
  if h : 0 < igNorm P t then
    pmfOfReal (fun x ↦ igWeight P t x / igNorm P t)
      (fun x ↦ div_nonneg (igWeight_nonneg P t x) h.le)
      (by rw [← Finset.sum_div, ← igNorm, div_self h.ne'])
  else P

lemma prob_igCurve {P : PMF (S × Y × Z)} (hP : IsFullSupport P) (t : ℝ) (x : S × Y × Z) :
    prob (igCurve P t) x = igWeight P t x / igNorm P t := by
  simp only [igCurve, igNorm_pos hP t, ↓reduceDIte, prob_pmfOfReal]

lemma IsFullSupport.igCurve {P : PMF (S × Y × Z)} (hP : IsFullSupport P) (t : ℝ) :
    IsFullSupport (Papers.arxiv_2204_10982.igCurve P t) := fun x ↦ by
  rw [prob_igCurve hP]
  exact div_pos (igWeight_pos hP t x) (igNorm_pos hP t)

lemma igCurve_swapYZ {P : PMF (S × Y × Z)} (hP : IsFullSupport P) (t : ℝ) :
    igCurve (swapYZ P) (1 - t) = swapYZ (igCurve P t) := by
  refine pmf_ext_prob fun ⟨s, z, y⟩ ↦ ?_
  have hw : ∀ s' z' y', igWeight (swapYZ P) (1 - t) (s', z', y') = igWeight P t (s', y', z') := by
    intro s' z' y'
    rw [igWeight, igWeight, prob_margYZ_swapYZ, margSY_swapYZ, margY_swapYZ, margSZ_swapYZ,
      margZ_swapYZ, sub_sub_cancel]
    ring
  have hnorm : igNorm (swapYZ P) (1 - t) = igNorm P t := by
    rw [igNorm, igNorm, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ ↦ Finset.sum_congr rfl fun z' _ ↦ ?_
    exact hw s' z' y'
  rw [prob_swapYZ, prob_igCurve hP.swapYZ, prob_igCurve hP, hw, hnorm]

lemma igCurve_zero {P : PMF (S × Y × Z)} (hP : IsFullSupport P) :
    igCurve P 0 = markovSZY P := by
  refine pmf_ext_prob fun ⟨s, y, z⟩ ↦ ?_
  have hw : ∀ x : S × Y × Z, igWeight P 0 x = prob (markovSZY P) x := fun ⟨s', y', z'⟩ ↦ by
    rw [igWeight, Real.rpow_zero, mul_one, sub_zero, Real.rpow_one, prob_markovSZY]
  have hnorm : igNorm P 0 = 1 := by
    simp_rw [igNorm, hw, sum_prob_eq_one]
  rw [prob_igCurve hP, hw, hnorm, div_one]

lemma igCurve_one {P : PMF (S × Y × Z)} (hP : IsFullSupport P) :
    igCurve P 1 = markovSYZ P := by
  have h := igCurve_swapYZ hP.swapYZ 0
  rw [sub_zero, swapYZ_swapYZ, igCurve_zero hP.swapYZ, markovSZY_swapYZ, swapYZ_swapYZ] at h
  exact h

end GeodesicCurve

section GeodesicOptimization

variable {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]

/-- Pointwise log-likelihood ratio between `P(s | y)` and `P(s | z)` generating the
exponential geodesic `igCurve P`. -/
def igEta (P : PMF (S × Y × Z)) (x : S × Y × Z) : ℝ :=
  Real.log ((prob (margSY P) (x.1, x.2.1) / prob (margY P) x.2.1) /
    (prob (margSZ P) (x.1, x.2.2) / prob (margZ P) x.2.2))

lemma igWeight_eq_markovSZY_mul_exp {P : PMF (S × Y × Z)} (hP : IsFullSupport P)
    (t : ℝ) (x : S × Y × Z) :
    igWeight P t x = prob (markovSZY P) x * Real.exp (t * igEta P x) := by
  rcases x with ⟨s, y, z⟩
  have ha : 0 < prob (margSY P) (s, y) / prob (margY P) y := div_pos (hP.margSY _) (hP.margY _)
  have hb : 0 < prob (margSZ P) (s, z) / prob (margZ P) z := div_pos (hP.margSZ _) (hP.margZ _)
  rw [igWeight, prob_markovSZY, igEta, mul_comm t _, ← Real.rpow_def_of_pos (div_pos ha hb),
    Real.div_rpow ha.le hb.le, Real.rpow_sub hb, Real.rpow_one]
  ring

lemma klDivReal_igCurve_formula {P : PMF (S × Y × Z)} (hP : IsFullSupport P) (t : ℝ) :
    klDivReal P (igCurve P t) = klDivReal P (markovSZY P) +
      Real.log (∑ x : S × Y × Z, prob (markovSZY P) x *
        Real.exp (t * (igEta P x - ∑ y : S × Y × Z, prob P y * igEta P y))) := by
  let mu := ∑ x : S × Y × Z, prob P x * igEta P x
  let delta : S × Y × Z → ℝ := fun x ↦ igEta P x - mu
  let g : ℝ → ℝ := fun u ↦ ∑ x : S × Y × Z, prob (markovSZY P) x * Real.exp (u * delta x)
  change klDivReal P (igCurve P t) = klDivReal P (markovSZY P) + Real.log (g t)
  have hg_pos : 0 < g t := by
    obtain ⟨x₀, _⟩ := P.support_nonempty
    exact lt_of_lt_of_le (mul_pos (hP.markovSZY x₀) (Real.exp_pos _))
      (Finset.single_le_sum (f := fun x : S × Y × Z ↦ prob (markovSZY P) x * Real.exp (t * delta x))
        (fun x _ ↦ mul_nonneg (prob_nonneg _ _) (Real.exp_pos _).le) (Finset.mem_univ x₀))
  have hnorm_eq : igNorm P t = Real.exp (t * mu) * g t := by
    rw [igNorm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [igWeight_eq_markovSZY_mul_exp hP t x]
    have hexp : Real.exp (t * igEta P x) = Real.exp (t * mu) * Real.exp (t * delta x) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [delta]
      ring
    rw [hexp]
    ring
  have hlog_norm : Real.log (igNorm P t) = t * mu + Real.log (g t) := by
    rw [hnorm_eq, Real.log_mul (Real.exp_pos _).ne' hg_pos.ne', Real.log_exp]
  rw [klDivReal_def, klDivReal_def]
  have hterm : ∀ x : S × Y × Z,
      prob P x * Real.log (prob P x / prob (igCurve P t) x) =
      prob P x * Real.log (prob P x / prob (markovSZY P) x) -
        t * (prob P x * igEta P x) + prob P x * Real.log (igNorm P t) := fun x ↦ by
    rw [prob_igCurve hP t x, igWeight_eq_markovSZY_mul_exp hP t x]
    have hp := (hP x).ne'
    have hm := (hP.markovSZY x).ne'
    have hn := (igNorm_pos hP t).ne'
    have he := (Real.exp_pos (t * igEta P x)).ne'
    rw [div_div_eq_mul_div, Real.log_div (mul_ne_zero hp hn) (mul_ne_zero hm he),
      Real.log_mul hp hn, Real.log_mul hm he, Real.log_exp, Real.log_div hp hm]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, sum_prob_eq_one, one_mul, hlog_norm]
  change (∑ x : S × Y × Z, prob P x * Real.log (prob P x / prob (markovSZY P) x)) -
    t * mu + (t * mu + Real.log (g t)) =
    (∑ x : S × Y × Z, prob P x * Real.log (prob P x / prob (markovSZY P) x)) + Real.log (g t)
  ring

/-- Existence of a global minimizer `t* ∈ ℝ` for `t ↦ D(P ‖ P^{(t)})`. -/
theorem exists_isMin_klDivReal_igCurve {P : PMF (S × Y × Z)} (hP : IsFullSupport P) :
    ∃ tstar : ℝ, IsMinOn (fun t : ℝ ↦ klDivReal P (igCurve P t)) Set.univ tstar := by
  let mu := ∑ x : S × Y × Z, prob P x * igEta P x
  let delta : S × Y × Z → ℝ := fun x ↦ igEta P x - mu
  let g : ℝ → ℝ := fun u ↦ ∑ x : S × Y × Z, prob (markovSZY P) x * Real.exp (u * delta x)
  have hg_pos : ∀ u : ℝ, 0 < g u := fun u ↦ by
    obtain ⟨x₀, _⟩ := P.support_nonempty
    exact lt_of_lt_of_le (mul_pos (hP.markovSZY x₀) (Real.exp_pos _))
      (Finset.single_le_sum (f := fun x : S × Y × Z ↦ prob (markovSZY P) x * Real.exp (u * delta x))
        (fun x _ ↦ mul_nonneg (prob_nonneg _ _) (Real.exp_pos _).le) (Finset.mem_univ x₀))
  have hg_cont : Continuous g := by
    refine continuous_iff_continuousAt.2 fun _ ↦ tendsto_sum_univ fun x ↦ ?_
    exact (continuous_const.mul (Real.continuous_exp.comp
      (continuous_id.mul continuous_const))).continuousAt
  have hg_zero : g 0 = 1 := by
    simp [g, sum_prob_eq_one]
  by_cases hconst : ∀ x : S × Y × Z, delta x = 0
  · refine ⟨0, fun t _ ↦ ?_⟩
    dsimp only [Set.mem_ofPred_eq]
    rw [klDivReal_igCurve_formula hP 0, klDivReal_igCurve_formula hP t]
    change klDivReal P (markovSZY P) + Real.log (g 0) ≤
      klDivReal P (markovSZY P) + Real.log (g t)
    have hgt : g t = 1 := by simp [g, hconst, sum_prob_eq_one]
    rw [hg_zero, hgt]
  · push Not at hconst
    obtain ⟨x₀, hx₀⟩ := hconst
    have hsum_delta : ∑ x : S × Y × Z, prob P x * delta x = 0 := by
      simp_rw [delta, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_prob_eq_one, one_mul]
      change mu - mu = 0
      ring
    have hex_pos : ∃ xp : S × Y × Z, 0 < delta xp := by
      by_contra hnp
      push Not at hnp
      have hterm0 : ∀ x ∈ (Finset.univ : Finset (S × Y × Z)), -(prob P x * delta x) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
          neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (prob_nonneg P x) (hnp x))).1
          (by rw [Finset.sum_neg_distrib, hsum_delta, neg_zero])
      have hx0_eq : delta x₀ = 0 := by
        have h := neg_eq_zero.1 (hterm0 x₀ (Finset.mem_univ x₀))
        exact (mul_eq_zero.1 h).resolve_left (hP x₀).ne'
      exact hx₀ hx0_eq
    have hex_neg : ∃ xn : S × Y × Z, delta xn < 0 := by
      by_contra hnn
      push Not at hnn
      have hterm0 : ∀ x ∈ (Finset.univ : Finset (S × Y × Z)), prob P x * delta x = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
          mul_nonneg (prob_nonneg P x) (hnn x)).1 hsum_delta
      have hx0_eq : delta x₀ = 0 :=
        (mul_eq_zero.1 (hterm0 x₀ (Finset.mem_univ x₀))).resolve_left (hP x₀).ne'
      exact hx₀ hx0_eq
    obtain ⟨xp, hxp⟩ := hex_pos
    obtain ⟨xn, hxn⟩ := hex_neg
    let Rp : ℝ := max 0 (Real.log (2 / prob (markovSZY P) xp) / delta xp)
    let Rn : ℝ := max 0 (Real.log (2 / prob (markovSZY P) xn) / (-delta xn))
    let R : ℝ := max Rp Rn
    have hR_nonneg : 0 ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
    obtain ⟨tstar, _, htstar_min⟩ :=
      (isCompact_Icc (a := -R) (b := R)).exists_isMinOn ⟨0, neg_nonpos.2 hR_nonneg, hR_nonneg⟩
        hg_cont.continuousOn
    have hg_min_univ : ∀ t : ℝ, g tstar ≤ g t := by
      intro t
      by_cases ht : t ∈ Set.Icc (-R) R
      · exact htstar_min ht
      · rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
        have htstar_le_one : g tstar ≤ 1 :=
          (htstar_min ⟨neg_nonpos.2 hR_nonneg, hR_nonneg⟩).trans_eq hg_zero
        rcases ht with ht_lt | ht_gt
        · have hle_negR : t ≤ -Rn := le_trans ht_lt.le (neg_le_neg (le_max_right Rp Rn))
          have hge_log : Real.log (2 / prob (markovSZY P) xn) ≤ t * delta xn := by
            have h1 : Real.log (2 / prob (markovSZY P) xn) / (-delta xn) ≤ -t :=
              (le_max_right 0 _).trans (le_neg.2 hle_negR)
            rw [div_le_iff₀ (neg_pos.2 hxn)] at h1
            linarith
          have hexp2 : 2 / prob (markovSZY P) xn ≤ Real.exp (t * delta xn) :=
            (Real.exp_log (div_pos (by norm_num) (hP.markovSZY xn))).symm.trans_le
              (Real.exp_le_exp.2 hge_log)
          have hterm2 : 2 ≤ prob (markovSZY P) xn * Real.exp (t * delta xn) := by
            rwa [div_le_iff₀ (hP.markovSZY xn), mul_comm] at hexp2
          have hgt2 : 2 ≤ g t := hterm2.trans (Finset.single_le_sum
            (f := fun x : S × Y × Z ↦ prob (markovSZY P) x * Real.exp (t * delta x))
            (fun x _ ↦ mul_nonneg (prob_nonneg _ _) (Real.exp_pos _).le) (Finset.mem_univ xn))
          linarith
        · have hge_Rp : Rp ≤ t := le_trans (le_max_left Rp Rn) ht_gt.le
          have hge_log : Real.log (2 / prob (markovSZY P) xp) ≤ t * delta xp := by
            have h1 : Real.log (2 / prob (markovSZY P) xp) / delta xp ≤ t :=
              (le_max_right 0 _).trans hge_Rp
            rwa [div_le_iff₀ hxp] at h1
          have hexp2 : 2 / prob (markovSZY P) xp ≤ Real.exp (t * delta xp) :=
            (Real.exp_log (div_pos (by norm_num) (hP.markovSZY xp))).symm.trans_le
              (Real.exp_le_exp.2 hge_log)
          have hterm2 : 2 ≤ prob (markovSZY P) xp * Real.exp (t * delta xp) := by
            rwa [div_le_iff₀ (hP.markovSZY xp), mul_comm] at hexp2
          have hgt2 : 2 ≤ g t := hterm2.trans (Finset.single_le_sum
            (f := fun x : S × Y × Z ↦ prob (markovSZY P) x * Real.exp (t * delta x))
            (fun x _ ↦ mul_nonneg (prob_nonneg _ _) (Real.exp_pos _).le) (Finset.mem_univ xp))
          linarith
    refine ⟨tstar, fun t _ ↦ ?_⟩
    dsimp only [Set.mem_ofPred_eq]
    rw [klDivReal_igCurve_formula hP tstar, klDivReal_igCurve_formula hP t]
    exact add_le_add_right (Real.log_le_log (hg_pos tstar) (hg_min_univ t)) _

/-- Uniqueness of the optimal exponential geodesic distribution `P^*`. -/
theorem igCurve_eq_of_isMin {P : PMF (S × Y × Z)} (hP : IsFullSupport P)
    {t₁ t₂ : ℝ}
    (ht₁ : IsMinOn (fun t : ℝ ↦ klDivReal P (igCurve P t)) Set.univ t₁)
    (ht₂ : IsMinOn (fun t : ℝ ↦ klDivReal P (igCurve P t)) Set.univ t₂) :
    igCurve P t₁ = igCurve P t₂ := by
  let mu := ∑ x : S × Y × Z, prob P x * igEta P x
  let delta : S × Y × Z → ℝ := fun x ↦ igEta P x - mu
  let g : ℝ → ℝ := fun u ↦ ∑ x : S × Y × Z, prob (markovSZY P) x * Real.exp (u * delta x)
  have hg_pos : ∀ u : ℝ, 0 < g u := fun u ↦ by
    obtain ⟨x₀, _⟩ := P.support_nonempty
    exact lt_of_lt_of_le (mul_pos (hP.markovSZY x₀) (Real.exp_pos _))
      (Finset.single_le_sum (f := fun x : S × Y × Z ↦ prob (markovSZY P) x * Real.exp (u * delta x))
        (fun x _ ↦ mul_nonneg (prob_nonneg _ _) (Real.exp_pos _).le) (Finset.mem_univ x₀))
  by_cases hconst : ∀ x : S × Y × Z, delta x = 0
  · have hcurve : ∀ t : ℝ, igCurve P t = markovSZY P := fun t ↦ by
      refine pmf_ext_prob fun x ↦ ?_
      have hw : ∀ x' : S × Y × Z, igWeight P t x' = prob (markovSZY P) x' * Real.exp (t * mu) :=
        fun x' ↦ by
          rw [igWeight_eq_markovSZY_mul_exp hP t x']
          have hdx : igEta P x' = mu := sub_eq_zero.1 (hconst x')
          rw [hdx]
      have hn : igNorm P t = Real.exp (t * mu) := by
        rw [igNorm]
        simp_rw [hw, ← Finset.sum_mul, sum_prob_eq_one, one_mul]
      rw [prob_igCurve hP t x, hw x, hn, mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
    rw [hcurve t₁, hcurve t₂]
  · push Not at hconst
    obtain ⟨x₀, hx₀⟩ := hconst
    have h12 : t₁ = t₂ := by
      by_contra hne
      let tm : ℝ := (1 / 2 : ℝ) * t₁ + (1 / 2 : ℝ) * t₂
      have hterm_le : ∀ x : S × Y × Z,
          prob (markovSZY P) x * Real.exp (tm * delta x) ≤
          (1 / 2 : ℝ) * (prob (markovSZY P) x * Real.exp (t₁ * delta x)) +
            (1 / 2 : ℝ) * (prob (markovSZY P) x * Real.exp (t₂ * delta x)) := fun x ↦ by
        have hconv := convexOn_exp.2 (Set.mem_univ (t₁ * delta x)) (Set.mem_univ (t₂ * delta x))
          (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
        simp only [smul_eq_mul] at hconv
        have hexp_eq : tm * delta x = (1 / 2 : ℝ) * (t₁ * delta x) + (1 / 2 : ℝ) * (t₂ * delta x) :=
          by dsimp [tm]; ring
        rw [hexp_eq]
        have hm := mul_le_mul_of_nonneg_left hconv (prob_nonneg (markovSZY P) x)
        linarith
      have hne_mul : t₁ * delta x₀ ≠ t₂ * delta x₀ := fun h ↦ hne (mul_right_cancel₀ hx₀ h)
      have hsconv := strictConvexOn_exp.2 (Set.mem_univ (t₁ * delta x₀))
        (Set.mem_univ (t₂ * delta x₀)) hne_mul (by norm_num) (by norm_num)
        (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
      simp only [smul_eq_mul] at hsconv
      have hexp_eq0 : tm * delta x₀ =
          (1 / 2 : ℝ) * (t₁ * delta x₀) + (1 / 2 : ℝ) * (t₂ * delta x₀) := by dsimp [tm]; ring
      have hterm_lt : prob (markovSZY P) x₀ * Real.exp (tm * delta x₀) <
          (1 / 2 : ℝ) * (prob (markovSZY P) x₀ * Real.exp (t₁ * delta x₀)) +
            (1 / 2 : ℝ) * (prob (markovSZY P) x₀ * Real.exp (t₂ * delta x₀)) := by
        rw [hexp_eq0]
        have hm := mul_lt_mul_of_pos_left hsconv (hP.markovSZY x₀)
        linarith
      have hsum_lt : g tm < (1 / 2 : ℝ) * g t₁ + (1 / 2 : ℝ) * g t₂ := by
        have hs := Finset.sum_lt_sum (fun x _ ↦ hterm_le x) ⟨x₀, Finset.mem_univ x₀, hterm_lt⟩
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
        exact hs
      have hgt12 : g t₁ = g t₂ := by
        have hkl1 : klDivReal P (igCurve P t₁) ≤ klDivReal P (igCurve P t₂) :=
          ht₁ (Set.mem_univ t₂)
        have hkl2 : klDivReal P (igCurve P t₂) ≤ klDivReal P (igCurve P t₁) :=
          ht₂ (Set.mem_univ t₁)
        rw [klDivReal_igCurve_formula hP t₁, klDivReal_igCurve_formula hP t₂] at hkl1 hkl2
        exact Real.log_injOn_pos (hg_pos t₁) (hg_pos t₂) (by linarith)
      have hkl_m : klDivReal P (igCurve P tm) < klDivReal P (igCurve P t₁) := by
        rw [klDivReal_igCurve_formula hP tm, klDivReal_igCurve_formula hP t₁]
        exact add_lt_add_right (Real.log_lt_log (hg_pos tm) (by linarith)) _
      exact absurd (ht₁ (Set.mem_univ tm)) (not_le.2 hkl_m)
    subst h12
    rfl

/-- Optimal exponential geodesic distribution `P^* = argmin_{t ∈ ℝ} D(P ‖ P^{(t)})`. -/
def pStarIG (P : PMF (S × Y × Z)) (hP : IsFullSupport P) : PMF (S × Y × Z) :=
  igCurve P (Classical.choose (exists_isMin_klDivReal_igCurve hP))

lemma pStarIG_eq_of_isMin {P : PMF (S × Y × Z)} (hP : IsFullSupport P) {t : ℝ}
    (ht : IsMinOn (fun u : ℝ ↦ klDivReal P (igCurve P u)) Set.univ t) :
    pStarIG P hP = igCurve P t :=
  igCurve_eq_of_isMin hP (Classical.choose_spec (exists_isMin_klDivReal_igCurve hP)) ht

lemma IsFullSupport.pStarIG {P : PMF (S × Y × Z)} (hP : IsFullSupport P) :
    IsFullSupport (Papers.arxiv_2204_10982.pStarIG P hP) :=
  hP.igCurve _

@[simp]
lemma pStarIG_swapYZ {P : PMF (S × Y × Z)} (hP : IsFullSupport P) :
    pStarIG (swapYZ P) hP.swapYZ = swapYZ (pStarIG P hP) := by
  let tstar := Classical.choose (exists_isMin_klDivReal_igCurve hP)
  have htstar : IsMinOn (fun u : ℝ ↦ klDivReal P (igCurve P u)) Set.univ tstar :=
    Classical.choose_spec (exists_isMin_klDivReal_igCurve hP)
  have hmin_swap : IsMinOn (fun u : ℝ ↦ klDivReal (swapYZ P) (igCurve (swapYZ P) u))
      Set.univ (1 - tstar) := by
    intro u _
    dsimp only [Set.mem_ofPred_eq]
    have hu : igCurve (swapYZ P) u = swapYZ (igCurve P (1 - u)) := by
      simpa using igCurve_swapYZ hP (1 - u)
    have hts : igCurve (swapYZ P) (1 - tstar) = swapYZ (igCurve P tstar) :=
      igCurve_swapYZ hP tstar
    rw [hu, hts, klDivReal_swapYZ, klDivReal_swapYZ]
    exact htstar (Set.mem_univ (1 - u))
  rw [pStarIG_eq_of_isMin hP.swapYZ hmin_swap, igCurve_swapYZ hP tstar]
  rfl

/-- **Generalized Pythagorean Theorem** for `I_IG`:
`D(P ‖ P_{S-Z-Y}) = D(P ‖ P^*) + D(P^* ‖ P_{S-Z-Y})`. -/
theorem pythagorean_ig_right {P : PMF (S × Y × Z)} (hP : IsFullSupport P) :
    klDivReal P (markovSZY P) =
      klDivReal P (pStarIG P hP) + klDivReal (pStarIG P hP) (markovSZY P) := by
  let tstar := Classical.choose (exists_isMin_klDivReal_igCurve hP)
  have htstar : IsMinOn (fun u : ℝ ↦ klDivReal P (igCurve P u)) Set.univ tstar :=
    Classical.choose_spec (exists_isMin_klDivReal_igCurve hP)
  have hpstar : pStarIG P hP = igCurve P tstar := rfl
  let mu := ∑ x : S × Y × Z, prob P x * igEta P x
  let delta : S × Y × Z → ℝ := fun x ↦ igEta P x - mu
  let g : ℝ → ℝ := fun u ↦ ∑ x : S × Y × Z, prob (markovSZY P) x * Real.exp (u * delta x)
  have hg_pos : 0 < g tstar := by
    obtain ⟨x₀, _⟩ := P.support_nonempty
    exact lt_of_lt_of_le (mul_pos (hP.markovSZY x₀) (Real.exp_pos _))
      (Finset.single_le_sum
        (f := fun x : S × Y × Z ↦ prob (markovSZY P) x * Real.exp (tstar * delta x))
        (fun x _ ↦ mul_nonneg (prob_nonneg _ _) (Real.exp_pos _).le) (Finset.mem_univ x₀))
  have hg_min : IsMinOn g Set.univ tstar := by
    intro u _
    dsimp only [Set.mem_ofPred_eq]
    have hkl : klDivReal P (igCurve P tstar) ≤ klDivReal P (igCurve P u) :=
      htstar (Set.mem_univ u)
    rw [klDivReal_igCurve_formula hP tstar, klDivReal_igCurve_formula hP u] at hkl
    have hgu_pos : 0 < g u := by
      obtain ⟨x₀, _⟩ := P.support_nonempty
      exact lt_of_lt_of_le (mul_pos (hP.markovSZY x₀) (Real.exp_pos _))
        (Finset.single_le_sum
          (f := fun x : S × Y × Z ↦ prob (markovSZY P) x * Real.exp (u * delta x))
          (fun x _ ↦ mul_nonneg (prob_nonneg _ _) (Real.exp_pos _).le) (Finset.mem_univ x₀))
    exact (Real.log_le_log_iff hg_pos hgu_pos).1 (by linarith)
  have hderiv : HasDerivAt g
      (∑ x : S × Y × Z, prob (markovSZY P) x * (delta x * Real.exp (tstar * delta x))) tstar := by
    have hterm : ∀ x ∈ (Finset.univ : Finset (S × Y × Z)),
        HasDerivAt (fun u : ℝ ↦ prob (markovSZY P) x * Real.exp (u * delta x))
          (prob (markovSZY P) x * (delta x * Real.exp (tstar * delta x))) tstar := fun x _ ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ u * delta x) (1 * delta x) tstar :=
        (hasDerivAt_id tstar).mul_const (delta x)
      rw [one_mul] at h1
      simpa [mul_comm] using h1.exp.const_mul (prob (markovSZY P) x)
    exact HasDerivAt.fun_sum hterm
  have hderiv0 :
      ∑ x : S × Y × Z, prob (markovSZY P) x * (delta x * Real.exp (tstar * delta x)) = 0 :=
    hderiv.deriv ▸ (hg_min.isLocalMin Filter.univ_mem).deriv_eq_zero
  have hexp_eta : ∑ x : S × Y × Z, prob (pStarIG P hP) x * igEta P x = mu := by
    have hsum_delta0 : ∑ x : S × Y × Z, prob (pStarIG P hP) x * delta x = 0 := by
      have hterm : ∀ x : S × Y × Z,
          prob (pStarIG P hP) x * delta x =
          (prob (markovSZY P) x * (delta x * Real.exp (tstar * delta x))) / g tstar := fun x ↦ by
        rw [hpstar, prob_igCurve hP tstar x, igWeight_eq_markovSZY_mul_exp hP tstar x]
        have hnorm : igNorm P tstar = Real.exp (tstar * mu) * g tstar := by
          rw [igNorm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x' _ ↦ ?_
          rw [igWeight_eq_markovSZY_mul_exp hP tstar x',
            show tstar * igEta P x' = tstar * mu + tstar * delta x' by dsimp [delta]; ring,
            Real.exp_add]
          ring
        rw [hnorm, show tstar * igEta P x = tstar * mu + tstar * delta x by dsimp [delta]; ring,
          Real.exp_add]
        have he := (Real.exp_pos (tstar * mu)).ne'
        field_simp [he, hg_pos.ne']
      simp_rw [hterm, ← Finset.sum_div, hderiv0, zero_div]
    simp_rw [delta, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_prob_eq_one,
      one_mul] at hsum_delta0
    exact sub_eq_zero.1 hsum_delta0
  have hnorm_eq : igNorm P tstar = Real.exp (tstar * mu) * g tstar := by
    rw [igNorm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [igWeight_eq_markovSZY_mul_exp hP tstar x,
      show tstar * igEta P x = tstar * mu + tstar * delta x by dsimp [delta]; ring,
      Real.exp_add]
    ring
  have hlog_norm : Real.log (igNorm P tstar) = tstar * mu + Real.log (g tstar) := by
    rw [hnorm_eq, Real.log_mul (Real.exp_pos _).ne' hg_pos.ne', Real.log_exp]
  have h2 : klDivReal (pStarIG P hP) (markovSZY P) = -Real.log (g tstar) := by
    rw [klDivReal_def]
    have hterm : ∀ x : S × Y × Z,
        prob (pStarIG P hP) x * Real.log (prob (pStarIG P hP) x / prob (markovSZY P) x) =
        tstar * (prob (pStarIG P hP) x * igEta P x) -
          prob (pStarIG P hP) x * Real.log (igNorm P tstar) := fun x ↦ by
      rw [hpstar, prob_igCurve hP tstar x, igWeight_eq_markovSZY_mul_exp hP tstar x]
      have hm := (hP.markovSZY x).ne'
      have hn := (igNorm_pos hP tstar).ne'
      have he := (Real.exp_pos (tstar * igEta P x)).ne'
      rw [div_right_comm, mul_div_cancel_left₀ _ hm, Real.log_div he hn, Real.log_exp]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hexp_eta,
      sum_prob_eq_one, one_mul, hlog_norm]
    ring
  have h1 : klDivReal P (pStarIG P hP) = klDivReal P (markovSZY P) + Real.log (g tstar) :=
    klDivReal_igCurve_formula hP tstar
  linarith

/-- Symmetric **Generalized Pythagorean Theorem** for `I_IG`:
`D(P ‖ P_{S-Y-Z}) = D(P ‖ P^*) + D(P^* ‖ P_{S-Y-Z})`. -/
theorem pythagorean_ig_left {P : PMF (S × Y × Z)} (hP : IsFullSupport P) :
    klDivReal P (markovSYZ P) =
      klDivReal P (pStarIG P hP) + klDivReal (pStarIG P hP) (markovSYZ P) := by
  have h := pythagorean_ig_right hP.swapYZ
  rw [markovSZY_swapYZ, pStarIG_swapYZ hP, klDivReal_swapYZ, klDivReal_swapYZ,
    klDivReal_swapYZ] at h
  exact h

end GeodesicOptimization

end Papers.arxiv_2204_10982
