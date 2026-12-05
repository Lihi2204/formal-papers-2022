module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Livia A. Stone, Doron Zeilberger, "The
   Average AMS fellow who died before Aug. 2022 lived 83.36 years, published 98.53 papers, and
   was cited 2473.23 times", arXiv:2209.15083 (v1), https://arxiv.org/abs/2209.15083. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.GeneratingFunctionMoments
public import «Papers».arxiv_2209_15083.WeightEnumerator

/-!
# Generating-Function Moments and Exact Rational Statistics of Deceased AMS Fellows

Defines the mean-normalized probability generating function $\bar{f}(a, p, c)$, the Euler-operator
central moments $M_{r,s,t}$, and the scaled moments $\alpha_{r,s,t}$ of Livia A. Stone and
Doron Zeilberger (`arXiv:2209.15083v1`, lines 165--205), bridges them to `ProbabilityTheory`
sample moments and correlations, and computes the exact rational values of all fifteen means,
variances, third and fourth central moments, and covariances.

## Main declarations

- `Papers.«arxiv-2209.15083».muAge`, `Papers.«arxiv-2209.15083».muPub`,
  `Papers.«arxiv-2209.15083».muCit`: partial Euler derivatives of $f$ at $(1, 1, 1)$, proved equal
  to `ProbabilityTheory.sampleMean` and to $12088/145$, $14287/145$, and $358619/145$.
- `Papers.«arxiv-2209.15083».centeredFellowPGF`, `Papers.«arxiv-2209.15083».momentAboutMean`,
  `Papers.«arxiv-2209.15083».scaledMoment`: normalized generating function $\bar{f}$, Euler-operator
  moments $M_{r,s,t}$, and scaled moments $\alpha_{r,s,t}$.
- `Papers.«arxiv-2209.15083».momentAboutMean_eq_trivariateMixedCentralMoment`: identity equating
  $(a \partial_a)^r (p \partial_p)^s (c \partial_c)^t \bar{f}(1, 1, 1)$ with the empirical mixed
  central moment $M_{r,s,t}$.
- Exact rational evaluations `momentAboutMean_200_eq`, `momentAboutMean_300_eq`,
  `momentAboutMean_400_eq`, `momentAboutMean_020_eq`, `momentAboutMean_030_eq`,
  `momentAboutMean_040_eq`, `momentAboutMean_002_eq`, `momentAboutMean_003_eq`,
  `momentAboutMean_004_eq`, `momentAboutMean_110_eq`, `momentAboutMean_101_eq`, and
  `momentAboutMean_011_eq`.

## Source correspondence

From `main.tex` (`arXiv:2209.15083v1`):

- Proof equations (lines 166--177): `muAge`, `muPub`, `muCit`, `muAge_eq_sampleMean`,
  `muPub_eq_sampleMean`, `muCit_eq_sampleMean`.
- Proof equations (lines 181--194): `centeredFellowPGF`, `momentAboutMean`, `scaledMoment`,
  `momentAboutMean_eq_trivariateMixedCentralMoment`.
- Proof summary (lines 196--205): `scaledMoment_300_eq_sampleSkewness`,
  `scaledMoment_400_eq_sampleExcessKurtosis_add_three`,
  `scaledMoment_110_eq_empiricalCorrelation` (and analogous identities for publications and
  citations).
-/

public section

namespace Papers.arxiv_2209_15083

open ProbabilityTheory

/-- Mean age at death $\mu_{age} = \partial_a f(1, 1, 1)$ (`arXiv:2209.15083v1`, line 167). -/
noncomputable def muAge : ℝ := eulerDeriv (fun a ↦ fellowPGF a 1 1) 1

/-- Mean publications $\mu_{pub} = \partial_p f(1, 1, 1)$ (`arXiv:2209.15083v1`, line 171). -/
noncomputable def muPub : ℝ := eulerDeriv (fun p ↦ fellowPGF 1 p 1) 1

/-- Mean citations $\mu_{cit} = \partial_c f(1, 1, 1)$ (`arXiv:2209.15083v1`, line 176). -/
noncomputable def muCit : ℝ := eulerDeriv (fun c ↦ fellowPGF 1 1 c) 1

/-- $\mu_{age}$ equals `ProbabilityTheory.sampleMean fellowAgeReal`. -/
theorem muAge_eq_sampleMean : muAge = sampleMean fellowAgeReal := by
  have hfun : (fun a ↦ fellowPGF a 1 1) = samplePowerGeneratingFunction fellowAgeReal := by
    ext a
    simp [fellowPGF, trivariatePowerGeneratingFunction_apply, samplePowerGeneratingFunction_apply]
  rw [muAge, hfun, eulerDeriv_samplePowerGeneratingFunction_one]

/-- $\mu_{pub}$ equals `ProbabilityTheory.sampleMean fellowPublicationsReal`. -/
theorem muPub_eq_sampleMean : muPub = sampleMean fellowPublicationsReal := by
  have hfun : (fun p ↦ fellowPGF 1 p 1) =
      samplePowerGeneratingFunction fellowPublicationsReal := by
    ext p
    simp [fellowPGF, trivariatePowerGeneratingFunction_apply, samplePowerGeneratingFunction_apply]
  rw [muPub, hfun, eulerDeriv_samplePowerGeneratingFunction_one]

/-- $\mu_{cit}$ equals `ProbabilityTheory.sampleMean fellowCitationsReal`. -/
theorem muCit_eq_sampleMean : muCit = sampleMean fellowCitationsReal := by
  have hfun : (fun c ↦ fellowPGF 1 1 c) = samplePowerGeneratingFunction fellowCitationsReal := by
    ext c
    simp [fellowPGF, trivariatePowerGeneratingFunction_apply, samplePowerGeneratingFunction_apply]
  rw [muCit, hfun, eulerDeriv_samplePowerGeneratingFunction_one]

private def tripleIntChunkA : List (ℤ × ℤ × ℤ) :=
  statsChunkA.map fun t ↦ ((t.2.2.1 : ℤ), (t.2.2.2.1 : ℤ), (t.2.2.2.2 : ℤ))

private def tripleIntChunkB : List (ℤ × ℤ × ℤ) :=
  statsChunkB.map fun t ↦ ((t.2.2.1 : ℤ), (t.2.2.2.1 : ℤ), (t.2.2.2.2 : ℤ))

private def tripleIntChunkC : List (ℤ × ℤ × ℤ) :=
  statsChunkC.map fun t ↦ ((t.2.2.1 : ℤ), (t.2.2.2.1 : ℤ), (t.2.2.2.2 : ℤ))

private def tripleIntList : List (ℤ × ℤ × ℤ) :=
  tripleIntChunkA ++ (tripleIntChunkB ++ tripleIntChunkC)

private lemma tripleIntList_eq_map :
    tripleIntList =
      amsFellowStatsList.map fun t ↦ ((t.2.2.1 : ℤ), (t.2.2.2.1 : ℤ), (t.2.2.2.2 : ℤ)) := by
  simp only [tripleIntList, amsFellowStatsList, tripleIntChunkA, tripleIntChunkB,
    tripleIntChunkC, List.map_append]

private lemma tripleIntList_length : tripleIntList.length = 145 := by
  simp [tripleIntList_eq_map, amsFellowStatsList_length]

private lemma tripleIntList_getElem (n : ℕ) (hn : n < 145) :
    tripleIntList[n]'(hn.trans_eq tripleIntList_length.symm) =
      ((fellowAge ⟨n, hn⟩ : ℤ), (fellowPublications ⟨n, hn⟩ : ℤ),
        (fellowCitations ⟨n, hn⟩ : ℤ)) := by
  simp only [tripleIntList_eq_map, List.getElem_map]
  rfl

private def intSumAux {α : Type*} (f : α → ℤ) : List α → ℤ → ℤ
  | [], acc => acc
  | x :: xs, acc => intSumAux f xs (acc + f x)

private lemma intSumAux_eq {α : Type*} (f : α → ℤ) (l : List α) (acc : ℤ) :
    intSumAux f l acc = acc + (l.map f).sum := by
  induction l generalizing acc with
  | nil => simp [intSumAux]
  | cons x xs ih =>
    simp only [intSumAux, List.map_cons, List.sum_cons, ih]
    ring

private lemma intSumAux_append {α : Type*} (f : α → ℤ) (l₁ l₂ : List α) (acc : ℤ) :
    intSumAux f (l₁ ++ l₂) acc = intSumAux f l₂ (intSumAux f l₁ acc) := by
  induction l₁ generalizing acc with
  | nil => simp [intSumAux]
  | cons x xs ih => simp only [intSumAux, List.cons_append, ih]

private lemma intSumAux_tripleIntList_eq (f : ℤ × ℤ × ℤ → ℤ) (s₁ s₂ s₃ : ℤ)
    (h₁ : intSumAux f tripleIntChunkA 0 = s₁)
    (h₂ : intSumAux f tripleIntChunkB s₁ = s₂)
    (h₃ : intSumAux f tripleIntChunkC s₂ = s₃) :
    intSumAux f tripleIntList 0 = s₃ := by
  simp only [tripleIntList, intSumAux_append, h₁, h₂, h₃]

private lemma sampleMean_eq_of_intSum (x : Fin 145 → ℝ) (g : ℤ × ℤ × ℤ → ℤ) (total : ℤ)
    (hx : ∀ n (hn : n < 145),
      x ⟨n, hn⟩ = ((g (tripleIntList[n]'(hn.trans_eq tripleIntList_length.symm)) : ℤ) : ℝ))
    (hz : intSumAux g tripleIntList 0 = total) :
    sampleMean x = (total : ℝ) / 145 := by
  rw [intSumAux_eq, zero_add] at hz
  have hr : (((tripleIntList.map g).sum : ℤ) : ℝ) = (total : ℝ) := by exact_mod_cast hz
  rw [sampleMean_apply, Fintype.card_fin]
  norm_num
  rw [← hr, ← List.sum_ofFn, Int.cast_list_sum, List.map_map]
  congr 1
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_map, tripleIntList_length]
  · intro n h1 h2
    have hn : n < 145 := by simpa only [List.length_ofFn] using h1
    rw [List.getElem_ofFn, List.getElem_map]
    exact hx n hn

private lemma sampleMean_age_eq_rat : sampleMean fellowAgeReal = (12088 / 145 : ℝ) := by
  refine sampleMean_eq_of_intSum fellowAgeReal (fun t ↦ t.1) 12088 (fun n hn ↦ ?_)
    (intSumAux_tripleIntList_eq _ 4601 8832 12088 (by decide) (by decide) (by decide))
  simp [tripleIntList_getElem n hn, fellowAgeReal]

private lemma sampleMean_pub_eq_rat :
    sampleMean fellowPublicationsReal = (14287 / 145 : ℝ) := by
  refine sampleMean_eq_of_intSum fellowPublicationsReal (fun t ↦ t.2.1) 14287 (fun n hn ↦ ?_)
    (intSumAux_tripleIntList_eq _ 5355 10068 14287 (by decide) (by decide) (by decide))
  simp [tripleIntList_getElem n hn, fellowPublicationsReal]

private lemma sampleMean_cit_eq_rat : sampleMean fellowCitationsReal = (358619 / 145 : ℝ) := by
  refine sampleMean_eq_of_intSum fellowCitationsReal (fun t ↦ t.2.2) 358619 (fun n hn ↦ ?_)
    (intSumAux_tripleIntList_eq _ 128096 260478 358619 (by decide) (by decide) (by decide))
  simp [tripleIntList_getElem n hn, fellowCitationsReal]

/-- Exact rational value $\mu_{age} = 12088 / 145$. -/
theorem muAge_eq : muAge = (12088 / 145 : ℝ) := by
  rw [muAge_eq_sampleMean, sampleMean_age_eq_rat]

/-- Exact rational value $\mu_{pub} = 14287 / 145$. -/
theorem muPub_eq : muPub = (14287 / 145 : ℝ) := by
  rw [muPub_eq_sampleMean, sampleMean_pub_eq_rat]

/-- Exact rational value $\mu_{cit} = 358619 / 145$. -/
theorem muCit_eq : muCit = (358619 / 145 : ℝ) := by
  rw [muCit_eq_sampleMean, sampleMean_cit_eq_rat]

/-- Mean-normalized generating function $\bar{f}(a, p, c) = f(a, p, c) / (a^{\mu_{age}}
p^{\mu_{pub}} c^{\mu_{cit}})$ (`arXiv:2209.15083v1`, line 182). -/
noncomputable def centeredFellowPGF (a p c : ℝ) : ℝ :=
  fellowPGF a p c / (a ^ muAge * p ^ muPub * c ^ muCit)

/-- $\bar{f}$ coincides with `ProbabilityTheory.centeredTrivariatePGF`. -/
theorem centeredFellowPGF_eq_centeredTrivariatePGF :
    centeredFellowPGF =
      centeredTrivariatePGF fellowAgeReal fellowPublicationsReal fellowCitationsReal := by
  ext a p c
  simp only [centeredFellowPGF, centeredTrivariatePGF_apply, fellowPGF_apply,
    muAge_eq_sampleMean, muPub_eq_sampleMean, muCit_eq_sampleMean]

/-- Central moment $M_{r,s,t} = (a \partial_a)^r (p \partial_p)^s (c \partial_c)^t \bar{f}(1, 1, 1)$
(`arXiv:2209.15083v1`, lines 187--190). -/
noncomputable def momentAboutMean (r s t : ℕ) : ℝ :=
  (eulerDeriv^[r]) (fun a ↦
    (eulerDeriv^[s]) (fun p ↦
      (eulerDeriv^[t]) (fun c ↦ centeredFellowPGF a p c) 1) 1) 1

/-- $M_{r,s,t}$ equals the empirical mixed central moment
$145^{-1} \sum_i (\mathrm{age}_i - \mu_{age})^r (\mathrm{pub}_i - \mu_{pub})^s
(\mathrm{cit}_i - \mu_{cit})^t$. -/
theorem momentAboutMean_eq_trivariateMixedCentralMoment (r s t : ℕ) :
    momentAboutMean r s t =
      trivariateMixedCentralMoment fellowAgeReal fellowPublicationsReal fellowCitationsReal
        r s t := by
  rw [momentAboutMean, centeredFellowPGF_eq_centeredTrivariatePGF,
    trivariateEuler_iterate_centeredTrivariatePGF_one]

/-- Scaled central moment $\alpha_{r,s,t} = M_{r,s,t} / (M_{2,0,0}^{r/2} M_{0,2,0}^{s/2}
M_{0,0,2}^{t/2})$ (`arXiv:2209.15083v1`, line 193). -/
@[expose]
noncomputable def scaledMoment (r s t : ℕ) : ℝ :=
  momentAboutMean r s t /
    (momentAboutMean 2 0 0 ^ ((r : ℝ) / 2) *
      momentAboutMean 0 2 0 ^ ((s : ℝ) / 2) *
      momentAboutMean 0 0 2 ^ ((t : ℝ) / 2))

/-- Unfolding lemma for `Papers.«arxiv-2209.15083».scaledMoment`. -/
lemma scaledMoment_def :
    scaledMoment = fun r s t ↦
      momentAboutMean r s t /
        (momentAboutMean 2 0 0 ^ ((r : ℝ) / 2) *
          momentAboutMean 0 2 0 ^ ((s : ℝ) / 2) *
          momentAboutMean 0 0 2 ^ ((t : ℝ) / 2)) := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2209.15083».scaledMoment`. -/
@[simp]
lemma scaledMoment_apply (r s t : ℕ) :
    scaledMoment r s t =
      momentAboutMean r s t /
        (momentAboutMean 2 0 0 ^ ((r : ℝ) / 2) *
          momentAboutMean 0 2 0 ^ ((s : ℝ) / 2) *
          momentAboutMean 0 0 2 ^ ((t : ℝ) / 2)) := rfl

private lemma momentAboutMean_eq_int_sum (r s t : ℕ) (num : ℤ)
    (hz :
      intSumAux (fun x : ℤ × ℤ × ℤ ↦
        (145 * x.1 - 12088) ^ r * (145 * x.2.1 - 14287) ^ s * (145 * x.2.2 - 358619) ^ t)
        tripleIntList 0 = num * 145) :
    momentAboutMean r s t = (num : ℝ) / (145 : ℝ) ^ (r + s + t) := by
  rw [intSumAux_eq, zero_add] at hz
  have hr :
      (((tripleIntList.map (fun x : ℤ × ℤ × ℤ ↦
        (145 * x.1 - 12088) ^ r * (145 * x.2.1 - 14287) ^ s *
          (145 * x.2.2 - 358619) ^ t)).sum : ℤ) : ℝ) = (num : ℝ) * 145 := by
    exact_mod_cast hz
  have hsum :
      (∑ i : Fin 145,
        (fellowAgeReal i - 12088 / 145) ^ r * (fellowPublicationsReal i - 14287 / 145) ^ s *
          (fellowCitationsReal i - 358619 / 145) ^ t) =
      (((tripleIntList.map (fun x : ℤ × ℤ × ℤ ↦
        (145 * x.1 - 12088) ^ r * (145 * x.2.1 - 14287) ^ s *
          (145 * x.2.2 - 358619) ^ t)).sum : ℤ) : ℝ) / (145 : ℝ) ^ (r + s + t) := by
    rw [Int.cast_list_sum, List.map_map, ← List.sum_ofFn]
    have hdiv : ∀ l : List ℝ, l.sum / (145 : ℝ) ^ (r + s + t) =
        (l.map (· / (145 : ℝ) ^ (r + s + t))).sum := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih => simp [add_div, ih]
    rw [hdiv]
    congr 1
    apply List.ext_getElem
    · simp only [List.length_ofFn, List.length_map, tripleIntList_length]
    · intro n h1 h2
      have hn : n < 145 := by simpa only [List.length_ofFn] using h1
      rw [List.getElem_ofFn, List.getElem_map, List.getElem_map]
      simp only [Function.comp_apply, tripleIntList_getElem n hn, fellowAgeReal,
        fellowPublicationsReal, fellowCitationsReal]
      push_cast
      have h1' : ((fellowAge ⟨n, hn⟩ : ℝ) - 12088 / 145) ^ r =
          (145 * (fellowAge ⟨n, hn⟩ : ℝ) - 12088) ^ r / (145 : ℝ) ^ r := by
        rw [← div_pow]; congr 1; ring
      have h2' : ((fellowPublications ⟨n, hn⟩ : ℝ) - 14287 / 145) ^ s =
          (145 * (fellowPublications ⟨n, hn⟩ : ℝ) - 14287) ^ s / (145 : ℝ) ^ s := by
        rw [← div_pow]; congr 1; ring
      have h3' : ((fellowCitations ⟨n, hn⟩ : ℝ) - 358619 / 145) ^ t =
          (145 * (fellowCitations ⟨n, hn⟩ : ℝ) - 358619) ^ t / (145 : ℝ) ^ t := by
        rw [← div_pow]; congr 1; ring
      rw [h1', h2', h3', pow_add, pow_add]
      ring
  rw [momentAboutMean_eq_trivariateMixedCentralMoment, trivariateMixedCentralMoment_apply,
    sampleMean_age_eq_rat, sampleMean_pub_eq_rat, sampleMean_cit_eq_rat, Fintype.card_fin]
  norm_num
  rw [hsum, hr]
  ring

/-- Exact rational age variance $M_{2,0,0} = 1835356 / 21025$. -/
theorem momentAboutMean_200_eq : momentAboutMean 2 0 0 = (1835356 / 21025 : ℝ) := by
  rw [momentAboutMean_eq_int_sum 2 0 0 1835356
    (intSumAux_tripleIntList_eq _ 87842105 94664010 266126620
      (by decide) (by decide) (by decide))]
  norm_num

/-- Exact rational age third central moment $M_{3,0,0} = -2683543206 / 3048625$. -/
theorem momentAboutMean_300_eq : momentAboutMean 3 0 0 = (-2683543206 / 3048625 : ℝ) := by
  rw [momentAboutMean_eq_int_sum 3 0 0 (-2683543206)
    (intSumAux_tripleIntList_eq _ 135748392465 138942204530 (-389113764870)
      (by decide) (by decide) (by decide))]
  norm_num

/-- Exact rational age fourth central moment $M_{4,0,0} = 14578110802792 / 442050625$. -/
theorem momentAboutMean_400_eq : momentAboutMean 4 0 0 = (14578110802792 / 442050625 : ℝ) := by
  rw [momentAboutMean_eq_int_sum 4 0 0 14578110802792
    (intSumAux_tripleIntList_eq _ 227995480726865 230096131461030 2113826066404840
      (by decide) (by decide) (by decide))]
  norm_num

/-- Exact rational publication variance $M_{0,2,0} = 114953116 / 21025$. -/
theorem momentAboutMean_020_eq : momentAboutMean 0 2 0 = (114953116 / 21025 : ℝ) := by
  rw [momentAboutMean_eq_int_sum 0 2 0 114953116
    (intSumAux_tripleIntList_eq _ 5627590575 10440501260 16668201820
      (by decide) (by decide) (by decide))]
  norm_num

/-- Exact rational publication third central moment $M_{0,3,0} = 2166255927396 / 3048625$. -/
theorem momentAboutMean_030_eq : momentAboutMean 0 3 0 = (2166255927396 / 3048625 : ℝ) := by
  rw [momentAboutMean_eq_int_sum 0 3 0 2166255927396
    (intSumAux_tripleIntList_eq _ 89597058422275 149845165368470 314107109472420
      (by decide) (by decide) (by decide))]
  norm_num

/-- Exact rational publication fourth central moment $M_{0,4,0} = 94850742183783532 / 442050625$. -/
theorem momentAboutMean_040_eq :
    momentAboutMean 0 4 0 = (94850742183783532 / 442050625 : ℝ) := by
  rw [momentAboutMean_eq_int_sum 0 4 0 94850742183783532
    (intSumAux_tripleIntList_eq _ 2783321346728781075 5407349536470658280
      13753357616648612140 (by decide) (by decide) (by decide))]
  norm_num

/-- Exact rational citation variance $M_{0,0,2} = 251004167194 / 21025$. -/
theorem momentAboutMean_002_eq : momentAboutMean 0 0 2 = (251004167194 / 21025 : ℝ) := by
  rw [momentAboutMean_eq_int_sum 0 0 2 251004167194
    (intSumAux_tripleIntList_eq _ 11210173073890 30252397450020 36395604243130
      (by decide) (by decide) (by decide))]
  norm_num

/-- Exact rational citation third central moment $M_{0,0,3} = 499259990241292458 / 3048625$. -/
theorem momentAboutMean_003_eq :
    momentAboutMean 0 0 3 = (499259990241292458 / 3048625 : ℝ) := by
  rw [momentAboutMean_eq_int_sum 0 0 3 499259990241292458
    (intSumAux_tripleIntList_eq _ 14210447739858033310 68211549012874453180
      72392698584987406410 (by decide) (by decide) (by decide))]
  norm_num

/-- Exact rational citation fourth central moment
$M_{0,0,4} = 1511651293994788826234542 / 442050625$. -/
theorem momentAboutMean_004_eq :
    momentAboutMean 0 0 4 = (1511651293994788826234542 / 442050625 : ℝ) := by
  rw [momentAboutMean_eq_int_sum 0 0 4 1511651293994788826234542
    (intSumAux_tripleIntList_eq _ 28522204004444146854306730 213468542449566385039319640
      219189437629244379804008590 (by decide) (by decide) (by decide))]
  norm_num

/-- Exact rational covariance between age and publications $M_{1,1,0} = 45074 / 21025$. -/
theorem momentAboutMean_110_eq : momentAboutMean 1 1 0 = (45074 / 21025 : ℝ) := by
  rw [momentAboutMean_eq_int_sum 1 1 0 45074
    (intSumAux_tripleIntList_eq _ 37317235 (-1578110) 6535730
      (by decide) (by decide) (by decide))]
  norm_num

/-- Exact rational covariance between age and citations $M_{1,0,1} = 7646513 / 21025$. -/
theorem momentAboutMean_101_eq : momentAboutMean 1 0 1 = (7646513 / 21025 : ℝ) := by
  rw [momentAboutMean_eq_int_sum 1 0 1 7646513
    (intSumAux_tripleIntList_eq _ 310485510 738735235 1108744385
      (by decide) (by decide) (by decide))]
  norm_num

/-- Exact rational covariance between publications and citations
$M_{0,1,1} = 3114081327 / 21025$. -/
theorem momentAboutMean_011_eq : momentAboutMean 0 1 1 = (3114081327 / 21025 : ℝ) := by
  rw [momentAboutMean_eq_int_sum 0 1 1 3114081327
    (intSumAux_tripleIntList_eq _ 123269082110 291961972890 451541792415
      (by decide) (by decide) (by decide))]
  norm_num

end Papers.arxiv_2209_15083
