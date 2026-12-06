module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William D. Banks, "Towards the Generalized
   Riemann Hypothesis using only zeros of the Riemann zeta function", arXiv:2205.04576,
   https://arxiv.org/abs/2205.04576, DOI: https://doi.org/10.1007/s40993-023-00426-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.BacklundZeroCount
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroCount

/-!
# Midpoint-Normalized Zero-Counting Function $N(T)$ and Argument Term $S(T)$

This module defines the ordinate multiplicity `zetaOrdinateMult`, the midpoint-normalized
zero-counting function `zetaZeroCountMid` ($N(T)$), and the odd midpoint-normalized argument
function `zetaArgS` ($S(T)$) of $\zeta(1 / 2 + i T)$ on $\mathbb{R}$, relates
`Complex.zetaZeroCount` and `ExplicitPrimeAbundancy.zetaZeroCount`, establishes one-sided limits,
midpoint identities, and integer jumps across nontrivial zero ordinates, and proves the uniform
$O(T^{-1})$ Riemann–von Mangoldt relation on $(0, \infty)$.

## Main declarations

- `Papers.arxiv_2205_04576.zetaOrdinateMult`, `zetaOrdinateMult_def`,
  `zetaOrdinateMult_zero`, `zetaOrdinateMult_neg`, `zetaOrdinateMult_eq_zero_iff`:
  total multiplicity of nontrivial zeros of $\zeta(s)$ at ordinate $\gamma$.
- `Papers.arxiv_2205_04576.zetaZeroCountMid`, `zetaZeroCountMid_def`,
  `zetaZeroCountMid_eq_of_avoid`, `tendsto_zetaZeroCountMid_nhdsGT`,
  `tendsto_zetaZeroCountMid_nhdsLT`, `zetaZeroCountMid_eq_midpoint`:
  midpoint-normalized zero count $N(T)$.
- `Papers.arxiv_2205_04576.zetaArgS`, `zetaArgS_zero`, `zetaArgS_neg`,
  `zetaArgS_eq_of_avoid`, `zetaArgS_eq_zetaZeroCountMid_sub`, `tendsto_zetaArgS_nhdsGT`,
  `tendsto_zetaArgS_nhdsLT`, `zetaArgS_eq_midpoint`, `exists_int_zetaArgS_jump`:
  odd midpoint-normalized argument function $S(T)$ and its integer jump property.
- `Papers.arxiv_2205_04576.exists_abs_zetaZeroCountMid_sub_main_add_zetaArgS_le`,
  `exists_abs_zetaZeroCountMid_sub_le`: uniform $O(T^{-1})$ Riemann–von Mangoldt relation.

## Source correspondence

- `RH_versus_GRH_v02-uncommented.tex` (`arXiv:2205.04576`),
  Section 1 (`\label{sec:intro}`, lines 140–160): `zetaOrdinateMult`, `zetaZeroCountMid`,
  `zetaArgS`, midpoint identities, and `exists_int_zetaArgS_jump`.
- `RH_versus_GRH_v02-uncommented.tex` (`arXiv:2205.04576`),
  Equation (`\label{eq:NTSTrelation}`, lines 154–157):
  `exists_abs_zetaZeroCountMid_sub_main_add_zetaArgS_le`, `exists_abs_zetaZeroCountMid_sub_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2205_04576

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate Interval

/-! ### 1. Ordinate Multiplicities and Zero-Counting Comparison -/

/-- Total multiplicity of nontrivial zeros of $\zeta(s)$ having ordinate
$\mathrm{Im}\,\rho = \gamma$. -/
noncomputable def zetaOrdinateMult (γ : ℝ) : ℕ :=
  (finite_zetaZeroIdx_im_mem_Icc γ γ).toFinset.card

/-- Defining cardinality formula for `zetaOrdinateMult`. -/
theorem zetaOrdinateMult_def (γ : ℝ) :
    zetaOrdinateMult γ = (finite_zetaZeroIdx_im_mem_Icc γ γ).toFinset.card := by
  rfl

@[simp, grind =]
theorem zetaOrdinateMult_zero : zetaOrdinateMult 0 = 0 := by
  rw [zetaOrdinateMult_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro i hi
  rw [Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc] at hi
  exact (zetaZeroVal_mem_criticalStrip i).2.2 (le_antisymm hi.2 hi.1)

@[simp, grind =]
theorem zetaOrdinateMult_neg (γ : ℝ) : zetaOrdinateMult (-γ) = zetaOrdinateMult γ := by
  rw [zetaOrdinateMult_def, zetaOrdinateMult_def]
  refine Finset.card_bij (fun i _ ↦ zetaZeroConj i) (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ ?_)
    (fun j hj ↦ ⟨zetaZeroConj.symm j, ?_, zetaZeroConj.apply_symm_apply j⟩)
  · rw [Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc] at hi ⊢
    rw [zetaZeroVal_zetaZeroConj, conj_im]
    exact ⟨by linarith [hi.2], by linarith [hi.1]⟩
  · exact zetaZeroConj.injective h
  · rw [Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc] at hj ⊢
    have him : (zetaZeroVal (zetaZeroConj.symm j)).im = -(zetaZeroVal j).im := by
      have h1 := congrArg Complex.im (zetaZeroVal_zetaZeroConj (zetaZeroConj.symm j))
      rw [zetaZeroConj.apply_symm_apply, conj_im] at h1
      linarith
    rw [him]
    exact ⟨by linarith [hj.2], by linarith [hj.1]⟩

/-- `zetaOrdinateMult γ = 0` if and only if no nontrivial zero has imaginary part $\gamma$. -/
theorem zetaOrdinateMult_eq_zero_iff (γ : ℝ) :
    zetaOrdinateMult γ = 0 ↔ ∀ i : ZetaZeroIdx, (zetaZeroVal i).im ≠ γ := by
  rw [zetaOrdinateMult_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun h i him ↦ h i ?_, fun h i hi ↦ ?_⟩
  · rw [Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc]
    exact ⟨him.ge, him.le⟩
  · rw [Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc] at hi
    exact h i (le_antisymm hi.2 hi.1)

/-- Avoiding all `zetaZeroVal` ordinates at height $T$ is equivalent to avoiding all zeros of
`TauCeti.LFunctions.zetaEntireCompletion` on the horizontal line $\mathrm{Im}\,s = T$. -/
theorem forall_zetaZeroVal_im_ne_iff (T : ℝ) :
    (∀ i : ZetaZeroIdx, (zetaZeroVal i).im ≠ T) ↔
      ∀ ρ : ℂ, TauCeti.LFunctions.zetaEntireCompletion ρ = 0 → ρ.im ≠ T := by
  constructor
  · intro havoid ρ hρ him
    have hdiv : MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ ρ ≠ 0 :=
      (divisor_zetaEntireCompletion_ne_zero_iff ρ).mpr hρ
    let s : ZetaZeroSupport := ⟨ρ, hdiv⟩
    let idx : ZetaZeroIdx := ⟨s, ⟨0, zetaZeroMult_pos s⟩⟩
    have hval : zetaZeroVal idx = ρ := zetaZeroVal_def idx
    exact havoid idx (by rw [hval, him])
  · intro hno i
    exact hno (zetaZeroVal i) (zetaEntireCompletion_zetaZeroVal i)

private lemma analyticOrderNatAt_zetaEntireCompletion_eq_divisor_toNat (z : ℂ) :
    analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion z =
      (MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ z).toNat := by
  let ξ := TauCeti.LFunctions.zetaEntireCompletion
  have han : AnalyticOnNhd ℂ ξ Set.univ :=
    fun w _ ↦ TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt w
  have hne_top : analyticOrderAt ξ z ≠ ⊤ := by
    intro htop
    have heq : EqOn ξ 0 Set.univ :=
      han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ z)
        (analyticOrderAt_eq_top.mp htop)
    exact ExplicitPrimeAbundancy.zetaEntireCompletion_half_ne_zero (heq (mem_univ (1 / 2 : ℂ)))
  rw [han.meromorphicOn.divisor_apply (mem_univ z), (han z (mem_univ z)).meromorphicOrderAt_eq]
  have hcast : (analyticOrderAt ξ z).map (Nat.cast : ℕ → ℤ) =
      ((analyticOrderNatAt ξ z : ℤ) : WithTop ℤ) := by
    rw [analyticOrderNatAt, ← ENat.natCast_toNat hne_top]
    simp
  rw [hcast, WithTop.untop₀_coe, Int.toNat_natCast]

/-- For every $T > 0$, `ExplicitPrimeAbundancy.zetaZeroCount T` (which counts $0 < \mathrm{Im}\,\rho
\le T$) equals `Complex.zetaZeroCount T + zetaOrdinateMult T`. -/
theorem explicit_zetaZeroCount_eq_add_zetaOrdinateMult {T : ℝ} (hT : 0 < T) :
    ExplicitPrimeAbundancy.zetaZeroCount T = zetaZeroCount T + zetaOrdinateMult T := by
  classical
  let Flt : Finset ZetaZeroIdx := (finite_zetaZeroIdx_im_mem_Ioo 0 T).toFinset
  let Feq : Finset ZetaZeroIdx := (finite_zetaZeroIdx_im_mem_Icc T T).toFinset
  have hdisj : Disjoint Flt Feq := by
    rw [Finset.disjoint_left]
    intro i hilt hieq
    rw [Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Ioo] at hilt
    rw [Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc] at hieq
    linarith [hilt.2, hieq.1]
  have hcard_union : (Flt ∪ Feq).card = zetaZeroCount T + zetaOrdinateMult T := by
    rw [Finset.card_union_of_disjoint hdisj, ← zetaZeroCount_eq_card, ← zetaOrdinateMult_def]
  have hmem_union : ∀ i : ZetaZeroIdx,
      i ∈ Flt ∪ Feq ↔ 0 < (zetaZeroVal i).im ∧ (zetaZeroVal i).im ≤ T := by
    intro i
    simp only [Flt, Feq, Finset.mem_union, Finite.mem_toFinset, Set.mem_ofPred_eq,
      Set.mem_Ioo, Set.mem_Icc]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.le⟩
      · exact ⟨hT.trans_le h1, h2⟩
    · rintro ⟨h1, h2⟩
      rcases lt_or_eq_of_le h2 with hlt | heq
      · exact Or.inl ⟨h1, hlt⟩
      · exact Or.inr ⟨heq.ge, heq.le⟩
  let Zs : Finset ZetaZeroSupport := (Flt ∪ Feq).image Sigma.fst
  have hsigma_eq : Flt ∪ Feq = Zs.sigma (fun _ ↦ Finset.univ) := by
    ext ⟨ρ, j⟩
    simp only [Finset.mem_sigma, Finset.mem_univ, and_true, Zs, Finset.mem_image]
    constructor
    · intro hmem
      exact ⟨⟨ρ, j⟩, hmem, rfl⟩
    · rintro ⟨⟨ρ', j'⟩, hmem, rfl⟩
      rw [hmem_union] at hmem ⊢
      rwa [zetaZeroVal_def, ← zetaZeroVal_def ⟨ρ', j'⟩]
  have hcard_sigma : (Flt ∪ Feq).card = ∑ ρ ∈ Zs, zetaZeroMult ρ := by
    rw [hsigma_eq, Finset.card_sigma]
    simp
  let Zc : Finset ℂ := Zs.image Subtype.val
  let g : ℂ → ℕ := fun z ↦
    if 0 < z.im ∧ z.im ≤ T then
      analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion z else 0
  have hsupp_sub : Function.support g ⊆ (Zc : Set ℂ) := by
    intro z hz
    simp only [g, Function.mem_support, ne_eq] at hz
    split_ifs at hz with hzim
    · rw [analyticOrderNatAt_zetaEntireCompletion_eq_divisor_toNat] at hz
      have hdiv_ne :
          MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ z ≠ 0 :=
        fun h0 ↦ hz (by rw [h0]; rfl)
      let ρz : ZetaZeroSupport := ⟨z, hdiv_ne⟩
      let iz : ZetaZeroIdx := ⟨ρz, ⟨0, zetaZeroMult_pos ρz⟩⟩
      have hiz : iz ∈ Flt ∪ Feq :=
        (hmem_union iz).mpr (by simpa [iz, ρz, zetaZeroVal_def] using hzim)
      have hρz : ρz ∈ Zs := Finset.mem_image.mpr ⟨iz, hiz, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨ρz, hρz, rfl⟩)
    · exact (hz rfl).elim
  rw [ExplicitPrimeAbundancy.zetaZeroCount_eq,
    finsum_eq_sum_of_support_subset g hsupp_sub, ← hcard_union, hcard_sigma]
  rw [Finset.sum_image Subtype.coe_injective.injOn]
  refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
  obtain ⟨⟨ρ', j'⟩, hmem, rfl⟩ := Finset.mem_image.mp hρ
  have him : 0 < (ρ' : ℂ).im ∧ (ρ' : ℂ).im ≤ T := by
    have := (hmem_union ⟨ρ', j'⟩).mp hmem
    rwa [zetaZeroVal_def] at this
  simp only [g, him.1, him.2, and_self, ↓reduceIte,
    analyticOrderNatAt_zetaEntireCompletion_eq_divisor_toNat, zetaZeroMult_def]

/-- When $T > 0$ is not the ordinate of any nontrivial zero of $\zeta(s)$, `Complex.zetaZeroCount T`
coincides with `ExplicitPrimeAbundancy.zetaZeroCount T`. -/
theorem zetaZeroCount_eq_explicit_of_avoid {T : ℝ} (hT : 0 < T)
    (havoid : ∀ i : ZetaZeroIdx, (zetaZeroVal i).im ≠ T) :
    zetaZeroCount T = ExplicitPrimeAbundancy.zetaZeroCount T := by
  rw [explicit_zetaZeroCount_eq_add_zetaOrdinateMult hT,
    (zetaOrdinateMult_eq_zero_iff T).mpr havoid, add_zero]

/-- Variant of `zetaZeroCount_eq_explicit_of_avoid` phrased in terms of zeros of
`TauCeti.LFunctions.zetaEntireCompletion`. -/
theorem zetaZeroCount_eq_explicit_of_zetaEntireCompletion_avoid {T : ℝ} (hT : 0 < T)
    (hno : ∀ ρ : ℂ, TauCeti.LFunctions.zetaEntireCompletion ρ = 0 → ρ.im ≠ T) :
    zetaZeroCount T = ExplicitPrimeAbundancy.zetaZeroCount T :=
  zetaZeroCount_eq_explicit_of_avoid hT ((forall_zetaZeroVal_im_ne_iff T).mpr hno)

/-- Isolated-ordinate neighborhood lemma: for every $\gamma > 0$, there exists $\delta > 0$ with
$\delta \le \gamma / 2$ such that $((\gamma - \delta, \gamma) \cup (\gamma, \gamma + \delta))$
contains no nontrivial zero ordinates, `zetaZeroCount` equals `zetaZeroCount γ` on
$(\gamma - \delta, \gamma)$, and `zetaZeroCount` equals `zetaZeroCount γ + zetaOrdinateMult γ` on
$(\gamma, \gamma + \delta)$. -/
theorem exists_pos_zetaZeroCount_local_const {γ : ℝ} (hγ : 0 < γ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ γ / 2 ∧
      (∀ t ∈ Set.Ioo (γ - δ) γ,
        (∀ i : ZetaZeroIdx, (zetaZeroVal i).im ≠ t) ∧ zetaZeroCount t = zetaZeroCount γ) ∧
      (∀ t ∈ Set.Ioo γ (γ + δ),
        (∀ i : ZetaZeroIdx, (zetaZeroVal i).im ≠ t) ∧
          zetaZeroCount t = zetaZeroCount γ + zetaOrdinateMult γ) := by
  classical
  let F : Finset ZetaZeroIdx := (finite_zetaZeroIdx_im_mem_Icc 0 (γ + 1)).toFinset
  let Fne : Finset ZetaZeroIdx := F.filter (fun i ↦ (zetaZeroVal i).im ≠ γ)
  let δ₀ : ℝ :=
    if h : Fne.Nonempty then min 1 (Fne.inf' h (fun i ↦ |(zetaZeroVal i).im - γ|)) else 1
  have hδ₀_pos : 0 < δ₀ := by
    dsimp only [δ₀]
    split_ifs with h
    · refine lt_min zero_lt_one ((Finset.lt_inf'_iff h).mpr fun i hi ↦ ?_)
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hi).2)
    · exact zero_lt_one
  have hδ₀_le_one : δ₀ ≤ 1 := by
    dsimp only [δ₀]
    split_ifs with h
    · exact min_le_left 1 _
    · exact le_rfl
  let δ : ℝ := min (γ / 2) δ₀
  have hδ_pos : 0 < δ := lt_min (half_pos hγ) hδ₀_pos
  have hδ_le_half : δ ≤ γ / 2 := min_le_left _ _
  have hδ_le_δ₀ : δ ≤ δ₀ := min_le_right _ _
  have havoid_punct : ∀ t : ℝ, 0 < t → t ≤ γ + 1 → 0 < |t - γ| → |t - γ| < δ →
      ∀ i : ZetaZeroIdx, (zetaZeroVal i).im ≠ t := by
    intro t ht0 ht1 hne_t hlt_t i him
    have hiF : i ∈ F := by
      rw [Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc]
      exact ⟨him ▸ ht0.le, him ▸ ht1⟩
    have hine : (zetaZeroVal i).im ≠ γ := by
      rw [him]
      exact sub_ne_zero.mp (abs_pos.mp hne_t)
    have hiFne : i ∈ Fne := Finset.mem_filter.mpr ⟨hiF, hine⟩
    have hne_nonempty : Fne.Nonempty := ⟨i, hiFne⟩
    have hle_inf : δ₀ ≤ |(zetaZeroVal i).im - γ| := by
      dsimp only [δ₀]
      simp only [hne_nonempty, ↓reduceDIte]
      exact (min_le_right 1 _).trans (Finset.inf'_le _ hiFne)
    rw [him] at hle_inf
    linarith
  refine ⟨δ, hδ_pos, hδ_le_half, ?_, ?_⟩
  · intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have ht_le1 : t ≤ γ + 1 := by linarith [ht.2]
    have habs_pos : 0 < |t - γ| := abs_pos.mpr (sub_ne_zero.mpr ht.2.ne)
    have habs_lt : |t - γ| < δ := by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.1]
    have hav := havoid_punct t ht_pos ht_le1 habs_pos habs_lt
    refine ⟨hav, ?_⟩
    rw [zetaZeroCount_eq_card, zetaZeroCount_eq_card]
    congr 1
    ext i
    simp only [Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Ioo]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans ht.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩⟩
    by_contra hge
    have hle_im : t ≤ (zetaZeroVal i).im := not_lt.mp hge
    have hlt_im : t < (zetaZeroVal i).im := lt_of_le_of_ne hle_im (Ne.symm (hav i))
    exact havoid_punct (zetaZeroVal i).im h1 (by linarith)
      (abs_pos.mpr (sub_ne_zero.mpr h2.ne))
      (by rw [abs_of_neg (by linarith)]; linarith [ht.1]) i rfl
  · intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have ht_le1 : t ≤ γ + 1 := by linarith [ht.2, hδ_le_δ₀, hδ₀_le_one]
    have habs_pos : 0 < |t - γ| := abs_pos.mpr (sub_ne_zero.mpr ht.1.ne')
    have habs_lt : |t - γ| < δ := by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.2]
    have hav := havoid_punct t ht_pos ht_le1 habs_pos habs_lt
    refine ⟨hav, ?_⟩
    rw [zetaZeroCount_eq_explicit_of_avoid ht_pos hav,
      ← explicit_zetaZeroCount_eq_add_zetaOrdinateMult hγ,
      ExplicitPrimeAbundancy.zetaZeroCount_eq, ExplicitPrimeAbundancy.zetaZeroCount_eq]
    congr 1
    ext ρ
    by_cases hρ0 : TauCeti.LFunctions.zetaEntireCompletion ρ = 0
    · have hsame : (0 < ρ.im ∧ ρ.im ≤ t) ↔ (0 < ρ.im ∧ ρ.im ≤ γ) := by
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans ht.1.le⟩⟩
        by_contra hgt
        have hgt' : γ < ρ.im := not_le.mp hgt
        exact (forall_zetaZeroVal_im_ne_iff ρ.im).mp
          (havoid_punct ρ.im h1 (h2.trans ht_le1) (abs_pos.mpr (sub_ne_zero.mpr hgt'.ne'))
            (by rw [abs_of_pos (by linarith)]; linarith [ht.2])) ρ hρ0 rfl
      simp only [hsame]
    · have han : AnalyticAt ℂ TauCeti.LFunctions.zetaEntireCompletion ρ :=
        TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt ρ
      have hord0 : analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ = 0 := by
        rw [analyticOrderNatAt, han.analyticOrderAt_eq_zero.mpr hρ0, ENat.toNat_zero]
      simp [hord0]

/-! ### 2. Midpoint-Normalized Zero Count `zetaZeroCountMid` -/

/-- Midpoint-normalized zero-counting function $N(T)$ on $\mathbb{R}$: for $T > 0$ avoiding zero
ordinates this equals `zetaZeroCount T`, while at positive zero ordinates $\gamma > 0$ it equals
$\frac{1}{2}(N(\gamma^+) + N(\gamma^-)) = N(\gamma^-) + \frac{1}{2} m(\gamma)$. -/
noncomputable def zetaZeroCountMid (T : ℝ) : ℝ :=
  if 0 < T then (zetaZeroCount T : ℝ) + (zetaOrdinateMult T : ℝ) / 2 else 0

/-- Defining formula for `zetaZeroCountMid`. -/
theorem zetaZeroCountMid_def (T : ℝ) :
    zetaZeroCountMid T =
      if 0 < T then (zetaZeroCount T : ℝ) + (zetaOrdinateMult T : ℝ) / 2 else 0 := by
  rfl

@[simp, grind =]
theorem zetaZeroCountMid_zero : zetaZeroCountMid 0 = 0 := by
  rw [zetaZeroCountMid_def]
  simp

/-- For $T \le 0$, `zetaZeroCountMid T = 0`. -/
theorem zetaZeroCountMid_of_nonpos {T : ℝ} (hT : T ≤ 0) : zetaZeroCountMid T = 0 := by
  rw [zetaZeroCountMid_def]
  simp [not_lt.mpr hT]

/-- For $T > 0$, `zetaZeroCountMid T = zetaZeroCount T + zetaOrdinateMult T / 2`. -/
theorem zetaZeroCountMid_of_pos {T : ℝ} (hT : 0 < T) :
    zetaZeroCountMid T = (zetaZeroCount T : ℝ) + (zetaOrdinateMult T : ℝ) / 2 := by
  rw [zetaZeroCountMid_def]
  simp [hT]

/-- When $T > 0$ avoids nontrivial zero ordinates, `zetaZeroCountMid T` equals
`(zetaZeroCount T : ℝ)`. -/
theorem zetaZeroCountMid_eq_of_avoid {T : ℝ} (hT : 0 < T)
    (havoid : ∀ i : ZetaZeroIdx, (zetaZeroVal i).im ≠ T) :
    zetaZeroCountMid T = (zetaZeroCount T : ℝ) := by
  rw [zetaZeroCountMid_of_pos hT, (zetaOrdinateMult_eq_zero_iff T).mpr havoid,
    Nat.cast_zero, zero_div, add_zero]

/-- Right-hand limit of `zetaZeroCountMid` at $\gamma > 0$:
$\lim_{T \to \gamma^+} N(T) = \mathrm{zetaZeroCount}(\gamma) + \mathrm{zetaOrdinateMult}(\gamma)$.
-/
theorem tendsto_zetaZeroCountMid_nhdsGT {γ : ℝ} (hγ : 0 < γ) :
    Filter.Tendsto zetaZeroCountMid (𝓝[>] γ)
      (𝓝 ((zetaZeroCount γ : ℝ) + (zetaOrdinateMult γ : ℝ))) := by
  obtain ⟨δ, hδ_pos, _, _, hright⟩ := exists_pos_zetaZeroCount_local_const hγ
  have hmem : Set.Ioo γ (γ + δ) ∈ 𝓝[>] γ :=
    Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith)))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hmem] with t ht
  obtain ⟨hav, hcnt⟩ := hright t ht
  rw [zetaZeroCountMid_eq_of_avoid (hγ.trans ht.1) hav, hcnt, Nat.cast_add]

/-- Left-hand limit of `zetaZeroCountMid` at $\gamma > 0$:
$\lim_{T \to \gamma^-} N(T) = \mathrm{zetaZeroCount}(\gamma)$. -/
theorem tendsto_zetaZeroCountMid_nhdsLT {γ : ℝ} (hγ : 0 < γ) :
    Filter.Tendsto zetaZeroCountMid (𝓝[<] γ) (𝓝 (zetaZeroCount γ : ℝ)) := by
  obtain ⟨δ, hδ_pos, hδ_half, hleft, _⟩ := exists_pos_zetaZeroCount_local_const hγ
  have hmem : Set.Ioo (γ - δ) γ ∈ 𝓝[<] γ :=
    Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith))) self_mem_nhdsWithin
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hmem] with t ht
  obtain ⟨hav, hcnt⟩ := hleft t ht
  have ht_pos : 0 < t := by linarith [ht.1]
  rw [zetaZeroCountMid_eq_of_avoid ht_pos hav, hcnt]

/-- Evaluation of `limUnder (𝓝[>] γ) zetaZeroCountMid` for $\gamma > 0$. -/
theorem limUnder_nhdsGT_zetaZeroCountMid {γ : ℝ} (hγ : 0 < γ) :
    limUnder (𝓝[>] γ) zetaZeroCountMid = (zetaZeroCount γ : ℝ) + (zetaOrdinateMult γ : ℝ) :=
  (tendsto_zetaZeroCountMid_nhdsGT hγ).limUnder_eq

/-- Evaluation of `limUnder (𝓝[<] γ) zetaZeroCountMid` for $\gamma > 0$. -/
theorem limUnder_nhdsLT_zetaZeroCountMid {γ : ℝ} (hγ : 0 < γ) :
    limUnder (𝓝[<] γ) zetaZeroCountMid = (zetaZeroCount γ : ℝ) :=
  (tendsto_zetaZeroCountMid_nhdsLT hγ).limUnder_eq

/-- Midpoint identity $N(\gamma) = \frac{1}{2}(N(\gamma^+) + N(\gamma^-))$ for all $\gamma > 0$. -/
theorem zetaZeroCountMid_eq_midpoint {γ : ℝ} (hγ : 0 < γ) :
    zetaZeroCountMid γ =
      (limUnder (𝓝[>] γ) zetaZeroCountMid + limUnder (𝓝[<] γ) zetaZeroCountMid) / 2 := by
  rw [zetaZeroCountMid_of_pos hγ, limUnder_nhdsGT_zetaZeroCountMid hγ,
    limUnder_nhdsLT_zetaZeroCountMid hγ]
  ring

/-! ### 3. Argument Term `zetaArgS` and Riemann–von Mangoldt Relation -/

private noncomputable def zetaArgSRaw (T : ℝ) : ℝ :=
  (1 / Real.pi) *
    ((riemannZeta ((2 : ℂ) + (T : ℂ) * I)).arg -
      ∫ x in (1 / 2 : ℝ)..2, (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im)

private lemma zetaArgSRaw_eq_of_avoid {T : ℝ} (hT : 0 < T)
    (havoid : ∀ i : ZetaZeroIdx, (zetaZeroVal i).im ≠ T) :
    zetaArgSRaw T =
      (zetaZeroCount T : ℝ) - ExplicitPrimeAbundancy.riemannSiegelTheta T / Real.pi - 1 := by
  have hno := (forall_zetaZeroVal_im_ne_iff T).mp havoid
  have hid := ExplicitPrimeAbundancy.pi_mul_zetaZeroCount_eq hT hno
  rw [← zetaZeroCount_eq_explicit_of_avoid hT havoid] at hid
  rw [zetaArgSRaw]
  have hdiff : (riemannZeta ((2 : ℂ) + (T : ℂ) * I)).arg -
      (∫ x in (1 / 2 : ℝ)..2, (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im) =
      Real.pi * (zetaZeroCount T : ℝ) - ExplicitPrimeAbundancy.riemannSiegelTheta T - Real.pi := by
    linarith [hid]
  rw [hdiff]
  field_simp [Real.pi_pos.ne']

private lemma tendsto_zetaArgSRaw_nhdsGT {γ : ℝ} (hγ : 0 < γ) :
    Filter.Tendsto zetaArgSRaw (𝓝[>] γ)
      (𝓝 ((zetaZeroCount γ : ℝ) + (zetaOrdinateMult γ : ℝ) -
        ExplicitPrimeAbundancy.riemannSiegelTheta γ / Real.pi - 1)) := by
  obtain ⟨δ, hδ_pos, _, _, hright⟩ := exists_pos_zetaZeroCount_local_const hγ
  have hmem : Set.Ioo γ (γ + δ) ∈ 𝓝[>] γ :=
    Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith)))
  have hcont : Continuous (fun t : ℝ ↦
      (zetaZeroCount γ : ℝ) + (zetaOrdinateMult γ : ℝ) -
        ExplicitPrimeAbundancy.riemannSiegelTheta t / Real.pi - 1) :=
    (continuous_const.sub
      (ExplicitPrimeAbundancy.continuous_riemannSiegelTheta.div_const Real.pi)).sub continuous_const
  refine (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [hmem] with t ht
  obtain ⟨hav, hcnt⟩ := hright t ht
  rw [zetaArgSRaw_eq_of_avoid (hγ.trans ht.1) hav, hcnt, Nat.cast_add]

private lemma tendsto_zetaArgSRaw_nhdsLT {γ : ℝ} (hγ : 0 < γ) :
    Filter.Tendsto zetaArgSRaw (𝓝[<] γ)
      (𝓝 ((zetaZeroCount γ : ℝ) -
        ExplicitPrimeAbundancy.riemannSiegelTheta γ / Real.pi - 1)) := by
  obtain ⟨δ, hδ_pos, hδ_half, hleft, _⟩ := exists_pos_zetaZeroCount_local_const hγ
  have hmem : Set.Ioo (γ - δ) γ ∈ 𝓝[<] γ :=
    Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith))) self_mem_nhdsWithin
  have hcont : Continuous (fun t : ℝ ↦
      (zetaZeroCount γ : ℝ) -
        ExplicitPrimeAbundancy.riemannSiegelTheta t / Real.pi - 1) :=
    (continuous_const.sub
      (ExplicitPrimeAbundancy.continuous_riemannSiegelTheta.div_const Real.pi)).sub continuous_const
  refine (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [hmem] with t ht
  obtain ⟨hav, hcnt⟩ := hleft t ht
  have ht_pos : 0 < t := by linarith [ht.1]
  rw [zetaArgSRaw_eq_of_avoid ht_pos hav, hcnt]

/-- Midpoint-normalized argument function $S(T)$ of $\zeta(1 / 2 + i T)$ on $\mathbb{R}$, equal to
$\frac{1}{\pi} \Delta_L \arg \zeta$ when $T > 0$ avoids nontrivial zero ordinates, to
$\frac{1}{2}(S(\gamma^+) + S(\gamma^-))$ at positive zero ordinates, to $0$ at $T = 0$, and extended
oddly by $S(-T) = -S(T)$ for $T < 0$. -/
noncomputable def zetaArgS (T : ℝ) : ℝ := by
  classical
  let posS (u : ℝ) : ℝ :=
    if ∀ i : ZetaZeroIdx, (zetaZeroVal i).im ≠ u then zetaArgSRaw u
    else (limUnder (𝓝[>] u) zetaArgSRaw + limUnder (𝓝[<] u) zetaArgSRaw) / 2
  exact if 0 < T then posS T else if T < 0 then -posS (-T) else 0

@[simp, grind =]
theorem zetaArgS_zero : zetaArgS 0 = 0 := by
  simp [zetaArgS]

/-- Odd symmetry $S(-T) = -S(T)$ of `zetaArgS` on $\mathbb{R}$. -/
@[simp, grind =]
theorem zetaArgS_neg (T : ℝ) : zetaArgS (-T) = -zetaArgS T := by
  dsimp only [zetaArgS]
  rcases lt_trichotomy T 0 with hneg | rfl | hpos
  · have hpos' : 0 < -T := neg_pos.mpr hneg
    have hnot : ¬ 0 < T := not_lt.mpr hneg.le
    simp only [hpos', hnot, hneg, ↓reduceIte, neg_neg]
  · simp
  · have hneg' : -T < 0 := neg_lt_zero.mpr hpos
    have hnot : ¬ 0 < -T := not_lt.mpr hneg'.le
    simp only [hnot, hneg', hpos, ↓reduceIte]
    rw [neg_neg]

/-- When $T > 0$ avoids nontrivial zero ordinates, `zetaArgS T` agrees with the L-contour argument
variation $\frac{1}{\pi}(\arg \zeta(2 + i T) -
\int_{1/2}^2 \mathrm{Im}(\zeta'/\zeta(x + i T))\,dx)$. -/
theorem zetaArgS_eq_of_avoid {T : ℝ} (hT : 0 < T)
    (havoid : ∀ i : ZetaZeroIdx, (zetaZeroVal i).im ≠ T) :
    zetaArgS T =
      (1 / Real.pi) *
        ((riemannZeta ((2 : ℂ) + (T : ℂ) * I)).arg -
          ∫ x in (1 / 2 : ℝ)..2, (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im) := by
  dsimp only [zetaArgS]
  simp only [hT, ↓reduceIte]
  split_ifs
  rfl

/-- Exact identity $S(T) = N(T) - \theta(T) / \pi - 1$ for every $T > 0$ (both on and off nontrivial
zero ordinates). -/
theorem zetaArgS_eq_zetaZeroCountMid_sub {T : ℝ} (hT : 0 < T) :
    zetaArgS T =
      zetaZeroCountMid T - ExplicitPrimeAbundancy.riemannSiegelTheta T / Real.pi - 1 := by
  dsimp only [zetaArgS]
  simp only [hT, ↓reduceIte]
  split_ifs with havoid
  · rw [zetaArgSRaw_eq_of_avoid hT havoid, zetaZeroCountMid_eq_of_avoid hT havoid]
  · rw [(tendsto_zetaArgSRaw_nhdsGT hT).limUnder_eq,
      (tendsto_zetaArgSRaw_nhdsLT hT).limUnder_eq, zetaZeroCountMid_of_pos hT]
    ring

private lemma tendsto_zetaArgS_nhdsGT_of_pos {γ : ℝ} (hγ : 0 < γ) :
    Filter.Tendsto zetaArgS (𝓝[>] γ) (𝓝 (zetaArgS γ + (zetaOrdinateMult γ : ℝ) / 2)) := by
  have hlim_eq : zetaArgS γ + (zetaOrdinateMult γ : ℝ) / 2 =
      (zetaZeroCount γ : ℝ) + (zetaOrdinateMult γ : ℝ) -
        ExplicitPrimeAbundancy.riemannSiegelTheta γ / Real.pi - 1 := by
    rw [zetaArgS_eq_zetaZeroCountMid_sub hγ, zetaZeroCountMid_of_pos hγ]
    ring
  rw [hlim_eq]
  obtain ⟨δ, hδ_pos, _, _, hright⟩ := exists_pos_zetaZeroCount_local_const hγ
  have hmem : Set.Ioo γ (γ + δ) ∈ 𝓝[>] γ :=
    Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith)))
  refine (tendsto_zetaArgSRaw_nhdsGT hγ).congr' ?_
  filter_upwards [hmem] with t ht
  obtain ⟨hav, _⟩ := hright t ht
  have ht_pos : 0 < t := hγ.trans ht.1
  dsimp only [zetaArgS]
  simp only [ht_pos, ↓reduceIte]
  split_ifs
  rfl

private lemma tendsto_zetaArgS_nhdsLT_of_pos {γ : ℝ} (hγ : 0 < γ) :
    Filter.Tendsto zetaArgS (𝓝[<] γ) (𝓝 (zetaArgS γ - (zetaOrdinateMult γ : ℝ) / 2)) := by
  have hlim_eq : zetaArgS γ - (zetaOrdinateMult γ : ℝ) / 2 =
      (zetaZeroCount γ : ℝ) - ExplicitPrimeAbundancy.riemannSiegelTheta γ / Real.pi - 1 := by
    rw [zetaArgS_eq_zetaZeroCountMid_sub hγ, zetaZeroCountMid_of_pos hγ]
    ring
  rw [hlim_eq]
  obtain ⟨δ, hδ_pos, hδ_half, hleft, _⟩ := exists_pos_zetaZeroCount_local_const hγ
  have hmem : Set.Ioo (γ - δ) γ ∈ 𝓝[<] γ :=
    Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith))) self_mem_nhdsWithin
  refine (tendsto_zetaArgSRaw_nhdsLT hγ).congr' ?_
  filter_upwards [hmem] with t ht
  obtain ⟨hav, _⟩ := hleft t ht
  have ht_pos : 0 < t := by linarith [ht.1]
  dsimp only [zetaArgS]
  simp only [ht_pos, ↓reduceIte]
  split_ifs
  rfl

/-- For every $\gamma \ne 0$, `zetaArgS` has right-hand limit
`zetaArgS γ + zetaOrdinateMult γ / 2` along `𝓝[>] γ`. -/
theorem tendsto_zetaArgS_nhdsGT {γ : ℝ} (hγ : γ ≠ 0) :
    Filter.Tendsto zetaArgS (𝓝[>] γ) (𝓝 (zetaArgS γ + (zetaOrdinateMult γ : ℝ) / 2)) := by
  rcases lt_or_gt_of_ne hγ with hneg | hpos
  · have hpos' : 0 < -γ := neg_pos.mpr hneg
    have hneg_map : Filter.Tendsto Neg.neg (𝓝[>] γ) (𝓝[<] (-γ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun t (ht : γ < t) ↦ neg_lt_neg ht)
    have hcomp := ((tendsto_zetaArgS_nhdsLT_of_pos hpos').neg).comp hneg_map
    have heq_lim : -(zetaArgS (-γ) - (zetaOrdinateMult (-γ) : ℝ) / 2) =
        zetaArgS γ + (zetaOrdinateMult γ : ℝ) / 2 := by
      rw [zetaArgS_neg, zetaOrdinateMult_neg]
      ring
    rw [← heq_lim]
    refine hcomp.congr fun t ↦ ?_
    simp only [Function.comp_apply, zetaArgS_neg, neg_neg]
  · exact tendsto_zetaArgS_nhdsGT_of_pos hpos

/-- For every $\gamma \ne 0$, `zetaArgS` has left-hand limit
`zetaArgS γ - zetaOrdinateMult γ / 2` along `𝓝[<] γ`. -/
theorem tendsto_zetaArgS_nhdsLT {γ : ℝ} (hγ : γ ≠ 0) :
    Filter.Tendsto zetaArgS (𝓝[<] γ) (𝓝 (zetaArgS γ - (zetaOrdinateMult γ : ℝ) / 2)) := by
  rcases lt_or_gt_of_ne hγ with hneg | hpos
  · have hpos' : 0 < -γ := neg_pos.mpr hneg
    have hneg_map : Filter.Tendsto Neg.neg (𝓝[<] γ) (𝓝[>] (-γ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun t (ht : t < γ) ↦ neg_lt_neg ht)
    have hcomp := ((tendsto_zetaArgS_nhdsGT_of_pos hpos').neg).comp hneg_map
    have heq_lim : -(zetaArgS (-γ) + (zetaOrdinateMult (-γ) : ℝ) / 2) =
        zetaArgS γ - (zetaOrdinateMult γ : ℝ) / 2 := by
      rw [zetaArgS_neg, zetaOrdinateMult_neg]
      ring
    rw [← heq_lim]
    refine hcomp.congr fun t ↦ ?_
    simp only [Function.comp_apply, zetaArgS_neg, neg_neg]
  · exact tendsto_zetaArgS_nhdsLT_of_pos hpos

/-- Evaluation of `limUnder (𝓝[>] γ) zetaArgS` for $\gamma \ne 0$. -/
theorem limUnder_nhdsGT_zetaArgS {γ : ℝ} (hγ : γ ≠ 0) :
    limUnder (𝓝[>] γ) zetaArgS = zetaArgS γ + (zetaOrdinateMult γ : ℝ) / 2 :=
  (tendsto_zetaArgS_nhdsGT hγ).limUnder_eq

/-- Evaluation of `limUnder (𝓝[<] γ) zetaArgS` for $\gamma \ne 0$. -/
theorem limUnder_nhdsLT_zetaArgS {γ : ℝ} (hγ : γ ≠ 0) :
    limUnder (𝓝[<] γ) zetaArgS = zetaArgS γ - (zetaOrdinateMult γ : ℝ) / 2 :=
  (tendsto_zetaArgS_nhdsLT hγ).limUnder_eq

/-- Midpoint identity $S(\gamma) = \frac{1}{2}(S(\gamma^+) + S(\gamma^-))$ for every
$\gamma \ne 0$. -/
theorem zetaArgS_eq_midpoint {γ : ℝ} (hγ : γ ≠ 0) :
    zetaArgS γ = (limUnder (𝓝[>] γ) zetaArgS + limUnder (𝓝[<] γ) zetaArgS) / 2 := by
  rw [limUnder_nhdsGT_zetaArgS hγ, limUnder_nhdsLT_zetaArgS hγ]
  ring

/-- For every $\gamma \ne 0$, the jump $S(\gamma^+) - S(\gamma^-)$ equals the integer
`(zetaOrdinateMult γ : ℤ)`. -/
theorem exists_int_zetaArgS_jump {γ : ℝ} (hγ : γ ≠ 0) :
    ∃ m : ℤ, limUnder (𝓝[>] γ) zetaArgS - limUnder (𝓝[<] γ) zetaArgS = m := by
  refine ⟨(zetaOrdinateMult γ : ℤ), ?_⟩
  rw [limUnder_nhdsGT_zetaArgS hγ, limUnder_nhdsLT_zetaArgS hγ, Int.cast_natCast]
  ring

/-- For every $T > 0$, `riemannVonMangoldtMain T` expands as
$(T / (2\pi)) \log(T / (2\pi)) - T / (2\pi) + 7 / 8$. -/
theorem riemannVonMangoldtMain_eq_sub {T : ℝ} (hT : 0 < T) :
    riemannVonMangoldtMain T =
      (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi) + 7 / 8 := by
  rw [riemannVonMangoldtMain_eq]
  have hsplit : T / (2 * Real.pi * Real.exp 1) = (T / (2 * Real.pi)) / Real.exp 1 := by
    rw [div_div]
  rw [hsplit, Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
  ring

/-- Uniform $O(T^{-1})$ approximation between $\theta(T) / \pi + 1$ and the Riemann–von Mangoldt
main term for all $T > 0$. -/
theorem exists_abs_riemannSiegelTheta_div_pi_add_one_sub_main_le :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 < T →
      |(ExplicitPrimeAbundancy.riemannSiegelTheta T / Real.pi + 1) -
        riemannVonMangoldtMain T| ≤ C * T⁻¹ := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) ExplicitPrimeAbundancy.continuous_riemannSiegelTheta.continuousOn
  let C₁ : ℝ := |M₀| / Real.pi + 2 + Real.log (2 * Real.pi)
  have hlog2pi_nn : 0 ≤ Real.log (2 * Real.pi) :=
    Real.log_nonneg (by linarith [Real.two_le_pi])
  have hC₁_pos : 0 < C₁ := by
    dsimp only [C₁]
    positivity
  refine ⟨max 5 C₁, lt_max_of_lt_left (by norm_num), fun T hT ↦ ?_⟩
  rcases le_or_gt 1 T with hge1 | hlt1
  · have hstir := ExplicitPrimeAbundancy.abs_riemannSiegelTheta_sub_le hge1
    have hrewrite : (ExplicitPrimeAbundancy.riemannSiegelTheta T / Real.pi + 1) -
        riemannVonMangoldtMain T =
        (ExplicitPrimeAbundancy.riemannSiegelTheta T -
          ((T / 2) * Real.log (T / (2 * Real.pi)) - T / 2 - Real.pi / 8)) / Real.pi := by
      rw [riemannVonMangoldtMain_eq_sub hT]
      field_simp [Real.pi_pos.ne']
      ring
    rw [hrewrite, abs_div, abs_of_pos Real.pi_pos]
    have hdiv_le : |ExplicitPrimeAbundancy.riemannSiegelTheta T -
        ((T / 2) * Real.log (T / (2 * Real.pi)) - T / 2 - Real.pi / 8)| / Real.pi ≤ 5 * T⁻¹ := by
      calc _ ≤ (5 / T) / Real.pi :=
            div_le_div_of_nonneg_right hstir Real.pi_pos.le
        _ = (5 / Real.pi) * T⁻¹ := by rw [div_div, mul_comm T Real.pi, ← div_div, div_eq_mul_inv]
        _ ≤ 5 * T⁻¹ := by
            refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hT.le)
            exact div_le_self (by norm_num) (by linarith [Real.two_le_pi])
    exact hdiv_le.trans (mul_le_mul_of_nonneg_right (le_max_left 5 C₁) (inv_nonneg.mpr hT.le))
  · have hθ_bd : |ExplicitPrimeAbundancy.riemannSiegelTheta T| ≤ |M₀| := by
      have h1 := hM₀ T ⟨hT.le, hlt1.le⟩
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_abs_self M₀)
    have hθ_div : |ExplicitPrimeAbundancy.riemannSiegelTheta T / Real.pi| ≤ |M₀| / Real.pi := by
      rw [abs_div, abs_of_pos Real.pi_pos]
      exact div_le_div_of_nonneg_right hθ_bd Real.pi_pos.le
    have hTlogT : |(T / (2 * Real.pi)) * Real.log T| ≤ 1 / (2 * Real.pi) := by
      have hlog_nonpos : Real.log T ≤ 0 := Real.log_nonpos hT.le hlt1.le
      rw [abs_mul, abs_of_pos (by positivity : 0 < T / (2 * Real.pi)),
        abs_of_nonpos hlog_nonpos, ← Real.log_inv]
      have hinv_le : Real.log T⁻¹ ≤ T⁻¹ :=
        (Real.log_le_sub_one_of_pos (inv_pos.mpr hT)).trans (by linarith)
      calc (T / (2 * Real.pi)) * Real.log T⁻¹
          ≤ (T / (2 * Real.pi)) * T⁻¹ := mul_le_mul_of_nonneg_left hinv_le (by positivity)
        _ = 1 / (2 * Real.pi) := by field_simp [hT.ne']
    have hmain_bd : |riemannVonMangoldtMain T - 1| ≤
        1 / (2 * Real.pi) + Real.log (2 * Real.pi) + 1 / (2 * Real.pi) + 1 / 8 := by
      have hsplit : riemannVonMangoldtMain T - 1 =
          (T / (2 * Real.pi)) * Real.log T -
            (T / (2 * Real.pi)) * Real.log (2 * Real.pi) - T / (2 * Real.pi) - 1 / 8 := by
        rw [riemannVonMangoldtMain_eq_sub hT, Real.log_div hT.ne' (by positivity)]
        ring
      rw [hsplit]
      have hT_div_le1 : T / (2 * Real.pi) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Real.two_le_pi]
      have hT_div_le : T / (2 * Real.pi) ≤ 1 / (2 * Real.pi) :=
        div_le_div_of_nonneg_right hlt1.le (by positivity)
      have hterm2 : |(T / (2 * Real.pi)) * Real.log (2 * Real.pi)| ≤ Real.log (2 * Real.pi) := by
        rw [abs_of_nonneg (mul_nonneg (by positivity) hlog2pi_nn)]
        exact mul_le_of_le_one_left hlog2pi_nn hT_div_le1
      have hterm3 : |T / (2 * Real.pi)| ≤ 1 / (2 * Real.pi) := by
        rw [abs_of_pos (by positivity)]; exact hT_div_le
      calc |(T / (2 * Real.pi)) * Real.log T -
              (T / (2 * Real.pi)) * Real.log (2 * Real.pi) - T / (2 * Real.pi) - 1 / 8|
          ≤ |(T / (2 * Real.pi)) * Real.log T| +
              |(T / (2 * Real.pi)) * Real.log (2 * Real.pi)| +
              |T / (2 * Real.pi)| + |(1 / 8 : ℝ)| := by
            have h1 := abs_sub ((T / (2 * Real.pi)) * Real.log T -
              (T / (2 * Real.pi)) * Real.log (2 * Real.pi) - T / (2 * Real.pi)) (1 / 8)
            have h2 := abs_sub ((T / (2 * Real.pi)) * Real.log T -
              (T / (2 * Real.pi)) * Real.log (2 * Real.pi)) (T / (2 * Real.pi))
            have h3 := abs_sub ((T / (2 * Real.pi)) * Real.log T)
              ((T / (2 * Real.pi)) * Real.log (2 * Real.pi))
            linarith
        _ ≤ 1 / (2 * Real.pi) + Real.log (2 * Real.pi) + 1 / (2 * Real.pi) + 1 / 8 := by
            rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
            linarith
    have h1_div_pi : 1 / (2 * Real.pi) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [Real.two_le_pi]
    have htot_C₁ : |(ExplicitPrimeAbundancy.riemannSiegelTheta T / Real.pi + 1) -
        riemannVonMangoldtMain T| ≤ C₁ := by
      have htri : |(ExplicitPrimeAbundancy.riemannSiegelTheta T / Real.pi + 1) -
          riemannVonMangoldtMain T| ≤
          |ExplicitPrimeAbundancy.riemannSiegelTheta T / Real.pi| +
            |riemannVonMangoldtMain T - 1| := by
        rw [show (ExplicitPrimeAbundancy.riemannSiegelTheta T / Real.pi + 1) -
            riemannVonMangoldtMain T =
            ExplicitPrimeAbundancy.riemannSiegelTheta T / Real.pi -
              (riemannVonMangoldtMain T - 1) by ring]
        exact abs_sub _ _
      dsimp only [C₁]
      linarith
    have h1_le_inv : 1 ≤ T⁻¹ := one_le_inv₀ hT |>.mpr hlt1.le
    calc |(ExplicitPrimeAbundancy.riemannSiegelTheta T / Real.pi + 1) -
            riemannVonMangoldtMain T|
        ≤ C₁ * 1 := by linarith
      _ ≤ C₁ * T⁻¹ := mul_le_mul_of_nonneg_left h1_le_inv hC₁_pos.le
      _ ≤ max 5 C₁ * T⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_right 5 C₁) (inv_nonneg.mpr hT.le)

/-- Uniform $O(T^{-1})$ Riemann–von Mangoldt relation
$|N(T) - (\mathrm{main}(T) + S(T))| \le C T^{-1}$ for all $T > 0$ (both on and off nontrivial zero
ordinates). -/
theorem exists_abs_zetaZeroCountMid_sub_main_add_zetaArgS_le :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 < T →
      |zetaZeroCountMid T - (riemannVonMangoldtMain T + zetaArgS T)| ≤ C * T⁻¹ := by
  obtain ⟨C, hC_pos, hC⟩ := exists_abs_riemannSiegelTheta_div_pi_add_one_sub_main_le
  refine ⟨C, hC_pos, fun T hT ↦ ?_⟩
  have hid : zetaZeroCountMid T - (riemannVonMangoldtMain T + zetaArgS T) =
      (ExplicitPrimeAbundancy.riemannSiegelTheta T / Real.pi + 1) - riemannVonMangoldtMain T := by
    rw [zetaArgS_eq_zetaZeroCountMid_sub hT]
    ring
  rw [hid]
  exact hC T hT

/-- Uniform $O(T^{-1})$ Riemann–von Mangoldt relation
$|N(T) - ((T / (2\pi)) \log(T / (2\pi)) - T / (2\pi) + 7 / 8 + S(T))| \le C T^{-1}$ for all
$T > 0$. -/
theorem exists_abs_zetaZeroCountMid_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 < T →
      |zetaZeroCountMid T -
        ((T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi) + 7 / 8 +
          zetaArgS T)| ≤ C * T⁻¹ := by
  obtain ⟨C, hC_pos, hC⟩ := exists_abs_zetaZeroCountMid_sub_main_add_zetaArgS_le
  refine ⟨C, hC_pos, fun T hT ↦ ?_⟩
  rw [← riemannVonMangoldtMain_eq_sub hT]
  exact hC T hT

end Papers.arxiv_2205_04576
