module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caroline Hillairet, Anthony Reveillac, "On
   the chaotic expansion for counting processes", arXiv:2209.01972,
   https://arxiv.org/abs/2209.01972, DOI: https://doi.org/10.1214/24-ejp1193. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01972.MalliavinDerivatives
public import Papers.arxiv_2209_01972.MultipleIntegrals

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.Convergence

/-!
# Full-Space Wiener–Itô Extension, Orthogonality, and $L^2$-Isometry

Formalizes Section 2.2.2 of Hillairet and Réveillac, *On the chaotic expansion for counting
processes* (`arXiv:2209.01972`), under standard Lean axioms:

- Product Lebesgue measure `spaceMeasure` on $\mathbb{X}^j$, off-diagonal conullity, and
  $L^2(\mathbb{P})$-orthogonality and isometry of `wienerItoIntTM`.
- Martingale and $L^2(\mathbb{P})$ extension of `wienerItoInt` to $L^2_s(\mathbb{X}^j)$, with
  measurability, almost-sure convergence, $L^2$-convergence, zero mean, orthogonality, and
  isometry.

## Main declarations

- `Papers.«arxiv-2209.01972».spaceMeasure`,
  `Papers.«arxiv-2209.01972».ae_spaceMeasure_injective`,
  `Papers.«arxiv-2209.01972».integral_wienerItoIntTM_mul_ne`,
  `Papers.«arxiv-2209.01972».integral_wienerItoIntTM_mul_eq`,
  `Papers.«arxiv-2209.01972».integral_sq_wienerItoIntTM`.
- `Papers.«arxiv-2209.01972».wienerItoInt_eq_wienerItoIntTM_of_support`,
  `Papers.«arxiv-2209.01972».measurable_wienerItoInt`,
  `Papers.«arxiv-2209.01972».ae_tendsto_wienerItoIntTM`,
  `Papers.«arxiv-2209.01972».tendsto_eLpNorm_wienerItoIntTM`,
  `Papers.«arxiv-2209.01972».memLp_wienerItoInt_two`,
  `Papers.«arxiv-2209.01972».integral_wienerItoInt_eq_zero`,
  `Papers.«arxiv-2209.01972».integral_wienerItoInt_mul_ne`,
  `Papers.«arxiv-2209.01972».integral_wienerItoInt_mul_eq`,
  `Papers.«arxiv-2209.01972».integral_sq_wienerItoInt`.

## Source correspondence

- `main.tex` (`\label{definition:interated}`, `\label{eq:In}`):
  - `spaceMeasure`, `measurable_wienerItoInt`, `ae_tendsto_wienerItoIntTM`,
    `tendsto_eLpNorm_wienerItoIntTM`, `memLp_wienerItoInt_two`, `integral_wienerItoInt_eq_zero`,
    `integral_wienerItoInt_mul_ne`, `integral_wienerItoInt_mul_eq`, `integral_sq_wienerItoInt`.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2209_01972

/-! ### 1. Product Lebesgue Measure on $\mathbb{X}^j$ and Off-Diagonal Conullity -/

/-- Product Lebesgue measure $dx_1 \cdots dx_j$ on $\mathbb{X}^j$. -/
def spaceMeasure (j : ℕ) : Measure (Fin j → SpaceX) :=
  Measure.pi fun _ : Fin j ↦ lebesgueX

/-- Definitional unfolding of `spaceMeasure`. -/
lemma spaceMeasure_def (j : ℕ) :
    spaceMeasure j = Measure.pi fun _ : Fin j ↦ lebesgueX := (rfl)

/-- `spaceMeasure j` is `σ`-finite. -/
instance instSigmaFiniteSpaceMeasure (j : ℕ) : SigmaFinite (spaceMeasure j) := by
  rw [spaceMeasure_def]; infer_instance

/-- Bounded box $([0, T] \times [0, M])^j \subseteq \mathbb{X}^j$. -/
def rectBox (T M : ℝ≥0) (j : ℕ) : Set (Fin j → SpaceX) :=
  Set.univ.pi fun _ : Fin j ↦ rectTM T M

/-- Definitional unfolding of `rectBox`. -/
lemma rectBox_def (T M : ℝ≥0) (j : ℕ) :
    rectBox T M j = Set.univ.pi fun _ : Fin j ↦ rectTM T M := (rfl)

/-- Membership in `rectBox T M j` holds iff every coordinate belongs to `rectTM T M`. -/
@[simp] theorem mem_rectBox_iff {T M : ℝ≥0} {j : ℕ} {x : Fin j → SpaceX} :
    x ∈ rectBox T M j ↔ ∀ i, x i ∈ rectTM T M := by
  simp [rectBox_def]

/-- `rectBox T M j` is measurable in $\mathbb{X}^j$. -/
theorem measurableSet_rectBox (T M : ℝ≥0) (j : ℕ) : MeasurableSet (rectBox T M j) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_rectTM T M

/-- `rectMeasureTM T M j` is the restriction of `spaceMeasure j` to `(rectTM T M)^j`. -/
theorem rectMeasureTM_eq_restrict_spaceMeasure (T M : ℝ≥0) (j : ℕ) :
    rectMeasureTM T M j =
      (spaceMeasure j).restrict (Set.univ.pi fun _ : Fin j ↦ rectTM T M) := by
  rw [rectMeasureTM_def, spaceMeasure_def, Measure.restrict_pi_pi]

/-- `rectMeasureTM T M j` is the restriction of `spaceMeasure j` to `rectBox T M j`. -/
theorem rectMeasureTM_eq_restrict_rectBox (T M : ℝ≥0) (j : ℕ) :
    rectMeasureTM T M j = (spaceMeasure j).restrict (rectBox T M j) :=
  rectMeasureTM_eq_restrict_spaceMeasure T M j

private lemma spaceMeasure_eq_pair_zero {j : ℕ} {i k : Fin j} (hik : i ≠ k) :
    spaceMeasure j {x : Fin j → SpaceX | x i = x k} = 0 := by
  rcases j with _ | d
  · exact Fin.elim0 i
  · obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hik.symm
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ SpaceX) i
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ lebesgueX) i
    have hms : MeasurableSet {x : Fin (d + 1) → SpaceX | x i = x (i.succAbove k')} :=
      measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply _)
    have hpre : e.symm ⁻¹' {x : Fin (d + 1) → SpaceX | x i = x (i.succAbove k')} =
        {p : SpaceX × (Fin d → SpaceX) | p.1 = p.2 k'} := by
      ext ⟨z, y⟩; simp [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
    have hms2 : MeasurableSet {p : SpaceX × (Fin d → SpaceX) | p.1 = p.2 k'} :=
      measurableSet_eq_fun measurable_fst ((measurable_pi_apply k').comp measurable_snd)
    rw [spaceMeasure_def, ← hmp.symm.measure_preimage hms.nullMeasurableSet, hpre,
      Measure.prod_apply_symm hms2]
    have hsing : ∀ y : Fin d → SpaceX,
        (fun x : SpaceX ↦ (x, y)) ⁻¹' {p : SpaceX × (Fin d → SpaceX) | p.1 = p.2 k'} =
          {y k'} := fun y ↦ by ext z; simp
    simp_rw [hsing, measure_singleton]; simp

/-- Almost every tuple under `spaceMeasure j` has pairwise distinct coordinates. -/
theorem ae_spaceMeasure_injective (j : ℕ) :
    ∀ᵐ x ∂spaceMeasure j, Function.Injective x := by
  have hall : ∀ p : Fin j × Fin j, ∀ᵐ x ∂spaceMeasure j, p.1 ≠ p.2 → x p.1 ≠ x p.2 := by
    rintro ⟨i, k⟩; by_cases hik : i = k
    · exact Filter.Eventually.of_forall fun _ hne ↦ False.elim (hne hik)
    · have hae : ∀ᵐ x ∂spaceMeasure j, x i ≠ x k := by
        rw [ae_iff]; simpa only [not_ne_iff] using spaceMeasure_eq_pair_zero hik
      filter_upwards [hae] with x hx _ using hx
  filter_upwards [ae_all_iff.mpr hall] with x hx i k heq
  by_contra hne; exact hx (i, k) hne heq

/-- Almost every tuple under `rectMeasureTM T M j` is injective and lies in `(rectTM T M)^j`. -/
theorem ae_rectMeasureTM_injective_and_mem (T M : ℝ≥0) (j : ℕ) :
    ∀ᵐ x ∂rectMeasureTM T M j, Function.Injective x ∧ ∀ i, x i ∈ rectTM T M := by
  rw [rectMeasureTM_eq_restrict_rectBox]
  refine (ae_restrict_of_ae (ae_spaceMeasure_injective j)).and ?_
  filter_upwards [ae_restrict_mem (measurableSet_rectBox T M j)] with x hx i
  exact (mem_rectBox_iff.mp hx) i

/-- For any fixed tuple `x : Fin k → SpaceX`, `poissonP`-almost every configuration avoids all
coordinates of `x`. -/
theorem ae_poissonP_notMem_pts {k : ℕ} (x : Fin k → SpaceX) :
    ∀ᵐ ω ∂poissonP, ∀ i : Fin k, x i ∉ ω.pts := by
  refine ae_all_iff.mpr fun i ↦ ?_
  rw [ae_iff, poissonP_def]
  simpa using poissonConfigMeasure_mem_pts (z := (1 : ℝ≥0)) (ν := lebesgueX) (x i)

/-! ### 2. $L^2$-Orthogonality and Isometry of `wienerItoIntTM` -/

private lemma wienerItoIntTM_finCongr {T M : ℝ≥0} {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (f : (Fin m₁ → SpaceX) → ℝ) (ω : ConfigX) :
    wienerItoIntTM T M m₁ f ω = wienerItoIntTM T M m₂ (fun y ↦ f (y ∘ Fin.cast h)) ω := by
  subst h; rfl

/-- **$L^2$-orthogonality of `wienerItoIntTM` of distinct orders**: for $j \neq k$ and symmetric
square-integrable kernels $f, g$, $\mathbb{E}[I_j^{T,M}(f)\,I_k^{T,M}(g)] = 0$. -/
theorem integral_wienerItoIntTM_mul_ne (T M : ℝ≥0) {j k : ℕ} (hjk : j ≠ k)
    {f : (Fin j → SpaceX) → ℝ} {g : (Fin k → SpaceX) → ℝ}
    (hf_symm : IsSymmetricFun f) (hg_symm : IsSymmetricFun g)
    (hf : Measurable f) (hf2 : MemLp f 2 (rectMeasureTM T M j))
    (hg : Measurable g) (hg2 : MemLp g 2 (rectMeasureTM T M k)) :
    (∫ ω, wienerItoIntTM T M j f ω * wienerItoIntTM T M k g ω ∂poissonP) = 0 := by
  have aux : ∀ {a b : ℕ}, a < b → ∀ {φ : (Fin a → SpaceX) → ℝ} {ψ : (Fin b → SpaceX) → ℝ},
      IsSymmetricFun φ → Measurable φ → MemLp φ 2 (rectMeasureTM T M a) →
      Measurable ψ → MemLp ψ 2 (rectMeasureTM T M b) →
      (∫ ω, wienerItoIntTM T M a φ ω * wienerItoIntTM T M b ψ ω ∂poissonP) = 0 := by
    intro a b hab φ ψ hφ_symm hφ hφ2 hψ hψ2
    have hF := measurable_wienerItoIntTM T M a hφ
    have hF2 := memLp_wienerItoIntTM_two T M a hφ hφ2
    rw [← generalized_malliavin_ibp_TM T M b hψ hψ2 hF hF2,
      ← integral_prod_symm _ (integrable_mul_iterDiff T M b hψ hψ2 hF hF2),
      integral_prod _ (integrable_mul_iterDiff T M b hψ hψ2 hF hF2)]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_rectMeasureTM_injective_and_mem T M b] with x ⟨hx_inj, hxR⟩
    dsimp only [Pi.zero_apply]; refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_poissonP_notMem_pts x] with ω hxω
    dsimp only [Pi.zero_apply]
    rw [iterDiff_wienerItoIntTM_gt hab hφ_symm x hx_inj hxR hxω, mul_zero]
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · exact aux hlt hf_symm hf hf2 hg hg2
  · simp_rw [mul_comm (wienerItoIntTM T M j f _) (wienerItoIntTM T M k g _)]
    exact aux hgt hg_symm hg hg2 hf hf2

/-- **$L^2$-inner-product formula for `wienerItoIntTM`**: for symmetric square-integrable kernels
$f, g$ on $([0, T] \times [0, M])^j$,
$\mathbb{E}[I_j^{T,M}(f)\,I_j^{T,M}(g)] = j! \int_{([0,T]\times[0,M])^j} f(x)\,g(x)\,dx$. -/
theorem integral_wienerItoIntTM_mul_eq (T M : ℝ≥0) (j : ℕ)
    {f g : (Fin j → SpaceX) → ℝ}
    (hf_symm : IsSymmetricFun f) (hg_symm : IsSymmetricFun g)
    (hf : Measurable f) (hf2 : MemLp f 2 (rectMeasureTM T M j))
    (hg : Measurable g) (hg2 : MemLp g 2 (rectMeasureTM T M j)) :
    (∫ ω, wienerItoIntTM T M j f ω * wienerItoIntTM T M j g ω ∂poissonP) =
      (j.factorial : ℝ) * ∫ x, f x * g x ∂rectMeasureTM T M j := by
  let _ := hg_symm
  have hF := measurable_wienerItoIntTM T M j hf
  have hF2 := memLp_wienerItoIntTM_two T M j hf hf2
  rw [← generalized_malliavin_ibp_TM T M j hg hg2 hF hF2,
    ← integral_prod_symm _ (integrable_mul_iterDiff T M j hg hg2 hF hF2),
    integral_prod _ (integrable_mul_iterDiff T M j hg hg2 hF hF2), ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_rectMeasureTM_injective_and_mem T M j] with x ⟨hx_inj, hxR⟩
  have hae : ∀ᵐ ω ∂poissonP,
      g x * iterDiff x (wienerItoIntTM T M j f) ω = (j.factorial : ℝ) * (f x * g x) := by
    filter_upwards [ae_poissonP_notMem_pts x] with ω hxω
    rw [iterDiff_wienerItoIntTM_le (le_rfl : j ≤ j) hf_symm x hx_inj hxR hxω,
      show Nat.factorial j / Nat.factorial (j - j) = j.factorial by
        rw [Nat.sub_self, Nat.factorial_zero, Nat.div_one],
      wienerItoIntTM_finCongr (Nat.sub_self j) _ ω, wienerItoIntTM_zero]
    have happ : (Fin.append x (Fin.elim0 ∘ Fin.cast (Nat.sub_self j)) ∘
        Fin.cast (Nat.add_sub_of_le (le_rfl : j ≤ j)).symm) = x := by
      funext i; dsimp only [Function.comp_apply]
      rw [show i.cast (Nat.add_sub_of_le (le_rfl : j ≤ j)).symm = Fin.castAdd (j - j) i from by
        ext; rfl, Fin.append_left]
    rw [happ]; ring
  rw [integral_congr_ae hae, integral_const]; simp

/-- **$L^2$-isometry of `wienerItoIntTM`**: for symmetric $f \in L^2(([0,T]\times[0,M])^j)$,
$\mathbb{E}[I_j^{T,M}(f)^2] = j! \int_{([0,T]\times[0,M])^j} f(x)^2\,dx$. -/
theorem integral_sq_wienerItoIntTM (T M : ℝ≥0) (j : ℕ) {f : (Fin j → SpaceX) → ℝ}
    (hf_symm : IsSymmetricFun f) (hf : Measurable f) (hf2 : MemLp f 2 (rectMeasureTM T M j)) :
    (∫ ω, (wienerItoIntTM T M j f ω) ^ 2 ∂poissonP) =
      (j.factorial : ℝ) * ∫ x, (f x) ^ 2 ∂rectMeasureTM T M j := by
  simpa only [sq] using integral_wienerItoIntTM_mul_eq T M j hf_symm hf_symm hf hf2 hf hf2

/-! ### 3. Martingale and $L^2$-Extension of `wienerItoInt` to $L^2_s(\mathbb{X}^j)$ -/

/-- Every tuple `x : Fin j → SpaceX` eventually lies in `rectBox n n j` for large `n`. -/
theorem eventually_mem_rectBox {j : ℕ} (x : Fin j → SpaceX) :
    ∀ᶠ n : ℕ in atTop, x ∈ rectBox (n : ℝ≥0) (n : ℝ≥0) j := by
  let B : ℕ := Finset.univ.sup fun i : Fin j ↦ max ⌈(x i).1⌉₊ ⌈(x i).2⌉₊
  refine eventually_atTop.mpr ⟨B, fun n hn ↦ mem_rectBox_iff.mpr fun i ↦ ?_⟩
  have hiB : max ⌈(x i).1⌉₊ ⌈(x i).2⌉₊ ≤ n :=
    (Finset.le_sup (f := fun i : Fin j ↦ max ⌈(x i).1⌉₊ ⌈(x i).2⌉₊) (Finset.mem_univ i)).trans hn
  rw [mem_rectTM_iff]
  exact ⟨(Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hiB),
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hiB)⟩

private lemma wienerItoIntTM_eq_of_support {T M T' M' : ℝ≥0} (hT : T ≤ T') (hM : M ≤ M')
    (j : ℕ) {f : (Fin j → SpaceX) → ℝ}
    (hsupp : ∀ x : Fin j → SpaceX, (∃ i, x i ∉ rectTM T M) → f x = 0) (ω : ConfigX) :
    wienerItoIntTM T' M' j f ω = wienerItoIntTM T M j f ω := by
  have hsub : rectTM T M ⊆ rectTM T' M' := fun z hz ↦ by
    rw [mem_rectTM_iff] at hz ⊢; exact ⟨hz.1.trans hT, hz.2.trans hM⟩
  rw [wienerItoIntTM_def, wienerItoIntTM_def]
  refine Finset.sum_congr rfl fun J _ ↦ congrArg ((_ : ℝ) * ·) ?_
  let φ' : (Fin J.card → SpaceX) → ℝ :=
    fun x ↦ ∫ y, f (mergeTuple J x y) ∂rectMeasureTM T' M' (j - J.card)
  let φ : (Fin J.card → SpaceX) → ℝ :=
    fun x ↦ ∫ y, f (mergeTuple J x y) ∂rectMeasureTM T M (j - J.card)
  have hφ_zero : ∀ x : Fin J.card → SpaceX, (∃ a, x a ∉ rectTM T M) → φ' x = 0 := by
    rintro x ⟨a, ha⟩; dsimp only [φ']
    have hzero : (fun y ↦ f (mergeTuple J x y)) = 0 := funext fun y ↦ by
      refine hsupp _ ⟨mergeEquiv J (Sum.inl a), ?_⟩
      rw [mergeTuple_eq_elim, Function.comp_apply, (mergeEquiv J).symm_apply_apply]; exact ha
    rw [hzero, Pi.zero_def, integral_zero]
  have hφ_eq : ∀ x : Fin J.card → SpaceX, (∀ a, x a ∈ rectTM T M) → φ' x = φ x := fun x _ ↦ by
    dsimp only [φ', φ]
    rw [rectMeasureTM_eq_restrict_rectBox, rectMeasureTM_eq_restrict_rectBox]
    have hcompl : ∀ y, y ∉ rectBox T M (j - J.card) → f (mergeTuple J x y) = 0 := fun y hy ↦ by
      rw [mem_rectBox_iff, not_forall] at hy
      obtain ⟨b, hb⟩ := hy; refine hsupp _ ⟨mergeEquiv J (Sum.inr b), ?_⟩
      rw [mergeTuple_eq_elim, Function.comp_apply, (mergeEquiv J).symm_apply_apply]; exact hb
    have hbox_sub : rectBox T M (j - J.card) ⊆ rectBox T' M' (j - J.card) := fun y hy ↦
      mem_rectBox_iff.mpr fun b ↦ hsub ((mem_rectBox_iff.mp hy) b)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
        (μ := (spaceMeasure (j - J.card)).restrict (rectBox T' M' (j - J.card))) hcompl,
      Measure.restrict_restrict (measurableSet_rectBox T M (j - J.card)),
      Set.inter_eq_self_of_subset_left hbox_sub]
  rw [factorialIntTM_def, factorialIntTM_def]
  let inc : distinctTuples J.card (ω.pts ∩ rectTM T M) →
      distinctTuples J.card (ω.pts ∩ rectTM T' M') :=
    fun u ↦ ⟨u.1, mem_distinctTuples_iff.mpr ⟨(mem_distinctTuples_iff.mp u.2).1,
      (mem_distinctTuples_iff.mp u.2).2.trans (Set.inter_subset_inter_right _ hsub)⟩⟩
  have hinc_inj : Function.Injective inc :=
    fun _ _ h ↦ Subtype.ext (congrArg
      (Subtype.val : distinctTuples J.card (ω.pts ∩ rectTM T' M') → _) h)
  rw [← hinc_inj.tsum_eq (f := fun u ↦ φ' u.1) (fun u (hu : φ' u.1 ≠ 0) ↦ by
    have hall : ∀ a, u.1 a ∈ rectTM T M := fun a ↦ by
      by_contra ha; exact hu (hφ_zero u.1 ⟨a, ha⟩)
    exact ⟨⟨u.1, mem_distinctTuples_iff.mpr ⟨(mem_distinctTuples_iff.mp u.2).1, by
      rintro z ⟨a, rfl⟩; exact ⟨((mem_distinctTuples_iff.mp u.2).2 ⟨a, rfl⟩).1, hall a⟩⟩⟩,
      Subtype.ext rfl⟩)]
  exact tsum_congr fun u ↦ hφ_eq u.1 fun a ↦ ((mem_distinctTuples_iff.mp u.2).2 ⟨a, rfl⟩).2

/-- When `f` vanishes whenever any coordinate lies outside `rectTM T M`, the full-space integral
`wienerItoInt j f` coincides identically with `wienerItoIntTM T M j f`. -/
theorem wienerItoInt_eq_wienerItoIntTM_of_support {T M : ℝ≥0} (j : ℕ)
    {f : (Fin j → SpaceX) → ℝ}
    (hsupp : ∀ x : Fin j → SpaceX, (∃ i, x i ∉ rectTM T M) → f x = 0) (ω : ConfigX) :
    wienerItoInt j f ω = wienerItoIntTM T M j f ω := by
  rw [wienerItoInt_def]
  have hev : (fun _ : ℕ ↦ wienerItoIntTM T M j f ω) =ᶠ[atTop]
      fun n : ℕ ↦ wienerItoIntTM (n : ℝ≥0) (n : ℝ≥0) j f ω := by
    refine eventually_atTop.mpr ⟨max ⌈T⌉₊ ⌈M⌉₊, fun n hn ↦ (wienerItoIntTM_eq_of_support
      ((Nat.le_ceil T).trans (by exact_mod_cast (le_max_left _ _).trans hn))
      ((Nat.le_ceil M).trans (by exact_mod_cast (le_max_right _ _).trans hn))
      j hsupp ω).symm⟩
  exact (tendsto_const_nhds.congr' hev).limUnder_eq

/-- Measurability of `wienerItoInt j f` when `f` is measurable. -/
@[fun_prop] theorem measurable_wienerItoInt (j : ℕ) {f : (Fin j → SpaceX) → ℝ}
    (hf : Measurable f) : Measurable (wienerItoInt j f) := by
  rw [show wienerItoInt j f =
      fun ω ↦ limUnder atTop fun n : ℕ ↦ wienerItoIntTM (n : ℝ≥0) (n : ℝ≥0) j f ω from
      funext (wienerItoInt_def j f)]
  exact (StronglyMeasurable.limUnder fun n : ℕ ↦
    (measurable_wienerItoIntTM (n : ℝ≥0) (n : ℝ≥0) j hf).stronglyMeasurable).measurable

/-- Indicator truncation of a kernel `f` to `rectBox T M j`. -/
def truncKernel (T M : ℝ≥0) (j : ℕ) (f : (Fin j → SpaceX) → ℝ) :
    (Fin j → SpaceX) → ℝ :=
  (rectBox T M j).indicator f

/-- Definitional unfolding of `truncKernel`. -/
lemma truncKernel_def (T M : ℝ≥0) (j : ℕ) (f : (Fin j → SpaceX) → ℝ) :
    truncKernel T M j f = (rectBox T M j).indicator f := (rfl)

/-- Pointwise evaluation of `truncKernel`. -/
theorem truncKernel_apply (T M : ℝ≥0) (j : ℕ) (f : (Fin j → SpaceX) → ℝ)
    (x : Fin j → SpaceX) :
    truncKernel T M j f x = (rectBox T M j).indicator f x := (rfl)

/-- `truncKernel T M j f` preserves symmetry of `f`. -/
theorem isSymmetricFun_truncKernel (T M : ℝ≥0) (j : ℕ) {f : (Fin j → SpaceX) → ℝ}
    (hf : IsSymmetricFun f) : IsSymmetricFun (truncKernel T M j f) := by
  rw [isSymmetricFun_iff]; intro σ x
  have hmem : x ∘ σ ∈ rectBox T M j ↔ x ∈ rectBox T M j := by
    simp only [mem_rectBox_iff, Function.comp_apply]
    exact ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i ↦ h (σ i)⟩
  by_cases hx : x ∈ rectBox T M j
  · simp [truncKernel_apply, hx, hmem.mpr hx, (isSymmetricFun_iff.mp hf) σ x]
  · simp [truncKernel_apply, hx, mt hmem.mp hx]

/-- Measurability of `truncKernel T M j f` when `f` is measurable. -/
theorem measurable_truncKernel (T M : ℝ≥0) (j : ℕ) {f : (Fin j → SpaceX) → ℝ}
    (hf : Measurable f) : Measurable (truncKernel T M j f) :=
  hf.indicator (measurableSet_rectBox T M j)

/-- `truncKernel T M j f` vanishes outside `rectBox T M j`. -/
theorem truncKernel_eq_zero_of_notMem (T M : ℝ≥0) (j : ℕ) (f : (Fin j → SpaceX) → ℝ)
    (x : Fin j → SpaceX) (hx : ∃ i, x i ∉ rectTM T M) :
    truncKernel T M j f x = 0 := by
  rcases hx with ⟨i, hi⟩
  exact Set.indicator_of_notMem (fun h ↦ hi ((mem_rectBox_iff.mp h) i)) f

/-- `wienerItoIntTM T M j` ignores the restriction of `f` to `rectBox T M j`. -/
theorem wienerItoIntTM_truncKernel_eq (T M : ℝ≥0) (j : ℕ) (f : (Fin j → SpaceX) → ℝ)
    (ω : ConfigX) :
    wienerItoIntTM T M j (truncKernel T M j f) ω = wienerItoIntTM T M j f ω := by
  rw [wienerItoIntTM_def, wienerItoIntTM_def]
  refine Finset.sum_congr rfl fun J _ ↦ congrArg ((_ : ℝ) * ·) ?_
  rw [factorialIntTM_def, factorialIntTM_def]; refine tsum_congr fun u ↦ ?_
  rw [rectMeasureTM_eq_restrict_rectBox]
  refine setIntegral_congr_fun (measurableSet_rectBox T M (j - J.card)) fun y hy ↦ ?_
  rw [truncKernel_apply]
  refine Set.indicator_of_mem (mem_rectBox_iff.mpr fun i ↦ ?_) f
  rw [mergeTuple_eq_elim]; dsimp only [Function.comp_apply]
  rcases (mergeEquiv J).symm i with a | b
  · exact ((mem_distinctTuples_iff.mp u.2).2 ⟨a, rfl⟩).2
  · exact (mem_rectBox_iff.mp hy) b

/-- Any function in $L^2(\mathbb{X}^j)$ lies in $L^2(([0, T] \times [0, M])^j)$. -/
theorem memLp_rectMeasureTM_of_spaceMeasure (T M : ℝ≥0) (j : ℕ)
    {f : (Fin j → SpaceX) → ℝ} (hf2 : MemLp f 2 (spaceMeasure j)) :
    MemLp f 2 (rectMeasureTM T M j) := by
  rw [rectMeasureTM_eq_restrict_rectBox]; exact hf2.restrict _

private lemma memLp_truncKernel_spaceMeasure (T M : ℝ≥0) (j : ℕ)
    {f : (Fin j → SpaceX) → ℝ} (hf2 : MemLp f 2 (spaceMeasure j)) :
    MemLp (truncKernel T M j f) 2 (spaceMeasure j) :=
  MemLp.indicator (measurableSet_rectBox T M j).nullMeasurableSet hf2

/-- If `F` is invariant under `PointConfig.window W`, then `iterDiff x F ω = 0` whenever some
coordinate `x i` lies outside `W`. -/
theorem iterDiff_eq_zero_of_window_invariant {W : Set SpaceX} {F : ConfigX → ℝ}
    (hwin : ∀ η : ConfigX, F (η.window W) = F η) {j : ℕ} (x : Fin j → SpaceX)
    (hx : ∃ i : Fin j, x i ∉ W) (ω : ConfigX) :
    iterDiff x F ω = 0 := by
  rcases hx with ⟨i₀, hi₀⟩
  rw [iterDiff_eq_sum_powerset, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun J : Finset (Fin j) ↦ i₀ ∈ J)]
  have hbij : (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin j) ↦ i₀ ∈ J),
      (-1 : ℝ) ^ (j - J.card) * F (addFinset x J ω)) =
      ∑ K ∈ Finset.univ.filter (fun K : Finset (Fin j) ↦ i₀ ∉ K),
        (-1 : ℝ) ^ (j - (insert i₀ K).card) * F (addFinset x (insert i₀ K) ω) := by
    refine (Finset.sum_bij (fun K _ ↦ insert i₀ K) (fun _ _ ↦ by simp) (fun K₁ hK₁ K₂ hK₂ h ↦ ?_)
      (fun J hJ ↦ ⟨J.erase i₀, by simp, Finset.insert_erase (Finset.mem_filter.mp hJ).2⟩)
      (fun _ _ ↦ rfl)).symm
    simpa [(Finset.mem_filter.mp hK₁).2, (Finset.mem_filter.mp hK₂).2] using
      congrArg (fun S ↦ S.erase i₀) h
  rw [hbij, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun K hK ↦ ?_
  have hi₀K : i₀ ∉ K := (Finset.mem_filter.mp hK).2
  have hcard_lt : K.card < j := by
    have hle := Finset.card_le_univ (insert i₀ K)
    rw [Finset.card_insert_of_notMem hi₀K, Fintype.card_fin] at hle; omega
  have hwin_eq : (addFinset x (insert i₀ K) ω).window W = (addFinset x K ω).window W := by
    ext z; simp only [PointConfig.pts_window, addFinset_def, PointConfig.pts_union,
      Set.mem_inter_iff, Set.mem_union, Finset.coe_image, Finset.coe_insert, Set.image_insert_eq,
      Set.mem_insert_iff, Set.mem_image, Finset.mem_coe]
    exact ⟨fun ⟨h, hzW⟩ ↦ h.elim (fun hω ↦ ⟨Or.inl hω, hzW⟩) fun h' ↦ h'.elim
      (fun heq ↦ False.elim (hi₀ (heq ▸ hzW))) (fun hk ↦ ⟨Or.inr hk, hzW⟩),
      fun ⟨h, hzW⟩ ↦ ⟨h.elim Or.inl (Or.inr ∘ Or.inr), hzW⟩⟩
  rw [← hwin (addFinset x (insert i₀ K) ω), ← hwin (addFinset x K ω), hwin_eq,
    Finset.card_insert_of_notMem hi₀K, show j - K.card = (j - (K.card + 1)) + 1 by omega,
    pow_succ]
  ring

private def windowFiltration : Filtration ℕ (inferInstance : MeasurableSpace ConfigX) where
  seq n := MeasurableSpace.comap (PointConfig.window (rectTM (n : ℝ≥0) (n : ℝ≥0))) inferInstance
  mono' m n hmn := by
    dsimp only
    have hsub : rectTM (m : ℝ≥0) (m : ℝ≥0) ⊆ rectTM (n : ℝ≥0) (n : ℝ≥0) := fun z hz ↦ by
      rw [mem_rectTM_iff] at hz ⊢
      exact ⟨hz.1.trans (by exact_mod_cast hmn), hz.2.trans (by exact_mod_cast hmn)⟩
    have hcomp : PointConfig.window (rectTM (m : ℝ≥0) (m : ℝ≥0)) =
        (PointConfig.window (rectTM (m : ℝ≥0) (m : ℝ≥0))) ∘
          (PointConfig.window (rectTM (n : ℝ≥0) (n : ℝ≥0))) := by
      funext ω; ext z; simp only [Function.comp_apply, PointConfig.pts_window, Set.mem_inter_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hsub h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (measurable_window_of_measurableSet (measurableSet_rectTM _ _)).comap_le
  le' n := (measurable_window_of_measurableSet (measurableSet_rectTM _ _)).comap_le

private lemma martingale_wienerItoIntTM (j : ℕ) {f : (Fin j → SpaceX) → ℝ}
    (hf : Measurable f) (hf2 : MemLp f 2 (spaceMeasure j)) :
    Martingale (fun n : ℕ ↦ wienerItoIntTM (n : ℝ≥0) (n : ℝ≥0) j f) windowFiltration poissonP := by
  refine martingale_of_setIntegral_eq_succ (fun n ↦ ?_) (fun n ↦
    (memLp_wienerItoIntTM_two (n : ℝ≥0) (n : ℝ≥0) j hf
      (memLp_rectMeasureTM_of_spaceMeasure _ _ j hf2)).integrable one_le_two) fun n s hs ↦ ?_
  · change StronglyMeasurable[windowFiltration n] (wienerItoIntTM (n : ℝ≥0) (n : ℝ≥0) j f)
    rw [show wienerItoIntTM (n : ℝ≥0) (n : ℝ≥0) j f =
        (wienerItoIntTM (n : ℝ≥0) (n : ℝ≥0) j f) ∘
          PointConfig.window (rectTM (n : ℝ≥0) (n : ℝ≥0)) from
        funext fun ω ↦ (wienerItoIntTM_window (n : ℝ≥0) (n : ℝ≥0) j f ω).symm]
    exact ((measurable_wienerItoIntTM (n : ℝ≥0) (n : ℝ≥0) j hf).comp
      (comap_measurable _)).stronglyMeasurable
  · rcases hs with ⟨t, ht, rfl⟩
    let W := rectTM (n : ℝ≥0) (n : ℝ≥0)
    let s' : Set ConfigX := PointConfig.window W ⁻¹' t
    have hs'_meas : MeasurableSet s' :=
      (measurable_window_of_measurableSet (measurableSet_rectTM _ _)) ht
    let G : ConfigX → ℝ := s'.indicator 1
    have hG_meas : Measurable G := measurable_const.indicator hs'_meas
    have hG_lp : MemLp G 2 poissonP :=
      MemLp.indicator hs'_meas.nullMeasurableSet (memLp_const (1 : ℝ))
    have hG_win : ∀ η : ConfigX, G (η.window W) = G η := fun η ↦ by
      have hww : (η.window W).window W = η.window W := by ext z; simp [PointConfig.pts_window]
      dsimp only [G, s']
      by_cases hmem : η.window W ∈ t
      · simp [show η ∈ PointConfig.window W ⁻¹' t from hmem,
          show η.window W ∈ PointConfig.window W ⁻¹' t by simpa [hww] using hmem]
      · simp [show η ∉ PointConfig.window W ⁻¹' t from hmem,
          show η.window W ∉ PointConfig.window W ⁻¹' t by simpa [hww] using hmem]
    let k : (Fin j → SpaceX) → ℝ := fun x ↦ f x - truncKernel (n : ℝ≥0) (n : ℝ≥0) j f x
    have hk_meas : Measurable k := hf.sub (measurable_truncKernel _ _ j hf)
    have hk_lp : MemLp k 2 (rectMeasureTM ((n + 1 : ℕ) : ℝ≥0) ((n + 1 : ℕ) : ℝ≥0) j) :=
      (memLp_rectMeasureTM_of_spaceMeasure _ _ j hf2).sub
        (memLp_rectMeasureTM_of_spaceMeasure _ _ j (memLp_truncKernel_spaceMeasure _ _ j hf2))
    have hibp := generalized_malliavin_ibp_TM ((n + 1 : ℕ) : ℝ≥0) ((n + 1 : ℕ) : ℝ≥0) j
      hk_meas hk_lp hG_meas hG_lp
    have hlhs_zero : (∫ ω, (∫ x, k x * iterDiff x G ω
        ∂rectMeasureTM ((n + 1 : ℕ) : ℝ≥0) ((n + 1 : ℕ) : ℝ≥0) j) ∂poissonP) = 0 := by
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Pi.zero_apply]
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [Pi.zero_apply]
      by_cases hx : x ∈ rectBox (n : ℝ≥0) (n : ℝ≥0) j
      · rw [show k x = 0 by simp [k, truncKernel_apply, hx], zero_mul]
      · rw [mem_rectBox_iff, not_forall] at hx
        rw [iterDiff_eq_zero_of_window_invariant hG_win x hx ω, mul_zero]
    rw [hlhs_zero] at hibp
    have hsub_ae := wienerItoIntTM_sub_ae ((n + 1 : ℕ) : ℝ≥0) ((n + 1 : ℕ) : ℝ≥0) j
      ((memLp_rectMeasureTM_of_spaceMeasure _ _ j hf2).integrable one_le_two)
      ((memLp_rectMeasureTM_of_spaceMeasure _ _ j
        (memLp_truncKernel_spaceMeasure (n : ℝ≥0) (n : ℝ≥0) j hf2)).integrable one_le_two)
    have hint1 := integrable_mul_wienerItoIntTM ((n + 1 : ℕ) : ℝ≥0) ((n + 1 : ℕ) : ℝ≥0) j hf
      (memLp_rectMeasureTM_of_spaceMeasure _ _ j hf2) hG_lp
    have hint2 := integrable_mul_wienerItoIntTM (n : ℝ≥0) (n : ℝ≥0) j hf
      (memLp_rectMeasureTM_of_spaceMeasure _ _ j hf2) hG_lp
    have heq_int : (∫ ω, G ω * wienerItoIntTM ((n + 1 : ℕ) : ℝ≥0) ((n + 1 : ℕ) : ℝ≥0) j k ω
        ∂poissonP) =
        (∫ ω, G ω * wienerItoIntTM ((n + 1 : ℕ) : ℝ≥0) ((n + 1 : ℕ) : ℝ≥0) j f ω ∂poissonP) -
          ∫ ω, G ω * wienerItoIntTM (n : ℝ≥0) (n : ℝ≥0) j f ω ∂poissonP := by
      rw [← integral_sub hint1 hint2]; refine integral_congr_ae ?_
      filter_upwards [hsub_ae] with ω hω
      change G ω * wienerItoIntTM _ _ j (fun x ↦ f x - truncKernel _ _ j f x) ω = _
      rw [hω, (wienerItoIntTM_eq_of_support (by exact_mod_cast Nat.le_succ n)
        (by exact_mod_cast Nat.le_succ n) j
        (truncKernel_eq_zero_of_notMem (n : ℝ≥0) (n : ℝ≥0) j f) ω).trans
        (wienerItoIntTM_truncKernel_eq (n : ℝ≥0) (n : ℝ≥0) j f ω)]; ring
    have hind_eq : ∀ Φ : ConfigX → ℝ, (∫ ω in s', Φ ω ∂poissonP) = ∫ ω, G ω * Φ ω ∂poissonP :=
      fun Φ ↦ by
        rw [← integral_indicator hs'_meas]
        exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
          by_cases hω : ω ∈ s' <;> simp [G, hω])
    rw [hind_eq, hind_eq, sub_eq_zero.mp (heq_int.symm.trans hibp.symm)]

/-- Characterization of `eLpNorm φ 2 μ` in terms of `∫ x, (φ x) ^ 2 ∂μ`. -/
theorem eLpNorm_two_sq_eq_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {φ : α → ℝ} (hφ : AEStronglyMeasurable φ μ) (hφ2 : MemLp φ 2 μ) :
    eLpNorm φ 2 μ = ENNReal.ofReal (∫ x, (φ x) ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hφ]
  simp only [ENNReal.toReal_ofNat, one_div]; congr 1
  rw [ofReal_integral_eq_lintegral_ofReal hφ2.integrable_sq
    (Filter.Eventually.of_forall fun x ↦ sq_nonneg (φ x))]
  refine lintegral_congr fun x ↦ ?_
  rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

private lemma memLp_of_eLpNorm_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    {φ : α → ℝ} {R : ℝ≥0∞} (hR : R < ⊤) (hle : eLpNorm φ p μ ≤ R) : MemLp φ p μ := by
  rw [memLp_iff]; exact lt_of_le_of_lt hle hR

private lemma tendsto_ofReal_sqrt {f : ℕ → ℝ} (ht : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal (f n) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
  have ht2 := (ENNReal.continuous_ofReal.tendsto 0).comp ht
  rw [ENNReal.ofReal_zero] at ht2
  have ht3 := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp ht2
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at ht3
  exact ht3

/-- Almost-sure convergence of `wienerItoIntTM n n j f` to `wienerItoInt j f` as $n \to \infty$ for
symmetric $f \in L^2(\mathbb{X}^j)$. -/
theorem ae_tendsto_wienerItoIntTM (j : ℕ) {f : (Fin j → SpaceX) → ℝ}
    (hf_symm : IsSymmetricFun f) (hf : Measurable f) (hf2 : MemLp f 2 (spaceMeasure j)) :
    ∀ᵐ ω ∂poissonP,
      Tendsto (fun n : ℕ ↦ wienerItoIntTM (n : ℝ≥0) (n : ℝ≥0) j f ω)
        atTop (𝓝 (wienerItoInt j f ω)) := by
  let C : ℝ≥0 :=
    (ENNReal.ofReal ((j.factorial : ℝ) * ∫ x, (f x) ^ 2 ∂spaceMeasure j) ^ (1 / 2 : ℝ)).toNNReal
  have hbdd : ∀ n : ℕ,
      eLpNorm (wienerItoIntTM (n : ℝ≥0) (n : ℝ≥0) j f) 1 poissonP ≤ (C : ℝ≥0∞) := fun n ↦ by
    refine (eLpNorm_le_eLpNorm_of_exponent_le one_le_two).trans ?_
    have hlp_n := memLp_wienerItoIntTM_two (n : ℝ≥0) (n : ℝ≥0) j hf
      (memLp_rectMeasureTM_of_spaceMeasure _ _ j hf2)
    rw [eLpNorm_two_sq_eq_integral_sq
        (measurable_wienerItoIntTM _ _ j hf).aestronglyMeasurable hlp_n,
      integral_sq_wienerItoIntTM _ _ j hf_symm hf (memLp_rectMeasureTM_of_spaceMeasure _ _ j hf2),
      ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)]
    have hle_int : (∫ x, (f x) ^ 2 ∂rectMeasureTM (n : ℝ≥0) (n : ℝ≥0) j) ≤
        ∫ x, (f x) ^ 2 ∂spaceMeasure j := by
      rw [rectMeasureTM_eq_restrict_rectBox]
      exact setIntegral_le_integral hf2.integrable_sq
        (Filter.Eventually.of_forall fun x ↦ sq_nonneg (f x))
    gcongr
  filter_upwards [(martingale_wienerItoIntTM j hf hf2).submartingale.ae_tendsto_limitProcess
      ((iSup_le hbdd).trans_lt ENNReal.coe_lt_top)]
    with ω hω
  rw [wienerItoInt_def, hω.limUnder_eq]; exact hω

private lemma tendsto_integral_sq_sub_truncKernel (j : ℕ) {f : (Fin j → SpaceX) → ℝ}
    (hf : Measurable f) (hf2 : MemLp f 2 (spaceMeasure j)) :
    Tendsto (fun m : ℕ ↦ ∫ x, (f x - truncKernel (m : ℝ≥0) (m : ℝ≥0) j f x) ^ 2 ∂spaceMeasure j)
      atTop (𝓝 0) := by
  have ht := tendsto_integral_of_dominated_convergence (μ := spaceMeasure j)
    (F := fun m : ℕ ↦ fun x ↦ (f x - truncKernel (m : ℝ≥0) (m : ℝ≥0) j f x) ^ 2)
    (f := fun _ ↦ (0 : ℝ)) (fun x ↦ (f x) ^ 2)
    (fun m ↦ ((hf.sub (measurable_truncKernel (m : ℝ≥0) (m : ℝ≥0) j hf)).pow_const
      2).aestronglyMeasurable)
    hf2.integrable_sq
    (fun m ↦ Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), truncKernel_apply]
      by_cases hx : x ∈ rectBox (m : ℝ≥0) (m : ℝ≥0) j
      · rw [Set.indicator_of_mem hx, sub_self, zero_pow two_ne_zero]; exact sq_nonneg (f x)
      · rw [Set.indicator_of_notMem hx, sub_zero])
    (Filter.Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' (by
      filter_upwards [eventually_mem_rectBox x] with m hx
      rw [truncKernel_apply, Set.indicator_of_mem hx, sub_self, zero_pow two_ne_zero]))
  simpa using ht

private lemma eLpNorm_wienerItoIntTM_sub_le (j : ℕ) {f : (Fin j → SpaceX) → ℝ}
    (hf_symm : IsSymmetricFun f) (hf : Measurable f) (hf2 : MemLp f 2 (spaceMeasure j)) (m : ℕ) :
    eLpNorm (fun ω ↦ wienerItoIntTM (m : ℝ≥0) (m : ℝ≥0) j f ω - wienerItoInt j f ω) 2 poissonP ≤
      ENNReal.ofReal ((j.factorial : ℝ) *
        ∫ x, (f x - truncKernel (m : ℝ≥0) (m : ℝ≥0) j f x) ^ 2 ∂spaceMeasure j) ^ (1 / 2 : ℝ) := by
  refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (f := fun (n : ℕ) ω ↦
      wienerItoIntTM (m : ℝ≥0) (m : ℝ≥0) j f ω - wienerItoIntTM (n : ℝ≥0) (n : ℝ≥0) j f ω) ?_
    (fun n ↦ ((measurable_wienerItoIntTM _ _ j hf).sub
      (measurable_wienerItoIntTM _ _ j hf)).aestronglyMeasurable)
    ((measurable_wienerItoIntTM _ _ j hf).sub (measurable_wienerItoInt j hf)).aestronglyMeasurable
    ?_
  · refine eventually_atTop.mpr ⟨m, fun n hmn ↦ ?_⟩
    let k : (Fin j → SpaceX) → ℝ := fun x ↦ truncKernel (m : ℝ≥0) (m : ℝ≥0) j f x - f x
    have hk_symm : IsSymmetricFun k := by
      rw [isSymmetricFun_iff]; intro σ x
      simp [k, (isSymmetricFun_iff.mp (isSymmetricFun_truncKernel (m : ℝ≥0) (m : ℝ≥0) j hf_symm))
        σ x, (isSymmetricFun_iff.mp hf_symm) σ x]
    have hk_meas : Measurable k := (measurable_truncKernel (m : ℝ≥0) (m : ℝ≥0) j hf).sub hf
    have hk_lp : MemLp k 2 (rectMeasureTM (n : ℝ≥0) (n : ℝ≥0) j) :=
      (memLp_rectMeasureTM_of_spaceMeasure (n : ℝ≥0) (n : ℝ≥0) j
        (memLp_truncKernel_spaceMeasure (m : ℝ≥0) (m : ℝ≥0) j hf2)).sub
        (memLp_rectMeasureTM_of_spaceMeasure (n : ℝ≥0) (n : ℝ≥0) j hf2)
    have hae_eq : (fun ω ↦ wienerItoIntTM (m : ℝ≥0) (m : ℝ≥0) j f ω -
        wienerItoIntTM (n : ℝ≥0) (n : ℝ≥0) j f ω) =ᵐ[poissonP]
        wienerItoIntTM (n : ℝ≥0) (n : ℝ≥0) j k := by
      have hsub := wienerItoIntTM_sub_ae (n : ℝ≥0) (n : ℝ≥0) j
        ((memLp_rectMeasureTM_of_spaceMeasure (n : ℝ≥0) (n : ℝ≥0) j
          (memLp_truncKernel_spaceMeasure (m : ℝ≥0) (m : ℝ≥0) j hf2)).integrable one_le_two)
        ((memLp_rectMeasureTM_of_spaceMeasure (n : ℝ≥0) (n : ℝ≥0) j hf2).integrable one_le_two)
      filter_upwards [hsub] with ω hω
      have hm_eq : wienerItoIntTM (n : ℝ≥0) (n : ℝ≥0) j (truncKernel (m : ℝ≥0) (m : ℝ≥0) j f) ω =
          wienerItoIntTM (m : ℝ≥0) (m : ℝ≥0) j f ω :=
        (wienerItoIntTM_eq_of_support (by exact_mod_cast hmn) (by exact_mod_cast hmn) j
          (truncKernel_eq_zero_of_notMem (m : ℝ≥0) (m : ℝ≥0) j f) ω).trans
          (wienerItoIntTM_truncKernel_eq (m : ℝ≥0) (m : ℝ≥0) j f ω)
      exact (hm_eq ▸ hω).symm
    rw [eLpNorm_congr_ae hae_eq,
      eLpNorm_two_sq_eq_integral_sq (measurable_wienerItoIntTM _ _ j hk_meas).aestronglyMeasurable
        (memLp_wienerItoIntTM_two _ _ j hk_meas hk_lp),
      integral_sq_wienerItoIntTM _ _ j hk_symm hk_meas hk_lp]
    have hle_int : (∫ x, (k x) ^ 2 ∂rectMeasureTM (n : ℝ≥0) (n : ℝ≥0) j) ≤
        ∫ x, (f x - truncKernel (m : ℝ≥0) (m : ℝ≥0) j f x) ^ 2 ∂spaceMeasure j := by
      rw [show (fun x ↦ (k x) ^ 2) = fun x ↦ (f x - truncKernel (m : ℝ≥0) (m : ℝ≥0) j f x) ^ 2
        from funext fun x ↦ by dsimp [k]; ring, rectMeasureTM_eq_restrict_rectBox]
      exact setIntegral_le_integral
        (hf2.sub (memLp_truncKernel_spaceMeasure _ _ j hf2)).integrable_sq
        (Filter.Eventually.of_forall fun x ↦ sq_nonneg _)
    gcongr
  · filter_upwards [ae_tendsto_wienerItoIntTM j hf_symm hf hf2] with ω hω
    exact tendsto_const_nhds.sub hω

/-- **$L^2(\mathbb{P})$ convergence of `wienerItoIntTM n n j f` to `wienerItoInt j f`** as
$n \to \infty$ for symmetric $f \in L^2(\mathbb{X}^j)$. -/
theorem tendsto_eLpNorm_wienerItoIntTM (j : ℕ) {f : (Fin j → SpaceX) → ℝ}
    (hf_symm : IsSymmetricFun f) (hf : Measurable f) (hf2 : MemLp f 2 (spaceMeasure j)) :
    Tendsto (fun n : ℕ ↦ eLpNorm
      (fun ω ↦ wienerItoIntTM (n : ℝ≥0) (n : ℝ≥0) j f ω - wienerItoInt j f ω) 2 poissonP)
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_ofReal_sqrt ?_) (fun _ ↦ bot_le) (eLpNorm_wienerItoIntTM_sub_le j hf_symm hf hf2)
  simpa using (tendsto_integral_sq_sub_truncKernel j hf hf2).const_mul (j.factorial : ℝ)

/-- **$L^2(\mathbb{P})$-integrability of `wienerItoInt j f`** for symmetric
$f \in L^2(\mathbb{X}^j)$. -/
theorem memLp_wienerItoInt_two (j : ℕ) {f : (Fin j → SpaceX) → ℝ}
    (hf_symm : IsSymmetricFun f) (hf : Measurable f) (hf2 : MemLp f 2 (spaceMeasure j)) :
    MemLp (wienerItoInt j f) 2 poissonP := by
  have h0 := memLp_wienerItoIntTM_two 0 0 j hf (memLp_rectMeasureTM_of_spaceMeasure 0 0 j hf2)
  have hdiff : MemLp
      (fun ω ↦ wienerItoIntTM (0 : ℕ) (0 : ℕ) j f ω - wienerItoInt j f ω) 2 poissonP :=
    memLp_of_eLpNorm_le
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) ENNReal.ofReal_ne_top)
      (eLpNorm_wienerItoIntTM_sub_le j hf_symm hf hf2 0)
  exact (h0.sub hdiff).ae_eq (Filter.Eventually.of_forall fun ω ↦ by simp)

/-- Convergence of `∫ ω, A n ω * B n ω ∂poissonP` when `A n → a` and `B n → b` in $L^2$. -/
theorem tendsto_integral_mul_of_eLpNorm_two {A B : ℕ → ConfigX → ℝ} {a b : ConfigX → ℝ}
    (hAn : ∀ n, MemLp (A n) 2 poissonP) (ha : MemLp a 2 poissonP)
    (hAt : Tendsto (fun n ↦ eLpNorm (fun ω ↦ A n ω - a ω) 2 poissonP) atTop (𝓝 0))
    (hBn : ∀ n, MemLp (B n) 2 poissonP) (hb : MemLp b 2 poissonP)
    (hBt : Tendsto (fun n ↦ eLpNorm (fun ω ↦ B n ω - b ω) 2 poissonP) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, A n ω * B n ω ∂poissonP) atTop (𝓝 (∫ ω, a ω * b ω ∂poissonP)) := by
  have hALp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' A hAn a ha).mpr hAt
  have hBLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' B hBn b hb).mpr hBt
  have hinner := Filter.Tendsto.inner (𝕜 := ℝ) hBLp hALp
  have heq_n : ∀ n, (⟪(hBn n).toLp (B n), (hAn n).toLp (A n)⟫_ℝ) =
      ∫ ω, A n ω * B n ω ∂poissonP := fun n ↦ by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [(hAn n).coeFn_toLp, (hBn n).coeFn_toLp] with ω h1 h2; simp [h1, h2]
  have heq_lim : (⟪hb.toLp b, ha.toLp a⟫_ℝ) = ∫ ω, a ω * b ω ∂poissonP := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with ω h1 h2; simp [h1, h2]
  simpa only [heq_n, heq_lim] using hinner

/-- **Zero mean of `wienerItoInt`** for $j \ge 1$ and symmetric $f \in L^2(\mathbb{X}^j)$. -/
theorem integral_wienerItoInt_eq_zero {j : ℕ} (hj : 1 ≤ j) {f : (Fin j → SpaceX) → ℝ}
    (hf_symm : IsSymmetricFun f) (hf : Measurable f) (hf2 : MemLp f 2 (spaceMeasure j)) :
    (∫ ω, wienerItoInt j f ω ∂poissonP) = 0 := by
  have ht := tendsto_integral_mul_of_eLpNorm_two
    (fun n ↦ memLp_wienerItoIntTM_two (n : ℝ≥0) (n : ℝ≥0) j hf
      (memLp_rectMeasureTM_of_spaceMeasure _ _ j hf2))
    (memLp_wienerItoInt_two j hf_symm hf hf2) (tendsto_eLpNorm_wienerItoIntTM j hf_symm hf hf2)
    (fun _ ↦ memLp_const (1 : ℝ)) (memLp_const (1 : ℝ)) (by simp)
  simp_rw [mul_one] at ht
  have hz : ∀ n : ℕ, (∫ ω, wienerItoIntTM (n : ℝ≥0) (n : ℝ≥0) j f ω ∂poissonP) = 0 := fun n ↦
    integral_wienerItoIntTM_eq_zero (n : ℝ≥0) (n : ℝ≥0) hj hf
      ((memLp_rectMeasureTM_of_spaceMeasure _ _ j hf2).integrable one_le_two)
  simp_rw [hz] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- **$L^2$-orthogonality of `wienerItoInt` of distinct orders** on $L^2_s(\mathbb{X}^j)$ and
$L^2_s(\mathbb{X}^k)$. -/
theorem integral_wienerItoInt_mul_ne {j k : ℕ} (hjk : j ≠ k)
    {f : (Fin j → SpaceX) → ℝ} {g : (Fin k → SpaceX) → ℝ}
    (hf_symm : IsSymmetricFun f) (hg_symm : IsSymmetricFun g)
    (hf : Measurable f) (hf2 : MemLp f 2 (spaceMeasure j))
    (hg : Measurable g) (hg2 : MemLp g 2 (spaceMeasure k)) :
    (∫ ω, wienerItoInt j f ω * wienerItoInt k g ω ∂poissonP) = 0 := by
  have ht := tendsto_integral_mul_of_eLpNorm_two
    (fun n ↦ memLp_wienerItoIntTM_two (n : ℝ≥0) (n : ℝ≥0) j hf
      (memLp_rectMeasureTM_of_spaceMeasure _ _ j hf2))
    (memLp_wienerItoInt_two j hf_symm hf hf2) (tendsto_eLpNorm_wienerItoIntTM j hf_symm hf hf2)
    (fun n ↦ memLp_wienerItoIntTM_two (n : ℝ≥0) (n : ℝ≥0) k hg
      (memLp_rectMeasureTM_of_spaceMeasure _ _ k hg2))
    (memLp_wienerItoInt_two k hg_symm hg hg2) (tendsto_eLpNorm_wienerItoIntTM k hg_symm hg hg2)
  have hz : ∀ n : ℕ, (∫ ω, wienerItoIntTM (n : ℝ≥0) (n : ℝ≥0) j f ω *
      wienerItoIntTM (n : ℝ≥0) (n : ℝ≥0) k g ω ∂poissonP) = 0 := fun n ↦
    integral_wienerItoIntTM_mul_ne (n : ℝ≥0) (n : ℝ≥0) hjk hf_symm hg_symm
      hf (memLp_rectMeasureTM_of_spaceMeasure _ _ j hf2)
      hg (memLp_rectMeasureTM_of_spaceMeasure _ _ k hg2)
  simp_rw [hz] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- Convergence of integrals over `rectMeasureTM n n j` to the full integral over `spaceMeasure j`
for integrable functions. -/
theorem tendsto_integral_rectMeasureTM (j : ℕ) {φ : (Fin j → SpaceX) → ℝ}
    (hφ_meas : Measurable φ) (hφ_int : Integrable φ (spaceMeasure j)) :
    Tendsto (fun n : ℕ ↦ ∫ x, φ x ∂rectMeasureTM (n : ℝ≥0) (n : ℝ≥0) j)
      atTop (𝓝 (∫ x, φ x ∂spaceMeasure j)) := by
  have heq : (fun n : ℕ ↦ ∫ x, φ x ∂rectMeasureTM (n : ℝ≥0) (n : ℝ≥0) j) =
      fun n : ℕ ↦ ∫ x, (rectBox (n : ℝ≥0) (n : ℝ≥0) j).indicator φ x ∂spaceMeasure j :=
    funext fun n ↦ by
      rw [rectMeasureTM_eq_restrict_rectBox, integral_indicator (measurableSet_rectBox _ _ j)]
  rw [heq]
  exact tendsto_integral_of_dominated_convergence (fun x ↦ ‖φ x‖)
    (fun n ↦ (hφ_meas.indicator (measurableSet_rectBox _ _ j)).aestronglyMeasurable) hφ_int.norm
    (fun n ↦ Filter.Eventually.of_forall fun x ↦ norm_indicator_le_norm_self _ _)
    (Filter.Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' (by
      filter_upwards [eventually_mem_rectBox x] with n hx using (Set.indicator_of_mem hx φ).symm))

/-- **$L^2$-inner-product formula for `wienerItoInt`** on $L^2_s(\mathbb{X}^j)$:
$\mathbb{E}[I_j(f)\,I_j(g)] = j! \int_{\mathbb{X}^j} f(x)\,g(x)\,dx$. -/
theorem integral_wienerItoInt_mul_eq (j : ℕ) {f g : (Fin j → SpaceX) → ℝ}
    (hf_symm : IsSymmetricFun f) (hg_symm : IsSymmetricFun g)
    (hf : Measurable f) (hf2 : MemLp f 2 (spaceMeasure j))
    (hg : Measurable g) (hg2 : MemLp g 2 (spaceMeasure j)) :
    (∫ ω, wienerItoInt j f ω * wienerItoInt j g ω ∂poissonP) =
      (j.factorial : ℝ) * ∫ x, f x * g x ∂spaceMeasure j := by
  have htL := tendsto_integral_mul_of_eLpNorm_two
    (fun n ↦ memLp_wienerItoIntTM_two (n : ℝ≥0) (n : ℝ≥0) j hf
      (memLp_rectMeasureTM_of_spaceMeasure _ _ j hf2))
    (memLp_wienerItoInt_two j hf_symm hf hf2) (tendsto_eLpNorm_wienerItoIntTM j hf_symm hf hf2)
    (fun n ↦ memLp_wienerItoIntTM_two (n : ℝ≥0) (n : ℝ≥0) j hg
      (memLp_rectMeasureTM_of_spaceMeasure _ _ j hg2))
    (memLp_wienerItoInt_two j hg_symm hg hg2) (tendsto_eLpNorm_wienerItoIntTM j hg_symm hg hg2)
  have htR := (tendsto_integral_rectMeasureTM j (hf.mul hg)
    (hf2.integrable_mul hg2)).const_mul (j.factorial : ℝ)
  have heq : (fun n : ℕ ↦ ∫ ω, wienerItoIntTM (n : ℝ≥0) (n : ℝ≥0) j f ω *
      wienerItoIntTM (n : ℝ≥0) (n : ℝ≥0) j g ω ∂poissonP) =
      fun n : ℕ ↦ (j.factorial : ℝ) * ∫ x, f x * g x ∂rectMeasureTM (n : ℝ≥0) (n : ℝ≥0) j :=
    funext fun n ↦ integral_wienerItoIntTM_mul_eq (n : ℝ≥0) (n : ℝ≥0) j hf_symm hg_symm
      hf (memLp_rectMeasureTM_of_spaceMeasure _ _ j hf2)
      hg (memLp_rectMeasureTM_of_spaceMeasure _ _ j hg2)
  exact tendsto_nhds_unique htL (heq ▸ htR)

/-- **$L^2$-isometry of `wienerItoInt`** on $L^2_s(\mathbb{X}^j)$:
$\mathbb{E}[I_j(f)^2] = j! \int_{\mathbb{X}^j} f(x)^2\,dx$. -/
theorem integral_sq_wienerItoInt (j : ℕ) {f : (Fin j → SpaceX) → ℝ}
    (hf_symm : IsSymmetricFun f) (hf : Measurable f) (hf2 : MemLp f 2 (spaceMeasure j)) :
    (∫ ω, (wienerItoInt j f ω) ^ 2 ∂poissonP) =
      (j.factorial : ℝ) * ∫ x, (f x) ^ 2 ∂spaceMeasure j := by
  simpa only [sq] using integral_wienerItoInt_mul_eq j hf_symm hf_symm hf hf2 hf hf2

end Papers.arxiv_2209_01972
