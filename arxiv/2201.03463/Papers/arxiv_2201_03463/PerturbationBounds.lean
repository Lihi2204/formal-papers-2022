module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Salez, "Universality of cutoff for
   exclusion with reservoirs", arXiv:2201.03463, https://arxiv.org/abs/2201.03463, DOI:
   https://doi.org/10.1214/22-aop1600. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_03463.Perturbation

/-!
# Upper and Lower Bounds for Negatively Dependent Perturbations

Formalizes Sections 2.2–2.3 (`\label{sec:pert}`) of Justin Salez, *Universality of cutoff for
exclusion with reservoirs* (`arXiv:2201.03463`, `draft.tex`,
lines 404–495, together with lines 106–108 and 664–665):

1. **Wasserstein/$L^1$ perturbation upper bound**: `tvDistVec_perturbedDist_le_sum_meanNoiseVec`.
2. **$L^2(\pi)$ upper bound and product-extremal sharpness**: `l2DivVec_perturbedDist_le`,
   exponential relaxations `l2DivVec_perturbedDist_le_sqrt_exp_mul` and
   `l2DivVec_perturbedDist_le_sqrt_exp_div`, total-variation corollary
   `tvDistVec_perturbedDist_le_half_sqrt`, and product-extremal equality
   `l2DivVec_perturbedDist_prod_extremal_eq`.
3. **Matching total-variation lower bound**: `coordCov_perturbedDist_extremal`,
   `div_le_tvDistVec_perturbedDist`, and active `[Nontrivial V]` witnesses.

## Main declarations

- `tvDistVec_perturbedDist_le_sum_meanNoiseVec`.
- `l2DivVec_perturbedDist_le`, `l2DivVec_perturbedDist_le_sqrt_exp_mul`,
  `l2DivVec_perturbedDist_le_sqrt_exp_div`, `tvDistVec_perturbedDist_le_half_sqrt`,
  `l2DivVec_perturbedDist_prod_extremal_eq`.
- `coordCov_perturbedDist_extremal`, `div_le_tvDistVec_perturbedDist`,
  `prodExtremalNoiseDist_spec`, `exists_nontrivial_perturbedDist_witness`.

## Source correspondence

- `draft.tex` (`arXiv:2201.03463`):
  - Section 2.2 (`lines 405–458`, `\label{bound:W1}`, `\label{bound:L2prod}`,
    `\label{lm:L2}`): `tvDistVec_perturbedDist_le_sum_meanNoiseVec`,
    `l2DivVec_perturbedDist_le`, `tvDistVec_perturbedDist_le_half_sqrt`,
    `l2DivVec_perturbedDist_prod_extremal_eq`, plus exponential bounds from `lines 106–108`,
    `664–665`.
  - Section 2.3 (`lines 460–495`, `\label{lm:L1}`): `coordCov_perturbedDist_extremal`,
    `div_le_tvDistVec_perturbedDist`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_03463

noncomputable section

open scoped BigOperators Topology
open Filter Finset ProbabilityTheory

/-! ### 4. Upper and lower perturbation bounds -/

section KernelHelpers

private lemma single_site_kernelProd_le {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1)
    (y1 z1 y2 z2 : Bool) :
    (∑ b : Bool,
        ((if z1 then (if y1 = b then (1 : ℝ) else 0) else (if b then ρ else 1 - ρ)) *
         (if z2 then (if y2 = b then 1 else 0) else (if b then ρ else 1 - ρ))) /
          (if b then ρ else 1 - ρ)) ≤
      1 + ((1 - rhoStar ρ) / rhoStar ρ) * ((if z1 then 1 else 0) * (if z2 then 1 else 0)) := by
  have hrho0 : ρ ≠ 0 := h0.ne'
  have hrho1 : 1 - ρ ≠ 0 := (sub_pos.mpr h1).ne'
  have hrs0 : 0 < rhoStar ρ := rhoStar_pos h0 h1
  rw [Fintype.sum_bool]
  cases z1 <;> cases z2
  · simp [hrho0, hrho1]
  · cases y2 <;> simp [hrho0, hrho1]
  · cases y1 <;> simp [hrho0, hrho1]
  · have hrhs : 1 + (1 - min ρ (1 - ρ)) / min ρ (1 - ρ) = (rhoStar ρ)⁻¹ := by
      rw [← rhoStar_eq]; field_simp [hrs0.ne']; ring
    cases y1 <;> cases y2 <;>
      simp only [↓reduceIte, mul_one, mul_zero, zero_div, one_div, add_zero, zero_add,
        Bool.false_eq_true, Bool.true_eq_false, rhoStar_eq] <;>
      rw [hrhs]
    · exact inv_anti₀ hrs0 (rhoStar_le_right ρ)
    · exact inv_nonneg.mpr hrs0.le
    · exact inv_nonneg.mpr hrs0.le
    · exact inv_anti₀ hrs0 (rhoStar_le_left ρ)

private lemma single_site_kernelProd_eq_of_extremal {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1)
    {y1 y2 : Bool} (hy1 : y1 = decide (ρ ≤ 1 / 2)) (hy2 : y2 = decide (ρ ≤ 1 / 2))
    (z1 z2 : Bool) :
    (∑ b : Bool,
        ((if z1 then (if y1 = b then (1 : ℝ) else 0) else (if b then ρ else 1 - ρ)) *
         (if z2 then (if y2 = b then 1 else 0) else (if b then ρ else 1 - ρ))) /
          (if b then ρ else 1 - ρ)) =
      1 + ((1 - rhoStar ρ) / rhoStar ρ) * ((if z1 then 1 else 0) * (if z2 then 1 else 0)) := by
  have hrho0 : ρ ≠ 0 := h0.ne'
  have hrho1 : 1 - ρ ≠ 0 := (sub_pos.mpr h1).ne'
  have hrs0 : 0 < rhoStar ρ := rhoStar_pos h0 h1
  rw [Fintype.sum_bool]
  cases z1 <;> cases z2
  · simp [hrho0, hrho1]
  · cases y2 <;> simp [hrho0, hrho1]
  · cases y1 <;> simp [hrho0, hrho1]
  · have hrhs : 1 + (1 - min ρ (1 - ρ)) / min ρ (1 - ρ) = (rhoStar ρ)⁻¹ := by
      rw [← rhoStar_eq]; field_simp [hrs0.ne']; ring
    rw [hy1, hy2]
    cases hb : decide (ρ ≤ 1 / 2)
    · have hrs_eq : rhoStar ρ = 1 - ρ := min_eq_right (by linarith [of_decide_eq_false hb])
      simp only [↓reduceIte, Bool.false_eq_true, mul_zero, zero_div, mul_one, one_div, zero_add,
        rhoStar_eq]
      rw [hrhs, hrs_eq]
    · have hrs_eq : rhoStar ρ = ρ := min_eq_left (by linarith [decide_eq_true_eq.mp hb])
      simp only [↓reduceIte, mul_one, one_div, Bool.true_eq_false, mul_zero, Bool.false_eq_true,
        zero_div, add_zero, rhoStar_eq]
      rw [hrhs, hrs_eq]

end KernelHelpers

section PerturbationBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_bernoulliProdDist_eq_one (ρ : ℝ) :
    ∑ xStar : V → Bool, bernoulliProdDist V ρ xStar = 1 := by
  rw [bernoulliProdDist_def]; exact sum_bernWeight_eq_one _

private lemma sum_bernoulliProdDist_coordReal (ρ : ℝ) (i : V) :
    ∑ xStar : V → Bool, bernoulliProdDist V ρ xStar * coordReal i xStar = ρ := by
  rw [← ctmcExpect_def]; exact ctmcExpect_bernoulliProdDist_coordReal ρ i

private lemma ctmcExpect_perturbedDist_swap (ρ : ℝ) (ν : (V → Bool) × (V → Bool) → ℝ)
    (f : (V → Bool) → ℝ) :
    ctmcExpect (perturbedDist ρ ν) f =
      ∑ p : (V → Bool) × (V → Bool), ν p *
        ∑ xStar : V → Bool, bernoulliProdDist V ρ xStar * f (perturbMap xStar p.1 p.2) := by
  rw [ctmcExpect_perturbedDist]
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun xStar _ ↦ by ring

/-- **Wasserstein/$L^1$ perturbation upper bound**: for any `0 ≤ ρ ≤ 1` and probability
distribution `ν` on `(V → Bool) × (V → Bool)`,
`tvDistVec (perturbedDist ρ ν) (bernoulliProdDist V ρ) ≤ ∑ i : V, meanNoiseVec ν i`. -/
theorem tvDistVec_perturbedDist_le_sum_meanNoiseVec {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    {ν : (V → Bool) × (V → Bool) → ℝ} (hν : IsProbDist ν) :
    tvDistVec (perturbedDist ρ ν) (bernoulliProdDist V ρ) ≤ ∑ i : V, meanNoiseVec ν i := by
  set π := bernoulliProdDist V ρ
  have hπ : IsProbDist π := isProbDist_bernoulliProdDist h0 h1
  have hdiff (x : V → Bool) :
      perturbedDist ρ ν x - π x =
        ∑ xStar : V → Bool, π xStar * ∑ p : (V → Bool) × (V → Bool), ν p *
          ((if perturbMap xStar p.1 p.2 = x then (1 : ℝ) else 0) -
            (if xStar = x then 1 else 0)) := by
    have hpi : π x = ∑ xStar : V → Bool, π xStar *
        ∑ p : (V → Bool) × (V → Bool), if xStar = x then ν p else 0 := by
      have hinner (xStar : V → Bool) :
          (∑ p : (V → Bool) × (V → Bool), if xStar = x then ν p else 0) =
            if xStar = x then 1 else 0 := by
        by_cases hx : xStar = x <;> simp [hx, hν.sum_eq_one]
      simp_rw [hinner]
      have hite (xStar : V → Bool) :
          π xStar * (if xStar = x then (1 : ℝ) else 0) = if xStar = x then π x else 0 := by
        by_cases hx : xStar = x <;> simp [hx]
      simp_rw [hite]; simp
    rw [perturbedDist_def, hpi, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun xStar _ ↦ ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> ring)
  have habs_pt (x : V → Bool) :
      |perturbedDist ρ ν x - π x| ≤
        ∑ xStar : V → Bool, π xStar * ∑ p : (V → Bool) × (V → Bool), ν p *
          |(if perturbMap xStar p.1 p.2 = x then (1 : ℝ) else 0) -
            (if xStar = x then 1 else 0)| := by
    rw [hdiff x]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun xStar _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (hπ.nonneg xStar)]
    refine mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_))
      (hπ.nonneg xStar)
    rw [abs_mul, abs_of_nonneg (hν.nonneg p)]
  have hsum_x : ∑ x : V → Bool, |perturbedDist ρ ν x - π x| ≤ 2 * ∑ i : V, meanNoiseVec ν i := by
    refine (Finset.sum_le_sum fun x _ ↦ habs_pt x).trans ?_
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have houter :
        ∑ xStar : V → Bool, ∑ x : V → Bool, ∑ p : (V → Bool) × (V → Bool),
            π xStar * (ν p * |(if perturbMap xStar p.1 p.2 = x then (1 : ℝ) else 0) -
              (if xStar = x then 1 else 0)|) ≤
          ∑ xStar : V → Bool, π xStar * (2 * ∑ i : V, meanNoiseVec ν i) := by
      refine Finset.sum_le_sum fun xStar _ ↦ ?_; rw [Finset.sum_comm]
      have hterm (p : (V → Bool) × (V → Bool)) :
          ∑ x : V → Bool, π xStar * (ν p * |(if perturbMap xStar p.1 p.2 = x then (1 : ℝ) else 0) -
              (if xStar = x then 1 else 0)|) ≤
            π xStar * (ν p * (2 * ∑ i : V, if p.2 i then (1 : ℝ) else 0)) := by
        simp_rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (hν.nonneg p))
          (hπ.nonneg xStar)
        by_cases heq : perturbMap xStar p.1 p.2 = xStar
        · rw [heq]; simp only [sub_self, abs_zero, Finset.sum_const_zero]; positivity
        · have hdiff_i : ∃ i : V, p.2 i = true := by
            by_contra hnone; push Not at hnone; apply heq; ext i
            simp [perturbMap_apply, Bool.eq_false_iff.mpr (hnone i)]
          obtain ⟨i₀, hi₀⟩ := hdiff_i
          have h1_le : (1 : ℝ) ≤ ∑ i : V, if p.2 i then (1 : ℝ) else 0 := by
            simpa [hi₀] using Finset.single_le_sum (f := fun i : V ↦ if p.2 i then (1 : ℝ) else 0)
              (fun i _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ i₀)
          have hbound_x :
              ∑ x : V → Bool, |(if perturbMap xStar p.1 p.2 = x then (1 : ℝ) else 0) -
                (if xStar = x then 1 else 0)| ≤ 2 := by
            refine (Finset.sum_le_sum fun x _ ↦ (abs_sub _ _).trans_eq (by
              rw [abs_of_nonneg (by split_ifs <;> norm_num),
                abs_of_nonneg (by split_ifs <;> norm_num)])).trans ?_
            rw [Finset.sum_add_distrib]; simp; norm_num
          linarith
      refine (Finset.sum_le_sum fun p _ ↦ hterm p).trans_eq ?_
      simp_rw [← Finset.mul_sum]; congr 1
      rw [Finset.mul_sum]
      have hswap :
          ∑ p : (V → Bool) × (V → Bool), ν p * (2 * ∑ i : V, if p.2 i then (1 : ℝ) else 0) =
            ∑ i : V, 2 * ∑ p : (V → Bool) × (V → Bool), if p.2 i then ν p else 0 := by
        simp_rw [mul_left_comm (ν _) 2, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ by
          cases p.2 i <;> simp
      simp_rw [meanNoiseVec_def]; exact hswap
    refine houter.trans_eq ?_; rw [← Finset.sum_mul, hπ.sum_eq_one, one_mul, Finset.mul_sum]
  rw [tvDistVec_apply]; linarith

private def kernelProd (ρ : ℝ) (p : (V → Bool) × (V → Bool)) (x : V → Bool) : ℝ :=
  ∏ i : V, if p.2 i then (if p.1 i = x i then 1 else 0) else (if x i then ρ else 1 - ρ)

private lemma sum_kernelProd_mul_div_eq_prod (ρ : ℝ) (p q : (V → Bool) × (V → Bool)) :
    ∑ x : V → Bool, (kernelProd ρ p x * kernelProd ρ q x) / bernoulliProdDist V ρ x =
      ∏ i : V, ∑ b : Bool,
        ((if p.2 i then (if p.1 i = b then (1 : ℝ) else 0) else (if b then ρ else 1 - ρ)) *
         (if q.2 i then (if q.1 i = b then 1 else 0) else (if b then ρ else 1 - ρ))) /
          (if b then ρ else 1 - ρ) := by
  have hterm (x : V → Bool) :
      (kernelProd ρ p x * kernelProd ρ q x) / bernoulliProdDist V ρ x =
        ∏ i : V,
          ((if p.2 i then (if p.1 i = x i then (1 : ℝ) else 0) else (if x i then ρ else 1 - ρ)) *
           (if q.2 i then (if q.1 i = x i then 1 else 0) else (if x i then ρ else 1 - ρ))) /
            (if x i then ρ else 1 - ρ) := by
    rw [kernelProd, kernelProd, bernoulliProdDist_apply, ← Finset.prod_mul_distrib,
      ← Finset.prod_div_distrib]
  simp_rw [hterm]
  exact (Fintype.prod_sum fun (i : V) (b : Bool) ↦
    ((if p.2 i then (if p.1 i = b then (1 : ℝ) else 0) else (if b then ρ else 1 - ρ)) *
     (if q.2 i then (if q.1 i = b then 1 else 0) else (if b then ρ else 1 - ρ))) /
      (if b then ρ else 1 - ρ)).symm

private lemma sum_prod_one_add_kernel_eq (c : ℝ) (ν : (V → Bool) × (V → Bool) → ℝ) :
    ∑ p : (V → Bool) × (V → Bool), ∑ q : (V → Bool) × (V → Bool),
        ν p * ν q * ∏ i : V, (1 + c * (coordReal i p.2 * coordReal i q.2)) =
      ∑ S : Finset V,
        c ^ S.card * ctmcExpect (zMarginal ν) (fun z ↦ ∏ i ∈ S, coordReal i z) ^ 2 := by
  have hexpand (p q : (V → Bool) × (V → Bool)) :
      ∏ i : V, (1 + c * (coordReal i p.2 * coordReal i q.2)) =
        ∑ S : Finset V,
          c ^ S.card * (∏ i ∈ S, coordReal i p.2) * (∏ i ∈ S, coordReal i q.2) := by
    rw [Finset.prod_one_add, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_mul_distrib, mul_assoc]
  simp_rw [hexpand, Finset.mul_sum]
  have hreord :
      ∑ p : (V → Bool) × (V → Bool), ∑ q : (V → Bool) × (V → Bool), ∑ S : Finset V,
          ν p * ν q * (c ^ S.card * (∏ i ∈ S, coordReal i p.2) * (∏ i ∈ S, coordReal i q.2)) =
        ∑ S : Finset V, ∑ p : (V → Bool) × (V → Bool), ∑ q : (V → Bool) × (V → Bool),
          ν p * ν q * (c ^ S.card * (∏ i ∈ S, coordReal i p.2) * (∏ i ∈ S, coordReal i q.2)) := by
    calc
      ∑ p : (V → Bool) × (V → Bool), ∑ q : (V → Bool) × (V → Bool), ∑ S : Finset V,
          ν p * ν q * (c ^ S.card * (∏ i ∈ S, coordReal i p.2) * (∏ i ∈ S, coordReal i q.2))
          = ∑ p : (V → Bool) × (V → Bool), ∑ S : Finset V, ∑ q : (V → Bool) × (V → Bool),
              ν p * ν q * (c ^ S.card * (∏ i ∈ S, coordReal i p.2) * (∏ i ∈ S, coordReal i q.2)) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ S : Finset V, ∑ p : (V → Bool) × (V → Bool), ∑ q : (V → Bool) × (V → Bool),
            ν p * ν q * (c ^ S.card * (∏ i ∈ S, coordReal i p.2) * (∏ i ∈ S, coordReal i q.2)) :=
          Finset.sum_comm
  rw [hreord]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hz : ∑ p : (V → Bool) × (V → Bool), ν p * ∏ i ∈ S, coordReal i p.2 =
      ctmcExpect (zMarginal ν) (fun z ↦ ∏ i ∈ S, coordReal i z) := by
    rw [ctmcExpect_def, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [zMarginal_apply, Finset.sum_mul]
  have hfactor :
      ∑ p : (V → Bool) × (V → Bool), ∑ q : (V → Bool) × (V → Bool),
          ν p * ν q * (c ^ S.card * (∏ i ∈ S, coordReal i p.2) * (∏ i ∈ S, coordReal i q.2)) =
        c ^ S.card *
          ((∑ p : (V → Bool) × (V → Bool), ν p * ∏ i ∈ S, coordReal i p.2) *
           (∑ q : (V → Bool) × (V → Bool), ν q * ∏ i ∈ S, coordReal i q.2)) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hfactor, hz, sq]

private lemma sum_sq_div_bernoulliProdDist_eq_sum_kernel (ρ : ℝ)
    (ν : (V → Bool) × (V → Bool) → ℝ) :
    ∑ x : V → Bool, perturbedDist ρ ν x ^ 2 / bernoulliProdDist V ρ x =
      ∑ p : (V → Bool) × (V → Bool), ∑ q : (V → Bool) × (V → Bool), ν p * ν q *
        ∑ x : V → Bool, (kernelProd ρ p x * kernelProd ρ q x) / bernoulliProdDist V ρ x := by
  have hmu (x : V → Bool) :
      perturbedDist ρ ν x = ∑ p : (V → Bool) × (V → Bool), ν p * kernelProd ρ p x :=
    perturbedDist_eq_sum_prod ρ ν x
  have hsq (x : V → Bool) :
      perturbedDist ρ ν x ^ 2 / bernoulliProdDist V ρ x =
        ∑ p : (V → Bool) × (V → Bool), ∑ q : (V → Bool) × (V → Bool),
          ν p * ν q * ((kernelProd ρ p x * kernelProd ρ q x) / bernoulliProdDist V ρ x) := by
    rw [hmu x, sq, Finset.sum_mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  simp_rw [hsq]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ ↦ (Finset.mul_sum ..).symm

/-- **Upper bound on the $L^2(\pi)$-divergence of negatively dependent perturbations**:
if `0 < ρ < 1`, `ν` is a probability distribution, and `zMarginal ν` is negatively dependent
(`IsNegDep`), then
$$d_{2,\pi}(\mu, \pi) \le \sqrt{\prod_{i \in V}\left(1 + \frac{1 - \rho_\star}{\rho_\star}
\mathfrak{z}_i^2\right) - 1}.$$ -/
theorem l2DivVec_perturbedDist_le {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1)
    {ν : (V → Bool) × (V → Bool) → ℝ} (hν : IsProbDist ν) (hND : IsNegDep (zMarginal ν)) :
    l2DivVec (perturbedDist ρ ν) (bernoulliProdDist V ρ) ≤
      √((∏ i : V, (1 + (1 - rhoStar ρ) / rhoStar ρ * meanNoiseVec ν i ^ 2)) - 1) := by
  set c := (1 - rhoStar ρ) / rhoStar ρ
  have hc0 : 0 ≤ c := one_sub_rhoStar_div_rhoStar_nonneg h0 h1
  have hμ := isProbDist_perturbedDist h0.le h1.le hν
  have hπ := isProbDist_bernoulliProdDist (V := V) h0.le h1.le
  have hπ_pos := bernoulliProdDist_pos (V := V) h0 h1
  have hz_prob := isProbDist_zMarginal hν
  have hsum_sq :
      ∑ x : V → Bool, perturbedDist ρ ν x ^ 2 / bernoulliProdDist V ρ x ≤
        ∏ i : V, (1 + c * meanNoiseVec ν i ^ 2) := by
    rw [sum_sq_div_bernoulliProdDist_eq_sum_kernel]
    have hstep1 :
        ∑ p : (V → Bool) × (V → Bool), ∑ q : (V → Bool) × (V → Bool), ν p * ν q *
            ∑ x : V → Bool, (kernelProd ρ p x * kernelProd ρ q x) / bernoulliProdDist V ρ x ≤
          ∑ p : (V → Bool) × (V → Bool), ∑ q : (V → Bool) × (V → Bool),
            ν p * ν q * ∏ i : V, (1 + c * (coordReal i p.2 * coordReal i q.2)) := by
      refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hν.nonneg p) (hν.nonneg q))
      rw [sum_kernelProd_mul_div_eq_prod]
      refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ ?_
      · refine Finset.sum_nonneg fun b _ ↦ div_nonneg (mul_nonneg ?_ ?_) ?_
        · split_ifs <;> linarith
        · split_ifs <;> linarith
        · cases b <;> simp <;> linarith
      · dsimp only [c]; simp only [coordReal_apply]
        exact single_site_kernelProd_le h0 h1 (p.1 i) (p.2 i) (q.1 i) (q.2 i)
    refine hstep1.trans ?_
    rw [sum_prod_one_add_kernel_eq]
    have hstep2 :
        ∑ S : Finset V,
            c ^ S.card * ctmcExpect (zMarginal ν) (fun z ↦ ∏ i ∈ S, coordReal i z) ^ 2 ≤
          ∑ S : Finset V, c ^ S.card * (∏ i ∈ S, meanNoiseVec ν i) ^ 2 := by
      refine Finset.sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_left ?_ (pow_nonneg hc0 _)
      have hnn : 0 ≤ ctmcExpect (zMarginal ν) (fun z ↦ ∏ i ∈ S, coordReal i z) :=
        ctmcExpect_nonneg hz_prob.nonneg fun z ↦
          Finset.prod_nonneg fun i _ ↦ coordReal_nonneg i z
      have hle : ctmcExpect (zMarginal ν) (fun z ↦ ∏ i ∈ S, coordReal i z) ≤
          ∏ i ∈ S, meanNoiseVec ν i := by
        refine (hND.prod_le S).trans_eq (Finset.prod_congr rfl fun i _ ↦ ?_)
        rw [← meanBoolVec_def, ← meanNoiseVec_eq_meanBoolVec_zMarginal]
      exact pow_le_pow_left₀ hnn hle 2
    refine hstep2.trans_eq ?_
    rw [Finset.prod_one_add, Finset.powerset_univ]
    exact Finset.sum_congr rfl fun S _ ↦ by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow]
  rw [← Real.sqrt_sq (l2DivVec_nonneg (perturbedDist ρ ν) (bernoulliProdDist V ρ)),
    l2DivVec_sq_eq_sum_sq_div_sub_one hμ hπ hπ_pos]
  exact Real.sqrt_le_sqrt (sub_le_sub_right hsum_sq 1)

/-- Exponential relaxation of `l2DivVec_perturbedDist_le` with `(1 - ρ_*) / ρ_*` prefactor. -/
theorem l2DivVec_perturbedDist_le_sqrt_exp_mul {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1)
    {ν : (V → Bool) × (V → Bool) → ℝ} (hν : IsProbDist ν) (hND : IsNegDep (zMarginal ν)) :
    l2DivVec (perturbedDist ρ ν) (bernoulliProdDist V ρ) ≤
      √(Real.exp ((1 - rhoStar ρ) / rhoStar ρ * (meanNoiseVec ν ⬝ᵥ meanNoiseVec ν)) - 1) := by
  refine (l2DivVec_perturbedDist_le h0 h1 hν hND).trans (Real.sqrt_le_sqrt (sub_le_sub_right ?_ 1))
  set c := (1 - rhoStar ρ) / rhoStar ρ
  have hc0 : 0 ≤ c := one_sub_rhoStar_div_rhoStar_nonneg h0 h1
  have hprod :
      ∏ i : V, (1 + c * meanNoiseVec ν i ^ 2) ≤ ∏ i : V, Real.exp (c * meanNoiseVec ν i ^ 2) :=
    Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦ by
      rw [add_comm]; exact Real.add_one_le_exp (c * meanNoiseVec ν i ^ 2)
  refine hprod.trans_eq ?_
  rw [← Real.exp_sum, ← Finset.mul_sum]; congr 2; simp [dotProduct, sq]

/-- Simplified exponential relaxation of `l2DivVec_perturbedDist_le` with `1 / ρ_*` prefactor. -/
theorem l2DivVec_perturbedDist_le_sqrt_exp_div {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1)
    {ν : (V → Bool) × (V → Bool) → ℝ} (hν : IsProbDist ν) (hND : IsNegDep (zMarginal ν)) :
    l2DivVec (perturbedDist ρ ν) (bernoulliProdDist V ρ) ≤
      √(Real.exp ((meanNoiseVec ν ⬝ᵥ meanNoiseVec ν) / rhoStar ρ) - 1) := by
  refine (l2DivVec_perturbedDist_le_sqrt_exp_mul h0 h1 hν hND).trans
    (Real.sqrt_le_sqrt (sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1))
  have hdot : 0 ≤ meanNoiseVec ν ⬝ᵥ meanNoiseVec ν :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (meanNoiseVec ν i)
  calc (1 - rhoStar ρ) / rhoStar ρ * (meanNoiseVec ν ⬝ᵥ meanNoiseVec ν)
      ≤ (1 / rhoStar ρ) * (meanNoiseVec ν ⬝ᵥ meanNoiseVec ν) :=
        mul_le_mul_of_nonneg_right (one_sub_rhoStar_div_rhoStar_le h0 h1) hdot
    _ = (meanNoiseVec ν ⬝ᵥ meanNoiseVec ν) / rhoStar ρ := by ring

/-- **Total-variation corollary of the $L^2$ perturbation bound**:
$$d_{\mathrm{TV}}(\mu, \pi) \le \frac{1}{2}\sqrt{\prod_{i \in V}\left(1 +
\frac{1 - \rho_\star}{\rho_\star}\mathfrak{z}_i^2\right) - 1}.$$ -/
theorem tvDistVec_perturbedDist_le_half_sqrt {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1)
    {ν : (V → Bool) × (V → Bool) → ℝ} (hν : IsProbDist ν) (hND : IsNegDep (zMarginal ν)) :
    tvDistVec (perturbedDist ρ ν) (bernoulliProdDist V ρ) ≤
      (1 / 2 : ℝ) *
        √((∏ i : V, (1 + (1 - rhoStar ρ) / rhoStar ρ * meanNoiseVec ν i ^ 2)) - 1) :=
  (tvDistVec_le_half_l2DivVec (isProbDist_perturbedDist h0.le h1.le hν)
    (isProbDist_bernoulliProdDist h0.le h1.le) (bernoulliProdDist_pos h0 h1)).trans
    (mul_le_mul_of_nonneg_left (l2DivVec_perturbedDist_le h0 h1 hν hND) (by norm_num))

/-- **Sharpness in the product-extremal case**: when `0 < ρ < 1`, `zMarginal ν = bernWeight zMean`
and `ν` is supported on `p.1 = extremalState V ρ`, equality holds in `l2DivVec_perturbedDist_le`.
-/
theorem l2DivVec_perturbedDist_prod_extremal_eq {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1)
    {ν : (V → Bool) × (V → Bool) → ℝ} (hν : IsProbDist ν) {zMean : V → ℝ}
    (hz : zMarginal ν = bernWeight zMean) (hext : ∀ p, p.1 ≠ extremalState V ρ → ν p = 0) :
    l2DivVec (perturbedDist ρ ν) (bernoulliProdDist V ρ) =
      √((∏ i : V, (1 + (1 - rhoStar ρ) / rhoStar ρ * meanNoiseVec ν i ^ 2)) - 1) := by
  set c := (1 - rhoStar ρ) / rhoStar ρ
  have hμ := isProbDist_perturbedDist h0.le h1.le hν
  have hπ := isProbDist_bernoulliProdDist (V := V) h0.le h1.le
  have hπ_pos := bernoulliProdDist_pos (V := V) h0 h1
  have hmean (i : V) : meanNoiseVec ν i = zMean i := by
    rw [meanNoiseVec_eq_meanBoolVec_zMarginal, meanBoolVec_def, hz, ctmcExpect_bernWeight_coordReal]
  have hsum_sq :
      ∑ x : V → Bool, perturbedDist ρ ν x ^ 2 / bernoulliProdDist V ρ x =
        ∏ i : V, (1 + c * meanNoiseVec ν i ^ 2) := by
    rw [sum_sq_div_bernoulliProdDist_eq_sum_kernel]
    have hstep1 :
        ∑ p : (V → Bool) × (V → Bool), ∑ q : (V → Bool) × (V → Bool), ν p * ν q *
            ∑ x : V → Bool, (kernelProd ρ p x * kernelProd ρ q x) / bernoulliProdDist V ρ x =
          ∑ p : (V → Bool) × (V → Bool), ∑ q : (V → Bool) × (V → Bool),
            ν p * ν q * ∏ i : V, (1 + c * (coordReal i p.2 * coordReal i q.2)) := by
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases hp : p.1 = extremalState V ρ
      · by_cases hq : q.1 = extremalState V ρ
        · rw [sum_kernelProd_mul_div_eq_prod]; congr 1
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          dsimp only [c]; simp only [coordReal_apply]
          exact single_site_kernelProd_eq_of_extremal h0 h1
            (by rw [hp, extremalState_apply]) (by rw [hq, extremalState_apply]) (p.2 i) (q.2 i)
        · simp [hext q hq]
      · simp [hext p hp]
    rw [hstep1, sum_prod_one_add_kernel_eq, hz]
    have hprod_eq :
        ∑ S : Finset V,
            c ^ S.card * ctmcExpect (bernWeight zMean) (fun z ↦ ∏ i ∈ S, coordReal i z) ^ 2 =
          ∑ S : Finset V, c ^ S.card * (∏ i ∈ S, meanNoiseVec ν i) ^ 2 := by
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [ctmcExpect_bernWeight_prod_coordReal]; congr 2
      exact Finset.prod_congr rfl fun i _ ↦ (hmean i).symm
    rw [hprod_eq, Finset.prod_one_add, Finset.powerset_univ]
    exact Finset.sum_congr rfl fun S _ ↦ by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow]
  rw [← Real.sqrt_sq (l2DivVec_nonneg (perturbedDist ρ ν) (bernoulliProdDist V ρ)),
    l2DivVec_sq_eq_sum_sq_div_sub_one hμ hπ hπ_pos, hsum_sq]

private lemma ctmcExpect_perturbedDist_coordReal_extremal (ρ : ℝ)
    {ν : (V → Bool) × (V → Bool) → ℝ} (hν : IsProbDist ν)
    (hext : ∀ p, p.1 ≠ extremalState V ρ → ν p = 0) (i : V) :
    ctmcExpect (perturbedDist ρ ν) (coordReal i) =
      ρ + (coordReal i (extremalState V ρ) - ρ) * meanNoiseVec ν i := by
  rw [ctmcExpect_perturbedDist_swap]
  have hterm (p : (V → Bool) × (V → Bool)) :
      ν p * ∑ xStar : V → Bool, bernoulliProdDist V ρ xStar *
          coordReal i (perturbMap xStar p.1 p.2) =
        ν p * (ρ + (coordReal i (extremalState V ρ) - ρ) * coordReal i p.2) := by
    by_cases hp : p.1 = extremalState V ρ
    · congr 1
      have hcoord (xStar : V → Bool) :
          bernoulliProdDist V ρ xStar * coordReal i (perturbMap xStar p.1 p.2) =
            (1 - coordReal i p.2) * (bernoulliProdDist V ρ xStar * coordReal i xStar) +
              (coordReal i p.2 * coordReal i (extremalState V ρ)) *
                bernoulliProdDist V ρ xStar := by
        rw [coordReal_perturbMap, hp]; ring
      simp_rw [hcoord, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_bernoulliProdDist_coordReal, sum_bernoulliProdDist_eq_one]
      ring
    · rw [hext p hp, zero_mul, zero_mul]
  have hterm2 (p : (V → Bool) × (V → Bool)) :
      ν p * (ρ + (coordReal i (extremalState V ρ) - ρ) * coordReal i p.2) =
        ρ * ν p + (coordReal i (extremalState V ρ) - ρ) * (ν p * coordReal i p.2) := by ring
  simp_rw [hterm, hterm2, Finset.sum_add_distrib, ← Finset.mul_sum, hν.sum_eq_one, mul_one,
    meanNoiseVec_def]
  congr 2; exact Finset.sum_congr rfl fun p _ ↦ by cases h : p.2 i <;> simp [h]

/-- Exact off-diagonal covariance transfer when the replacement values are fixed to
`extremalState V ρ`: `Cov_μ(X_i, X_j) = (1 - rhoStar ρ) ^ 2 * Cov_Z(Z_i, Z_j)` for `i ≠ j`. -/
theorem coordCov_perturbedDist_extremal (ρ : ℝ) {ν : (V → Bool) × (V → Bool) → ℝ}
    (hν : IsProbDist ν) (hext : ∀ p, p.1 ≠ extremalState V ρ → ν p = 0)
    {i j : V} (hij : i ≠ j) :
    coordCov (perturbedDist ρ ν) i j = (1 - rhoStar ρ) ^ 2 * coordCov (zMarginal ν) i j := by
  let δ : ℝ := coordReal i (extremalState V ρ) - ρ
  have hδj : coordReal j (extremalState V ρ) - ρ = δ := by
    simp [δ, extremalState_apply, coordReal_apply]
  have hδ_sq : δ ^ 2 = (1 - rhoStar ρ) ^ 2 := sq_coordReal_extremalState_sub V ρ i
  have hpi_ij :
      ∑ xStar : V → Bool, bernoulliProdDist V ρ xStar * (coordReal i xStar * coordReal j xStar) =
        ρ * ρ := by
    have hcov0 := coordCov_bernoulliProdDist_eq_zero (V := V) ρ hij
    rw [coordCov_def, ctmcExpect_bernoulliProdDist_coordReal,
      ctmcExpect_bernoulliProdDist_coordReal, ctmcExpect_def] at hcov0
    linarith
  have hprod_expect :
      ctmcExpect (perturbedDist ρ ν) (fun x ↦ coordReal i x * coordReal j x) =
        ρ ^ 2 + ρ * δ * (meanNoiseVec ν i + meanNoiseVec ν j) +
          δ ^ 2 * ctmcExpect (zMarginal ν) (fun z ↦ coordReal i z * coordReal j z) := by
    rw [ctmcExpect_perturbedDist_swap]
    have hterm (p : (V → Bool) × (V → Bool)) :
        ν p * ∑ xStar : V → Bool, bernoulliProdDist V ρ xStar *
            (coordReal i (perturbMap xStar p.1 p.2) *
              coordReal j (perturbMap xStar p.1 p.2)) =
          ν p * (ρ ^ 2 + ρ * δ * (coordReal i p.2 + coordReal j p.2) +
            δ ^ 2 * (coordReal i p.2 * coordReal j p.2)) := by
      by_cases hp : p.1 = extremalState V ρ
      · congr 1
        have hi_y : coordReal i (extremalState V ρ) = ρ + δ := by simp [δ]
        have hj_y : coordReal j (extremalState V ρ) = ρ + δ := by linarith
        have hexp (xStar : V → Bool) :
            bernoulliProdDist V ρ xStar *
                (coordReal i (perturbMap xStar p.1 p.2) *
                  coordReal j (perturbMap xStar p.1 p.2)) =
              ((1 - coordReal i p.2) * (1 - coordReal j p.2)) *
                  (bernoulliProdDist V ρ xStar * (coordReal i xStar * coordReal j xStar)) +
                ((1 - coordReal i p.2) * coordReal j p.2 * (ρ + δ)) *
                  (bernoulliProdDist V ρ xStar * coordReal i xStar) +
                (coordReal i p.2 * (1 - coordReal j p.2) * (ρ + δ)) *
                  (bernoulliProdDist V ρ xStar * coordReal j xStar) +
                (coordReal i p.2 * coordReal j p.2 * (ρ + δ) ^ 2) *
                  bernoulliProdDist V ρ xStar := by
          rw [coordReal_perturbMap, coordReal_perturbMap, hp, hi_y, hj_y]; ring
        simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hpi_ij,
          sum_bernoulliProdDist_coordReal, sum_bernoulliProdDist_eq_one]
        ring
      · rw [hext p hp, zero_mul, zero_mul]
    have hterm2 (p : (V → Bool) × (V → Bool)) :
        ν p * (ρ ^ 2 + ρ * δ * (coordReal i p.2 + coordReal j p.2) +
            δ ^ 2 * (coordReal i p.2 * coordReal j p.2)) =
          ρ ^ 2 * ν p + (ρ * δ) * (ν p * (coordReal i p.2 + coordReal j p.2)) +
            δ ^ 2 * (ν p * (coordReal i p.2 * coordReal j p.2)) := by ring
    simp_rw [hterm, hterm2, Finset.sum_add_distrib, ← Finset.mul_sum, hν.sum_eq_one, mul_one]
    have hz_sum (k : V) :
        ∑ p : (V → Bool) × (V → Bool), ν p * coordReal k p.2 = meanNoiseVec ν k := by
      rw [meanNoiseVec_def]
      exact Finset.sum_congr rfl fun p _ ↦ by cases h : p.2 k <;> simp [h]
    have hz_add :
        ∑ p : (V → Bool) × (V → Bool), ν p * (coordReal i p.2 + coordReal j p.2) =
          meanNoiseVec ν i + meanNoiseVec ν j := by
      simp_rw [mul_add, Finset.sum_add_distrib, hz_sum]
    have hz_prod :
        ∑ p : (V → Bool) × (V → Bool), ν p * (coordReal i p.2 * coordReal j p.2) =
          ctmcExpect (zMarginal ν) (fun z ↦ coordReal i z * coordReal j z) := by
      rw [ctmcExpect_def, Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ ↦ by rw [zMarginal_apply, Finset.sum_mul]
    rw [hz_add, hz_prod]
  rw [coordCov_def, hprod_expect, ctmcExpect_perturbedDist_coordReal_extremal ρ hν hext i,
    ctmcExpect_perturbedDist_coordReal_extremal ρ hν hext j, hδj, coordCov_def,
    ← meanBoolVec_def, ← meanBoolVec_def, ← meanNoiseVec_eq_meanBoolVec_zMarginal,
    ← meanNoiseVec_eq_meanBoolVec_zMarginal, ← hδ_sq]
  ring

private lemma ctmcExpect_linear_sub {η : (V → Bool) → ℝ} (hη : IsProbDist η)
    (w : V → ℝ) (c : ℝ) :
    ctmcExpect η (fun x ↦ ∑ i : V, w i * (coordReal i x - c)) =
      ∑ i : V, w i * (ctmcExpect η (coordReal i) - c) := by
  rw [ctmcExpect_def]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpt (x : V → Bool) :
      η x * (w i * (coordReal i x - c)) = w i * (η x * coordReal i x) - (w i * c) * η x := by
    ring
  simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hη.sum_eq_one, ctmcExpect_def]
  ring

private lemma ctmcVar_linear_coordReal {η : (V → Bool) → ℝ} (hη : IsProbDist η)
    (w : V → ℝ) (c : ℝ) :
    ctmcVar η (fun x ↦ ∑ i : V, w i * (coordReal i x - c)) =
      ∑ i : V, ∑ j : V, w i * w j * coordCov η i j := by
  let m : V → ℝ := fun i ↦ ctmcExpect η (coordReal i)
  rw [ctmcVar_def, ctmcExpect_linear_sub hη]
  have hdiff (x : V → Bool) :
      ((∑ i : V, w i * (coordReal i x - c)) - ∑ i : V, w i * (m i - c)) ^ 2 =
        ∑ i : V, ∑ j : V, w i * w j * ((coordReal i x - m i) * (coordReal j x - m j)) := by
    have hsub : (∑ i : V, w i * (coordReal i x - c)) - ∑ i : V, w i * (m i - c) =
        ∑ i : V, w i * (coordReal i x - m i) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsub, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  change ∑ x : V → Bool, η x * ((∑ i : V, w i * (coordReal i x - c)) -
      ∑ i : V, w i * (m i - c)) ^ 2 = _
  simp_rw [hdiff, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (fun x ↦ η x * (w i * w j * ((coordReal i x - m i) * (coordReal j x - m j)))) =
      fun x ↦ w i * w j * (η x * ((coordReal i x - m i) * (coordReal j x - m j)))
    from funext fun _ ↦ by ring, ← Finset.mul_sum]
  congr 1
  have hterm (x : V → Bool) :
      η x * ((coordReal i x - m i) * (coordReal j x - m j)) =
        η x * (coordReal i x * coordReal j x) - m j * (η x * coordReal i x) -
          m i * (η x * coordReal j x) + (m i * m j) * η x := by ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hη.sum_eq_one, ← ctmcExpect_def]
  rw [coordCov_def]
  change ctmcExpect η _ - m j * m i - m i * m j + m i * m j * 1 = ctmcExpect η _ - m i * m j
  ring

omit [DecidableEq V] in
private lemma coordCov_self_le_quarter (η : (V → Bool) → ℝ) (i : V) :
    coordCov η i i ≤ 1 / 4 := by
  classical
  rw [coordCov_def]
  have hsq : (fun x : V → Bool ↦ coordReal i x * coordReal i x) = coordReal i := by
    ext x; rw [← sq, coordReal_sq]
  rw [hsq]
  nlinarith [sq_nonneg (ctmcExpect η (coordReal i) - 1 / 2)]

/-- **Matching total-variation lower bound**: for `0 ≤ ρ ≤ 1`, if `ν` is a probability
distribution whose `Z`-marginal is negatively correlated (`IsNegCorr`) and whose replacement vector
is supported on `extremalState V ρ`, then
$$\frac{\|\mathfrak{z}\|^2}{4 + \|\mathfrak{z}\|^2} \le d_{\mathrm{TV}}(\mu, \pi).$$ -/
theorem div_le_tvDistVec_perturbedDist {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    {ν : (V → Bool) × (V → Bool) → ℝ} (hν : IsProbDist ν) (hNC : IsNegCorr (zMarginal ν))
    (hext : ∀ p, p.1 ≠ extremalState V ρ → ν p = 0) :
    (meanNoiseVec ν ⬝ᵥ meanNoiseVec ν) / (4 + meanNoiseVec ν ⬝ᵥ meanNoiseVec ν) ≤
      tvDistVec (perturbedDist ρ ν) (bernoulliProdDist V ρ) := by
  set z : V → ℝ := meanNoiseVec ν
  set μ := perturbedDist ρ ν
  set π := bernoulliProdDist V ρ
  set D : ℝ := z ⬝ᵥ z
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (z i)
  by_cases hDz : D = 0
  · rw [hDz, zero_div]; exact tvDistVec_nonneg μ π
  · have hD_pos : 0 < D := lt_of_le_of_ne hD0 (Ne.symm hDz)
    have hμ : IsProbDist μ := isProbDist_perturbedDist h0 h1 hν
    have hπ : IsProbDist π := isProbDist_bernoulliProdDist h0 h1
    let f : (V → Bool) → ℝ := fun x ↦ ∑ i : V, z i * (coordReal i x - ρ)
    have hf_pi : ctmcExpect π f = 0 := by
      rw [ctmcExpect_linear_sub hπ]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [ctmcExpect_bernoulliProdDist_coordReal, sub_self, mul_zero]
    have hf_mu_sq : (1 / 4 : ℝ) * D ^ 2 ≤ (ctmcExpect μ f - ctmcExpect π f) ^ 2 := by
      rw [hf_pi, sub_zero, ctmcExpect_linear_sub hμ]
      rcases isEmpty_or_nonempty V with _ | hNE
      · exact absurd (by simp [D]) hDz
      · obtain ⟨i₀⟩ := hNE
        set δ : ℝ := coordReal i₀ (extremalState V ρ) - ρ
        have hexp_eq :
            ∑ i : V, z i * (ctmcExpect μ (coordReal i) - ρ) = δ * D := by
          have hterm (i : V) : z i * (ctmcExpect μ (coordReal i) - ρ) = δ * (z i * z i) := by
            rw [ctmcExpect_perturbedDist_coordReal_extremal ρ hν hext i]
            have hconst : coordReal i (extremalState V ρ) - ρ = δ := by
              simp [δ, coordReal_apply, extremalState_apply]
            rw [hconst]; ring
          simp_rw [hterm, ← Finset.mul_sum]; rfl
        rw [hexp_eq, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (quarter_le_sq_coordReal_extremalState_sub V ρ i₀) (sq_nonneg D)
    have hvar_pi : ctmcVar π f ≤ (1 / 4 : ℝ) * D := by
      rw [ctmcVar_linear_coordReal hπ z ρ]
      have hdiag : ∑ i : V, ∑ j : V, z i * z j * coordCov π i j =
          ∑ i : V, z i * z i * coordCov π i i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ z i * z j * coordCov π i j)
          (Finset.mem_univ i)]
        have hoff : ∑ j ∈ Finset.univ.erase i, z i * z j * coordCov π i j = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            rw [coordCov_bernoulliProdDist_eq_zero ρ (Finset.ne_of_mem_erase hj).symm, mul_zero]
        rw [hoff, add_zero]
      rw [hdiag]
      exact (Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (coordCov_self_le_quarter π i) (mul_self_nonneg (z i))).trans_eq
        (by rw [← Finset.sum_mul, mul_comm]; rfl)
    have hvar_mu : ctmcVar μ f ≤ (1 / 4 : ℝ) * D := by
      rw [ctmcVar_linear_coordReal hμ z ρ]
      have hz_nn (i : V) : 0 ≤ z i := meanNoiseVec_nonneg hν.nonneg i
      have hsplit (i : V) : ∑ j : V, z i * z j * coordCov μ i j ≤ z i * z i * (1 / 4 : ℝ) := by
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ z i * z j * coordCov μ i j)
          (Finset.mem_univ i)]
        have hdiag :=
          mul_le_mul_of_nonneg_left (coordCov_self_le_quarter μ i) (mul_self_nonneg (z i))
        have hoff : ∑ j ∈ Finset.univ.erase i, z i * z j * coordCov μ i j ≤ 0 :=
          Finset.sum_nonpos fun j hj ↦ by
            have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
            rw [coordCov_perturbedDist_extremal ρ hν hext hne]
            exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hz_nn i) (hz_nn j))
              (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hNC hne))
        linarith
      exact (Finset.sum_le_sum fun i _ ↦ hsplit i).trans_eq
        (by rw [← Finset.sum_mul, mul_comm]; rfl)
    set A : ℝ := (ctmcExpect μ f - ctmcExpect π f) ^ 2
    set B : ℝ := 2 * ctmcVar μ f + 2 * ctmcVar π f
    have hA_pos : 0 < A := lt_of_lt_of_le (by positivity) hf_mu_sq
    have hAB_pos : 0 < A + B := add_pos_of_pos_of_nonneg hA_pos
      (add_nonneg (mul_nonneg zero_le_two (ctmcVar_nonneg hμ.nonneg f))
        (mul_nonneg zero_le_two (ctmcVar_nonneg hπ.nonneg f)))
    have htv_lb := div_le_tvDistVec_of_pos hμ hπ (f := f) (by linarith)
    have hB_le : B ≤ D := by linarith
    have hcross : D * (A + B) ≤ A * (4 + D) := by
      have hDB : D * B ≤ D * D := mul_le_mul_of_nonneg_left hB_le hD0
      have hD4A : D * D ≤ 4 * A := calc D * D = 4 * ((1 / 4 : ℝ) * D ^ 2) := by ring
        _ ≤ 4 * A := by linarith
      nlinarith
    exact ((div_le_div_iff₀ (by linarith) hAB_pos).mpr hcross).trans
      (by simpa [A, B, add_assoc] using htv_lb)

end PerturbationBounds

section ActivePerturbationWitnesses

/-- Product-extremal noise distribution supported on `p.1 = extremalState V ρ` with independent
coordinate flip probabilities `zMean : V → ℝ`. -/
def prodExtremalNoiseDist (V : Type*) [Fintype V] (ρ : ℝ) (zMean : V → ℝ)
    (p : (V → Bool) × (V → Bool)) : ℝ := by
  classical exact if p.1 = extremalState V ρ then bernWeight zMean p.2 else 0

/-- Definitional expansion of `ProbabilityTheory.prodExtremalNoiseDist`. -/
theorem prodExtremalNoiseDist_def (V : Type*) [Fintype V] (ρ : ℝ) (zMean : V → ℝ)
    (p : (V → Bool) × (V → Bool)) :
    prodExtremalNoiseDist V ρ zMean p =
      if p.1 = extremalState V ρ then bernWeight zMean p.2 else 0 := by
  unfold prodExtremalNoiseDist; convert rfl

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- When `∀ i, 0 ≤ zMean i ∧ zMean i ≤ 1`, `prodExtremalNoiseDist V ρ zMean` is a probability
distribution whose `Z`-marginal equals `bernWeight zMean`, satisfying all hypotheses of
`l2DivVec_perturbedDist_le`, `l2DivVec_perturbedDist_prod_extremal_eq`, and
`div_le_tvDistVec_perturbedDist`. -/
theorem prodExtremalNoiseDist_spec (ρ : ℝ) {zMean : V → ℝ}
    (hz : ∀ i, 0 ≤ zMean i ∧ zMean i ≤ 1) :
    IsProbDist (prodExtremalNoiseDist V ρ zMean) ∧
      zMarginal (prodExtremalNoiseDist V ρ zMean) = bernWeight zMean ∧
      IsNegDep (zMarginal (prodExtremalNoiseDist V ρ zMean)) ∧
      IsNegCorr (zMarginal (prodExtremalNoiseDist V ρ zMean)) ∧
      (∀ p, p.1 ≠ extremalState V ρ → prodExtremalNoiseDist V ρ zMean p = 0) ∧
      meanNoiseVec (prodExtremalNoiseDist V ρ zMean) = zMean := by
  let ν := prodExtremalNoiseDist V ρ zMean
  have hprob : IsProbDist ν := by
    refine isProbDist_iff.mpr ⟨fun p ↦ ?_, ?_⟩
    · dsimp only [ν]; rw [prodExtremalNoiseDist_def]
      split_ifs <;> [exact bernWeight_nonneg hz p.2; exact le_rfl]
    · rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hinner (z : V → Bool) : ∑ y : V → Bool, ν (y, z) = bernWeight zMean z := by
        simp [ν, prodExtremalNoiseDist_def]
      simp_rw [hinner, sum_bernWeight_eq_one]
  have hmarg : zMarginal ν = bernWeight zMean := by
    ext z; simp [zMarginal_apply, ν, prodExtremalNoiseDist_def]
  have hND : IsNegDep (zMarginal ν) := hmarg ▸ isNegDep_bernWeight zMean
  have hmean : meanNoiseVec ν = zMean := by
    ext i; rw [meanNoiseVec_eq_meanBoolVec_zMarginal, meanBoolVec_def, hmarg,
      ctmcExpect_bernWeight_coordReal]
  exact ⟨hprob, hmarg, hND, hND.isNegCorr, fun p hp ↦ by simp [prodExtremalNoiseDist_def, hp],
    hmean⟩

/-- Active `[Nontrivial V]` witness satisfying all hypotheses of both `l2DivVec_perturbedDist_le`
and `div_le_tvDistVec_perturbedDist` with genuinely negative correlation and strictly positive
total-variation discrepancy. -/
theorem exists_nontrivial_perturbedDist_witness [Nontrivial V] (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    ∃ ν : (V → Bool) × (V → Bool) → ℝ,
      IsProbDist ν ∧ IsNegDep (zMarginal ν) ∧ IsNegCorr (zMarginal ν) ∧
      (∀ p, p.1 ≠ extremalState V ρ → ν p = 0) ∧
      (∃ i j : V, i ≠ j ∧ coordCov (zMarginal ν) i j < 0) ∧
      0 < meanNoiseVec ν ⬝ᵥ meanNoiseVec ν ∧
      0 < tvDistVec (perturbedDist ρ ν) (bernoulliProdDist V ρ) := by
  obtain ⟨η, hη_prob, hη_ND, hη_NC, i₀, i₁, hne, hcov⟩ :=
    exists_isProbDist_isNegDep_and_isNegCorr (V := V)
  let ν : (V → Bool) × (V → Bool) → ℝ := fun p ↦ if p.1 = extremalState V ρ then η p.2 else 0
  have hν_prob : IsProbDist ν := by
    refine isProbDist_iff.mpr ⟨fun p ↦ ?_, ?_⟩
    · dsimp only [ν]; split_ifs <;> [exact hη_prob.nonneg p.2; exact le_rfl]
    · rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hinner (z : V → Bool) : ∑ y : V → Bool, ν (y, z) = η z := by simp [ν]
      simp_rw [hinner]; exact hη_prob.sum_eq_one
  have hmarg : zMarginal ν = η := by ext z; simp [zMarginal_apply, ν]
  have hND : IsNegDep (zMarginal ν) := hmarg ▸ hη_ND
  have hNC : IsNegCorr (zMarginal ν) := hmarg ▸ hη_NC
  have hext : ∀ p, p.1 ≠ extremalState V ρ → ν p = 0 := fun p hp ↦ by simp [ν, hp]
  have hcov_z : coordCov (zMarginal ν) i₀ i₁ < 0 := hmarg ▸ hcov
  have hmean_pos : 0 < meanNoiseVec ν i₀ := by
    rw [meanNoiseVec_eq_meanBoolVec_zMarginal, meanBoolVec_def, hmarg]
    by_contra! hle
    have hzero : ctmcExpect η (coordReal i₀) = 0 :=
      le_antisymm hle (ctmcExpect_nonneg hη_prob.nonneg fun x ↦ coordReal_nonneg i₀ x)
    have hprod_le : ctmcExpect η (fun x ↦ coordReal i₀ x * coordReal i₁ x) ≤ 0 := by
      have := hη_ND.prod_le ({i₀, i₁} : Finset V)
      have hpair : (fun x : V → Bool ↦ ∏ k ∈ ({i₀, i₁} : Finset V), coordReal k x) =
          fun x ↦ coordReal i₀ x * coordReal i₁ x := by ext x; rw [Finset.prod_pair hne]
      rw [hpair, Finset.prod_pair hne, hzero, zero_mul] at this; exact this
    have hprod_zero : ctmcExpect η (fun x ↦ coordReal i₀ x * coordReal i₁ x) = 0 :=
      le_antisymm hprod_le
        (ctmcExpect_nonneg hη_prob.nonneg fun x ↦
          mul_nonneg (coordReal_nonneg i₀ x) (coordReal_nonneg i₁ x))
    rw [coordCov_def, hprod_zero, hzero, zero_mul, sub_self] at hcov
    exact lt_irrefl 0 hcov
  have hdot_pos : 0 < meanNoiseVec ν ⬝ᵥ meanNoiseVec ν :=
    lt_of_lt_of_le (mul_pos hmean_pos hmean_pos)
      (Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (meanNoiseVec ν i)) (Finset.mem_univ i₀))
  have htv_pos : 0 < tvDistVec (perturbedDist ρ ν) (bernoulliProdDist V ρ) :=
    (div_pos hdot_pos (by linarith)).trans_le
      (div_le_tvDistVec_perturbedDist h0 h1 hν_prob hNC hext)
  exact ⟨ν, hν_prob, hND, hNC, hext, ⟨i₀, i₁, hne, hcov_z⟩, hdot_pos, htv_pos⟩

end ActivePerturbationWitnesses


end

end Papers.arxiv_2201_03463
