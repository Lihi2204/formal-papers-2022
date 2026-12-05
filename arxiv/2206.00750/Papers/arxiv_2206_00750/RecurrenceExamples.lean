module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Angelo, "A hidden signal in
   Hofstadter's $H$ sequence", arXiv:2206.00750 (v1), https://arxiv.org/abs/2206.00750. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Algebra.LinearRecurrence.Basic
public import Papers.arxiv_2206_00750.Defs
public import Papers.arxiv_2206_00750.GaloisRecurrence

import PaperLib.Algebra.LinearRecurrence.BinetOperator
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.SplittingField.IsSplittingField
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.FieldTheory.GaloisGroups.Orbits

/-!
# Non-Pisot Linear Recurrence Signal Examples (Section 8)

Formalization of Examples 8.3–8.4 (`arXiv:2206.00750v1`, lines 1089–1126) of Rodrigo Angelo,
*"A hidden signal in Hofstadter's $H$ sequence"*:

- `Papers.arxiv_2206_00750.sexticCyclotomicPoly` and
  `Papers.arxiv_2206_00750.example_sextic_cyclotomic_recurrence`: Example 8.3, characterizing the
  signal ring of $a_{n+6} = 3a_{n+5}+6a_{n+4}-4a_{n+3}-5a_{n+2}+a_{n+1}+a_n$ with initial terms
  $(0, 0, 0, 0, 0, 1)$ as $\mathbb{Z}[(1 + \sqrt{13})/2]$.
- `Papers.arxiv_2206_00750.quarticBiquadraticPoly` and
  `Papers.arxiv_2206_00750.example_quartic_biquadratic_recurrence`: Example 8.4, characterizing
  the signal ring of $a_{n+4} = 10 a_{n+2} - a_n$ with initial terms $(1, 2, 3, 4)$ as
  $\mathbb{Z}[\sqrt{6}]$.

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter Finset Polynomial Topology

namespace Papers.arxiv_2206_00750

private lemma monicRecurrence_order' (P : ℤ[X]) : (monicRecurrence P).order = P.natDegree := rfl

private lemma int_eq_zero_of_abs_cast_lt_half' {z : ℤ} (hz : |(z : ℝ)| < 1 / 2) : z = 0 := by
  rw [abs_lt] at hz
  have : (-1 : ℤ) < z ∧ z < 1 :=
    ⟨by exact_mod_cast (by linarith : (-1 : ℝ) < z), by exact_mod_cast (by linarith : (z : ℝ) < 1)⟩
  omega

private lemma sum_fin_split' (P : ℤ[X]) (hd : 1 ≤ P.natDegree) (f : ℕ → ℤ) :
    (∑ m : Fin P.natDegree, (-P.coeff m) * f m) = (-P.coeff 0) * f 0 +
      ∑ j : Fin (P.natDegree - 1), (-P.coeff ((j : ℕ) + 1)) * f ((j : ℕ) + 1) := by
  rw [Fintype.sum_equiv (finCongr (show P.natDegree = (P.natDegree - 1) + 1 by omega))
    (fun m : Fin P.natDegree ↦ (-P.coeff m) * f m)
    (fun m : Fin ((P.natDegree - 1) + 1) ↦ (-P.coeff m) * f m) (fun _ ↦ rfl), Fin.sum_univ_succ]
  simp

private lemma coeff0_mul_sub_rec' {P : ℤ[X]} (hP0 : P.coeff 0 = 1 ∨ P.coeff 0 = -1) (c0 s : ℤ) :
    P.coeff 0 * (s - ((-P.coeff 0) * c0 + s)) = c0 := by
  have hu0 : P.coeff 0 * P.coeff 0 = 1 := by rcases hP0 with h1 | h1 <;> rw [h1] <;> norm_num
  linear_combination c0 * hu0

private lemma map_int_eq_map_rat' (P : ℤ[X]) (K : Type*) [Field K] [Algebra ℚ K] :
    P.map (algebraMap ℤ K) = (P.map (algebraMap ℤ ℚ)).map (algebraMap ℚ K) := by
  rw [Polynomial.map_map, IsScalarTower.algebraMap_eq ℤ ℚ K]

private lemma mem_rootSet_of_isRoot' {K : Type*} [Field K] [Algebra ℚ K] {P : ℤ[X]}
    (hP_monic : P.Monic) {x : K} (hx : (P.map (algebraMap ℤ K)).IsRoot x) :
    x ∈ (P.map (algebraMap ℤ ℚ)).rootSet K := mem_rootSet.mpr ⟨(hP_monic.map _).ne_zero, by
  rwa [IsRoot.def, map_int_eq_map_rat', eval_map, ← aeval_def] at hx⟩

private lemma isPretransitive_rootSet_splittingField' {K : Type*} [Field K] [Algebra ℚ K]
    {P : ℤ[X]} (hP_monic : P.Monic) (hP_irr : Irreducible (P.map (algebraMap ℤ ℚ)))
    [hSplit : IsSplittingField ℚ K (P.map (algebraMap ℤ ℚ))] :
    MulAction.IsPretransitive (K ≃ₐ[ℚ] K) ((P.map (algebraMap ℤ ℚ)).rootSet K) := by
  let pQ := P.map (algebraMap ℤ ℚ); have : Fact (pQ.map (algebraMap ℚ K)).Splits := ⟨hSplit.splits⟩
  have : Normal ℚ K := Normal.of_isSplittingField pQ
  have hdeg : 0 < pQ.natDegree := by
    rw [hP_monic.natDegree_map]; exact Nat.pos_of_ne_zero fun hd0 ↦ by
      simp [eq_one_of_monic_natDegree_zero hP_monic hd0] at hP_irr
  exact (TauCeti.isPretransitive_algEquiv_rootSet_iff_gal (p := pQ) K).mpr
    ((TauCeti.isPretransitive_iff_irreducible (p := pQ) K hP_irr.separable hdeg).mpr hP_irr)

private lemma tendsto_distToInt_iff_int_comb_of_rat_comb {P : ℤ[X]} (hd : 1 ≤ P.natDegree)
    (hP0 : P.coeff 0 = 1 ∨ P.coeff 0 = -1) {a b : ℕ → ℤ}
    (ha : SatisfiesMonicRecurrence P a) (hb : SatisfiesMonicRecurrence P b) {η β : ℝ}
    (hrat : Tendsto (fun n ↦ Real.distInt (β * (a n : ℝ))) atTop (𝓝 0) →
      ∃ q₀ q₁ : ℚ, β = (q₀ : ℝ) + (q₁ : ℝ) * η)
    (hdiff : Tendsto (fun n ↦ (b n : ℝ) - η * (a n : ℝ)) atTop (𝓝 0))
    {n₀ n₁ : ℕ} (hdet : a n₀ * b n₁ - a n₁ * b n₀ = 1 ∨ a n₀ * b n₁ - a n₁ * b n₀ = -1) :
    Tendsto (fun n ↦ Real.distInt (β * (a n : ℝ))) atTop (𝓝 0) ↔
      ∃ u v : ℤ, β = (u : ℝ) + (v : ℝ) * η := by
  refine ⟨fun hβ ↦ ?_, fun ⟨u, v, h⟩ ↦ ?_⟩
  · obtain ⟨q₀, q₁, hβ_rat⟩ := hrat hβ
    let D : ℕ := q₀.den * q₁.den; have hD_pos : 0 < D := Nat.mul_pos q₀.pos q₁.pos
    let u₀ : ℤ := q₀.num * (q₁.den : ℤ); let u₁ : ℤ := q₁.num * (q₀.den : ℤ)
    let w : ℕ → ℤ := fun n ↦ u₀ * a n + u₁ * b n
    have hq_div : ∀ (q : ℚ) (c : ℕ), 0 < c →
        (q : ℝ) = ((q.num * (c : ℤ) : ℤ) : ℝ) / ((q.den * c : ℕ) : ℝ) := fun q c hc ↦ by
      nth_rw 1 [← Rat.num_div_den q]; push_cast
      field_simp [Nat.cast_ne_zero.mpr q.pos.ne', Nat.cast_ne_zero.mpr hc.ne']
    have hlim : Tendsto (fun n ↦ Real.distInt ((w n : ℝ) / (D : ℝ))) atTop (𝓝 0) := by
      simp_rw [show ∀ n : ℕ, (w n : ℝ) / (D : ℝ) =
          β * (a n : ℝ) + (q₁ : ℝ) * ((b n : ℝ) - η * (a n : ℝ)) from fun n ↦ by
        dsimp [w, D, u₀, u₁]; rw [hβ_rat, hq_div q₀ q₁.den q₁.pos, hq_div q₁ q₀.den q₀.pos,
          mul_comm q₁.den q₀.den]; push_cast; field_simp [Nat.cast_ne_zero.mpr hD_pos.ne']; ring]
      exact squeeze_zero (fun _ ↦ Real.distInt_nonneg _) (fun n ↦
        (Real.distInt_add_le _ _).trans (add_le_add_right (by
          simpa [sub_zero, abs_mul, Real.norm_eq_abs] using
            Real.distInt_le_abs_sub_int ((q₁ : ℝ) * ((b n : ℝ) - η * (a n : ℝ))) 0) _))
        (by simpa using hβ.add ((hdiff.norm).const_mul |(q₁ : ℝ)|))
    have hD_posR : (0 : ℝ) < D := Nat.cast_pos.mpr hD_pos
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (1 / (2 * (D : ℝ))) (by positivity)
    have hev : ∀ n ≥ N, (D : ℤ) ∣ w n := fun n hn ↦ by
      have h1 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.distInt_nonneg _), Real.distInt_def] at h1
      refine ⟨round ((w n : ℝ) / (D : ℝ)), sub_eq_zero.mp (int_eq_zero_of_abs_cast_lt_half' ?_)⟩
      rw [show ((w n - (D : ℤ) * round ((w n : ℝ) / (D : ℝ)) : ℤ) : ℝ) =
          (D : ℝ) * ((w n : ℝ) / (D : ℝ) - (round ((w n : ℝ) / (D : ℝ)) : ℝ)) by
        push_cast; field_simp [hD_posR.ne'], abs_mul, abs_of_pos hD_posR, ← lt_div_iff₀' hD_posR]
      convert h1 using 1; ring
    have hdvd : ∀ n : ℕ, (D : ℤ) ∣ w n := fun n ↦ by
      induction hn_k : N - n using Nat.strong_induction_on generalizing n with
      | ind k ih =>
        by_cases hn : N ≤ n; · exact hev n hn
        have hm : ∀ m, n < m → (D : ℤ) ∣ w m := fun m hm ↦
          if hle : N ≤ m then hev m hle else ih (N - m) (by omega) m rfl
        rw [show w n = P.coeff 0 * ((∑ j : Fin (P.natDegree - 1),
            (-P.coeff ((j : ℕ) + 1)) * w (n + ((j : ℕ) + 1))) - w (n + P.natDegree)) by
          have hrec : w (n + P.natDegree) = ∑ i : Fin P.natDegree, (-P.coeff i) * w (n + i) := by
            have ha' : a (n + P.natDegree) = ∑ i : Fin P.natDegree, (-P.coeff i) * a (n + i) :=
              ha n
            have hb' : b (n + P.natDegree) = ∑ i : Fin P.natDegree, (-P.coeff i) * b (n + i) :=
              hb n
            dsimp [w]; rw [ha', hb', mul_sum, mul_sum, ← sum_add_distrib]
            exact sum_congr rfl fun _ _ ↦ by ring
          rw [sum_fin_split' P hd (fun t ↦ w (n + t))] at hrec
          rw [hrec]; exact (coeff0_mul_sub_rec' hP0 (w (n + 0)) _).symm]
        exact dvd_mul_of_dvd_right (dvd_sub (dvd_sum fun j _ ↦
          dvd_mul_of_dvd_right (hm _ (by omega)) _) (hm _ (by omega))) _
    have hden : ∀ (q : ℚ) (c : ℕ) (s : ℤ), 0 < c → (D : ℤ) ∣ s →
        s = (a n₀ * b n₁ - a n₁ * b n₀) * (q.num * (c : ℤ)) →
        (D : ℤ) = (q.den * c : ℕ) → q.den = 1 := fun q c s hc hs hrel hDeq ↦
      q.reduced.symm.eq_one_of_dvd (Int.natCast_dvd.mp (Int.dvd_of_mul_dvd_mul_right
        (Int.natCast_ne_zero.mpr hc.ne') (by
          rw [hDeq, Int.natCast_mul, hrel] at hs; rcases hdet with h1 | h1 <;> rw [h1] at hs
          · simpa only [one_mul] using hs
          · exact dvd_neg.mp (by simpa only [neg_one_mul] using hs))))
    have hdvd_comb : ∀ x y : ℤ, (D : ℤ) ∣ x * w n₀ - y * w n₁ := fun x y ↦
      dvd_sub (dvd_mul_of_dvd_right (hdvd n₀) _) (dvd_mul_of_dvd_right (hdvd n₁) _)
    exact ⟨q₀.num, q₁.num, by
      rw [hβ_rat, ← Rat.num_div_den q₀, ← Rat.num_div_den q₁,
        hden q₀ q₁.den (b n₁ * w n₀ - b n₀ * w n₁) q₁.pos (hdvd_comb _ _) (by dsimp [w, u₀]; ring)
          rfl, hden q₁ q₀.den (a n₀ * w n₁ - a n₁ * w n₀) q₀.pos
          ((hdvd_comb (a n₁) (a n₀)).neg_right.trans (by rw [neg_sub])) (by dsimp [w, u₁]; ring)
          (by dsimp [D]; ring)]; simp⟩
  · have hu : Tendsto (fun n ↦ Real.distInt ((u : ℝ) * (a n : ℝ))) atTop (𝓝 0) := by
      simp_rw [← Int.cast_mul, Real.distInt_intCast]; exact tendsto_const_nhds
    have hv : Tendsto (fun n ↦ Real.distInt ((v : ℝ) * η * (a n : ℝ))) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ Real.distInt_nonneg _) (fun n ↦
        (Real.distInt_le_abs_sub_int ((v : ℝ) * η * (a n : ℝ)) (v * b n)).trans_eq (by
          rw [show (v : ℝ) * η * (a n : ℝ) - ((v * b n : ℤ) : ℝ) =
              (v : ℝ) * (η * (a n : ℝ) - (b n : ℝ)) by push_cast; ring,
            abs_mul, abs_sub_comm]))
        (by simpa [Real.norm_eq_abs] using hdiff.norm.const_mul |(v : ℝ)|)
    rw [h]; refine squeeze_zero (fun _ ↦ Real.distInt_nonneg _) (fun n ↦
        (add_mul (u : ℝ) ((v : ℝ) * η) (a n : ℝ)) ▸ Real.distInt_add_le _ _)
      (by simpa using hu.add hv)

private lemma aeval_int_eq_eval_complex (P : ℤ[X]) (z : ℂ) :
    aeval z (P.map (algebraMap ℤ ℚ)) = eval z (P.map (algebraMap ℤ ℂ)) := by
  rw [aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq ℤ ℚ ℂ, ← eval_map]

private lemma isSplittingField_and_roots_of_splitsC {P : ℤ[X]} (hP_monic : P.Monic)
    {d : ℕ} {rC : Fin d → ℂ} (hsplitsC : P.map (algebraMap ℤ ℂ) = ∏ j : Fin d, (X - C (rC j))) :
    IsSplittingField ℚ (IntermediateField.adjoin ℚ ((P.map (algebraMap ℤ ℚ)).rootSet ℂ))
      (P.map (algebraMap ℤ ℚ)) ∧ ∀ j : Fin d, rC j ∈ (P.map (algebraMap ℤ ℚ)).rootSet ℂ :=
  ⟨IntermediateField.adjoin_rootSet_isSplittingField (by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℤ ℚ ℂ, hsplitsC]
    exact (splits_prod_iff fun _ _ ↦ X_sub_C_ne_zero _).mpr fun _ _ ↦ Splits.X_sub_C _),
   fun j ↦ mem_rootSet.mpr ⟨(hP_monic.map _).ne_zero, by
    rw [aeval_int_eq_eval_complex, hsplitsC, eval_prod]; exact prod_eq_zero (mem_univ j) (by simp)⟩⟩

private lemma splittingField_adjoin_eq_of_roots_mem {P : ℤ[X]} (hP_monic : P.Monic)
    {d : ℕ} {r : Fin d → ℂ} (hsplits : P.map (algebraMap ℤ ℂ) = ∏ j : Fin d, (X - C (r j)))
    (i₀ : Fin d) (hmem : ∀ j : Fin d, r j ∈ IntermediateField.adjoin ℚ ({r i₀} : Set ℂ)) :
    IntermediateField.adjoin ℚ ((P.map (algebraMap ℤ ℚ)).rootSet ℂ) =
      IntermediateField.adjoin ℚ ({r i₀} : Set ℂ) :=
  le_antisymm (IntermediateField.adjoin_le_iff.mpr fun z hz ↦ by
    have hz' := aeval_int_eq_eval_complex P z ▸ (mem_rootSet.mp hz).2
    rw [hsplits, eval_prod, prod_eq_zero_iff] at hz'; obtain ⟨j, _, hj⟩ := hz'
    simp only [eval_sub, eval_X, eval_C] at hj; exact sub_eq_zero.mp hj ▸ hmem j)
    (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
      (IntermediateField.subset_adjoin _ _
        ((isSplittingField_and_roots_of_splitsC hP_monic hsplits).2 i₀))))

private lemma adjoinRoot_coords_and_linIndep {P : ℤ[X]} (hP_monic : P.Monic)
    (hP_irr : Irreducible (P.map (algebraMap ℤ ℚ))) {d : ℕ} (hdeg : P.natDegree = d)
    {r₀ : ℂ} (hr₀ : eval r₀ (P.map (algebraMap ℤ ℂ)) = 0) :
    (∀ x : IntermediateField.adjoin ℚ ({r₀} : Set ℂ),
      ∃ c : Fin d → ℚ, (x : ℂ) = ∑ i : Fin d, (c i : ℂ) * r₀ ^ (i : ℕ)) ∧
    LinearIndependent ℚ (fun i : Fin d ↦ r₀ ^ (i : ℕ)) := by
  have hroot_mem : IsIntegral ℚ r₀ := ⟨P.map (algebraMap ℤ ℚ), hP_monic.map _,
    by rw [← aeval_def]; exact (aeval_int_eq_eval_complex P r₀).trans hr₀⟩
  let pb := IntermediateField.adjoin.powerBasis hroot_mem
  have hpb_dim : pb.dim = d := by
    rw [IntermediateField.adjoin.powerBasis_dim,
      (minpoly.eq_of_irreducible_of_monic hP_irr ((aeval_int_eq_eval_complex P r₀).trans hr₀)
        (hP_monic.map _)).symm, hP_monic.natDegree_map, hdeg]
  have hgen : ∀ i : Fin pb.dim, (pb.basis i : ℂ) = r₀ ^ (i : ℕ) := fun i ↦ by
    rw [pb.basis_eq_pow]; simp [pb]
  refine ⟨fun x ↦ ⟨fun i ↦ pb.basis.repr x (i.cast hpb_dim.symm), ?_⟩, ?_⟩
  · have h1 := congrArg (algebraMap (IntermediateField.adjoin ℚ ({r₀} : Set ℂ)) ℂ)
      (pb.basis.sum_repr x); rw [map_sum] at h1
    change ∑ i : Fin pb.dim, (algebraMap _ ℂ) ((pb.basis.repr x) i • pb.basis i) = (x : ℂ) at h1
    rw [← h1, ← (finCongr hpb_dim.symm).sum_comp]; refine sum_congr rfl fun i _ ↦ ?_
    simp only [finCongr_apply, Algebra.smul_def, map_mul]
    change ((pb.basis.repr x) (i.cast hpb_dim.symm) : ℂ) * (pb.basis (i.cast hpb_dim.symm) : ℂ) = _
    rw [hgen]; simp
  · convert (pb.basis.linearIndependent.comp (fun i : Fin d ↦ i.cast hpb_dim.symm)
      (fun _ _ h ↦ Fin.ext (congrArg Fin.val h : _))).map'
      ((IntermediateField.adjoin ℚ ({r₀} : Set ℂ)).val : _ →ₗ[ℚ] ℂ)
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective) using 1
    ext i; exact (hgen (i.cast hpb_dim.symm)).symm

private lemma poly_natDegree_and_monic {R : Type*} [Semiring R] [Nontrivial R] (P : R[X]) (d : ℕ)
    (hhi : ∀ k, d < k → P.coeff k = 0) (hc : P.coeff d = 1) : P.natDegree = d ∧ P.Monic :=
  have hnd : P.natDegree = d := le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr hhi)
    (le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero))
  ⟨hnd, by rw [Monic, leadingCoeff, hnd, hc]⟩

private lemma cubic_deg_monic (a b c : ℝ) : (X ^ 3 - C a * X ^ 2 - C b * X + C c).natDegree = 3 ∧
    (X ^ 3 - C a * X ^ 2 - C b * X + C c).Monic := poly_natDegree_and_monic _ 3 (fun k hk ↦ by
      simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      split_ifs <;> simp_all; omega) (by simp [coeff_X_pow])

private lemma exists_root_Ioo_of_mul_neg {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b)
    (hneg : f a * f b < 0) : ∃ x ∈ Set.Ioo a b, f x = 0 := by
  have hne : f a ≠ 0 ∧ f b ≠ 0 := ⟨left_ne_zero_of_mul hneg.ne, right_ne_zero_of_mul hneg.ne⟩
  obtain ⟨x, hx, hfx⟩ : ∃ x ∈ Set.Icc a b, f x = 0 := by
    rcases lt_or_gt_of_ne hne.1 with ha | ha
    · exact intermediate_value_Icc hab hf.continuousOn ⟨ha.le, (pos_of_mul_neg_right hneg ha.le).le⟩
    · exact intermediate_value_Icc' hab hf.continuousOn ⟨by nlinarith, ha.le⟩
  exact ⟨x, ⟨lt_of_le_of_ne hx.1 fun h ↦ hne.1 (h ▸ hfx),
    lt_of_le_of_ne hx.2 fun h ↦ hne.2 (h ▸ hfx)⟩, hfx⟩

private noncomputable def vecInit {P : ℤ[X]} {d : ℕ} (hdeg : P.natDegree = d) (v : Fin d → ℤ) :
    Fin (monicRecurrence P).order → ℤ := fun i ↦ v ⟨i.1, by simpa [hdeg] using i.2⟩

private lemma mkSol_vecInit {P : ℤ[X]} {d : ℕ} (hdeg : P.natDegree = d) (v : Fin d → ℤ)
    (m : ℕ) (hm : m < d) : (monicRecurrence P).mkSol (vecInit hdeg v) m = v ⟨m, hm⟩ :=
  (monicRecurrence P).mkSol_eq_init _ ⟨m, by rw [monicRecurrence_order', hdeg]; exact hm⟩

private lemma monic_int_irreducible_of_no_factors {P : ℤ[X]} (hP_monic : P.Monic)
    (hdeg : 1 ≤ P.natDegree) (hno_root : ∀ c : ℤ, P.eval c ≠ 0)
    (hno_fac : ∀ f g : ℤ[X], f.Monic → g.Monic → 2 ≤ f.natDegree →
      f.natDegree ≤ g.natDegree → P ≠ f * g) : Irreducible (P.map (algebraMap ℤ ℚ)) := by
  refine (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hP_monic.isPrimitive).mp
    ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega, fun f g hfg ↦ ?_⟩
  wlog hf_pos : 0 ≤ f.leadingCoeff generalizing f g
  · rcases this (-f) (-g) (by rw [neg_mul_neg, hfg]) (by rw [leadingCoeff_neg]; linarith) with
      h1 | h2 <;> [exact Or.inl (by simpa using h1); exact Or.inr (by simpa using h2)]
  have ⟨hf_mon, hg_mon⟩ : f.Monic ∧ g.Monic := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp
      (by rw [← leadingCoeff_mul, ← hfg]; exact hP_monic.leadingCoeff) with ⟨h1, h2⟩ | ⟨h1, _⟩ <;>
      [exact ⟨h1, h2⟩; linarith]
  have hdeg_sum : f.natDegree + g.natDegree = P.natDegree := by
    rw [← natDegree_mul hf_mon.ne_zero hg_mon.ne_zero, ← hfg]
  have hno_deg1 : ∀ h q : ℤ[X], h.Monic → h.natDegree = 1 → P = h * q → False :=
    fun h q hm hd hp ↦ by
      have hh_eq := eq_X_add_C_of_natDegree_le_one (by omega : h.natDegree ≤ 1)
      rw [show h.coeff 1 = 1 from hd ▸ hm.coeff_natDegree, C_1, one_mul] at hh_eq
      have heval := congrArg (Polynomial.eval (-h.coeff 0)) hp; rw [hh_eq] at heval
      simp only [eval_mul, eval_add, eval_X, eval_C] at heval
      exact hno_root _ (by simpa using heval)
  let u1 : IsUnit (1 : ℤ[X]) := isUnit_one
  by_cases hf0 : f.natDegree = 0; · exact Or.inl (eq_one_of_monic_natDegree_zero hf_mon hf0 ▸ u1)
  by_cases hg0 : g.natDegree = 0; · exact Or.inr (eq_one_of_monic_natDegree_zero hg_mon hg0 ▸ u1)
  exfalso; by_cases hf1 : f.natDegree = 1; · exact hno_deg1 f g hf_mon hf1 hfg
  by_cases hg1 : g.natDegree = 1; · exact hno_deg1 g f hg_mon hg1 (mul_comm f g ▸ hfg)
  by_cases hle : f.natDegree ≤ g.natDegree
  · exact hno_fac f g hf_mon hg_mon (by omega) hle hfg
  · exact hno_fac g f hg_mon hf_mon (by omega) (by omega) (mul_comm f g ▸ hfg)

private lemma cubic_eq_prod_three_roots {R : Type*} [CommRing R] [IsDomain R] {Q : R[X]}
    (hQ_mon : Q.Monic) (hQ3 : Q.natDegree = 3) {r₁ r₂ r₃ : R} (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃)
    (h23 : r₂ ≠ r₃) (hr₁ : Q.IsRoot r₁) (hr₂ : Q.IsRoot r₂) (hr₃ : Q.IsRoot r₃) :
    Q = (X - C r₁) * (X - C r₂) * (X - C r₃) := by
  obtain ⟨q₁, hq₁⟩ := dvd_iff_isRoot.mpr hr₁
  obtain ⟨q₂, hq₂⟩ := dvd_iff_isRoot.mpr (show q₁.IsRoot r₂ by
    have h := hr₂; rw [IsRoot.def, hq₁] at h; simp [sub_eq_zero] at h
    exact h.resolve_left (Ne.symm h12))
  obtain ⟨q₃, hq₃⟩ := dvd_iff_isRoot.mpr (show q₂.IsRoot r₃ by
    have h := hr₃; rw [IsRoot.def, hq₁, hq₂] at h; simp [sub_eq_zero] at h
    exact (h.resolve_left (Ne.symm h13)).resolve_left (Ne.symm h23))
  have hprod : Q = (X - C r₁) * (X - C r₂) * (X - C r₃) * q₃ := by rw [hq₁, hq₂, hq₃]; ring
  have hmon3 : ((X - C r₁) * (X - C r₂) * (X - C r₃)).Monic :=
    ((monic_X_sub_C r₁).mul (monic_X_sub_C r₂)).mul (monic_X_sub_C r₃)
  have hdeg3 : ((X - C r₁) * (X - C r₂) * (X - C r₃)).natDegree = 3 := by
    rw [natDegree_mul ((monic_X_sub_C r₁).mul (monic_X_sub_C r₂)).ne_zero
        (monic_X_sub_C r₃).ne_zero, natDegree_mul (monic_X_sub_C r₁).ne_zero
        (monic_X_sub_C r₂).ne_zero, natDegree_X_sub_C, natDegree_X_sub_C, natDegree_X_sub_C]
  have hq3_one : q₃ = 1 := eq_one_of_monic_natDegree_zero (hmon3.of_mul_monic_left (hprod ▸ hQ_mon))
    (by have hd := congrArg Polynomial.natDegree hprod; rw [hQ3, natDegree_mul hmon3.ne_zero
          (hmon3.of_mul_monic_left (hprod ▸ hQ_mon)).ne_zero, hdeg3] at hd; omega)
  rw [hprod, hq3_one, mul_one]

private lemma div_cube_clear {a d : ℝ} (hd : d ≠ 0) :
    (a / d) ^ 3 * d ^ 3 = a ^ 3 ∧ (a / d) ^ 2 * d ^ 3 = a ^ 2 * d ∧ (a / d) * d ^ 3 = a * d ^ 2 :=
  ⟨by rw [← mul_pow, div_mul_cancel₀ _ hd],
   by rw [show d ^ 3 = d ^ 2 * d by ring, ← mul_assoc, ← mul_pow, div_mul_cancel₀ _ hd],
   by rw [show d ^ 3 = d * d ^ 2 by ring, ← mul_assoc, div_mul_cancel₀ _ hd]⟩

/-- The characteristic polynomial $X^6 - 3X^5 - 6X^4 + 4X^3 + 5X^2 - X - 1$ of the recurrence
in Example 8.3 of `arXiv:2206.00750v1`. -/
noncomputable def sexticCyclotomicPoly : ℤ[X] :=
  X ^ 6 - C 3 * X ^ 5 - C 6 * X ^ 4 + C 4 * X ^ 3 + C 5 * X ^ 2 - X - 1

private lemma sexticCyclotomicPoly_deg_monic :
    sexticCyclotomicPoly.natDegree = 6 ∧ sexticCyclotomicPoly.Monic :=
  poly_natDegree_and_monic sexticCyclotomicPoly 6 (fun k hk ↦ by
    simp only [sexticCyclotomicPoly, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X,
      coeff_one]; split_ifs <;> omega)
    (by simp [sexticCyclotomicPoly, coeff_X_pow, coeff_X, coeff_one])

private lemma sexticCyclotomicPoly_irreducible_rat :
    Irreducible (sexticCyclotomicPoly.map (algebraMap ℤ ℚ)) := by
  refine monic_int_irreducible_of_no_factors sexticCyclotomicPoly_deg_monic.2
    (by rw [sexticCyclotomicPoly_deg_monic.1]; norm_num) (fun c hc ↦ ?_)
    (fun f g hf hg hf2 hle hp ↦ ?_)
  · have hc' : c ^ 6 - 3 * c ^ 5 - 6 * c ^ 4 + 4 * c ^ 3 + 5 * c ^ 2 - c - 1 = 0 := by
      simpa [sexticCyclotomicPoly] using hc
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp (show c * (c ^ 5 - 3 * c ^ 4 - 6 * c ^ 3 +
      4 * c ^ 2 + 5 * c - 1) = 1 by linarith) with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num at hc'
  · have hdeg_sum : f.natDegree + g.natDegree = 6 := by
      rw [← natDegree_mul hf.ne_zero hg.ne_zero, ← hp, sexticCyclotomicPoly_deg_monic.1]
    have hc := fun k ↦ congrArg (fun p : ℤ[X] ↦ p.coeff k) hp
    have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h4 := hc 4; have h5 := hc 5
    simp only [sexticCyclotomicPoly, coeff_mul, coeff_add, coeff_sub, coeff_C,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, sum_range_zero,
      coeff_X_pow, coeff_X, coeff_one, ite_true] at h0 h1 h2 h4 h5
    norm_num at h0 h1 h2 h4 h5
    rcases lt_or_eq_of_le (show f.natDegree ≤ 3 by omega) with hf2' | hf3
    · have ⟨hf2'', hg4⟩ : f.natDegree = 2 ∧ g.natDegree = 4 := ⟨by omega, by omega⟩
      suffices hsys : -1 = f.coeff 0 * g.coeff 0 ∧
          -1 = f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 ∧
          5 = f.coeff 0 * g.coeff 2 + f.coeff 1 * g.coeff 1 + g.coeff 0 ∧
          -6 = f.coeff 0 + f.coeff 1 * g.coeff 3 + g.coeff 2 ∧ -3 = f.coeff 1 + g.coeff 3 by
        obtain ⟨h0', h1', h2', h4', h5'⟩ := hsys; set a₁ := f.coeff 1; set a₀ := f.coeff 0
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp
            (by linear_combination h0' : (-a₀) * g.coeff 0 = 1) with ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩
        · rw [show a₀ = -1 by linarith, hb0] at h1' h2'; rw [show a₀ = -1 by linarith] at h4'
          have : 2 * a₁ = 1 := by linear_combination h2' + h4' + a₁ * h1' - a₁ * h5'
          omega
        · rw [show a₀ = 1 by linarith, hb0] at h1' h2'; rw [show a₀ = 1 by linarith] at h4'
          have hsq : (2 * a₁ + 1) ^ 2 = 27 := by
            linear_combination -2 * (h2' - h4' - a₁ * h1' + a₁ * h5')
          have ⟨hlo, hhi⟩ : -3 ≤ a₁ ∧ a₁ ≤ 2 := ⟨by nlinarith, by nlinarith⟩
          generalize ha1 : a₁ = k at hlo hhi hsq; interval_cases k <;> omega
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [coeff_eq_zero_of_natDegree_lt, hf2'', hg4,
        hf2'' ▸ hf.coeff_natDegree, hg4 ▸ hg.coeff_natDegree] at h0 h1 h2 h4 h5 ⊢ <;> linarith
    · have hg3 : g.natDegree = 3 := by omega
      suffices hsys : -1 = f.coeff 0 * g.coeff 0 ∧
          -1 = f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 ∧
          5 = f.coeff 0 * g.coeff 2 + f.coeff 1 * g.coeff 1 + f.coeff 2 * g.coeff 0 ∧
          -6 = f.coeff 1 + f.coeff 2 * g.coeff 2 + g.coeff 1 ∧ -3 = f.coeff 2 + g.coeff 2 by
        obtain ⟨h0', h1', h2', h4', h5'⟩ := hsys
        set a₂ := f.coeff 2; set a₁ := f.coeff 1; set a₀ := f.coeff 0
        have ⟨m, hm⟩ : ∃ m : ℤ, a₂ * (a₂ + 3) = 2 * m := (Int.even_or_odd a₂).elim
          (fun ⟨k, hk⟩ ↦ ⟨k * (2 * k + 3), by rw [hk]; ring⟩)
          (fun ⟨k, hk⟩ ↦ ⟨(2 * k + 1) * (k + 2), by rw [hk]; ring⟩)
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp
            (by linear_combination h0' : (-a₀) * g.coeff 0 = 1) with ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩
        · rw [show a₀ = -1 by linarith, hb0] at h1' h2'
          have h2a : 2 * a₁ - 2 * m = -7 := by linear_combination -h4' - h1' + a₂ * h5' + hm
          omega
        · rw [show a₀ = 1 by linarith, hb0] at h1' h2'
          have h2a : 2 * a₁ - 2 * m = -5 := by linear_combination -h4' + h1' + a₂ * h5' + hm
          omega
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [coeff_eq_zero_of_natDegree_lt, hf3, hg3,
        hf3 ▸ hf.coeff_natDegree, hg3 ▸ hg.coeff_natDegree] at h0 h1 h2 h4 h5 ⊢ <;> linarith

private noncomputable def sexticMainSeq : ℕ → ℤ := (monicRecurrence sexticCyclotomicPoly).mkSol
  (vecInit sexticCyclotomicPoly_deg_monic.1 ![0, 0, 0, 0, 0, 1])

private noncomputable def sexticCompanionSeq : ℕ → ℤ :=
  (monicRecurrence sexticCyclotomicPoly).mkSol
    (vecInit sexticCyclotomicPoly_deg_monic.1 ![1, 1, 0, 1, 0, 3])

private noncomputable def eta13 : ℝ := (1 + Real.sqrt 13) / 2

private noncomputable def Qp13 (η : ℝ) : ℝ[X] :=
  X ^ 3 - C (η + 1) * X ^ 2 - C (η + 2) * X + C (η + 1)

private noncomputable def Qm13 (η : ℝ) : ℝ[X] :=
  X ^ 3 - C (2 - η) * X ^ 2 - C (3 - η) * X + C (2 - η)

private lemma Qp13_eval (η x : ℝ) :
    (Qp13 η).eval x = x ^ 3 - (η + 1) * x ^ 2 - (η + 2) * x + (η + 1) := by simp [Qp13]

private lemma Qm13_eval (η x : ℝ) :
    (Qm13 η).eval x = x ^ 3 - (2 - η) * x ^ 2 - (3 - η) * x + (2 - η) := by simp [Qm13]

private lemma eta13_props : eta13 ^ 2 = eta13 + 3 ∧ 23 / 10 < eta13 ∧ eta13 < 461 / 200 :=
  ⟨by dsimp [eta13]; linear_combination (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)) / 4,
   by dsimp [eta13]; linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (36 / 10 : ℝ) ^ 2 < 13)],
   by have hsq : Real.sqrt 13 < 361 / 100 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      dsimp [eta13]; linarith⟩

private lemma sextic_roots_and_rational_maps : ∃ rR : Fin 6 → ℝ, Function.Injective rR ∧
      Qp13 eta13 = (X - C (rR 0)) * (X - C (rR 2)) * (X - C (rR 3)) ∧
      Qm13 eta13 = (X - C (rR 1)) * (X - C (rR 4)) * (X - C (rR 5)) ∧
      sexticCyclotomicPoly.map (algebraMap ℤ ℂ) = ∏ j : Fin 6, (X - C ((rR j : ℝ) : ℂ)) ∧
      rR 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ rR 1 ∈ Set.Ioo (0 : ℝ) 1 ∧ 4 < rR 2 ∧ rR 3 < -1 ∧
      rR 4 ∈ Set.Ioo (-1 : ℝ) 0 ∧ rR 5 ∈ Set.Ioo (-1 : ℝ) 0 ∧
      rR 3 = rR 2 ^ 3 / (1 - 3 * rR 2 ^ 2) ∧ rR 0 = rR 3 ^ 3 / (1 - 3 * rR 3 ^ 2) ∧
      rR 1 = rR 0 ^ 2 / (1 - 2 * rR 0 ^ 2) ∧ rR 4 = rR 2 ^ 2 / (1 - 2 * rR 2 ^ 2) ∧
      rR 5 = rR 3 ^ 2 / (1 - 2 * rR 3 ^ 2) := by
  obtain ⟨hη_sq, hη_lo, hη_hi⟩ := eta13_props
  have hQpQm : Qp13 eta13 * Qm13 eta13 = sexticCyclotomicPoly.map (algebraMap ℤ ℝ) := by
    have hC_sq : C eta13 ^ 2 = C eta13 + 3 := by rw [← map_pow, hη_sq, map_add, C_ofNat]
    simp only [Qp13, Qm13, sexticCyclotomicPoly, Polynomial.map_sub, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      Polynomial.map_ofNat, map_add, map_sub, map_ofNat, map_one]
    linear_combination (-X ^ 4 - 2 * X ^ 3 + X ^ 2 + 2 * X - 1) * hC_sq
  let exR := fun (a b : ℝ) (hab : a ≤ b) (h : (Qp13 eta13).eval a * (Qp13 eta13).eval b < 0) ↦
    exists_root_Ioo_of_mul_neg (Qp13 eta13).continuous hab h
  obtain ⟨r0, hr0, hr0_root⟩ := exR 0 1 (by norm_num) (by simp [Qp13_eval]; nlinarith)
  obtain ⟨r2, hr2, hr2_root⟩ := exR 4 5 (by norm_num) (by simp [Qp13_eval]; nlinarith)
  obtain ⟨r3, hr3, hr3_root⟩ := exR (-2) (-1) (by norm_num) (by simp [Qp13_eval]; nlinarith)
  have hQp_prod : Qp13 eta13 = (X - C r0) * (X - C r2) * (X - C r3) :=
    cubic_eq_prod_three_roots (cubic_deg_monic _ _ _).2 (cubic_deg_monic _ _ _).1
      (by linarith [hr0.2, hr2.1]) (by linarith [hr0.1, hr3.2]) (by linarith [hr2.1, hr3.2])
      hr0_root hr2_root hr3_root
  have hQm_map : ∀ x : ℝ, (Qp13 eta13).eval x = 0 →
      1 - 2 * x ^ 2 ≠ 0 ∧ (Qm13 eta13).eval (x ^ 2 / (1 - 2 * x ^ 2)) = 0 := fun x hx ↦ by
    rw [Qp13_eval] at hx; have hden : 1 - 2 * x ^ 2 ≠ 0 := fun hz ↦ by
      have hx2 : 2 * x ^ 2 = 1 := by linarith
      nlinarith [sq_nonneg ((2 * eta13 + 3) * x - (eta13 + 1)), hη_sq, hη_lo,
        show (2 * eta13 + 3) * x = eta13 + 1 by
          linear_combination -2 * hx - (eta13 + 1) * hx2 + x * hx2]
    refine ⟨hden, ?_⟩; rw [Qm13_eval]; obtain ⟨hc1, hc2, hc3⟩ := div_cube_clear (a := x ^ 2) hden
    have hx3 : x ^ 3 = (eta13 + 1) * x ^ 2 + (eta13 + 2) * x - (eta13 + 1) := by linarith
    have hx4 : x ^ 4 = (eta13 + 1) * x ^ 3 + (eta13 + 2) * x ^ 2 - (eta13 + 1) * x := by
      linear_combination x * hx
    have hx5 : x ^ 5 = (eta13 + 1) * x ^ 4 + (eta13 + 2) * x ^ 3 - (eta13 + 1) * x ^ 2 := by
      linear_combination x ^ 2 * hx
    have hx6 : x ^ 6 = (eta13 + 1) * x ^ 5 + (eta13 + 2) * x ^ 4 - (eta13 + 1) * x ^ 3 := by
      linear_combination x ^ 3 * hx
    have hη_cb : eta13 ^ 3 = 4 * eta13 + 3 := by linear_combination (eta13 + 1) * hη_sq
    have hη_qd : eta13 ^ 4 = 7 * eta13 + 12 := by linear_combination (eta13 ^ 2 + eta13 + 4) * hη_sq
    have hη_qn : eta13 ^ 5 = 19 * eta13 + 21 := by
      linear_combination (eta13 ^ 3 + eta13 ^ 2 + 4 * eta13 + 7) * hη_sq
    have hclear : ((x ^ 2 / (1 - 2 * x ^ 2)) ^ 3 - (2 - eta13) * (x ^ 2 / (1 - 2 * x ^ 2)) ^ 2 -
        (3 - eta13) * (x ^ 2 / (1 - 2 * x ^ 2)) + (2 - eta13)) * (1 - 2 * x ^ 2) ^ 3 = 0 := by
      rw [show ((x ^ 2 / (1 - 2 * x ^ 2)) ^ 3 - (2 - eta13) * (x ^ 2 / (1 - 2 * x ^ 2)) ^ 2 -
          (3 - eta13) * (x ^ 2 / (1 - 2 * x ^ 2)) + (2 - eta13)) * (1 - 2 * x ^ 2) ^ 3 =
          (x ^ 2) ^ 3 - (2 - eta13) * ((x ^ 2) ^ 2 * (1 - 2 * x ^ 2)) -
          (3 - eta13) * (x ^ 2 * (1 - 2 * x ^ 2) ^ 2) + (2 - eta13) * (1 - 2 * x ^ 2) ^ 3 by
        linear_combination hc1 - (2 - eta13) * hc2 - (3 - eta13) * hc3]
      ring_nf; simp only [hx6, hx5, hx4, hx3]; ring_nf; simp only [hη_qn, hη_qd, hη_cb, hη_sq]; ring
    exact (mul_eq_zero.mp hclear).resolve_right (pow_ne_zero 3 hden)
  obtain ⟨_, hy0_root⟩ := hQm_map r0 hr0_root; obtain ⟨hd2, hy2_root⟩ := hQm_map r2 hr2_root
  obtain ⟨hd3, hy3_root⟩ := hQm_map r3 hr3_root; let y0 := r0 ^ 2 / (1 - 2 * r0 ^ 2)
  let y2 := r2 ^ 2 / (1 - 2 * r2 ^ 2); let y3 := r3 ^ 2 / (1 - 2 * r3 ^ 2)
  have hr0_small : 3 * r0 ^ 2 < 1 := by
    by_contra hge; have := hr0_root; rw [Qp13_eval] at this
    nlinarith [hη_lo, hη_hi, hr0.1, hr0.2, sq_nonneg (r0 - 4 / 7)]
  have hneg_Ioo : ∀ x : ℝ, 1 < x ^ 2 → x ^ 2 / (1 - 2 * x ^ 2) ∈ Set.Ioo (-1 : ℝ) 0 :=
    fun x hx ↦ ⟨(lt_div_iff_of_neg (by linarith)).mpr (by linarith),
      div_neg_of_pos_of_neg (by linarith) (by linarith)⟩
  have hy0 : y0 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sq_pos_of_pos hr0.1) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  have hy2 := hneg_Ioo r2 (by nlinarith [hr2.1]); have hy3 := hneg_Ioo r3 (by nlinarith [hr3.2])
  have hy23_ne : y2 ≠ y3 := fun h ↦ by
    rw [div_eq_div_iff hd2 hd3] at h; nlinarith [hr2.1, hr3.1, hr3.2]
  have hQm_prod : Qm13 eta13 = (X - C y0) * (X - C y2) * (X - C y3) :=
    cubic_eq_prod_three_roots (cubic_deg_monic _ _ _).2 (cubic_deg_monic _ _ _).1
      (by linarith [hy0.1, hy2.2]) (by linarith [hy0.1, hy3.2]) hy23_ne hy0_root hy2_root hy3_root
  have hQp_cases : ∀ x : ℝ, (Qp13 eta13).eval x = 0 → x ^ 3 / (1 - 3 * x ^ 2) = r0 ∨
      x ^ 3 / (1 - 3 * x ^ 2) = r2 ∨ x ^ 3 / (1 - 3 * x ^ 2) = r3 := fun x hx ↦ by
    rw [Qp13_eval] at hx; have hden : 1 - 3 * x ^ 2 ≠ 0 := fun hz ↦ by
      have hx2 : 3 * x ^ 2 = 1 := by linarith
      nlinarith [sq_nonneg ((3 * eta13 + 5) * x - (2 * eta13 + 2)), hη_sq, hη_lo,
        show (3 * eta13 + 5) * x = 2 * eta13 + 2 by
          linear_combination -3 * hx - (eta13 + 1) * hx2 + x * hx2]
    have hroot : (Qp13 eta13).eval (x ^ 3 / (1 - 3 * x ^ 2)) = 0 := by
      rw [Qp13_eval]; obtain ⟨hc1, hc2, hc3⟩ := div_cube_clear (a := x ^ 3) hden
      have hclear : ((x ^ 3 / (1 - 3 * x ^ 2)) ^ 3 - (eta13 + 1) * (x ^ 3 / (1 - 3 * x ^ 2)) ^ 2 -
          (eta13 + 2) * (x ^ 3 / (1 - 3 * x ^ 2)) + (eta13 + 1)) * (1 - 3 * x ^ 2) ^ 3 = 0 := by
        linear_combination hc1 - (eta13 + 1) * hc2 - (eta13 + 2) * hc3 +
          (x ^ 6 + (4 * eta13 + 4) * x ^ 5 + 4 * eta13 * x ^ 4 +
            (-5 * eta13 + 3) * x ^ 3 + (-eta13 - 4) * x ^ 2 + (eta13 - 1) * x + 1) * hx +
          (4 * x ^ 7 + 8 * x ^ 6 - 5 * x ^ 5 - 10 * x ^ 4 + 5 * x ^ 3 + 2 * x ^ 2 - x) * hη_sq
      exact (mul_eq_zero.mp hclear).resolve_right (pow_ne_zero 3 hden)
    rw [hQp_prod] at hroot; simp [sub_eq_zero] at hroot; tauto
  have hr01_ne : r0 ≠ y0 := fun h ↦ by
    have hp := hr0_root; have hm : (Qm13 eta13).eval r0 = 0 := h ▸ hy0_root
    rw [Qp13_eval] at hp; rw [Qm13_eval] at hm
    nlinarith [(mul_eq_zero.mp (show (2 * eta13 - 1) * (1 - r0 - r0 ^ 2) = 0 by
      linarith)).resolve_left (by linarith), hr0.1, hr0.2]
  refine ⟨![r0, y0, r2, r3, y2, y3], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp at hij ⊢ <;>
      first | exact absurd hij hr01_ne | exact absurd hij.symm hr01_ne |
        exact absurd hij hy23_ne | exact absurd hij.symm hy23_ne |
        linarith [hr0.1, hr0.2, hy0.1, hy0.2, hr2.1, hr3.2, hy2.1, hy2.2, hy3.1, hy3.2],
    by simpa using hQp_prod, by simpa using hQm_prod,
    by have hcomp : (algebraMap ℝ ℂ).comp (algebraMap ℤ ℝ) = algebraMap ℤ ℂ := by ext; simp
       rw [← hcomp, ← Polynomial.map_map, ← hQpQm, hQp_prod, hQm_prod, Fin.prod_univ_six]
       simp; ring, hr0, hy0, hr2.1, hr3.2, hy2, hy3, ?_, ?_, rfl, rfl, rfl⟩
  · have hneg2 : r2 ^ 3 / (1 - 3 * r2 ^ 2) < 0 :=
      div_neg_of_pos_of_neg (by nlinarith [hr2.1]) (by nlinarith [hr2.1])
    dsimp; rcases hQp_cases r2 hr2_root with h1 | h2 | h3 <;> linarith [hr0.1, hr2.1]
  · have hpos3 : 0 < r3 ^ 3 / (1 - 3 * r3 ^ 2) :=
      div_pos_of_neg_of_neg (by nlinarith [hr3.2, sq_nonneg r3]) (by nlinarith [hr3.2])
    have hlt1 : r3 ^ 3 / (1 - 3 * r3 ^ 2) < 1 := (div_lt_iff_of_neg
      (by nlinarith [hr3.2] : 1 - 3 * r3 ^ 2 < 0)).mpr (by nlinarith [hr3.1, hr3.2])
    dsimp; rcases hQp_cases r3 hr3_root with h1 | h2 | h3 <;> linarith [hr2.1, hr3.2]

private lemma sextic_roots_power_sums {rR : Fin 6 → ℝ}
    (hQp_prod : Qp13 eta13 = (X - C (rR 0)) * (X - C (rR 2)) * (X - C (rR 3))) :
      (rR 0 + rR 2 + rR 3 = eta13 + 1) ∧ (rR 0 ^ 2 + rR 2 ^ 2 + rR 3 ^ 2 = 5 * eta13 + 8) ∧
      (rR 0 ^ 3 + rR 2 ^ 3 + rR 3 ^ 3 = 19 * eta13 + 25) ∧
      (rR 0 ^ 4 + rR 2 ^ 4 + rR 3 ^ 4 = 83 * eta13 + 109) ∧
      (rR 0 ^ 5 + rR 2 ^ 5 + rR 3 ^ 5 = 339 * eta13 + 442) := by
  obtain ⟨hη_sq, _, _⟩ := eta13_props; have he0 := congrArg (eval 0) hQp_prod
  have he1 := congrArg (eval 1) hQp_prod; have hem1 := congrArg (eval (-1)) hQp_prod
  rw [Qp13_eval] at he0 he1 hem1; simp only [eval_mul, eval_sub, eval_X, eval_C] at he0 he1 hem1
  have hr : ∀ j : Fin 6, eval (rR j) (Qp13 eta13) = 0 →
      rR j ^ 3 - (eta13 + 1) * rR j ^ 2 - (eta13 + 2) * rR j + (eta13 + 1) = 0 :=
    fun j h ↦ Qp13_eval eta13 (rR j) ▸ h
  have h1 := hr 0 (by rw [hQp_prod]; simp); have h2 := hr 2 (by rw [hQp_prod]; simp)
  have h3 := hr 3 (by rw [hQp_prod]; simp); have he2' : -(eta13 + 2) =
    rR 0 * rR 2 + rR 0 * rR 3 + rR 2 * rR 3 := by linear_combination (he1 - hem1) / 2
  have hp1 : rR 0 + rR 2 + rR 3 = eta13 + 1 := by linear_combination (he1 + hem1 - 2 * he0) / 2
  have hp2 : rR 0 ^ 2 + rR 2 ^ 2 + rR 3 ^ 2 = 5 * eta13 + 8 := by
    linear_combination (rR 0 + rR 2 + rR 3 + eta13 + 1) * hp1 + 2 * he2' + hη_sq
  have hp3 : rR 0 ^ 3 + rR 2 ^ 3 + rR 3 ^ 3 = 19 * eta13 + 25 := by
    linear_combination h1 + h2 + h3 + (eta13 + 1) * hp2 + (eta13 + 2) * hp1 + 6 * hη_sq
  have hp4 : rR 0 ^ 4 + rR 2 ^ 4 + rR 3 ^ 4 = 83 * eta13 + 109 := by
    linear_combination rR 0 * h1 + rR 2 * h2 + rR 3 * h3 + (eta13 + 1) * hp3 +
      (eta13 + 2) * hp2 - (eta13 + 1) * hp1 + 23 * hη_sq
  exact ⟨hp1, hp2, hp3, hp4, by
    linear_combination rR 0 ^ 2 * h1 + rR 2 ^ 2 * h2 + rR 3 ^ 2 * h3 + (eta13 + 1) * hp4 +
      (eta13 + 2) * hp3 - (eta13 + 1) * hp2 + 97 * hη_sq⟩

private lemma mkSol_apply_add_order {P : ℤ[X]} {d : ℕ} (hdeg : P.natDegree = d)
    (w : Fin d → ℤ) (k : ℕ) : (monicRecurrence P).mkSol (vecInit hdeg w) (k + d) =
      ∑ j : Fin d, (-P.coeff j) * (monicRecurrence P).mkSol (vecInit hdeg w) (k + j) := by
  have h1 := ((monicRecurrence P).is_sol_mkSol (vecInit hdeg w)) k
  rw [show k + d = k + (monicRecurrence P).order by rw [monicRecurrence_order', hdeg], h1]
  exact Fintype.sum_equiv (finCongr ((monicRecurrence_order' P).trans hdeg))
    (fun i : Fin (monicRecurrence P).order ↦
      (monicRecurrence P).coeffs i * (monicRecurrence P).mkSol (vecInit hdeg w) (k + i))
    (fun j : Fin d ↦ (-P.coeff j) * (monicRecurrence P).mkSol (vecInit hdeg w) (k + j))
    fun i ↦ by simp only [LinearRecurrence.ofMonic_coeffs, neg_mul]; rfl

private lemma tendsto_sexticCompanion_sub_eta_mul : Tendsto (fun n ↦ (sexticCompanionSeq n : ℝ) -
      ((1 + Real.sqrt 13) / 2) * (sexticMainSeq n : ℝ)) atTop (𝓝 0) := by
  let P := sexticCyclotomicPoly; obtain ⟨hη_sq, _, _⟩ := eta13_props
  let u : ℕ → ℝ := fun n ↦ (sexticCompanionSeq n : ℝ) - eta13 * (sexticMainSeq n : ℝ)
  change Tendsto u atTop (𝓝 0)
  obtain ⟨rR', hrR_inj, _, hQm_prod, _, _, hr1, _, _, hr4, hr5, _⟩ := sextic_roots_and_rational_maps
  let v : ℕ → ℝ := fun n ↦ u (n + 3) - (2 - eta13) * u (n + 2) - (3 - eta13) * u (n + 1) +
    (2 - eta13) * u n
  have hinit : ∀ m (hm : m < 6), u m = ((![1, 1, 0, 1, 0, 3] : Fin 6 → ℤ) ⟨m, hm⟩ : ℝ) -
      eta13 * ((![0, 0, 0, 0, 0, 1] : Fin 6 → ℤ) ⟨m, hm⟩ : ℝ) := fun m hm ↦ by
    dsimp [u, sexticMainSeq, sexticCompanionSeq]; rw [mkSol_vecInit, mkSol_vecInit]
  have hv_zero : ∀ n : ℕ, v n = 0 := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | _ | k <;> try (simp [v, hinit]; done)
      · simp [v, hinit]; ring
      have hstep : ∀ w : Fin 6 → ℤ,
          let s := (monicRecurrence P).mkSol (vecInit sexticCyclotomicPoly_deg_monic.1 w)
          s (k + 6) = 3 * s (k + 5) + 6 * s (k + 4) - 4 * s (k + 3) -
            5 * s (k + 2) + s (k + 1) + s k := fun w ↦ by
        have h1 := mkSol_apply_add_order sexticCyclotomicPoly_deg_monic.1 w k
        rw [Fin.sum_univ_six] at h1; simp only [sexticCyclotomicPoly, coeff_add, coeff_sub,
          coeff_C_mul, coeff_X_pow, coeff_X, coeff_one] at h1
        norm_num at h1; dsimp [P, sexticCyclotomicPoly]; linarith
      have hu6 : u (k + 6) = 3 * u (k + 5) + 6 * u (k + 4) - 4 * u (k + 3) -
          5 * u (k + 2) + u (k + 1) + u k := by
        have haR := congrArg (Int.cast : ℤ → ℝ) (hstep ![0, 0, 0, 0, 0, 1])
        have hbR := congrArg (Int.cast : ℤ → ℝ) (hstep ![1, 1, 0, 1, 0, 3])
        push_cast at haR hbR; dsimp [u, sexticMainSeq, sexticCompanionSeq]; rw [hbR, haR]; ring
      rw [show v (k + 3) = (eta13 + 1) * v (k + 2) + (eta13 + 2) * v (k + 1) - (eta13 + 1) * v k by
          dsimp only [v]; rw [hu6]; linear_combination
            (-u (k + 4) - 2 * u (k + 3) + u (k + 2) + 2 * u (k + 1) - u k) * hη_sq,
        ih (k + 2) (by omega), ih (k + 1) (by omega), ih k (by omega)]; ring
  have hQm_deg := cubic_deg_monic (2 - eta13) (3 - eta13) (2 - eta13); let idx : Fin 3 → Fin 6 :=
    ![1, 4, 5]; have hord : (LinearRecurrence.ofMonic (Qm13 eta13)).order = 3 := hQm_deg.1
  let lam : Fin _ → ℝ := fun j ↦ rR' (idx (Fin.cast hord j))
  have hidx_inj : Function.Injective idx := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [idx] at hab ⊢
  obtain ⟨c, hc_eq, _⟩ := LinearRecurrence.existsUnique_binetCoeff_of_charPoly_eq_prod
    (u := u) (lam := lam) (fun i j hij ↦ (Fin.cast_inj hord).mp (hidx_inj (hrR_inj hij)))
    ((LinearRecurrence.charPoly_ofMonic hQm_deg.2).trans (hQm_prod.trans (by
      rw [Fintype.prod_equiv (finCongr hord) (fun j ↦ X - C (lam j))
        (fun k : Fin 3 ↦ X - C (rR' (idx k))) (fun _ ↦ rfl), Fin.prod_univ_three]; rfl)))
    (fun n ↦ by
      have h1 : n + (LinearRecurrence.ofMonic (Qm13 eta13)).order = n + 3 := by rw [hord]
      rw [h1, Fintype.sum_equiv (finCongr hord)
        (fun i : Fin (LinearRecurrence.ofMonic (Qm13 eta13)).order ↦
          (LinearRecurrence.ofMonic (Qm13 eta13)).coeffs i * u (n + i))
        (fun k : Fin 3 ↦ (LinearRecurrence.ofMonic (Qm13 eta13)).coeffs (Fin.cast hord.symm k) *
          u (n + k)) (fun _ ↦ rfl), Fin.sum_univ_three, LinearRecurrence.ofMonic_coeffs,
        LinearRecurrence.ofMonic_coeffs, LinearRecurrence.ofMonic_coeffs, Fin.val_cast,
        Fin.val_cast, Fin.val_cast]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Qm13, coeff_add, coeff_sub, coeff_C_mul,
        coeff_X_pow, coeff_X, coeff_C, ite_true]; norm_num; have := hv_zero n
      dsimp only [v] at this; linarith)
  have hlt_all : ∀ k : Fin 3, |rR' (idx k)| < 1 := fun k ↦ by fin_cases k <;> rw [abs_lt] <;>
    constructor <;> dsimp [idx] <;> linarith [hr1.1, hr1.2, hr4.1, hr4.2, hr5.1, hr5.2]
  have hterm : ∀ j, Tendsto (fun n ↦ c j * (lam j) ^ n) atTop (𝓝 0) := fun j ↦ by
    simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa [norm_pow, Real.norm_eq_abs] using tendsto_pow_atTop_nhds_zero_of_lt_one
        (abs_nonneg (lam j)) (hlt_all (Fin.cast hord j)))).const_mul (c j)
  refine (tendsto_congr fun n ↦ (hc_eq n).trans (LinearRecurrence.binetSeq_apply c lam n)).mpr ?_
  simpa using tendsto_finsetSum univ fun a _ ↦ hterm a

private lemma exists_rat_coords_and_galois_of_tendsto_splitsC {P : ℤ[X]} (hP_monic : P.Monic)
    (hP_irr : Irreducible (P.map (algebraMap ℤ ℚ))) (hP0 : P.coeff 0 ≠ 0) {d : ℕ}
    (hdeg : P.natDegree = d) {rC : Fin d → ℂ}
    (hsplitsC : P.map (algebraMap ℤ ℂ) = ∏ j : Fin d, (X - C (rC j)))
    {a : ℕ → ℤ} (ha_rec : SatisfiesMonicRecurrence P a) (ha_nz : ∃ n, a n ≠ 0)
    (i₀ i₁ : Fin d) (hn0 : 1 ≤ ‖rC i₀‖) (hn1 : 1 ≤ ‖rC i₁‖)
    (hgen : ∀ j : Fin d, rC j ∈ IntermediateField.adjoin ℚ ({rC i₀} : Set ℂ))
    {β : ℝ} (hβ : Tendsto (fun n ↦ Real.distInt (β * (a n : ℝ))) atTop (𝓝 0)) :
    let K := IntermediateField.adjoin ℚ ((P.map (algebraMap ℤ ℚ)).rootSet ℂ)
    let ρ : Fin d → K := fun j ↦ ⟨rC j, IntermediateField.subset_adjoin _ _
      ((isSplittingField_and_roots_of_splitsC hP_monic hsplitsC).2 j)⟩
    ∃ (c : Fin d → ℚ) (αK : K) (σ : K ≃ₐ[ℚ] K), algebraMap K ℂ αK = (β : ℂ) ∧ σ αK = αK ∧
      σ (ρ i₀) = ρ i₁ ∧ αK = ∑ i : Fin d, (c i : K) * ρ i₀ ^ (i : ℕ) := by
  let K := IntermediateField.adjoin ℚ ((P.map (algebraMap ℤ ℚ)).rootSet ℂ)
  obtain ⟨hSplitsK, hmem_rootC⟩ := isSplittingField_and_roots_of_splitsC hP_monic hsplitsC
  let ρ : Fin d → K := fun j ↦ ⟨rC j, IntermediateField.subset_adjoin _ _ (hmem_rootC j)⟩
  have hρ_root : ∀ j : Fin d, (P.map (algebraMap ℤ K)).IsRoot (ρ j) := fun j ↦ by
    rw [IsRoot.def]; apply (algebraMap K ℂ).injective
    rw [map_zero, ← eval_map_apply (f := algebraMap K ℂ), Polynomial.map_map,
      ← IsScalarTower.algebraMap_eq ℤ K ℂ, hsplitsC, eval_prod]
    exact prod_eq_zero (mem_univ j) (by dsimp [ρ]; simp)
  obtain ⟨σ, hσ⟩ := (@isPretransitive_rootSet_splittingField' K _ _ P hP_monic hP_irr
    hSplitsK).exists_smul_eq ⟨ρ i₀, mem_rootSet_of_isRoot' hP_monic (hρ_root i₀)⟩
    ⟨ρ i₁, mem_rootSet_of_isRoot' hP_monic (hρ_root i₁)⟩
  obtain ⟨αK, hαK_map, hαK_fix⟩ := @mem_splittingField_and_fixed_of_tendsto_distToInt K _ _ _ P
    hP_monic hP_irr hP0 hSplitsK a ha_rec ha_nz β hβ
  obtain ⟨c, hc_lin⟩ := (adjoinRoot_coords_and_linIndep hP_monic hP_irr hdeg
    (by rw [hsplitsC, eval_prod]; exact prod_eq_zero (mem_univ i₀) (by simp))).1
    (⟨(αK : ℂ), (splittingField_adjoin_eq_of_roots_mem hP_monic hsplitsC i₀ hgen) ▸ αK.2⟩ :
      IntermediateField.adjoin ℚ ({rC i₀} : Set ℂ))
  refine ⟨c, αK, σ, hαK_map, hαK_fix σ
      ⟨ρ i₀, ρ i₁, hρ_root i₀, hρ_root i₁, hn0, hn1, congrArg Subtype.val hσ⟩,
    congrArg Subtype.val hσ, Subtype.ext (hc_lin.trans ?_)⟩
  change _ = algebraMap K ℂ (∑ i : Fin d, (c i : K) * ρ i₀ ^ (i : ℕ))
  rw [map_sum]; exact sum_congr rfl fun i _ ↦ by rw [map_mul, map_pow]; rfl

private lemma sextic_mem_rat_add_eta_of_tendsto {β : ℝ}
    (hβ : Tendsto (fun n ↦ Real.distInt (β * (sexticMainSeq n : ℝ))) atTop (𝓝 0)) :
    ∃ q₀ q₁ : ℚ, β = (q₀ : ℝ) + (q₁ : ℝ) * ((1 + Real.sqrt 13) / 2) := by
  change ∃ q₀ q₁ : ℚ, β = (q₀ : ℝ) + (q₁ : ℝ) * eta13
  obtain ⟨rR', _, hQp_prod, _, hsplitsC, _, _, hr2, hr3, _, _, hr3_eq, hr0_eq, hq1, hq4, hq5⟩ :=
    sextic_roots_and_rational_maps
  obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := sextic_roots_power_sums hQp_prod
  let rC : Fin 6 → ℂ := fun j ↦ ((rR' j : ℝ) : ℂ)
  have hlift : ∀ {i k : Fin 6} {c : ℚ} (p : ℕ), rR' i = rR' k ^ p / (1 - (c : ℝ) * rR' k ^ 2) →
      rC i = rC k ^ p / (1 - (c : ℂ) * rC k ^ 2) := fun p heq ↦ by
    have h := congrArg Complex.ofReal heq; dsimp [rC]; push_cast at h ⊢; exact h
  let ρ : Fin 6 → IntermediateField.adjoin ℚ ((sexticCyclotomicPoly.map
      (algebraMap ℤ ℚ)).rootSet ℂ) := fun j ↦ ⟨rC j, IntermediateField.subset_adjoin _ _
    ((isSplittingField_and_roots_of_splitsC sexticCyclotomicPoly_deg_monic.2 hsplitsC).2 j)⟩
  obtain ⟨c, αK, σ₀, hαK_map, hαK_σ₀, hσ₀_2, hαK_lin⟩ :=
    exists_rat_coords_and_galois_of_tendsto_splitsC sexticCyclotomicPoly_deg_monic.2
      sexticCyclotomicPoly_irreducible_rat (by simp [sexticCyclotomicPoly, coeff_X_pow])
      sexticCyclotomicPoly_deg_monic.1 hsplitsC ((monicRecurrence _).is_sol_mkSol _)
      ⟨(5 : Fin 6), by dsimp [sexticMainSeq]; rw [mkSol_vecInit _ _ 5 (by omega)]; norm_num⟩ 2 3
      (by simpa [rC, abs_of_pos (by linarith : (0 : ℝ) < rR' 2)] using (by linarith : 1 ≤ rR' 2))
      (by simpa [rC, abs_of_neg (by linarith : rR' 3 < 0)] using (by linarith : 1 ≤ -rR' 3))
      (fun j ↦ by
        let F := IntermediateField.adjoin ℚ ({rC 2} : Set ℂ)
        have hrat : ∀ (c : ℚ) (p : ℕ) {x : ℂ}, x ∈ F → x ^ p / (1 - (c : ℂ) * x ^ 2) ∈ F :=
          fun c p {x} hx ↦ div_mem (pow_mem hx p)
            (sub_mem (one_mem F) (mul_mem (by exact_mod_cast algebraMap_mem F c) (pow_mem hx 2)))
        have hr2F : rC 2 ∈ F := IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
        have hr3F : rC 3 ∈ F := (hlift 3 hr3_eq).symm ▸ hrat 3 3 hr2F
        have hr0F : rC 0 ∈ F := (hlift 3 hr0_eq).symm ▸ hrat 3 3 hr3F
        have hr1F : rC 1 ∈ F := (hlift 2 hq1).symm ▸ hrat 2 2 hr0F
        have hr4F : rC 4 ∈ F := (hlift 2 hq4).symm ▸ hrat 2 2 hr2F
        have hr5F : rC 5 ∈ F := (hlift 2 hq5).symm ▸ hrat 2 2 hr3F
        fin_cases j <;> [exact hr0F; exact hr1F; exact hr2F; exact hr3F; exact hr4F; exact hr5F]) hβ
  have hσ₀_2' : σ₀ (ρ 2) = ρ 3 := hσ₀_2; have h3eq : ρ 3 = ρ 2 ^ 3 / (1 - 3 * ρ 2 ^ 2) :=
    Subtype.ext (by dsimp [ρ]; exact hlift 3 hr3_eq)
  have hσ₀_3 : σ₀ (ρ 3) = ρ 0 := by
    rw [h3eq]; simp only [map_div₀, map_pow, map_sub, map_one, map_mul, map_ofNat, hσ₀_2']
    exact Subtype.ext (by have h := (hlift 3 hr0_eq).symm; norm_num at h; exact h)
  have hαK_lin' : αK = ∑ i : Fin 6, (c i : _) * ρ 2 ^ (i : ℕ) := hαK_lin
  have hre_pow : ∀ (j : Fin 6) (k : ℕ), ((algebraMap _ ℂ (ρ j)) ^ k).re = rR' j ^ k := fun j k ↦ by
    change (((rR' j : ℝ) : ℂ) ^ k).re = rR' j ^ k; rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have h0 := congrArg (Complex.re ∘ algebraMap _ ℂ) hαK_lin'
  have h1 := congrArg (Complex.re ∘ algebraMap _ ℂ ∘ σ₀) hαK_lin'
  have h2 := congrArg (Complex.re ∘ algebraMap _ ℂ ∘ σ₀ ∘ σ₀) hαK_lin'
  simp only [Function.comp_apply, hαK_σ₀, hαK_map, Complex.ofReal_re, Fin.sum_univ_six,
    Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 6).1 = 3 from rfl,
    show (4 : Fin 6).1 = 4 from rfl, show (5 : Fin 6).1 = 5 from rfl, pow_zero, pow_one, mul_one,
    map_add, map_mul, map_pow, map_ratCast, hσ₀_2', hσ₀_3, Complex.add_re, Complex.mul_re,
    Complex.ratCast_re, Complex.ratCast_im, zero_mul, sub_zero,
    show ∀ j, (algebraMap _ ℂ (ρ j)).re = rR' j from fun _ ↦ rfl, hre_pow] at h0 h1 h2
  refine ⟨(3 * c 0 + c 1 + 8 * c 2 + 25 * c 3 + 109 * c 4 + 442 * c 5) / 3,
    (c 1 + 5 * c 2 + 19 * c 3 + 83 * c 4 + 339 * c 5) / 3, ?_⟩
  simp only [Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]; linear_combination
    ((h0 + h1 + h2) + (c 1 : ℝ) * hp1 + (c 2 : ℝ) * hp2 + (c 3 : ℝ) * hp3 + (c 4 : ℝ) * hp4 +
      (c 5 : ℝ) * hp5) / 3

/-- **Example 8.3 (`arXiv:2206.00750v1`)**: $a_0=\cdots=a_4=0,a_5=1$, $a_{n+6}=3a_{n+5}+6a_{n+4}$
$-4a_{n+3}-5a_{n+2}+a_{n+1}+a_n$, $\|\beta a_n\|\to 0$ iff $\beta\in\mathbb{Z}[(1+\sqrt{13})/2]$. -/
theorem example_sextic_cyclotomic_recurrence (β : ℝ) :
    Tendsto (fun n ↦ Real.distInt (β * (((monicRecurrence sexticCyclotomicPoly).mkSol
        (fun i ↦ (![(0 : ℤ), 0, 0, 0, 0, 1] : Fin 6 → ℤ)
          ⟨i.1, by simpa [sexticCyclotomicPoly_deg_monic.1] using i.2⟩) n : ℤ) : ℝ)))
      atTop (𝓝 0) ↔ ∃ u v : ℤ, β = (u : ℝ) + (v : ℝ) * ((1 + Real.sqrt 13) / 2) :=
  tendsto_distToInt_iff_int_comb_of_rat_comb (by rw [sexticCyclotomicPoly_deg_monic.1]; norm_num)
    (Or.inr (by simp [sexticCyclotomicPoly])) ((monicRecurrence _).is_sol_mkSol _)
    ((monicRecurrence _).is_sol_mkSol _) sextic_mem_rat_add_eta_of_tendsto
    tendsto_sexticCompanion_sub_eta_mul (n₀ := 0) (n₁ := 5) (Or.inr (by
      have h1 := mkSol_vecInit sexticCyclotomicPoly_deg_monic.1 ![(0 : ℤ), 0, 0, 0, 0, 1]
      have h2 := mkSol_vecInit sexticCyclotomicPoly_deg_monic.1 ![1, 1, 0, 1, 0, 3]
      change sexticMainSeq 0 * sexticCompanionSeq 5 - sexticMainSeq 5 * sexticCompanionSeq 0 = -1
      unfold sexticMainSeq sexticCompanionSeq
      rw [h1 0 (by omega), h1 5 (by omega), h2 5 (by omega), h2 0 (by omega)]; norm_num))

/-- Characteristic polynomial $X^4 - 10 X^2 + 1$ in Example 8.4 of `arXiv:2206.00750v1`. -/
noncomputable def quarticBiquadraticPoly : ℤ[X] := X ^ 4 - C 10 * X ^ 2 + 1

private lemma quarticBiquadraticPoly_deg_monic :
    quarticBiquadraticPoly.natDegree = 4 ∧ quarticBiquadraticPoly.Monic :=
  poly_natDegree_and_monic _ 4 (fun n hn ↦ by
    simp only [quarticBiquadraticPoly, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_one]
    split_ifs <;> omega) (by simp [quarticBiquadraticPoly, coeff_X_pow, coeff_one])

private lemma quarticBiquadraticPoly_irreducible_rat :
    Irreducible (quarticBiquadraticPoly.map (algebraMap ℤ ℚ)) := by
  refine monic_int_irreducible_of_no_factors quarticBiquadraticPoly_deg_monic.2
    (by rw [quarticBiquadraticPoly_deg_monic.1]; norm_num) (fun c hc ↦ ?_)
    (fun f g hf hg hf2 hle hp ↦ ?_)
  · have hc' : (c ^ 2) ^ 2 - 10 * c ^ 2 + 1 = 0 := by
      have h0 : c ^ 4 - 10 * c ^ 2 + 1 = 0 := by simpa [quarticBiquadraticPoly] using hc
      linear_combination h0
    have ⟨_, _⟩ : 0 ≤ c ^ 2 ∧ c ^ 2 ≤ 9 :=
      ⟨sq_nonneg c, by nlinarith [show c ^ 2 * (10 - c ^ 2) = 1 by linarith]⟩
    interval_cases hcsq : c ^ 2 <;> norm_num at hc'
  · have hdeg_sum : f.natDegree + g.natDegree = 4 := by
      rw [← natDegree_mul hf.ne_zero hg.ne_zero, ← hp, quarticBiquadraticPoly_deg_monic.1]
    have ⟨hf2', hg2⟩ : f.natDegree = 2 ∧ g.natDegree = 2 := ⟨by omega, by omega⟩
    have hc := fun k ↦ congrArg (fun p : ℤ[X] ↦ p.coeff k) hp
    have h0 := hc 0; have h2 := hc 2; have h3 := hc 3
    simp only [quarticBiquadraticPoly, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, sum_range_zero, coeff_add,
      coeff_sub, coeff_C, coeff_X_pow, coeff_one] at h0 h2 h3
    suffices hcoeffs : 1 = f.coeff 0 * g.coeff 0 ∧
        -10 = g.coeff 0 + f.coeff 1 * g.coeff 1 + f.coeff 0 ∧ 0 = f.coeff 1 + g.coeff 1 by
      obtain ⟨h0', h2', h3'⟩ := hcoeffs; set a₁ := f.coeff 1; set a₀ := f.coeff 0
      rw [show g.coeff 1 = -a₁ by linarith] at h2'
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp
          (by linear_combination -h0' : a₀ * g.coeff 0 = 1) with ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩ <;>
        (rw [ha0, hb0] at h2'; have ⟨hlo, hhi⟩ : -3 ≤ a₁ ∧ a₁ ≤ 3 := ⟨by nlinarith, by nlinarith⟩
         generalize ha1 : a₁ = k at hlo hhi h2'; interval_cases k <;> omega)
    refine ⟨?_, ?_, ?_⟩ <;> simp [coeff_eq_zero_of_natDegree_lt, hf2', hg2,
      hf2' ▸ hf.coeff_natDegree, hg2 ▸ hg.coeff_natDegree] at h0 h2 h3 ⊢ <;> linarith

private noncomputable def quarticMainSeq : ℕ → ℤ := (monicRecurrence quarticBiquadraticPoly).mkSol
  (vecInit quarticBiquadraticPoly_deg_monic.1 ![1, 2, 3, 4])

private noncomputable def quarticCompanionSeq : ℕ → ℤ :=
  (monicRecurrence quarticBiquadraticPoly).mkSol
    (vecInit quarticBiquadraticPoly_deg_monic.1 ![-1, -3, 7, 9])

private lemma tendsto_quarticCompanion_sub_sqrt6_mul : Tendsto
    (fun n ↦ (quarticCompanionSeq n : ℝ) - Real.sqrt 6 * (quarticMainSeq n : ℝ)) atTop (𝓝 0) := by
  let P := quarticBiquadraticPoly; let q : ℝ := 5 - 2 * Real.sqrt 6
  let u : ℕ → ℝ := fun n ↦ (quarticCompanionSeq n : ℝ) - Real.sqrt 6 * (quarticMainSeq n : ℝ)
  change Tendsto u atTop (𝓝 0); have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  let v : ℕ → ℝ := fun n ↦ u (n + 2) - q * u n; have hv_zero : ∀ n : ℕ, v n = 0 := fun n ↦ by
    induction n using Nat.strong_induction_on with | ind n ih =>
      rcases n with _ | _ | k <;> try
        (simp [v, u, q, quarticMainSeq, quarticCompanionSeq, mkSol_vecInit]; linarith [hs6])
      have hstep : ∀ w : Fin 4 → ℤ,
          let s := (monicRecurrence P).mkSol (vecInit quarticBiquadraticPoly_deg_monic.1 w)
          s (k + 4) = 10 * s (k + 2) - s k := fun w ↦ by
        have h1 := mkSol_apply_add_order quarticBiquadraticPoly_deg_monic.1 w k
        rw [Fin.sum_univ_four] at h1
        simp only [quarticBiquadraticPoly, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow,
          coeff_one] at h1; norm_num at h1; dsimp [P, quarticBiquadraticPoly]; linarith
      rw [show v (k + 2) = (5 + 2 * Real.sqrt 6) * v k by
        have haR := congrArg (Int.cast : ℤ → ℝ) (hstep ![1, 2, 3, 4])
        have hbR := congrArg (Int.cast : ℤ → ℝ) (hstep ![-1, -3, 7, 9])
        push_cast at haR hbR; simp only [v, q, u]; unfold quarticMainSeq quarticCompanionSeq
        dsimp only [P] at haR hbR; rw [hbR, haR]
        linear_combination (-4 * (((monicRecurrence P).mkSol
            (vecInit quarticBiquadraticPoly_deg_monic.1 ![-1, -3, 7, 9]) k : ℝ) - Real.sqrt 6 *
          ((monicRecurrence P).mkSol (vecInit quarticBiquadraticPoly_deg_monic.1 ![1, 2, 3, 4]) k :
            ℝ))) * hs6, ih k (by omega), mul_zero]
  have hq01 : 0 ≤ q ∧ q < 1 := by constructor <;> (dsimp [q]; nlinarith [hs6, Real.sqrt_nonneg 6])
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa only [zero_mul, Function.comp_def] using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      hq01.1 hq01.2).comp (tendsto_atTop_atTop.mpr fun M ↦ ⟨2 * M, fun n hn ↦ by
        simpa using Nat.div_le_div_right (c := 2) hn⟩)).mul_const (max |u 0| |u 1|)))
  rw [Real.norm_eq_abs]; induction n using Nat.strong_induction_on with | ind n ih =>
    rcases n with _ | _ | k <;> try simp
    rw [sub_eq_zero.mp (hv_zero k), show (k + 2) / 2 = k / 2 + 1 by omega, pow_succ', abs_mul,
      abs_of_nonneg hq01.1, mul_assoc]; exact mul_le_mul_of_nonneg_left (ih k (by omega)) hq01.1

private lemma quartic_mem_rat_add_sqrt6_of_tendsto {β : ℝ}
    (hβ : Tendsto (fun n ↦ Real.distInt (β * (quarticMainSeq n : ℝ))) atTop (𝓝 0)) :
    ∃ q₀ q₁ : ℚ, β = (q₀ : ℝ) + (q₁ : ℝ) * Real.sqrt 6 := by
  let P := quarticBiquadraticPoly
  let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ); let s3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)
  have hs2 : s2 ^ 2 = 2 := by dsimp [s2]; exact_mod_cast Real.sq_sqrt (by norm_num)
  have hs3 : s3 ^ 2 = 3 := by dsimp [s3]; exact_mod_cast Real.sq_sqrt (by norm_num)
  let rC : Fin 4 → ℂ := ![s2 + s3, -(s2 + s3), s3 - s2, -(s3 - s2)]
  have hsplitsC : P.map (algebraMap ℤ ℂ) = ∏ j : Fin 4, (X - C (rC j)) := by
    rw [Fin.prod_univ_four]; simp [rC, P, quarticBiquadraticPoly, map_sub, map_add]
    linear_combination
      (2 * X ^ 2 - C s2 ^ 2 + 4) * (by rw [← map_pow, hs2, C_ofNat] : C s2 ^ 2 = 2) +
      (2 * X ^ 2 - C s3 ^ 2 + 2 * C s2 ^ 2 - 3) * (by rw [← map_pow, hs3, C_ofNat] : C s3 ^ 2 = 3)
  have hr0_norm : 1 ≤ ‖rC 0‖ := by
    rw [show rC 0 = (((Real.sqrt 2 + Real.sqrt 3 : ℝ)) : ℂ) by dsimp [rC, s2, s3]; push_cast; rfl,
      Complex.norm_of_nonneg (by positivity)]
    linarith [Real.le_sqrt_of_sq_le (by norm_num : (1 : ℝ) ^ 2 ≤ 2), Real.sqrt_nonneg 3]
  obtain ⟨c, αK, σ_neg, hαK_map, hαK_neg, hσ_neg, hαK_lin⟩ :=
    exists_rat_coords_and_galois_of_tendsto_splitsC quarticBiquadraticPoly_deg_monic.2
      quarticBiquadraticPoly_irreducible_rat (by simp [quarticBiquadraticPoly, coeff_X_pow])
      quarticBiquadraticPoly_deg_monic.1 hsplitsC ((monicRecurrence P).is_sol_mkSol _)
      ⟨(0 : Fin 4), by dsimp [P]; rw [mkSol_vecInit _ _ 0 (by omega)]; norm_num⟩ 0 1 hr0_norm
      (by change 1 ≤ ‖-rC 0‖; rw [norm_neg]; exact hr0_norm) (fun j ↦ by
        let F := IntermediateField.adjoin ℚ ({rC 0} : Set ℂ)
        have hr0_F : rC 0 ∈ F := IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
        have hs2_F : s2 ∈ F := (show s2 = (rC 0 ^ 3 - 9 * rC 0) / 2 by
          dsimp [rC]; linear_combination (-(3 * s3 + s2) * hs2 - (3 * s2 + s3) * hs3) / 2) ▸
          div_mem (sub_mem (pow_mem hr0_F 3) (mul_mem (algebraMap_mem F 9) hr0_F))
            (algebraMap_mem F 2)
        have hs3_F : s3 ∈ F := (show s3 = rC 0 - s2 by dsimp [rC]; ring) ▸ sub_mem hr0_F hs2_F
        fin_cases j <;> dsimp <;> [exact hr0_F; exact neg_mem hr0_F; exact sub_mem hs3_F hs2_F;
          exact neg_mem (sub_mem hs3_F hs2_F)]) hβ
  have hβ_eq : (β : ℂ) = c 0 + c 1 * rC 0 + c 2 * rC 0 ^ 2 + c 3 * rC 0 ^ 3 := by
    rw [← hαK_map, hαK_lin, Fin.sum_univ_four]; simp [rC, add_assoc]
  have hσ_eq : (β : ℂ) = c 0 - c 1 * rC 0 + c 2 * rC 0 ^ 2 - c 3 * rC 0 ^ 3 := by
    have h1 := congrArg (algebraMap _ ℂ ∘ σ_neg) hαK_lin
    simp only [Function.comp_apply, hαK_neg, hαK_map, Fin.sum_univ_four, Fin.val_zero, Fin.val_one,
      Fin.val_two, show (3 : Fin 4).1 = 3 from rfl, map_add, map_mul, map_pow, map_ratCast,
      show algebraMap _ ℂ (σ_neg _) = -rC 0 from congrArg (algebraMap _ ℂ) hσ_neg] at h1
    linear_combination h1
  have hli := Fintype.linearIndependent_iff.mp (adjoinRoot_coords_and_linIndep
    quarticBiquadraticPoly_deg_monic.2 quarticBiquadraticPoly_irreducible_rat
    quarticBiquadraticPoly_deg_monic.1 (r₀ := rC 0)
    (by rw [hsplitsC, eval_prod]; exact prod_eq_zero (mem_univ (0 : Fin 4)) (by simp))).2
    ![0, 2 * c 1, 0, 2 * c 3] (by
      simp only [Fin.sum_univ_four, Rat.smul_def, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 4).1 = 3 from rfl]; dsimp [rC]; push_cast
      dsimp [rC] at hβ_eq hσ_eq; linear_combination hσ_eq - hβ_eq)
  refine ⟨c 0 + 5 * c 2, 2 * c 2, ?_⟩; have h1 := congrArg Complex.re hβ_eq
  have ⟨hc1, hc3⟩ : c 1 = 0 ∧ c 3 = 0 := ⟨by simpa using hli 1, by simpa using hli 3⟩
  rw [Complex.ofReal_re, hc1, hc3, show rC 0 ^ 2 = (5 : ℂ) + 2 * ((Real.sqrt 6 : ℝ) : ℂ) by
      dsimp [rC]; linear_combination hs2 + hs3 + 2 * (by
        dsimp [s2, s3]; norm_cast; rw [← Real.sqrt_mul (by norm_num)]; norm_num :
        s2 * s3 = ((Real.sqrt 6 : ℝ) : ℂ))] at h1
  simp only [Rat.cast_zero, zero_mul, add_zero, Complex.add_re, Complex.mul_re,
    Complex.ratCast_re, Complex.ratCast_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.ofReal_re, Complex.ofReal_im, sub_zero, mul_zero] at h1; push_cast; linarith

/-- **Example 8.4 (`arXiv:2206.00750v1`)**: For $a_0=1, a_1=2, a_2=3, a_3=4$ with
$a_{n+4} = 10 a_{n+2} - a_n$, $\|\beta a_n\| \to 0$ iff $\beta \in \mathbb{Z}[\sqrt{6}]$. -/
theorem example_quartic_biquadratic_recurrence (β : ℝ) :
    Tendsto (fun n ↦ Real.distInt (β * (((monicRecurrence quarticBiquadraticPoly).mkSol
        (fun i ↦ (![(1 : ℤ), 2, 3, 4] : Fin 4 → ℤ)
          ⟨i.1, by simpa [quarticBiquadraticPoly_deg_monic.1] using i.2⟩) n : ℤ) : ℝ)))
      atTop (𝓝 0) ↔ ∃ u v : ℤ, β = (u : ℝ) + (v : ℝ) * Real.sqrt 6 :=
  tendsto_distToInt_iff_int_comb_of_rat_comb (by rw [quarticBiquadraticPoly_deg_monic.1]; norm_num)
    (Or.inl (by simp [quarticBiquadraticPoly])) ((monicRecurrence _).is_sol_mkSol _)
    ((monicRecurrence _).is_sol_mkSol _) quartic_mem_rat_add_sqrt6_of_tendsto
    tendsto_quarticCompanion_sub_sqrt6_mul (n₀ := 0) (n₁ := 1) (Or.inr (by
      have h1 := mkSol_vecInit quarticBiquadraticPoly_deg_monic.1 ![(1 : ℤ), 2, 3, 4]
      have h2 := mkSol_vecInit quarticBiquadraticPoly_deg_monic.1 ![-1, -3, 7, 9]
      change quarticMainSeq 0 * quarticCompanionSeq 1 -
        quarticMainSeq 1 * quarticCompanionSeq 0 = -1
      unfold quarticMainSeq quarticCompanionSeq
      rw [h1 0 (by omega), h1 1 (by omega), h2 1 (by omega), h2 0 (by omega)]; norm_num))

end Papers.arxiv_2206_00750
