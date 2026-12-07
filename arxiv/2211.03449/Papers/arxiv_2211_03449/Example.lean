module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Ali Sedaghat, Ali Bereyhi, Saba
   Asaad, Ralf R. Mueller, "How to Coordinate Edge Devices for Over-the-Air Federated
   Learning?", arXiv:2211.03449 (v2), https://arxiv.org/abs/2211.03449. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03449.Defs
public import Papers.arxiv_2211_03449.MMSESubset
public import Papers.arxiv_2211_03449.StochasticModel
public import Papers.arxiv_2211_03449.ZF

/-!
# Example 1 and Non-Degenerate Joint Non-Vacuity Witnesses

Explicit verification of Example 1 (`exp1`) from `CoordinationOTAFL.tex` (`L = 4` devices,
`N = 5` antennas, `φ_ℓ = 0.25`, `P = 1`), classifying all 15 nonempty device subsets for
zero-forcing (ZF) feasibility, identifying the optimal two-device subset `{1, 4}` (0-based
`{0, 3}`), and proving the index-swap bijection (`1 ↔ 4`) onto the subsets in `Drawing1.pdf`,
together with concrete `N = 2, L = 2` joint non-vacuity witnesses for `th1_zf_closed_form`,
`mmse_1_closed_form`, `lemm_ZF_2_card_ge_two`, and the stochastic aggregation model.

## Main declarations

* `Papers.«arxiv-2211.03449».ex1H`, `Papers.«arxiv-2211.03449».ex1Phi`,
  `Papers.«arxiv-2211.03449».ex1P`: channel matrix, target weights, and power budget of
  Example 1.
* `Papers.«arxiv-2211.03449».linearIndependent_ex1H`: linear independence of the four channel
  columns in `ℂ^5`.
* `Papers.«arxiv-2211.03449».ex1_zfSubsetReceiver_isZFFeasible_iff`: complete classification of
  ZF feasibility across all 15 nonempty subsets of `Fin 4` (7 feasible, 8 infeasible).
* `Papers.«arxiv-2211.03449».ex1_pair03_norm_sq_lt_pair13`,
  `Papers.«arxiv-2211.03449».ex1_pair03_norm_sq_lt_pair23`,
  `Papers.«arxiv-2211.03449».ex1_pair03_strictly_minimal_among_feasible`: strict minimal-norm
  optimality of `{0, 3}` (`{1, 4}`).
* `Papers.«arxiv-2211.03449».ex1_swap03_maps_feasible_to_drawing1`: bijection under `1 ↔ 4`
  onto the 7 subsets shown in `Drawing1.pdf`.
* `Papers.«arxiv-2211.03449».witness_th1_zf_closed_form`,
  `Papers.«arxiv-2211.03449».witness_mmse_1_closed_form`,
  `Papers.«arxiv-2211.03449».witness_lemm_ZF_2_card_ge_two`,
  `Papers.«arxiv-2211.03449».witness_stochastic_aggrError`: concrete `N = 2, L = 2` joint
  non-vacuity witnesses.

## Source correspondence

Corresponds to `CoordinationOTAFL.tex` (`arXiv:2211.03449v2`),
Section IV (`exp1`, `fig_tree` / `Drawing1.pdf`), and Sections II–VI (`th1`, `mmse_1`,
`lemm_ZF_2`, `eq:Aggr_Err1`), proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2211_03449

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder InnerProductSpace ENNReal

section Example1Definitions

/-- Rational entries of the `5 × 4` channel matrix `H` from Example 1 (`exp1`). -/
@[expose] def ex1Rat : Fin 4 → Fin 5 → ℚ
  | 0, 0 => 30 / 100 | 0, 1 => -55 / 100 | 0, 2 => 32 / 100
  | 0, 3 => 72 / 100 | 0, 4 => 21 / 100
  | 1, 0 => 46 / 100 | 1, 1 => 32 / 100  | 1, 2 => -14 / 100
  | 1, 3 => 13 / 100 | 1, 4 => -36 / 100
  | 2, 0 => 39 / 100 | 2, 1 => -52 / 100 | 2, 2 => -48 / 100
  | 2, 3 => -37 / 100 | 2, 4 => -132 / 100
  | 3, 0 => 19 / 100 | 3, 1 => 4 / 100   | 3, 2 => -11 / 100
  | 3, 3 => 18 / 100 | 3, 4 => -23 / 100

/-- Channel vectors `h_1, …, h_4 ∈ ℂ^5` from Example 1 (`exp1`). -/
@[expose] noncomputable def ex1H (ℓ : Fin 4) : EuclideanSpace ℂ (Fin 5) :=
  WithLp.toLp 2 (fun i ↦ (ex1Rat ℓ i : ℂ))

lemma ex1H_def : ex1H = fun ℓ ↦ WithLp.toLp 2 (fun i ↦ (ex1Rat ℓ i : ℂ)) := rfl

@[simp]
lemma ex1H_apply (ℓ : Fin 4) (i : Fin 5) : ex1H ℓ i = (ex1Rat ℓ i : ℂ) := rfl

/-- Target aggregation weights `φ_ℓ = 0.25` in Example 1 (`exp1`). -/
@[expose] noncomputable def ex1Phi : Fin 4 → ℂ := fun _ ↦ (1 / 4 : ℂ)

lemma ex1Phi_def : ex1Phi = fun _ ↦ (1 / 4 : ℂ) := rfl

@[simp]
lemma ex1Phi_apply (ℓ : Fin 4) : ex1Phi ℓ = (1 / 4 : ℂ) := rfl

/-- Maximum transmit power `P = 1` in Example 1 (`exp1`). -/
@[expose] def ex1P : ℝ := 1

lemma ex1P_def : ex1P = 1 := rfl

/-- Linear independence of the four channel vectors `ex1H` in `ℂ^5`. -/
theorem linearIndependent_ex1H : LinearIndependent ℂ ex1H := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hcoord : ∀ i : Fin 5,
      ex1H 0 i * g 0 + ex1H 1 i * g 1 + ex1H 2 i * g 2 + ex1H 3 i * g 3 = 0 := by
    intro i
    have hi := congrFun (congrArg WithLp.ofLp hg) i
    simpa [Fin.sum_univ_four, mul_comm] using hi
  have eq0 := hcoord 0
  have eq1 := hcoord 1
  have eq2 := hcoord 2
  have eq3 := hcoord 3
  simp only [ex1H_apply, ex1Rat] at eq0 eq1 eq2 eq3
  push_cast at eq0 eq1 eq2 eq3
  intro ℓ
  fin_cases ℓ
  · change g 0 = 0
    linear_combination (1392400 / 1809577 : ℂ) * eq0 + (-1083900 / 1809577 : ℂ) * eq1 +
      (2211200 / 1809577 : ℂ) * eq2 + (122400 / 1809577 : ℂ) * eq3
  · change g 1 = 0
    linear_combination (714900 / 258511 : ℂ) * eq0 + (690200 / 775533 : ℂ) * eq1 +
      (1942900 / 775533 : ℂ) * eq2 + (-1229900 / 775533 : ℂ) * eq3
  · change g 2 = 0
    linear_combination (1069500 / 1809577 : ℂ) * eq0 + (-3914200 / 5428731 : ℂ) * eq1 +
      (-1714700 / 5428731 : ℂ) * eq2 + (-3564800 / 5428731 : ℂ) * eq3
  · change g 3 = 0
    linear_combination (-6985400 / 1809577 : ℂ) * eq0 + (1471600 / 5428731 : ℂ) * eq1 +
      (-39881500 / 5428731 : ℂ) * eq2 + (27581000 / 5428731 : ℂ) * eq3

private lemma linearIndependent_ex1H_sub (S : Finset (Fin 4)) :
    LinearIndependent ℂ (fun x : S ↦ ex1H x.1) :=
  linearIndependent_ex1H.comp (fun x : S ↦ x.1) Subtype.val_injective

end Example1Definitions

section Example1SubsetClassification

private lemma zfSubsetReceiver_eq_of_mem_span {N L : ℕ}
    {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ} {P : ℝ}
    {S : Finset (Fin L)} (hli : LinearIndependent ℂ (fun x : S ↦ h x.1)) (hP : 0 < P)
    (w : S → ℂ)
    (heq : ∀ ℓ : S,
      bilinearPair (∑ j : S, w j • conjVec (h j.1)) (h ℓ.1) * (Real.sqrt P : ℂ) = phi ℓ.1) :
    zfSubsetReceiver h phi P S = ∑ j : S, w j • conjVec (h j.1) := by
  let m : EuclideanSpace ℂ (Fin N) := ∑ j : S, w j • conjVec (h j.1)
  let mStar : EuclideanSpace ℂ (Fin N) := zfSubsetReceiver h phi P S
  have hsub := (lemFeasibleZF_subproblem (phi := phi) hli (fun _ ↦ norm_one) hP).1
  simp only [mul_one, ← zfSubsetReceiver_def] at hsub
  have hsqrt_ne : (Real.sqrt P : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.2 hP))
  have hdiff_bil : ∀ ℓ : S, bilinearPair (m - mStar) (h ℓ.1) = 0 := fun ℓ ↦ by
    rw [bilinearPair_sub_left, sub_eq_zero]
    exact mul_right_cancel₀ hsqrt_ne ((heq ℓ).trans (hsub ℓ).symm)
  let K : Submodule ℂ (EuclideanSpace ℂ (Fin N)) :=
    Submodule.span ℂ (Set.range fun j : S ↦ conjVec (h j.1))
  have hm_mem : m ∈ K :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hmStar_mem : mStar ∈ K := by
    dsimp [mStar]
    rw [zfSubsetReceiver_def, subsetReceiver_def]
    have hzero : gramConj h S + ((0 : ℝ) : ℂ) • (1 : Matrix S S ℂ) = gramConj h S := by
      rw [Complex.ofReal_zero, zero_smul, add_zero]
    rw [hzero]
    let v : S → ℂ := (gramConj h S)⁻¹ *ᵥ fun ℓ : S ↦ star (1 : ℂ) * phi ℓ.1
    have hvec :
        WithLp.toLp 2
            (((1 / (Real.sqrt P : ℂ))) • (((subChannelMatrix h S).map star) *ᵥ v)) =
          ∑ j : S, ((1 / (Real.sqrt P : ℂ)) * v j) • conjVec (h j.1) := by
      ext i
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply,
        subChannelMatrix_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
        conjVec_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hvec]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hdiff_ortho : m - mStar ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    intro x hx
    refine Submodule.span_induction ?_ (by simp) (fun y z _ _ hy hz ↦ ?_) (fun c y _ hy ↦ ?_) hx
    · rintro _ ⟨ℓ, rfl⟩
      rw [← bilinearPair_eq_inner_conjVec_right, hdiff_bil ℓ]
    · rw [inner_add_left, hy, hz, add_zero]
    · rw [inner_smul_left, hy, mul_zero]
  have hinner : ⟪m - mStar, m - mStar⟫_ℂ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (K.sub_mem hm_mem hmStar_mem) hdiff_ortho
  have hzero : m - mStar = 0 := inner_self_eq_zero.mp hinner
  exact (sub_eq_zero.mp hzero).symm

private lemma conjVec_ex1H (ℓ : Fin 4) : conjVec (ex1H ℓ) = ex1H ℓ := by
  ext i
  rw [conjVec_apply, ex1H_apply, Complex.star_def, map_ratCast]

private lemma ex1_dot (ℓ₁ ℓ₂ : Fin 4) :
    bilinearPair (ex1H ℓ₁) (ex1H ℓ₂) =
      ((ex1Rat ℓ₁ 0 * ex1Rat ℓ₂ 0 + ex1Rat ℓ₁ 1 * ex1Rat ℓ₂ 1 +
        ex1Rat ℓ₁ 2 * ex1Rat ℓ₂ 2 + ex1Rat ℓ₁ 3 * ex1Rat ℓ₂ 3 +
        ex1Rat ℓ₁ 4 * ex1Rat ℓ₂ 4 : ℚ) : ℂ) := by
  simp only [bilinearPair_def, Fin.sum_univ_five, ex1H_apply]
  push_cast
  ring

private lemma ex1_zfSubsetReceiver_eq_of_coeffs (S : Finset (Fin 4)) (w : Fin 4 → ℂ)
    (heq : ∀ ℓ ∈ S, bilinearPair (∑ j ∈ S, w j • ex1H j) (ex1H ℓ) = (1 / 4 : ℂ)) :
    zfSubsetReceiver ex1H ex1Phi ex1P S = ∑ j ∈ S, w j • ex1H j := by
  have hsum : ∑ j : S, w j.1 • conjVec (ex1H j.1) = ∑ j ∈ S, w j • ex1H j := by
    simp_rw [conjVec_ex1H]
    exact Finset.sum_coe_sort S fun j ↦ w j • ex1H j
  have h := zfSubsetReceiver_eq_of_mem_span (phi := ex1Phi) (P := ex1P)
    (linearIndependent_ex1H_sub S) (by norm_num [ex1P_def]) (fun j : S ↦ w j.1) (fun ℓ ↦ by
      rw [hsum, ex1P_def, Real.sqrt_one, Complex.ofReal_one, mul_one, ex1Phi_apply]
      exact heq ℓ.1 ℓ.2)
  rwa [hsum] at h

private lemma ex1_infeasible_any_b_of_lt {S : Finset (Fin 4)} {ℓ : Fin 4}
    (hlt : ‖bilinearPair (zfSubsetReceiver ex1H ex1Phi ex1P S) (ex1H ℓ)‖ < 1 / 4)
    (b : Fin 4 → ℂ) :
    ¬ IsZFFeasible ex1H ex1Phi ex1P (zfSubsetReceiver ex1H ex1Phi ex1P S) b := by
  rw [isZFFeasible_iff, powerFeasible_iff]
  rintro ⟨hpow, hzf⟩
  have heq := congrArg norm (hzf ℓ)
  rw [norm_mul, ex1Phi_apply] at heq
  norm_num at heq
  have hb_le : ‖b ℓ‖ ≤ 1 := by
    have hb2 := hpow ℓ
    rw [ex1P_def] at hb2
    nlinarith [norm_nonneg (b ℓ)]
  nlinarith [norm_nonneg (b ℓ),
    norm_nonneg (bilinearPair (zfSubsetReceiver ex1H ex1Phi ex1P S) (ex1H ℓ))]

private lemma ex1_feasible_of_ge {S : Finset (Fin 4)}
    (hge : ∀ ℓ ∉ S, (1 / 4 : ℝ) ≤ ‖bilinearPair (zfSubsetReceiver ex1H ex1Phi ex1P S) (ex1H ℓ)‖) :
    IsZFFeasible ex1H ex1Phi ex1P (zfSubsetReceiver ex1H ex1Phi ex1P S)
      (zfSubsetScaling ex1H ex1Phi ex1P S (fun _ ↦ 1)) := by
  rw [zfSubsetReceiver_isZFFeasible_iff (linearIndependent_ex1H_sub S) (by norm_num [ex1P_def])]
  intro ℓ hℓ
  have h := hge ℓ hℓ
  rw [ex1P_def] at h ⊢
  rw [ex1Phi_apply]
  norm_num
  nlinarith

-- Explicit receiver formulas for all 15 nonempty subsets of `Fin 4`.

private lemma ex1_rx_0 :
    zfSubsetReceiver ex1H ex1Phi ex1P ({0} : Finset (Fin 4)) =
      ((1250 / 5287 : ℚ) : ℂ) • ex1H 0 := by
  have h := ex1_zfSubsetReceiver_eq_of_coeffs ({0} : Finset (Fin 4))
    ![((1250 / 5287 : ℚ) : ℂ), 0, 0, 0] (fun ℓ hℓ ↦ by
      simp only [Finset.mem_singleton] at hℓ
      subst hℓ
      simp only [Finset.sum_singleton, bilinearPair_smul_left, ex1_dot, ex1Rat]
      norm_num)
  simpa using h

private lemma ex1_rx_1 :
    zfSubsetReceiver ex1H ex1Phi ex1P ({1} : Finset (Fin 4)) =
      ((2500 / 4801 : ℚ) : ℂ) • ex1H 1 := by
  have h := ex1_zfSubsetReceiver_eq_of_coeffs ({1} : Finset (Fin 4))
    ![0, ((2500 / 4801 : ℚ) : ℂ), 0, 0] (fun ℓ hℓ ↦ by
      simp only [Finset.mem_singleton] at hℓ
      subst hℓ
      simp only [Finset.sum_singleton, bilinearPair_smul_left, ex1_dot, ex1Rat]
      norm_num)
  simpa using h

private lemma ex1_rx_2 :
    zfSubsetReceiver ex1H ex1Phi ex1P ({2} : Finset (Fin 4)) =
      ((1250 / 12661 : ℚ) : ℂ) • ex1H 2 := by
  have h := ex1_zfSubsetReceiver_eq_of_coeffs ({2} : Finset (Fin 4))
    ![0, 0, ((1250 / 12661 : ℚ) : ℂ), 0] (fun ℓ hℓ ↦ by
      simp only [Finset.mem_singleton] at hℓ
      subst hℓ
      simp only [Finset.sum_singleton, bilinearPair_smul_left, ex1_dot, ex1Rat]
      norm_num)
  simpa using h

private lemma ex1_rx_3 :
    zfSubsetReceiver ex1H ex1Phi ex1P ({3} : Finset (Fin 4)) =
      ((2500 / 1351 : ℚ) : ℂ) • ex1H 3 := by
  have h := ex1_zfSubsetReceiver_eq_of_coeffs ({3} : Finset (Fin 4))
    ![0, 0, 0, ((2500 / 1351 : ℚ) : ℂ)] (fun ℓ hℓ ↦ by
      simp only [Finset.mem_singleton] at hℓ
      subst hℓ
      simp only [Finset.sum_singleton, bilinearPair_smul_left, ex1_dot, ex1Rat]
      norm_num)
  simpa using h

private lemma ex1_rx_01 :
    zfSubsetReceiver ex1H ex1Phi ex1P ({0, 1} : Finset (Fin 4)) =
      ((1362250 / 5034587 : ℚ) : ℂ) • ex1H 0 +
        ((2805500 / 5034587 : ℚ) : ℂ) • ex1H 1 := by
  have h := ex1_zfSubsetReceiver_eq_of_coeffs ({0, 1} : Finset (Fin 4))
    ![((1362250 / 5034587 : ℚ) : ℂ), ((2805500 / 5034587 : ℚ) : ℂ), 0, 0] (fun ℓ hℓ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
      rcases hℓ with rfl | rfl <;>
        (simp only [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1), bilinearPair_add_left,
          bilinearPair_smul_left, ex1_dot, ex1Rat];
         norm_num))
  simpa [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1)] using h

private lemma ex1_rx_02 :
    zfSubsetReceiver ex1H ex1Phi ex1P ({0, 2} : Finset (Fin 4)) =
      ((8832500 / 32387433 : ℚ) : ℂ) • ex1H 0 +
        ((4223750 / 32387433 : ℚ) : ℂ) • ex1H 2 := by
  have h := ex1_zfSubsetReceiver_eq_of_coeffs ({0, 2} : Finset (Fin 4))
    ![((8832500 / 32387433 : ℚ) : ℂ), 0, ((4223750 / 32387433 : ℚ) : ℂ), 0] (fun ℓ hℓ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
      rcases hℓ with rfl | rfl <;>
        (simp only [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2), bilinearPair_add_left,
          bilinearPair_smul_left, ex1_dot, ex1Rat];
         norm_num))
  simpa [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2)] using h

private lemma ex1_rx_03 :
    zfSubsetReceiver ex1H ex1Phi ex1P ({0, 3} : Finset (Fin 4)) =
      ((1350000 / 13627753 : ℚ) : ℂ) • ex1H 0 +
        ((24407500 / 13627753 : ℚ) : ℂ) • ex1H 3 := by
  have h := ex1_zfSubsetReceiver_eq_of_coeffs ({0, 3} : Finset (Fin 4))
    ![((1350000 / 13627753 : ℚ) : ℂ), 0, 0, ((24407500 / 13627753 : ℚ) : ℂ)] (fun ℓ hℓ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
      rcases hℓ with rfl | rfl <;>
        (simp only [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 3), bilinearPair_add_left,
          bilinearPair_smul_left, ex1_dot, ex1Rat];
         norm_num))
  simpa [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 3)] using h

private lemma ex1_rx_12 :
    zfSubsetReceiver ex1H ex1Phi ex1P ({1, 2} : Finset (Fin 4)) =
      ((50622500 / 95835593 : ℚ) : ℂ) • ex1H 1 +
        ((-680000 / 95835593 : ℚ) : ℂ) • ex1H 2 := by
  have h := ex1_zfSubsetReceiver_eq_of_coeffs ({1, 2} : Finset (Fin 4))
    ![0, ((50622500 / 95835593 : ℚ) : ℂ), ((-680000 / 95835593 : ℚ) : ℂ), 0] (fun ℓ hℓ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
      rcases hℓ with rfl | rfl <;>
        (simp only [Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2), bilinearPair_add_left,
          bilinearPair_smul_left, ex1_dot, ex1Rat];
         norm_num))
  simpa [Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)] using h

private lemma ex1_rx_13 :
    zfSubsetReceiver ex1H ex1Phi ex1P ({1, 3} : Finset (Fin 4)) =
      ((-722500 / 522209 : ℚ) : ℂ) • ex1H 1 +
        ((2152500 / 522209 : ℚ) : ℂ) • ex1H 3 := by
  have h := ex1_zfSubsetReceiver_eq_of_coeffs ({1, 3} : Finset (Fin 4))
    ![0, ((-722500 / 522209 : ℚ) : ℂ), 0, ((2152500 / 522209 : ℚ) : ℂ)] (fun ℓ hℓ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
      rcases hℓ with rfl | rfl <;>
        (simp only [Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3), bilinearPair_add_left,
          bilinearPair_smul_left, ex1_dot, ex1Rat];
         norm_num))
  simpa [Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3)] using h

private lemma ex1_rx_23 :
    zfSubsetReceiver ex1H ex1Phi ex1P ({2, 3} : Finset (Fin 4)) =
      ((-5200000 / 22438261 : ℚ) : ℂ) • ex1H 2 +
        ((54727500 / 22438261 : ℚ) : ℂ) • ex1H 3 := by
  have h := ex1_zfSubsetReceiver_eq_of_coeffs ({2, 3} : Finset (Fin 4))
    ![0, 0, ((-5200000 / 22438261 : ℚ) : ℂ), ((54727500 / 22438261 : ℚ) : ℂ)] (fun ℓ hℓ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
      rcases hℓ with rfl | rfl <;>
        (simp only [Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3), bilinearPair_add_left,
          bilinearPair_smul_left, ex1_dot, ex1Rat];
         norm_num))
  simpa [Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)] using h

private lemma ex1_rx_012 :
    zfSubsetReceiver ex1H ex1Phi ex1P ({0, 1, 2} : Finset (Fin 4)) =
      ((135195901250 / 490260422733 : ℚ) : ℂ) • ex1H 0 +
        ((87019945000 / 163420140911 : ℚ) : ℂ) • ex1H 1 +
        ((11809527500 / 490260422733 : ℚ) : ℂ) • ex1H 2 := by
  have h := ex1_zfSubsetReceiver_eq_of_coeffs ({0, 1, 2} : Finset (Fin 4))
    ![((135195901250 / 490260422733 : ℚ) : ℂ), ((87019945000 / 163420140911 : ℚ) : ℂ),
      ((11809527500 / 490260422733 : ℚ) : ℂ), 0] (fun ℓ hℓ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
      rcases hℓ with rfl | rfl | rfl <;>
        (simp only [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
          Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2), bilinearPair_add_left,
          bilinearPair_smul_left, ex1_dot, ex1Rat];
         norm_num))
  simpa [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
    Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2), add_assoc] using h

private lemma ex1_rx_013 :
    zfSubsetReceiver ex1H ex1Phi ex1P ({0, 1, 3} : Finset (Fin 4)) =
      ((-545001000 / 2101852573 : ℚ) : ℂ) • ex1H 0 +
        ((-3838330500 / 2101852573 : ℚ) : ℂ) • ex1H 1 +
        ((10518167500 / 2101852573 : ℚ) : ℂ) • ex1H 3 := by
  have h := ex1_zfSubsetReceiver_eq_of_coeffs ({0, 1, 3} : Finset (Fin 4))
    ![((-545001000 / 2101852573 : ℚ) : ℂ), ((-3838330500 / 2101852573 : ℚ) : ℂ),
      0, ((10518167500 / 2101852573 : ℚ) : ℂ)] (fun ℓ hℓ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
      rcases hℓ with rfl | rfl | rfl <;>
        (simp only [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4))),
          Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3), bilinearPair_add_left,
          bilinearPair_smul_left, ex1_dot, ex1Rat];
         norm_num))
  simpa [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4))),
    Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3), add_assoc] using h

private lemma ex1_rx_023 :
    zfSubsetReceiver ex1H ex1Phi ex1P ({0, 2, 3} : Finset (Fin 4)) =
      ((-896687500 / 48135373161 : ℚ) : ℂ) • ex1H 0 +
        ((-11425262500 / 48135373161 : ℚ) : ℂ) • ex1H 2 +
        ((39542492500 / 16045124387 : ℚ) : ℂ) • ex1H 3 := by
  have h := ex1_zfSubsetReceiver_eq_of_coeffs ({0, 2, 3} : Finset (Fin 4))
    ![((-896687500 / 48135373161 : ℚ) : ℂ), 0, ((-11425262500 / 48135373161 : ℚ) : ℂ),
      ((39542492500 / 16045124387 : ℚ) : ℂ)] (fun ℓ hℓ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
      rcases hℓ with rfl | rfl | rfl <;>
        (simp only [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
          Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3), bilinearPair_add_left,
          bilinearPair_smul_left, ex1_dot, ex1Rat];
         norm_num))
  simpa [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3), add_assoc] using h

private lemma ex1_rx_123 :
    zfSubsetReceiver ex1H ex1Phi ex1P ({1, 2, 3} : Finset (Fin 4)) =
      ((-19455171250 / 12798054361 : ℚ) : ℂ) • ex1H 1 +
        ((-3621693750 / 12798054361 : ℚ) : ℂ) • ex1H 2 +
        ((64820678750 / 12798054361 : ℚ) : ℂ) • ex1H 3 := by
  have h := ex1_zfSubsetReceiver_eq_of_coeffs ({1, 2, 3} : Finset (Fin 4))
    ![0, ((-19455171250 / 12798054361 : ℚ) : ℂ), ((-3621693750 / 12798054361 : ℚ) : ℂ),
      ((64820678750 / 12798054361 : ℚ) : ℂ)] (fun ℓ hℓ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
      rcases hℓ with rfl | rfl | rfl <;>
        (simp only [Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
          Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3), bilinearPair_add_left,
          bilinearPair_smul_left, ex1_dot, ex1Rat];
         norm_num))
  simpa [Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3), add_assoc] using h

/-- The 7 ZF-feasible subsets of `Fin 4` in Example 1 (0-based indices for `{1,2,3,4}`,
`{1,2,4}`, `{1,3,4}`, `{2,3,4}`, `{1,4}`, `{2,4}`, `{3,4}`). -/
@[expose] def ex1FeasibleSubsets : Finset (Finset (Fin 4)) :=
  {({0, 1, 2, 3} : Finset (Fin 4)), {0, 1, 3}, {0, 2, 3}, {1, 2, 3},
    {0, 3}, {1, 3}, {2, 3}}

/-- The 8 ZF-infeasible nonempty subsets of `Fin 4` in Example 1 (0-based indices for
`{1,2,3}`, `{1,2}`, `{1,3}`, `{2,3}`, `{1}`, `{2}`, `{3}`, `{4}`). -/
@[expose] def ex1InfeasibleSubsets : Finset (Finset (Fin 4)) :=
  {({0, 1, 2} : Finset (Fin 4)), {0, 1}, {0, 2}, {1, 2},
    {0}, {1}, {2}, {3}}

/-- Feasibility of all 7 ZF-feasible subsets in Example 1 (`exp1`). -/
theorem ex1_feasible_of_mem {S : Finset (Fin 4)} (hS : S ∈ ex1FeasibleSubsets) :
    IsZFFeasible ex1H ex1Phi ex1P (zfSubsetReceiver ex1H ex1Phi ex1P S)
      (zfSubsetScaling ex1H ex1Phi ex1P S (fun _ ↦ 1)) := by
  simp only [ex1FeasibleSubsets, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have huniv : ({0, 1, 2, 3} : Finset (Fin 4)) = Finset.univ := by
      ext i; fin_cases i <;> simp
    have hscale :
        zfSubsetScaling ex1H ex1Phi ex1P Finset.univ (fun _ ↦ 1) =
          fun _ ↦ (Real.sqrt ex1P : ℂ) := by
      ext ℓ; simp
    rw [huniv, hscale]
    exact zf_univ_isZFFeasible ex1Phi linearIndependent_ex1H (by norm_num [ex1P_def])
  · refine ex1_feasible_of_ge fun ℓ hℓ ↦ ?_
    have h2 : ℓ = 2 := by fin_cases ℓ <;> simp_all
    subst h2
    rw [ex1_rx_013]
    simp only [bilinearPair_add_left, bilinearPair_smul_left, ex1_dot, ex1Rat]
    push_cast
    norm_num
  · refine ex1_feasible_of_ge fun ℓ hℓ ↦ ?_
    have h1 : ℓ = 1 := by fin_cases ℓ <;> simp_all
    subst h1
    rw [ex1_rx_023]
    simp only [bilinearPair_add_left, bilinearPair_smul_left, ex1_dot, ex1Rat]
    push_cast
    norm_num
  · refine ex1_feasible_of_ge fun ℓ hℓ ↦ ?_
    have h0 : ℓ = 0 := by fin_cases ℓ <;> simp_all
    subst h0
    rw [ex1_rx_123]
    simp only [bilinearPair_add_left, bilinearPair_smul_left, ex1_dot, ex1Rat]
    push_cast
    norm_num
  · refine ex1_feasible_of_ge fun ℓ hℓ ↦ ?_
    have h12 : ℓ = 1 ∨ ℓ = 2 := by
      fin_cases ℓ <;> simp_all [Fin.ext_iff]
    rw [ex1_rx_03]
    rcases h12 with rfl | rfl <;>
      (simp only [bilinearPair_add_left, bilinearPair_smul_left, ex1_dot, ex1Rat];
       push_cast;
       norm_num)
  · refine ex1_feasible_of_ge fun ℓ hℓ ↦ ?_
    have h02 : ℓ = 0 ∨ ℓ = 2 := by
      fin_cases ℓ <;> simp_all [Fin.ext_iff]
    rw [ex1_rx_13]
    rcases h02 with rfl | rfl <;>
      (simp only [bilinearPair_add_left, bilinearPair_smul_left, ex1_dot, ex1Rat];
       push_cast;
       norm_num)
  · refine ex1_feasible_of_ge fun ℓ hℓ ↦ ?_
    have h01 : ℓ = 0 ∨ ℓ = 1 := by
      fin_cases ℓ <;> simp_all [Fin.ext_iff]
    rw [ex1_rx_23]
    rcases h01 with rfl | rfl <;>
      (simp only [bilinearPair_add_left, bilinearPair_smul_left, ex1_dot, ex1Rat];
       push_cast;
       norm_num)

/-- Infeasibility of all 8 ZF-infeasible nonempty subsets in Example 1 (`exp1`), for every
transmit scaling vector `b` paired with `zfSubsetReceiver ex1H ex1Phi ex1P S`. -/
theorem ex1_infeasible_any_b_of_mem {S : Finset (Fin 4)} (hS : S ∈ ex1InfeasibleSubsets)
    (b : Fin 4 → ℂ) :
    ¬ IsZFFeasible ex1H ex1Phi ex1P (zfSubsetReceiver ex1H ex1Phi ex1P S) b := by
  simp only [ex1InfeasibleSubsets, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ex1_infeasible_any_b_of_lt (ℓ := 3) ?_ b
    rw [ex1_rx_012]
    simp only [bilinearPair_add_left, bilinearPair_smul_left, ex1_dot, ex1Rat]
    push_cast
    norm_num
  · refine ex1_infeasible_any_b_of_lt (ℓ := 2) ?_ b
    rw [ex1_rx_01]
    simp only [bilinearPair_add_left, bilinearPair_smul_left, ex1_dot, ex1Rat]
    push_cast
    norm_num
  · refine ex1_infeasible_any_b_of_lt (ℓ := 1) ?_ b
    rw [ex1_rx_02]
    simp only [bilinearPair_add_left, bilinearPair_smul_left, ex1_dot, ex1Rat]
    push_cast
    norm_num
  · refine ex1_infeasible_any_b_of_lt (ℓ := 0) ?_ b
    rw [ex1_rx_12]
    simp only [bilinearPair_add_left, bilinearPair_smul_left, ex1_dot, ex1Rat]
    push_cast
    norm_num
  · refine ex1_infeasible_any_b_of_lt (ℓ := 1) ?_ b
    rw [ex1_rx_0]
    simp only [bilinearPair_smul_left, ex1_dot, ex1Rat]
    push_cast
    norm_num
  · refine ex1_infeasible_any_b_of_lt (ℓ := 0) ?_ b
    rw [ex1_rx_1]
    simp only [bilinearPair_smul_left, ex1_dot, ex1Rat]
    push_cast
    norm_num
  · refine ex1_infeasible_any_b_of_lt (ℓ := 0) ?_ b
    rw [ex1_rx_2]
    simp only [bilinearPair_smul_left, ex1_dot, ex1Rat]
    push_cast
    norm_num
  · refine ex1_infeasible_any_b_of_lt (ℓ := 0) ?_ b
    rw [ex1_rx_3]
    simp only [bilinearPair_smul_left, ex1_dot, ex1Rat]
    push_cast
    norm_num

private lemma ex1_subset_dichotomy :
    ∀ S : Finset (Fin 4), S.Nonempty →
      S ∈ ex1FeasibleSubsets ∨ S ∈ ex1InfeasibleSubsets := by
  decide

/-- Complete classification of ZF feasibility across all 15 nonempty subsets of `Fin 4`
in Example 1 (`exp1`). -/
theorem ex1_zfSubsetReceiver_isZFFeasible_iff (S : Finset (Fin 4)) (hS : S.Nonempty) :
    IsZFFeasible ex1H ex1Phi ex1P (zfSubsetReceiver ex1H ex1Phi ex1P S)
      (zfSubsetScaling ex1H ex1Phi ex1P S (fun _ ↦ 1)) ↔
      S ∈ ex1FeasibleSubsets := by
  refine ⟨fun hfeas ↦ ?_, ex1_feasible_of_mem⟩
  by_contra hnot
  exact ex1_infeasible_any_b_of_mem ((ex1_subset_dichotomy S hS).resolve_left hnot) _ hfeas

end Example1SubsetClassification

section Example1NormsAndPermutation

private lemma ex1_norm_sq_03 :
    ‖zfSubsetReceiver ex1H ex1Phi ex1P ({0, 3} : Finset (Fin 4))‖ ^ 2 =
      6439375 / 13627753 := by
  rw [ex1_rx_03, EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ex1H_apply, ex1Rat]
  push_cast
  norm_num

private lemma ex1_norm_sq_13 :
    ‖zfSubsetReceiver ex1H ex1Phi ex1P ({1, 3} : Finset (Fin 4))‖ ^ 2 =
      357500 / 522209 := by
  rw [ex1_rx_13, EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ex1H_apply, ex1Rat]
  push_cast
  norm_num

private lemma ex1_norm_sq_23 :
    ‖zfSubsetReceiver ex1H ex1Phi ex1P ({2, 3} : Finset (Fin 4))‖ ^ 2 =
      12381875 / 22438261 := by
  rw [ex1_rx_23, EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ex1H_apply, ex1Rat]
  push_cast
  norm_num

/-- In Example 1 (`exp1`), `{0, 3}` (devices `{1, 4}`) achieves strictly smaller receiver
squared norm than `{1, 3}` (devices `{2, 4}`). -/
theorem ex1_pair03_norm_sq_lt_pair13 :
    ‖zfSubsetReceiver ex1H ex1Phi ex1P ({0, 3} : Finset (Fin 4))‖ ^ 2 <
      ‖zfSubsetReceiver ex1H ex1Phi ex1P ({1, 3} : Finset (Fin 4))‖ ^ 2 := by
  rw [ex1_norm_sq_03, ex1_norm_sq_13]
  norm_num

/-- In Example 1 (`exp1`), `{0, 3}` (devices `{1, 4}`) achieves strictly smaller receiver
squared norm than `{2, 3}` (devices `{3, 4}`). -/
theorem ex1_pair03_norm_sq_lt_pair23 :
    ‖zfSubsetReceiver ex1H ex1Phi ex1P ({0, 3} : Finset (Fin 4))‖ ^ 2 <
      ‖zfSubsetReceiver ex1H ex1Phi ex1P ({2, 3} : Finset (Fin 4))‖ ^ 2 := by
  rw [ex1_norm_sq_03, ex1_norm_sq_23]
  norm_num

private lemma ex1_norm_sq_mono_of_subset {S₁ S₂ : Finset (Fin 4)} (hsub : S₁ ⊆ S₂) :
    ‖zfSubsetReceiver ex1H ex1Phi ex1P S₁‖ ^ 2 ≤
      ‖zfSubsetReceiver ex1H ex1Phi ex1P S₂‖ ^ 2 := by
  simp only [zfSubsetReceiver_def]
  exact norm_sq_subsetReceiver_zero_mono ex1Phi hsub (linearIndependent_ex1H_sub S₂)
    (u₂ := fun _ ↦ (1 : ℂ)) (fun _ ↦ norm_one) (by norm_num [ex1P_def])

/-- Among all 7 ZF-feasible subsets in Example 1 (`exp1`), `{0, 3}` (`{1, 4}`) achieves the
strictly smallest receiver squared norm (and hence strictly smallest ZF aggregation error). -/
theorem ex1_pair03_strictly_minimal_among_feasible {S : Finset (Fin 4)}
    (hS : S ∈ ex1FeasibleSubsets) (hne : S ≠ {0, 3}) :
    ‖zfSubsetReceiver ex1H ex1Phi ex1P ({0, 3} : Finset (Fin 4))‖ ^ 2 <
      ‖zfSubsetReceiver ex1H ex1Phi ex1P S‖ ^ 2 := by
  simp only [ex1FeasibleSubsets, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lt_of_lt_of_le ex1_pair03_norm_sq_lt_pair13 (ex1_norm_sq_mono_of_subset (by decide))
  · exact lt_of_lt_of_le ex1_pair03_norm_sq_lt_pair13 (ex1_norm_sq_mono_of_subset (by decide))
  · exact lt_of_lt_of_le ex1_pair03_norm_sq_lt_pair23 (ex1_norm_sq_mono_of_subset (by decide))
  · exact lt_of_lt_of_le ex1_pair03_norm_sq_lt_pair23 (ex1_norm_sq_mono_of_subset (by decide))
  · exact absurd rfl hne
  · exact ex1_pair03_norm_sq_lt_pair13
  · exact ex1_pair03_norm_sq_lt_pair23

/-- The 7 subsets depicted in `Drawing1.pdf` (0-based indices for `{1,2,3,4}`, `{1,2,3}`,
`{1,2,4}`, `{1,3,4}`, `{1,2}`, `{1,4}`, `{1,3}`). -/
@[expose] def ex1Drawing1Subsets : Finset (Finset (Fin 4)) :=
  {({0, 1, 2, 3} : Finset (Fin 4)), {0, 1, 2}, {0, 1, 3}, {0, 2, 3},
    {0, 1}, {0, 3}, {0, 2}}

/-- Under the device-index transposition `Equiv.swap (0 : Fin 4) (3 : Fin 4)` (`1 ↔ 4` in
1-based indexing), the 7 ZF-feasible subsets of `ex1H` map bijectively onto the 7 subsets
depicted in `Drawing1.pdf`. -/
theorem ex1_swap03_maps_feasible_to_drawing1 :
    ex1FeasibleSubsets.image (fun S ↦ S.map (Equiv.swap (0 : Fin 4) (3 : Fin 4)).toEmbedding) =
      ex1Drawing1Subsets := by
  decide

end Example1NormsAndPermutation

section JointNonVacuityWitnesses

private lemma forall_fin2 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) (ℓ : Fin 2) : P ℓ := by
  fin_cases ℓ
  · exact h0
  · exact h1

private lemma norm_sq_toLp2 (z0 z1 : ℂ) :
    ‖(WithLp.toLp 2 ![z0, z1] : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = ‖z0‖ ^ 2 + ‖z1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  rfl

private lemma inner_toLp2 (a0 a1 b0 b1 : ℂ) :
    ⟪(WithLp.toLp 2 ![a0, a1] : EuclideanSpace ℂ (Fin 2)),
      WithLp.toLp 2 ![b0, b1]⟫_ℂ = b0 * star a0 + b1 * star a1 := by
  simp [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two]

/-- Non-degenerate (`N = 2, L = 2`, coupled channels `h₀ = (1, 0)`, `h₁ = (1, 2)`,
`φ₀ = 2`, `φ₁ = 1`, `P = 1`) joint non-vacuity witness for `th1_zf_closed_form`:
`‖g₀‖ = 1/2 < 1 = ‖g₁‖`, yielding a rank-one optimal ZF solution with `maxPowerSet = {0}`. -/
theorem witness_th1_zf_closed_form :
    let h : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 2]]
    let phi : Fin 2 → ℂ := ![2, 1]
    let mStar : EuclideanSpace ℂ (Fin 2) :=
      (phi 0 / ((Real.sqrt 1 : ℂ) * (‖h 0‖ ^ 2 : ℂ))) • conjVec (h 0)
    let bStar : Fin 2 → ℂ := fun ℓ ↦ phi ℓ / bilinearPair mStar (h ℓ)
    IsZFOptimal h phi 1 mStar bStar ∧ maxPowerSet 1 bStar = {0} := by
  let h : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 2]]
  let phi : Fin 2 → ℂ := ![2, 1]
  have hh0_norm : ‖h 0‖ ^ 2 = 1 := by
    simp only [h, Matrix.cons_val_zero, norm_sq_toLp2]
    norm_num
  have hh0_ne : h 0 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hh0_norm
    norm_num at hh0_norm
  have hphi : ∀ ℓ : Fin 2, phi ℓ ≠ 0 :=
    forall_fin2 (by simp [phi]) (by simp [phi])
  have hg0 : ⟪h 0, h 0⟫_ℂ / phi 0 = (1 / 2 : ℂ) := by
    simp only [h, phi, Matrix.cons_val_zero, inner_toLp2]
    norm_num
  have hg1 : ⟪h 0, h 1⟫_ℂ / phi 1 = (1 : ℂ) := by
    simp only [h, phi, Matrix.cons_val_zero, Matrix.cons_val_one, inner_toLp2]
    norm_num
  have hmin_g : ∀ ℓ : Fin 2, ‖⟪h 0, h 0⟫_ℂ / phi 0‖ ≤ ‖⟪h 0, h ℓ⟫_ℂ / phi ℓ‖ :=
    forall_fin2 le_rfl (by rw [hg0, hg1]; norm_num)
  obtain ⟨hopt, hmax, _⟩ := th1_zf_closed_form (P := (1 : ℝ)) (s := (0 : Fin 2))
    (by norm_num) hh0_ne hphi hmin_g
  refine ⟨hopt, ?_⟩
  rw [hmax]
  ext ℓ
  revert ℓ
  refine forall_fin2 ?_ ?_
  · simp
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [hg0, hg1]
    norm_num

/-- Non-degenerate (`N = 2, L = 2`, coupled channels `h₀ = (1, 0)`, `h₁ = (1, 2)`,
`φ₀ = 3`, `φ₁ = 1`, `P = 1`, `σSq = 1`) joint non-vacuity witness for `mmse_1_closed_form`:
`‖g₀‖ = 2/3 < 1 = ‖g₁‖`, yielding a rank-one optimal MMSE solution with `maxPowerSet = {0}`
and minimum aggregation error `9 / 2`. -/
theorem witness_mmse_1_closed_form :
    let h : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 2]]
    let phi : Fin 2 → ℂ := ![3, 1]
    let g : Fin 2 → ℂ := mmseGVec h phi 1 1 0
    let denom : ℝ := 1 * ‖h 0‖ ^ 2 + 1
    let mStar : EuclideanSpace ℂ (Fin 2) :=
      ((Real.sqrt 1 : ℂ) * phi 0 / (denom : ℂ)) • conjVec (h 0)
    let bStar : Fin 2 → ℂ := fun ℓ ↦ (Real.sqrt 1 : ℂ) * (g 0 / g ℓ)
    IsMMSEOptimal h phi 1 1 mStar bStar ∧
      maxPowerSet 1 bStar = {0} ∧
      aggrError h phi 1 mStar bStar = 9 / 2 := by
  let h : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 2]]
  let phi : Fin 2 → ℂ := ![3, 1]
  have hh0_norm : ‖h 0‖ ^ 2 = 1 := by
    simp only [h, Matrix.cons_val_zero, norm_sq_toLp2]
    norm_num
  have hh0_ne : h 0 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hh0_norm
    norm_num at hh0_norm
  have hphi : ∀ ℓ : Fin 2, phi ℓ ≠ 0 :=
    forall_fin2 (by simp [phi]) (by simp [phi])
  have hg0 : mmseGVec h phi 1 1 0 0 = (2 / 3 : ℂ) := by
    rw [mmseGVec_apply]
    simp only [h, phi, Matrix.cons_val_zero, inner_toLp2, ↓reduceIte]
    norm_num
  have hg1 : mmseGVec h phi 1 1 0 1 = (1 : ℂ) := by
    rw [mmseGVec_apply]
    simp only [h, phi, Matrix.cons_val_zero, Matrix.cons_val_one, inner_toLp2,
      Fin.reduceEq, ↓reduceIte]
    norm_num
  have hmin_g : ∀ ℓ : Fin 2, ‖mmseGVec h phi 1 1 0 0‖ ≤ ‖mmseGVec h phi 1 1 0 ℓ‖ :=
    forall_fin2 le_rfl (by rw [hg0, hg1]; norm_num)
  obtain ⟨hopt, hmax, haggr, _⟩ := mmse_1_closed_form (s := (0 : Fin 2))
    (by norm_num) (by norm_num) hh0_ne hphi hmin_g
  refine ⟨hopt, ?_, ?_⟩
  · rw [hmax]
    ext ℓ
    revert ℓ
    refine forall_fin2 ?_ ?_
    · simp
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [hg0, hg1]
      norm_num
  · rw [haggr, hh0_norm]
    simp only [phi, Matrix.cons_val_zero]
    norm_num

/-- Non-degenerate (`N = 2, L = 2`, linearly independent channels `h₀ = (1, 0)`,
`h₁ = (1/2, 1)`, equal targets `φ_ℓ = 1`, `P = 1`) joint non-vacuity witness for
`lemm_ZF_2_card_ge_two`: an optimal ZF solution exists and every optimal ZF solution uses
both devices at full power (`2 ≤ (maxPowerSet 1 b).card`). -/
theorem witness_lemm_ZF_2_card_ge_two :
    let h : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1 / 2, 1]]
    let phi : Fin 2 → ℂ := fun _ ↦ 1
    (∃ m b, IsZFOptimal h phi 1 m b) ∧
      ∀ m b, IsZFOptimal h phi 1 m b → 2 ≤ (maxPowerSet 1 b).card := by
  let h : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1 / 2, 1]]
  let phi : Fin 2 → ℂ := fun _ ↦ 1
  have hli : LinearIndependent ℂ h := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : g 0 + (1 / 2 : ℂ) * g 1 = 0 := by
      have hi := congrFun (congrArg WithLp.ofLp hg) 0
      simpa [Fin.sum_univ_two, h, mul_comm] using hi
    have h1 : g 1 = 0 := by
      have hi := congrFun (congrArg WithLp.ofLp hg) 1
      simpa [Fin.sum_univ_two, h] using hi
    exact forall_fin2 (by linear_combination h0 - (1 / 2 : ℂ) * h1) h1
  have hex_feas : ∃ m b, IsZFFeasible h phi 1 m b :=
    ⟨zfSubsetReceiver h phi 1 Finset.univ, fun _ ↦ (Real.sqrt 1 : ℂ),
      zf_univ_isZFFeasible phi hli (by norm_num)⟩
  have hh0_norm : ‖h 0‖ ^ 2 = 1 := by
    simp only [h, Matrix.cons_val_zero, norm_sq_toLp2]
    norm_num
  have hh1_norm : ‖h 1‖ ^ 2 = 5 / 4 := by
    simp only [h, Matrix.cons_val_one, Matrix.cons_val_zero, norm_sq_toLp2]
    norm_num
  have hh0_ne : h 0 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hh0_norm
    norm_num at hh0_norm
  have hmin_h : ∀ ℓ : Fin 2, ‖h 0‖ ≤ ‖h ℓ‖ :=
    forall_fin2 le_rfl (by nlinarith [norm_nonneg (h 0), norm_nonneg (h 1)])
  have hfail : ∃ k : Fin 2, ‖⟪h 0, h k⟫_ℂ / phi k‖ < ‖⟪h 0, h 0⟫_ℂ / phi 0‖ := by
    refine ⟨1, ?_⟩
    simp only [h, phi, Matrix.cons_val_zero, Matrix.cons_val_one, inner_toLp2]
    norm_num
  refine ⟨exists_isZFOptimal_of_exists_isZFFeasible hex_feas, fun m b hopt ↦ ?_⟩
  exact lemm_ZF_2_card_ge_two (s := (0 : Fin 2)) hopt (by norm_num) hh0_ne hmin_h
    (by simp) (fun _ ↦ rfl) hfail

private noncomputable def rademacherBoolMeasure : Measure Bool :=
  (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false

private instance instIsProbabilityMeasureRademacherBool :
    IsProbabilityMeasure rademacherBoolMeasure where
  measure_univ := by
    simp only [rademacherBoolMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, measure_univ, smul_eq_mul, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two

private lemma integral_rademacherBool_complex (f : Bool → ℂ) :
    ∫ b, f b ∂rademacherBoolMeasure = (1 / 2 : ℝ) • f true + (1 / 2 : ℝ) • f false := by
  rw [rademacherBoolMeasure,
    integral_add_measure
      ((integrable_dirac (by simp)).smul_measure (by simp))
      ((integrable_dirac (by simp)).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num

private lemma integral_rademacherBool_real (f : Bool → ℝ) :
    ∫ b, f b ∂rademacherBoolMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  rw [rademacherBoolMeasure,
    integral_add_measure
      ((integrable_dirac (by simp)).smul_measure (by simp))
      ((integrable_dirac (by simp)).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num

private lemma indepFun_comp_fst_snd {Ω₁ Ω₂ α β : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (f : Ω₁ → α) (g : Ω₂ → β) :
    IndepFun (fun ω : Ω₁ × Ω₂ ↦ f ω.1) (fun ω : Ω₁ × Ω₂ ↦ g ω.2) (μ₁.prod μ₂) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have hinter : ((fun ω : Ω₁ × Ω₂ ↦ f ω.1) ⁻¹' s) ∩ ((fun ω : Ω₁ × Ω₂ ↦ g ω.2) ⁻¹' t) =
      (f ⁻¹' s) ×ˢ (g ⁻¹' t) := by
    ext ⟨x, y⟩; simp
  have hfst : ((fun ω : Ω₁ × Ω₂ ↦ f ω.1) ⁻¹' s) = (f ⁻¹' s) ×ˢ Set.univ := by
    ext ⟨x, y⟩; simp
  have hsnd : ((fun ω : Ω₁ × Ω₂ ↦ g ω.2) ⁻¹' t) = Set.univ ×ˢ (g ⁻¹' t) := by
    ext ⟨x, y⟩; simp
  rw [hinter, hfst, hsnd, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, measure_univ, mul_one, one_mul]

private lemma indepFun_comp_fst {Ω₁ Ω₂ α β : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₂]
    {f₁ : Ω₁ → α} {f₂ : Ω₁ → β} (hind : IndepFun f₁ f₂ μ₁) :
    IndepFun (fun ω : Ω₁ × Ω₂ ↦ f₁ ω.1) (fun ω : Ω₁ × Ω₂ ↦ f₂ ω.1) (μ₁.prod μ₂) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
  intro s t hs ht
  have hinter : ((fun ω : Ω₁ × Ω₂ ↦ f₁ ω.1) ⁻¹' s) ∩ ((fun ω : Ω₁ × Ω₂ ↦ f₂ ω.1) ⁻¹' t) =
      (f₁ ⁻¹' s ∩ f₂ ⁻¹' t) ×ˢ Set.univ := by
    ext ⟨x, y⟩; simp
  have hfst : ((fun ω : Ω₁ × Ω₂ ↦ f₁ ω.1) ⁻¹' s) = (f₁ ⁻¹' s) ×ˢ Set.univ := by
    ext ⟨x, y⟩; simp
  have hsnd : ((fun ω : Ω₁ × Ω₂ ↦ f₂ ω.1) ⁻¹' t) = (f₂ ⁻¹' t) ×ˢ Set.univ := by
    ext ⟨x, y⟩; simp
  rw [hinter, hfst, hsnd, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, mul_one, mul_one, mul_one, hind s t hs ht]

/-- Concrete `N = 2, L = 2` joint non-vacuity witness for the stochastic OTA-FL signal model
(`integral_norm_sq_estAgg_sub_desiredAgg_of_indepFun`) on the product probability space
`(Bool × Bool) × (Fin 2 → ℂ)` equipped with independent Rademacher local models and proper
complex Gaussian noise `𝒞𝒩(0, I₂)`. -/
theorem witness_stochastic_aggrError
    (h : Fin 2 → EuclideanSpace ℂ (Fin 2)) (phi : Fin 2 → ℂ)
    (m : EuclideanSpace ℂ (Fin 2)) (b : Fin 2 → ℂ) :
    let μ0 : Measure Bool :=
      (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false
    let μ1 : Measure (Bool × Bool) := μ0.prod μ0
    let μ2 : Measure (Fin 2 → ℂ) :=
      TauCeti.Probability.properComplexGaussianMeasure 0
        ((1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    let μ : Measure ((Bool × Bool) × (Fin 2 → ℂ)) := μ1.prod μ2
    let s : Fin 2 → ((Bool × Bool) × (Fin 2 → ℂ)) → ℂ :=
      ![fun ω ↦ if ω.1.1 then (1 : ℂ) else -1,
        fun ω ↦ if ω.1.2 then (1 : ℂ) else -1]
    let n : ((Bool × Bool) × (Fin 2 → ℂ)) → EuclideanSpace ℂ (Fin 2) :=
      fun ω ↦ WithLp.toLp 2 ω.2
    ∫ ω, ‖estAgg m h b s n ω - desiredAgg phi s ω‖ ^ 2 ∂μ =
      aggrError h phi 1 m b := by
  let μ0 : Measure Bool := rademacherBoolMeasure
  let μ1 : Measure (Bool × Bool) := μ0.prod μ0
  let μ2 : Measure (Fin 2 → ℂ) :=
    TauCeti.Probability.properComplexGaussianMeasure 0
      ((1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
  let μ : Measure ((Bool × Bool) × (Fin 2 → ℂ)) := μ1.prod μ2
  let val : Bool → ℂ := fun x ↦ if x then 1 else -1
  let s : Fin 2 → ((Bool × Bool) × (Fin 2 → ℂ)) → ℂ :=
    ![fun ω ↦ val ω.1.1, fun ω ↦ val ω.1.2]
  let n : ((Bool × Bool) × (Fin 2 → ℂ)) → EuclideanSpace ℂ (Fin 2) :=
    fun ω ↦ WithLp.toLp 2 ω.2
  have hval_meas : Measurable val := Measurable.of_discrete
  have hs_meas : ∀ ℓ : Fin 2, Measurable (s ℓ) :=
    forall_fin2 (hval_meas.comp (measurable_fst.comp measurable_fst))
      (hval_meas.comp (measurable_snd.comp measurable_fst))
  have hs_mem : ∀ ℓ : Fin 2, MemLp (s ℓ) 2 μ := by
    refine forall_fin2 ?_ ?_
    · refine MemLp.of_bound (hs_meas 0).aestronglyMeasurable 1 (.of_forall fun ω ↦ ?_)
      simp only [s, Matrix.cons_val_zero, val]
      split_ifs <;> norm_num
    · refine MemLp.of_bound (hs_meas 1).aestronglyMeasurable 1 (.of_forall fun ω ↦ ?_)
      simp only [s, Matrix.cons_val_one, Matrix.cons_val_zero, val]
      split_ifs <;> norm_num
  have hs_mean : ∀ ℓ : Fin 2, ∫ ω, s ℓ ω ∂μ = 0 := by
    have h0_μ1 : Integrable (fun p : Bool × Bool ↦ val p.1) μ1 :=
      (MemLp.of_bound (hval_meas.comp measurable_fst).aestronglyMeasurable 1
        (.of_forall fun p ↦ by dsimp [val]; split_ifs <;> norm_num)).integrable one_le_two
    have h1_μ1 : Integrable (fun p : Bool × Bool ↦ val p.2) μ1 :=
      (MemLp.of_bound (hval_meas.comp measurable_snd).aestronglyMeasurable 1
        (.of_forall fun p ↦ by dsimp [val]; split_ifs <;> norm_num)).integrable one_le_two
    refine forall_fin2 ?_ ?_
    · rw [MeasureTheory.integral_prod _ ((hs_mem 0).integrable one_le_two)]
      simp only [s, Matrix.cons_val_zero, integral_const, probReal_univ, one_smul]
      rw [MeasureTheory.integral_prod _ h0_μ1]
      dsimp only [μ0]
      simp [integral_rademacherBool_complex, val]
    · rw [MeasureTheory.integral_prod _ ((hs_mem 1).integrable one_le_two)]
      simp only [s, Matrix.cons_val_one, Matrix.cons_val_zero, integral_const,
        probReal_univ, one_smul]
      rw [MeasureTheory.integral_prod _ h1_μ1]
      dsimp only [μ0]
      simp [integral_rademacherBool_complex, val]
  have hs_var : ∀ ℓ : Fin 2, ∫ ω, ‖s ℓ ω‖ ^ 2 ∂μ = 1 := by
    have h0_μ : Integrable (fun ω ↦ ‖s 0 ω‖ ^ 2) μ :=
      (MemLp.of_bound ((hs_meas 0).norm.pow_const 2).aestronglyMeasurable 1
        (.of_forall fun ω ↦ by
          simp only [Real.norm_eq_abs, abs_sq, s, Matrix.cons_val_zero, val]
          split_ifs <;> norm_num)).integrable one_le_two
    have h1_μ : Integrable (fun ω ↦ ‖s 1 ω‖ ^ 2) μ :=
      (MemLp.of_bound ((hs_meas 1).norm.pow_const 2).aestronglyMeasurable 1
        (.of_forall fun ω ↦ by
          simp only [Real.norm_eq_abs, abs_sq, s, Matrix.cons_val_one,
            Matrix.cons_val_zero, val]
          split_ifs <;> norm_num)).integrable one_le_two
    have h0_μ1 : Integrable (fun p : Bool × Bool ↦ ‖val p.1‖ ^ 2) μ1 :=
      (MemLp.of_bound ((hval_meas.comp measurable_fst).norm.pow_const 2).aestronglyMeasurable 1
        (.of_forall fun p ↦ by
          simp only [Real.norm_eq_abs, abs_sq, Function.comp_apply, val]
          split_ifs <;> norm_num)).integrable one_le_two
    have h1_μ1 : Integrable (fun p : Bool × Bool ↦ ‖val p.2‖ ^ 2) μ1 :=
      (MemLp.of_bound ((hval_meas.comp measurable_snd).norm.pow_const 2).aestronglyMeasurable 1
        (.of_forall fun p ↦ by
          simp only [Real.norm_eq_abs, abs_sq, Function.comp_apply, val]
          split_ifs <;> norm_num)).integrable one_le_two
    refine forall_fin2 ?_ ?_
    · rw [MeasureTheory.integral_prod _ h0_μ]
      simp only [s, Matrix.cons_val_zero, integral_const, probReal_univ, one_smul]
      rw [MeasureTheory.integral_prod _ h0_μ1]
      dsimp only [μ0]
      rw [integral_rademacherBool_real, integral_rademacherBool_real]
      simp only [integral_const, probReal_univ, one_smul, val]
      norm_num
    · rw [MeasureTheory.integral_prod _ h1_μ]
      simp only [s, Matrix.cons_val_one, Matrix.cons_val_zero, integral_const,
        probReal_univ, one_smul]
      rw [MeasureTheory.integral_prod _ h1_μ1]
      dsimp only [μ0]
      rw [integral_rademacherBool_real, integral_rademacherBool_real]
      simp only [val]
      norm_num
  have hs_indep : Pairwise fun ℓ₁ ℓ₂ : Fin 2 ↦ IndepFun (s ℓ₁) (s ℓ₂) μ := by
    have h01_μ1 :
        IndepFun (fun p : Bool × Bool ↦ val p.1) (fun p : Bool × Bool ↦ val p.2) μ1 :=
      indepFun_comp_fst_snd val val
    have h01 : IndepFun (s 0) (s 1) μ := indepFun_comp_fst h01_μ1
    refine forall_fin2 ?_ ?_
    · refine forall_fin2 (fun hne ↦ absurd rfl hne) (fun _ ↦ h01)
    · refine forall_fin2 (fun _ ↦ h01.symm) (fun hne ↦ absurd rfl hne)
  have hsn_indep : ∀ ℓ : Fin 2, IndepFun (s ℓ) n μ :=
    forall_fin2
      (indepFun_comp_fst_snd (fun p : Bool × Bool ↦ val p.1)
        (fun z : Fin 2 → ℂ ↦ (WithLp.toLp 2 z : EuclideanSpace ℂ (Fin 2))))
      (indepFun_comp_fst_snd (fun p : Bool × Bool ↦ val p.2)
        (fun z : Fin 2 → ℂ ↦ (WithLp.toLp 2 z : EuclideanSpace ℂ (Fin 2))))
  have hn : HasLaw (fun ω ↦ WithLp.ofLp (n ω)) μ2 μ := by
    refine ⟨measurable_snd.aemeasurable, ?_⟩
    change Measure.map Prod.snd (μ1.prod μ2) = μ2
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  exact integral_norm_sq_estAgg_sub_desiredAgg_of_indepFun h phi (by norm_num) m b
    hs_mem hs_mean hs_var hs_indep hsn_indep hn

end JointNonVacuityWitnesses

end Papers.arxiv_2211_03449
