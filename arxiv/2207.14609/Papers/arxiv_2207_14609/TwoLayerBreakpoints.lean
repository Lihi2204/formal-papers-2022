module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerlind Plonka, Yannick Riebe, Yurii
   Kolomoitsev, "Spline Representation and Redundancies of One-Dimensional ReLU Neural Network
   Models", arXiv:2207.14609, https://arxiv.org/abs/2207.14609. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_14609.TwoLayerRepresentation

/-!
# Two-Hidden-Layer ReLU Networks with Maximal Breakpoints

Formalizes Section 3.2 of Plonka, Riebe, and Kolomoitsev (`arXiv:2207.14609`)
on $f_3 \in \mathcal{Y}_{n_1,n_2}$ achieving $(n_1 + 1)(n_2 + 1) - 1$ active breakpoints.

## Main declarations

* `knotSlopeProd`, `maximal_breakpoints_twoHiddenNormEval`, `splineSlope_succ_eq_mul_knot_ratio`
* `splineSlope_eq_mul_knotSlopeProd`, `twoHiddenSubSpline_knot_sign_and_zero`
* `weight_eq_of_maximal_breakpoints`, `spline_coeffs_of_maximal_breakpoints`
* `constructedTwoHidden_maximal_breakpoints`, `exists_twoHiddenSpace_activeBreakpointSet_eq`
* `xrel_fin3_pair_iff_last_knot`, `zeroSource_maximal_breakpoints_redundancy`,
  `ncard_activeBreakpointSet_zeroSource_lt`

## Source correspondence

* `Relu_spline.tex`, lines 603–850: Section 3.2, Theorems 3.7 & 3.12, Lemmas 3.8 & 3.14,
  Corollaries 3.10 & 3.11, Example 3.13, Remark L667–670, and Remark 3.15.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_14609

open FreeKnotSpline Matrix

/-! ### Knot-Ratio Product and Cell Sign Helpers -/
/-- Cumulative knot-ratio product $\prod_{\ell=1}^\nu \frac{x_\ell - x_{j,\ell-1}}{x_\ell -
x_{j,\ell}}$ in `\label{rec1}`, and `\label{xrel}`. -/
noncomputable def knotSlopeProd {n₁ n₂ : ℕ} (x : Fin n₁ → ℝ) (x₂ : Fin n₂ → Fin (n₁ + 1) → ℝ)
    (j : Fin n₂) (ν : Fin (n₁ + 1)) : ℝ :=
  ∏ k ∈ Finset.univ.filter (fun k : Fin n₁ ↦ k.val < ν.val),
    (x k - x₂ j k.castSucc) / (x k - x₂ j k.succ)
theorem knotSlopeProd_def {n₁ n₂ : ℕ} (x : Fin n₁ → ℝ) (x₂ : Fin n₂ → Fin (n₁ + 1) → ℝ)
    (j : Fin n₂) (ν : Fin (n₁ + 1)) : knotSlopeProd x x₂ j ν =
      ∏ k ∈ Finset.univ.filter (fun k : Fin n₁ ↦ k.val < ν.val),
        (x k - x₂ j k.castSucc) / (x k - x₂ j k.succ) := by rfl
@[simp] theorem knotSlopeProd_zero {n₁ n₂ : ℕ} (x : Fin n₁ → ℝ) (x₂ : Fin n₂ → Fin (n₁ + 1) → ℝ)
    (j : Fin n₂) : knotSlopeProd x x₂ j 0 = 1 := by simp [knotSlopeProd]
theorem knotSlopeProd_succ {n₁ n₂ : ℕ} (x : Fin n₁ → ℝ) (x₂ : Fin n₂ → Fin (n₁ + 1) → ℝ)
    (j : Fin n₂) (k : Fin n₁) : knotSlopeProd x x₂ j k.succ =
      knotSlopeProd x x₂ j k.castSucc * ((x k - x₂ j k.castSucc) / (x k - x₂ j k.succ)) := by
  simp only [knotSlopeProd, Fin.val_succ, Fin.val_castSucc]
  have hfilt : Finset.univ.filter (fun m : Fin n₁ ↦ m.val < k.val + 1) =
      insert k (Finset.univ.filter (fun m : Fin n₁ ↦ m.val < k.val)) := by
    ext m; simp [Fin.ext_iff]; omega
  rw [hfilt, Finset.prod_insert (by simp), mul_comm]
theorem abs_knotSlopeProd {n₁ n₂ : ℕ} (x : Fin n₁ → ℝ) (x₂ : Fin n₂ → Fin (n₁ + 1) → ℝ)
    (j : Fin n₂) (ν : Fin (n₁ + 1)) : |knotSlopeProd x x₂ j ν| =
      ∏ k ∈ Finset.univ.filter (fun k : Fin n₁ ↦ k.val < ν.val),
        |(x k - x₂ j k.castSucc) / (x k - x₂ j k.succ)| := by
  rw [knotSlopeProd_def, Finset.abs_prod]
private lemma sign_mul_eq (a b : ℝ) : Real.sign (a * b) = Real.sign a * Real.sign b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb <;>
    try simp
  · simp [Real.sign_of_neg ha, Real.sign_of_neg hb, Real.sign_of_pos (mul_pos_of_neg_of_neg ha hb)]
  · simp [Real.sign_of_neg ha, Real.sign_of_pos hb, Real.sign_of_neg (mul_neg_of_neg_of_pos ha hb)]
  · simp [Real.sign_of_pos ha, Real.sign_of_neg hb, Real.sign_of_neg (mul_neg_of_pos_of_neg ha hb)]
  · simp [Real.sign_of_pos ha, Real.sign_of_pos hb, Real.sign_of_pos (mul_pos ha hb)]
private lemma sign_neg_one_pow (m : ℕ) : Real.sign ((-1 : ℝ) ^ m) = (-1 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ k ih => rw [pow_succ, sign_mul_eq, ih, Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0)]
private lemma pos_iff_sign_eq_one {r : ℝ} : 0 < r ↔ Real.sign r = 1 := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · simp [Real.sign_of_neg hr, not_lt_of_gt hr]; norm_num
  · simp
  · simp [Real.sign_of_pos hr, hr]
private lemma knotCell_castSucc_lt {n₁ : ℕ} {x : Fin n₁ → ℝ} {t : ℝ} {k : Fin n₁}
    (ht : t ∈ knotCell x k.castSucc) : t < x k := (mem_knotCell_iff.mp ht).2 k le_rfl
private lemma knotCell_lt_succ {n₁ : ℕ} {x : Fin n₁ → ℝ} {t : ℝ} {k : Fin n₁}
    (ht : t ∈ knotCell x k.succ) : x k < t := (mem_knotCell_iff.mp ht).1 k (Nat.lt_succ_self k.val)
private lemma knot_ratio_neg {n₁ n₂ : ℕ} {x : Fin n₁ → ℝ} {x₂ : Fin n₂ → Fin (n₁ + 1) → ℝ}
    {j : Fin n₂} (hcell : ∀ ν, x₂ j ν ∈ knotCell x ν) (k : Fin n₁) :
    (x k - x₂ j k.castSucc) / (x k - x₂ j k.succ) < 0 :=
  div_neg_of_pos_of_neg (sub_pos.mpr (knotCell_castSucc_lt (hcell k.castSucc)))
    (sub_neg.mpr (knotCell_lt_succ (hcell k.succ)))
private lemma knot_step_ratio_neg {n₁ n₂ : ℕ} {x : Fin n₁ → ℝ} {x₂ : Fin n₂ → Fin (n₁ + 1) → ℝ}
    {j : Fin n₂} (hcell : ∀ ν, x₂ j ν ∈ knotCell x ν) (k : Fin n₁) :
    (x₂ j k.succ - x₂ j k.castSucc) / (x k - x₂ j k.succ) < 0 := by
  have h1 := knotCell_castSucc_lt (hcell k.castSucc); have h2 := knotCell_lt_succ (hcell k.succ)
  exact div_neg_of_pos_of_neg (by linarith) (by linarith)
private lemma knotSlopeProd_ne_zero_and_sign {n₁ n₂ : ℕ} {x : Fin n₁ → ℝ}
    {x₂ : Fin n₂ → Fin (n₁ + 1) → ℝ} {j : Fin n₂} (hcell : ∀ ν, x₂ j ν ∈ knotCell x ν)
    (ν : Fin (n₁ + 1)) :
    knotSlopeProd x x₂ j ν ≠ 0 ∧ Real.sign (knotSlopeProd x x₂ j ν) = (-1 : ℝ) ^ ν.val :=
  Fin.induction (by simp) (fun k ih ↦ by
    have hr := knot_ratio_neg hcell k; rw [knotSlopeProd_succ]; refine ⟨mul_ne_zero ih.1 hr.ne, ?_⟩
    rw [sign_mul_eq, ih.2, Real.sign_of_neg hr, Fin.val_succ, Fin.val_castSucc, pow_succ]) ν
private lemma range_sumElim_knots {n₁ n₂ : ℕ} (x : Fin n₁ → ℝ) (x₂ : Fin n₂ → Fin (n₁ + 1) → ℝ) :
    Set.range (Sum.elim x (fun p : Fin n₂ × Fin (n₁ + 1) ↦ x₂ p.1 p.2)) =
      Set.range x ∪ {z : ℝ | ∃ (j : Fin n₂) (ν : Fin (n₁ + 1)), x₂ j ν = z} := by
  ext z; simp [Set.mem_range, Prod.exists]
private lemma twoLevel_eq_cplSplineEval {n₁ n₂ : ℕ} (q₁ q₀ : ℝ) (x α₁ : Fin n₁ → ℝ)
    (x₂ α₂ : Fin n₂ → Fin (n₁ + 1) → ℝ) :
    ∃ e : (Fin n₁ ⊕ (Fin n₂ × Fin (n₁ + 1))) ≃ Fin ((n₁ + 1) * (n₂ + 1) - 1),
      (fun t ↦ q₁ * t + q₀ + (∑ k : Fin n₁, α₁ k * relu (t - x k)) +
        (∑ j : Fin n₂, ∑ ν : Fin (n₁ + 1), α₂ j ν * relu (t - x₂ j ν))) =
      cplSplineEval q₁ q₀ (Sum.elim x (fun p ↦ x₂ p.1 p.2) ∘ e.symm)
        (Sum.elim α₁ (fun p ↦ α₂ p.1 p.2) ∘ e.symm) := by
  have hcard : Fintype.card (Fin n₁ ⊕ (Fin n₂ × Fin (n₁ + 1))) = (n₁ + 1) * (n₂ + 1) - 1 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    (have : (n₁ + 1) * (n₂ + 1) = n₁ + n₂ * (n₁ + 1) + 1 := by ring); omega
  let e := Fintype.equivFinOfCardEq hcard; refine ⟨e, funext fun t ↦ ?_⟩; rw [cplSplineEval_apply]
  have hsum := Equiv.sum_comp e.symm fun i : Fin n₁ ⊕ (Fin n₂ × Fin (n₁ + 1)) ↦
    Sum.elim α₁ (fun p ↦ α₂ p.1 p.2) i * relu (t - Sum.elim x (fun p ↦ x₂ p.1 p.2) i)
  dsimp only [Function.comp_apply] at hsum ⊢; rw [hsum, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Sum.elim_inl, Sum.elim_inr, add_assoc]
/-! ### Maximal-Breakpoint Characterization (`Relu_spline.tex`, lines 609–611) -/
/-- Achieving $(n_1 + 1)(n_2 + 1) - 1$ active breakpoints in `\label{mo2}` forces all spline
weights $\alpha_k, \alpha_{j,\nu} \neq 0$, distinct knots, $a_j^{(3)} \neq 0$, $\mu_{j,\nu} \neq 0$,
and $x_{j,\nu} \in (x_\nu, x_{\nu+1})$. -/
theorem maximal_breakpoints_twoHiddenNormEval {n₁ n₂ : ℕ} {c₃ b₃ : ℝ} {x : Fin n₁ → ℝ}
    (hx : StrictMono x) {A₂ : Matrix (Fin n₂) (Fin n₁) ℝ} {A₃ c₂ b₂ : Fin n₂ → ℝ}
    (hmax : Set.ncard (activeBreakpointSet (twoHiddenNormEval c₃ b₃ x A₂ A₃ c₂ b₂)) =
      (n₁ + 1) * (n₂ + 1) - 1) :
    (∀ k, twoHiddenSplineAlpha1 x A₂ A₃ c₂ b₂ k ≠ 0) ∧
    (∀ j ν, twoHiddenSplineAlpha2 x A₂ A₃ c₂ b₂ j ν ≠ 0) ∧
    Function.Injective
      (Sum.elim x (fun p : Fin n₂ × Fin (n₁ + 1) ↦ twoHiddenZeroKnot x A₂ c₂ b₂ p.1 p.2)) ∧
    activeBreakpointSet (twoHiddenNormEval c₃ b₃ x A₂ A₃ c₂ b₂) =
      Set.range
        (Sum.elim x (fun p : Fin n₂ × Fin (n₁ + 1) ↦ twoHiddenZeroKnot x A₂ c₂ b₂ p.1 p.2)) ∧
    (∀ j, A₃ j ≠ 0) ∧ (∀ j ν,
      splineSlope (c₂ j) (A₂ j) ν ≠ 0 ∧ twoHiddenZeroKnot x A₂ c₂ b₂ j ν ∈ knotCell x ν) := by
  classical
  let ι := Fin n₁ ⊕ (Fin n₂ × Fin (n₁ + 1)); let N := (n₁ + 1) * (n₂ + 1) - 1
  let z : ι → ℝ := Sum.elim x (fun p ↦ twoHiddenZeroKnot x A₂ c₂ b₂ p.1 p.2)
  let w : ι → ℝ := Sum.elim (twoHiddenSplineAlpha1 x A₂ A₃ c₂ b₂)
    (fun p ↦ twoHiddenSplineAlpha2 x A₂ A₃ c₂ b₂ p.1 p.2)
  obtain ⟨hmo2, hcell⟩ := twoHiddenNormEval_eq_mo2 c₃ b₃ hx A₂ A₃ c₂ b₂
  obtain ⟨e, he_cpl⟩ := twoLevel_eq_cplSplineEval (twoHiddenSplineQ1 c₃ A₃ c₂)
    (twoHiddenSplineQ0 b₃ A₃ c₂ b₂) x (twoHiddenSplineAlpha1 x A₂ A₃ c₂ b₂)
    (twoHiddenZeroKnot x A₂ c₂ b₂) (twoHiddenSplineAlpha2 x A₂ A₃ c₂ b₂)
  have hf_eq := (funext hmo2).trans he_cpl; let s_act : Finset ι := Finset.univ.filter (w · ≠ 0)
  have hsub : activeBreakpointSet (twoHiddenNormEval c₃ b₃ x A₂ A₃ c₂ b₂) ⊆ ↑(s_act.image z) := by
    intro u hu; rw [mem_activeBreakpointSet_iff, hf_eq,
      isActiveBreakpoint_cplSplineEval_iff_slopeJump, slopeJump_cplSplineEval] at hu
    have hex : ∃ r ∈ Finset.univ.filter (fun r : Fin N ↦ (z ∘ e.symm) r = u),
        (w ∘ e.symm) r ≠ 0 := by
      by_contra hall; push Not at hall; exact hu (Finset.sum_eq_zero hall)
    rcases hex with ⟨r, hr, hwr⟩; exact Finset.mem_coe.mpr <| Finset.mem_image.mpr
      ⟨e.symm r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwr⟩, (Finset.mem_filter.mp hr).2⟩
  have hle_img : N ≤ (s_act.image z).card := by
    simpa only [hmax, Set.ncard_coe_finset] using Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  have hcard_univ : (Finset.univ : Finset ι).card = N := by
    rw [Finset.card_univ, Fintype.card_congr e, Fintype.card_fin]
  have hs_eq_univ : s_act = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ s_act)
    (le_trans (hcard_univ ▸ hle_img) Finset.card_image_le)
  have hw_ne (i : ι) : w i ≠ 0 :=
    (Finset.mem_filter.mp (hs_eq_univ.symm ▸ Finset.mem_univ i : i ∈ s_act)).2
  have hz_inj : Function.Injective z := by
    have himg : (Finset.univ.image z).card = (Finset.univ : Finset ι).card :=
      le_antisymm Finset.card_image_le (by rw [hcard_univ, ← hs_eq_univ]; exact hle_img)
    exact fun a b hab ↦ Finset.card_image_iff.mp himg (Finset.mem_coe.mpr (Finset.mem_univ a))
      (Finset.mem_coe.mpr (Finset.mem_univ b)) hab
  have hact_eq : activeBreakpointSet (twoHiddenNormEval c₃ b₃ x A₂ A₃ c₂ b₂) = Set.range z := by
    rw [hf_eq, activeBreakpointSet_cplSplineEval _ _ (hz_inj.comp e.symm.injective)]
    have hset : {r : Fin N | (w ∘ e.symm) r ≠ 0} = Set.univ := by ext r; simp [hw_ne (e.symm r)]
    rw [hset, Set.image_univ]; ext u
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨e.symm r, hr⟩, fun ⟨i, hi⟩ ↦ ⟨e i, by simp [hi]⟩⟩
  have hα₂ (j) (ν) : twoHiddenSplineAlpha2 x A₂ A₃ c₂ b₂ j ν ≠ 0 := hw_ne (Sum.inr (j, ν))
  refine ⟨fun k ↦ hw_ne (Sum.inl k), hα₂, hz_inj, hact_eq, fun j h0 ↦ hα₂ j 0 ?_, fun j ν ↦ ?_⟩
  · rw [twoHiddenSplineAlpha2_def, h0, zero_mul]
  · refine ⟨fun h0 ↦ hα₂ j ν ?_, hcell j ν (hα₂ j ν)⟩
    rw [twoHiddenSplineAlpha2_def, reluCompNewWeight_eq_zero_of_slope_eq_zero _ _ _ _ h0, mul_zero]

/-! ### Lemma 3.8 and Remark (`Relu_spline.tex`, lines 644–670) -/

/-- **Lemma 3.8 (`\label{lem2}`, recursion `\label{murec}`)**: If $\mu_{j,\ell} \neq 0$ for all
$j, \ell$, then $\mu_{j,k+1} = \mu_{j,k} \frac{x_k - x_{j,k}}{x_k - x_{j,k+1}}$ whenever
$x_k \neq x_{j,k+1}$. -/
theorem splineSlope_succ_eq_mul_knot_ratio {n₁ n₂ : ℕ} (x : Fin n₁ → ℝ)
    (A₂ : Matrix (Fin n₂) (Fin n₁) ℝ) (c₂ b₂ : Fin n₂ → ℝ)
    (hμ : ∀ (j : Fin n₂) (ν : Fin (n₁ + 1)), splineSlope (c₂ j) (A₂ j) ν ≠ 0)
    (j : Fin n₂) (k : Fin n₁) (hxk : x k ≠ twoHiddenZeroKnot x A₂ c₂ b₂ j k.succ) :
    splineSlope (c₂ j) (A₂ j) k.succ = splineSlope (c₂ j) (A₂ j) k.castSucc *
      ((x k - twoHiddenZeroKnot x A₂ c₂ b₂ j k.castSucc) /
        (x k - twoHiddenZeroKnot x A₂ c₂ b₂ j k.succ)) := by
  have hη (ν : Fin (n₁ + 1)) : splineIntercept (b₂ j) x (A₂ j) ν =
      -splineSlope (c₂ j) (A₂ j) ν * twoHiddenZeroKnot x A₂ c₂ b₂ j ν := by
    have hμν := hμ j ν; rw [twoHiddenZeroKnot_def, reluCompZeroKnot_def]
    simp only [ne_eq, hμν, not_false_eq_true, ↓reduceIte]; field_simp [hμν]
  have hcont := splineSlope_mul_knot_add_intercept_succ (c₂ j) (b₂ j) x (A₂ j) k
  rw [hη k.succ, hη k.castSucc] at hcont
  rw [← mul_div_cancel_right₀ (splineSlope (c₂ j) (A₂ j) k.succ) (sub_ne_zero.mpr hxk),
    show splineSlope (c₂ j) (A₂ j) k.succ * (x k - twoHiddenZeroKnot x A₂ c₂ b₂ j k.succ) =
      splineSlope (c₂ j) (A₂ j) k.castSucc * (x k - twoHiddenZeroKnot x A₂ c₂ b₂ j k.castSucc) by
      linarith, mul_div_assoc]

/-- **Lemma 3.8 (`\label{lem2}`, closed form `\label{rec1}`)**: When all $\mu_{j,\nu} \neq 0$ and
$x_{j,\nu} \in (x_\nu, x_{\nu+1})$, $\mu_{j,\nu} = c_j^{(2)} \prod_{\ell=1}^\nu
\frac{x_\ell - x_{j,\ell-1}}{x_\ell - x_{j,\ell}}$ with $\mathrm{sign}(\mu_{j,\nu}) =
(-1)^\nu \mathrm{sign}(c_j^{(2)})$ and $c_j^{(2)} \neq 0$. -/
theorem splineSlope_eq_mul_knotSlopeProd {n₁ n₂ : ℕ} (x : Fin n₁ → ℝ)
    (A₂ : Matrix (Fin n₂) (Fin n₁) ℝ) (c₂ b₂ : Fin n₂ → ℝ)
    (hμ : ∀ (j : Fin n₂) (ν : Fin (n₁ + 1)), splineSlope (c₂ j) (A₂ j) ν ≠ 0)
    (hcell : ∀ (j : Fin n₂) (ν : Fin (n₁ + 1)), twoHiddenZeroKnot x A₂ c₂ b₂ j ν ∈ knotCell x ν) :
    (∀ j : Fin n₂, splineSlope (c₂ j) (A₂ j) 0 = c₂ j ∧ c₂ j ≠ 0) ∧
    (∀ (j : Fin n₂) (ν : Fin (n₁ + 1)),
      splineSlope (c₂ j) (A₂ j) ν = c₂ j * knotSlopeProd x (twoHiddenZeroKnot x A₂ c₂ b₂) j ν) ∧
    (∀ (j : Fin n₂) (ν : Fin (n₁ + 1)),
      Real.sign (splineSlope (c₂ j) (A₂ j) ν) = (-1 : ℝ) ^ ν.val * Real.sign (c₂ j)) ∧
    (IsSignVector c₂ → ∀ j : Fin n₂, c₂ j = Real.sign (c₂ j) ∧ (c₂ j = -1 ∨ c₂ j = 1)) := by
  have hc₂_ne (j : Fin n₂) : c₂ j ≠ 0 := by simpa [splineSlope_zero] using hμ j 0
  have hrec (j : Fin n₂) : ∀ ν : Fin (n₁ + 1),
      splineSlope (c₂ j) (A₂ j) ν = c₂ j * knotSlopeProd x (twoHiddenZeroKnot x A₂ c₂ b₂) j ν :=
    Fin.induction (by simp) fun k ih ↦ by
      rw [splineSlope_succ_eq_mul_knot_ratio x A₂ c₂ b₂ hμ j k
        (knotCell_lt_succ (hcell j k.succ)).ne, ih, knotSlopeProd_succ, mul_assoc]
  refine ⟨fun j ↦ ⟨splineSlope_zero _ _, hc₂_ne j⟩, hrec, fun j ν ↦ ?_, fun hc₂ j ↦ ?_⟩
  · rw [hrec j ν, sign_mul_eq, (knotSlopeProd_ne_zero_and_sign (hcell j) ν).2, mul_comm]
  · have hmem := isSignVector_iff.mp hc₂ j; exact ⟨(sign_eq_self_iff_mem.mpr hmem).symm,
      hmem.elim Or.inl (fun h ↦ h.elim (fun h0 ↦ absurd h0 (hc₂_ne j)) Or.inr)⟩

/-- **Remark (`Relu_spline.tex`, lines 667–670)**: Under $\mu_{j,\nu} \neq 0$ and
$x_{j,\nu} \in (x_\nu, x_{\nu+1})$, $f_{2,j}(x_k) \neq 0$ with alternating sign
$\mathrm{sign}(f_{2,j}(x_k)) = (-1)^k \mathrm{sign}(c_j^{(2)}) = (-1)^k \mathrm{sign}(f_{2,j}(x_0))$
(`0`-indexed) and $f_{2,j}(x_{j,\nu}) = 0$. -/
theorem twoHiddenSubSpline_knot_sign_and_zero {n₁ n₂ : ℕ} {x : Fin n₁ → ℝ} (hx : StrictMono x)
    (A₂ : Matrix (Fin n₂) (Fin n₁) ℝ) (c₂ b₂ : Fin n₂ → ℝ)
    (hμ : ∀ (j : Fin n₂) (ν : Fin (n₁ + 1)), splineSlope (c₂ j) (A₂ j) ν ≠ 0)
    (hcell : ∀ (j : Fin n₂) (ν : Fin (n₁ + 1)), twoHiddenZeroKnot x A₂ c₂ b₂ j ν ∈ knotCell x ν) :
    (∀ (j : Fin n₂) (k : Fin n₁), twoHiddenSubSpline x A₂ c₂ b₂ j (x k) ≠ 0 ∧
      Real.sign (twoHiddenSubSpline x A₂ c₂ b₂ j (x k)) = (-1 : ℝ) ^ k.val * Real.sign (c₂ j)) ∧
    (∀ (hn₁ : 1 ≤ n₁) (j : Fin n₂) (k : Fin n₁), Real.sign (twoHiddenSubSpline x A₂ c₂ b₂ j (x k)) =
      (-1 : ℝ) ^ k.val * Real.sign (twoHiddenSubSpline x A₂ c₂ b₂ j (x ⟨0, hn₁⟩))) ∧
    (∀ (j : Fin n₂) (ν : Fin (n₁ + 1)),
      twoHiddenSubSpline x A₂ c₂ b₂ j (twoHiddenZeroKnot x A₂ c₂ b₂ j ν) = 0) := by
  have hslope := splineSlope_eq_mul_knotSlopeProd x A₂ c₂ b₂ hμ hcell
  have hsign (j : Fin n₂) (k : Fin n₁) : twoHiddenSubSpline x A₂ c₂ b₂ j (x k) ≠ 0 ∧
      Real.sign (twoHiddenSubSpline x A₂ c₂ b₂ j (x k)) = (-1 : ℝ) ^ k.val * Real.sign (c₂ j) := by
    have hμk := hμ j k.succ; have hval : twoHiddenSubSpline x A₂ c₂ b₂ j (x k) =
        splineSlope (c₂ j) (A₂ j) k.succ * (x k - twoHiddenZeroKnot x A₂ c₂ b₂ j k.succ) := by
      rw [twoHiddenSubSpline_def, cplSplineEval_knot_eq_succ (c₂ j) (b₂ j) hx.monotone (A₂ j) k,
        twoHiddenZeroKnot_def, reluCompZeroKnot_def]
      simp only [ne_eq, hμk, not_false_eq_true, ↓reduceIte]; field_simp [hμk]; ring
    have hdiff := sub_neg.mpr (knotCell_lt_succ (hcell j k.succ)); rw [hval]
    refine ⟨mul_ne_zero hμk hdiff.ne, ?_⟩
    rw [sign_mul_eq, hslope.2.2.1 j k.succ, Real.sign_of_neg hdiff, Fin.val_succ, pow_succ]; ring
  refine ⟨hsign, fun hn₁ j k ↦ by rw [(hsign j k).2, (hsign j ⟨0, hn₁⟩).2]; simp, fun j ν ↦ ?_⟩
  have hμν := hμ j ν; rw [twoHiddenSubSpline_def,
    cplSplineEval_eq_affine_on_knotCell (c₂ j) (b₂ j) x (A₂ j) ν (hcell j ν),
    twoHiddenZeroKnot_def, reluCompZeroKnot_def]
  simp only [ne_eq, hμν, not_false_eq_true, ↓reduceIte]; field_simp [hμν]; ring

/-! ### Corollary 3.10 and Corollary 3.11 -/

private lemma weight_formula_of_slope_and_cell {n₁ n₂ : ℕ} (x : Fin n₁ → ℝ)
    (A₂ : Matrix (Fin n₂) (Fin n₁) ℝ) (c₂ b₂ : Fin n₂ → ℝ)
    (hμ : ∀ (j : Fin n₂) (ν : Fin (n₁ + 1)), splineSlope (c₂ j) (A₂ j) ν ≠ 0)
    (hcell : ∀ (j : Fin n₂) (ν : Fin (n₁ + 1)), twoHiddenZeroKnot x A₂ c₂ b₂ j ν ∈ knotCell x ν)
    (j : Fin n₂) (k : Fin n₁) : A₂ j k = c₂ j *
      ((twoHiddenZeroKnot x A₂ c₂ b₂ j k.succ - twoHiddenZeroKnot x A₂ c₂ b₂ j k.castSucc) /
        (x k - twoHiddenZeroKnot x A₂ c₂ b₂ j k.succ)) *
      knotSlopeProd x (twoHiddenZeroKnot x A₂ c₂ b₂) j k.castSucc := by
  have hslope := splineSlope_eq_mul_knotSlopeProd x A₂ c₂ b₂ hμ hcell
  rw [show A₂ j k = splineSlope (c₂ j) (A₂ j) k.succ - splineSlope (c₂ j) (A₂ j) k.castSucc by
    rw [splineSlope_succ]; ring, hslope.2.1 j k.succ, hslope.2.1 j k.castSucc, knotSlopeProd_succ]
  field_simp [ne_of_lt (sub_neg.mpr (knotCell_lt_succ (hcell j k.succ)))]; ring

/-- **Corollary 3.10**: Under maximal $(n_1 + 1)(n_2 + 1) - 1$
active breakpoints, $a_{j,k}^{(2)}$ is uniquely determined by `\label{ajk2}`, nonzero, with
$\mathrm{sign}(a_{j,k}^{(2)}) = \mathrm{sign}(\mu_{j,k}) = (-1)^k \mathrm{sign}(c_j^{(2)})$. -/
theorem weight_eq_of_maximal_breakpoints {n₁ n₂ : ℕ} {c₃ b₃ : ℝ} {x : Fin n₁ → ℝ}
    (hx : StrictMono x) {A₂ : Matrix (Fin n₂) (Fin n₁) ℝ} {A₃ c₂ b₂ : Fin n₂ → ℝ}
    (hmax : Set.ncard (activeBreakpointSet (twoHiddenNormEval c₃ b₃ x A₂ A₃ c₂ b₂)) =
      (n₁ + 1) * (n₂ + 1) - 1) (j : Fin n₂) (k : Fin n₁) :
    let x₂ := twoHiddenZeroKnot x A₂ c₂ b₂
    A₂ j k = splineSlope (c₂ j) (A₂ j) k.succ - splineSlope (c₂ j) (A₂ j) k.castSucc ∧
    A₂ j k = c₂ j * ((x₂ j k.succ - x₂ j k.castSucc) / (x k - x₂ j k.succ)) *
      knotSlopeProd x x₂ j k.castSucc ∧ A₂ j k ≠ 0 ∧
    Real.sign (A₂ j k) = Real.sign (splineSlope (c₂ j) (A₂ j) k.succ) ∧
    Real.sign (A₂ j k) = (-1 : ℝ) ^ (k.val + 1) * Real.sign (c₂ j) ∧
    (IsSignVector c₂ → Real.sign (A₂ j k) = (-1 : ℝ) ^ (k.val + 1) * c₂ j) := by
  dsimp only; have hsc := (maximal_breakpoints_twoHiddenNormEval hx hmax).2.2.2.2.2
  have hμ (j) (ν) : splineSlope (c₂ j) (A₂ j) ν ≠ 0 := (hsc j ν).1
  have hcell (j) (ν) : twoHiddenZeroKnot x A₂ c₂ b₂ j ν ∈ knotCell x ν := (hsc j ν).2
  have hslope := splineSlope_eq_mul_knotSlopeProd x A₂ c₂ b₂ hμ hcell
  have hform := weight_formula_of_slope_and_cell x A₂ c₂ b₂ hμ hcell j k
  have hstep := knot_step_ratio_neg (hcell j) k
  have hprod := knotSlopeProd_ne_zero_and_sign (hcell j) k.castSucc
  have hsgn : Real.sign (A₂ j k) = (-1 : ℝ) ^ (k.val + 1) * Real.sign (c₂ j) := by
    rw [hform, sign_mul_eq, sign_mul_eq, Real.sign_of_neg hstep, hprod.2, Fin.val_castSucc,
      pow_succ]; ring
  refine ⟨by rw [splineSlope_succ]; ring, hform, ?_, ?_, hsgn, fun hc₂ ↦ ?_⟩
  · rw [hform]; exact mul_ne_zero (mul_ne_zero (hslope.1 j).2 hstep.ne) hprod.1
  · rw [hsgn, hslope.2.2.1 j k.succ, Fin.val_succ]
  · rw [hsgn, ← (hslope.2.2.2 hc₂ j).1]

private lemma spline_coeffs_of_slope_and_cell {n₁ n₂ : ℕ} {x : Fin n₁ → ℝ} (hx : StrictMono x)
    (A₂ : Matrix (Fin n₂) (Fin n₁) ℝ) (A₃ c₂ b₂ : Fin n₂ → ℝ) (hc₂ : IsSignVector c₂)
    (hμ : ∀ (j : Fin n₂) (ν : Fin (n₁ + 1)), splineSlope (c₂ j) (A₂ j) ν ≠ 0)
    (hcell : ∀ (j : Fin n₂) (ν : Fin (n₁ + 1)), twoHiddenZeroKnot x A₂ c₂ b₂ j ν ∈ knotCell x ν) :
    (∀ j : Fin n₂, c₂ j = -1 ∨ c₂ j = 1) ∧
    (∀ j : Fin n₂, twoHiddenSplineAlpha2 x A₂ A₃ c₂ b₂ j 0 = A₃ j) ∧
    (∀ (j : Fin n₂) (ν : Fin (n₁ + 1)), twoHiddenSplineAlpha2 x A₂ A₃ c₂ b₂ j ν =
      A₃ j * |knotSlopeProd x (twoHiddenZeroKnot x A₂ c₂ b₂) j ν|) ∧
    (∀ ℓ : Fin n₁, twoHiddenSplineAlpha1 x A₂ A₃ c₂ b₂ ℓ = (1 / 2 : ℝ) * ∑ j : Fin n₂,
      A₃ j *
        ((twoHiddenZeroKnot x A₂ c₂ b₂ j ℓ.succ - twoHiddenZeroKnot x A₂ c₂ b₂ j ℓ.castSucc) /
          (x ℓ - twoHiddenZeroKnot x A₂ c₂ b₂ j ℓ.succ)) *
        knotSlopeProd x (twoHiddenZeroKnot x A₂ c₂ b₂) j ℓ.castSucc *
        ((-1 : ℝ) ^ ℓ.val + Real.sign (c₂ j))) := by
  have hslope := splineSlope_eq_mul_knotSlopeProd x A₂ c₂ b₂ hμ hcell
  have hc₂_pm (j : Fin n₂) : c₂ j = -1 ∨ c₂ j = 1 := (hslope.2.2.2 hc₂ j).2
  have habs_c₂ (j : Fin n₂) : |c₂ j| = 1 := by rcases hc₂_pm j with h | h <;> simp [h]
  have hα₂ (j : Fin n₂) (ν : Fin (n₁ + 1)) : twoHiddenSplineAlpha2 x A₂ A₃ c₂ b₂ j ν =
      A₃ j * |knotSlopeProd x (twoHiddenZeroKnot x A₂ c₂ b₂) j ν| := by
    have hc_mem : reluCompZeroKnot (c₂ j) (b₂ j) x (A₂ j) ν ∈ knotCell x ν :=
      twoHiddenZeroKnot_def x A₂ c₂ b₂ j ν ▸ hcell j ν
    rw [twoHiddenSplineAlpha2_def, reluCompNewWeight_of_mem _ _ _ _ (hμ j ν) hc_mem,
      hslope.2.1 j ν, abs_mul, habs_c₂ j, one_mul]
  have hsub_sign := (twoHiddenSubSpline_knot_sign_and_zero hx A₂ c₂ b₂ hμ hcell).1
  refine ⟨hc₂_pm, fun j ↦ by rw [hα₂ j 0, knotSlopeProd_zero, abs_one, mul_one], hα₂, fun ℓ ↦ ?_⟩
  rw [twoHiddenSplineAlpha1_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hw_aj := weight_formula_of_slope_and_cell x A₂ c₂ b₂ hμ hcell j ℓ
  have hfk_ne : cplSplineEval (c₂ j) (b₂ j) x (A₂ j) (x ℓ) ≠ 0 := by
    rw [← twoHiddenSubSpline_def]; exact (hsub_sign j ℓ).1
  have hfk_sgn : Real.sign (cplSplineEval (c₂ j) (b₂ j) x (A₂ j) (x ℓ)) =
      (-1 : ℝ) ^ ℓ.val * Real.sign (c₂ j) := by
    rw [← twoHiddenSubSpline_def]; exact (hsub_sign j ℓ).2
  have hcs : c₂ j = Real.sign (c₂ j) := (hslope.2.2.2 hc₂ j).1
  rw [reluCompOldWeight_def]; dsimp only
  by_cases hpos : 0 < cplSplineEval (c₂ j) (b₂ j) x (A₂ j) (x ℓ)
  · simp only [hpos, ↓reduceIte]
    have hs1 : (-1 : ℝ) ^ ℓ.val * c₂ j = 1 := by rw [hcs, ← hfk_sgn, Real.sign_of_pos hpos]
    have heq : (-1 : ℝ) ^ ℓ.val = c₂ j := by rcases hc₂_pm j with h | h <;> nlinarith
    rw [hw_aj, ← hcs, heq]; ring
  · simp only [hpos, hfk_ne, ↓reduceIte, mul_zero]
    have hs_neg : (-1 : ℝ) ^ ℓ.val * c₂ j = -1 := by
      rw [hcs, ← hfk_sgn, Real.sign_of_neg (lt_of_le_of_ne (not_lt.mp hpos) hfk_ne)]
    have h0 : (-1 : ℝ) ^ ℓ.val + c₂ j = 0 := by rcases hc₂_pm j with h | h <;> nlinarith
    rw [← hcs, h0]; ring

/-- **Corollary 3.11**: For sign-normalized $\mathbf{c}^{(2)}$ and maximal
$(n_1 + 1)(n_2 + 1) - 1$ active breakpoints, $\alpha_{j,\nu}$ and $\alpha_\ell$ are uniquely
determined by the knots and $\mathbf{A}^{(3)}$ ($a_j^{(3)} \neq 0$, $c_j^{(2)} \in \{-1, 1\}$), and
for $n_1 > 1$ the vector $\mathbf{c}^{(2)}$ contains both signs (hence $n_2 \ge 2$). -/
theorem spline_coeffs_of_maximal_breakpoints {n₁ n₂ : ℕ} {c₃ b₃ : ℝ} {x : Fin n₁ → ℝ}
    (hx : StrictMono x) {A₂ : Matrix (Fin n₂) (Fin n₁) ℝ} {A₃ c₂ b₂ : Fin n₂ → ℝ}
    (hc₂ : IsSignVector c₂)
    (hmax : Set.ncard (activeBreakpointSet (twoHiddenNormEval c₃ b₃ x A₂ A₃ c₂ b₂)) =
      (n₁ + 1) * (n₂ + 1) - 1) :
    let x₂ := twoHiddenZeroKnot x A₂ c₂ b₂
    (∀ j : Fin n₂, c₂ j = -1 ∨ c₂ j = 1) ∧ (∀ j : Fin n₂, A₃ j ≠ 0) ∧
    (∀ j : Fin n₂, twoHiddenSplineAlpha2 x A₂ A₃ c₂ b₂ j 0 = A₃ j) ∧
    (∀ (j : Fin n₂) (ν : Fin (n₁ + 1)),
      twoHiddenSplineAlpha2 x A₂ A₃ c₂ b₂ j ν = A₃ j * |knotSlopeProd x x₂ j ν|) ∧
    (∀ ℓ : Fin n₁, twoHiddenSplineAlpha1 x A₂ A₃ c₂ b₂ ℓ = (1 / 2 : ℝ) * ∑ j : Fin n₂,
      A₃ j * ((x₂ j ℓ.succ - x₂ j ℓ.castSucc) / (x ℓ - x₂ j ℓ.succ)) *
        knotSlopeProd x x₂ j ℓ.castSucc * ((-1 : ℝ) ^ ℓ.val + Real.sign (c₂ j))) ∧
    (1 < n₁ →
      (∃ j₁ j₂ : Fin n₂, j₁ ≠ j₂ ∧ Real.sign (c₂ j₁) ≠ Real.sign (c₂ j₂)) ∧ 2 ≤ n₂) := by
  obtain ⟨hα₁_ne, _, _, _, hA₃_ne, hsc⟩ := maximal_breakpoints_twoHiddenNormEval hx hmax
  have hμ (j) (ν) : splineSlope (c₂ j) (A₂ j) ν ≠ 0 := (hsc j ν).1
  have hcell (j) (ν) : twoHiddenZeroKnot x A₂ c₂ b₂ j ν ∈ knotCell x ν := (hsc j ν).2
  obtain ⟨hc₂_pm, hα₂_0, hα₂, hα₁⟩ := spline_coeffs_of_slope_and_cell hx A₂ A₃ c₂ b₂ hc₂ hμ hcell
  refine ⟨hc₂_pm, hA₃_ne, hα₂_0, hα₂, hα₁, fun hn₁ ↦ ?_⟩
  have hex : ∃ j₁ j₂ : Fin n₂, j₁ ≠ j₂ ∧ Real.sign (c₂ j₁) ≠ Real.sign (c₂ j₂) := by
    by_contra hall; push Not at hall; by_cases hn₂ : n₂ = 0
    · subst hn₂; exact hα₁_ne ⟨0, by omega⟩ (by simp [twoHiddenSplineAlpha1_def])
    · let j₀ : Fin n₂ := ⟨0, Nat.pos_of_ne_zero hn₂⟩
      have hsame (j : Fin n₂) : Real.sign (c₂ j) = Real.sign (c₂ j₀) :=
        if hj : j = j₀ then hj ▸ rfl else hall j j₀ hj
      have hcs₀ := ((splineSlope_eq_mul_knotSlopeProd x A₂ c₂ b₂ hμ hcell).2.2.2 hc₂ j₀).1
      rcases hc₂_pm j₀ with hc₀ | hc₀
      · exact hα₁_ne ⟨0, by omega⟩ (by
          rw [hα₁ ⟨0, by omega⟩, Finset.sum_eq_zero fun j _ ↦ ?_, mul_zero]
          rw [hsame j, ← hcs₀, hc₀]; ring)
      · exact hα₁_ne ⟨1, hn₁⟩ (by
          rw [hα₁ ⟨1, hn₁⟩, Finset.sum_eq_zero fun j _ ↦ ?_, mul_zero]
          rw [hsame j, ← hcs₀, hc₀]; ring)
  rcases hex with ⟨j₁, j₂, hjne, hsne⟩; have := Fin.val_ne_of_ne hjne
  exact ⟨⟨j₁, j₂, hjne, hsne⟩, by omega⟩
/-! ### Theorem 3.12 and Theorem 3.7 -/
/-- Alternating source-channel vector `c₂ j = (-1)^j.val` in Theorem 3.12. -/
def constructedTwoHiddenC2 (n₂ : ℕ) : Fin n₂ → ℝ := fun j ↦ (-1 : ℝ) ^ j.val
theorem constructedTwoHiddenC2_def (n₂ : ℕ) :
    constructedTwoHiddenC2 n₂ = fun j ↦ (-1 : ℝ) ^ j.val := by rfl
@[simp] theorem constructedTwoHiddenC2_apply (n₂ : ℕ) (j : Fin n₂) :
    constructedTwoHiddenC2 n₂ j = (-1 : ℝ) ^ j.val := by rfl
/-- Second-layer bias vector $\mathbf{b}^{(2)} = (-x_{j,0} c_j^{(2)})_{j=1}^{n_2}$. -/
def constructedTwoHiddenB2 {n₁ n₂ : ℕ} (x₂ : Fin n₂ → Fin (n₁ + 1) → ℝ) : Fin n₂ → ℝ :=
  fun j ↦ -x₂ j 0 * constructedTwoHiddenC2 n₂ j
theorem constructedTwoHiddenB2_def {n₁ n₂ : ℕ} (x₂ : Fin n₂ → Fin (n₁ + 1) → ℝ) :
    constructedTwoHiddenB2 x₂ = fun j ↦ -x₂ j 0 * constructedTwoHiddenC2 n₂ j := by rfl
@[simp] theorem constructedTwoHiddenB2_apply {n₁ n₂ : ℕ} (x₂ : Fin n₂ → Fin (n₁ + 1) → ℝ)
    (j : Fin n₂) : constructedTwoHiddenB2 x₂ j = -x₂ j 0 * (-1 : ℝ) ^ j.val := by rfl
/-- Target interval slopes $\mu_{j,\nu}$ in Theorem 3.12. -/
noncomputable def constructedTwoHiddenMu {n₁ n₂ : ℕ} (x : Fin n₁ → ℝ)
    (x₂ : Fin n₂ → Fin (n₁ + 1) → ℝ) (j : Fin n₂) (ν : Fin (n₁ + 1)) : ℝ :=
  (-1 : ℝ) ^ j.val * knotSlopeProd x x₂ j ν
theorem constructedTwoHiddenMu_def {n₁ n₂ : ℕ} (x : Fin n₁ → ℝ)
    (x₂ : Fin n₂ → Fin (n₁ + 1) → ℝ) (j : Fin n₂) (ν : Fin (n₁ + 1)) :
    constructedTwoHiddenMu x x₂ j ν = (-1 : ℝ) ^ j.val * knotSlopeProd x x₂ j ν := by rfl
/-- Constructed weight matrix $\mathbf{A}^{(2)}$ with $a_{j,k}^{(2)} = \mu_{j,k} - \mu_{j,k-1}$. -/
noncomputable def constructedTwoHiddenA2 {n₁ n₂ : ℕ} (x : Fin n₁ → ℝ)
    (x₂ : Fin n₂ → Fin (n₁ + 1) → ℝ) : Matrix (Fin n₂) (Fin n₁) ℝ :=
  Matrix.of fun j k ↦
    constructedTwoHiddenMu x x₂ j k.succ - constructedTwoHiddenMu x x₂ j k.castSucc
theorem constructedTwoHiddenA2_def {n₁ n₂ : ℕ} (x : Fin n₁ → ℝ)
    (x₂ : Fin n₂ → Fin (n₁ + 1) → ℝ) : constructedTwoHiddenA2 x x₂ = Matrix.of fun j k ↦
      constructedTwoHiddenMu x x₂ j k.succ - constructedTwoHiddenMu x x₂ j k.castSucc := by rfl
@[simp] theorem constructedTwoHiddenA2_apply {n₁ n₂ : ℕ} (x : Fin n₁ → ℝ)
    (x₂ : Fin n₂ → Fin (n₁ + 1) → ℝ) (j : Fin n₂) (k : Fin n₁) : constructedTwoHiddenA2 x x₂ j k =
      constructedTwoHiddenMu x x₂ j k.succ - constructedTwoHiddenMu x x₂ j k.castSucc := by rfl
private lemma half_neg_one_pow_add (j ℓ : ℕ) :
    (1 / 2 : ℝ) * ((-1 : ℝ) ^ ℓ + (-1 : ℝ) ^ j) = if Even (j + ℓ) then (-1 : ℝ) ^ ℓ else 0 := by
  rcases Nat.even_or_odd j with hj | hj <;> rcases Nat.even_or_odd ℓ with hℓ | hℓ
  · simp [hj.add hℓ, hj.neg_one_pow, hℓ.neg_one_pow]; norm_num
  · simp [Nat.not_even_iff_odd.mpr (hj.add_odd hℓ), hj.neg_one_pow, hℓ.neg_one_pow]
  · simp [Nat.not_even_iff_odd.mpr (hj.add_even hℓ), hj.neg_one_pow, hℓ.neg_one_pow]
  · simp [hj.add_odd hℓ, hj.neg_one_pow, hℓ.neg_one_pow]; norm_num
/-- **Theorem 3.12**: Explicit construction of
$f_3 \in \mathcal{Y}_{n_1,n_2}$ ($n_2 \ge 2$) realizing ordered knots $x_1 < \dots < x_{n_1}$ and
cell-separated knots $x_{j,\nu} \in (x_\nu, x_{\nu+1})$ as $(n_1 + 1)(n_2 + 1) - 1$ active
breakpoints with closed-form spline coefficients `\label{f3spline}`. -/
theorem constructedTwoHidden_maximal_breakpoints {n₁ n₂ : ℕ} (hn₂ : 2 ≤ n₂) (c₃ b₃ : ℝ)
    {x : Fin n₁ → ℝ} (hx : StrictMono x) {x₂ : Fin n₂ → Fin (n₁ + 1) → ℝ}
    (hcell : ∀ j ν, x₂ j ν ∈ knotCell x ν) (hdist : ∀ ν j₁ j₂, x₂ j₁ ν = x₂ j₂ ν → j₁ = j₂)
    {A₃ : Fin n₂ → ℝ} (hA₃ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ j : Fin n₂, Real.sign (A₃ j) = s * (-1 : ℝ) ^ (j.val + 1)) :
    let c₂ := constructedTwoHiddenC2 n₂; let b₂ := constructedTwoHiddenB2 x₂
    let A₂ := constructedTwoHiddenA2 x x₂; let f₃ := twoHiddenNormEval c₃ b₃ x A₂ A₃ c₂ b₂
    (f₃ ∈ twoHiddenSpace n₁ n₂ ∧ twoHiddenZeroKnot x A₂ c₂ b₂ = x₂) ∧
    (∀ t, f₃ t = twoHiddenSplineQ1 c₃ A₃ c₂ * t + twoHiddenSplineQ0 b₃ A₃ c₂ b₂ +
      (∑ ℓ, twoHiddenSplineAlpha1 x A₂ A₃ c₂ b₂ ℓ * relu (t - x ℓ)) +
      (∑ j, ∑ ν, twoHiddenSplineAlpha2 x A₂ A₃ c₂ b₂ j ν * relu (t - x₂ j ν))) ∧
    ((∀ j, twoHiddenSplineAlpha2 x A₂ A₃ c₂ b₂ j 0 = A₃ j ∧ A₃ j ≠ 0) ∧
      ∀ j ν, twoHiddenSplineAlpha2 x A₂ A₃ c₂ b₂ j ν = A₃ j * |knotSlopeProd x x₂ j ν| ∧
        twoHiddenSplineAlpha2 x A₂ A₃ c₂ b₂ j ν ≠ 0) ∧
    (∀ ℓ, twoHiddenSplineAlpha1 x A₂ A₃ c₂ b₂ ℓ = (-1 : ℝ) ^ ℓ.val *
      (∑ j ∈ Finset.univ.filter (fun j : Fin n₂ ↦ Even (j.val + ℓ.val)),
        A₃ j * ((x₂ j ℓ.succ - x₂ j ℓ.castSucc) / (x ℓ - x₂ j ℓ.succ)) *
          knotSlopeProd x x₂ j ℓ.castSucc) ∧
      twoHiddenSplineAlpha1 x A₂ A₃ c₂ b₂ ℓ ≠ 0) ∧
    (twoHiddenSplineQ1 c₃ A₃ c₂ =
        c₃ - (∑ j ∈ Finset.univ.filter (fun j : Fin n₂ ↦ Even (j.val + 1)), A₃ j) ∧
      twoHiddenSplineQ0 b₃ A₃ c₂ b₂ =
        b₃ + ∑ j ∈ Finset.univ.filter (fun j : Fin n₂ ↦ Even (j.val + 1)), A₃ j * x₂ j 0) ∧
    (activeBreakpointSet f₃ = Set.range x ∪ {z | ∃ j ν, x₂ j ν = z} ∧
      Set.ncard (activeBreakpointSet f₃) = (n₁ + 1) * (n₂ + 1) - 1) := by
  classical
  dsimp only; let c₂ := constructedTwoHiddenC2 n₂; let b₂ := constructedTwoHiddenB2 x₂
  let A₂ := constructedTwoHiddenA2 x x₂; let f₃ := twoHiddenNormEval c₃ b₃ x A₂ A₃ c₂ b₂
  have hmem : f₃ ∈ twoHiddenSpace n₁ n₂ := mem_twoHiddenSpace_iff.mpr
    ⟨c₃, b₃, fun _ ↦ 1, -x, A₂, A₃, c₂, b₂, twoHiddenNormEval_def c₃ b₃ x A₂ A₃ c₂ b₂⟩
  have hslope_eq (j : Fin n₂) : ∀ ν : Fin (n₁ + 1),
      splineSlope (c₂ j) (A₂ j) ν = constructedTwoHiddenMu x x₂ j ν :=
    Fin.induction (by simp [c₂, constructedTwoHiddenMu]) fun k ih ↦ by
      rw [splineSlope_succ, ih]; simp [A₂]
  have hμ_ne (j : Fin n₂) (ν : Fin (n₁ + 1)) : splineSlope (c₂ j) (A₂ j) ν ≠ 0 := by
    rw [hslope_eq, constructedTwoHiddenMu_def]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (knotSlopeProd_ne_zero_and_sign (hcell j) ν).1
  have hη_eq (j : Fin n₂) : ∀ ν : Fin (n₁ + 1),
      splineIntercept (b₂ j) x (A₂ j) ν = -constructedTwoHiddenMu x x₂ j ν * x₂ j ν :=
    Fin.induction (by simp [b₂, constructedTwoHiddenMu_def]; ring) fun k ih ↦ by
      have hmurec : constructedTwoHiddenMu x x₂ j k.succ * (x k - x₂ j k.succ) =
          constructedTwoHiddenMu x x₂ j k.castSucc * (x k - x₂ j k.castSucc) := by
        rw [constructedTwoHiddenMu_def, constructedTwoHiddenMu_def, knotSlopeProd_succ]
        field_simp [ne_of_lt (sub_neg.mpr (knotCell_lt_succ (hcell j k.succ)))]
      rw [splineIntercept_succ, ih]; simp only [A₂, constructedTwoHiddenA2_apply]; linarith
  have hzero_eq : twoHiddenZeroKnot x A₂ c₂ b₂ = x₂ := by
    ext j ν; have hmune : constructedTwoHiddenMu x x₂ j ν ≠ 0 := hslope_eq j ν ▸ hμ_ne j ν
    rw [twoHiddenZeroKnot_def, reluCompZeroKnot_def, hη_eq j ν, hslope_eq j ν]
    simp only [ne_eq, hmune, not_false_eq_true, ↓reduceIte]; field_simp [hmune]
  have hc₂_sign : IsSignVector c₂ := isSignVector_iff.mpr fun j ↦
    (neg_one_pow_eq_or ℝ j.val).elim (fun h ↦ Or.inr (Or.inr h)) Or.inl
  obtain ⟨_, hα₂_0, hα₂_raw, hα₁_raw⟩ :=
    spline_coeffs_of_slope_and_cell hx A₂ A₃ c₂ b₂ hc₂_sign hμ_ne (hzero_eq.symm ▸ hcell)
  rw [hzero_eq] at hα₂_raw hα₁_raw; obtain ⟨s, hs_pm, hs_A₃⟩ := hA₃
  have hs_ne : s ≠ 0 := by rcases hs_pm with rfl | rfl <;> norm_num
  have hA₃_ne (j : Fin n₂) : A₃ j ≠ 0 := fun h0 ↦ by
    have hsgn := hs_A₃ j; rw [h0, Real.sign_zero] at hsgn
    exact mul_ne_zero hs_ne (pow_ne_zero _ (by norm_num)) hsgn.symm
  have hmo2_f₃ (t) : f₃ t = twoHiddenSplineQ1 c₃ A₃ c₂ * t + twoHiddenSplineQ0 b₃ A₃ c₂ b₂ +
      (∑ ℓ, twoHiddenSplineAlpha1 x A₂ A₃ c₂ b₂ ℓ * relu (t - x ℓ)) +
      (∑ j, ∑ ν, twoHiddenSplineAlpha2 x A₂ A₃ c₂ b₂ j ν * relu (t - x₂ j ν)) := by
    simpa only [f₃, hzero_eq] using (twoHiddenNormEval_eq_mo2 c₃ b₃ hx A₂ A₃ c₂ b₂).1 t
  have hα₂_ne (j : Fin n₂) (ν : Fin (n₁ + 1)) : twoHiddenSplineAlpha2 x A₂ A₃ c₂ b₂ j ν ≠ 0 := by
    rw [hα₂_raw j ν]
    exact mul_ne_zero (hA₃_ne j) (abs_ne_zero.mpr (knotSlopeProd_ne_zero_and_sign (hcell j) ν).1)
  have hα₁_form (ℓ : Fin n₁) : twoHiddenSplineAlpha1 x A₂ A₃ c₂ b₂ ℓ = (-1 : ℝ) ^ ℓ.val *
      ∑ j ∈ Finset.univ.filter (fun j : Fin n₂ ↦ Even (j.val + ℓ.val)),
        A₃ j * ((x₂ j ℓ.succ - x₂ j ℓ.castSucc) / (x ℓ - x₂ j ℓ.succ)) *
          knotSlopeProd x x₂ j ℓ.castSucc := by
    rw [hα₁_raw ℓ, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show Real.sign (c₂ j) = (-1 : ℝ) ^ j.val from sign_neg_one_pow j.val]
    let K := A₃ j * ((x₂ j ℓ.succ - x₂ j ℓ.castSucc) / (x ℓ - x₂ j ℓ.succ)) *
      knotSlopeProd x x₂ j ℓ.castSucc
    change (1 / 2 : ℝ) * (K * ((-1 : ℝ) ^ ℓ.val + (-1 : ℝ) ^ j.val)) = _
    rw [show (1 / 2 : ℝ) * (K * ((-1 : ℝ) ^ ℓ.val + (-1 : ℝ) ^ j.val)) =
      K * ((1 / 2 : ℝ) * ((-1 : ℝ) ^ ℓ.val + (-1 : ℝ) ^ j.val)) by ring,
      half_neg_one_pow_add j.val ℓ.val]; split_ifs <;> ring
  have hα₁_ne (ℓ : Fin n₁) : twoHiddenSplineAlpha1 x A₂ A₃ c₂ b₂ ℓ ≠ 0 := by
    rw [hα₁_form ℓ]; refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
    let F := Finset.univ.filter fun j : Fin n₂ ↦ Even (j.val + ℓ.val); have hF : F.Nonempty := by
      rcases Nat.even_or_odd ℓ.val with hℓ | ⟨m, hm⟩
      · exact ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hℓ⟩⟩
      · exact ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, m + 1, by simp [hm]; omega⟩⟩
    have hpos_sum : 0 < ∑ j ∈ F, s * (A₃ j * ((x₂ j ℓ.succ - x₂ j ℓ.castSucc) /
        (x ℓ - x₂ j ℓ.succ)) * knotSlopeProd x x₂ j ℓ.castSucc) := by
      refine Finset.sum_pos (fun j hj ↦ ?_) hF
      rw [pos_iff_sign_eq_one, sign_mul_eq, sign_mul_eq, sign_mul_eq, hs_A₃ j,
        Real.sign_of_neg (knot_step_ratio_neg (hcell j) ℓ),
        (knotSlopeProd_ne_zero_and_sign (hcell j) ℓ.castSucc).2, Fin.val_castSucc]
      have hss : s.sign * s = 1 := by rcases hs_pm with rfl | rfl <;> norm_num [Real.sign_of_neg]
      calc Real.sign s * (s * (-1 : ℝ) ^ (j.val + 1) * -1 * (-1 : ℝ) ^ ℓ.val)
          = (Real.sign s * s) * ((-1 : ℝ) ^ (j.val + ℓ.val) * ((-1 : ℝ) * -1)) := by
            rw [pow_succ, pow_add]; ring
        _ = 1 := by rw [hss, Even.neg_one_pow (Finset.mem_filter.mp hj).2]; ring
    rw [← Finset.mul_sum] at hpos_sum; intro hsum0; rw [hsum0, mul_zero] at hpos_sum; linarith
  have hq₁_eq : twoHiddenSplineQ1 c₃ A₃ c₂ =
      c₃ - ∑ j ∈ Finset.univ.filter (fun j : Fin n₂ ↦ Even (j.val + 1)), A₃ j := by
    rw [twoHiddenSplineQ1_def, Finset.sum_filter]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases Nat.even_or_odd j.val with hj | hj
    · simp [Nat.not_even_iff_odd.mpr (hj.add_odd odd_one), c₂, hj.neg_one_pow]
    · simp [hj.add_odd odd_one, c₂, hj.neg_one_pow]
  have hq₀_eq : twoHiddenSplineQ0 b₃ A₃ c₂ b₂ =
      b₃ + ∑ j ∈ Finset.univ.filter (fun j : Fin n₂ ↦ Even (j.val + 1)), A₃ j * x₂ j 0 := by
    rw [twoHiddenSplineQ0_def, Finset.sum_filter]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [reluCompIntercept_def]; rcases Nat.even_or_odd j.val with hj | hj
    · simp [Nat.not_even_iff_odd.mpr (hj.add_odd odd_one), c₂, hj.neg_one_pow,
        show ¬ (1 : ℝ) < 0 by norm_num, show (1 : ℝ) ≠ 0 by norm_num]
    · simp [hj.add_odd odd_one, c₂, b₂, hj.neg_one_pow]
  let z : Fin n₁ ⊕ (Fin n₂ × Fin (n₁ + 1)) → ℝ := Sum.elim x (fun p ↦ x₂ p.1 p.2)
  have hz_inj : Function.Injective z := by
    rintro (k₁ | p₁) (k₂ | p₂) hab
    · exact congrArg Sum.inl (hx.injective hab)
    · change x k₁ = x₂ p₂.1 p₂.2 at hab
      exact False.elim (knot_notMem_knotCell x p₂.2 k₁ (hab ▸ hcell p₂.1 p₂.2))
    · change x₂ p₁.1 p₁.2 = x k₂ at hab
      exact False.elim (knot_notMem_knotCell x p₁.2 k₂ (hab.symm ▸ hcell p₁.1 p₁.2))
    · change x₂ p₁.1 p₁.2 = x₂ p₂.1 p₂.2 at hab
      have hν : p₁.2 = p₂.2 := by
        by_contra hne; exact Set.disjoint_left.mp (disjoint_knotCell x hne) (hcell p₁.1 p₁.2)
          (hab.symm ▸ hcell p₂.1 p₂.2)
      exact congrArg Sum.inr (Prod.ext (hdist p₁.2 p₁.1 p₂.1 (by simpa [hν] using hab)) hν)
  obtain ⟨e, he_cpl⟩ := twoLevel_eq_cplSplineEval (twoHiddenSplineQ1 c₃ A₃ c₂)
    (twoHiddenSplineQ0 b₃ A₃ c₂ b₂) x (twoHiddenSplineAlpha1 x A₂ A₃ c₂ b₂)
    x₂ (twoHiddenSplineAlpha2 x A₂ A₃ c₂ b₂)
  have hf_cpl := (funext hmo2_f₃).trans he_cpl
  have hact_range : activeBreakpointSet f₃ = Set.range z := by
    rw [hf_cpl, activeBreakpointSet_cplSplineEval _ _ (hz_inj.comp e.symm.injective)]
    have huniv : {r | (Sum.elim (twoHiddenSplineAlpha1 x A₂ A₃ c₂ b₂)
        (fun p ↦ twoHiddenSplineAlpha2 x A₂ A₃ c₂ b₂ p.1 p.2) ∘ e.symm) r ≠ 0} = Set.univ := by
      ext r; rcases h : e.symm r with k | ⟨j, ν⟩ <;> simp [Function.comp_apply, h, hα₁_ne, hα₂_ne]
    rw [huniv, Set.image_univ]; ext u
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨e.symm r, hr⟩, fun ⟨i, hi⟩ ↦ ⟨e i, by simp [z, hi]⟩⟩
  have hncard : Set.ncard (activeBreakpointSet f₃) = (n₁ + 1) * (n₂ + 1) - 1 := by
    rw [hact_range, Set.ncard_range_of_injective hz_inj, Nat.card_eq_fintype_card,
      Fintype.card_congr e, Fintype.card_fin]
  exact ⟨⟨hmem, hzero_eq⟩, hmo2_f₃,
    ⟨fun j ↦ ⟨hα₂_0 j, hA₃_ne j⟩, fun j ν ↦ ⟨hα₂_raw j ν, hα₂_ne j ν⟩⟩,
    fun ℓ ↦ ⟨hα₁_form ℓ, hα₁_ne ℓ⟩, ⟨hq₁_eq, hq₀_eq⟩,
    ⟨hact_range.trans (range_sumElim_knots x x₂), hncard⟩⟩
/-- **Theorem 3.7**: For $n_2 \ge 2$ and any finite set $S \subset \mathbb{R}$
of $(n_1 + 1)(n_2 + 1) - 1$ prescribed pairwise distinct breakpoints, there exists
$f_3 \in \mathcal{Y}_{n_1,n_2}$ whose active breakpoint set is $S$. -/
theorem exists_twoHiddenSpace_activeBreakpointSet_eq {n₁ n₂ : ℕ} (hn₂ : 2 ≤ n₂) (S : Finset ℝ)
    (hS : S.card = (n₁ + 1) * (n₂ + 1) - 1) :
    ∃ f₃ ∈ twoHiddenSpace n₁ n₂, activeBreakpointSet f₃ = ↑S ∧
      Set.ncard (activeBreakpointSet f₃) = (n₁ + 1) * (n₂ + 1) - 1 := by
  let N := (n₁ + 1) * (n₂ + 1) - 1
  have hN_eq : N = n₂ + n₁ * (n₂ + 1) := by
    (have : (n₁ + 1) * (n₂ + 1) = n₂ + n₁ * (n₂ + 1) + 1 := by ring); omega
  let z : Fin N → ℝ := S.orderEmbOfFin hS; have hz : StrictMono z := (S.orderEmbOfFin hS).strictMono
  let x : Fin n₁ → ℝ := fun k ↦ z ⟨n₂ + k.val * (n₂ + 1), by have := k.isLt; nlinarith⟩
  let x₂ : Fin n₂ → Fin (n₁ + 1) → ℝ := fun j ↦ Fin.cases (z ⟨j.val, by have := j.isLt; omega⟩)
    (fun k ↦ z ⟨n₂ + k.val * (n₂ + 1) + 1 + j.val, by have := k.isLt; have := j.isLt; nlinarith⟩)
  have hx : StrictMono x := fun k₁ k₂ hk ↦
    hz (Fin.mk_lt_mk.mpr (by change k₁.val < k₂.val at hk; nlinarith))
  have hcell (j : Fin n₂) : ∀ ν : Fin (n₁ + 1), x₂ j ν ∈ knotCell x ν :=
    Fin.cases
      (by rw [mem_knotCell_iff]; simp only [Fin.val_zero, Nat.not_lt_zero, false_implies,
            implies_true, true_and, Nat.zero_le, x₂, Fin.cases_zero]
          exact fun m _ ↦ hz (Fin.mk_lt_mk.mpr (by have := j.isLt; nlinarith)))
      (fun k ↦ by
        rw [mem_knotCell_iff]; simp only [Fin.val_succ, x₂, Fin.cases_succ]
        exact ⟨fun m hm ↦ hz (Fin.mk_lt_mk.mpr (by nlinarith)),
          fun m hm ↦ hz (Fin.mk_lt_mk.mpr (by have := j.isLt; nlinarith))⟩)
  have hdist : ∀ (ν : Fin (n₁ + 1)) (j₁ j₂ : Fin n₂), x₂ j₁ ν = x₂ j₂ ν → j₁ = j₂ :=
    Fin.cases (fun j₁ j₂ h ↦ Fin.ext (Fin.mk.inj (hz.injective h))) fun k j₁ j₂ h ↦ by
      have hinj := Fin.mk.inj (hz.injective h); exact Fin.ext (by omega)
  let A₃ : Fin n₂ → ℝ := fun j ↦ (-1 : ℝ) ^ (j.val + 1)
  have hthm := constructedTwoHidden_maximal_breakpoints hn₂ 0 0 hx hcell hdist (A₃ := A₃)
    ⟨1, Or.inl rfl, fun j ↦ by simp [A₃, sign_neg_one_pow]⟩
  let f₃ := twoHiddenNormEval 0 0 x (constructedTwoHiddenA2 x x₂) A₃
    (constructedTwoHiddenC2 n₂) (constructedTwoHiddenB2 x₂)
  have hsub : activeBreakpointSet f₃ ⊆ ↑S := by
    rw [hthm.2.2.2.2.2.1, ← Finset.range_orderEmbOfFin S hS]; rintro u (⟨k, rfl⟩ | ⟨j, ν, rfl⟩)
    · exact ⟨_, rfl⟩
    · exact Fin.cases ⟨_, rfl⟩ (fun _ ↦ ⟨_, rfl⟩) ν
  refine ⟨f₃, hthm.1.1, Set.eq_of_subset_of_ncard_le hsub ?_ (Finset.finite_toSet S),
    hthm.2.2.2.2.2.2⟩
  rw [Set.ncard_coe_finset, hS, hthm.2.2.2.2.2.2]
/-! ### Example 3.13, Lemma 3.14, and Remark 3.15 -/
/-- **Example 3.13 & Remark 3.15(1)**: For $n_1 = 3$ and
$I = \{1, 2\} \subset \mathrm{Fin}\,3$, `\label{xrel}` is equivalent under
$x_{j,\nu} \in (x_\nu, x_{\nu+1})$ to $x_{j,3} = x_3 -
\frac{(x_1 - x_{j,0})(x_2 - x_{j,1})(x_3 - x_{j,2})}{(x_2 - x_{j,2})(x_{j,1} - x_{j,0})}$. -/
theorem xrel_fin3_pair_iff_last_knot {n₂ : ℕ} {x : Fin 3 → ℝ} {x₂ : Fin n₂ → Fin 4 → ℝ}
    {j : Fin n₂} (hcell : ∀ ν : Fin 4, x₂ j ν ∈ knotCell x ν) :
    (∑ k ∈ ({1, 2} : Finset (Fin 3)), knotSlopeProd x x₂ j k.castSucc =
      1 + ∑ k ∈ ({1, 2} : Finset (Fin 3)), knotSlopeProd x x₂ j k.succ) ↔
    x₂ j 3 = x 2 - ((x 0 - x₂ j 0) * (x 1 - x₂ j 1) * (x 2 - x₂ j 2)) /
      ((x 1 - x₂ j 2) * (x₂ j 1 - x₂ j 0)) := by
  have hb : x₂ j 0 < x 0 ∧ x 0 < x₂ j 1 ∧ x₂ j 1 < x 1 ∧ x 1 < x₂ j 2 ∧
      x₂ j 2 < x 2 ∧ x 2 < x₂ j 3 :=
    ⟨knotCell_castSucc_lt (hcell (0 : Fin 3).castSucc), knotCell_lt_succ (hcell (0 : Fin 3).succ),
     knotCell_castSucc_lt (hcell (1 : Fin 3).castSucc), knotCell_lt_succ (hcell (1 : Fin 3).succ),
     knotCell_castSucc_lt (hcell (2 : Fin 3).castSucc), knotCell_lt_succ (hcell (2 : Fin 3).succ)⟩
  have hd0 : x 0 - x₂ j 1 ≠ 0 := (sub_neg.mpr hb.2.1).ne
  have hd1 : x 1 - x₂ j 2 ≠ 0 := (sub_neg.mpr hb.2.2.2.1).ne
  have hd2 : x 2 - x₂ j 3 ≠ 0 := (sub_neg.mpr hb.2.2.2.2.2).ne
  have hstep : x₂ j 1 - x₂ j 0 ≠ 0 := by linarith
  have hp1 : knotSlopeProd x x₂ j (1 : Fin 3).castSucc = (x 0 - x₂ j 0) / (x 0 - x₂ j 1) := by
    simpa using knotSlopeProd_succ x x₂ j 0
  have hp2 : knotSlopeProd x x₂ j (1 : Fin 3).succ =
      ((x 0 - x₂ j 0) / (x 0 - x₂ j 1)) * ((x 1 - x₂ j 1) / (x 1 - x₂ j 2)) := by
    rw [knotSlopeProd_succ x x₂ j 1, hp1]; rfl
  have hp3 : knotSlopeProd x x₂ j (2 : Fin 3).succ =
      (((x 0 - x₂ j 0) / (x 0 - x₂ j 1)) * ((x 1 - x₂ j 1) / (x 1 - x₂ j 2))) *
        ((x 2 - x₂ j 2) / (x 2 - x₂ j 3)) := by
    rw [knotSlopeProd_succ x x₂ j 2]; exact congrArg (· * _) hp2
  rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide), hp1,
    show knotSlopeProd x x₂ j (2 : Fin 3).castSucc =
      knotSlopeProd x x₂ j (1 : Fin 3).succ from rfl, hp2, hp3]
  constructor <;> intro h <;> field_simp [hd0, hd1, hd2, hstep] at h ⊢ <;> linarith
/-- **Lemma 3.14**: If a zero-source-channel network
($\mathbf{c}^{(2)} = \mathbf{0}$) achieves $(n_1 + 1)(n_2 + 1) - 1$ active breakpoints
($n_2 \ge 1$), its ordered knots satisfy `\label{xrel}` for some proper nonempty
$I \subsetneq \{1, \dots, n_1\}$. -/
theorem zeroSource_maximal_breakpoints_redundancy {n₁ n₂ : ℕ} (hn₂ : 1 ≤ n₂) {c₃ b₃ : ℝ}
    {A₁ b₁ : Fin n₁ → ℝ} {A₂ : Matrix (Fin n₂) (Fin n₁) ℝ} {A₃ b₂ : Fin n₂ → ℝ}
    (hmax : Set.ncard (activeBreakpointSet (twoHiddenEval c₃ b₃ A₁ b₁ A₂ A₃ 0 b₂)) =
      (n₁ + 1) * (n₂ + 1) - 1) :
    ∃ (x : Fin n₁ → ℝ) (x₂ : Fin n₂ → Fin (n₁ + 1) → ℝ) (I : Finset (Fin n₁)),
      StrictMono x ∧ (∀ j ν, x₂ j ν ∈ knotCell x ν) ∧
      activeBreakpointSet (twoHiddenEval c₃ b₃ A₁ b₁ A₂ A₃ 0 b₂) =
        Set.range x ∪ {z | ∃ j ν, x₂ j ν = z} ∧
      I.Nonempty ∧ I ≠ Finset.univ ∧ ∀ j, ∑ k ∈ I, knotSlopeProd x x₂ j k.castSucc =
        1 + ∑ k ∈ I, knotSlopeProd x x₂ j k.succ := by
  classical
  let f₃ := twoHiddenEval c₃ b₃ A₁ b₁ A₂ A₃ 0 b₂; let g : Fin n₁ → ℝ := fun r ↦ -b₁ r / A₁ r
  let s : Finset (Fin n₁) := Finset.univ.filter (fun r ↦ A₁ r ≠ 0)
  let c₂_tr : Fin n₂ → ℝ := fun j ↦ shallowTransferQ1 0 A₁ (A₂ j)
  let b₂_tr : Fin n₂ → ℝ := fun j ↦ shallowTransferQ0 (b₂ j) A₁ (A₂ j) b₁
  obtain ⟨M, hM_s, y, _, hy, hy_range, _, _⟩ := exists_cplSplineEval_of_finset_sum s 0 0 g 0
  let B₂ : Matrix (Fin n₂) (Fin M) ℝ := Matrix.of fun j m ↦
    ∑ r ∈ s.filter (fun r ↦ g r = y m), A₂ j r * |A₁ r|
  have hf₃_y : f₃ = twoHiddenNormEval c₃ b₃ y B₂ A₃ c₂_tr b₂_tr := by
    ext t; rw [show f₃ t = twoHiddenEval c₃ b₃ A₁ b₁ A₂ A₃ 0 b₂ t from rfl,
      twoHiddenEval_apply, twoHiddenNormEval_apply]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 2
    obtain ⟨Mj, _, yj, αj, hyj, hyj_range, hαj, heqj⟩ := exists_cplSplineEval_of_finset_sum s
      (c₂_tr j) (b₂_tr j) g (fun r ↦ A₂ j r * |A₁ r|)
    have hMj : Mj = M := by
      have h1 := Set.ncard_range_of_injective hyj.injective
      have h2 := Set.ncard_range_of_injective hy.injective
      rw [Nat.card_fin] at h1 h2; rw [← h1, hyj_range, ← hy_range, h2]
    subst hMj
    rcases (hyj.range_inj_of_wellFoundedLT hy).mp (hyj_range.trans hy_range.symm) with rfl
    have hrow : (∑ r : Fin n₁, A₂ j r * relu (A₁ r * t + b₁ r)) + (0 : Fin n₂ → ℝ) j * t + b₂ j =
        shallowEval 0 (b₂ j) A₁ (A₂ j) b₁ t := by
      rw [shallowEval_apply]; simp only [Pi.zero_apply, zero_mul, add_zero, zero_add]; ring
    rw [hrow, shallowEval_eq_star, show shallowTransferQ1 0 A₁ (A₂ j) = c₂_tr j from rfl,
      show shallowTransferQ0 (b₂ j) A₁ (A₂ j) b₁ = b₂_tr j from rfl, congrFun heqj t,
      funext hαj, cplSplineEval_apply]; simp only [B₂, Matrix.of_apply]; ring
  have hmem_M : f₃ ∈ twoHiddenSpace M n₂ := hf₃_y ▸ mem_twoHiddenSpace_iff.mpr ⟨c₃, b₃,
    fun _ ↦ 1, -y, B₂, A₃, c₂_tr, b₂_tr, twoHiddenNormEval_def c₃ b₃ y B₂ A₃ c₂_tr b₂_tr⟩
  have hcard_le_M : (n₁ + 1) * (n₂ + 1) - 1 ≤ (M + 1) * (n₂ + 1) - 1 := by
    simpa only [f₃, hmax] using (natCard_activeBreakpointSet_le_of_mem_cplSplineSpace
      (twoHiddenSpace_subset_cplSplineSpace M n₂ hmem_M)).2
  have hp1 : 1 ≤ (n₁ + 1) * (n₂ + 1) := Nat.mul_pos n₁.succ_pos n₂.succ_pos
  have hp2 : 1 ≤ (M + 1) * (n₂ + 1) := Nat.mul_pos M.succ_pos n₂.succ_pos
  have hM_le : M ≤ n₁ := le_trans hM_s (le_trans (Finset.card_le_univ s) (by simp))
  have hM_eq : M = n₁ := by
    (have : (n₁ + 1) * (n₂ + 1) ≤ (M + 1) * (n₂ + 1) := by omega); nlinarith
  subst M; have hs_univ : s = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ s) (by simpa using hM_s)
  have himg_card : (Finset.univ.image g).card = (Finset.univ : Finset (Fin n₁)).card := by
    have h1 := Set.ncard_range_of_injective hy.injective
    rw [Nat.card_fin, hy_range, hs_univ, Set.ncard_coe_finset] at h1; simpa using h1
  have hg_inj : Function.Injective g := fun a b hab ↦
    Finset.card_image_iff.mp himg_card (Finset.mem_coe.mpr (Finset.mem_univ a))
      (Finset.mem_coe.mpr (Finset.mem_univ b)) hab
  let I : Finset (Fin n₁) := Finset.univ.filter (fun k ↦ ∃ r : Fin n₁, g r = y k ∧ A₁ r < 0)
  have hc₂_sum (j : Fin n₂) : c₂_tr j = -∑ k ∈ I, B₂ j k := by
    have hsum_I : (∑ k ∈ I, B₂ j k) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin n₁ ↦ A₁ r < 0), A₂ j r * |A₁ r| := by
      have hB₂_eq (k : Fin n₁) :
          B₂ j k = ∑ r ∈ Finset.univ.filter (fun r : Fin n₁ ↦ g r = y k), A₂ j r * |A₁ r| := by
        simp only [B₂, Matrix.of_apply, hs_univ]
      simp_rw [hB₂_eq]; rw [← Finset.sum_biUnion]
      · congr 1; ext r
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, I]
        refine ⟨fun ⟨k, ⟨r', hr'y, hr'neg⟩, hry⟩ ↦ hg_inj (hry.trans hr'y.symm) ▸ hr'neg,
          fun hrneg ↦ ?_⟩
        have hmem : g r ∈ Set.range y := by
          rw [hy_range, hs_univ]
          exact Finset.mem_coe.mpr (Finset.mem_image_of_mem g (Finset.mem_univ r))
        rcases hmem with ⟨k, hk⟩; exact ⟨k, ⟨r, hk.symm, hrneg⟩, hk.symm⟩
      · intro k₁ _ k₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
        exact fun r h1 h2 ↦
          hne (hy.injective ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
    rw [hsum_I, show c₂_tr j = shallowTransferQ1 0 A₁ (A₂ j) from rfl, shallowTransferQ1_def,
      zero_add, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r hr ↦ by rw [abs_of_neg (Finset.mem_filter.mp hr).2]; ring
  have hmax_norm : Set.ncard (activeBreakpointSet (twoHiddenNormEval c₃ b₃ y B₂ A₃ c₂_tr b₂_tr)) =
      (n₁ + 1) * (n₂ + 1) - 1 := by rw [← hf₃_y]; exact hmax
  obtain ⟨_, _, _, hact_eq, _, hsc⟩ := maximal_breakpoints_twoHiddenNormEval hy hmax_norm
  let x₂ := twoHiddenZeroKnot y B₂ c₂_tr b₂_tr
  have hμ (j) (ν) : splineSlope (c₂_tr j) (B₂ j) ν ≠ 0 := (hsc j ν).1
  have hcell (j) (ν) : x₂ j ν ∈ knotCell y ν := (hsc j ν).2
  have hslope := splineSlope_eq_mul_knotSlopeProd y B₂ c₂_tr b₂_tr hμ hcell
  let j₀ : Fin n₂ := ⟨0, hn₂⟩
  have hI_ne : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 ↦
    (hslope.1 j₀).2 (by rw [hc₂_sum j₀, h0, Finset.sum_empty, neg_zero])
  have hI_proper : I ≠ Finset.univ := by
    intro huniv; apply hμ j₀ (Fin.last n₁); rw [splineSlope_def, hc₂_sum j₀, huniv]
    rw [show Finset.univ.filter (fun k : Fin n₁ ↦ k.val < (Fin.last n₁).val) = Finset.univ by
      ext k; simp]; ring
  refine ⟨y, x₂, I, hy, hcell, ?_, hI_ne, hI_proper, fun j ↦ ?_⟩
  · change activeBreakpointSet f₃ = _; rw [hf₃_y, hact_eq, range_sumElim_knots]
  · have hB₂_diff (k : Fin n₁) :
        B₂ j k = c₂_tr j * (knotSlopeProd y x₂ j k.succ - knotSlopeProd y x₂ j k.castSucc) := by
      rw [show B₂ j k = splineSlope (c₂_tr j) (B₂ j) k.succ -
        splineSlope (c₂_tr j) (B₂ j) k.castSucc by rw [splineSlope_succ]; ring,
        hslope.2.1 j k.succ, hslope.2.1 j k.castSucc]; ring
    have heq_c : c₂_tr j * 1 = c₂_tr j * ((∑ k ∈ I, knotSlopeProd y x₂ j k.castSucc) -
        ∑ k ∈ I, knotSlopeProd y x₂ j k.succ) := by
      conv_lhs => rw [mul_one, hc₂_sum j]
      simp_rw [hB₂_diff]; rw [← Finset.mul_sum, Finset.sum_sub_distrib]; ring
    linarith [mul_left_cancel₀ (hslope.1 j).2 heq_c]
/-- **Remark 3.15(2)**: Without the second-layer source channel
($\mathbf{c}^{(2)} = \mathbf{0}$), no two-hidden-layer ReLU network can achieve
$(n_1 + 1)(n_2 + 1) - 1$ active breakpoints whenever $n_1 < 3$ or $n_2 < 2$ ($n_1, n_2 \ge 1$). -/
theorem ncard_activeBreakpointSet_zeroSource_lt {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (hsmall : n₁ < 3 ∨ n₂ < 2) (c₃ b₃ : ℝ) (A₁ b₁ : Fin n₁ → ℝ)
    (A₂ : Matrix (Fin n₂) (Fin n₁) ℝ) (A₃ b₂ : Fin n₂ → ℝ) :
    Set.ncard (activeBreakpointSet (twoHiddenEval c₃ b₃ A₁ b₁ A₂ A₃ 0 b₂)) <
      (n₁ + 1) * (n₂ + 1) - 1 := by
  let f₃ := twoHiddenEval c₃ b₃ A₁ b₁ A₂ A₃ 0 b₂; have hf₃_mem : f₃ ∈ twoHiddenSpace n₁ n₂ :=
    mem_twoHiddenSpace_iff.mpr ⟨c₃, b₃, A₁, b₁, A₂, A₃, 0, b₂, rfl⟩
  have hle := (natCard_activeBreakpointSet_le_of_mem_cplSplineSpace
    (twoHiddenSpace_subset_cplSplineSpace n₁ n₂ hf₃_mem)).2
  refine lt_of_le_of_ne hle fun hmax ↦ ?_; by_cases hn1_lt : n₁ < 3
  · obtain ⟨x, x₂, I, _, hcell, _, hI_ne, hI_proper, hxrel⟩ :=
      zeroSource_maximal_breakpoints_redundancy hn₂ hmax
    rcases (by omega : n₁ = 1 ∨ n₁ = 2) with rfl | rfl
    · rcases hI_ne with ⟨k, hk⟩
      exact hI_proper (Finset.eq_univ_of_forall fun m ↦ Subsingleton.elim m k ▸ hk)
    · let j₀ : Fin n₂ := ⟨0, hn₂⟩; have hrel := hxrel j₀
      have hp0 : knotSlopeProd x x₂ j₀ (0 : Fin 2).castSucc = 1 := knotSlopeProd_zero x x₂ j₀
      have hp1 : knotSlopeProd x x₂ j₀ (0 : Fin 2).succ < 0 := by
        rw [knotSlopeProd_succ, hp0, one_mul]; exact knot_ratio_neg (hcell j₀) 0
      have hp2 : 0 < knotSlopeProd x x₂ j₀ (1 : Fin 2).succ := by
        rw [knotSlopeProd_succ]; exact mul_pos_of_neg_of_neg hp1 (knot_ratio_neg (hcell j₀) 1)
      by_cases h0 : (0 : Fin 2) ∈ I <;> by_cases h1 : (1 : Fin 2) ∈ I
      · exact hI_proper (Finset.eq_univ_of_forall fun m ↦ by fin_cases m <;> assumption)
      · rw [show I = {0} by ext m; fin_cases m <;> simp [h0, h1], Finset.sum_singleton,
          Finset.sum_singleton, hp0] at hrel; linarith
      · rw [show I = {1} by ext m; fin_cases m <;> simp [h0, h1], Finset.sum_singleton,
          Finset.sum_singleton, show knotSlopeProd x x₂ j₀ (1 : Fin 2).castSucc =
            knotSlopeProd x x₂ j₀ (0 : Fin 2).succ from rfl] at hrel; linarith
      · rcases hI_ne with ⟨m, hm⟩; fin_cases m <;> simp_all
  · have hn2_lt : n₂ < 2 := hsmall.resolve_left hn1_lt; have hn1_gt : 1 < n₁ := by omega
    have hmem_sign : f₃ ∈ {f | ∃ (c₃' b₃' : ℝ) (x : Fin n₁ → ℝ)
        (B₂ : Matrix (Fin n₂) (Fin n₁) ℝ) (B₃ c₂' b₂' : Fin n₂ → ℝ),
        StrictMono x ∧ IsSignVector c₂' ∧ f = twoHiddenNormEval c₃' b₃' x B₂ B₃ c₂' b₂'} := by
      rw [← twoHiddenSpace_eq_signNormalizedSpace n₁ n₂]; exact hf₃_mem
    rcases hmem_sign with ⟨c₃', b₃', x, B₂, B₃, c₂', b₂', hx, hc₂', hf_eq⟩
    have hmax' : Set.ncard (activeBreakpointSet (twoHiddenNormEval c₃' b₃' x B₂ B₃ c₂' b₂')) =
        (n₁ + 1) * (n₂ + 1) - 1 := by rwa [← hf_eq]
    have := ((spline_coeffs_of_maximal_breakpoints hx hc₂' hmax').2.2.2.2.2 hn1_gt).2; omega
end Papers.arxiv_2207_14609
