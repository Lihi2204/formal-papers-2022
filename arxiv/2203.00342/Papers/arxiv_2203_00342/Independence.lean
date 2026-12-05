module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Guille-Escuret, Adam Ibrahim,
   Baptiste Goujaud, and Ioannis Mitliagkas, "Gradient Descent Is Optimal Under Lower Restricted
   Secant Inequality And Upper Error Bound", arXiv:2203.00342, https://arxiv.org/abs/2203.00342.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2203_00342.Interpolation

/-!
# Sample-Point Independence Analysis

This module formalizes the analysis of sample-point independence for interpolation in
$\mathrm{RSI}^-(\mu) \cap \mathrm{EB}^+(L)$ from Section 4 of
Guille-Escuret, Ibrahim, Goujaud, and Mitliagkas (arXiv:2203.00342): two-point counterexamples
showing that unanchored singleton interpolability (allowing distinct minimizer sets $X_i^*$) does
not imply joint interpolability, together with the repaired fixed-$X^*$ pointwise independence
equivalences used in Section 5.

## Main declarations

- `Papers.arxiv_2203_00342.exists_two_points_singleton_interp_not_joint_interp`,
  `Papers.arxiv_2203_00342.exists_two_points_singleton_val_interp_not_joint_interp`,
  `Papers.arxiv_2203_00342.fixed_minSet_grad_interp_iff_forall_singleton`,
  `Papers.arxiv_2203_00342.fixed_minSet_val_grad_interp_iff_forall_singleton`.

## Source correspondence

- `sections/interpolation.tex` (, lines 85–90): all declarations above.

## Formalization Notes

- In `sections/interpolation.tex` (, lines 85–88), the remark states that a
  family $(x_i, g_i)_i$ admits an interpolation in $\mathrm{RSI}^-(\mu) \cap \mathrm{EB}^+(L)$ if
  and
  only if each singleton $\{(x_i, g_i)\}$ admits an interpolation in
  $\mathrm{RSI}^-(\mu) \cap \mathrm{EB}^+(L)$, and similarly for the sufficient conditions on
  $(x_i, f_i, g_i)_i$, before the immediately following paragraph (line 90) clarifies that this
  independence is used for a fixed candidate minimizer set $X^*$. Without fixing $X^*$ across $i$,
  pointwise interpolability does not imply joint interpolability because projections onto a common
  convex set $X^*$ must be non-expansive; this statement discrepancy is witnessed on $\mathbb{R}^d$
  ($d \ge 1$) by
  `Papers.arxiv_2203_00342.exists_two_points_singleton_interp_not_joint_interp` and
  `Papers.arxiv_2203_00342.exists_two_points_singleton_val_interp_not_joint_interp`, while the
  fixed-$X^*$ independence property used in Section 5 is formalized in
  `Papers.arxiv_2203_00342.fixed_minSet_grad_interp_iff_forall_singleton` and
  `Papers.arxiv_2203_00342.fixed_minSet_val_grad_interp_iff_forall_singleton`.
-/

@[expose] public section

namespace Papers.arxiv_2203_00342

/-! ### Counterexamples to Unanchored Independence and Repaired Fixed-$X^*$ Independence -/

section IndependenceAnalysis

private noncomputable def counterexamplePt {d : ℕ} (hd : 1 ≤ d) :
    Fin 2 → EuclideanSpace ℝ (Fin d) :=
  ![0, EuclideanSpace.single ⟨0, Nat.zero_lt_of_lt hd⟩ (1 : ℝ)]

private noncomputable def counterexampleGrad {d : ℕ} (hd : 1 ≤ d) :
    Fin 2 → EuclideanSpace ℝ (Fin d) :=
  let e₀ := EuclideanSpace.single ⟨0, Nat.zero_lt_of_lt hd⟩ (1 : ℝ)
  ![(4 : ℝ) • e₀, -((4 : ℝ) • e₀)]

private lemma not_joint_convex_proj_two_points {d : ℕ} (hd : 1 ≤ d) :
    let x := counterexamplePt hd
    let g := counterexampleGrad hd
    Function.Injective x ∧
      (∀ i : Fin 2, ‖g i‖ = 4) ∧
      (∀ i : Fin 2, ∃ f ∈ lowerRSI (1 : ℝ) ∩ upperEB (2 : ℝ),
        globalMinSet f = {x i - g i} ∧ f (x i) = 12 ∧ gradient f (x i) = g i) ∧
      ¬∃ Xstar : Set (EuclideanSpace ℝ (Fin d)), Convex ℝ Xstar ∧
        ∀ i : Fin 2, ∃ xStar_i, IsOrthogonalProjOn Xstar (x i) xStar_i ∧
          ‖g i‖ ≤ (2 : ℝ) * ‖x i - xStar_i‖ ∧
          (1 : ℝ) * ‖x i - xStar_i‖ ^ 2 ≤ inner ℝ (g i) (x i - xStar_i) := by
  intro x g
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, Nat.zero_lt_of_lt hd⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 ⟨0, Nat.zero_lt_of_lt hd⟩
  have he₀_inner : inner ℝ e₀ e₀ = 1 := by rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  have hx0 : x 0 = 0 := rfl
  have hx1 : x 1 = e₀ := rfl
  have hg0 : g 0 = (4 : ℝ) • e₀ := rfl
  have hg1 : g 1 = -((4 : ℝ) • e₀) := rfl
  have hinj : Function.Injective x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · have hnorm : ‖x 0‖ = ‖x 1‖ := congrArg norm hij
      rw [hx0, hx1, norm_zero, he₀_norm] at hnorm; exact absurd hnorm zero_ne_one
    · have hnorm : ‖x 1‖ = ‖x 0‖ := congrArg norm hij
      rw [hx1, hx0, he₀_norm, norm_zero] at hnorm; exact absurd hnorm one_ne_zero
    · rfl
  have hg_norm : ∀ i : Fin 2, ‖g i‖ = 4 := fun i ↦ by
    fin_cases i
    · dsimp; rw [hg0, norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm, mul_one]
    · dsimp; rw [hg1, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm, mul_one]
  have hsingle : ∀ i : Fin 2, ∃ f ∈ lowerRSI (1 : ℝ) ∩ upperEB (2 : ℝ),
      globalMinSet f = {x i - g i} ∧ f (x i) = 12 ∧ gradient f (x i) = g i := fun i ↦ by
    have hinj1 : Function.Injective (fun _ : Fin 1 ↦ x i) := fun a b _ ↦ Subsingleton.elim a b
    have hsub_eq : x i - (x i - g i) = g i := sub_sub_cancel (x i) (g i)
    obtain ⟨f, hf, hmin, hfg⟩ :=
      exists_mem_lowerRSI_inter_upperEB_singleton_min (d := d) (n := 0) one_pos
        (by norm_num : (1 : ℝ) ≤ 2) (x i - g i) (x := fun _ ↦ x i) (g := fun _ ↦ g i)
        (fVal := fun _ ↦ 12) hinj1
        (fun _ ↦ by rw [hsub_eq, hg_norm i]; norm_num)
        (fun _ ↦ by rw [hsub_eq, real_inner_self_eq_norm_sq, one_mul])
        (fun _ ↦ by rw [hsub_eq, hg_norm i]; norm_num)
    exact ⟨f, hf, hmin, (hfg 0).1, (hfg 0).2⟩
  refine ⟨hinj, hg_norm, hsingle, ?_⟩
  rintro ⟨Xstar, hconv, hall⟩
  obtain ⟨p₀, hp₀, heb₀, hrsi₀⟩ := hall 0
  obtain ⟨p₁, hp₁, heb₁, hrsi₁⟩ := hall 1
  rw [hx0] at hp₀ heb₀ hrsi₀; rw [hx1] at hp₁ heb₁ hrsi₁
  rw [hg_norm 0, zero_sub, norm_neg] at heb₀; rw [hg_norm 1] at heb₁
  have hp₀_in_le : inner ℝ e₀ p₀ ≤ -1 := by
    rw [hg0, zero_sub, norm_neg, real_inner_smul_left, inner_neg_right] at hrsi₀
    nlinarith
  have hp₁_in_ge : 2 ≤ inner ℝ e₀ p₁ := by
    rw [hg1, inner_neg_left, real_inner_smul_left, inner_sub_right, he₀_inner] at hrsi₁
    nlinarith
  have hdiff_in_le : inner ℝ e₀ (p₁ - p₀) ≤ 1 := by
    calc inner ℝ e₀ (p₁ - p₀) ≤ ‖e₀‖ * ‖p₁ - p₀‖ := real_inner_le_norm _ _
      _ ≤ 1 * ‖e₀ - 0‖ := by rw [he₀_norm]; linarith [hp₁.norm_proj_sub_proj_le hconv hp₀]
      _ = 1 := by rw [one_mul, sub_zero, he₀_norm]
  rw [inner_sub_right] at hdiff_in_le; linarith

/-- Counterexample to unanchored pointwise independence for gradient-only interpolation on
`EuclideanSpace ℝ (Fin d)` (`1 ≤ d`) with `μ = 1` and `L = 2`: there exist two distinct points
`x : Fin 2 → EuclideanSpace ℝ (Fin d)` and gradients `g` such that each singleton `(x i, g i)`
admits an interpolant in `lowerRSI 1 ∩ upperEB 2`, yet no single function in
`lowerRSI 1 ∩ upperEB 2` interpolates both gradients simultaneously. -/
theorem exists_two_points_singleton_interp_not_joint_interp {d : ℕ} (hd : 1 ≤ d) :
    ∃ x g : Fin 2 → EuclideanSpace ℝ (Fin d),
      Function.Injective x ∧
        (∀ i : Fin 2, ∃ f ∈ lowerRSI (1 : ℝ) ∩ upperEB (2 : ℝ), gradient f (x i) = g i) ∧
        ¬∃ f ∈ lowerRSI (1 : ℝ) ∩ upperEB (2 : ℝ), ∀ i : Fin 2, gradient f (x i) = g i := by
  obtain ⟨hinj, _, hsingle, hnot_conv⟩ := not_joint_convex_proj_two_points hd
  refine ⟨counterexamplePt hd, counterexampleGrad hd, hinj, fun i ↦ ?_, fun hjoint ↦
    hnot_conv ((exists_mem_lowerRSI_inter_upperEB_grad_eq_iff hinj one_pos two_pos).mp hjoint)⟩
  obtain ⟨f, hf, _, _, hgrad⟩ := hsingle i
  exact ⟨f, hf, hgrad⟩

/-- Counterexample to unanchored pointwise independence for value-and-gradient interpolation on
`EuclideanSpace ℝ (Fin d)` (`1 ≤ d`) with `μ = 1` and `L = 2`: there exist separate points `x`,
values `fVal`, and gradients `g` such that each singleton `(x i, fVal i, g i)` satisfies the
convex-set sufficient condition (and admits an interpolant in `lowerRSI 1 ∩ upperEB 2`), yet no
convex set satisfies the sufficient condition jointly for `i = 0, 1` and no function in
`lowerRSI 1 ∩ upperEB 2` interpolates both `(x i, fVal i, g i)` pairs simultaneously. -/
theorem exists_two_points_singleton_val_interp_not_joint_interp {d : ℕ} (hd : 1 ≤ d) :
    ∃ (x g : Fin 2 → EuclideanSpace ℝ (Fin d)) (fVal : Fin 2 → ℝ),
      Function.Injective x ∧
        (∀ i : Fin 2,
          (∃ Xstar : Set (EuclideanSpace ℝ (Fin d)), Convex ℝ Xstar ∧
            ∃ xStar_i, IsOrthogonalProjOn Xstar (x i) xStar_i ∧
              ‖g i‖ ≤ (2 : ℝ) * ‖x i - xStar_i‖ ∧
              (1 : ℝ) * ‖x i - xStar_i‖ ^ 2 ≤ inner ℝ (g i) (x i - xStar_i) ∧
              fVal i = ((1 : ℝ) + 2) / 4 * ‖x i - xStar_i‖ ^ 2) ∧
          ∃ f ∈ lowerRSI (1 : ℝ) ∩ upperEB (2 : ℝ),
            gradient f (x i) = g i ∧ f (x i) = fVal i) ∧
        (¬∃ Xstar : Set (EuclideanSpace ℝ (Fin d)), Convex ℝ Xstar ∧
          ∀ i : Fin 2, ∃ xStar_i, IsOrthogonalProjOn Xstar (x i) xStar_i ∧
            ‖g i‖ ≤ (2 : ℝ) * ‖x i - xStar_i‖ ∧
            (1 : ℝ) * ‖x i - xStar_i‖ ^ 2 ≤ inner ℝ (g i) (x i - xStar_i) ∧
            fVal i = ((1 : ℝ) + 2) / 4 * ‖x i - xStar_i‖ ^ 2) ∧
        ¬∃ f ∈ lowerRSI (1 : ℝ) ∩ upperEB (2 : ℝ),
          ∀ i : Fin 2, gradient f (x i) = g i ∧ f (x i) = fVal i := by
  obtain ⟨hinj, hg_norm, hsingle, hnot_conv⟩ := not_joint_convex_proj_two_points hd
  let x := counterexamplePt hd
  let g := counterexampleGrad hd
  refine ⟨x, g, fun _ ↦ 12, hinj, fun i ↦ ⟨?_, ?_⟩, ?_, ?_⟩
  · refine ⟨{x i - g i}, convex_singleton _, x i - g i, isOrthogonalProjOn_singleton_iff.mpr rfl,
      by rw [sub_sub_cancel, hg_norm i]; norm_num,
      by rw [sub_sub_cancel, real_inner_self_eq_norm_sq, one_mul],
      by rw [sub_sub_cancel, hg_norm i]; norm_num⟩
  · obtain ⟨f, hf, _, hval, hgrad⟩ := hsingle i
    exact ⟨f, hf, hgrad, hval⟩
  · rintro ⟨Xstar, hconv, hall⟩
    exact hnot_conv ⟨Xstar, hconv, fun i ↦
      let ⟨pi, hpi, heb_i, hrsi_i, _⟩ := hall i
      ⟨pi, hpi, heb_i, hrsi_i⟩⟩
  · rintro ⟨f, hf, hall⟩
    exact hnot_conv ((exists_mem_lowerRSI_inter_upperEB_grad_eq_iff hinj one_pos two_pos).mp
      ⟨f, hf, fun i ↦ (hall i).1⟩)

private lemma pointwise_eb_rsi_of_singleton_fixed_minSet {d : ℕ}
    {Xstar : Set (EuclideanSpace ℝ (Fin d))} (hne : Xstar.Nonempty) (hcl : IsClosed Xstar)
    (hconv : Convex ℝ Xstar) {μ L : ℝ} {xi gi : EuclideanSpace ℝ (Fin d)}
    {fi : EuclideanSpace ℝ (Fin d) → ℝ} (hfi : fi ∈ lowerRSI μ ∩ upperEB L)
    (hmin : globalMinSet fi = Xstar) (hgrad : gradient fi xi = gi) :
    ‖gi‖ ≤ L * ‖xi - GameTheory.hilbertProjection Xstar hne hcl.isComplete hconv xi‖ ∧
      μ * ‖xi - GameTheory.hilbertProjection Xstar hne hcl.isComplete hconv xi‖ ^ 2 ≤
        inner ℝ gi (xi - GameTheory.hilbertProjection Xstar hne hcl.isComplete hconv xi) := by
  let hmc := mem_convexMinClass_of_mem_lowerRSI hfi.1
  have hproj := projGlobalMin_eq_of_globalMinSet_eq hmc hne hcl.isComplete hconv hmin xi
  have heb := norm_gradient_le_mul_norm_sub_projGlobalMin_of_mem_upperEB hfi.2 xi
  have hrsi := mul_norm_sub_projGlobalMin_sq_le_inner_of_mem_lowerRSI hfi.1 xi
  rw [hgrad, hproj] at heb hrsi
  exact ⟨heb, hrsi⟩

/-- Fixed-minimizer pointwise independence for gradient interpolation: for any fixed nonempty
closed convex minimizer set `Xstar ⊆ EuclideanSpace ℝ (Fin d)`, `0 < μ ≤ L`, and separate points
`x : Fin (n + 1) → EuclideanSpace ℝ (Fin d)`, a single function `f ∈ lowerRSI μ ∩ upperEB L` with
`globalMinSet f = Xstar` interpolates all `(x i, g i)` if and only if each singleton `(x i, g i)`
admits an interpolant in `lowerRSI μ ∩ upperEB L` with `globalMinSet = Xstar`. -/
theorem fixed_minSet_grad_interp_iff_forall_singleton {d n : ℕ}
    {Xstar : Set (EuclideanSpace ℝ (Fin d))} (hne : Xstar.Nonempty) (hcl : IsClosed Xstar)
    (hconv : Convex ℝ Xstar) {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    {x g : Fin (n + 1) → EuclideanSpace ℝ (Fin d)} (hinj : Function.Injective x) :
    (∃ f ∈ lowerRSI μ ∩ upperEB L,
        globalMinSet f = Xstar ∧ ∀ i, gradient f (x i) = g i) ↔
      ∀ i, ∃ f ∈ lowerRSI μ ∩ upperEB L,
        globalMinSet f = Xstar ∧ gradient f (x i) = g i := by
  refine ⟨fun ⟨f, hf, hmin, hgrad⟩ i ↦ ⟨f, hf, hmin, hgrad i⟩, fun hall ↦ ?_⟩
  have hbounds := fun i ↦
    let ⟨_, hfi, hmin_i, hgrad_i⟩ := hall i
    pointwise_eb_rsi_of_singleton_fixed_minSet hne hcl hconv hfi hmin_i hgrad_i
  obtain ⟨f, hf, hmin, hgrad, _⟩ :=
    exists_mem_lowerRSI_inter_upperEB_with_globalMinSet hne hcl hconv hμ hμL hinj
      (fun i ↦ (hbounds i).1) (fun i ↦ (hbounds i).2)
  exact ⟨f, hf, hmin, hgrad⟩

/-- Fixed-minimizer pointwise independence for value-and-gradient interpolation with prescribed
potential values `fVal i = (μ + L) / 4 * ‖x i - p(x_i)‖ ^ 2`: for any fixed nonempty closed convex
minimizer set `Xstar ⊆ EuclideanSpace ℝ (Fin d)`, `0 < μ ≤ L`, and separate points `x`, joint
interpolation with `globalMinSet f = Xstar` holds if and only if each singleton
`(x i, fVal i, g i)` admits an interpolant in `lowerRSI μ ∩ upperEB L` with
`globalMinSet = Xstar`. -/
theorem fixed_minSet_val_grad_interp_iff_forall_singleton {d n : ℕ}
    {Xstar : Set (EuclideanSpace ℝ (Fin d))} (hne : Xstar.Nonempty) (hcl : IsClosed Xstar)
    (hconv : Convex ℝ Xstar) {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    {x g : Fin (n + 1) → EuclideanSpace ℝ (Fin d)} {fVal : Fin (n + 1) → ℝ}
    (hinj : Function.Injective x)
    (hfVal : ∀ i,
      fVal i =
        (μ + L) / 4 *
          ‖x i - GameTheory.hilbertProjection Xstar hne hcl.isComplete hconv (x i)‖ ^ 2) :
    (∃ f ∈ lowerRSI μ ∩ upperEB L,
        globalMinSet f = Xstar ∧ ∀ i, gradient f (x i) = g i ∧ f (x i) = fVal i) ↔
      ∀ i, ∃ f ∈ lowerRSI μ ∩ upperEB L,
        globalMinSet f = Xstar ∧ gradient f (x i) = g i ∧ f (x i) = fVal i := by
  refine ⟨fun ⟨f, hf, hmin, hfg⟩ i ↦ ⟨f, hf, hmin, hfg i⟩, fun hall ↦ ?_⟩
  have hbounds := fun i ↦
    let ⟨_, hfi, hmin_i, hgrad_i, _⟩ := hall i
    pointwise_eb_rsi_of_singleton_fixed_minSet hne hcl hconv hfi hmin_i hgrad_i
  obtain ⟨f, hf, hmin, hgrad, hval⟩ :=
    exists_mem_lowerRSI_inter_upperEB_with_globalMinSet hne hcl hconv hμ hμL hinj
      (fun i ↦ (hbounds i).1) (fun i ↦ (hbounds i).2)
  exact ⟨f, hf, hmin, fun i ↦ ⟨hgrad i, (hval i).trans (hfVal i).symm⟩⟩

end IndependenceAnalysis

end Papers.arxiv_2203_00342
