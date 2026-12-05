module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveen Gupta, Sanjay Kumar Pant, "A note on
   squeezing function and its generalizations", arXiv:2211.14971,
   https://arxiv.org/abs/2211.14971. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14971.ComplexEllipsoid
public import Papers.arxiv_2211_14971.DBalancedComparison

/-!
# Counterexamples for Source Statement Discrepancies (`arXiv:2211.14971`)

Compiling counterexamples on genuine domains in `EuclideanSpace ℂ (Fin n)` witnessing the
source statement discrepancies documented in `Papers/arxiv_2211_14971/README.md#formalization-notes`
(beyond the Section 3 circumradius refutations proved in `ErrataSec3.lean`):

* **Remark 2.2** (`main.tex` lines 213–217): on $D = \mathbb{B}^n$ and $\Omega = \mathbb{B}^n(0, 2)$
  ($n \ge 1$) at $a = 0$, both inequalities in Proposition 2.1 hold with equality
  ($\alpha(\Omega) = R(\Omega) = 2$ and $S_{\mathbb{B}^n}(0) = 1 =
  S_{\mathbb{B}^n}^{\mathbb{B}^n(0, 2)}(0)$), while $\Omega \ne \mathbb{B}^n$.
* **Proof of Proposition 3.2(1)** (`main.tex` lines 317–334): on $D = \Omega = \mathbb{B}^2(0, 10)$
  with weight $d = (2, 2)$ ($L = 2$), $f = \mathrm{id}$, $r = 1$, $\alpha(\Omega) = R(\Omega) = 10$,
  and $P = 11$; at $z = (8, 0)$, $z \in \Omega^d(\alpha r^L / P)$, yet
  $\delta_P^d(z) \notin \Omega^d(1)$ and $z \notin (\delta_{1/P}^d \circ \mathrm{id})(D)$.
* **Theorem 3.4** (`main.tex` lines 399–400, 425): on $D = \Omega_1 = \mathbb{B}^2$,
  $\Omega_2 = \mathbb{D}^2$, $d = (1, 2)$ ($L = 2$), $d' = (1, 1)$, and $z = 0$ (both $\Omega_1$
  and $\Omega_2$ bounded, convex, and homogeneous), the misprinted weight index
  $S_{d, \Omega_1}^{\Omega_2}(0)$ gives $S_{d', D}^{\Omega_2}(0) = \frac{1}{\sqrt{2}} <
  \frac{3}{4} \le S_{d, \Omega_1}^{\Omega_2}(0) S_{d, D}^{\Omega_1}(0)^L$, whereas with the
  corrected weight index $S_{d', \Omega_1}^{\Omega_2}(0)$ both sides equal $\frac{1}{\sqrt{2}}$.

## Main declarations

* `Papers.arxiv_2211_14971.erratum_remark_ball_radius_two`: counterexample for Remark 2.2.
* `Papers.arxiv_2211_14971.erratum_prop_sq_dbal_intermediate_step`: counterexample for the
  intermediate weighted-scaling step in the proof of Proposition 3.2(1).
* `Papers.arxiv_2211_14971.erratum_thm_analogue_weight_index`: counterexample for the weight
  index in Theorem 3.4.

## Source correspondence

`main.tex` (`arXiv:2211.14971`):

* Section 2, Remark 2.2 (lines 213–217): `erratum_remark_ball_radius_two`.
* Section 3, proof of Proposition 3.2(1) (lines 317–334): `erratum_prop_sq_dbal_intermediate_step`.
* Section 3, Theorem 3.4 (lines 399–400, 425): `erratum_thm_analogue_weight_index`.

## Formalization notes

See `Papers/arxiv_2211_14971/README.md#formalization-notes`.
-/

@[expose] public section

open Filter Metric Set
open scoped ComplexConjugate InnerProductSpace Pointwise Topology

namespace Papers.arxiv_2211_14971

section ErrataCounterexamples

private lemma generalizedSqueezingFunction_ball_two_zero {n : ℕ} [NeZero n] :
    generalizedSqueezingFunction
      (ball (0 : EuclideanSpace ℂ (Fin n)) 2)
      (ball (0 : EuclideanSpace ℂ (Fin n)) 1) 0 = 1 := by
  let D := ball (0 : EuclideanSpace ℂ (Fin n)) 1
  let Ω := ball (0 : EuclideanSpace ℂ (Fin n)) 2
  have hΩ_open : IsOpen Ω := isOpen_ball
  have hΩ_ne : Ω.Nonempty := ⟨0, mem_ball_self (by norm_num)⟩
  have hΩ_bdd : Bornology.IsBounded Ω := isBounded_ball
  have hΩ_bal : Balanced ℂ Ω := balanced_ball_zero
  have hproper : Ω ≠ univ := by
    intro h
    have hfront :=
      frontier_nonempty_of_isOpen_isBounded hΩ_open hΩ_bdd (mem_ball_self (by norm_num))
    simp [Ω, h] at hfront
  refine le_antisymm (generalizedSqueezingFunction_le_one hΩ_open hΩ_ne hΩ_bal hproper D 0) ?_
  let f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) := fun z ↦ (2 : ℂ) • z
  have hf_maps : MapsTo f D Ω := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz ⊢
    dsimp [f]
    rw [norm_smul, Complex.norm_ofNat]
    linarith
  have hf_inj : InjOn f D := fun x _ y _ hxy ↦ by
    dsimp [f] at hxy
    have h1 := congrArg (fun v ↦ ((2 : ℂ)⁻¹) • v) hxy
    simpa [smul_smul] using h1
  have hf_mem : f ∈ univalentHolomorphicMaps D Ω :=
    ⟨(differentiable_id.const_smul (2 : ℂ)).differentiableOn, hf_maps, hf_inj⟩
  have hsub : minkowskiSublevel Ω 1 ⊆ f '' D := by
    intro w hw
    rw [mem_minkowskiSublevel_iff, ← mem_iff_minkowskiFunction_lt_one hΩ_open hΩ_ne hΩ_bal,
      mem_ball_zero_iff] at hw
    refine ⟨((2 : ℂ)⁻¹) • w, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, norm_inv, Complex.norm_ofNat]
      linarith
    · dsimp [f]
      rw [smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]
  exact generalizedSqueezingFunction_ge_of_subset_image hΩ_open hΩ_ne hΩ_bal hproper
    zero_lt_one hf_mem (by simp [f]) hsub

/-- Simultaneous equality in both `S_D` vs. `S_D^Ω` comparisons can hold at an interior point
$0 \in D$ for $D = \mathbb{B}^n$ and $\Omega = \mathbb{B}^n(0, 2)$ ($n \ge 1$), which are both
bounded, balanced, convex domains, while $\Omega \ne \mathbb{B}^n$. -/
theorem erratum_remark_ball_radius_two {n : ℕ} [NeZero n] :
    let D := ball (0 : EuclideanSpace ℂ (Fin n)) 1
    let Ω := ball (0 : EuclideanSpace ℂ (Fin n)) 2
    IsOpen D ∧ D.Nonempty ∧ IsPreconnected D ∧ Bornology.IsBounded D ∧
      (0 : EuclideanSpace ℂ (Fin n)) ∈ D ∧
      IsOpen Ω ∧ Ω.Nonempty ∧ IsPreconnected Ω ∧ Bornology.IsBounded Ω ∧
      Balanced ℂ Ω ∧ Convex ℝ Ω ∧
      squeezingFunction D 0 =
        (innerBoundaryDist Ω / halfDiam Ω) * generalizedSqueezingFunction Ω D 0 ∧
      generalizedSqueezingFunction Ω D 0 =
        (innerBoundaryDist Ω / halfDiam Ω) * squeezingFunction D 0 ∧
      Ω ≠ ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
  intro D Ω
  have hD_open : IsOpen D := isOpen_ball
  have hD_ne : D.Nonempty := ⟨0, mem_ball_self zero_lt_one⟩
  have hD_conn : IsPreconnected D := (convex_ball 0 1).isPreconnected
  have hD_bdd : Bornology.IsBounded D := isBounded_ball
  have h0_D : (0 : EuclideanSpace ℂ (Fin n)) ∈ D := mem_ball_self zero_lt_one
  have hΩ_open : IsOpen Ω := isOpen_ball
  have hΩ_ne : Ω.Nonempty := ⟨0, mem_ball_self (by norm_num)⟩
  have hΩ_bdd : Bornology.IsBounded Ω := isBounded_ball
  have hΩ_bal : Balanced ℂ Ω := balanced_ball_zero
  have hΩ_conv : Convex ℝ Ω := convex_ball 0 2
  have hΩ_conn : IsPreconnected Ω := hΩ_conv.isPreconnected
  have hS_D : squeezingFunction D 0 = 1 := squeezingFunction_ball_eq_one h0_D
  have hS_Ω : generalizedSqueezingFunction Ω D 0 = 1 :=
    generalizedSqueezingFunction_ball_two_zero
  have hα_eq2 : innerBoundaryDist Ω = 2 := by
    have hfront :=
      frontier_nonempty_of_isOpen_isBounded hΩ_open hΩ_bdd (mem_ball_self (by norm_num))
    refine le_antisymm ?_ ?_
    · have hw_front : ((2 : ℂ) • EuclideanSpace.single (0 : Fin n) (1 : ℂ)) ∈ frontier Ω := by
        rw [frontier_ball (0 : EuclideanSpace ℂ (Fin n)) (by norm_num), mem_sphere_zero_iff_norm,
          norm_smul, Complex.norm_ofNat, PiLp.norm_single, norm_one, mul_one]
      have hinf := Metric.infDist_le_dist_of_mem (x := (0 : EuclideanSpace ℂ (Fin n))) hw_front
      simpa [innerBoundaryDist_def, dist_zero_left, norm_smul, Complex.norm_ofNat] using hinf
    · rw [innerBoundaryDist_def]
      refine (Metric.le_infDist hfront).mpr fun w hw ↦ ?_
      rw [frontier_ball (0 : EuclideanSpace ℂ (Fin n)) (by norm_num),
        mem_sphere_zero_iff_norm] at hw
      rw [dist_zero_left, hw]
  have hR_eq2 : halfDiam Ω = 2 := by
    rw [halfDiam_def]
    have hdiam_le : Metric.diam Ω ≤ 4 :=
      (Metric.diam_ball (x := (0 : EuclideanSpace ℂ (Fin n))) (r := 2) (by norm_num)).trans_eq
        (by norm_num)
    have hdiam_ge : 4 ≤ Metric.diam Ω := by
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      let t : ℝ := max 1 (2 - ε / 4)
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have ht_lt : t < 2 := max_lt (by norm_num) (by linarith)
      let e₀ : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single 0 1
      have he₀ : ‖e₀‖ = 1 := by simp [e₀]
      have hw1 : (t : ℂ) • e₀ ∈ Ω := by
        rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
          he₀, mul_one]
        exact ht_lt
      have hw2 : ((-t : ℝ) : ℂ) • e₀ ∈ Ω := by
        rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg ht_pos.le, he₀, mul_one]
        exact ht_lt
      have hdist := Metric.dist_le_diam_of_mem hΩ_bdd hw1 hw2
      have hsub : (t : ℂ) • e₀ - ((-t : ℝ) : ℂ) • e₀ = ((2 * t : ℝ) : ℂ) • e₀ := by
        rw [← sub_smul]; congr 1; push_cast; ring
      rw [dist_eq_norm, hsub, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        he₀, mul_one] at hdist
      linarith [le_max_right (1 : ℝ) (2 - ε / 4)]
    linarith [le_antisymm hdiam_le hdiam_ge]
  have hq_eq1 : innerBoundaryDist Ω / halfDiam Ω = 1 := by rw [hα_eq2, hR_eq2]; norm_num
  have hne_ball : Ω ≠ ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
    intro heq
    let w : EuclideanSpace ℂ (Fin n) := ((3 / 2 : ℝ) : ℂ) • EuclideanSpace.single 0 1
    have hw_in : w ∈ Ω := by
      rw [mem_ball_zero_iff]
      change ‖((3 / 2 : ℝ) : ℂ) • EuclideanSpace.single (0 : Fin n) (1 : ℂ)‖ < 2
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
        PiLp.norm_single, norm_one, mul_one]
      norm_num
    rw [heq, mem_ball_zero_iff] at hw_in
    change ‖((3 / 2 : ℝ) : ℂ) • EuclideanSpace.single (0 : Fin n) (1 : ℂ)‖ < 1 at hw_in
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
      PiLp.norm_single, norm_one, mul_one] at hw_in
    norm_num at hw_in
  exact ⟨hD_open, hD_ne, hD_conn, hD_bdd, h0_D, hΩ_open, hΩ_ne, hΩ_conn, hΩ_bdd, hΩ_bal,
    hΩ_conv, by rw [hS_D, hS_Ω, hq_eq1, one_mul], by rw [hS_D, hS_Ω, hq_eq1, one_mul], hne_ball⟩

/-- On the bounded convex $(2, 2)$-balanced domain $\Omega = \mathbb{B}^2(0, 10)$ (so
$\alpha(\Omega) = R(\Omega) = 10$, $P = 11$, $L = 2$), for $r = 1$ and $f = \mathrm{id}$ we have
$\Omega^d(1) \subseteq f(\Omega)$, and $z = (8, 0)$ satisfies
$z \in \Omega^d\left(\frac{\alpha r^L}{P}\right)$, yet $\delta_P^d(z) \notin \Omega^d(1)$ and
$z \notin (\delta_{1/P}^d \circ f)(\Omega)$. -/
theorem erratum_prop_sq_dbal_intermediate_step :
    let d : Fin 2 → ℕ := fun _ ↦ 2
    let Ω : Set (EuclideanSpace ℂ (Fin 2)) := ball 0 10
    let P : ℝ := halfDiam Ω + 1
    let z : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (8 : ℂ)
    IsOpen Ω ∧ Ω.Nonempty ∧ IsPreconnected Ω ∧ Bornology.IsBounded Ω ∧ IsDBalanced d Ω ∧
      Convex ℝ Ω ∧ (0 : EuclideanSpace ℂ (Fin 2)) ∈ Ω ∧
      innerBoundaryDist Ω = 10 ∧ halfDiam Ω = 10 ∧
      dMinkowskiSublevel d Ω 1 ⊆ id '' Ω ∧
      z ∈ dMinkowskiSublevel d Ω ((innerBoundaryDist Ω * (1 : ℝ) ^ 2) / P) ∧
      z ∉ (fun w ↦ dBalancedDilate d ((P : ℂ)⁻¹) (id w)) '' Ω ∧
      dBalancedDilate d (P : ℂ) z ∉ dMinkowskiSublevel d Ω 1 := by
  intro d Ω P z
  have hd : ∀ i, 1 ≤ d i := fun _ ↦ by decide
  have hΩ_open : IsOpen Ω := isOpen_ball
  have hΩ_ne : Ω.Nonempty := ⟨0, mem_ball_self (by norm_num)⟩
  have hΩ_conv : Convex ℝ Ω := convex_ball 0 10
  have hΩ_conn : IsPreconnected Ω := hΩ_conv.isPreconnected
  have hΩ_bdd : Bornology.IsBounded Ω := isBounded_ball
  have h0_mem : (0 : EuclideanSpace ℂ (Fin 2)) ∈ Ω := mem_ball_self (by norm_num)
  have hdil_eq : ∀ (c : ℂ) (w : EuclideanSpace ℂ (Fin 2)),
      dBalancedDilate d c w = (c ^ 2) • w := fun c w ↦ by
    ext i; simp [d, dBalancedDilate_apply]
  have hΩ_bal : IsDBalanced d Ω := by
    intro w hw c hc
    rw [mem_ball_zero_iff] at hw ⊢
    rw [hdil_eq, norm_smul, norm_pow]
    have hc2 : ‖c‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg c) hc
    nlinarith [norm_nonneg w]
  have hα : innerBoundaryDist Ω = 10 := by
    refine le_antisymm ?_ ?_
    · let w₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (10 : ℂ)
      have hw₀_norm : ‖w₀‖ = 10 := by simp [w₀]
      have hw₀_front : w₀ ∈ frontier Ω := by
        refine ⟨?_, ?_⟩
        · rw [mem_closure_iff_seq_limit]
          refine ⟨fun m : ℕ ↦ ((1 - 1 / ((m : ℝ) + 2) : ℝ) : ℂ) • w₀, fun m ↦ ?_, ?_⟩
          · rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by
              have : 1 / ((m : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
              linarith), hw₀_norm]
            have hpos : 0 < 1 / ((m : ℝ) + 2) := by positivity
            nlinarith
          · have hlim : Tendsto (fun m : ℕ ↦ (1 - 1 / ((m : ℝ) + 2) : ℝ)) atTop (𝓝 1) := by
              have hinv : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (𝓝 0) := by
                have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
                  (tendsto_add_atTop_nat 1)
                refine h1.congr fun m ↦ ?_
                simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
                ring
              simpa using tendsto_const_nhds.sub hinv
            have hcont : Continuous (fun t : ℝ ↦ (t : ℂ) • w₀) :=
              Complex.continuous_ofReal.smul continuous_const
            simpa only [Function.comp_def, Complex.ofReal_one, one_smul] using
              (hcont.tendsto 1).comp hlim
        · rw [hΩ_open.interior_eq]
          intro hw_mem
          rw [mem_ball_zero_iff, hw₀_norm] at hw_mem
          norm_num at hw_mem
      have hinf := Metric.infDist_le_dist_of_mem (x := (0 : EuclideanSpace ℂ (Fin 2))) hw₀_front
      rwa [dist_zero_left, hw₀_norm] at hinf
    · have hfront := frontier_nonempty_of_isOpen_isBounded hΩ_open hΩ_bdd h0_mem
      rw [innerBoundaryDist_def]
      refine (Metric.le_infDist hfront).mpr fun w hw ↦ ?_
      rw [dist_zero_left]
      by_contra hlt
      push Not at hlt
      have hw_int := hw.2
      rw [hΩ_open.interior_eq] at hw_int
      exact hw_int (mem_ball_zero_iff.mpr hlt)
  have hR : halfDiam Ω = 10 := by
    rw [halfDiam_def]
    have hdiam_le : Metric.diam Ω ≤ 20 :=
      (Metric.diam_ball (x := (0 : EuclideanSpace ℂ (Fin 2))) (r := 10)
        (by norm_num)).trans_eq (by norm_num)
    have hdiam_ge : 20 ≤ Metric.diam Ω := by
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      let t : ℝ := max 5 (10 - ε / 4)
      have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have ht_lt : t < 10 := max_lt (by norm_num) (by linarith)
      let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
      have he₀ : ‖e₀‖ = 1 := by simp [e₀]
      have hw1 : (t : ℂ) • e₀ ∈ Ω := by
        rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
          he₀, mul_one]
        exact ht_lt
      have hw2 : ((-t : ℝ) : ℂ) • e₀ ∈ Ω := by
        rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg ht_pos.le, he₀, mul_one]
        exact ht_lt
      have hdist := Metric.dist_le_diam_of_mem hΩ_bdd hw1 hw2
      have hsub : (t : ℂ) • e₀ - ((-t : ℝ) : ℂ) • e₀ = ((2 * t : ℝ) : ℂ) • e₀ := by
        rw [← sub_smul]; congr 1; push_cast; ring
      rw [dist_eq_norm, hsub, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        he₀, mul_one] at hdist
      linarith [le_max_right (5 : ℝ) (10 - ε / 4)]
    linarith [le_antisymm hdiam_le hdiam_ge]
  have hP : P = 11 := by dsimp [P]; rw [hR]; norm_num
  have hz_norm : ‖z‖ = 8 := by simp [z]
  have hdil_norm_big : 10 ≤ ‖dBalancedDilate d (P : ℂ) z‖ := by
    rw [hdil_eq, hP, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
      hz_norm]
    norm_num
  refine ⟨hΩ_open, hΩ_ne, hΩ_conn, hΩ_bdd, hΩ_bal, hΩ_conv, h0_mem, hα, hR, ?_, ?_, ?_, ?_⟩
  · rw [dMinkowskiSublevel_one_eq hd hΩ_open hΩ_ne hΩ_bal, image_id]
  · rw [mem_dMinkowskiSublevel_iff, hα, hP, dMinkowskiFunction_def]
    have hle : sInf {t : ℝ | 0 < t ∧ dBalancedDilate d ((t : ℂ)⁻¹) z ∈ Ω} ≤ (9 / 10 : ℝ) := by
      refine csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨by norm_num, ?_⟩
      rw [mem_ball_zero_iff, hdil_eq, norm_smul, norm_pow, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num), hz_norm]
      norm_num
    exact lt_of_le_of_lt hle (by norm_num)
  · rintro ⟨w, hw, hzw⟩
    have hw_eq : w = dBalancedDilate d (P : ℂ) z := by
      dsimp only [id] at hzw
      calc w = dBalancedDilate d 1 w := (dBalancedDilate_one_scalar d w).symm
        _ = dBalancedDilate d ((P : ℂ) * (P : ℂ)⁻¹) w := by
            rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (by rw [hP]; norm_num))]
        _ = dBalancedDilate d (P : ℂ) (dBalancedDilate d ((P : ℂ)⁻¹) w) :=
            (dBalancedDilate_mul d (P : ℂ) ((P : ℂ)⁻¹) w).symm
        _ = dBalancedDilate d (P : ℂ) z := by rw [hzw]
    rw [hw_eq, mem_ball_zero_iff] at hw
    linarith
  · rw [dMinkowskiSublevel_one_eq hd hΩ_open hΩ_ne hΩ_bal, mem_ball_zero_iff, not_lt]
    exact hdil_norm_big

/-- On bounded convex homogeneous domains $D = \Omega_1 = \mathbb{B}^2$ ($d = (1, 2)$, $L = 2$)
and $\Omega_2 = \mathbb{D}^2$ ($d' = (1, 1)$) at $z = 0 \in D$, we have
$S_{d',D}^{\Omega_2}(0) = \frac{1}{\sqrt{2}}$ and $S_{d,D}^{\Omega_1}(0) = 1$, while
$S_{d,\Omega_1}^{\Omega_2}(0) \ge \frac{3}{4} > \frac{1}{\sqrt{2}}$, so
$S_{d',D}^{\Omega_2}(0) < S_{d,\Omega_1}^{\Omega_2}(0)\, S_{d,D}^{\Omega_1}(0)^L$. -/
theorem erratum_thm_analogue_weight_index :
    let d : Fin 2 → ℕ := ![1, 2]
    let d' : Fin 2 → ℕ := fun _ ↦ 1
    let Ω₁ : Set (EuclideanSpace ℂ (Fin 2)) := ball 0 1
    let Ω₂ : Set (EuclideanSpace ℂ (Fin 2)) := complexEllipsoid (fun _ : Fin 2 ↦ (⊤ : ENNReal))
    (∀ i, 1 ≤ d i) ∧ (∀ i, 1 ≤ d' i) ∧
      IsOpen Ω₁ ∧ Ω₁.Nonempty ∧ IsPreconnected Ω₁ ∧ Bornology.IsBounded Ω₁ ∧ Convex ℝ Ω₁ ∧
      IsDBalanced d Ω₁ ∧ (0 : EuclideanSpace ℂ (Fin 2)) ∈ Ω₁ ∧
      (∀ a ∈ Ω₁, ∀ b ∈ Ω₁, ∃ f : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2),
        Complex.IsBiholomorphicOn f Ω₁ Ω₁ ∧ f a = b) ∧
      IsOpen Ω₂ ∧ Ω₂.Nonempty ∧ IsPreconnected Ω₂ ∧ Bornology.IsBounded Ω₂ ∧ Convex ℝ Ω₂ ∧
      IsDBalanced d' Ω₂ ∧
      (∀ a ∈ Ω₂, ∀ b ∈ Ω₂, ∃ f : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2),
        Complex.IsBiholomorphicOn f Ω₂ Ω₂ ∧ f a = b) ∧
      dBalancedSqueezingFunction d' Ω₂ Ω₁ 0 <
        dBalancedSqueezingFunction d Ω₂ Ω₁ 0 *
          (dBalancedSqueezingFunction d Ω₁ Ω₁ 0) ^ (Finset.univ.sup d) := by
  intro d d' Ω₁ Ω₂
  have hd : ∀ i, 1 ≤ d i := fun i ↦ by fin_cases i <;> decide
  have hd' : ∀ i, 1 ≤ d' i := fun _ ↦ le_rfl
  have hΩ₁_open : IsOpen Ω₁ := isOpen_ball
  have hΩ₁_ne : Ω₁.Nonempty := ⟨0, mem_ball_self zero_lt_one⟩
  have hΩ₁_conv : Convex ℝ Ω₁ := convex_ball 0 1
  have hΩ₁_conn : IsPreconnected Ω₁ := hΩ₁_conv.isPreconnected
  have hΩ₁_bdd : Bornology.IsBounded Ω₁ := isBounded_ball
  have h0_Ω₁ : (0 : EuclideanSpace ℂ (Fin 2)) ∈ Ω₁ := mem_ball_self zero_lt_one
  have hΩ₁_bal : IsDBalanced d Ω₁ := by
    intro z hz c hc
    rw [mem_ball_zero_iff] at hz ⊢
    rw [← sq_lt_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq] at hz ⊢
    simp only [Fin.sum_univ_two, dBalancedDilate_apply, d, Matrix.cons_val_zero,
      Matrix.cons_val_one, pow_one, norm_mul, norm_pow] at hz ⊢
    have hc2 : ‖c‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg c) hc
    have hc4 : (‖c‖ ^ 2) ^ 2 ≤ 1 := pow_le_one₀ (sq_nonneg _) hc2
    nlinarith [sq_nonneg ‖z 0‖, sq_nonneg ‖z 1‖]
  have hΩ₁_hom : ∀ a ∈ Ω₁, ∀ b ∈ Ω₁,
      ∃ f : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2),
        Complex.IsBiholomorphicOn f Ω₁ Ω₁ ∧ f a = b := fun a ha b hb ↦
    ⟨Complex.unitBallMobius b ∘ Complex.unitBallMobius a,
      (Complex.isBiholomorphicOn_unitBallMobius hb).comp
        (Complex.isBiholomorphicOn_unitBallMobius ha),
      by simp⟩
  have hΩ₂_eq : Ω₂ = {w : EuclideanSpace ℂ (Fin 2) | ∀ j : Fin 2, ‖w j‖ < 1} :=
    complexEllipsoid_top_eq_polydisc 2
  have hΩ₂_open : IsOpen Ω₂ := isOpen_complexEllipsoid _
  have hΩ₂_ne : Ω₂.Nonempty := nonempty_complexEllipsoid fun _ ↦ by simp
  have hΩ₂_conv : Convex ℝ Ω₂ := convex_complexEllipsoid fun _ ↦ le_top
  have hΩ₂_conn : IsPreconnected Ω₂ := hΩ₂_conv.isPreconnected
  have hΩ₂_bdd : Bornology.IsBounded Ω₂ := isBounded_complexEllipsoid _
  have hΩ₂_bal : IsDBalanced d' Ω₂ :=
    (isDBalanced_one_iff_balanced Ω₂).mpr (balanced_complexEllipsoid _)
  have hΩ₂_bal_d : IsDBalanced d Ω₂ := by
    intro w hw c hc
    rw [hΩ₂_eq] at hw ⊢
    intro j
    have hwj : ‖w j‖ < 1 := hw j
    rw [dBalancedDilate_apply, norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg c) hc)).trans_lt hwj
  have hΩ₂_hom : ∀ a ∈ Ω₂, ∀ b ∈ Ω₂,
      ∃ f : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2),
        Complex.IsBiholomorphicOn f Ω₂ Ω₂ ∧ f a = b := by
    intro a ha b hb
    let L : EuclideanSpace ℂ (Fin 2) ≃L[ℂ] (Fin 2 → ℂ) :=
      (WithLp.linearEquiv 2 ℂ (Fin 2 → ℂ)).toContinuousLinearEquiv
    have himg : L '' Ω₂ = ball (0 : Fin 2 → ℂ) 1 := by
      ext y
      obtain ⟨x, rfl⟩ := L.surjective y
      rw [L.injective.mem_set_image, hΩ₂_eq, mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
      rfl
    have ha' : L a ∈ ball (0 : Fin 2 → ℂ) 1 := himg ▸ mem_image_of_mem L ha
    have hb' : L b ∈ ball (0 : Fin 2 → ℂ) 1 := himg ▸ mem_image_of_mem L hb
    let φ := Complex.polydiscTransitiveAut (L a) (L b) ha' hb'
    have hL_bih : Complex.IsBiholomorphicOn L Ω₂ (ball (0 : Fin 2 → ℂ) 1) :=
      himg ▸ L.isBiholomorphicOn Ω₂
    have hL_symm_bih : Complex.IsBiholomorphicOn L.symm (ball (0 : Fin 2 → ℂ) 1) Ω₂ := by
      have himg_symm : L.symm '' ball (0 : Fin 2 → ℂ) 1 = Ω₂ := by
        rw [← himg, L.symm_image_image]
      exact himg_symm ▸ L.symm.isBiholomorphicOn (ball (0 : Fin 2 → ℂ) 1)
    have hφ_bih :
        Complex.IsBiholomorphicOn φ (ball (0 : Fin 2 → ℂ) 1) (ball (0 : Fin 2 → ℂ) 1) := by
      have h := φ.toIsBiholomorphicOn
      rwa [Complex.polydiscTransitiveAut_source, Complex.polydiscTransitiveAut_target] at h
    refine ⟨L.symm ∘ φ ∘ L, (hL_symm_bih.comp hφ_bih).comp hL_bih, ?_⟩
    simp only [Function.comp_apply, φ, Complex.polydiscTransitiveAut_apply_self,
      ContinuousLinearEquiv.symm_apply_apply]
  have hΩ₁_proper : Ω₁ ≠ univ := by
    intro h
    have hfront := frontier_nonempty_of_isOpen_isBounded hΩ₁_open hΩ₁_bdd h0_Ω₁
    simp [Ω₁, h] at hfront
  have hΩ₂_proper : Ω₂ ≠ univ := by
    intro h
    have h0_Ω₂ : (0 : EuclideanSpace ℂ (Fin 2)) ∈ Ω₂ :=
      zero_mem_complexEllipsoid fun _ ↦ by simp
    have hfront := frontier_nonempty_of_isOpen_isBounded hΩ₂_open hΩ₂_bdd h0_Ω₂
    simp [Ω₂, h] at hfront
  -- 1. `S_{d', Ω₁}^{Ω₂}(0) = 1 / √2` by the limit-ellipsoid polydisc formula.
  have hS_d' : dBalancedSqueezingFunction d' Ω₂ Ω₁ 0 = 1 / Real.sqrt 2 := by
    have heq_sub : ∀ r : ℝ, dMinkowskiSublevel d' Ω₂ r = minkowskiSublevel Ω₂ r := by
      intro r
      ext w
      have hfun : dMinkowskiFunction d' Ω₂ w = minkowskiFunction Ω₂ w := by
        rw [dMinkowskiFunction_def, minkowskiFunction_def]
        have hset : {t : ℝ | 0 < t ∧ dBalancedDilate d' ((t : ℂ)⁻¹) w ∈ Ω₂} =
            {t : ℝ | 0 < t ∧ ((t : ℂ)⁻¹) • w ∈ Ω₂} := by
          ext t
          simp only [mem_ofPred_eq]
          refine and_congr_right fun _ ↦ ?_
          have hdil : dBalancedDilate d' ((t : ℂ)⁻¹) w = ((t : ℂ)⁻¹) • w := by
            ext i; simp [d']
          rw [hdil]
        rw [hset]
      simp only [mem_dMinkowskiSublevel_iff, mem_minkowskiSublevel_iff, hfun]
    have hfunc : dBalancedSqueezingFunction d' Ω₂ Ω₁ 0 =
        generalizedSqueezingFunction Ω₂ Ω₁ 0 := by
      simp only [dBalancedSqueezingFunction_def, generalizedSqueezingFunction_def, heq_sub]
    rw [hfunc]
    exact generalizedSqueezingFunction_ball_complexEllipsoid_top (n := 2)
      (mem_ball_self zero_lt_one)
  -- 2. `S_{d, Ω₁}^{Ω₁}(0) = 1`.
  have hS_id : dBalancedSqueezingFunction d Ω₁ Ω₁ 0 = 1 := by
    refine le_antisymm
      (dBalancedSqueezingFunction_le_one hd hΩ₁_open hΩ₁_ne hΩ₁_bal hΩ₁_proper Ω₁ 0) ?_
    refine dBalancedSqueezingFunction_ge_of_subset_image hd hΩ₁_open hΩ₁_ne hΩ₁_bal hΩ₁_proper
      zero_lt_one (id_mem_univalentHolomorphicMaps Ω₁) rfl ?_
    rw [dMinkowskiSublevel_one_eq hd hΩ₁_open hΩ₁_ne hΩ₁_bal, image_id]
  -- 3. `S_{d, Ω₁}^{Ω₂}(0) ≥ 3 / 4` via the identity map `Ω₁ → Ω₂`.
  have hS_d_ge : (3 / 4 : ℝ) ≤ dBalancedSqueezingFunction d Ω₂ Ω₁ 0 := by
    have hid_maps : MapsTo id Ω₁ Ω₂ := fun w hw ↦ by
      rw [mem_ball_zero_iff] at hw
      rw [hΩ₂_eq]
      intro j
      exact ((PiLp.norm_apply_le w j).trans_lt hw)
    have hid_mem : id ∈ univalentHolomorphicMaps Ω₁ Ω₂ :=
      ⟨differentiableOn_id, hid_maps, injOn_id Ω₁⟩
    refine dBalancedSqueezingFunction_ge_of_subset_image hd hΩ₂_open hΩ₂_ne hΩ₂_bal_d hΩ₂_proper
      (by norm_num) hid_mem rfl ?_
    intro w hw
    rw [image_id]
    rw [mem_dMinkowskiSublevel_iff] at hw
    obtain ⟨t, ⟨ht_pos, htw⟩, ht_lt⟩ := exists_lt_of_csInf_lt
      (dMinkowskiFunction_set_nonempty hd hΩ₂_open hΩ₂_ne hΩ₂_bal_d w) hw
    rw [hΩ₂_eq] at htw
    have h0 : ‖w 0‖ / t < 1 := by
      have h1 : ‖dBalancedDilate d ((t : ℂ)⁻¹) w 0‖ < 1 := htw 0
      rw [dBalancedDilate_apply, show d 0 = 1 from rfl, pow_one, norm_mul, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg ht_pos.le, inv_mul_eq_div] at h1
      exact h1
    have h1 : ‖w 1‖ / t ^ 2 < 1 := by
      have h2 : ‖dBalancedDilate d ((t : ℂ)⁻¹) w 1‖ < 1 := htw 1
      rw [dBalancedDilate_apply, show d 1 = 2 from rfl, norm_mul, norm_pow, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg ht_pos.le, inv_pow, inv_mul_eq_div] at h2
      exact h2
    have hw0_lt : ‖w 0‖ < 3 / 4 := by
      rw [div_lt_one ht_pos] at h0
      linarith
    have hw1_lt : ‖w 1‖ < 9 / 16 := by
      rw [div_lt_one (pow_pos ht_pos 2)] at h1
      nlinarith
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg w), EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two]
    nlinarith [norm_nonneg (w 0), norm_nonneg (w 1)]
  have hsqrt2_gt : (4 : ℝ) / 3 < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt_frac : 1 / Real.sqrt 2 < 3 / 4 := by
    rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
    linarith
  refine ⟨hd, hd', hΩ₁_open, hΩ₁_ne, hΩ₁_conn, hΩ₁_bdd, hΩ₁_conv, hΩ₁_bal, h0_Ω₁, hΩ₁_hom,
    hΩ₂_open, hΩ₂_ne, hΩ₂_conn, hΩ₂_bdd, hΩ₂_conv, hΩ₂_bal, hΩ₂_hom, ?_⟩
  rw [hS_d', hS_id, one_pow, mul_one]
  exact hlt_frac.trans_le hS_d_ge

end ErrataCounterexamples

end Papers.arxiv_2211_14971
