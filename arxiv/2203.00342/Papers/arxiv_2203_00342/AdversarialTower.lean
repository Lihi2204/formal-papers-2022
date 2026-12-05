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

public import Papers.arxiv_2203_00342.Algorithms
public import Papers.arxiv_2203_00342.Convergence
public import Papers.arxiv_2203_00342.Defs

import Papers.arxiv_2203_00342.Interpolation

/-!
# Adversarial Nested-Sphere Oracle Construction

This module formalizes the coherent recursive construction of nested $(d - i - 2)$-spheres and
oracle sequences (`Papers.arxiv_2203_00342.exists_adversarial_sphere_seq` and
`exists_simultaneous_adversarial_objective`) from Section 5 and Appendix C of Guille-Escuret,
Ibrahim, Goujaud, and Mitliagkas (arXiv:2203.00342).

## Main declarations

- `Papers.arxiv_2203_00342.exists_adversarial_sphere_seq`,
  `Papers.arxiv_2203_00342.exists_simultaneous_adversarial_objective`.

## Source correspondence

- `sections/lower_bound.tex`:
  `Papers.arxiv_2203_00342.exists_adversarial_sphere_seq`.
- `sections/proof_lower_bound.tex`:
  `Papers.arxiv_2203_00342.exists_adversarial_sphere_seq`,
  `Papers.arxiv_2203_00342.exists_simultaneous_adversarial_objective`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_00342

/-! ### Coherent Recursive Adversarial Sphere Construction -/

section AdversarialTower

private noncomputable def canonicalUnitVec {d : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : EuclideanSpace ℝ (Fin d) := by
  classical
  let idx := Finset.univ.filter fun m : Fin d ↦
    V.starProjection (EuclideanSpace.single m (1 : ℝ)) ≠ 0
  exact if h : idx.Nonempty then
    let u := V.starProjection (EuclideanSpace.single (idx.min' h) (1 : ℝ))
    ‖u‖⁻¹ • u
  else 0

private lemma euclidean_eq_sum_single {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    y = ∑ m : Fin d, y m • EuclideanSpace.single m (1 : ℝ) := by
  ext k; simp [Pi.single_apply]

private lemma canonicalUnitVec_mem_and_norm {d : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hdim : 1 ≤ Module.finrank ℝ V) :
    canonicalUnitVec V ∈ V ∧ ‖canonicalUnitVec V‖ = 1 := by
  classical
  have hnot_all_zero : ¬∀ m : Fin d, V.starProjection (EuclideanSpace.single m (1 : ℝ)) = 0 := by
    intro hall
    have hbot : V = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro y hy
      calc y = V.starProjection y := (V.starProjection_eq_self_iff.mpr hy).symm
        _ = V.starProjection (∑ m : Fin d, y m • EuclideanSpace.single m (1 : ℝ)) :=
            congrArg V.starProjection (euclidean_eq_sum_single y)
        _ = ∑ m : Fin d, y m • V.starProjection (EuclideanSpace.single m (1 : ℝ)) := by
            rw [map_sum]; simp only [map_smul]
        _ = 0 := Finset.sum_eq_zero fun m _ ↦ by rw [hall m, smul_zero]
    rw [hbot, finrank_bot] at hdim; omega
  dsimp only [canonicalUnitVec]
  split_ifs with h
  · set u := V.starProjection (EuclideanSpace.single (_ : Fin d) (1 : ℝ))
    have hu_ne : u ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
    exact ⟨V.smul_mem ‖u‖⁻¹ (V.starProjection_apply_mem _), norm_smul_inv_norm hu_ne⟩
  · push Not at hnot_all_zero
    obtain ⟨m, hm⟩ := hnot_all_zero
    exact absurd ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩⟩ h

private noncomputable def freshDirVec {d : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := by
  classical exact if w ≠ 0 then ‖w‖⁻¹ • w else canonicalUnitVec V

private lemma freshDirVec_mem_and_norm {d : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hdim : 1 ≤ Module.finrank ℝ V)
    {c xNext : EuclideanSpace ℝ (Fin d)} :
    let w := V.starProjection (xNext - c)
    let v := freshDirVec V w
    (v ∈ V ∧ ‖v‖ = 1) ∧ w = ‖w‖ • v := by
  intro w v
  dsimp only [v, freshDirVec]
  split_ifs with hw
  · exact ⟨⟨V.smul_mem ‖w‖⁻¹ (V.starProjection_apply_mem _), norm_smul_inv_norm hw⟩,
      by rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw), one_smul]⟩
  · push Not at hw
    exact ⟨canonicalUnitVec_mem_and_norm hdim, by rw [hw, norm_zero, zero_smul]⟩

private noncomputable def initGrad {d : ℕ} (hd : 2 ≤ d) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)

private lemma norm_initGrad {d : ℕ} (hd : 2 ≤ d) : ‖initGrad hd‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 ⟨0, by omega⟩

private lemma initGrad_ne_zero {d : ℕ} (hd : 2 ≤ d) : initGrad hd ≠ 0 := by
  intro h; have hn := norm_initGrad hd; rw [h, norm_zero] at hn; exact zero_ne_one hn

private noncomputable def advNextState {d : ℕ} (hd : 2 ≤ d) (μ L α₀ : ℝ) (n : ℕ)
    (prev : Fin (n + 1) → EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ×
        Submodule ℝ (EuclideanSpace ℝ (Fin d))))
    (xNext : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ×
      Submodule ℝ (EuclideanSpace ℝ (Fin d)) := by
  classical
  let cCurr := (prev (Fin.last n)).2.2.2.1
  let VCurr := (prev (Fin.last n)).2.2.2.2
  let rCurr := adversarialSphereRadius μ L α₀ ‖initGrad hd‖ n
  let rNext := adversarialSphereRadius μ L α₀ ‖initGrad hd‖ (n + 1)
  let matchIdx := Finset.univ.filter fun j : Fin (n + 1) ↦ xNext = (prev j).1
  exact if hMatch : matchIdx.Nonempty then
    let j₀ := matchIdx.min' hMatch
    let v := canonicalUnitVec VCurr
    ((prev j₀).2.1, (prev j₀).2.2.1, cCurr - (μ / L * rCurr) • v, VCurr ⊓ (Submodule.span ℝ {v})ᗮ)
  else
    let v := freshDirVec VCurr (VCurr.starProjection (xNext - cCurr))
    let cNext := cCurr - (μ / L * rCurr) • v
    let dSq := ‖xNext - cNext‖ ^ 2 + rNext ^ 2
    ((L * Real.sqrt dSq / ‖xNext - cNext‖) • (xNext - cNext), (μ + L) / 4 * dSq, cNext,
      VCurr ⊓ (Submodule.span ℝ {v})ᗮ)

private lemma advNextState_repeated {d : ℕ} (hd : 2 ≤ d) (μ L α₀ : ℝ) (n : ℕ)
    (prev : Fin (n + 1) → EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ×
        Submodule ℝ (EuclideanSpace ℝ (Fin d))))
    (xNext : EuclideanSpace ℝ (Fin d)) (hex : ∃ j : Fin (n + 1), xNext = (prev j).1) :
    ∃ j₀ : Fin (n + 1), xNext = (prev j₀).1 ∧
      advNextState hd μ L α₀ n prev xNext =
        let cCurr := (prev (Fin.last n)).2.2.2.1
        let VCurr := (prev (Fin.last n)).2.2.2.2
        let rCurr := adversarialSphereRadius μ L α₀ ‖initGrad hd‖ n
        let v := canonicalUnitVec VCurr
        ((prev j₀).2.1, (prev j₀).2.2.1, cCurr - (μ / L * rCurr) • v,
          VCurr ⊓ (Submodule.span ℝ {v})ᗮ) := by
  dsimp only [advNextState]
  split_ifs with hMatch
  · refine ⟨_, (Finset.mem_filter.mp (Finset.min'_mem _ hMatch)).2, rfl⟩
  · obtain ⟨j, hj⟩ := hex
    exact absurd ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩ hMatch

private lemma advNextState_fresh {d : ℕ} (hd : 2 ≤ d) (μ L α₀ : ℝ) (n : ℕ)
    (prev : Fin (n + 1) → EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ×
        Submodule ℝ (EuclideanSpace ℝ (Fin d))))
    (xNext : EuclideanSpace ℝ (Fin d)) (hfresh : ∀ j : Fin (n + 1), xNext ≠ (prev j).1) :
    advNextState hd μ L α₀ n prev xNext =
      let cCurr := (prev (Fin.last n)).2.2.2.1
      let VCurr := (prev (Fin.last n)).2.2.2.2
      let rCurr := adversarialSphereRadius μ L α₀ ‖initGrad hd‖ n
      let rNext := adversarialSphereRadius μ L α₀ ‖initGrad hd‖ (n + 1)
      let v := freshDirVec VCurr (VCurr.starProjection (xNext - cCurr))
      let cNext := cCurr - (μ / L * rCurr) • v
      let dSq := ‖xNext - cNext‖ ^ 2 + rNext ^ 2
      ((L * Real.sqrt dSq / ‖xNext - cNext‖) • (xNext - cNext), (μ + L) / 4 * dSq, cNext,
        VCurr ⊓ (Submodule.span ℝ {v})ᗮ) := by
  dsimp only [advNextState]
  split_ifs with hMatch
  · obtain ⟨j, hj⟩ := hMatch
    exact absurd (Finset.mem_filter.mp hj).2 (hfresh j)
  · rfl

private noncomputable def advPrefix {d : ℕ} (hd : 2 ≤ d) (μ L α₀ : ℝ)
    (A : FirstOrderAlg (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ n : ℕ, Fin (n + 1) → EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ×
        Submodule ℝ (EuclideanSpace ℝ (Fin d)))
  | 0 => fun _ ↦
    let g₀ := initGrad hd
    (x₀, (g₀, (μ + L) / (4 * μ) * α₀ * ‖g₀‖ ^ 2, x₀ - α₀ • g₀, (Submodule.span ℝ {g₀})ᗮ))
  | n + 1 =>
    let prev := advPrefix hd μ L α₀ A x₀ n
    let xNext := A n (fun j : Fin (n + 1) ↦ ((prev j).1, (prev j).2.2.1, (prev j).2.1))
    Fin.snoc prev (xNext, advNextState hd μ L α₀ n prev xNext)

section TowerProjections

variable {d : ℕ} (hd : 2 ≤ d) (μ L α₀ : ℝ)
  (A : FirstOrderAlg (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d))

private noncomputable def advTuple (n : ℕ) := advPrefix hd μ L α₀ A x₀ n (Fin.last n)
private noncomputable def advGSeq (n : ℕ) := (advTuple hd μ L α₀ A x₀ n).2.1
private noncomputable def advFSeq (n : ℕ) := (advTuple hd μ L α₀ A x₀ n).2.2.1
private noncomputable def advCenter (n : ℕ) := (advTuple hd μ L α₀ A x₀ n).2.2.2.1
private noncomputable def advDir (n : ℕ) := (advTuple hd μ L α₀ A x₀ n).2.2.2.2

private noncomputable def advAffine (n : ℕ) : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
  AffineSubspace.mk' (advCenter hd μ L α₀ A x₀ n) (advDir hd μ L α₀ A x₀ n)

private noncomputable def advSphere (n : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  (advAffine hd μ L α₀ A x₀ n : Set (EuclideanSpace ℝ (Fin d))) ∩
    Metric.sphere (advCenter hd μ L α₀ A x₀ n)
      (adversarialSphereRadius μ L α₀ ‖advGSeq hd μ L α₀ A x₀ 0‖ n)

private lemma advPrefix_apply :
    ∀ (n : ℕ) (j : Fin (n + 1)), advPrefix hd μ L α₀ A x₀ n j = advTuple hd μ L α₀ A x₀ j.1
  | 0, j => by have hj := Fin.eq_zero j; subst hj; rfl
  | n + 1, j => Fin.lastCases rfl (fun i ↦ by
      simp only [advPrefix, Fin.snoc_castSucc, Fin.val_castSucc]
      exact advPrefix_apply n i) j

private lemma advTuple_fst_eq_oracleOrbit :
    ∀ n : ℕ, (advTuple hd μ L α₀ A x₀ n).1 =
      firstOrderOracleOrbit A (advFSeq hd μ L α₀ A x₀) (advGSeq hd μ L α₀ A x₀) x₀ n
  | 0 => rfl
  | n + 1 => by
    dsimp only [advTuple, advPrefix]
    rw [Fin.snoc_last, firstOrderOracleOrbit_succ]; dsimp only
    congr 1; funext j; rw [advPrefix_apply]
    exact Prod.ext (advTuple_fst_eq_oracleOrbit j.1) rfl

private lemma advGSeq_zero : advGSeq hd μ L α₀ A x₀ 0 = initGrad hd := rfl

end TowerProjections

private lemma mem_advSphere_iff {d : ℕ} {hd : 2 ≤ d} {μ L α₀ : ℝ}
    {A : FirstOrderAlg (EuclideanSpace ℝ (Fin d))} {x₀ x : EuclideanSpace ℝ (Fin d)} {i : ℕ} :
    x ∈ advSphere hd μ L α₀ A x₀ i ↔
      x - advCenter hd μ L α₀ A x₀ i ∈ advDir hd μ L α₀ A x₀ i ∧
        ‖x - advCenter hd μ L α₀ A x₀ i‖ = adversarialSphereRadius μ L α₀ ‖initGrad hd‖ i := by
  simp only [advSphere, advAffine, Set.mem_inter_iff, SetLike.mem_coe, AffineSubspace.mem_mk',
    vsub_eq_sub, Metric.mem_sphere, dist_eq_norm, advGSeq_zero]

private lemma sphere_point_mem {d : ℕ} {c u : EuclideanSpace ℝ (Fin d)}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {r : ℝ} (hr : 0 ≤ r) (huV : u ∈ V)
    (hu_norm : ‖u‖ = 1) :
    (c + r • u) - c ∈ V ∧ ‖(c + r • u) - c‖ = r := by
  rw [add_sub_cancel_left]
  exact ⟨V.smul_mem r huV, by rw [norm_smul, Real.norm_of_nonneg hr, hu_norm, mul_one]⟩

private lemma sphere_step_finrank_and_subset {d : ℕ} {μ L : ℝ}
    {c : EuclideanSpace ℝ (Fin d)} {V : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {v : EuclideanSpace ℝ (Fin d)} (hv_mem : v ∈ V) (hv_norm : ‖v‖ = 1)
    {r₀ r₁ : ℝ} (hr₀ : 0 ≤ r₀) (hr_sq : r₁ ^ 2 = (1 - μ ^ 2 / L ^ 2) * r₀ ^ 2) :
    let c' := c - (μ / L * r₀) • v
    let V' : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := V ⊓ (Submodule.span ℝ {v})ᗮ
    1 + Module.finrank ℝ V' = Module.finrank ℝ V ∧
      ∀ x : EuclideanSpace ℝ (Fin d),
        x - c' ∈ V' → ‖x - c'‖ = r₁ → x - c ∈ V ∧ ‖x - c‖ = r₀ := by
  intro c' V'
  have hv_ne : v ≠ 0 := fun h ↦ by rw [h, norm_zero] at hv_norm; exact zero_ne_one hv_norm
  have hspan_le : Submodule.span ℝ {v} ≤ V := (Submodule.span_singleton_le_iff_mem v V).mpr hv_mem
  have hdim_eq : 1 + Module.finrank ℝ V' = Module.finrank ℝ V := by
    have h1 := Submodule.finrank_add_inf_finrank_orthogonal hspan_le
    rwa [finrank_span_singleton hv_ne, inf_comm] at h1
  refine ⟨hdim_eq, fun x hxV' hxr₁ ↦ ?_⟩
  have hx_orth : inner ℝ (x - c') v = 0 := by
    rw [real_inner_comm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hxV'.2
  have hxc_eq : x - c = (x - c') - (μ / L * r₀) • v := by dsimp only [c']; abel
  have hxc_sq : ‖x - c‖ ^ 2 = r₀ ^ 2 := by
    rw [hxc_eq, norm_sub_sq_real, real_inner_smul_right, hx_orth, mul_zero, mul_zero, sub_zero,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hv_norm, one_pow, mul_one, hxr₁, hr_sq]; ring
  exact ⟨hxc_eq ▸ V.sub_mem hxV'.1 (V.smul_mem _ hv_mem), by nlinarith [norm_nonneg (x - c)]⟩

private lemma fresh_step_geometry {d : ℕ} {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L)
    {c xNext : EuclideanSpace ℝ (Fin d)} {V : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    (hdim : 1 ≤ Module.finrank ℝ V) {r₀ r₁ : ℝ} (hr₀ : 0 < r₀)
    (hr_sq : r₁ ^ 2 = (1 - μ ^ 2 / L ^ 2) * r₀ ^ 2) :
    let v := freshDirVec V (V.starProjection (xNext - c))
    let c' := c - (μ / L * r₀) • v
    let V' : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := V ⊓ (Submodule.span ℝ {v})ᗮ
    let dSq := ‖xNext - c'‖ ^ 2 + r₁ ^ 2
    let g' := (L * Real.sqrt dSq / ‖xNext - c'‖) • (xNext - c')
    let f' := (μ + L) / 4 * dSq
    (v ∈ V ∧ ‖v‖ = 1) ∧
      ∀ xStar : EuclideanSpace ℝ (Fin d), xStar - c' ∈ V' → ‖xStar - c'‖ = r₁ →
        r₀ ^ 2 ≤ ‖xNext - xStar‖ ^ 2 ∧ ‖g'‖ ≤ L * ‖xNext - xStar‖ ∧
          μ * ‖xNext - xStar‖ ^ 2 ≤ inner ℝ g' (xNext - xStar) ∧
          f' = (μ + L) / 4 * ‖xNext - xStar‖ ^ 2 := by
  intro v c' V' dSq g' f'
  let w := V.starProjection (xNext - c)
  have hL : 0 < L := hμ.trans hμL
  obtain ⟨hv, hw_eq⟩ := freshDirVec_mem_and_norm hdim (c := c) (xNext := xNext)
  have hdecomp : xNext - c' = (xNext - c - w) + (‖w‖ + μ / L * r₀) • v := by
    dsimp only [c', v]; rw [add_smul, ← hw_eq]; abel
  have horth_wv : inner ℝ (xNext - c - w) ((‖w‖ + μ / L * r₀) • v) = 0 :=
    V.starProjection_inner_eq_zero (xNext - c) _ (V.smul_mem _ hv.1)
  have hcoef_pos : 0 < ‖w‖ + μ / L * r₀ :=
    add_pos_of_nonneg_of_pos (norm_nonneg w) (mul_pos (div_pos hμ hL) hr₀)
  have hu_ge_sq : (μ / L * r₀) ^ 2 ≤ ‖xNext - c'‖ ^ 2 := by
    have hexp : ‖xNext - c'‖ ^ 2 = ‖xNext - c - w‖ ^ 2 + (‖w‖ + μ / L * r₀) ^ 2 := by
      rw [hdecomp, norm_add_sq_real, horth_wv, mul_zero, add_zero, norm_smul,
        Real.norm_of_nonneg hcoef_pos.le, hv.2, mul_one]
    linarith [sq_nonneg ‖xNext - c - w‖,
      pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left (norm_nonneg w) :
        μ / L * r₀ ≤ ‖w‖ + μ / L * r₀) 2]
  have hu_pos : 0 < ‖xNext - c'‖ := by
    nlinarith [norm_nonneg (xNext - c'), mul_pos (div_pos hμ hL) hr₀]
  refine ⟨hv, fun xStar hxV' hxr₁ ↦ ?_⟩
  have horth_star : inner ℝ (xNext - c') (c' - xStar) = 0 := by
    have hneg_mem : c' - xStar ∈ V' :=
      (show c' - xStar = -(xStar - c') by abel) ▸ V'.neg_mem hxV'
    have hin1 := V.starProjection_inner_eq_zero (xNext - c) _ hneg_mem.1
    have hin2 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hneg_mem.2
    rw [hdecomp, inner_add_left, real_inner_smul_left, hin1, hin2, mul_zero, add_zero]
  have hdist_sq : ‖xNext - xStar‖ ^ 2 = dSq := by
    rw [show xNext - xStar = (xNext - c') + (c' - xStar) by abel, norm_add_sq_real, horth_star,
      mul_zero, add_zero, norm_sub_rev c' xStar, hxr₁]
  have hdSq_ge : r₀ ^ 2 ≤ dSq := by
    dsimp only [dSq]; rw [hr_sq]
    linarith [show (μ / L * r₀) ^ 2 + (1 - μ ^ 2 / L ^ 2) * r₀ ^ 2 = r₀ ^ 2 by ring]
  have hdSq_pos : 0 < dSq := (sq_pos_of_pos hr₀).trans_le hdSq_ge
  have heb : ‖g'‖ ≤ L * ‖xNext - xStar‖ := by
    dsimp only [g']
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (mul_nonneg hL.le (Real.sqrt_nonneg _))
      hu_pos.le), div_mul_cancel₀ _ hu_pos.ne', ← hdist_sq, Real.sqrt_sq (norm_nonneg _)]
  have hrsi : μ * ‖xNext - xStar‖ ^ 2 ≤ inner ℝ g' (xNext - xStar) := by
    have hin_x : inner ℝ (xNext - c') (xNext - xStar) = ‖xNext - c'‖ ^ 2 := by
      rw [show xNext - xStar = (xNext - c') + (c' - xStar) by abel, inner_add_right,
        real_inner_self_eq_norm_sq, horth_star, add_zero]
    have hin_g : inner ℝ g' (xNext - xStar) = L * Real.sqrt dSq * ‖xNext - c'‖ := by
      dsimp only [g']; rw [real_inner_smul_left, hin_x]
      have hne : ‖xNext - c'‖ ≠ 0 := hu_pos.ne'; field_simp
    rw [hdist_sq, hin_g]
    have hpoly : (μ * Real.sqrt dSq) ^ 2 ≤ (L * ‖xNext - c'‖) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hdSq_pos.le]
      have hdiff_id : L ^ 2 * ‖xNext - c'‖ ^ 2 - μ ^ 2 * dSq =
          (L ^ 2 - μ ^ 2) * (‖xNext - c'‖ ^ 2 - (μ / L * r₀) ^ 2) := by
        dsimp only [dSq]; rw [hr_sq]; have hLne : L ≠ 0 := hL.ne'; field_simp; ring
      linarith [mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hμ.le hμL.le 2))
        (sub_nonneg.mpr hu_ge_sq)]
    have hlin : μ * Real.sqrt dSq ≤ L * ‖xNext - c'‖ := by
      nlinarith [mul_nonneg hμ.le (Real.sqrt_nonneg dSq), mul_nonneg hL.le hu_pos.le]
    calc μ * dSq = (μ * Real.sqrt dSq) * Real.sqrt dSq := by
          rw [mul_assoc, ← sq, Real.sq_sqrt hdSq_pos.le]
      _ ≤ (L * ‖xNext - c'‖) * Real.sqrt dSq :=
          mul_le_mul_of_nonneg_right hlin (Real.sqrt_nonneg dSq)
      _ = L * Real.sqrt dSq * ‖xNext - c'‖ := by ring
  exact ⟨hdist_sq ▸ hdSq_ge, heb, hrsi, by dsimp only [f']; rw [hdist_sq]⟩

private lemma base_step_invariants {d : ℕ} (hd : 2 ≤ d) {μ L α₀ : ℝ} (hμ : 0 < μ) (hμL : μ < L)
    (hα₀ : α₀ ∈ Set.Icc (μ / L ^ 2) (max (μ / L ^ 2) (1 / (2 * μ))))
    (A : FirstOrderAlg (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Module.finrank ℝ (advDir hd μ L α₀ A x₀ 0) = d - 1 ∧
      ∀ xStar ∈ advSphere hd μ L α₀ A x₀ 0,
        ‖x₀ - xStar‖ ^ 2 = α₀ * ‖initGrad hd‖ ^ 2 / μ ∧
          ‖advGSeq hd μ L α₀ A x₀ 0‖ ≤ L * ‖x₀ - xStar‖ ∧
          μ * ‖x₀ - xStar‖ ^ 2 ≤ inner ℝ (advGSeq hd μ L α₀ A x₀ 0) (x₀ - xStar) ∧
          advFSeq hd μ L α₀ A x₀ 0 = (μ + L) / 4 * ‖x₀ - xStar‖ ^ 2 := by
  let g₀ := initGrad hd
  have hL : 0 < L := hμ.trans hμL
  have hdim : Module.finrank ℝ (advDir hd μ L α₀ A x₀ 0) = d - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {g₀})
    rw [finrank_span_singleton (initGrad_ne_zero hd), finrank_euclideanSpace_fin] at hsum
    change Module.finrank ℝ (Submodule.span ℝ {g₀})ᗮ = d - 1; omega
  refine ⟨hdim, fun xStar hxStar ↦ ?_⟩
  obtain ⟨hx_dir, hx_norm⟩ := mem_advSphere_iff.mp hxStar
  have horth : inner ℝ g₀ (advCenter hd μ L α₀ A x₀ 0 - xStar) = 0 := by
    have hmem_neg : advCenter hd μ L α₀ A x₀ 0 - xStar ∈ (Submodule.span ℝ {g₀})ᗮ :=
      (show advCenter hd μ L α₀ A x₀ 0 - xStar = -(xStar - advCenter hd μ L α₀ A x₀ 0) by abel) ▸
        (Submodule.span ℝ {g₀})ᗮ.neg_mem hx_dir
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hmem_neg
  have hsplit : x₀ - xStar = α₀ • g₀ + (advCenter hd μ L α₀ A x₀ 0 - xStar) := by
    change x₀ - xStar = α₀ • g₀ + ((x₀ - α₀ • g₀) - xStar); abel
  obtain ⟨hα_pos, _, _, _⟩ := alpha_pos_and_sub_sq_pos hμ hμL hα₀
  have hdist_sq : ‖x₀ - xStar‖ ^ 2 = α₀ * ‖g₀‖ ^ 2 / μ := by
    rw [hsplit, norm_add_sq_real, real_inner_smul_left, horth, mul_zero, mul_zero, add_zero,
      norm_smul, Real.norm_of_nonneg hα_pos.le, mul_pow,
      norm_sub_rev (advCenter hd μ L α₀ A x₀ 0) xStar, hx_norm]
    have hr0 := adversarialSphereRadius_sq hμ hμL hα₀ (gNorm := ‖g₀‖) 0
    rw [pow_zero, mul_one] at hr0; rw [hr0]
    have hμne : μ ≠ 0 := hμ.ne'; field_simp; ring
  have hsec : μ * ‖x₀ - xStar‖ ^ 2 ≤ inner ℝ g₀ (x₀ - xStar) := by
    rw [hdist_sq, hsplit, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      horth, add_zero]
    have hμne : μ ≠ 0 := hμ.ne'; exact le_of_eq (by field_simp)
  have heb : ‖g₀‖ ≤ L * ‖x₀ - xStar‖ := by
    have hsq : ‖g₀‖ ^ 2 ≤ (L * ‖x₀ - xStar‖) ^ 2 := by
      rw [mul_pow, hdist_sq]
      have h1 := mul_le_mul_of_nonneg_left hα₀.1 (div_nonneg (sq_nonneg L) hμ.le)
      have hLne : L ≠ 0 := hL.ne'; have hμne : μ ≠ 0 := hμ.ne'
      have hlhs : L ^ 2 / μ * (μ / L ^ 2) = 1 := by field_simp
      have hrhs : L ^ 2 / μ * α₀ = L ^ 2 * (α₀ / μ) := by ring
      have hα_ge : 1 ≤ L ^ 2 * (α₀ / μ) := by linarith
      calc ‖g₀‖ ^ 2 = 1 * ‖g₀‖ ^ 2 := (one_mul _).symm
        _ ≤ (L ^ 2 * (α₀ / μ)) * ‖g₀‖ ^ 2 := mul_le_mul_of_nonneg_right hα_ge (sq_nonneg _)
        _ = L ^ 2 * (α₀ * ‖g₀‖ ^ 2 / μ) := by ring
    nlinarith [norm_nonneg g₀, mul_nonneg hL.le (norm_nonneg (x₀ - xStar))]
  have hf0 : advFSeq hd μ L α₀ A x₀ 0 = (μ + L) / 4 * ‖x₀ - xStar‖ ^ 2 := by
    change (μ + L) / (4 * μ) * α₀ * ‖g₀‖ ^ 2 = (μ + L) / 4 * ‖x₀ - xStar‖ ^ 2
    rw [hdist_sq]; ring
  exact ⟨hdist_sq, heb, hsec, hf0⟩

private def advPointwiseCond {d : ℕ} (μ L : ℝ)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin d)) (fSeq : ℕ → ℝ)
    (gSeq : ℕ → EuclideanSpace ℝ (Fin d)) (xStar : EuclideanSpace ℝ (Fin d)) (i : ℕ) : Prop :=
  ∀ j ≤ i, ‖gSeq j‖ ≤ L * ‖xSeq j - xStar‖ ∧
    μ * ‖xSeq j - xStar‖ ^ 2 ≤ inner ℝ (gSeq j) (xSeq j - xStar) ∧
    fSeq j = (μ + L) / 4 * ‖xSeq j - xStar‖ ^ 2

private def advLevelInv {d : ℕ} (hd : 2 ≤ d) (μ L α₀ : ℝ)
    (A : FirstOrderAlg (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d))
    (i : ℕ) : Prop :=
  let fSeq := advFSeq hd μ L α₀ A x₀
  let gSeq := advGSeq hd μ L α₀ A x₀
  let xSeq := firstOrderOracleOrbit A fSeq gSeq x₀
  Module.finrank ℝ (advDir hd μ L α₀ A x₀ i) = d - i - 1 ∧
    (∀ k : ℕ, k + 1 ≤ i → advSphere hd μ L α₀ A x₀ (k + 1) ⊆ advSphere hd μ L α₀ A x₀ k) ∧
    (∀ a b : ℕ, a ≤ i → b ≤ i → xSeq a = xSeq b → fSeq a = fSeq b ∧ gSeq a = gSeq b) ∧
    (∀ xStar ∈ advSphere hd μ L α₀ A x₀ i,
      advPointwiseCond μ L xSeq fSeq gSeq xStar i ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ i →
          adversarialSphereRadius μ L α₀ ‖initGrad hd‖ (k - 1) ^ 2 ≤ ‖xSeq k - xStar‖ ^ 2)

private lemma repeated_dist_lower_bound {d : ℕ} (hd : 2 ≤ d) {μ L α₀ : ℝ} (hμ : 0 < μ)
    (hμL : μ < L) (hα₀ : α₀ ∈ Set.Icc (μ / L ^ 2) (max (μ / L ^ 2) (1 / (2 * μ))))
    (A : FirstOrderAlg (EuclideanSpace ℝ (Fin d))) (x₀ xStar : EuclideanSpace ℝ (Fin d))
    {m j : ℕ} (hj_le : j ≤ m) (hxStar_0 : xStar ∈ advSphere hd μ L α₀ A x₀ 0)
    (hdist_m : ∀ k : ℕ, 1 ≤ k → k ≤ m →
      adversarialSphereRadius μ L α₀ ‖initGrad hd‖ (k - 1) ^ 2 ≤
        ‖firstOrderOracleOrbit A (advFSeq hd μ L α₀ A x₀)
            (advGSeq hd μ L α₀ A x₀) x₀ k - xStar‖ ^ 2) :
    adversarialSphereRadius μ L α₀ ‖initGrad hd‖ m ^ 2 ≤
      ‖firstOrderOracleOrbit A (advFSeq hd μ L α₀ A x₀)
          (advGSeq hd μ L α₀ A x₀) x₀ j - xStar‖ ^ 2 := by
  have hg0_nonneg : 0 ≤ ‖initGrad hd‖ := norm_nonneg _
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj_pos
  · rw [firstOrderOracleOrbit_zero,
      ((base_step_invariants hd hμ hμL hα₀ A x₀).2 xStar hxStar_0).1]
    have hanti := adversarialSphereRadius_antitone hμ hμL hα₀ hg0_nonneg (Nat.zero_le m)
    have hr_le := pow_le_pow_left₀ (adversarialSphereRadius_nonneg hμ hμL α₀ hg0_nonneg m) hanti 2
    have hr0_sq := adversarialSphereRadius_sq hμ hμL hα₀ (gNorm := ‖initGrad hd‖) 0
    rw [pow_zero, mul_one] at hr0_sq
    have hr0_le : adversarialSphereRadius μ L α₀ ‖initGrad hd‖ 0 ^ 2 ≤
        α₀ * ‖initGrad hd‖ ^ 2 / μ := by
      rw [hr0_sq]
      linarith [sq_nonneg (α₀ * ‖initGrad hd‖),
        show (α₀ / μ - α₀ ^ 2) * ‖initGrad hd‖ ^ 2 =
          α₀ * ‖initGrad hd‖ ^ 2 / μ - (α₀ * ‖initGrad hd‖) ^ 2 by ring]
    exact hr_le.trans hr0_le
  · have hanti := adversarialSphereRadius_antitone hμ hμL hα₀ hg0_nonneg
      (show j - 1 ≤ m by omega)
    exact (pow_le_pow_left₀ (adversarialSphereRadius_nonneg hμ hμL α₀ hg0_nonneg m) hanti 2).trans
      (hdist_m j hj_pos hj_le)

private lemma sphere_chain_to_zero {d : ℕ} (hd : 2 ≤ d) (μ L α₀ : ℝ)
    (A : FirstOrderAlg (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d)) {m : ℕ}
    (hsub_m : ∀ k : ℕ, k + 1 ≤ m → advSphere hd μ L α₀ A x₀ (k + 1) ⊆ advSphere hd μ L α₀ A x₀ k)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ advSphere hd μ L α₀ A x₀ m) :
    z ∈ advSphere hd μ L α₀ A x₀ 0 := by
  have hchain : ∀ t ≤ m, z ∈ advSphere hd μ L α₀ A x₀ (m - t) := by
    intro t; induction t with
    | zero => intro _; simpa using hz
    | succ s ihs =>
      intro hs; have hidx : m - (s + 1) + 1 = m - s := by omega
      exact hsub_m (m - (s + 1)) (by omega) (hidx ▸ ihs (by omega))
  simpa using hchain m le_rfl

private lemma advTower_step_repeated {d : ℕ} (hd : 2 ≤ d) {μ L α₀ : ℝ} (hμ : 0 < μ) (hμL : μ < L)
    (hα₀ : α₀ ∈ Set.Icc (μ / L ^ 2) (max (μ / L ^ 2) (1 / (2 * μ))))
    (A : FirstOrderAlg (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d))
    {m : ℕ} (hm : m + 1 + 2 ≤ d) (hinv : advLevelInv hd μ L α₀ A x₀ m)
    {j₀ : Fin (m + 1)}
    (hj₀_eq : firstOrderOracleOrbit A (advFSeq hd μ L α₀ A x₀) (advGSeq hd μ L α₀ A x₀) x₀ (m + 1) =
      firstOrderOracleOrbit A (advFSeq hd μ L α₀ A x₀) (advGSeq hd μ L α₀ A x₀) x₀ j₀.1)
    (hg_A : advGSeq hd μ L α₀ A x₀ (m + 1) = advGSeq hd μ L α₀ A x₀ j₀.1)
    (hf_A : advFSeq hd μ L α₀ A x₀ (m + 1) = advFSeq hd μ L α₀ A x₀ j₀.1)
    (hc_A : advCenter hd μ L α₀ A x₀ (m + 1) = advCenter hd μ L α₀ A x₀ m -
      (μ / L * adversarialSphereRadius μ L α₀ ‖initGrad hd‖ m) •
        canonicalUnitVec (advDir hd μ L α₀ A x₀ m))
    (hV_A : advDir hd μ L α₀ A x₀ (m + 1) = advDir hd μ L α₀ A x₀ m ⊓
      (Submodule.span ℝ {canonicalUnitVec (advDir hd μ L α₀ A x₀ m)})ᗮ) :
    advLevelInv hd μ L α₀ A x₀ (m + 1) := by
  obtain ⟨hdim_m, hsub_m, hcons_m, hpts_m⟩ := hinv
  obtain ⟨hv_mem, hv_norm⟩ := canonicalUnitVec_mem_and_norm (V := advDir hd μ L α₀ A x₀ m)
    (by omega)
  have hr_m_pos := adversarialSphereRadius_pos hμ hμL hα₀ (gNorm := ‖initGrad hd‖)
    (by rw [norm_initGrad hd]; exact one_pos) m
  have hr_succ_sq := adversarialSphereRadius_succ_sq hμ hμL hα₀ (gNorm := ‖initGrad hd‖) m
  obtain ⟨hdim_step, hsub_step⟩ := sphere_step_finrank_and_subset
    (c := advCenter hd μ L α₀ A x₀ m) (μ := μ) (L := L) hv_mem hv_norm hr_m_pos.le hr_succ_sq
  have hdim_succ : Module.finrank ℝ (advDir hd μ L α₀ A x₀ (m + 1)) = d - (m + 1) - 1 := by
    rw [hV_A]; omega
  have hsub_one : advSphere hd μ L α₀ A x₀ (m + 1) ⊆ advSphere hd μ L α₀ A x₀ m := fun x hx ↦ by
    obtain ⟨hx_dir, hx_norm⟩ := mem_advSphere_iff.mp hx
    rw [hc_A, hV_A] at hx_dir; rw [hc_A] at hx_norm
    exact mem_advSphere_iff.mpr (hsub_step x hx_dir hx_norm)
  refine ⟨hdim_succ, fun k hk ↦ ?_, fun a b ha hb hab ↦ ?_, fun xStar hxStar ↦ ?_⟩
  · rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ hk) with rfl | hlt
    · exact hsub_one
    · exact hsub_m k hlt
  · rcases eq_or_lt_of_le ha with rfl | ha_lt <;> rcases eq_or_lt_of_le hb with rfl | hb_lt
    · exact ⟨rfl, rfl⟩
    · obtain ⟨hfb, hgb⟩ := hcons_m j₀.1 b (Nat.le_of_lt_succ j₀.2) (by omega)
        (hj₀_eq.symm.trans hab)
      exact ⟨hf_A.trans hfb, hg_A.trans hgb⟩
    · obtain ⟨hfa, hga⟩ := hcons_m a j₀.1 (by omega) (Nat.le_of_lt_succ j₀.2) (hab.trans hj₀_eq)
      exact ⟨hfa.trans hf_A.symm, hga.trans hg_A.symm⟩
    · exact hcons_m a b (by omega) (by omega) hab
  · have hxStar_m := hsub_one hxStar
    obtain ⟨hpt_m, hdist_m⟩ := hpts_m xStar hxStar_m
    refine ⟨fun j hj ↦ ?_, fun k hk1 hk_le ↦ ?_⟩
    · rcases eq_or_lt_of_le hj with rfl | hj_lt
      · rw [hg_A, hf_A, hj₀_eq]; exact hpt_m j₀.1 (Nat.le_of_lt_succ j₀.2)
      · exact hpt_m j (by omega)
    · rcases eq_or_lt_of_le hk_le with rfl | hk_lt
      · rw [Nat.add_sub_cancel, hj₀_eq]
        exact repeated_dist_lower_bound hd hμ hμL hα₀ A x₀ xStar (Nat.le_of_lt_succ j₀.2)
          (sphere_chain_to_zero hd μ L α₀ A x₀ hsub_m hxStar_m) hdist_m
      · exact hdist_m k hk1 (by omega)

private lemma advTower_invariants {d : ℕ} (hd : 2 ≤ d) {μ L α₀ : ℝ} (hμ : 0 < μ) (hμL : μ < L)
    (hα₀ : α₀ ∈ Set.Icc (μ / L ^ 2) (max (μ / L ^ 2) (1 / (2 * μ))))
    (A : FirstOrderAlg (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ i : ℕ, i + 2 ≤ d → advLevelInv hd μ L α₀ A x₀ i := by
  intro i
  induction i with
  | zero =>
    intro _
    obtain ⟨hdim0, hbase0⟩ := base_step_invariants hd hμ hμL hα₀ A x₀
    refine ⟨by simpa using hdim0, fun _ hk ↦ by omega, fun a b ha hb _ ↦ ?_,
      fun xStar hxStar ↦ ⟨fun j hj ↦ ?_, fun _ hk1 hk0 ↦ by omega⟩⟩
    · have hab : a = b := by omega
      subst hab; exact ⟨rfl, rfl⟩
    · obtain rfl : j = 0 := by omega
      obtain ⟨_, heb, hsec, hf0⟩ := hbase0 xStar hxStar
      exact ⟨heb, hsec, hf0⟩
  | succ m ih =>
    intro hm
    have hinv := ih (by omega)
    let prev := advPrefix hd μ L α₀ A x₀ m
    let xNext := A m (fun j : Fin (m + 1) ↦ ((prev j).1, (prev j).2.2.1, (prev j).2.1))
    have hxNext_eq : xNext =
        firstOrderOracleOrbit A (advFSeq hd μ L α₀ A x₀) (advGSeq hd μ L α₀ A x₀) x₀ (m + 1) := by
      have h := advTuple_fst_eq_oracleOrbit hd μ L α₀ A x₀ (m + 1)
      dsimp only [advTuple, advPrefix] at h; rwa [Fin.snoc_last] at h
    have hprev_fst : ∀ j : Fin (m + 1), (prev j).1 =
        firstOrderOracleOrbit A (advFSeq hd μ L α₀ A x₀) (advGSeq hd μ L α₀ A x₀) x₀ j.1 :=
      fun j ↦ by
        dsimp only [prev]; rw [advPrefix_apply]
        exact advTuple_fst_eq_oracleOrbit hd μ L α₀ A x₀ j.1
    have hprev_snd : ∀ j : Fin (m + 1),
        (prev j).2.1 = advGSeq hd μ L α₀ A x₀ j.1 ∧
          (prev j).2.2.1 = advFSeq hd μ L α₀ A x₀ j.1 :=
      fun j ↦ by dsimp only [prev]; rw [advPrefix_apply]; exact ⟨rfl, rfl⟩
    have hlast_cV : (prev (Fin.last m)).2.2.2.1 = advCenter hd μ L α₀ A x₀ m ∧
        (prev (Fin.last m)).2.2.2.2 = advDir hd μ L α₀ A x₀ m := by
      dsimp only [prev]; rw [advPrefix_apply, Fin.val_last]; exact ⟨rfl, rfl⟩
    have hnext_state : (advTuple hd μ L α₀ A x₀ (m + 1)).2 =
        advNextState hd μ L α₀ m prev xNext := by
      dsimp only [advTuple, advPrefix]; rw [Fin.snoc_last]
    by_cases hex : ∃ j : Fin (m + 1), xNext = (prev j).1
    · obtain ⟨j₀, hj₀_raw, hrep⟩ := advNextState_repeated hd μ L α₀ m prev xNext hex
      have hs := hnext_state.trans hrep
      simp only [hlast_cV.1, hlast_cV.2, Prod.ext_iff] at hs
      exact advTower_step_repeated hd hμ hμL hα₀ A x₀ hm hinv
        (by rwa [hxNext_eq, hprev_fst j₀] at hj₀_raw)
        (hs.1.trans (hprev_snd j₀).1) (hs.2.1.trans (hprev_snd j₀).2) hs.2.2.1 hs.2.2.2
    · push Not at hex
      obtain ⟨hdim_m, hsub_m, hcons_m, hpts_m⟩ := hinv
      have hfresh_fin : ∀ j ≤ m,
          firstOrderOracleOrbit A (advFSeq hd μ L α₀ A x₀)
              (advGSeq hd μ L α₀ A x₀) x₀ (m + 1) ≠
            firstOrderOracleOrbit A (advFSeq hd μ L α₀ A x₀)
              (advGSeq hd μ L α₀ A x₀) x₀ j := fun j hj heq ↦
        hex ⟨j, Nat.lt_succ_of_le hj⟩ (by rw [hxNext_eq, hprev_fst]; exact heq)
      have hr_m_pos := adversarialSphereRadius_pos hμ hμL hα₀ (gNorm := ‖initGrad hd‖)
        (by rw [norm_initGrad hd]; exact one_pos) m
      have hr_succ_sq := adversarialSphereRadius_succ_sq hμ hμL hα₀ (gNorm := ‖initGrad hd‖) m
      obtain ⟨⟨hv_mem, hv_norm⟩, hfresh_bounds⟩ :=
        fresh_step_geometry hμ hμL (c := advCenter hd μ L α₀ A x₀ m)
          (xNext := firstOrderOracleOrbit A (advFSeq hd μ L α₀ A x₀)
            (advGSeq hd μ L α₀ A x₀) x₀ (m + 1))
          (V := advDir hd μ L α₀ A x₀ m) (by omega) hr_m_pos hr_succ_sq
      have hs := hnext_state.trans (advNextState_fresh hd μ L α₀ m prev xNext hex)
      simp only [hlast_cV.1, hlast_cV.2, hxNext_eq, Prod.ext_iff] at hs
      have hg_B : advGSeq hd μ L α₀ A x₀ (m + 1) = _ := hs.1
      have hf_B : advFSeq hd μ L α₀ A x₀ (m + 1) = _ := hs.2.1
      have hc_B : advCenter hd μ L α₀ A x₀ (m + 1) = _ := hs.2.2.1
      have hV_B : advDir hd μ L α₀ A x₀ (m + 1) = _ := hs.2.2.2
      obtain ⟨hdim_step, hsub_step⟩ := sphere_step_finrank_and_subset
        (c := advCenter hd μ L α₀ A x₀ m) (μ := μ) (L := L) hv_mem hv_norm hr_m_pos.le hr_succ_sq
      have hdim_succ : Module.finrank ℝ (advDir hd μ L α₀ A x₀ (m + 1)) = d - (m + 1) - 1 := by
        rw [hV_B]; omega
      have hsub_one : advSphere hd μ L α₀ A x₀ (m + 1) ⊆ advSphere hd μ L α₀ A x₀ m := fun x hx ↦ by
        obtain ⟨hx_dir, hx_norm⟩ := mem_advSphere_iff.mp hx
        rw [hc_B, hV_B] at hx_dir; rw [hc_B] at hx_norm
        exact mem_advSphere_iff.mpr (hsub_step x hx_dir hx_norm)
      refine ⟨hdim_succ, fun k hk ↦ ?_, fun a b ha hb hab ↦ ?_, fun xStar hxStar ↦ ?_⟩
      · rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ hk) with rfl | hlt
        · exact hsub_one
        · exact hsub_m k hlt
      · rcases eq_or_lt_of_le ha with rfl | ha_lt <;> rcases eq_or_lt_of_le hb with rfl | hb_lt
        · exact ⟨rfl, rfl⟩
        · exact absurd hab (hfresh_fin b (by omega))
        · exact absurd hab.symm (hfresh_fin a (by omega))
        · exact hcons_m a b (by omega) (by omega) hab
      · obtain ⟨hx_dir, hx_norm⟩ := mem_advSphere_iff.mp hxStar
        rw [hc_B, hV_B] at hx_dir; rw [hc_B] at hx_norm
        obtain ⟨hdr_ge, heb_new, hrsi_new, hf_new⟩ := hfresh_bounds xStar hx_dir hx_norm
        obtain ⟨hpt_m, hdist_m⟩ := hpts_m xStar (hsub_one hxStar)
        refine ⟨fun j hj ↦ ?_, fun k hk1 hk_le ↦ ?_⟩
        · rcases eq_or_lt_of_le hj with rfl | hj_lt
          · rw [hg_B, hf_B]; exact ⟨heb_new, hrsi_new, hf_new⟩
          · exact hpt_m j (by omega)
        · rcases eq_or_lt_of_le hk_le with rfl | hk_lt
          · rw [Nat.add_sub_cancel]; exact hdr_ge
          · exact hdist_m k hk1 (by omega)

private lemma interp_from_consistent_prefix {d : ℕ} {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin d)) (fSeq : ℕ → ℝ)
    (gSeq : ℕ → EuclideanSpace ℝ (Fin d)) (xStar : EuclideanSpace ℝ (Fin d)) {i : ℕ}
    (hcons : ∀ a b : ℕ, a ≤ i → b ≤ i → xSeq a = xSeq b → fSeq a = fSeq b ∧ gSeq a = gSeq b)
    (hpt : advPointwiseCond μ L xSeq fSeq gSeq xStar i) :
    ∃ f ∈ lowerRSI μ ∩ upperEB L,
      globalMinSet f = {xStar} ∧ ∀ j ≤ i, f (xSeq j) = fSeq j ∧ gradient f (xSeq j) = gSeq j := by
  classical
  let pts : Finset (EuclideanSpace ℝ (Fin d)) := (Finset.range (i + 1)).image xSeq
  let ι := {p : EuclideanSpace ℝ (Fin d) // p ∈ pts}
  let idxOf : ι → ℕ := fun p ↦ (Finset.mem_image.mp p.2).choose
  have hidx_spec : ∀ p : ι, idxOf p ≤ i ∧ xSeq (idxOf p) = p.1 := fun p ↦ by
    obtain ⟨hmem, heq⟩ := (Finset.mem_image.mp p.2).choose_spec
    exact ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem), heq⟩
  obtain ⟨f, hf, hmin, hgrad, hval⟩ :=
    exists_mem_lowerRSI_inter_upperEB_with_globalMinSet (Set.singleton_nonempty xStar)
      isClosed_singleton (convex_singleton xStar) hμ hμL Subtype.val_injective
      (x := Subtype.val) (g := fun p : ι ↦ gSeq (idxOf p))
      (fun p ↦ by
        obtain ⟨hle, heq⟩ := hidx_spec p
        simpa only [hilbertProjection_singleton, ← heq] using (hpt (idxOf p) hle).1)
      (fun p ↦ by
        obtain ⟨hle, heq⟩ := hidx_spec p
        simpa only [hilbertProjection_singleton, ← heq] using (hpt (idxOf p) hle).2.1)
  refine ⟨f, hf, hmin, fun j hj ↦ ?_⟩
  let pj : ι := ⟨xSeq j, Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj),
    rfl⟩⟩
  obtain ⟨hk_le, hk_eq⟩ := hidx_spec pj
  have hfj : f (xSeq j) = fSeq j := by
    have hv := hval pj; rw [hilbertProjection_singleton] at hv
    exact hv.trans (hpt j hj).2.2.symm
  exact ⟨hfj, (hgrad pj).trans (hcons (idxOf pj) j hk_le hj hk_eq).2⟩

private lemma advSphere_subset_of_le {d : ℕ} (hd : 2 ≤ d) {μ L α₀ : ℝ} (hμ : 0 < μ) (hμL : μ < L)
    (hα₀ : α₀ ∈ Set.Icc (μ / L ^ 2) (max (μ / L ^ 2) (1 / (2 * μ))))
    (A : FirstOrderAlg (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d))
    {i j : ℕ} (hij : i ≤ j) (hj : j + 2 ≤ d) :
    advSphere hd μ L α₀ A x₀ j ⊆ advSphere hd μ L α₀ A x₀ i := by
  obtain ⟨_, hsub, _, _⟩ := advTower_invariants hd hμ hμL hα₀ A x₀ j hj
  have hstep : ∀ t : ℕ, i + t ≤ j →
      advSphere hd μ L α₀ A x₀ (i + t) ⊆ advSphere hd μ L α₀ A x₀ i := by
    intro t; induction t with
    | zero => intro _; exact Set.Subset.rfl
    | succ s ih => intro hs; exact (hsub (i + s) hs).trans (ih (by omega))
  simpa only [Nat.add_sub_cancel' hij] using hstep (j - i) (by omega)

/-- Adversarial nested-sphere oracle construction on `EuclideanSpace ℝ (Fin d)` (`2 ≤ d`) for any
first-order algorithm `A`, starting point `x₀`, `0 < μ < L`, and
`α₀ ∈ [μ / L ^ 2, max (μ / L ^ 2) (1 / (2 * μ))]`: there exist oracle sequences `(gSeq, fSeq)`
with `gSeq 0 ≠ 0` and nested subsets `S_{d-2} ⊆ ⋯ ⊆ S_0` such that each `S_i` (`i + 2 ≤ d`) is a
nonempty sphere of radius `adversarialSphereRadius μ L α₀ ‖gSeq 0‖ i` inside a
`(d - i - 1)`-dimensional affine subspace, and for every `xStar ∈ S_i` there exists an objective
`f ∈ lowerRSI μ ∩ upperEB L` uniquely minimized at `xStar` that interpolates `(x_j, f_j, g_j)` for
all `j ≤ i`. -/
theorem exists_adversarial_sphere_seq {d : ℕ} (hd : 2 ≤ d) {μ L α₀ : ℝ} (hμ : 0 < μ)
    (hμL : μ < L) (hα₀ : α₀ ∈ Set.Icc (μ / L ^ 2) (max (μ / L ^ 2) (1 / (2 * μ))))
    (A : FirstOrderAlg (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ (gSeq : ℕ → EuclideanSpace ℝ (Fin d)) (fSeq : ℕ → ℝ)
      (S : ℕ → Set (EuclideanSpace ℝ (Fin d))),
      gSeq 0 ≠ 0 ∧
        (∀ ⦃i j : ℕ⦄, i ≤ j → j + 2 ≤ d → S j ⊆ S i) ∧
        (∀ i : ℕ, i + 2 ≤ d →
          ∃ (H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
            (c : EuclideanSpace ℝ (Fin d)),
            c ∈ H ∧
              Module.finrank ℝ H.direction = d - i - 1 ∧
              S i = (H : Set (EuclideanSpace ℝ (Fin d))) ∩
                Metric.sphere c (adversarialSphereRadius μ L α₀ ‖gSeq 0‖ i) ∧
              (S i).Nonempty) ∧
        (∀ i : ℕ, i + 2 ≤ d → ∀ xStar ∈ S i,
          ∃ f ∈ lowerRSI μ ∩ upperEB L,
            globalMinSet f = {xStar} ∧
              ∀ j ≤ i,
                f (firstOrderOracleOrbit A fSeq gSeq x₀ j) = fSeq j ∧
                  gradient f (firstOrderOracleOrbit A fSeq gSeq x₀ j) = gSeq j) := by
  refine ⟨advGSeq hd μ L α₀ A x₀, advFSeq hd μ L α₀ A x₀, advSphere hd μ L α₀ A x₀,
    by rw [advGSeq_zero]; exact initGrad_ne_zero hd,
    fun i j hij hj ↦ advSphere_subset_of_le hd hμ hμL hα₀ A x₀ hij hj,
    fun i hi ↦ ?_, fun i hi xStar hxStar ↦ ?_⟩
  · obtain ⟨hdim, _, _, _⟩ := advTower_invariants hd hμ hμL hα₀ A x₀ i hi
    refine ⟨advAffine hd μ L α₀ A x₀ i, advCenter hd μ L α₀ A x₀ i,
      AffineSubspace.self_mem_mk' _ _, ?_, rfl, ?_⟩
    · rw [advAffine, AffineSubspace.direction_mk']; exact hdim
    · obtain ⟨hu_mem, hu_norm⟩ := canonicalUnitVec_mem_and_norm
        (V := advDir hd μ L α₀ A x₀ i) (by omega)
      have hr_nonneg := adversarialSphereRadius_nonneg hμ hμL α₀ (norm_nonneg (initGrad hd)) i
      exact ⟨_, mem_advSphere_iff.mpr (sphere_point_mem hr_nonneg hu_mem hu_norm)⟩
  · obtain ⟨_, _, hcons, hpts⟩ := advTower_invariants hd hμ hμL hα₀ A x₀ i hi
    exact interp_from_consistent_prefix hμ hμL.le _ _ _ xStar hcons (hpts xStar hxStar).1

/-- Simultaneous adversarial objective witnessing the lower-bound trajectory inequalities across
all steps `1 ≤ k ≤ d - 1` (`2 ≤ d`, `0 < μ < L`). -/
theorem exists_simultaneous_adversarial_objective {d : ℕ} (hd : 2 ≤ d) {μ L α₀ : ℝ}
    (hμ : 0 < μ) (hμL : μ < L)
    (hα₀ : α₀ ∈ Set.Icc (μ / L ^ 2) (max (μ / L ^ 2) (1 / (2 * μ))))
    (A : FirstOrderAlg (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ (xStar : EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ),
      f ∈ lowerRSI μ ∩ upperEB L ∧
        xStar ≠ x₀ ∧ gradient f x₀ ≠ 0 ∧ globalMinSet f = {xStar} ∧
        ‖x₀ - xStar‖ ^ 2 = α₀ * ‖gradient f x₀‖ ^ 2 / μ ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ d - 1 →
          (α₀ / μ - α₀ ^ 2) * ‖gradient f x₀‖ ^ 2 * (1 - μ ^ 2 / L ^ 2) ^ (k - 1) ≤
            ‖firstOrderOrbit A f x₀ k - xStar‖ ^ 2 := by
  let fSeq := advFSeq hd μ L α₀ A x₀
  let gSeq := advGSeq hd μ L α₀ A x₀
  let xSeq := firstOrderOracleOrbit A fSeq gSeq x₀
  let m : ℕ := d - 2
  have hm : m + 2 ≤ d := by omega
  obtain ⟨hdim_m, _, hcons_m, hpts_m⟩ := advTower_invariants hd hμ hμL hα₀ A x₀ m hm
  let u := canonicalUnitVec (advDir hd μ L α₀ A x₀ m)
  obtain ⟨hu_mem, hu_norm⟩ := canonicalUnitVec_mem_and_norm (V := advDir hd μ L α₀ A x₀ m)
    (by omega)
  let r_m := adversarialSphereRadius μ L α₀ ‖initGrad hd‖ m
  have hr_m_nonneg := adversarialSphereRadius_nonneg hμ hμL α₀ (norm_nonneg (initGrad hd)) m
  let c_m := advCenter hd μ L α₀ A x₀ m
  let pPos := c_m + r_m • u
  let pNeg := c_m - r_m • u
  have hpPos_mem : pPos ∈ advSphere hd μ L α₀ A x₀ m :=
    mem_advSphere_iff.mpr (sphere_point_mem hr_m_nonneg hu_mem hu_norm)
  have hpNeg_mem : pNeg ∈ advSphere hd μ L α₀ A x₀ m := by
    have hpt := sphere_point_mem (c := c_m) hr_m_nonneg
      ((advDir hd μ L α₀ A x₀ m).neg_mem hu_mem) (by rw [norm_neg, hu_norm])
    rw [smul_neg, ← sub_eq_add_neg] at hpt
    exact mem_advSphere_iff.mpr hpt
  have hantipodal : r_m ^ 2 ≤ ‖xSeq (d - 1) - pPos‖ ^ 2 ∨
      r_m ^ 2 ≤ ‖xSeq (d - 1) - pNeg‖ ^ 2 := by
    by_contra! hlt
    have h1 : xSeq (d - 1) - pPos = (xSeq (d - 1) - c_m) - r_m • u := by dsimp only [pPos]; abel
    have h2 : xSeq (d - 1) - pNeg = (xSeq (d - 1) - c_m) + r_m • u := by dsimp only [pNeg]; abel
    have hsum : ‖xSeq (d - 1) - pPos‖ ^ 2 + ‖xSeq (d - 1) - pNeg‖ ^ 2 =
        2 * ‖xSeq (d - 1) - c_m‖ ^ 2 + 2 * r_m ^ 2 := by
      rw [h1, h2, norm_sub_sq_real, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hr_m_nonneg,
        hu_norm, mul_one]; ring
    linarith [hlt.1, hlt.2, sq_nonneg ‖xSeq (d - 1) - c_m‖]
  have ⟨xStar, hxStar_mem, hxStar_last⟩ :
      ∃ xStar ∈ advSphere hd μ L α₀ A x₀ m, r_m ^ 2 ≤ ‖xSeq (d - 1) - xStar‖ ^ 2 :=
    hantipodal.elim (fun h ↦ ⟨pPos, hpPos_mem, h⟩) (fun h ↦ ⟨pNeg, hpNeg_mem, h⟩)
  obtain ⟨hpt_star, hdist_star⟩ := hpts_m xStar hxStar_mem
  obtain ⟨f, hf, hmin, hinterp⟩ :=
    interp_from_consistent_prefix hμ hμL.le xSeq fSeq gSeq xStar hcons_m hpt_star
  have horbit_eq : ∀ k ≤ d - 1, firstOrderOrbit A f x₀ k = xSeq k := fun k hk ↦
    firstOrderOrbit_eq_oracleOrbit_of_interp A f fSeq gSeq x₀ hinterp k (by omega)
  have hgrad0 : gradient f x₀ = initGrad hd := (hinterp 0 (Nat.zero_le m)).2
  have hxStar_0 := advSphere_subset_of_le hd hμ hμL hα₀ A x₀ (Nat.zero_le m) hm hxStar_mem
  obtain ⟨hdist0, _, _, _⟩ := (base_step_invariants hd hμ hμL hα₀ A x₀).2 xStar hxStar_0
  obtain ⟨hα_pos, _, _, _⟩ := alpha_pos_and_sub_sq_pos hμ hμL hα₀
  have hxStar_ne : xStar ≠ x₀ := fun heq ↦ by
    rw [heq, sub_self, norm_zero, norm_initGrad hd] at hdist0
    linarith [show (0 : ℝ) < α₀ * 1 ^ 2 / μ by positivity, show (0 : ℝ) ^ 2 = 0 by ring]
  refine ⟨xStar, f, hf, hxStar_ne, hgrad0 ▸ initGrad_ne_zero hd, hmin, by rwa [hgrad0],
    fun k hk1 hk_le ↦ ?_⟩
  rw [horbit_eq k hk_le, hgrad0, ← adversarialSphereRadius_sq hμ hμL hα₀ (k - 1)]
  rcases eq_or_lt_of_le hk_le with rfl | hk_lt
  · rwa [show d - 1 - 1 = m by omega]
  · exact hdist_star k hk1 (by omega)

end AdversarialTower

end Papers.arxiv_2203_00342
