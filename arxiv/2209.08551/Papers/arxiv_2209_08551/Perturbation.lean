module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyoti, Lalit Kumar Vashisht, Uttam Kumar
   Sinha, "Matrix-Valued Gabor Frames over LCA Groups for Operators", arXiv:2209.08551,
   https://arxiv.org/abs/2209.08551. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_08551.TorusBenchmark

/-!
# Perturbation of Matrix-Valued $(\Theta, \Theta^*)$-Gabor Frames

Formalization of Section 4 of `arXiv:2209.08551` under standard Lean axioms:
stability of matrix-valued $(\Theta, \Theta^*)$-Gabor frames on $L^2(G, \mathbb{C}^{n\times n})$
under small window perturbations (Theorem 4.1) and additive $(\Theta, \Theta^*)$-Gabor
perturbations (Theorem 4.3), together with explicit $2 \times 2$ matrix-valued Gabor frame
examples on the torus $\mathbb{T}$ (`Circle`) (Examples 4.2 and 4.4) and window-splitting
comparison (Remark 4.5).

## Main declarations

- Section 4 helpers: `tsum_norm_add_sq_le`, `tsum_norm_sub_sq_le`, `sqrt_tsum_norm_sub_sq_ge`.
- Theorem 4.1: `theorem_4_1_perturbation`, `theorem_4_1_perturbation_of_div`.
- Example 4.2: `pertExampleTheta`, `pertExampleThetaAdj`,
  `adjoint_pertExampleTheta`, `norm_pertExampleTheta`, `norm_le_norm_adjoint_pertExampleTheta`,
  `isMatrixThetaGaborFrame_pertExample_base`, `pertExampleTildeWindows`,
  `example_4_2_perturbation`.
- Theorem 4.3: `theorem_4_3_sum`.
- Example 4.4 & Remark 4.5: `sumExamplePsiWindows`,
  `isMatrixThetaGaborFrame_sumExamplePsi`, `example_4_4_sum`, `remark_4_5_window_splitting`.

## Source correspondence

Formalizes Section 4 of `arXiv:2209.08551`: Theorem 4.1,
Example 4.2, Theorem 4.3, Example 4.4,
and Remark 4.5.

## Formalization Notes

- In Theorem 4.1 (`\label{pert}`, condition `(ii)`), the paper writes
  `((1 - 2 * λ) * γ₀ - 2 * μ) / (2 * η) > ‖Θ‖ ^ 2 / m₀ ^ 2`, which implicitly assumes `0 < η`.
  The proof only requires `0 < (1 / 2 - λ) * γ₀ - μ - η * ‖Θ‖ ^ 2 / m₀ ^ 2` (which also covers
  `η = 0`); `theorem_4_1_perturbation` uses this condition and `theorem_4_1_perturbation_of_div`
  deduces it from the paper's division form when `0 < η`.
- In Examples 4.2 and 4.4, the intermediate display for `∑_{l,k,m} ‖⟨f, E_{8m} T_k Ψ_l⟩‖_F^2`
  writes `ϕ_l` in all four entry inner products, whereas `Ψ_l` has `(1/5) ϕ_l` in entry `(1,1)`
  and `(1/5) ϕ_{3-l}` in entry `(2,2)`, so entries `(1,1), (2,1)` pair with `ϕ_l` and entries
  `(1,2), (2,2)` pair with `ϕ_{3-l}`; summing over `l ∈ {1, 2}` yields the exact same total
  `(2 / 5) * ‖f‖ ^ 2`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix NNReal lp
open scoped Papers.arxiv_2209_08551.FrobeniusScope

namespace Papers.arxiv_2209_08551

/-! ### Helper $\ell^2$ Norm-Squared Inequalities -/

section Ell2Inequalities

/-- Parallelogram-type upper bound for `ℓ²` norm-squared of a sum: if `∑' p, ‖a p‖ ^ 2` and
`∑' p, ‖b p‖ ^ 2` converge, then `∑' p, ‖a p + b p‖ ^ 2` converges and is bounded by
`2 * (∑' p, ‖a p‖ ^ 2) + 2 * (∑' p, ‖b p‖ ^ 2)`. -/
theorem tsum_norm_add_sq_le {ι E : Type*} [NormedAddCommGroup E] {a b : ι → E}
    (ha : Summable (fun p ↦ ‖a p‖ ^ 2)) (hb : Summable (fun p ↦ ‖b p‖ ^ 2)) :
    Summable (fun p ↦ ‖a p + b p‖ ^ 2) ∧
      (∑' p, ‖a p + b p‖ ^ 2) ≤ 2 * (∑' p, ‖a p‖ ^ 2) + 2 * (∑' p, ‖b p‖ ^ 2) := by
  have hpt : ∀ p : ι, ‖a p + b p‖ ^ 2 ≤ 2 * ‖a p‖ ^ 2 + 2 * ‖b p‖ ^ 2 := fun p ↦ by
    have htri : ‖a p + b p‖ ≤ ‖a p‖ + ‖b p‖ := norm_add_le (a p) (b p)
    nlinarith [norm_nonneg (a p + b p), sq_nonneg (‖a p‖ - ‖b p‖)]
  have hmaj : Summable (fun p ↦ 2 * ‖a p‖ ^ 2 + 2 * ‖b p‖ ^ 2) :=
    (ha.mul_left 2).add (hb.mul_left 2)
  have hsum : Summable (fun p ↦ ‖a p + b p‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt hmaj
  refine ⟨hsum, (hsum.tsum_le_tsum hpt hmaj).trans_eq ?_⟩
  rw [(ha.mul_left 2).tsum_add (hb.mul_left 2), tsum_mul_left, tsum_mul_left]

/-- Parallelogram-type upper bound for `ℓ²` norm-squared of a difference. -/
theorem tsum_norm_sub_sq_le {ι E : Type*} [NormedAddCommGroup E] {a b : ι → E}
    (ha : Summable (fun p ↦ ‖a p‖ ^ 2)) (hb : Summable (fun p ↦ ‖b p‖ ^ 2)) :
    Summable (fun p ↦ ‖a p - b p‖ ^ 2) ∧
      (∑' p, ‖a p - b p‖ ^ 2) ≤ 2 * (∑' p, ‖a p‖ ^ 2) + 2 * (∑' p, ‖b p‖ ^ 2) := by
  have hb' : Summable (fun p ↦ ‖-b p‖ ^ 2) := by simpa only [norm_neg] using hb
  simpa only [sub_eq_add_neg, norm_neg] using tsum_norm_add_sq_le ha hb'

/-- Reverse Minkowski inequality in `ℓ²`:
`√(∑' p, ‖a p‖ ^ 2) - √(∑' p, ‖b p‖ ^ 2) ≤ √(∑' p, ‖a p + b p‖ ^ 2)`. -/
theorem sqrt_tsum_norm_sub_sq_ge {ι E : Type*} [NormedAddCommGroup E] {a b : ι → E}
    (ha : Summable (fun p ↦ ‖a p‖ ^ 2)) (hb : Summable (fun p ↦ ‖b p‖ ^ 2)) :
    Real.sqrt (∑' p, ‖a p‖ ^ 2) - Real.sqrt (∑' p, ‖b p‖ ^ 2) ≤
      Real.sqrt (∑' p, ‖a p + b p‖ ^ 2) := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hx_mem : Memℓp a 2 := memℓp_gen (by rw [h2]; simpa only [Real.rpow_two] using ha)
  have hy_mem : Memℓp b 2 := memℓp_gen (by rw [h2]; simpa only [Real.rpow_two] using hb)
  let x : lp (fun _ : ι ↦ E) 2 := ⟨a, hx_mem⟩
  let y : lp (fun _ : ι ↦ E) 2 := ⟨b, hy_mem⟩
  have hnorm : ∀ z : lp (fun _ : ι ↦ E) 2, Real.sqrt (∑' p, ‖z p‖ ^ 2) = ‖z‖ := fun z ↦ by
    have h := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) z
    rw [h2] at h; simp only [Real.rpow_two] at h
    rw [← h, Real.sqrt_sq (norm_nonneg z)]
  change Real.sqrt (∑' p, ‖x p‖ ^ 2) - Real.sqrt (∑' p, ‖y p‖ ^ 2) ≤
    Real.sqrt (∑' p, ‖(x + y) p‖ ^ 2)
  rw [hnorm x, hnorm y, hnorm (x + y)]
  have htri : ‖x‖ ≤ ‖x + y‖ + ‖y‖ := by
    simpa [add_assoc, add_neg_cancel, add_zero, norm_neg] using norm_add_le (x + y) (-y)
  linarith

end Ell2Inequalities

/-! ### Theorem 4.1: Stability of $(\Theta, \Theta^*)$-Gabor Frames under Small Perturbations -/

section PerturbationTheorems

private lemma matrixInner_atom_sub {G : Type*} [MeasurableSpace G] [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulRightInvariant] {n : ℕ} {ι₀ : Type*} (Λ : Subgroup G)
    (Λ' : Subgroup (PontryaginDual G)) (B : G ≃ₜ* G) (C : PontryaginDual G ≃ₜ* PontryaginDual G)
    (Φ Φ_tilde : ι₀ → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) (p : ι₀ × Λ × Λ')
    (f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) :
    matrixInner (matrixGaborAtom μ Λ Λ' B C (fun l ↦ Φ l - Φ_tilde l) p) f =
      matrixInner (matrixGaborAtom μ Λ Λ' B C Φ p) f -
        matrixInner (matrixGaborAtom μ Λ Λ' B C Φ_tilde p) f := by
  simp only [matrixGaborAtom_def, map_sub, matrixInner_sub_left]

private lemma matrixInner_atom_add {G : Type*} [MeasurableSpace G] [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulRightInvariant] {n : ℕ} {ι₀ : Type*} (Λ : Subgroup G)
    (Λ' : Subgroup (PontryaginDual G)) (B : G ≃ₜ* G) (C : PontryaginDual G ≃ₜ* PontryaginDual G)
    (Φ Ψ : ι₀ → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) (p : ι₀ × Λ × Λ')
    (f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) :
    matrixInner (matrixGaborAtom μ Λ Λ' B C (fun l ↦ Φ l + Ψ l) p) f =
      matrixInner (matrixGaborAtom μ Λ Λ' B C Φ p) f +
        matrixInner (matrixGaborAtom μ Λ Λ' B C Ψ p) f := by
  simp only [matrixGaborAtom_def, map_add, matrixInner_add_left]

private lemma norm_apply_le_div_norm_adjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (Θ : H →L[ℂ] H) {m₀ : ℝ}
    (hm₀_pos : 0 < m₀) (hm₀ : ∀ f : H, m₀ * ‖f‖ ≤ ‖Θ.adjoint f‖) (f : H) :
    ‖Θ f‖ ≤ (‖Θ‖ / m₀) * ‖Θ.adjoint f‖ := by
  have h1 : m₀ * ‖Θ f‖ ≤ ‖Θ‖ * ‖Θ.adjoint f‖ :=
    calc m₀ * ‖Θ f‖ ≤ m₀ * (‖Θ‖ * ‖f‖) :=
          mul_le_mul_of_nonneg_left (Θ.le_opNorm f) hm₀_pos.le
      _ = ‖Θ‖ * (m₀ * ‖f‖) := by ring
      _ ≤ ‖Θ‖ * ‖Θ.adjoint f‖ :=
          mul_le_mul_of_nonneg_left (hm₀ f) (norm_nonneg Θ)
  rw [div_mul_eq_mul_div, le_div_iff₀ hm₀_pos]; linarith

/-- **Theorem 4.1 (`\label{pert}` of `arXiv:2209.08551`)**: if `Φ` generates a matrix-valued
`(Θ, Θ^*)`-Gabor frame with bounds `γ₀, δ₀`, `Θ^*` is bounded below by `m₀ > 0`, and `Φ_tilde`
satisfies the quadratic perturbation bound with constants `λ, μ, η ≥ 0` satisfying
`0 < (1 / 2 - λ) * γ₀ - μ - η * ‖Θ‖ ^ 2 / m₀ ^ 2`, then `Φ_tilde` generates a matrix-valued
`(Θ, Θ^*)`-Gabor frame with bounds `(1 / 2 - λ) * γ₀ - μ - η * ‖Θ‖ ^ 2 / m₀ ^ 2` and
`2 * ((1 + λ + μ / γ₀) * δ₀ + η)`. -/
theorem theorem_4_1_perturbation {G : Type*} [MeasurableSpace G] [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulRightInvariant] {n : ℕ} {ι₀ : Type*} (Λ : Subgroup G)
    (Λ' : Subgroup (PontryaginDual G)) (B : G ≃ₜ* G) (C : PontryaginDual G ≃ₜ* PontryaginDual G)
    (Θ : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ)
    (Φ Φ_tilde : ι₀ → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) {γ₀ δ₀ m₀ lam mu eta : ℝ}
    (hΦ : IsMatrixThetaGaborFrame μ Λ Λ' B C Θ Φ γ₀ δ₀)
    (hm₀_pos : 0 < m₀)
    (hm₀ : ∀ f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ, m₀ * ‖f‖ ≤ ‖Θ.adjoint f‖)
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (heta : 0 ≤ eta)
    (hpos : 0 < (1 / 2 - lam) * γ₀ - mu - eta * ‖Θ‖ ^ 2 / m₀ ^ 2)
    (hpert : ∀ f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ,
      Summable (fun p ↦
        ‖matrixInner (matrixGaborAtom μ Λ Λ' B C (fun l ↦ Φ l - Φ_tilde l) p) f‖ ^ 2) ∧
      (∑' p, ‖matrixInner (matrixGaborAtom μ Λ Λ' B C (fun l ↦ Φ l - Φ_tilde l) p) f‖ ^ 2) ≤
        lam * (∑' p, ‖matrixInner (matrixGaborAtom μ Λ Λ' B C Φ p) f‖ ^ 2) +
          mu * ‖Θ.adjoint f‖ ^ 2 + eta * ‖Θ f‖ ^ 2) :
    IsMatrixThetaGaborFrame μ Λ Λ' B C Θ Φ_tilde
      ((1 / 2 - lam) * γ₀ - mu - eta * ‖Θ‖ ^ 2 / m₀ ^ 2)
      (2 * ((1 + lam + mu / γ₀) * δ₀ + eta)) := by
  have hγ₀ : 0 < γ₀ := hΦ.1
  have hδ₀ : 0 < δ₀ := hΦ.2.1
  have hupper_pos : 0 < 2 * ((1 + lam + mu / γ₀) * δ₀ + eta) := by
    have h1 : 0 < 1 + lam + mu / γ₀ := by positivity
    positivity
  refine ⟨hpos, hupper_pos, fun f ↦ ?_⟩
  obtain ⟨hΦ_sum, hΦ_lo, hΦ_hi⟩ := hΦ.2.2 f
  obtain ⟨hdiff_sum, hdiff_le⟩ := hpert f
  set S_orig : ℝ := ∑' p, ‖matrixInner (matrixGaborAtom μ Λ Λ' B C Φ p) f‖ ^ 2
  set S_tilde : ℝ := ∑' p, ‖matrixInner (matrixGaborAtom μ Λ Λ' B C Φ_tilde p) f‖ ^ 2
  set S_diff : ℝ :=
    ∑' p, ‖matrixInner (matrixGaborAtom μ Λ Λ' B C (fun l ↦ Φ l - Φ_tilde l) p) f‖ ^ 2
  have hdecomp : ∀ p,
      matrixInner (matrixGaborAtom μ Λ Λ' B C Φ_tilde p) f =
        matrixInner (matrixGaborAtom μ Λ Λ' B C Φ p) f -
          matrixInner (matrixGaborAtom μ Λ Λ' B C (fun l ↦ Φ l - Φ_tilde l) p) f := fun p ↦ by
    rw [matrixInner_atom_sub]; abel
  obtain ⟨htilde_sum, htilde_le⟩ := tsum_norm_sub_sq_le hΦ_sum hdiff_sum
  have htilde_sum' :
      Summable (fun p ↦ ‖matrixInner (matrixGaborAtom μ Λ Λ' B C Φ_tilde p) f‖ ^ 2) := by
    simpa only [← hdecomp] using htilde_sum
  have htilde_le' : S_tilde ≤ 2 * S_orig + 2 * S_diff := by
    simpa only [S_tilde, S_orig, S_diff, ← hdecomp] using htilde_le
  have h_adj_le : ‖Θ.adjoint f‖ ^ 2 ≤ S_orig / γ₀ :=
    (le_div_iff₀ hγ₀).mpr (by simpa only [mul_comm] using hΦ_lo)
  have h_upper : S_tilde ≤ 2 * ((1 + lam + mu / γ₀) * δ₀ + eta) * ‖Θ f‖ ^ 2 := by
    have h1 : S_tilde ≤ (2 * lam + 2) * S_orig + 2 * mu * ‖Θ.adjoint f‖ ^ 2 +
        2 * eta * ‖Θ f‖ ^ 2 := by linarith [htilde_le', hdiff_le]
    have h2 : 2 * mu * ‖Θ.adjoint f‖ ^ 2 ≤ 2 * mu * (S_orig / γ₀) := by gcongr
    have hcoeff : 0 ≤ 2 * lam + 2 + 2 * mu / γ₀ := by positivity
    have h3 : (2 * lam + 2 + 2 * mu / γ₀) * S_orig ≤
        (2 * lam + 2 + 2 * mu / γ₀) * (δ₀ * ‖Θ f‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hΦ_hi hcoeff
    linarith [show (2 * lam + 2) * S_orig + 2 * mu * (S_orig / γ₀) =
        (2 * lam + 2 + 2 * mu / γ₀) * S_orig by ring,
      show (2 * lam + 2 + 2 * mu / γ₀) * (δ₀ * ‖Θ f‖ ^ 2) + 2 * eta * ‖Θ f‖ ^ 2 =
        2 * ((1 + lam + mu / γ₀) * δ₀ + eta) * ‖Θ f‖ ^ 2 by ring]
  have horig_decomp : ∀ p,
      matrixInner (matrixGaborAtom μ Λ Λ' B C Φ p) f =
        matrixInner (matrixGaborAtom μ Λ Λ' B C (fun l ↦ Φ l - Φ_tilde l) p) f +
          matrixInner (matrixGaborAtom μ Λ Λ' B C Φ_tilde p) f := fun p ↦ by
    rw [matrixInner_atom_sub]; abel
  have horig_le : S_orig ≤ 2 * S_diff + 2 * S_tilde := by
    simpa only [S_orig, S_diff, S_tilde, ← horig_decomp] using
      (tsum_norm_add_sq_le hdiff_sum htilde_sum').2
  have h1m2l_pos : 0 < 1 - 2 * lam := by
    have hrem : 0 ≤ mu + eta * ‖Θ‖ ^ 2 / m₀ ^ 2 := by positivity
    have hhalf : 0 < 1 / 2 - lam := (mul_pos_iff_of_pos_right hγ₀).mp (by linarith)
    linarith
  have hΘf_le : ‖Θ f‖ ^ 2 ≤ (‖Θ‖ ^ 2 / m₀ ^ 2) * ‖Θ.adjoint f‖ ^ 2 := by
    calc ‖Θ f‖ ^ 2 ≤ ((‖Θ‖ / m₀) * ‖Θ.adjoint f‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le_div_norm_adjoint Θ hm₀_pos hm₀ f) 2
      _ = (‖Θ‖ ^ 2 / m₀ ^ 2) * ‖Θ.adjoint f‖ ^ 2 := by ring
  have h_lower :
      ((1 / 2 - lam) * γ₀ - mu - eta * ‖Θ‖ ^ 2 / m₀ ^ 2) * ‖Θ.adjoint f‖ ^ 2 ≤ S_tilde := by
    have ha : (1 - 2 * lam) * γ₀ * ‖Θ.adjoint f‖ ^ 2 ≤ (1 - 2 * lam) * S_orig := by
      have := mul_le_mul_of_nonneg_left hΦ_lo h1m2l_pos.le
      linarith [show (1 - 2 * lam) * (γ₀ * ‖Θ.adjoint f‖ ^ 2) =
        (1 - 2 * lam) * γ₀ * ‖Θ.adjoint f‖ ^ 2 by ring]
    have hb : (1 - 2 * lam) * S_orig ≤
        2 * mu * ‖Θ.adjoint f‖ ^ 2 + 2 * eta * ‖Θ f‖ ^ 2 + 2 * S_tilde := by
      linarith [horig_le, hdiff_le]
    have hc : 2 * eta * ‖Θ f‖ ^ 2 ≤ (2 * eta * ‖Θ‖ ^ 2 / m₀ ^ 2) * ‖Θ.adjoint f‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hΘf_le (by positivity : 0 ≤ 2 * eta)
      linarith [show 2 * eta * ((‖Θ‖ ^ 2 / m₀ ^ 2) * ‖Θ.adjoint f‖ ^ 2) =
        (2 * eta * ‖Θ‖ ^ 2 / m₀ ^ 2) * ‖Θ.adjoint f‖ ^ 2 by ring]
    linarith [show 2 * ((1 / 2 - lam) * γ₀ - mu - eta * ‖Θ‖ ^ 2 / m₀ ^ 2) * ‖Θ.adjoint f‖ ^ 2 =
      (1 - 2 * lam) * γ₀ * ‖Θ.adjoint f‖ ^ 2 - 2 * mu * ‖Θ.adjoint f‖ ^ 2 -
        (2 * eta * ‖Θ‖ ^ 2 / m₀ ^ 2) * ‖Θ.adjoint f‖ ^ 2 by ring]
  exact ⟨htilde_sum', h_lower, h_upper⟩

/-- Corollary of Theorem 4.1 stated with condition `(ii)` in the paper's exact division form
`‖Θ‖ ^ 2 / m₀ ^ 2 < ((1 - 2 * λ) * γ₀ - 2 * μ) / (2 * η)` for `0 < η`. -/
theorem theorem_4_1_perturbation_of_div {G : Type*} [MeasurableSpace G] [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulRightInvariant] {n : ℕ} {ι₀ : Type*} (Λ : Subgroup G)
    (Λ' : Subgroup (PontryaginDual G)) (B : G ≃ₜ* G) (C : PontryaginDual G ≃ₜ* PontryaginDual G)
    (Θ : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ)
    (Φ Φ_tilde : ι₀ → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) {γ₀ δ₀ m₀ lam mu eta : ℝ}
    (hΦ : IsMatrixThetaGaborFrame μ Λ Λ' B C Θ Φ γ₀ δ₀)
    (hm₀_pos : 0 < m₀)
    (hm₀ : ∀ f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ, m₀ * ‖f‖ ≤ ‖Θ.adjoint f‖)
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (heta : 0 < eta)
    (hdiv : ‖Θ‖ ^ 2 / m₀ ^ 2 < ((1 - 2 * lam) * γ₀ - 2 * mu) / (2 * eta))
    (hpert : ∀ f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ,
      Summable (fun p ↦
        ‖matrixInner (matrixGaborAtom μ Λ Λ' B C (fun l ↦ Φ l - Φ_tilde l) p) f‖ ^ 2) ∧
      (∑' p, ‖matrixInner (matrixGaborAtom μ Λ Λ' B C (fun l ↦ Φ l - Φ_tilde l) p) f‖ ^ 2) ≤
        lam * (∑' p, ‖matrixInner (matrixGaborAtom μ Λ Λ' B C Φ p) f‖ ^ 2) +
          mu * ‖Θ.adjoint f‖ ^ 2 + eta * ‖Θ f‖ ^ 2) :
    IsMatrixThetaGaborFrame μ Λ Λ' B C Θ Φ_tilde
      ((1 / 2 - lam) * γ₀ - mu - eta * ‖Θ‖ ^ 2 / m₀ ^ 2)
      (2 * ((1 + lam + mu / γ₀) * δ₀ + eta)) := by
  have hmul : (‖Θ‖ ^ 2 / m₀ ^ 2) * (2 * eta) < (1 - 2 * lam) * γ₀ - 2 * mu :=
    (lt_div_iff₀ (by positivity)).mp hdiv
  have hpos : 0 < (1 / 2 - lam) * γ₀ - mu - eta * ‖Θ‖ ^ 2 / m₀ ^ 2 := by
    linarith [show 2 * ((1 / 2 - lam) * γ₀ - mu - eta * ‖Θ‖ ^ 2 / m₀ ^ 2) =
      ((1 - 2 * lam) * γ₀ - 2 * mu) - (‖Θ‖ ^ 2 / m₀ ^ 2) * (2 * eta) by ring]
  exact theorem_4_1_perturbation μ Λ Λ' B C Θ Φ Φ_tilde hΦ hm₀_pos hm₀ hlam hmu heta.le
    hpos hpert

end PerturbationTheorems

/-! ### Example 4.2: Torus Perturbation Application -/

section Example42

private lemma norm_sq_swapDiag (a b : ℂ)
    (f : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 (TauCeti.haarProb Circle)) :
    ‖ofEntryLp !![a • entryLp f 1 1, entryLp f 1 0;
        entryLp f 0 1, b • entryLp f 0 0]‖ ^ 2 =
      ‖a‖ ^ 2 * ‖entryLp f 1 1‖ ^ 2 + ‖entryLp f 1 0‖ ^ 2 +
        ‖entryLp f 0 1‖ ^ 2 + ‖b‖ ^ 2 * ‖entryLp f 0 0‖ ^ 2 := by
  rw [norm_sq_eq_sum_norm_sq_entryLp]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    entryLp_ofEntryLp, Matrix.of_apply, norm_smul, mul_pow]
  ring

private lemma norm_swapDiag_le_two {a b : ℂ} (ha : ‖a‖ ^ 2 ≤ 4) (hb : ‖b‖ ^ 2 ≤ 4)
    (f : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 (TauCeti.haarProb Circle)) :
    ‖ofEntryLp !![a • entryLp f 1 1, entryLp f 1 0;
        entryLp f 0 1, b • entryLp f 0 0]‖ ≤ 2 * ‖f‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_sq_swapDiag, mul_pow, norm_sq_eq_sum_norm_sq_entryLp f]
  simp only [Fin.sum_univ_two]; norm_num
  nlinarith [sq_nonneg ‖entryLp f 0 0‖, sq_nonneg ‖entryLp f 0 1‖,
    sq_nonneg ‖entryLp f 1 0‖, sq_nonneg ‖entryLp f 1 1‖]

/-- The bounded linear operator `Θ` on `L²(Circle, ℂ^{2×2})` in Example 4.2, mapping
`[[f₁₁, f₁₂], [f₂₁, f₂₂]] ↦ [[2 f₂₂, f₂₁], [f₁₂, f₁₁]]`. -/
def pertExampleTheta :
    Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 (TauCeti.haarProb Circle) →L[ℂ]
      Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 (TauCeti.haarProb Circle) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ofEntryLp !![(2 : ℂ) • entryLp f 1 1, entryLp f 1 0;
          entryLp f 0 1, entryLp f 0 0]
      map_add' := fun f g ↦ by
        rw [← ofEntryLp_add]; congr 1; ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply, Matrix.add_apply, smul_add]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← ofEntryLp_smul]; congr 1; ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.of_apply, Matrix.smul_apply, smul_comm c (2 : ℂ)] }
    2 (fun f ↦ by
      simpa using norm_swapDiag_le_two (a := 2) (b := 1) (by norm_num) (by norm_num) f)

@[simp]
theorem pertExampleTheta_apply (f : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 (TauCeti.haarProb Circle)) :
    pertExampleTheta f = ofEntryLp !![(2 : ℂ) • entryLp f 1 1, entryLp f 1 0;
      entryLp f 0 1, entryLp f 0 0] := rfl

/-- The explicit adjoint `Θ^*` of `pertExampleTheta`, mapping
`[[g₁₁, g₁₂], [g₂₁, g₂₂]] ↦ [[g₂₂, g₂₁], [g₁₂, 2 g₁₁]]`. -/
def pertExampleThetaAdj :
    Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 (TauCeti.haarProb Circle) →L[ℂ]
      Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 (TauCeti.haarProb Circle) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ofEntryLp !![entryLp g 1 1, entryLp g 1 0;
          entryLp g 0 1, (2 : ℂ) • entryLp g 0 0]
      map_add' := fun f g ↦ by
        rw [← ofEntryLp_add]; congr 1; ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply, Matrix.add_apply, smul_add]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← ofEntryLp_smul]; congr 1; ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.of_apply, Matrix.smul_apply, smul_comm c (2 : ℂ)] }
    2 (fun g ↦ by
      simpa using norm_swapDiag_le_two (a := 1) (b := 2) (by norm_num) (by norm_num) g)

@[simp]
theorem pertExampleThetaAdj_apply (g : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 (TauCeti.haarProb Circle)) :
    pertExampleThetaAdj g = ofEntryLp !![entryLp g 1 1, entryLp g 1 0;
      entryLp g 0 1, (2 : ℂ) • entryLp g 0 0] := rfl

/-- Adjoint formula for `pertExampleTheta` in Example 4.2. -/
@[simp]
theorem adjoint_pertExampleTheta : pertExampleTheta.adjoint = pertExampleThetaAdj := by
  refine ((ContinuousLinearMap.eq_adjoint_iff pertExampleThetaAdj pertExampleTheta).2 fun f g ↦
    ?_).symm
  rw [inner_eq_sum_inner_entryLp, inner_eq_sum_inner_entryLp,
    pertExampleThetaAdj_apply, pertExampleTheta_apply]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    entryLp_ofEntryLp, Matrix.of_apply, inner_smul_left, inner_smul_right, map_ofNat]
  ring

theorem norm_sq_pertExampleTheta (f : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 (TauCeti.haarProb Circle)) :
    ‖pertExampleTheta f‖ ^ 2 =
      4 * ‖entryLp f 1 1‖ ^ 2 + ‖entryLp f 1 0‖ ^ 2 +
        ‖entryLp f 0 1‖ ^ 2 + ‖entryLp f 0 0‖ ^ 2 := by
  rw [pertExampleTheta_apply]
  have h := norm_sq_swapDiag (2 : ℂ) (1 : ℂ) f
  simp only [one_smul, Complex.norm_ofNat, norm_one] at h
  linarith

theorem norm_sq_adjoint_pertExampleTheta
    (f : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 (TauCeti.haarProb Circle)) :
    ‖pertExampleTheta.adjoint f‖ ^ 2 =
      ‖entryLp f 1 1‖ ^ 2 + ‖entryLp f 1 0‖ ^ 2 +
        ‖entryLp f 0 1‖ ^ 2 + 4 * ‖entryLp f 0 0‖ ^ 2 := by
  rw [adjoint_pertExampleTheta, pertExampleThetaAdj_apply]
  have h := norm_sq_swapDiag (1 : ℂ) (2 : ℂ) f
  simp only [one_smul, Complex.norm_ofNat, norm_one] at h
  linarith

private lemma torusWindow1_ne_zero : torusWindow1 ≠ 0 := by
  intro h0
  have hf := (InnerProductSpace.isHilbertFrame_iff.mp
    (InnerProductSpace.isTightFrame_iff.mp isTightFrame_torusWindow1)).2.2
    (PontryaginDual.toLp (1 : PontryaginDual Circle))
  have hzero : ∀ p : torusLattice8 × torusDualLattice8,
      ‖⟪lcaModulate (TauCeti.haarProb Circle) p.2.1
          (lcaTranslate (TauCeti.haarProb Circle) p.1.1 torusWindow1),
        PontryaginDual.toLp (1 : PontryaginDual Circle)⟫_ℂ‖ ^ 2 = 0 := fun p ↦ by simp [h0]
  have hnorm1 : ‖PontryaginDual.toLp (1 : PontryaginDual Circle)‖ = 1 := by
    rw [← PontryaginDual.coe_hilbertBasis]
    exact (PontryaginDual.hilbertBasis (G := Circle)).orthonormal.1 1
  simp only [hzero, tsum_zero, hnorm1] at hf
  linarith [hf.2.1]

/-- Operator norm `‖pertExampleTheta‖ = 2` in Example 4.2. -/
theorem norm_pertExampleTheta : ‖pertExampleTheta‖ = 2 := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ (by norm_num) _) ?_
  let f₀ : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 (TauCeti.haarProb Circle) :=
    ofEntryLp !![0, 0; 0, torusWindow1]
  have hf₀_norm : ‖f₀‖ = ‖torusWindow1‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_eq_sum_norm_sq_entryLp]
    simp only [f₀, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      entryLp_ofEntryLp, Matrix.of_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add]
  have hΘf₀_norm : ‖pertExampleTheta f₀‖ = 2 * ‖torusWindow1‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [norm_sq_pertExampleTheta]
    simp only [f₀, Matrix.cons_val_zero, Matrix.cons_val_one, entryLp_ofEntryLp,
      Matrix.of_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero]
    ring
  have hle := pertExampleTheta.le_opNorm f₀
  rw [hΘf₀_norm, hf₀_norm] at hle
  exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr torusWindow1_ne_zero)

/-- Lower and upper bounds `‖f‖ ≤ ‖Θ^* f‖ ≤ 2 * ‖f‖` for `pertExampleTheta.adjoint`. -/
theorem norm_le_norm_adjoint_pertExampleTheta
    (f : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 (TauCeti.haarProb Circle)) :
    ‖f‖ ≤ ‖pertExampleTheta.adjoint f‖ ∧ ‖pertExampleTheta.adjoint f‖ ≤ 2 * ‖f‖ := by
  refine ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_,
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_⟩
  · rw [norm_sq_adjoint_pertExampleTheta, norm_sq_eq_sum_norm_sq_entryLp f]
    simp only [Fin.sum_univ_two]; linarith [sq_nonneg ‖entryLp f 0 0‖]
  · rw [norm_sq_adjoint_pertExampleTheta, mul_pow, norm_sq_eq_sum_norm_sq_entryLp f]
    simp only [Fin.sum_univ_two]; norm_num
    linarith [sq_nonneg ‖entryLp f 0 1‖, sq_nonneg ‖entryLp f 1 0‖, sq_nonneg ‖entryLp f 1 1‖]

theorem norm_le_norm_pertExampleTheta
    (f : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 (TauCeti.haarProb Circle)) :
    ‖f‖ ≤ ‖pertExampleTheta f‖ ∧ ‖pertExampleTheta f‖ ≤ 2 * ‖f‖ := by
  refine ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_,
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_⟩
  · rw [norm_sq_pertExampleTheta, norm_sq_eq_sum_norm_sq_entryLp f]
    simp only [Fin.sum_univ_two]; linarith [sq_nonneg ‖entryLp f 1 1‖]
  · rw [norm_sq_pertExampleTheta, mul_pow, norm_sq_eq_sum_norm_sq_entryLp f]
    simp only [Fin.sum_univ_two]; norm_num
    linarith [sq_nonneg ‖entryLp f 0 0‖, sq_nonneg ‖entryLp f 0 1‖, sq_nonneg ‖entryLp f 1 0‖]

private lemma pertExample_thetaFrame_of_tight
    {W : Fin 2 → Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 (TauCeti.haarProb Circle)} {c : ℝ}
    (hc : 0 < c)
    (hW : ∀ f : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 (TauCeti.haarProb Circle),
      Summable (fun p ↦ ‖matrixInner (matrixGaborAtom (TauCeti.haarProb Circle) torusLattice8
        torusDualLattice8 (ContinuousMulEquiv.refl Circle)
        (ContinuousMulEquiv.refl (PontryaginDual Circle)) W p) f‖ ^ 2) ∧
      (∑' p, ‖matrixInner (matrixGaborAtom (TauCeti.haarProb Circle) torusLattice8
        torusDualLattice8 (ContinuousMulEquiv.refl Circle)
        (ContinuousMulEquiv.refl (PontryaginDual Circle)) W p) f‖ ^ 2) = c * ‖f‖ ^ 2) :
    IsMatrixThetaGaborFrame (TauCeti.haarProb Circle) torusLattice8 torusDualLattice8
      (ContinuousMulEquiv.refl Circle) (ContinuousMulEquiv.refl (PontryaginDual Circle))
      pertExampleTheta W (c / 4) c := by
  rw [isMatrixThetaGaborFrame_iff, isMatrixThetaFrame_iff]
  refine ⟨by positivity, hc, fun f ↦ ?_⟩
  obtain ⟨hsum, heq⟩ := hW f
  have hadj_sq : ‖pertExampleTheta.adjoint f‖ ^ 2 ≤ 4 * ‖f‖ ^ 2 := by
    have := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
      (norm_le_norm_adjoint_pertExampleTheta f).2
    linarith [show (2 * ‖f‖) ^ 2 = 4 * ‖f‖ ^ 2 by ring]
  have hθ_sq : ‖f‖ ^ 2 ≤ ‖pertExampleTheta f‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_le_norm_pertExampleTheta f).1
  refine ⟨hsum, ?_, ?_⟩ <;> nlinarith

/-- The `10`-tight matrix-valued torus Gabor system `torusAntidiagWindows` is a matrix-valued
`(Θ, Θ^*)`-Gabor frame for `pertExampleTheta` with frame bounds `γ₀ = 5 / 2` and `δ₀ = 10`. -/
theorem isMatrixThetaGaborFrame_pertExample_base :
    IsMatrixThetaGaborFrame (TauCeti.haarProb Circle) torusLattice8 torusDualLattice8
      (ContinuousMulEquiv.refl Circle) (ContinuousMulEquiv.refl (PontryaginDual Circle))
      pertExampleTheta torusAntidiagWindows (5 / 2) 10 := by
  have ht := isMatrixTightGaborFrame_torusAntidiag
  rw [isMatrixTightFrame_iff, isMatrixFrame_iff] at ht
  simpa only [show (10 : ℝ) / 4 = 5 / 2 by norm_num] using
    pertExample_thetaFrame_of_tight (W := torusAntidiagWindows) (c := 10) (by norm_num) fun f ↦
      ⟨(ht.2.2 f).1, le_antisymm (ht.2.2 f).2.2 (ht.2.2 f).2.1⟩

/-- Perturbed `2 × 2` matrix windows `Φ̃₁ = [[(1/5) ϕ₁, ϕ₁], [ϕ₂, (1/5) ϕ₂]]` and
`Φ̃₂ = [[(1/5) ϕ₂, ϕ₂], [ϕ₁, (1/5) ϕ₁]]` in Example 4.2. -/
def pertExampleTildeWindows :
    Fin 2 → Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 (TauCeti.haarProb Circle) :=
  ![ofEntryLp !![(1 / 5 : ℂ) • torusWindow1, torusWindow1;
      torusWindow2, (1 / 5 : ℂ) • torusWindow2],
    ofEntryLp !![(1 / 5 : ℂ) • torusWindow2, torusWindow2;
      torusWindow1, (1 / 5 : ℂ) • torusWindow1]]

/-- Diagonal perturbation windows `Ψ₁ = [[(1/5) ϕ₁, 0], [0, (1/5) ϕ₂]]` and
`Ψ₂ = [[(1/5) ϕ₂, 0], [0, (1/5) ϕ₁]]` from Example 4.4 and Remark 4.5. -/
def sumExamplePsiWindows :
    Fin 2 → Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 (TauCeti.haarProb Circle) :=
  ![ofEntryLp !![(1 / 5 : ℂ) • torusWindow1, 0; 0, (1 / 5 : ℂ) • torusWindow2],
    ofEntryLp !![(1 / 5 : ℂ) • torusWindow2, 0; 0, (1 / 5 : ℂ) • torusWindow1]]

private lemma sumExamplePsi_atom_norm_sq
    (f : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 (TauCeti.haarProb Circle))
    (p : Fin 2 × torusLattice8 × torusDualLattice8) :
    ‖matrixInner (matrixGaborAtom (TauCeti.haarProb Circle) torusLattice8 torusDualLattice8
        (ContinuousMulEquiv.refl Circle) (ContinuousMulEquiv.refl (PontryaginDual Circle))
        sumExamplePsiWindows p) f‖ ^ 2 =
      (1 / 25 : ℝ) *
        (‖⟪lcaModulate (TauCeti.haarProb Circle) p.2.2.1
            (lcaTranslate (TauCeti.haarProb Circle) p.2.1.1 (torusWindowPair p.1)),
          entryLp f 0 0⟫_ℂ‖ ^ 2 +
        ‖⟪lcaModulate (TauCeti.haarProb Circle) p.2.2.1
            (lcaTranslate (TauCeti.haarProb Circle) p.2.1.1 (torusWindowPair p.1)),
          entryLp f 1 0⟫_ℂ‖ ^ 2 +
        ‖⟪lcaModulate (TauCeti.haarProb Circle) p.2.2.1
            (lcaTranslate (TauCeti.haarProb Circle) p.2.1.1 (torusWindowPair (1 - p.1))),
          entryLp f 0 1⟫_ℂ‖ ^ 2 +
        ‖⟪lcaModulate (TauCeti.haarProb Circle) p.2.2.1
            (lcaTranslate (TauCeti.haarProb Circle) p.2.1.1 (torusWindowPair (1 - p.1))),
          entryLp f 1 1⟫_ℂ‖ ^ 2) := by
  rcases p with ⟨l, k, m⟩
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, matrixGaborAtom_apply, sumExamplePsiWindows,
    ContinuousMulEquiv.refl_apply, matrixInner_apply, entryLp_lcaModulate,
    entryLp_lcaTranslate, Complex.normSq_eq_norm_sq]
  have hc : ‖(1 / 5 : ℂ)‖ ^ 2 = (1 / 25 : ℝ) := by
    simp only [one_div, norm_inv, RCLike.norm_ofNat]; norm_num
  fin_cases l <;>
    simp only [Fin.zero_eta, Fin.mk_one, sub_self, sub_zero, torusWindowPair_zero,
      torusWindowPair_one, Matrix.cons_val_zero, Matrix.cons_val_one, entryLp_ofEntryLp,
      Matrix.of_apply, map_zero, map_smul, inner_zero_right, inner_smul_right,
      norm_mul, mul_pow, hc, zero_add, add_zero, norm_inner_symm] <;> ring

private lemma sum_sumExamplePsi_inner_sq
    (f : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 (TauCeti.haarProb Circle)) :
    Summable (fun p : Fin 2 × torusLattice8 × torusDualLattice8 ↦
      ‖matrixInner (matrixGaborAtom (TauCeti.haarProb Circle) torusLattice8 torusDualLattice8
        (ContinuousMulEquiv.refl Circle) (ContinuousMulEquiv.refl (PontryaginDual Circle))
        sumExamplePsiWindows p) f‖ ^ 2) ∧
    (∑' p : Fin 2 × torusLattice8 × torusDualLattice8,
      ‖matrixInner (matrixGaborAtom (TauCeti.haarProb Circle) torusLattice8 torusDualLattice8
        (ContinuousMulEquiv.refl Circle) (ContinuousMulEquiv.refl (PontryaginDual Circle))
        sumExamplePsiWindows p) f‖ ^ 2) =
      (2 / 5 : ℝ) * ‖f‖ ^ 2 := by
  have h00 := sum_torusWindow12_inner_sq (entryLp f 0 0)
  have h10 := sum_torusWindow12_inner_sq (entryLp f 1 0)
  have h01 := sum_torusWindow12_inner_sq (entryLp f 0 1)
  have h11 := sum_torusWindow12_inner_sq (entryLp f 1 1)
  simp_rw [sumExamplePsi_atom_norm_sq f]
  let e : (Fin 2 × torusLattice8 × torusDualLattice8) ≃
      (Fin 2 × torusLattice8 × torusDualLattice8) :=
    Equiv.prodCongr ⟨fun i ↦ 1 - i, fun i ↦ 1 - i, fun i ↦ by fin_cases i <;> rfl,
      fun i ↦ by fin_cases i <;> rfl⟩ (Equiv.refl _)
  have hswap01 : Summable (fun p : Fin 2 × torusLattice8 × torusDualLattice8 ↦
      ‖⟪lcaModulate (TauCeti.haarProb Circle) p.2.2.1
          (lcaTranslate (TauCeti.haarProb Circle) p.2.1.1 (torusWindowPair (1 - p.1))),
        entryLp f 0 1⟫_ℂ‖ ^ 2) := e.summable_iff.mpr h01.1
  have hswap11 : Summable (fun p : Fin 2 × torusLattice8 × torusDualLattice8 ↦
      ‖⟪lcaModulate (TauCeti.haarProb Circle) p.2.2.1
          (lcaTranslate (TauCeti.haarProb Circle) p.2.1.1 (torusWindowPair (1 - p.1))),
        entryLp f 1 1⟫_ℂ‖ ^ 2) := e.summable_iff.mpr h11.1
  have htsum_swap01 : (∑' p : Fin 2 × torusLattice8 × torusDualLattice8,
      ‖⟪lcaModulate (TauCeti.haarProb Circle) p.2.2.1
          (lcaTranslate (TauCeti.haarProb Circle) p.2.1.1 (torusWindowPair (1 - p.1))),
        entryLp f 0 1⟫_ℂ‖ ^ 2) = 10 * ‖entryLp f 0 1‖ ^ 2 :=
    (e.tsum_eq (fun p ↦ ‖⟪lcaModulate (TauCeti.haarProb Circle) p.2.2.1
      (lcaTranslate (TauCeti.haarProb Circle) p.2.1.1 (torusWindowPair p.1)),
      entryLp f 0 1⟫_ℂ‖ ^ 2)).trans h01.2
  have htsum_swap11 : (∑' p : Fin 2 × torusLattice8 × torusDualLattice8,
      ‖⟪lcaModulate (TauCeti.haarProb Circle) p.2.2.1
          (lcaTranslate (TauCeti.haarProb Circle) p.2.1.1 (torusWindowPair (1 - p.1))),
        entryLp f 1 1⟫_ℂ‖ ^ 2) = 10 * ‖entryLp f 1 1‖ ^ 2 :=
    (e.tsum_eq (fun p ↦ ‖⟪lcaModulate (TauCeti.haarProb Circle) p.2.2.1
      (lcaTranslate (TauCeti.haarProb Circle) p.2.1.1 (torusWindowPair p.1)),
      entryLp f 1 1⟫_ℂ‖ ^ 2)).trans h11.2
  refine ⟨(((h00.1.add h10.1).add hswap01).add hswap11).mul_left (1 / 25 : ℝ), ?_⟩
  rw [tsum_mul_left, ((h00.1.add h10.1).add hswap01).tsum_add hswap11,
    (h00.1.add h10.1).tsum_add hswap01, h00.1.tsum_add h10.1,
    h00.2, h10.2, htsum_swap01, htsum_swap11, norm_sq_eq_sum_norm_sq_entryLp f]
  simp only [Fin.sum_univ_two]; ring

/-- **Remark 4.5 (`arXiv:2209.08551`)**: the additive perturbation windows in Example 4.4 split
the perturbed windows of Example 4.2 as `Φ_l + Ψ_l = Φ̃_l` for `l ∈ {1, 2}`. -/
theorem remark_4_5_window_splitting (l : Fin 2) :
    torusAntidiagWindows l + sumExamplePsiWindows l = pertExampleTildeWindows l := by
  fin_cases l
  · change ofEntryLp !![0, torusWindow1; torusWindow2, 0] +
        ofEntryLp !![(1 / 5 : ℂ) • torusWindow1, 0; 0, (1 / 5 : ℂ) • torusWindow2] =
      ofEntryLp !![(1 / 5 : ℂ) • torusWindow1, torusWindow1;
        torusWindow2, (1 / 5 : ℂ) • torusWindow2]
    rw [← ofEntryLp_add]; congr 1; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply]
  · change ofEntryLp !![0, torusWindow2; torusWindow1, 0] +
        ofEntryLp !![(1 / 5 : ℂ) • torusWindow2, 0; 0, (1 / 5 : ℂ) • torusWindow1] =
      ofEntryLp !![(1 / 5 : ℂ) • torusWindow2, torusWindow2;
        torusWindow1, (1 / 5 : ℂ) • torusWindow1]
    rw [← ofEntryLp_add]; congr 1; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply]

private lemma torusAntidiag_sub_pertExampleTilde :
    (fun l : Fin 2 ↦ torusAntidiagWindows l - pertExampleTildeWindows l) =
      fun l ↦ -sumExamplePsiWindows l := by
  funext l
  rw [← remark_4_5_window_splitting l]; abel

/-- **Example 4.2 (`\label{pertexa}` of `arXiv:2209.08551`)**: applying Theorem 4.1 with
`λ = 0`, `μ = 1 / 5`, `η = 1 / 5`, `m₀ = 1`, `γ₀ = 5 / 2`, `δ₀ = 10` shows that
`pertExampleTildeWindows` generates a matrix-valued `(pertExampleTheta, pertExampleTheta^*)`-Gabor
frame for `L²(Circle, ℂ^{2×2})` with lower bound `1 / 4` and upper bound
`2 * ((1 + 0 + (1 / 5) / (5 / 2)) * 10 + 1 / 5)`. -/
theorem example_4_2_perturbation :
    IsMatrixThetaGaborFrame (TauCeti.haarProb Circle) torusLattice8 torusDualLattice8
      (ContinuousMulEquiv.refl Circle) (ContinuousMulEquiv.refl (PontryaginDual Circle))
      pertExampleTheta pertExampleTildeWindows (1 / 4)
      (2 * ((1 + 0 + (1 / 5) / (5 / 2)) * 10 + 1 / 5)) := by
  have hpos : 0 < (1 / 2 - (0 : ℝ)) * (5 / 2) - 1 / 5 -
      (1 / 5) * ‖pertExampleTheta‖ ^ 2 / 1 ^ 2 := by
    rw [norm_pertExampleTheta]; norm_num
  have hpert : ∀ f : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 (TauCeti.haarProb Circle),
      Summable (fun p ↦ ‖matrixInner (matrixGaborAtom (TauCeti.haarProb Circle) torusLattice8
        torusDualLattice8 (ContinuousMulEquiv.refl Circle)
        (ContinuousMulEquiv.refl (PontryaginDual Circle))
        (fun l ↦ torusAntidiagWindows l - pertExampleTildeWindows l) p) f‖ ^ 2) ∧
      (∑' p, ‖matrixInner (matrixGaborAtom (TauCeti.haarProb Circle) torusLattice8
        torusDualLattice8 (ContinuousMulEquiv.refl Circle)
        (ContinuousMulEquiv.refl (PontryaginDual Circle))
        (fun l ↦ torusAntidiagWindows l - pertExampleTildeWindows l) p) f‖ ^ 2) ≤
        0 * (∑' p, ‖matrixInner (matrixGaborAtom (TauCeti.haarProb Circle) torusLattice8
          torusDualLattice8 (ContinuousMulEquiv.refl Circle)
          (ContinuousMulEquiv.refl (PontryaginDual Circle)) torusAntidiagWindows p) f‖ ^ 2) +
          (1 / 5) * ‖pertExampleTheta.adjoint f‖ ^ 2 + (1 / 5) * ‖pertExampleTheta f‖ ^ 2 := by
    intro f
    have hpsi := sum_sumExamplePsi_inner_sq f
    have heq : (fun p ↦ ‖matrixInner (matrixGaborAtom (TauCeti.haarProb Circle) torusLattice8
        torusDualLattice8 (ContinuousMulEquiv.refl Circle)
        (ContinuousMulEquiv.refl (PontryaginDual Circle))
        (fun l ↦ torusAntidiagWindows l - pertExampleTildeWindows l) p) f‖ ^ 2) =
        fun p ↦ ‖matrixInner (matrixGaborAtom (TauCeti.haarProb Circle) torusLattice8
          torusDualLattice8 (ContinuousMulEquiv.refl Circle)
          (ContinuousMulEquiv.refl (PontryaginDual Circle)) sumExamplePsiWindows p) f‖ ^ 2 := by
      funext p
      rw [torusAntidiag_sub_pertExampleTilde]
      simp only [matrixGaborAtom_def, map_neg, matrixInner_neg_left, norm_neg]
    rw [heq]
    refine ⟨hpsi.1, ?_⟩
    rw [hpsi.2, zero_mul, zero_add]
    have hadj : ‖f‖ ^ 2 ≤ ‖pertExampleTheta.adjoint f‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_le_norm_adjoint_pertExampleTheta f).1
    have hθ : ‖f‖ ^ 2 ≤ ‖pertExampleTheta f‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_le_norm_pertExampleTheta f).1
    linarith
  have hmain := theorem_4_1_perturbation (TauCeti.haarProb Circle) torusLattice8 torusDualLattice8
    (ContinuousMulEquiv.refl Circle) (ContinuousMulEquiv.refl (PontryaginDual Circle))
    pertExampleTheta torusAntidiagWindows pertExampleTildeWindows
    isMatrixThetaGaborFrame_pertExample_base (by norm_num)
    (fun f ↦ by simpa using (norm_le_norm_adjoint_pertExampleTheta f).1)
    le_rfl (by norm_num) (by norm_num) hpos hpert
  have hlo_eq : (1 / 2 - (0 : ℝ)) * (5 / 2) - 1 / 5 -
      (1 / 5) * ‖pertExampleTheta‖ ^ 2 / 1 ^ 2 = 1 / 4 := by
    rw [norm_pertExampleTheta]; norm_num
  simpa only [hlo_eq] using hmain

end Example42

/-! ### Theorem 4.3, Example 4.4, and Remark 4.5: Sums of $(\Theta, \Theta^*)$-Gabor Frames -/

section AdditivePerturbation

/-- **Theorem 4.3 (`\label{sum}` of `arXiv:2209.08551`)**: if `Φ` and `Ψ` generate matrix-valued
`(Θ, Θ^*)`-Gabor frames with bounds `(γ₁, δ₁)` and `(γ₂, δ₂)`, `Θ^*` is bounded below by
`m₀ > 0`, and `‖Θ‖ / m₀ < √(γ₁ / δ₂)`, then `fun l ↦ Φ l + Ψ l` generates a matrix-valued
`(Θ, Θ^*)`-Gabor frame with bounds `(√γ₁ - √δ₂ * ‖Θ‖ / m₀) ^ 2` and `2 * (δ₁ + δ₂)`. -/
theorem theorem_4_3_sum {G : Type*} [MeasurableSpace G] [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulRightInvariant] {n : ℕ} {ι₀ : Type*} (Λ : Subgroup G)
    (Λ' : Subgroup (PontryaginDual G)) (B : G ≃ₜ* G) (C : PontryaginDual G ≃ₜ* PontryaginDual G)
    (Θ : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ)
    (Φ Ψ : ι₀ → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) {γ₁ δ₁ γ₂ δ₂ m₀ : ℝ}
    (hΦ : IsMatrixThetaGaborFrame μ Λ Λ' B C Θ Φ γ₁ δ₁)
    (hΨ : IsMatrixThetaGaborFrame μ Λ Λ' B C Θ Ψ γ₂ δ₂)
    (hm₀_pos : 0 < m₀)
    (hm₀ : ∀ f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ, m₀ * ‖f‖ ≤ ‖Θ.adjoint f‖)
    (hcond : ‖Θ‖ / m₀ < Real.sqrt (γ₁ / δ₂)) :
    IsMatrixThetaGaborFrame μ Λ Λ' B C Θ (fun l ↦ Φ l + Ψ l)
      ((Real.sqrt γ₁ - Real.sqrt δ₂ * ‖Θ‖ / m₀) ^ 2) (2 * (δ₁ + δ₂)) := by
  have hγ₁ : 0 < γ₁ := hΦ.1
  have hδ₁ : 0 < δ₁ := hΦ.2.1
  have hδ₂ : 0 < δ₂ := hΨ.2.1
  have hdiff_pos : 0 < Real.sqrt γ₁ - Real.sqrt δ₂ * ‖Θ‖ / m₀ := by
    rw [Real.sqrt_div hγ₁.le] at hcond
    have hmul := (lt_div_iff₀ (Real.sqrt_pos.mpr hδ₂)).mp hcond
    linarith [show (‖Θ‖ / m₀) * Real.sqrt δ₂ = Real.sqrt δ₂ * ‖Θ‖ / m₀ by ring]
  refine ⟨sq_pos_of_pos hdiff_pos, by positivity, fun f ↦ ?_⟩
  obtain ⟨hΦ_sum, hΦ_lo, hΦ_hi⟩ := hΦ.2.2 f
  obtain ⟨hΨ_sum, _, hΨ_hi⟩ := hΨ.2.2 f
  have hadd_eq : ∀ p,
      matrixInner (matrixGaborAtom μ Λ Λ' B C (fun l ↦ Φ l + Ψ l) p) f =
        matrixInner (matrixGaborAtom μ Λ Λ' B C Φ p) f +
          matrixInner (matrixGaborAtom μ Λ Λ' B C Ψ p) f :=
    fun p ↦ matrixInner_atom_add μ Λ Λ' B C Φ Ψ p f
  obtain ⟨hsum, hupper_tsum⟩ := tsum_norm_add_sq_le hΦ_sum hΨ_sum
  have hsum' : Summable (fun p ↦
      ‖matrixInner (matrixGaborAtom μ Λ Λ' B C (fun l ↦ Φ l + Ψ l) p) f‖ ^ 2) := by
    simpa only [← hadd_eq] using hsum
  have h_upper :
      (∑' p, ‖matrixInner (matrixGaborAtom μ Λ Λ' B C (fun l ↦ Φ l + Ψ l) p) f‖ ^ 2) ≤
        2 * (δ₁ + δ₂) * ‖Θ f‖ ^ 2 := by
    have h1 : (∑' p, ‖matrixInner (matrixGaborAtom μ Λ Λ' B C (fun l ↦ Φ l + Ψ l) p) f‖ ^ 2) ≤
        2 * (∑' p, ‖matrixInner (matrixGaborAtom μ Λ Λ' B C Φ p) f‖ ^ 2) +
          2 * (∑' p, ‖matrixInner (matrixGaborAtom μ Λ Λ' B C Ψ p) f‖ ^ 2) := by
      simpa only [← hadd_eq] using hupper_tsum
    linarith [hΦ_hi, hΨ_hi]
  have hmink :
      Real.sqrt (∑' p, ‖matrixInner (matrixGaborAtom μ Λ Λ' B C Φ p) f‖ ^ 2) -
        Real.sqrt (∑' p, ‖matrixInner (matrixGaborAtom μ Λ Λ' B C Ψ p) f‖ ^ 2) ≤
      Real.sqrt (∑' p, ‖matrixInner (matrixGaborAtom μ Λ Λ' B C (fun l ↦ Φ l + Ψ l) p) f‖ ^ 2) := by
    simpa only [← hadd_eq] using sqrt_tsum_norm_sub_sq_ge hΦ_sum hΨ_sum
  have hsqrt_Φ :
      Real.sqrt γ₁ * ‖Θ.adjoint f‖ ≤
        Real.sqrt (∑' p, ‖matrixInner (matrixGaborAtom μ Λ Λ' B C Φ p) f‖ ^ 2) := by
    calc Real.sqrt γ₁ * ‖Θ.adjoint f‖
        = Real.sqrt γ₁ * Real.sqrt (‖Θ.adjoint f‖ ^ 2) := by rw [Real.sqrt_sq (norm_nonneg _)]
      _ = Real.sqrt (γ₁ * ‖Θ.adjoint f‖ ^ 2) := (Real.sqrt_mul hγ₁.le _).symm
      _ ≤ Real.sqrt (∑' p, ‖matrixInner (matrixGaborAtom μ Λ Λ' B C Φ p) f‖ ^ 2) :=
            Real.sqrt_le_sqrt hΦ_lo
  have hsqrt_Ψ :
      Real.sqrt (∑' p, ‖matrixInner (matrixGaborAtom μ Λ Λ' B C Ψ p) f‖ ^ 2) ≤
        (Real.sqrt δ₂ * ‖Θ‖ / m₀) * ‖Θ.adjoint f‖ := by
    calc Real.sqrt (∑' p, ‖matrixInner (matrixGaborAtom μ Λ Λ' B C Ψ p) f‖ ^ 2)
        ≤ Real.sqrt (δ₂ * ‖Θ f‖ ^ 2) := Real.sqrt_le_sqrt hΨ_hi
      _ = Real.sqrt δ₂ * Real.sqrt (‖Θ f‖ ^ 2) := Real.sqrt_mul hδ₂.le _
      _ = Real.sqrt δ₂ * ‖Θ f‖ := by rw [Real.sqrt_sq (norm_nonneg _)]
      _ ≤ Real.sqrt δ₂ * ((‖Θ‖ / m₀) * ‖Θ.adjoint f‖) :=
            mul_le_mul_of_nonneg_left (norm_apply_le_div_norm_adjoint Θ hm₀_pos hm₀ f)
              (Real.sqrt_nonneg _)
      _ = (Real.sqrt δ₂ * ‖Θ‖ / m₀) * ‖Θ.adjoint f‖ := by ring
  have h_lower :
      ((Real.sqrt γ₁ - Real.sqrt δ₂ * ‖Θ‖ / m₀) ^ 2) * ‖Θ.adjoint f‖ ^ 2 ≤
        ∑' p, ‖matrixInner (matrixGaborAtom μ Λ Λ' B C (fun l ↦ Φ l + Ψ l) p) f‖ ^ 2 := by
    have hsq := pow_le_pow_left₀
      (mul_nonneg hdiff_pos.le (norm_nonneg (Θ.adjoint f)))
      (show (Real.sqrt γ₁ - Real.sqrt δ₂ * ‖Θ‖ / m₀) * ‖Θ.adjoint f‖ ≤
        Real.sqrt (∑' p,
          ‖matrixInner (matrixGaborAtom μ Λ Λ' B C (fun l ↦ Φ l + Ψ l) p) f‖ ^ 2) by linarith) 2
    rw [mul_pow, Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)] at hsq
    exact hsq
  exact ⟨hsum', h_lower, h_upper⟩

/-- In Example 4.4, `sumExamplePsiWindows` generates a matrix-valued
`(pertExampleTheta, pertExampleTheta^*)`-Gabor frame with bounds `γ₂ = 1 / 10` and `δ₂ = 2 / 5`. -/
theorem isMatrixThetaGaborFrame_sumExamplePsi :
    IsMatrixThetaGaborFrame (TauCeti.haarProb Circle) torusLattice8 torusDualLattice8
      (ContinuousMulEquiv.refl Circle) (ContinuousMulEquiv.refl (PontryaginDual Circle))
      pertExampleTheta sumExamplePsiWindows (1 / 10) (2 / 5) := by
  simpa only [show (2 / 5 : ℝ) / 4 = 1 / 10 by norm_num] using
    pertExample_thetaFrame_of_tight (W := sumExamplePsiWindows) (c := 2 / 5) (by norm_num)
      sum_sumExamplePsi_inner_sq

/-- **Example 4.4 (`\label{sumexa}` of `arXiv:2209.08551`)**: applying Theorem 4.3 to
`torusAntidiagWindows` (`γ₁ = 5 / 2`, `δ₁ = 10`) and `sumExamplePsiWindows` (`γ₂ = 1 / 10`,
`δ₂ = 2 / 5`) with `m₀ = 1` shows that `fun l ↦ torusAntidiagWindows l + sumExamplePsiWindows l`
generates a matrix-valued `(pertExampleTheta, pertExampleTheta^*)`-Gabor frame with bounds
`(√(5 / 2) - √(2 / 5) * ‖pertExampleTheta‖ / 1) ^ 2` and `2 * (10 + 2 / 5)`. -/
theorem example_4_4_sum :
    IsMatrixThetaGaborFrame (TauCeti.haarProb Circle) torusLattice8 torusDualLattice8
      (ContinuousMulEquiv.refl Circle) (ContinuousMulEquiv.refl (PontryaginDual Circle))
      pertExampleTheta (fun l ↦ torusAntidiagWindows l + sumExamplePsiWindows l)
      ((Real.sqrt (5 / 2) - Real.sqrt (2 / 5) * ‖pertExampleTheta‖ / 1) ^ 2)
      (2 * (10 + 2 / 5)) := by
  have hcond : ‖pertExampleTheta‖ / 1 < Real.sqrt ((5 / 2) / (2 / 5)) := by
    rw [norm_pertExampleTheta]
    have hdiv : ((5 / 2 : ℝ) / (2 / 5)) = (5 / 2 : ℝ) ^ 2 := by norm_num
    rw [hdiv, Real.sqrt_sq (by norm_num)]
    norm_num
  exact theorem_4_3_sum (TauCeti.haarProb Circle) torusLattice8 torusDualLattice8
    (ContinuousMulEquiv.refl Circle) (ContinuousMulEquiv.refl (PontryaginDual Circle))
    pertExampleTheta torusAntidiagWindows sumExamplePsiWindows
    isMatrixThetaGaborFrame_pertExample_base isMatrixThetaGaborFrame_sumExamplePsi
    (by norm_num) (fun f ↦ by simpa using (norm_le_norm_adjoint_pertExampleTheta f).1) hcond

end AdditivePerturbation

end Papers.arxiv_2209_08551

end
