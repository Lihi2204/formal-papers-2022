module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tere M-Seara, Mercè Ollé, Óscar Rodríguez,
   Jaume Soler, "Generalised analytical results on $n$-ejection-collision orbits in the RTBP.
   Analysis of bifurcations", arXiv:2203.02950, https://arxiv.org/abs/2203.02950, DOI:
   https://doi.org/10.1007/s00332-022-09873-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02950.SymmetryPairing

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Main Theorems for $n$-Ejection-Collision Orbits in the Planar RTBP (Theorems 1 and 2)

Formalizes the two main theorems of Tere M-Seara, Mercè Ollé, Óscar Rodríguez, and Jaume Soler
(`arXiv:2203.02950v1`) under standard Lean axioms:

1. **Theorem 1** (`rtbp_uniform_four_nEC_orbits`, , `main.tex:488–496`):
   there exists a uniform threshold `L_hat > 0` (`uniformLHat = 10¹²`) such that for every
   `L ≥ L_hat`, `μ ∈ (0, 1)`, and `n ≥ 1`, at Jacobi constant
   `C = 3 * μ + L * n ^ (2 / 3) * (1 - μ) ^ (2 / 3)` there exist four and only four distinct
   synodic $n$-EC orbits around `rtbpPrimary1 μ`: two self-symmetric with respect to the $x$-axis
   (`m = 0, 2`, families $\gamma_n, \alpha_n$) and two mutually symmetric with respect to the
   $x$-axis (`m = 1, 3`, families $\delta_n, \beta_n$), together with `O(1 / L)` ejection-angle
   localization in `[0, π)`.
2. **Theorem 2** (`rtbp_perN_four_nEC_orbits`, , `main.tex:500–502`):
   for every `n ≥ 1`, there exists `K_hat(n) > 0` (`10¹² * n ^ (2 / 3)`) uniform in `μ ∈ (0, 1)`
   yielding the same four-orbit existence, uniqueness, symmetry pairing, and localization for
   `C = 3 * μ + K * (1 - μ) ^ (2 / 3)`.

## Main declarations

- `rtbp_uniform_four_nEC_orbits` (Theorem 1).
- `rtbp_perN_four_nEC_orbits` (Theorem 2).
- `exists_four_rtbp_oneEC_orbits_half_mass` (concrete intended-domain instantiation).

## Source correspondence

From `main.tex` (`arXiv:2203.02950v1`):
- Theorem 1 (, `main.tex:488–496`) and Section 7 (`main.tex:1689–1695`):
  `rtbp_uniform_four_nEC_orbits`.
- Theorem 2 (, `main.tex:500–502`) and Section 5 (`main.tex:852–863`):
  `rtbp_perN_four_nEC_orbits`.

## Formalization notes

- At `main.tex:495`, the family labels are printed in the order
  `α_n, γ_n, β_n, δ_n` for increasing `θ_0`, whereas Section 5 (`main.tex:859–861`) and
  Section 8 (`main.tex:1749`, Figure 11) assign the self-$x$-symmetric roots `m = 0, 2` to
  `γ_n, α_n` and the mutually $x$-symmetric pair `m = 1, 3` to `δ_n, β_n`. Here `m : Fin 4`
  indexes the modulo-`π` root boxes centered near `m * π / 4`.
- For the vanishing order-6 velocity coefficients in Lemma 5 (, `main.tex:1530`),
  see `Papers.arxiv_2203_02950.not_lemma5_source_velocity_coeff` and
  `Papers/arxiv_2203_02950/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2203_02950

open Set

noncomputable section

/-- **Theorem 1** (, `main.tex:488–496`): there exists a uniform threshold
`L_hat > 0` (witnessed by `uniformLHat = 10¹²`) such that for every `L ≥ L_hat`, `μ ∈ (0, 1)`, and
`n ≥ 1`, at Jacobi constant `C = 3 * μ + L * n ^ (2 / 3) * (1 - μ) ^ (2 / 3)`:
1. there exist four pairwise distinct genuine synodic $n$-EC orbits `(T m, q m)` (`m : Fin 4`)
   arising from distinct initial Levi-Civita ejection angles `θ m ∈ [0, π)` near `m * π / 4`
   modulo `π` at scale `O(1 / L)`;
2. `q 0` and `q 2` are self-symmetric across the $x$-axis (`IsSymmetricXOrbit`), while `(q 1, q 3)`
   are mutually $x$-symmetric (`AreSymmetricXOrbits`) and neither is self-$x$-symmetric;
3. every genuine synodic $n$-EC orbit `(T', q')` at Jacobi constant `C` coincides on `[0, T']` with
   `(T m, q m)` for a unique `m : Fin 4`. -/
theorem rtbp_uniform_four_nEC_orbits :
    ∃ L_hat > 0, ∀ {L μ : ℝ} {n : ℕ}, L_hat ≤ L → μ ∈ Ioo 0 1 → 1 ≤ n →
      let C := 3 * μ + L * (n : ℝ) ^ (2 / 3 : ℝ) * (1 - μ) ^ (2 / 3 : ℝ)
      ∃ T : Fin 4 → ℝ, ∃ q : Fin 4 → (ℝ → EuclideanSpace ℝ (Fin 2)), ∃ θ : Fin 4 → ℝ,
        (∀ m : Fin 4, IsRTBP_nEC_Orbit μ n C (T m) (q m) ∧
          T m = rtbpOrbitTime μ n L (θ m) ∧
          q m = rtbpOrbitFromAngle μ n L (θ m)) ∧
          Pairwise (fun i j ↦ q i '' Icc 0 (T i) ≠ q j '' Icc 0 (T j)) ∧
          IsSymmetricXOrbit (T 0) (q 0) ∧
          IsSymmetricXOrbit (T 2) (q 2) ∧
          AreSymmetricXOrbits (T 1) (T 3) (q 1) (q 3) ∧
          ¬ IsSymmetricXOrbit (T 1) (q 1) ∧
          ¬ IsSymmetricXOrbit (T 3) (q 3) ∧
          (∀ {T' : ℝ} {q' : ℝ → EuclideanSpace ℝ (Fin 2)},
            IsRTBP_nEC_Orbit μ n C T' q' →
              ∃! m : Fin 4, T' = T m ∧ EqOn q' (q m) (Icc 0 (T m))) ∧
          Function.Injective θ ∧
          ∀ m : Fin 4, θ m ∈ Ico 0 Real.pi ∧
            ∃ k : ℤ,
              |θ m - ((m : ℝ) * Real.pi / 4 + (k : ℝ) * Real.pi)| ≤
                2 * angMomRemConst / (15 * Real.pi) / L ∧
              |θ m - ((m : ℝ) * Real.pi / 4 + (k : ℝ) * Real.pi)| < Real.pi / 24 := by
  refine ⟨uniformLHat, uniformLHat_pos, fun {L μ n} hL hμ hn ↦ ?_⟩
  let T : Fin 4 → ℝ := fun m ↦ rtbpOrbitTime μ n L (rtbpRootAngle μ n L m)
  let q : Fin 4 → (ℝ → EuclideanSpace ℝ (Fin 2)) :=
    fun m ↦ rtbpOrbitFromAngle μ n L (rtbpRootAngle μ n L m)
  let θ : Fin 4 → ℝ := rtbpRootAngle μ n L
  have hdist := rtbp_root_orbits_distinct_and_symm hμ hn hL
  obtain ⟨hL_pos, _, hξ0, hξm, _, _, _⟩ := xi_inv_sqrt_spec hL
  have hroots := angMomFnRTBP_roots_Ico_zero_pi_spec hμ hn hξ0 hξm
  refine ⟨T, q, θ, fun m ↦ ⟨hdist.1 m, rfl, rfl⟩, hdist.2.1, hdist.2.2.1, hdist.2.2.2.1,
    hdist.2.2.2.2.1, hdist.2.2.2.2.2.1, hdist.2.2.2.2.2.2, ?_, ?_, ?_⟩
  · intro T' q' horb
    obtain ⟨m, hmT, hmq⟩ := eqOn_rtbpOrbitFromAngle_of_isRTBP_nEC_Orbit hμ hn hL horb
    refine ⟨m, ⟨hmT, by simpa only [hmT] using hmq⟩, fun m' ⟨hm'T, hm'q⟩ ↦ ?_⟩
    by_contra hne
    have himg : q m' '' Icc 0 (T m') = q m '' Icc 0 (T m) := by
      dsimp only [T, q] at hm'T hm'q ⊢
      have heq_T : rtbpOrbitTime μ n L (rtbpRootAngle μ n L m') =
          rtbpOrbitTime μ n L (rtbpRootAngle μ n L m) := hm'T.symm.trans hmT
      ext p; simp only [mem_image]
      constructor
      · rintro ⟨t, ht, rfl⟩
        refine ⟨t, by rwa [← heq_T], ?_⟩
        exact (hmq (by rwa [hmT, ← heq_T])).symm.trans (hm'q ht)
      · rintro ⟨t, ht, rfl⟩
        refine ⟨t, by rwa [heq_T], ?_⟩
        exact (hm'q (by rwa [heq_T])).symm.trans (hmq (by rwa [hmT]))
    exact hdist.2.1 hne himg
  · intro i j hij
    apply hroots.1
    simpa only [θ, rtbpRootAngle_def] using hij
  · intro m
    obtain ⟨hmem, _, k, hk_le, hk_lt⟩ := hroots.2.1 m
    have hsq : (1 / √L) ^ 2 = 1 / L := by
      rw [div_pow, one_pow, Real.sq_sqrt hL_pos.le]
    have hk_le' : |θ m - ((m : ℝ) * Real.pi / 4 + (k : ℝ) * Real.pi)| ≤
        2 * angMomRemConst / (15 * Real.pi) / L := by
      simpa only [θ, rtbpRootAngle_def, hsq, mul_one_div] using hk_le
    refine ⟨by dsimp only [θ]; rw [rtbpRootAngle_def]; exact hmem, k, hk_le', ?_⟩
    simpa only [θ, rtbpRootAngle_def] using hk_lt

/-- **Theorem 2** (, `main.tex:500–502`): for every `n ≥ 1`, there exists
`K_hat > 0` (explicitly `uniformLHat * n ^ (2 / 3)`) uniform in `μ ∈ (0, 1)` such that for every
`K ≥ K_hat` and `μ ∈ (0, 1)`, at Jacobi constant `C = 3 * μ + K * (1 - μ) ^ (2 / 3)`, there
exist four and only four distinct synodic $n$-EC orbits around `rtbpPrimary1 μ`, classified by the
same $x$-reflection symmetry and asymmetry pairing and `O(n ^ (2 / 3) / K)` root-angle
localization in `[0, π)`. -/
theorem rtbp_perN_four_nEC_orbits (n : ℕ) (hn : 1 ≤ n) :
    ∃ K_hat > 0, ∀ {K μ : ℝ}, K_hat ≤ K → μ ∈ Ioo 0 1 →
      let C := 3 * μ + K * (1 - μ) ^ (2 / 3 : ℝ)
      ∃ T : Fin 4 → ℝ, ∃ q : Fin 4 → (ℝ → EuclideanSpace ℝ (Fin 2)), ∃ θ : Fin 4 → ℝ,
        (∀ m : Fin 4, IsRTBP_nEC_Orbit μ n C (T m) (q m) ∧
          T m = rtbpOrbitTime μ n (K / (n : ℝ) ^ (2 / 3 : ℝ)) (θ m) ∧
          q m = rtbpOrbitFromAngle μ n (K / (n : ℝ) ^ (2 / 3 : ℝ)) (θ m)) ∧
          Pairwise (fun i j ↦ q i '' Icc 0 (T i) ≠ q j '' Icc 0 (T j)) ∧
          IsSymmetricXOrbit (T 0) (q 0) ∧
          IsSymmetricXOrbit (T 2) (q 2) ∧
          AreSymmetricXOrbits (T 1) (T 3) (q 1) (q 3) ∧
          ¬ IsSymmetricXOrbit (T 1) (q 1) ∧
          ¬ IsSymmetricXOrbit (T 3) (q 3) ∧
          (∀ {T' : ℝ} {q' : ℝ → EuclideanSpace ℝ (Fin 2)},
            IsRTBP_nEC_Orbit μ n C T' q' →
              ∃! m : Fin 4, T' = T m ∧ EqOn q' (q m) (Icc 0 (T m))) ∧
          Function.Injective θ ∧
          ∀ m : Fin 4, θ m ∈ Ico 0 Real.pi ∧
            ∃ k : ℤ,
              |θ m - ((m : ℝ) * Real.pi / 4 + (k : ℝ) * Real.pi)| ≤
                2 * angMomRemConst / (15 * Real.pi) * (n : ℝ) ^ (2 / 3 : ℝ) / K ∧
              |θ m - ((m : ℝ) * Real.pi / 4 + (k : ℝ) * Real.pi)| < Real.pi / 24 := by
  obtain ⟨L_hat, hL_hat_pos, hthm1⟩ := rtbp_uniform_four_nEC_orbits
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn23_pos : 0 < (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  refine ⟨L_hat * (n : ℝ) ^ (2 / 3 : ℝ), mul_pos hL_hat_pos hn23_pos, fun {K μ} hK hμ ↦ ?_⟩
  let L : ℝ := K / (n : ℝ) ^ (2 / 3 : ℝ)
  have hL : L_hat ≤ L := (le_div_iff₀ hn23_pos).mpr hK
  have hC : 3 * μ + L * (n : ℝ) ^ (2 / 3 : ℝ) * (1 - μ) ^ (2 / 3 : ℝ) =
      3 * μ + K * (1 - μ) ^ (2 / 3 : ℝ) := by
    dsimp only [L]
    rw [div_mul_cancel₀ K hn23_pos.ne']
  obtain ⟨T, q, θ, horb, hpair, hx0, hx2, hx13, hnx1, hnx3, huniq, hinj, hθ⟩ := hthm1 hL hμ hn
  rw [hC] at horb huniq
  refine ⟨T, q, θ, horb, hpair, hx0, hx2, hx13, hnx1, hnx3, huniq, hinj, fun m ↦ ?_⟩
  obtain ⟨hmem, k, hk_le, hk_lt⟩ := hθ m
  refine ⟨hmem, k, ?_, hk_lt⟩
  exact hk_le.trans_eq <| by dsimp only [L]; simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring

/-- Concrete non-vacuous intended-domain witness verifying that Theorem 1 produces four distinct
synodic `1`-EC orbits at `μ = 1 / 2` and `L = uniformLHat`. -/
theorem exists_four_rtbp_oneEC_orbits_half_mass :
    let C := 3 * (1 / 2 : ℝ) + uniformLHat * (1 : ℝ) ^ (2 / 3 : ℝ) * (1 - 1 / 2 : ℝ) ^ (2 / 3 : ℝ)
    ∃ T : Fin 4 → ℝ, ∃ q : Fin 4 → (ℝ → EuclideanSpace ℝ (Fin 2)),
      (∀ m : Fin 4, IsRTBP_nEC_Orbit (1 / 2) 1 C (T m) (q m)) ∧
        Pairwise (fun i j ↦ q i '' Icc 0 (T i) ≠ q j '' Icc 0 (T j)) ∧
        IsSymmetricXOrbit (T 0) (q 0) ∧
        IsSymmetricXOrbit (T 2) (q 2) ∧
        AreSymmetricXOrbits (T 1) (T 3) (q 1) (q 3) := by
  have hdist := rtbp_root_orbits_distinct_and_symm (μ := 1 / 2) (n := 1) (L := uniformLHat)
    ⟨by norm_num, by norm_num⟩ le_rfl le_rfl
  simpa only [Nat.cast_one] using
    (⟨_, _, hdist.1, hdist.2.1, hdist.2.2.1, hdist.2.2.2.1, hdist.2.2.2.2.1⟩ :
      ∃ T : Fin 4 → ℝ, ∃ q : Fin 4 → (ℝ → EuclideanSpace ℝ (Fin 2)),
        (∀ m : Fin 4, IsRTBP_nEC_Orbit (1 / 2) 1
          (3 * (1 / 2 : ℝ) + uniformLHat * ((1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) *
            (1 - 1 / 2 : ℝ) ^ (2 / 3 : ℝ)) (T m) (q m)) ∧
          Pairwise (fun i j ↦ q i '' Icc 0 (T i) ≠ q j '' Icc 0 (T j)) ∧
          IsSymmetricXOrbit (T 0) (q 0) ∧
          IsSymmetricXOrbit (T 2) (q 2) ∧
          AreSymmetricXOrbits (T 1) (T 3) (q 1) (q 3))

end

end Papers.arxiv_2203_02950
