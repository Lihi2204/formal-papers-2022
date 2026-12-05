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
public import Papers.arxiv_2203_02950.PeriodicContinuation

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Hill Problem Corollaries and Periodic Continuation Theorems (Section 8)

Formalizes the Section 8 results of Tere M-Seara, Mercè Ollé, Óscar Rodríguez, and Jaume Soler
(`arXiv:2203.02950v1`) for Hill's lunar problem (`μ = 1` scaling limit) under standard Lean
axioms:

1. **Corollary 8.2** (`hill_uniform_exactly_four_nEC_orbits`, ,
   `main.tex:1821–1823`): there exists a uniform threshold `L_hat > 0` (`uniformLHat = 10¹²`) such
   that for all `L ≥ L_hat` and `n ≥ 1`, at Hill Jacobi constant `K = L * n ^ (2 / 3)` there
   exist four and only four distinct synodic $n$-EC orbits: `m = 0, 2` ($\gamma_n, \alpha_n$) are
   self-$x$-symmetric and mutually $y$-symmetric (and not self-$y$-symmetric), while `m = 1, 3`
   ($\delta_n, \beta_n$) are self-$y$-symmetric and mutually $x$-symmetric (and not
   self-$x$-symmetric).
2. **Corollary 8.1** (`hill_perN_exactly_four_nEC_orbits`, `main.tex:1732–1741`): per-$n$ threshold
   `K_hat(n) = 10¹² * n ^ (2 / 3)` deduced from Corollary 8.2.
3. **Periodic Hill EC continuation** (`hill_periodic_ec_self_symmetric`, `hill_periodic_ec_pair`,
   `main.tex:1844–1850`): global $T$-periodic (respectively $2T$-periodic) synodic and regularized
   Levi-Civita continuation at axis-aligned ejection velocities ($\theta_0 \in \{0, \pi/2\}$ or
   $\{\pi/4, 3\pi/4\}$).

## Main declarations

- `hill_uniform_exactly_four_nEC_orbits` (Corollary 8.2).
- `hill_perN_exactly_four_nEC_orbits` (Corollary 8.1).
- `exists_four_hill_oneEC_orbits_benchmark` (concrete Hill non-vacuity witness).
- `hill_periodic_ec_self_symmetric`, `hill_periodic_ec_pair` (Section 8 periodic EC continuation).

## Source correspondence

From `main.tex` (`arXiv:2203.02950v1`):
- Corollary 8.1 (`main.tex:1732–1741`): `hill_perN_exactly_four_nEC_orbits`.
- Corollary 8.2 (, `main.tex:1821–1823`):
  `hill_uniform_exactly_four_nEC_orbits`.
- Periodic EC orbit characterization (`main.tex:1844–1850`, Figures 12–13):
  `hill_periodic_ec_self_symmetric`, `hill_periodic_ec_pair`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_02950

open Filter Set Topology

noncomputable section

/-! ### 1. Exact four-orbit classification for Hill's problem (Corollaries 8.1 and 8.2) -/

/-- **Corollary 8.2** (, `main.tex:1821–1823`): there exists a uniform threshold
`L_hat > 0` (`uniformLHat = 10¹²`) such that for every `L ≥ L_hat` and `n ≥ 1`, at Hill Jacobi
constant `K = L * n ^ (2 / 3)`:
1. there exist four pairwise distinct genuine synodic Hill $n$-EC orbits `(T m, q m)` (`m : Fin 4`)
   arising from distinct ejection angles `θ m ∈ [0, π)` localized within `O(1 / L)` of
   `m * π / 4` modulo `π`;
2. `q 0, q 2` are self-$x$-symmetric, pairwise $y$-symmetric, and not self-$y$-symmetric, while
   `q 1, q 3` are self-$y$-symmetric, pairwise $x$-symmetric, and not self-$x$-symmetric;
3. every genuine synodic Hill $n$-EC orbit `(T', q')` at Jacobi constant `K` coincides on `[0, T']`
   with `(T m, q m)` for a unique `m : Fin 4`. -/
theorem hill_uniform_exactly_four_nEC_orbits :
    ∃ L_hat > 0, ∀ {L : ℝ} {n : ℕ}, L_hat ≤ L → 1 ≤ n →
      let K := L * (n : ℝ) ^ (2 / 3 : ℝ)
      ∃ T : Fin 4 → ℝ, ∃ q : Fin 4 → (ℝ → EuclideanSpace ℝ (Fin 2)), ∃ θ : Fin 4 → ℝ,
        (∀ m : Fin 4, IsHill_nEC_Orbit n K (T m) (q m) ∧
          T m = hillOrbitTime n L (θ m) ∧
          q m = hillOrbitFromAngle n L (θ m)) ∧
          Pairwise (fun i j ↦ q i '' Icc 0 (T i) ≠ q j '' Icc 0 (T j)) ∧
          IsSymmetricXOrbit (T 0) (q 0) ∧
          IsSymmetricXOrbit (T 2) (q 2) ∧
          AreSymmetricXOrbits (T 1) (T 3) (q 1) (q 3) ∧
          ¬ IsSymmetricXOrbit (T 1) (q 1) ∧
          ¬ IsSymmetricXOrbit (T 3) (q 3) ∧
          IsSymmetricYOrbit (T 1) (q 1) ∧
          IsSymmetricYOrbit (T 3) (q 3) ∧
          AreSymmetricYOrbits (T 0) (T 2) (q 0) (q 2) ∧
          ¬ IsSymmetricYOrbit (T 0) (q 0) ∧
          ¬ IsSymmetricYOrbit (T 2) (q 2) ∧
          (∀ {T' : ℝ} {q' : ℝ → EuclideanSpace ℝ (Fin 2)},
            IsHill_nEC_Orbit n K T' q' →
              ∃! m : Fin 4, T' = T m ∧ EqOn q' (q m) (Icc 0 (T m))) ∧
          Function.Injective θ ∧
          ∀ m : Fin 4, θ m ∈ Ico 0 Real.pi ∧
            ∃ k : ℤ,
              |θ m - ((m : ℝ) * Real.pi / 4 + (k : ℝ) * Real.pi)| ≤
                2 * angMomRemConst / (15 * Real.pi) / L ∧
              |θ m - ((m : ℝ) * Real.pi / 4 + (k : ℝ) * Real.pi)| < Real.pi / 24 := by
  refine ⟨uniformLHat, uniformLHat_pos, fun {L n} hL hn ↦ ?_⟩
  let T : Fin 4 → ℝ := fun m ↦ hillOrbitTime n L (hillRootAngle n L m)
  let q : Fin 4 → (ℝ → EuclideanSpace ℝ (Fin 2)) :=
    fun m ↦ hillOrbitFromAngle n L (hillRootAngle n L m)
  let θ : Fin 4 → ℝ := hillRootAngle n L
  have hdist := hill_root_orbits_distinct_and_symm hn hL
  obtain ⟨hL_pos, _, hξ0, hξm, _, _, _⟩ := xi_inv_sqrt_spec hL
  have hroots := angMomFnHill_roots_Ico_zero_pi_spec hn hξ0 hξm
  refine ⟨T, q, θ, fun m ↦ ⟨hdist.1 m, rfl, rfl⟩, hdist.2.1, hdist.2.2.1, hdist.2.2.2.1,
    hdist.2.2.2.2.1, hdist.2.2.2.2.2.1, hdist.2.2.2.2.2.2.1, hdist.2.2.2.2.2.2.2.1,
    hdist.2.2.2.2.2.2.2.2.1, hdist.2.2.2.2.2.2.2.2.2.1, hdist.2.2.2.2.2.2.2.2.2.2.1,
    hdist.2.2.2.2.2.2.2.2.2.2.2, ?_, ?_, ?_⟩
  · intro T' q' horb
    obtain ⟨m, hmT, hmq⟩ := eqOn_hillOrbitFromAngle_of_isHill_nEC_Orbit hn hL horb
    refine ⟨m, ⟨hmT, by simpa only [hmT] using hmq⟩, fun m' ⟨hm'T, hm'q⟩ ↦ ?_⟩
    by_contra hne
    have himg : q m' '' Icc 0 (T m') = q m '' Icc 0 (T m) := by
      dsimp only [T, q] at hm'T hm'q ⊢
      have heq_T : hillOrbitTime n L (hillRootAngle n L m') =
          hillOrbitTime n L (hillRootAngle n L m) := hm'T.symm.trans hmT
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
    simpa only [θ, hillRootAngle_def] using hij
  · intro m
    obtain ⟨hmem, _, k, hk_le, hk_lt⟩ := hroots.2.1 m
    have hsq : (1 / √L) ^ 2 = 1 / L := by
      rw [div_pow, one_pow, Real.sq_sqrt hL_pos.le]
    have hk_le' : |θ m - ((m : ℝ) * Real.pi / 4 + (k : ℝ) * Real.pi)| ≤
        2 * angMomRemConst / (15 * Real.pi) / L := by
      simpa only [θ, hillRootAngle_def, hsq, mul_one_div] using hk_le
    refine ⟨by dsimp only [θ]; rw [hillRootAngle_def]; exact hmem, k, hk_le', ?_⟩
    simpa only [θ, hillRootAngle_def] using hk_lt

/-- **Corollary 8.1** (`main.tex:1732–1741`): for every `n ≥ 1`, there exists `K_hat(n) > 0`
(explicitly `uniformLHat * n ^ (2 / 3)`) such that for every `K ≥ K_hat(n)` there exist four and
only four distinct synodic Hill $n$-EC orbits with the same double-reflection symmetry/asymmetry
pairing and `O(n ^ (2 / 3) / K)` root localization. -/
theorem hill_perN_exactly_four_nEC_orbits (n : ℕ) (hn : 1 ≤ n) :
    ∃ K_hat > 0, ∀ {K : ℝ}, K_hat ≤ K →
      ∃ T : Fin 4 → ℝ, ∃ q : Fin 4 → (ℝ → EuclideanSpace ℝ (Fin 2)), ∃ θ : Fin 4 → ℝ,
        (∀ m : Fin 4, IsHill_nEC_Orbit n K (T m) (q m) ∧
          T m = hillOrbitTime n (K / (n : ℝ) ^ (2 / 3 : ℝ)) (θ m) ∧
          q m = hillOrbitFromAngle n (K / (n : ℝ) ^ (2 / 3 : ℝ)) (θ m)) ∧
          Pairwise (fun i j ↦ q i '' Icc 0 (T i) ≠ q j '' Icc 0 (T j)) ∧
          IsSymmetricXOrbit (T 0) (q 0) ∧
          IsSymmetricXOrbit (T 2) (q 2) ∧
          AreSymmetricXOrbits (T 1) (T 3) (q 1) (q 3) ∧
          ¬ IsSymmetricXOrbit (T 1) (q 1) ∧
          ¬ IsSymmetricXOrbit (T 3) (q 3) ∧
          IsSymmetricYOrbit (T 1) (q 1) ∧
          IsSymmetricYOrbit (T 3) (q 3) ∧
          AreSymmetricYOrbits (T 0) (T 2) (q 0) (q 2) ∧
          ¬ IsSymmetricYOrbit (T 0) (q 0) ∧
          ¬ IsSymmetricYOrbit (T 2) (q 2) ∧
          (∀ {T' : ℝ} {q' : ℝ → EuclideanSpace ℝ (Fin 2)},
            IsHill_nEC_Orbit n K T' q' →
              ∃! m : Fin 4, T' = T m ∧ EqOn q' (q m) (Icc 0 (T m))) ∧
          Function.Injective θ ∧
          ∀ m : Fin 4, θ m ∈ Ico 0 Real.pi ∧
            ∃ k : ℤ,
              |θ m - ((m : ℝ) * Real.pi / 4 + (k : ℝ) * Real.pi)| ≤
                2 * angMomRemConst / (15 * Real.pi) * (n : ℝ) ^ (2 / 3 : ℝ) / K ∧
              |θ m - ((m : ℝ) * Real.pi / 4 + (k : ℝ) * Real.pi)| < Real.pi / 24 := by
  obtain ⟨L_hat, hL_hat_pos, hcor2⟩ := hill_uniform_exactly_four_nEC_orbits
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn23_pos : 0 < (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  refine ⟨L_hat * (n : ℝ) ^ (2 / 3 : ℝ), mul_pos hL_hat_pos hn23_pos, fun {K} hK ↦ ?_⟩
  let L : ℝ := K / (n : ℝ) ^ (2 / 3 : ℝ)
  have hL : L_hat ≤ L := (le_div_iff₀ hn23_pos).mpr hK
  have hK_eq : L * (n : ℝ) ^ (2 / 3 : ℝ) = K := by
    dsimp only [L]; exact div_mul_cancel₀ K hn23_pos.ne'
  obtain ⟨T, q, θ, horb, hpair, hx0, hx2, hx13, hnx1, hnx3, hy1, hy3, hy02, hny0, hny2, huniq,
    hinj, hθ⟩ := hcor2 hL hn
  rw [hK_eq] at horb huniq
  refine ⟨T, q, θ, horb, hpair, hx0, hx2, hx13, hnx1, hnx3, hy1, hy3, hy02, hny0, hny2, huniq,
    hinj, fun m ↦ ?_⟩
  obtain ⟨hmem, k, hk_le, hk_lt⟩ := hθ m
  refine ⟨hmem, k, hk_le.trans_eq ?_, hk_lt⟩
  dsimp only [L]; simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring

/-- Concrete non-vacuous intended-domain witness verifying that Corollary 8.2 produces four
distinct synodic Hill `1`-EC orbits at `L = uniformLHat`. -/
theorem exists_four_hill_oneEC_orbits_benchmark :
    let K := uniformLHat * (1 : ℝ) ^ (2 / 3 : ℝ)
    ∃ T : Fin 4 → ℝ, ∃ q : Fin 4 → (ℝ → EuclideanSpace ℝ (Fin 2)),
      (∀ m : Fin 4, IsHill_nEC_Orbit 1 K (T m) (q m)) ∧
        Pairwise (fun i j ↦ q i '' Icc 0 (T i) ≠ q j '' Icc 0 (T j)) ∧
        IsSymmetricXOrbit (T 0) (q 0) ∧
        IsSymmetricXOrbit (T 2) (q 2) ∧
        IsSymmetricYOrbit (T 1) (q 1) ∧
        IsSymmetricYOrbit (T 3) (q 3) := by
  have hdist := hill_root_orbits_distinct_and_symm (L := uniformLHat) (n := 1) le_rfl le_rfl
  simpa only [Nat.cast_one] using
    (⟨_, _, hdist.1, hdist.2.1, hdist.2.2.1, hdist.2.2.2.1, hdist.2.2.2.2.2.2.2.1,
      hdist.2.2.2.2.2.2.2.2.1⟩ :
      ∃ T : Fin 4 → ℝ, ∃ q : Fin 4 → (ℝ → EuclideanSpace ℝ (Fin 2)),
        (∀ m : Fin 4, IsHill_nEC_Orbit 1 (uniformLHat * ((1 : ℕ) : ℝ) ^ (2 / 3 : ℝ)) (T m) (q m)) ∧
          Pairwise (fun i j ↦ q i '' Icc 0 (T i) ≠ q j '' Icc 0 (T j)) ∧
          IsSymmetricXOrbit (T 0) (q 0) ∧
          IsSymmetricXOrbit (T 2) (q 2) ∧
          IsSymmetricYOrbit (T 1) (q 1) ∧
          IsSymmetricYOrbit (T 3) (q 3))

/-! ### 2. Periodic Hill EC continuation theorems (Section 8, `main.tex:1844–1850`) -/

private lemma planarReflX_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    Dynamics.planarReflX (c • v) = c • Dynamics.planarReflX v := by
  rw [Dynamics.planarReflX_def, Dynamics.planarReflX_def, Dynamics.planarVec_smul,
    PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, mul_neg]

private lemma planarSwap_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    Dynamics.planarSwap (c • v) = c • Dynamics.planarSwap v := by
  rw [Dynamics.planarSwap_def, Dynamics.planarSwap_def, Dynamics.planarVec_smul,
    PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]

/-- **Periodic Hill EC continuation (self-symmetric case, `main.tex:1849`)**: if a synodic Hill
$n$-EC orbit `(T, q)` is either self-$x$-symmetric with horizontal axis-aligned ejection
($\theta_0 \in \{0, \pi/2\}$, families $\alpha_n, \gamma_n$) or self-$y$-symmetric with vertical
axis-aligned ejection ($\theta_0 \in \{\pi/4, 3\pi/4\}$, families $\beta_n, \delta_n$), then `q`
extends to a global $T$-periodic continuous Hill EC orbit `q_per` whose shifts are $n$-EC orbits on
every period `[k * T, (k + 1) * T]` and which lifts to a global $C^1$ regularized solution
`IsHillLeviCivitaSolutionOn K univ w_per`. -/
theorem hill_periodic_ec_self_symmetric {n : ℕ} {K T : ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin 2)} (horb : IsHill_nEC_Orbit n K T q)
    (hcase :
      (IsSymmetricXOrbit T q ∧
        (Tendsto (fun t ↦ ‖q t‖⁻¹ • q t) (𝓝[>] 0) (𝓝 (Dynamics.planarVec 1 0)) ∨
          Tendsto (fun t ↦ ‖q t‖⁻¹ • q t) (𝓝[>] 0) (𝓝 (Dynamics.planarVec (-1) 0)))) ∨
      (IsSymmetricYOrbit T q ∧
        (Tendsto (fun t ↦ ‖q t‖⁻¹ • q t) (𝓝[>] 0) (𝓝 (Dynamics.planarVec 0 1)) ∨
          Tendsto (fun t ↦ ‖q t‖⁻¹ • q t) (𝓝[>] 0) (𝓝 (Dynamics.planarVec 0 (-1)))))) :
    ∃ q_per : ℝ → EuclideanSpace ℝ (Fin 2), ∃ w_per : ℝ → EuclideanSpace ℝ (Fin 2),
      ∃ S : ℝ, 0 < S ∧
      (∀ t : ℝ, q_per (t + T) = q_per t) ∧
      Continuous q_per ∧
      EqOn q_per q (Icc 0 T) ∧
      (∀ k : ℤ, q_per ((k : ℝ) * T) = 0) ∧
      (∀ k : ℤ, Dynamics.IsHillSolutionOn (Ioo ((k : ℝ) * T) (((k + 1 : ℤ) : ℝ) * T)) q_per) ∧
      (∀ k : ℤ, IsHill_nEC_Orbit n K T (fun t ↦ q_per (t + (k : ℝ) * T))) ∧
      Dynamics.IsHillLeviCivitaSolutionOn K univ w_per ∧
      (∀ k : ℤ, ∀ s ∈ Icc 0 S,
        Dynamics.leviCivitaSq (w_per (s + (k : ℝ) * S)) =
          q_per (Dynamics.leviCivitaPushTime
            (fun u ↦ w_per (u + (k : ℝ) * S)) s + (k : ℝ) * T)) := by
  have horb' := horb
  rw [isHill_nEC_Orbit_def] at horb'
  rcases horb' with ⟨hT, hqc, hq0, hqT, _, hsolq, hjac, _⟩
  obtain ⟨S, hS_pos, θ₀, hθ₀, w, w', hdw, hdw', hen, hsol_w, hw0, hwS, hne, hw'0, hT_eq, hq_push,
      _⟩ :=
    Dynamics.exists_isHillLeviCivitaSolutionOn_of_collision hT hqc hq0 hqT hsolq hjac
  have hw_cont : ContinuousOn w (Icc 0 S) := hsol_w.continuousOn
  have hpush_sq := hillLeviCivita_push_eq_sq hS_pos hsol_w hw0 hwS hne hT_eq
    (fun t ht ↦ (hq_push t ht).symm)
  have hmatch : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ w' S = τ • w' 0 := by
    rcases hcase with ⟨hx, hdir⟩ | ⟨hy, hdir⟩
    · have hvec : Dynamics.planarVec (Real.cos (2 * θ₀)) (Real.sin (2 * θ₀)) =
          Dynamics.planarVec 1 0 ∨
          Dynamics.planarVec (Real.cos (2 * θ₀)) (Real.sin (2 * θ₀)) =
          Dynamics.planarVec (-1) 0 := by
        rcases hdir with h1 | h1
        · left; exact (tendsto_ejection_dir_angle hS_pos hw_cont hne hw0
            (hdw 0 (left_mem_Icc.mpr hS_pos.le)) hw'0 hpush_sq h1).symm
        · right; exact (tendsto_ejection_dir_angle hS_pos hw_cont hne hw0
            (hdw 0 (left_mem_Icc.mpr hS_pos.le)) hw'0 hpush_sq h1).symm
      have hθ_ax := axis_angles_of_horizontal hθ₀ hvec
      obtain ⟨_, σ, hσ, _, hderiv_rel, _⟩ := hillLeviCivita_time_rev_reflX_deriv hS_pos hS_pos
        hw_cont hw_cont hdw hdw hne hne hT_eq hT_eq (fun t ht ↦ (hq_push t ht).symm)
        (fun t ht ↦ (hq_push t ht).symm) ((isSymmetricXOrbit_def _ _).mp hx)
      rcases hθ_ax with rfl | rfl
      · have hrefl_v : Dynamics.planarReflX (w' 0) = w' 0 := by
          rw [hw'0, Dynamics.planarReflX_planarVec, Real.sin_zero, mul_zero, neg_zero]
        rw [hrefl_v] at hderiv_rel
        exact ⟨-σ, by rcases hσ with rfl | rfl <;> simp, hderiv_rel⟩
      · have hrefl_v : Dynamics.planarReflX (w' 0) = -w' 0 := by
          rw [hw'0, Dynamics.planarReflX_planarVec, Real.cos_pi_div_two,
            Dynamics.planarVec_neg, mul_zero, neg_zero]
        rw [hrefl_v, smul_neg, ← neg_smul, neg_neg] at hderiv_rel
        exact ⟨σ, hσ, hderiv_rel⟩
    · have hvec : Dynamics.planarVec (Real.cos (2 * θ₀)) (Real.sin (2 * θ₀)) =
          Dynamics.planarVec 0 1 ∨
          Dynamics.planarVec (Real.cos (2 * θ₀)) (Real.sin (2 * θ₀)) =
          Dynamics.planarVec 0 (-1) := by
        rcases hdir with h1 | h1
        · left; exact (tendsto_ejection_dir_angle hS_pos hw_cont hne hw0
            (hdw 0 (left_mem_Icc.mpr hS_pos.le)) hw'0 hpush_sq h1).symm
        · right; exact (tendsto_ejection_dir_angle hS_pos hw_cont hne hw0
            (hdw 0 (left_mem_Icc.mpr hS_pos.le)) hw'0 hpush_sq h1).symm
      have hθ_ax := axis_angles_of_vertical hθ₀ hvec
      obtain ⟨_, σ, hσ, _, hderiv_rel, _⟩ := hillLeviCivita_time_rev_swap_deriv hS_pos hS_pos
        hw_cont hw_cont hdw hdw hne hne hT_eq hT_eq (fun t ht ↦ (hq_push t ht).symm)
        (fun t ht ↦ (hq_push t ht).symm) ((isSymmetricYOrbit_def _ _).mp hy)
      rcases hθ_ax with rfl | rfl
      · have hswap_v : Dynamics.planarSwap (w' 0) = w' 0 := by
          rw [hw'0, Dynamics.planarSwap_planarVec, Real.cos_pi_div_four, Real.sin_pi_div_four]
        rw [hswap_v] at hderiv_rel
        exact ⟨-σ, by rcases hσ with rfl | rfl <;> simp, hderiv_rel⟩
      · have hswap_v : Dynamics.planarSwap (w' 0) = -w' 0 := by
          have hc : Real.cos (3 * Real.pi / 4) = -Real.sin (3 * Real.pi / 4) := by
            rw [show 3 * Real.pi / 4 = Real.pi / 4 + Real.pi / 2 by ring,
              Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_pi_div_four,
              Real.sin_pi_div_four]
          rw [hw'0, Dynamics.planarSwap_planarVec, Dynamics.planarVec_neg, hc, mul_neg, neg_neg]
        rw [hswap_v, smul_neg, ← neg_smul, neg_neg] at hderiv_rel
        exact ⟨σ, hσ, hderiv_rel⟩
  obtain ⟨τ, hτ, hw'S⟩ := hmatch
  obtain ⟨w_per, hsol_per, hper_block⟩ :=
    hillLeviCivita_periodic_of_sign_match hS_pos hdw hdw' hen hw0 hwS hτ hw'S
  let q_per : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ q (t - (⌊t / T⌋ : ℝ) * T)
  have hper_shift : ∀ k : ℤ, EqOn (fun t ↦ q_per (t + (k : ℝ) * T)) q (Icc 0 T) := fun k t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with ht_eq | hlt
    · rw [ht_eq]
      have h0 := periodic_eval_shift_int hT q (k + 1) ⟨le_rfl, hT⟩
      have harg : (0 + ((k + 1 : ℤ) : ℝ) * T) = T + (k : ℝ) * T := by push_cast; ring
      dsimp only [q_per]; rw [← harg, h0, hq0, hqT]
    · exact periodic_eval_shift_int hT q k ⟨ht.1, hlt⟩
  refine ⟨q_per, w_per, S, hS_pos, fun t ↦ periodic_shift_add hT q t,
    continuous_periodic_of_Icc hT hqc (hqT.trans hq0.symm), fun t ht ↦ ?_, fun k ↦ ?_,
    fun k ↦ ?_, fun k ↦ isHill_nEC_Orbit_congr_eqOn horb (hper_shift k), hsol_per,
    fun k s hs ↦ ?_⟩
  · simpa using hper_shift 0 ht
  · simpa [q_per, hq0] using periodic_eval_shift_int hT q k ⟨le_rfl, hT⟩
  · have hev : EqOn q_per (fun t ↦ q (t - (k : ℝ) * T))
        (Ioo ((k : ℝ) * T) (((k + 1 : ℤ) : ℝ) * T)) := fun t ht ↦ by
      have hfl : ⌊t / T⌋ = k := Int.floor_eq_iff.mpr
        ⟨(le_div_iff₀ hT).mpr ht.1.le, (div_lt_iff₀ hT).mpr (by push_cast at ht; linarith [ht.2])⟩
      dsimp only [q_per]; rw [hfl]
    have hs := isHillSolutionOn_shift_Ioo (c := (k : ℝ) * T) hsolq
    rw [zero_add, show T + (k : ℝ) * T = ((k + 1 : ℤ) : ℝ) * T by push_cast; ring] at hs
    rw [Dynamics.isHillSolutionOn_def] at hs ⊢
    rcases hs with ⟨hne_s, q', hdq', hdv'⟩
    refine ⟨fun t ht ↦ by rw [hev ht]; exact hne_s t ht, q', fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · exact (hdq' t ht).congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun u hu ↦ hev hu) (hev ht)
    · rw [hev ht]; exact hdv' t ht
  · obtain ⟨ε, hε, hblock⟩ := hper_block k
    have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hsq : Dynamics.leviCivitaSq (w_per (s + (k : ℝ) * S)) =
        Dynamics.leviCivitaSq (w s) := by
      rw [hblock s hs, Dynamics.leviCivitaSq_smul, hε_sq, one_smul]
    have hpush_shift : Dynamics.leviCivitaPushTime (fun u ↦ w_per (u + (k : ℝ) * S)) s =
        Dynamics.leviCivitaPushTime w s := by
      rw [Dynamics.leviCivitaPushTime_def, Dynamics.leviCivitaPushTime_def,
        Dynamics.sundmanTime_def, Dynamics.sundmanTime_def]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hs.1] at hu
      rw [hblock u ⟨hu.1, hu.2.trans hs.2⟩, norm_smul, Real.norm_eq_abs, hε_abs, one_mul]
    rw [hsq, hpush_shift, ← hpush_sq s hs]
    exact (hper_shift k (leviCivitaPushTime_mem_Icc hS_pos hw_cont hne hT_eq hs)).symm

/-- **Periodic Hill EC continuation (symmetric-pair case, `main.tex:1847`)**: if two synodic Hill
$n$-EC orbits `(T, q₁)` and `(T, q₂)` satisfy either self-$y$-symmetry of `q₁` with pairwise
$x$-symmetry `(q₁, q₂)` and horizontal ejection ($\theta_0 \in \{0, \pi/2\}$, families
$\beta_n, \delta_n$), or self-$x$-symmetry of `q₁` with pairwise $y$-symmetry `(q₁, q₂)` and
vertical ejection ($\theta_0 \in \{\pi/4, 3\pi/4\}$, families $\alpha_n, \gamma_n$), then they
concatenate into a global $2T$-periodic continuous Hill EC orbit `q_per` (with `q₁` on `[0, T]` and
`q₂` on `[T, 2T]`) whose integer shifts are $n$-EC orbits and which lifts to a global $C^1$
regularized solution `IsHillLeviCivitaSolutionOn K univ w_per`. -/
theorem hill_periodic_ec_pair {n : ℕ} {K T : ℝ}
    {q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (horb₁ : IsHill_nEC_Orbit n K T q₁) (horb₂ : IsHill_nEC_Orbit n K T q₂)
    (hcase :
      (IsSymmetricYOrbit T q₁ ∧ AreSymmetricXOrbits T T q₁ q₂ ∧
        (Tendsto (fun t ↦ ‖q₁ t‖⁻¹ • q₁ t) (𝓝[>] 0) (𝓝 (Dynamics.planarVec 1 0)) ∨
          Tendsto (fun t ↦ ‖q₁ t‖⁻¹ • q₁ t) (𝓝[>] 0) (𝓝 (Dynamics.planarVec (-1) 0)))) ∨
      (IsSymmetricXOrbit T q₁ ∧ AreSymmetricYOrbits T T q₁ q₂ ∧
        (Tendsto (fun t ↦ ‖q₁ t‖⁻¹ • q₁ t) (𝓝[>] 0) (𝓝 (Dynamics.planarVec 0 1)) ∨
          Tendsto (fun t ↦ ‖q₁ t‖⁻¹ • q₁ t) (𝓝[>] 0) (𝓝 (Dynamics.planarVec 0 (-1)))))) :
    ∃ q_per : ℝ → EuclideanSpace ℝ (Fin 2), ∃ w_per : ℝ → EuclideanSpace ℝ (Fin 2),
      ∃ S : ℝ, 0 < S ∧
      (∀ t : ℝ, q_per (t + 2 * T) = q_per t) ∧
      Continuous q_per ∧
      EqOn q_per q₁ (Icc 0 T) ∧
      EqOn (fun t ↦ q_per (t + T)) q₂ (Icc 0 T) ∧
      (∀ k : ℤ, q_per ((k : ℝ) * T) = 0) ∧
      (∀ k : ℤ, Dynamics.IsHillSolutionOn (Ioo ((k : ℝ) * T) (((k + 1 : ℤ) : ℝ) * T)) q_per) ∧
      (∀ k : ℤ, IsHill_nEC_Orbit n K T (fun t ↦ q_per (t + (k : ℝ) * T))) ∧
      Dynamics.IsHillLeviCivitaSolutionOn K univ w_per ∧
      (∀ k : ℤ, ∀ s ∈ Icc 0 S,
        Dynamics.leviCivitaSq (w_per (s + (k : ℝ) * S)) =
          q_per (Dynamics.leviCivitaPushTime
            (fun u ↦ w_per (u + (k : ℝ) * S)) s + (k : ℝ) * T)) := by
  have horb₁' := horb₁; have horb₂' := horb₂
  rw [isHill_nEC_Orbit_def] at horb₁' horb₂'
  rcases horb₁' with ⟨hT, hqc₁, hq₁0, hq₁T, _, hsolq₁, hjac₁, _⟩
  rcases horb₂' with ⟨_, hqc₂, hq₂0, hq₂T, _, hsolq₂, hjac₂, _⟩
  obtain ⟨S₁, hS₁_pos, θ₁, hθ₁, w₁, w₁', hdw₁, hdw₁', hen₁, hsol_w₁, hw₁0, hw₁S, hne₁, hw₁'0,
      hT₁_eq, hq₁_push, _⟩ :=
    Dynamics.exists_isHillLeviCivitaSolutionOn_of_collision hT hqc₁ hq₁0 hq₁T hsolq₁ hjac₁
  obtain ⟨S₂, hS₂_pos, _, _, w₂, w₂', hdw₂, hdw₂', hen₂, hsol_w₂, hw₂0, hw₂S, hne₂, _,
      hT₂_eq, hq₂_push, _⟩ :=
    Dynamics.exists_isHillLeviCivitaSolutionOn_of_collision hT hqc₂ hq₂0 hq₂T hsolq₂ hjac₂
  have hw₁_cont : ContinuousOn w₁ (Icc 0 S₁) := hsol_w₁.continuousOn
  have hw₂_cont : ContinuousOn w₂ (Icc 0 S₂) := hsol_w₂.continuousOn
  have hpush_sq₁ := hillLeviCivita_push_eq_sq hS₁_pos hsol_w₁ hw₁0 hw₁S hne₁ hT₁_eq
    (fun t ht ↦ (hq₁_push t ht).symm)
  have hpush_sq₂ := hillLeviCivita_push_eq_sq hS₂_pos hsol_w₂ hw₂0 hw₂S hne₂ hT₂_eq
    (fun t ht ↦ (hq₂_push t ht).symm)
  have hglue_data : S₂ = S₁ ∧ ∃ τ₁ : ℝ, (τ₁ = 1 ∨ τ₁ = -1) ∧
      w₁' S₁ = τ₁ • w₂' 0 ∧ τ₁ • w₂' S₁ = -w₁' 0 := by
    rcases hcase with ⟨hy₁, hx₁₂, hdir₁⟩ | ⟨hx₁, hy₁₂, hdir₁⟩
    · have hvec : Dynamics.planarVec (Real.cos (2 * θ₁)) (Real.sin (2 * θ₁)) =
          Dynamics.planarVec 1 0 ∨
          Dynamics.planarVec (Real.cos (2 * θ₁)) (Real.sin (2 * θ₁)) =
          Dynamics.planarVec (-1) 0 := by
        rcases hdir₁ with h1 | h1
        · left; exact (tendsto_ejection_dir_angle hS₁_pos hw₁_cont hne₁ hw₁0
            (hdw₁ 0 (left_mem_Icc.mpr hS₁_pos.le)) hw₁'0 hpush_sq₁ h1).symm
        · right; exact (tendsto_ejection_dir_angle hS₁_pos hw₁_cont hne₁ hw₁0
            (hdw₁ 0 (left_mem_Icc.mpr hS₁_pos.le)) hw₁'0 hpush_sq₁ h1).symm
      have hθ_ax := axis_angles_of_horizontal hθ₁ hvec
      obtain ⟨_, σ₁, hσ₁, _, hw₁'S, _⟩ := hillLeviCivita_time_rev_swap_deriv hS₁_pos hS₁_pos
        hw₁_cont hw₁_cont hdw₁ hdw₁ hne₁ hne₁ hT₁_eq hT₁_eq
        (fun t ht ↦ (hq₁_push t ht).symm) (fun t ht ↦ (hq₁_push t ht).symm)
        ((isSymmetricYOrbit_def _ _).mp hy₁)
      obtain ⟨hS_eq, σ₂, hσ₂, _, hw₂'S, hw₂'0⟩ := hillLeviCivita_time_rev_reflX_deriv
        hS₁_pos hS₂_pos hw₁_cont hw₂_cont hdw₁ hdw₂ hne₁ hne₂ hT₁_eq hT₂_eq
        (fun t ht ↦ (hq₁_push t ht).symm) (fun t ht ↦ (hq₂_push t ht).symm)
        ((areSymmetricXOrbits_def _ _ _ _).mp hx₁₂).2
      refine ⟨hS_eq, ?_⟩
      rcases hθ_ax with rfl | rfl
      · have hw0_v : w₁' 0 = Dynamics.planarVec (2 * √2) 0 := by
          rw [hw₁'0, Real.cos_zero, Real.sin_zero, mul_one, mul_zero]
        have hswap_v : Dynamics.planarSwap (w₁' 0) = Dynamics.planarVec 0 (2 * √2) := by
          rw [hw0_v, Dynamics.planarSwap_planarVec]
        have hrefl0 : Dynamics.planarReflX (w₁' 0) = w₁' 0 := by
          rw [hw0_v, Dynamics.planarReflX_planarVec, neg_zero]
        have hreflS : Dynamics.planarReflX (w₁' S₁) = -w₁' S₁ := by
          rw [hw₁'S, hswap_v, planarReflX_smul, Dynamics.planarReflX_planarVec, ← smul_neg,
            Dynamics.planarVec_neg, neg_zero]
        rw [hrefl0] at hw₂'S; rw [hreflS, smul_neg, ← neg_smul, neg_neg] at hw₂'0
        refine ⟨σ₂, hσ₂, ?_, ?_⟩
        · rw [hw₂'0, smul_smul]; rcases hσ₂ with rfl | rfl <;> simp
        · rw [hw₂'S, smul_smul]; rcases hσ₂ with rfl | rfl <;> simp
      · have hw0_v : w₁' 0 = Dynamics.planarVec 0 (2 * √2) := by
          rw [hw₁'0, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, mul_one]
        have hswap_v : Dynamics.planarSwap (w₁' 0) = Dynamics.planarVec (2 * √2) 0 := by
          rw [hw0_v, Dynamics.planarSwap_planarVec]
        have hrefl0 : Dynamics.planarReflX (w₁' 0) = -w₁' 0 := by
          rw [hw0_v, Dynamics.planarReflX_planarVec, Dynamics.planarVec_neg, neg_zero]
        have hreflS : Dynamics.planarReflX (w₁' S₁) = w₁' S₁ := by
          rw [hw₁'S, hswap_v, planarReflX_smul, Dynamics.planarReflX_planarVec, neg_zero]
        rw [hrefl0, smul_neg, ← neg_smul, neg_neg] at hw₂'S; rw [hreflS] at hw₂'0
        refine ⟨-σ₂, by rcases hσ₂ with rfl | rfl <;> simp, ?_, ?_⟩
        · rw [hw₂'0, smul_smul]; rcases hσ₂ with rfl | rfl <;> simp
        · rw [hw₂'S, smul_smul]; rcases hσ₂ with rfl | rfl <;> simp
    · have hvec : Dynamics.planarVec (Real.cos (2 * θ₁)) (Real.sin (2 * θ₁)) =
          Dynamics.planarVec 0 1 ∨
          Dynamics.planarVec (Real.cos (2 * θ₁)) (Real.sin (2 * θ₁)) =
          Dynamics.planarVec 0 (-1) := by
        rcases hdir₁ with h1 | h1
        · left; exact (tendsto_ejection_dir_angle hS₁_pos hw₁_cont hne₁ hw₁0
            (hdw₁ 0 (left_mem_Icc.mpr hS₁_pos.le)) hw₁'0 hpush_sq₁ h1).symm
        · right; exact (tendsto_ejection_dir_angle hS₁_pos hw₁_cont hne₁ hw₁0
            (hdw₁ 0 (left_mem_Icc.mpr hS₁_pos.le)) hw₁'0 hpush_sq₁ h1).symm
      have hθ_ax := axis_angles_of_vertical hθ₁ hvec
      obtain ⟨_, σ₁, hσ₁, _, hw₁'S, _⟩ := hillLeviCivita_time_rev_reflX_deriv hS₁_pos hS₁_pos
        hw₁_cont hw₁_cont hdw₁ hdw₁ hne₁ hne₁ hT₁_eq hT₁_eq
        (fun t ht ↦ (hq₁_push t ht).symm) (fun t ht ↦ (hq₁_push t ht).symm)
        ((isSymmetricXOrbit_def _ _).mp hx₁)
      obtain ⟨hS_eq, σ₂, hσ₂, _, hw₂'S, hw₂'0⟩ := hillLeviCivita_time_rev_swap_deriv
        hS₁_pos hS₂_pos hw₁_cont hw₂_cont hdw₁ hdw₂ hne₁ hne₂ hT₁_eq hT₂_eq
        (fun t ht ↦ (hq₁_push t ht).symm) (fun t ht ↦ (hq₂_push t ht).symm)
        ((areSymmetricYOrbits_def _ _ _ _).mp hy₁₂).2
      refine ⟨hS_eq, ?_⟩
      rcases hθ_ax with rfl | rfl
      · have hswap0 : Dynamics.planarSwap (w₁' 0) = w₁' 0 := by
          rw [hw₁'0, Dynamics.planarSwap_planarVec, Real.cos_pi_div_four, Real.sin_pi_div_four]
        have hrefl0 : Dynamics.planarReflX (w₁' 0) = Dynamics.planarVec
            (2 * √2 * Real.cos (Real.pi / 4)) (-(2 * √2 * Real.sin (Real.pi / 4))) := by
          rw [hw₁'0, Dynamics.planarReflX_planarVec]
        have hswapS : Dynamics.planarSwap (w₁' S₁) = -w₁' S₁ := by
          rw [hw₁'S, hrefl0, planarSwap_smul, Dynamics.planarSwap_planarVec, ← smul_neg,
            Dynamics.planarVec_neg, neg_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
        rw [hswap0] at hw₂'S; rw [hswapS, smul_neg, ← neg_smul, neg_neg] at hw₂'0
        refine ⟨σ₂, hσ₂, ?_, ?_⟩
        · rw [hw₂'0, smul_smul]; rcases hσ₂ with rfl | rfl <;> simp
        · rw [hw₂'S, smul_smul]; rcases hσ₂ with rfl | rfl <;> simp
      · have hcs : Real.cos (3 * Real.pi / 4) = -Real.sin (3 * Real.pi / 4) := by
          rw [show 3 * Real.pi / 4 = Real.pi / 4 + Real.pi / 2 by ring,
            Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_pi_div_four,
            Real.sin_pi_div_four]
        have hswap0 : Dynamics.planarSwap (w₁' 0) = -w₁' 0 := by
          rw [hw₁'0, Dynamics.planarSwap_planarVec, Dynamics.planarVec_neg, hcs, mul_neg, neg_neg]
        have hrefl0 : Dynamics.planarReflX (w₁' 0) = Dynamics.planarVec
            (2 * √2 * Real.cos (3 * Real.pi / 4)) (-(2 * √2 * Real.sin (3 * Real.pi / 4))) := by
          rw [hw₁'0, Dynamics.planarReflX_planarVec]
        have hswapS : Dynamics.planarSwap (w₁' S₁) = w₁' S₁ := by
          rw [hw₁'S, hrefl0, planarSwap_smul, Dynamics.planarSwap_planarVec, hcs, mul_neg]
        rw [hswap0, smul_neg, ← neg_smul, neg_neg] at hw₂'S; rw [hswapS] at hw₂'0
        refine ⟨-σ₂, by rcases hσ₂ with rfl | rfl <;> simp, ?_, ?_⟩
        · rw [hw₂'0, smul_smul]; rcases hσ₂ with rfl | rfl <;> simp
        · rw [hw₂'S, smul_smul]; rcases hσ₂ with rfl | rfl <;> simp
  rcases hglue_data with ⟨hS_eq, τ₁, hτ₁, hw₁'S_eq, hτw₂'S⟩
  have hdw₂_1 : ∀ s ∈ Icc 0 S₁, HasDerivWithinAt w₂ (w₂' s) (Icc 0 S₁) s := hS_eq ▸ hdw₂
  have hdw₂'_1 : ∀ s ∈ Icc 0 S₁, HasDerivWithinAt w₂'
      (Dynamics.hillLeviCivitaForce K (w₂ s) - (8 * ‖w₂ s‖ ^ 2) • Dynamics.planarJ (w₂' s))
      (Icc 0 S₁) s := hS_eq ▸ hdw₂'
  have hen₂_1 : ∀ s ∈ Icc 0 S₁, ‖w₂' s‖ ^ 2 = 8 * Dynamics.hillLeviCivitaEnergy K (w₂ s) :=
    hS_eq ▸ hen₂
  have hw₂S₁ : w₂ S₁ = 0 := hS_eq ▸ hw₂S
  obtain ⟨hd_s, hd'_s, hen_s⟩ := hillLeviCivita_smul_sign hτ₁ hdw₂_1 hdw₂'_1 hen₂_1
  let W : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ if s ≤ S₁ then w₁ s else τ₁ • w₂ (s - S₁)
  let W' : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ if s ≤ S₁ then w₁' s else τ₁ • w₂' (s - S₁)
  obtain ⟨hdW, hdW', henW⟩ := hillLeviCivita_glue_two hS₁_pos hS₁_pos hdw₁ hdw₁' hen₁
    hd_s hd'_s hen_s (by simp [hw₁S, hw₂0]) hw₁'S_eq
  have hW0 : W 0 = 0 := by dsimp only [W]; rw [ite_eq_left hS₁_pos.le, hw₁0]
  have hW2S : W (S₁ + S₁) = 0 := by
    dsimp only [W]; rw [ite_eq_right (not_le.mpr (by linarith)), add_sub_cancel_right, hw₂S₁,
      smul_zero]
  have hW'2S : W' (S₁ + S₁) = (-1 : ℝ) • W' 0 := by
    dsimp only [W']
    rw [ite_eq_right (not_le.mpr (by linarith)), add_sub_cancel_right, ite_eq_left hS₁_pos.le,
      neg_one_smul, hτw₂'S]
  obtain ⟨w_per, hsol_per, hper_block⟩ := hillLeviCivita_periodic_of_sign_match
    (add_pos hS₁_pos hS₁_pos) hdW hdW' henW hW0 hW2S (Or.inr rfl) hW'2S
  let Q : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ if t ≤ T then q₁ t else q₂ (t - T)
  let q_per : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Q (t - (⌊t / (2 * T)⌋ : ℝ) * (2 * T))
  have hQ_cont : ContinuousOn Q (Icc 0 (2 * T)) := by
    rw [two_mul]
    exact continuousOn_glue_two hT hT hqc₁ hqc₂ (hq₁T.trans hq₂0.symm)
  have hQ_end : Q (2 * T) = Q 0 := by
    dsimp only [Q]
    rw [ite_eq_right (not_le.mpr (by linarith)), ite_eq_left hT.le, two_mul, add_sub_cancel_right,
      hq₂T, hq₁0]
  have hper_shift : ∀ k : ℤ,
      (Even k ∧ EqOn (fun t ↦ q_per (t + (k : ℝ) * T)) q₁ (Icc 0 T)) ∨
        (Odd k ∧ EqOn (fun t ↦ q_per (t + (k : ℝ) * T)) q₂ (Icc 0 T)) := fun k ↦ by
    rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · refine Or.inl ⟨⟨j, rfl⟩, fun t ht ↦ ?_⟩
      rcases eq_or_lt_of_le ht.2 with ht_eq | hlt
      · rw [ht_eq]
        have hev := periodic_eval_shift_int (mul_pos zero_lt_two hT) Q j (t := T)
          ⟨hT.le, by linarith⟩
        have harg3 : T + (j : ℝ) * (2 * T) = T + ((j + j : ℤ) : ℝ) * T := by push_cast; ring
        have hQT : Q T = q₁ T := by dsimp only [Q]; rw [ite_eq_left le_rfl]
        dsimp only [q_per]; rw [← harg3, hev, hQT]
      · have hev := periodic_eval_shift_int (mul_pos zero_lt_two hT) Q j (t := t)
          ⟨ht.1, hlt.trans (by linarith)⟩
        have harg : t + (j : ℝ) * (2 * T) = t + ((j + j : ℤ) : ℝ) * T := by push_cast; ring
        have hQt : Q t = q₁ t := by dsimp only [Q]; rw [ite_eq_left hlt.le]
        dsimp only [q_per]; rw [← harg, hev, hQt]
    · refine Or.inr ⟨⟨j, rfl⟩, fun t ht ↦ ?_⟩
      rcases eq_or_lt_of_le ht.2 with ht_eq | hlt
      · rw [ht_eq]
        have h0 := periodic_eval_shift_int (mul_pos zero_lt_two hT) Q (j + 1)
          ⟨le_rfl, mul_pos zero_lt_two hT⟩
        have harg : (0 + ((j + 1 : ℤ) : ℝ) * (2 * T)) = T + ((2 * j + 1 : ℤ) : ℝ) * T := by
          push_cast; ring
        have hQ0 : Q 0 = q₂ T := by dsimp only [Q]; rw [ite_eq_left hT.le, hq₁0, hq₂T]
        dsimp only [q_per]; rw [← harg, h0, hQ0]
      · have hev := periodic_eval_shift_int (mul_pos zero_lt_two hT) Q j (t := t + T)
          ⟨by linarith [ht.1], by linarith⟩
        have harg : (t + T) + (j : ℝ) * (2 * T) = t + ((2 * j + 1 : ℤ) : ℝ) * T := by
          push_cast; ring
        have hQt : Q (t + T) = q₂ t := by
          by_cases h0 : t = 0
          · subst h0; dsimp only [Q]
            rw [ite_eq_left (add_le_of_nonpos_left le_rfl), zero_add, hq₁T, hq₂0]
          · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h0)
            dsimp only [Q]; rw [ite_eq_right (not_le.mpr (by linarith)), add_sub_cancel_right]
        dsimp only [q_per]; rw [← harg, hev, hQt]
  refine ⟨q_per, w_per, S₁, hS₁_pos, fun t ↦ periodic_shift_add (mul_pos zero_lt_two hT) Q t,
    continuous_periodic_of_Icc (mul_pos zero_lt_two hT) hQ_cont hQ_end, fun t ht ↦ ?_,
    fun t ht ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, hsol_per, fun k s hs ↦ ?_⟩
  · rcases hper_shift 0 with ⟨_, h0⟩ | ⟨hodd, _⟩
    · simpa using h0 ht
    · exact absurd hodd (by decide)
  · rcases hper_shift 1 with ⟨heven, _⟩ | ⟨_, h1⟩
    · exact absurd heven (by decide)
    · simpa [one_mul] using h1 ht
  · have harg : (k : ℝ) * T = 0 + (k : ℝ) * T := (zero_add _).symm
    rw [harg]
    rcases hper_shift k with ⟨_, hq⟩ | ⟨_, hq⟩
    · exact (hq (left_mem_Icc.mpr hT.le)).trans hq₁0
    · exact (hq (left_mem_Icc.mpr hT.le)).trans hq₂0
  · have hstep : ∀ (q_base : ℝ → EuclideanSpace ℝ (Fin 2)),
        Dynamics.IsHillSolutionOn (Ioo 0 T) q_base →
        EqOn (fun t ↦ q_per (t + (k : ℝ) * T)) q_base (Icc 0 T) →
        Dynamics.IsHillSolutionOn (Ioo ((k : ℝ) * T) (((k + 1 : ℤ) : ℝ) * T)) q_per := by
      intro q_base hsol_b hbase
      have hev : EqOn q_per (fun t ↦ q_base (t - (k : ℝ) * T))
          (Ioo ((k : ℝ) * T) (((k + 1 : ℤ) : ℝ) * T)) := fun t ht ↦ by
        have hmem : t - (k : ℝ) * T ∈ Icc 0 T :=
          ⟨by linarith [ht.1], by push_cast at ht; linarith [ht.2]⟩
        simpa [sub_add_cancel] using hbase hmem
      have hs := isHillSolutionOn_shift_Ioo (c := (k : ℝ) * T) hsol_b
      rw [zero_add, show T + (k : ℝ) * T = ((k + 1 : ℤ) : ℝ) * T by push_cast; ring] at hs
      rw [Dynamics.isHillSolutionOn_def] at hs ⊢
      rcases hs with ⟨hne_s, q', hdq', hdv'⟩
      refine ⟨fun t ht ↦ by rw [hev ht]; exact hne_s t ht, q', fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · exact (hdq' t ht).congr_of_eventuallyEq
          (eventually_nhdsWithin_of_forall fun u hu ↦ hev hu) (hev ht)
      · rw [hev ht]; exact hdv' t ht
    rcases hper_shift k with ⟨_, hq⟩ | ⟨_, hq⟩
    · exact hstep q₁ hsolq₁ hq
    · exact hstep q₂ hsolq₂ hq
  · rcases hper_shift k with ⟨_, hq⟩ | ⟨_, hq⟩
    · exact isHill_nEC_Orbit_congr_eqOn horb₁ hq
    · exact isHill_nEC_Orbit_congr_eqOn horb₂ hq
  · have hstep_w : ∀ (w_base q_base : ℝ → EuclideanSpace ℝ (Fin 2)),
        ContinuousOn w_base (Icc 0 S₁) → (∀ u ∈ Ioo 0 S₁, w_base u ≠ 0) →
        Dynamics.leviCivitaPushTime w_base S₁ = T →
        (∀ u ∈ Icc 0 S₁, q_base (Dynamics.leviCivitaPushTime w_base u) =
          Dynamics.leviCivitaSq (w_base u)) →
        EqOn (fun t ↦ q_per (t + (k : ℝ) * T)) q_base (Icc 0 T) →
        (∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ u ∈ Icc 0 S₁, w_per (u + (k : ℝ) * S₁) = ε • w_base u) →
        Dynamics.leviCivitaSq (w_per (s + (k : ℝ) * S₁)) =
          q_per (Dynamics.leviCivitaPushTime
            (fun u ↦ w_per (u + (k : ℝ) * S₁)) s + (k : ℝ) * T) := by
      intro w_base q_base hw_b hne_b hT_b hpush_b hbase ⟨ε, hε, hblock⟩
      have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
      have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
      have hsq : Dynamics.leviCivitaSq (w_per (s + (k : ℝ) * S₁)) =
          Dynamics.leviCivitaSq (w_base s) := by
        rw [hblock s hs, Dynamics.leviCivitaSq_smul, hε_sq, one_smul]
      have hpush_shift : Dynamics.leviCivitaPushTime (fun u ↦ w_per (u + (k : ℝ) * S₁)) s =
          Dynamics.leviCivitaPushTime w_base s := by
        rw [Dynamics.leviCivitaPushTime_def, Dynamics.leviCivitaPushTime_def,
          Dynamics.sundmanTime_def, Dynamics.sundmanTime_def]
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [uIcc_of_le hs.1] at hu
        rw [hblock u ⟨hu.1, hu.2.trans hs.2⟩, norm_smul, Real.norm_eq_abs, hε_abs, one_mul]
      rw [hsq, hpush_shift, ← hpush_b s hs]
      exact (hbase (leviCivitaPushTime_mem_Icc hS₁_pos hw_b hne_b hT_b hs)).symm
    rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · obtain ⟨ε, hε, hj⟩ := hper_block j
      have hw_block : ∀ u ∈ Icc 0 S₁, w_per (u + ((j + j : ℤ) : ℝ) * S₁) = ε • w₁ u := fun u hu ↦ by
        have harg : u + ((j + j : ℤ) : ℝ) * S₁ = u + (j : ℝ) * (S₁ + S₁) := by push_cast; ring
        rw [harg, hj u ⟨hu.1, hu.2.trans (by linarith)⟩]; simp only [ite_eq_left hu.2]
      have hq_block : EqOn (fun t ↦ q_per (t + ((j + j : ℤ) : ℝ) * T)) q₁ (Icc 0 T) := by
        rcases hper_shift (j + j) with ⟨_, hq⟩ | ⟨hodd, _⟩
        · exact hq
        · exfalso; obtain ⟨m, hm⟩ := hodd; omega
      exact hstep_w w₁ q₁ hw₁_cont hne₁ hT₁_eq hpush_sq₁ hq_block ⟨ε, hε, hw_block⟩
    · obtain ⟨ε, hε, hj⟩ := hper_block j
      have hw_block : ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧
          ∀ u ∈ Icc 0 S₁, w_per (u + ((2 * j + 1 : ℤ) : ℝ) * S₁) = δ • w₂ u := by
        refine ⟨ε * τ₁, by rcases hε with rfl | rfl <;> rcases hτ₁ with rfl | rfl <;> simp,
          fun u hu ↦ ?_⟩
        have harg : u + ((2 * j + 1 : ℤ) : ℝ) * S₁ = (u + S₁) + (j : ℝ) * (S₁ + S₁) := by
          push_cast; ring
        have hite : (if u + S₁ ≤ S₁ then w₁ (u + S₁) else τ₁ • w₂ (u + S₁ - S₁)) =
            τ₁ • w₂ u := by
          by_cases h0 : u = 0
          · subst h0
            rw [ite_eq_left (add_le_of_nonpos_left le_rfl), zero_add, hw₁S, hw₂0, smul_zero]
          · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm h0)
            rw [ite_eq_right (not_le.mpr (by linarith)), add_sub_cancel_right]
        rw [harg, hj (u + S₁) ⟨by linarith [hu.1], by linarith [hu.2]⟩, hite, smul_smul]
      have hq_block : EqOn (fun t ↦ q_per (t + ((2 * j + 1 : ℤ) : ℝ) * T)) q₂ (Icc 0 T) := by
        rcases hper_shift (2 * j + 1) with ⟨heven, _⟩ | ⟨_, hq⟩
        · exfalso; obtain ⟨m, hm⟩ := heven; omega
        · exact hq
      have hT₂_eq' : Dynamics.leviCivitaPushTime w₂ S₁ = T := hS_eq ▸ hT₂_eq
      have hpush_sq₂' : ∀ u ∈ Icc 0 S₁,
          q₂ (Dynamics.leviCivitaPushTime w₂ u) = Dynamics.leviCivitaSq (w₂ u) := hS_eq ▸ hpush_sq₂
      exact hstep_w w₂ q₂ (hS_eq ▸ hw₂_cont) (hS_eq ▸ hne₂) hT₂_eq' hpush_sq₂' hq_block hw_block

end

end Papers.arxiv_2203_02950
