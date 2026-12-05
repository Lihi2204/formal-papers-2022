module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Bochacik, "A note on the
   probabilistic stability of randomized Taylor schemes", arXiv:2205.10908,
   https://arxiv.org/abs/2205.10908, DOI: https://doi.org/10.1553/etna_vol58s101. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10908.Counterexamples
public import Papers.arxiv_2205_10908.AsRegionCertsLeft
public import Papers.arxiv_2205_10908.AsRegionCertsBot

/-!
# Topological Disconnectedness of Higher-Order Stability Regions

Formalizes Remark `\label{remark:connect}` of Tomasz Bochacik, *A note on the probabilistic
stability of randomized Taylor schemes* (`arXiv:2205.10908`), proving that for $r = 4$ (and hence
for general $r \in \mathbb{N}$), both the deterministic reference region $\mathcal{R}^r_{ref}$
and the asymptotic stability region $\mathcal{R}^r_{AS}$ are disconnected in $\mathbb{C}$.

## Main declarations

- `not_isConnected_refRegion_four`, `not_isConnected_refRegion`: disconnectedness of
  $\mathcal{R}^4_{ref}$ separating $z_1 = 0.75 + 3.5i$ and $z_2 = -0.25 + 2.5i$ via an open
  $L^\infty$-square around $z_1$.
- `not_isConnected_asRegion_four`, `not_isConnected_asRegion`: disconnectedness of
  $\mathcal{R}^4_{AS}$ separating $z_3 = -0.5 + 2i$ and $z_4 = 0.25 + 3.25i$ via an L-shaped
  open neighborhood of $z_4$.
- `erratum_remark_connect_fourth_power`: exact evaluation of `hatF 4 z ^ 2` and `hatF 4 z ^ 4` at
  $z_1$, $z_2$, and $(z_1 + z_2)/2$, witnessing that the fractions stated in
  `\label{remark:connect}` are fourth powers rather than squares, together with
  `z1, z2 ∈ refRegion 4` and `(z1 + z2) / 2 ∉ refRegion 4`.
- `erratum_remark_connect_z4_not_mem_refRegion`: disproof of the literal variable-label slip
  "$z_3, z_4 \in \mathcal{R}^4_{ref}$", showing `1 < hatF 4 z4 ^ 2` and `z4 ∉ refRegion 4`.
- `midpoint_z3_z4_not_mem_asRegion_four`: midpoint witness `0 < G 4 ((z3 + z4) / 2)` and
  `(z3 + z4) / 2 ∉ asRegion 4` for $z_3 = -0.5 + 2i$ and $z_4 = 0.25 + 3.25i$.

## Source correspondence

- `AAM.tex` (`\label{sec:main}`, `\label{remark:connect}`):
  `not_isConnected_refRegion_four`, `not_isConnected_refRegion`,
  `not_isConnected_asRegion_four`, `not_isConnected_asRegion`,
  `erratum_remark_connect_fourth_power`, `erratum_remark_connect_z4_not_mem_refRegion`,
  `midpoint_z3_z4_not_mem_asRegion_four`.

## Formalization notes

- In `\label{remark:connect}` (lines 453–456), the exact rational fractions given for
  $\lvert \sum_{j=0}^6 z^j / j! \rvert^2$ at $z_1 = 0.75 + 3.5i$, $z_2 = -0.25 + 2.5i$, and
  $(z_1 + z_2)/2 = 0.25 + 3i$ are in fact the fourth powers
  $\lvert \sum_{j=0}^6 z^j / j! \rvert^4$ (`erratum_remark_connect_fourth_power`). The qualitative
  inequalities $< 1$, $< 1$, $> 1$ and the membership conclusions for $z_1, z_2, (z_1+z_2)/2$
  nevertheless hold.
- In `\label{remark:connect}` (line 457), `$z_3, z_4$` is written in place of `$z_1, z_2$`
  (defined in line 451) when concluding disconnectedness of $\mathcal{R}^4_{ref}$; for the actual
  $z_4 = 0.25 + 3.25i$ of line 459, `erratum_remark_connect_z4_not_mem_refRegion` proves
  `1 < hatF 4 z4 ^ 2` and `z4 ∉ refRegion 4`.
-/

@[expose] public section

namespace Papers.arxiv_2205_10908

open MeasureTheory Filter Complex
open scoped Topology Interval

/-! ### 1. Disconnectedness of `refRegion 4` -/

private lemma expTaylorPoly_sub_norm_le {K : ℕ} {z w : ℂ} {R : ℝ}
    (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) :
    ‖Dahlquist.expTaylorPoly K z - Dahlquist.expTaylorPoly K w‖ ≤
      ‖z - w‖ * ∑ j ∈ Finset.range (K + 1), (j : ℝ) * R ^ (j - 1) / (j.factorial : ℝ) := by
  rw [Dahlquist.expTaylorPoly_def]
  dsimp only
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  cases j with
  | zero => simp
  | succ j =>
    have hpow_sub : ∀ m : ℕ, z ^ (m + 1) - w ^ (m + 1) =
        (z - w) * ∑ k ∈ Finset.range (m + 1), z ^ (m - k) * w ^ k := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
        have hsplit : ∑ k ∈ Finset.range (m + 1), z ^ (m + 1 - k) * w ^ k =
            z * ∑ k ∈ Finset.range (m + 1), z ^ (m - k) * w ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hexp : m + 1 - k = (m - k) + 1 := by omega
          rw [hexp, pow_succ']
          ring
        rw [hsplit, mul_add, ← mul_assoc, mul_comm (z - w) z, mul_assoc, ← ih]
        ring
    have hsum_le :
        ‖∑ k ∈ Finset.range (j + 1), z ^ (j - k) * w ^ k‖ ≤ ((j + 1 : ℕ) : ℝ) * R ^ j := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ k ∈ Finset.range (j + 1), ‖z ^ (j - k) * w ^ k‖
          ≤ ∑ _ ∈ Finset.range (j + 1), R ^ j := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_le : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [norm_mul, norm_pow, norm_pow]
            calc ‖z‖ ^ (j - k) * ‖w‖ ^ k
                ≤ R ^ (j - k) * R ^ k :=
                  mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz _)
                    (pow_le_pow_left₀ (norm_nonneg _) hw _) (pow_nonneg (norm_nonneg _) _)
                    (pow_nonneg ((norm_nonneg z).trans hz) _)
              _ = R ^ (j - k + k) := (pow_add R (j - k) k).symm
              _ = R ^ j := by congr 1; omega
        _ = ((j + 1 : ℕ) : ℝ) * R ^ j := by simp
    have hdiv :
        z ^ (j + 1) / (((j + 1).factorial : ℂ)) - w ^ (j + 1) / (((j + 1).factorial : ℂ)) =
          (z ^ (j + 1) - w ^ (j + 1)) / (((j + 1).factorial : ℂ)) := by ring
    rw [hdiv, norm_div, Complex.norm_natCast, hpow_sub j, norm_mul, Nat.add_sub_cancel]
    calc ‖z - w‖ * ‖∑ k ∈ Finset.range (j + 1), z ^ (j - k) * w ^ k‖ /
          (((j + 1).factorial : ℝ))
        ≤ ‖z - w‖ * (((j + 1 : ℕ) : ℝ) * R ^ j) / (((j + 1).factorial : ℝ)) := by gcongr
      _ = ‖z - w‖ * (((j + 1 : ℕ) : ℝ) * R ^ j / (((j + 1).factorial : ℝ))) := by ring

private def checkHatFEdgeAux (px0 py0 dx dy : ℚ) (M : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let s : ℚ := (2 * (k : ℚ) + 1) / (2 * (M : ℚ))
    let p : ℚ × ℚ := (px0 + s * dx, py0 + s * dy)
    let eta : ℚ := (|dx| + |dy|) / (2 * (M : ℚ))
    let err : ℚ := 54 * eta
    decide (1 + err < 10) && decide ((1 + err) ^ 2 < hatFSqQ 4 p) &&
      checkHatFEdgeAux px0 py0 dx dy M k

private lemma checkHatFEdgeAux_zero (px0 py0 dx dy : ℚ) (M : ℕ) :
    checkHatFEdgeAux px0 py0 dx dy M 0 = true := rfl

private lemma checkHatFEdgeAux_succ (px0 py0 dx dy : ℚ) (M k : ℕ) :
    checkHatFEdgeAux px0 py0 dx dy M (k + 1) =
      (let s : ℚ := (2 * (k : ℚ) + 1) / (2 * (M : ℚ))
       let p : ℚ × ℚ := (px0 + s * dx, py0 + s * dy)
       let eta : ℚ := (|dx| + |dy|) / (2 * (M : ℚ))
       let err : ℚ := 54 * eta
       decide (1 + err < 10) && decide ((1 + err) ^ 2 < hatFSqQ 4 p) &&
         checkHatFEdgeAux px0 py0 dx dy M k) := rfl

private lemma checkHatFEdgeAux_spec {px0 py0 dx dy : ℚ} {M : ℕ} :
    ∀ {n : ℕ}, checkHatFEdgeAux px0 py0 dx dy M n = true →
      ∀ k < n,
        let s : ℚ := (2 * (k : ℚ) + 1) / (2 * (M : ℚ))
        let p : ℚ × ℚ := (px0 + s * dx, py0 + s * dy)
        let eta : ℚ := (|dx| + |dy|) / (2 * (M : ℚ))
        let err : ℚ := 54 * eta
        1 + err < 10 ∧ (1 + err) ^ 2 < hatFSqQ 4 p
  | 0, _, _, hk => (Nat.not_lt_zero _ hk).elim
  | n + 1, hcert, k, hk => by
    rw [checkHatFEdgeAux_succ, Bool.and_eq_true, Bool.and_eq_true,
      decide_eq_true_iff, decide_eq_true_iff] at hcert
    rcases hcert with ⟨⟨h1, h2⟩, hrest⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact checkHatFEdgeAux_spec hrest k hlt
    · exact ⟨h1, h2⟩

private lemma hatF_four_ge_one_on_segment {px0 py0 dx dy : ℚ} {M : ℕ} (hM : 0 < M)
    (hbox : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖ofRatPair (px0, py0) + (s : ℂ) * ofRatPair (dx, dy)‖ ≤ (17 / 4 : ℝ))
    (hcert : checkHatFEdgeAux px0 py0 dx dy M M = true) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1,
      1 ≤ hatF 4 (ofRatPair (px0, py0) + (s : ℂ) * ofRatPair (dx, dy)) := by
  intro s hs
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let k : ℕ := min (M - 1) (Nat.floor (s * (M : ℝ)))
  have hk_lt : k < M := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hM one_pos)
  have hstep := checkHatFEdgeAux_spec hcert k hk_lt
  let sk : ℚ := (2 * (k : ℚ) + 1) / (2 * (M : ℚ))
  let p : ℚ × ℚ := (px0 + sk * dx, py0 + sk * dy)
  have hs_diff : |s - (sk : ℝ)| ≤ 1 / (2 * (M : ℝ)) := by
    have hk_le_floor : (k : ℝ) ≤ s * (M : ℝ) := by
      rcases le_min_iff.mp (le_rfl : k ≤ k) with ⟨_, h2⟩
      exact (Nat.cast_le.mpr h2).trans (Nat.floor_le (mul_nonneg hs.1 hM_pos.le))
    have h_upper : s * (M : ℝ) ≤ (k : ℝ) + 1 := by
      by_cases htop : M - 1 ≤ Nat.floor (s * (M : ℝ))
      · have hk_eq : k = M - 1 := min_eq_left htop
        have hM1 : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast Nat.sub_add_cancel hM
        rw [hk_eq, hM1]
        nlinarith [hs.2]
      · push Not at htop
        have hk_eq : k = Nat.floor (s * (M : ℝ)) := min_eq_right htop.le
        rw [hk_eq]
        exact (Nat.lt_floor_add_one _).le
    rw [abs_sub_le_iff]
    have hsk_real : (sk : ℝ) = (2 * (k : ℝ) + 1) / (2 * (M : ℝ)) := by
      dsimp [sk]; push_cast; rfl
    rw [hsk_real]
    constructor
    · rw [sub_le_iff_le_add']
      have h1 :
          (2 * (k : ℝ) + 1) / (2 * (M : ℝ)) + 1 / (2 * (M : ℝ)) = ((k : ℝ) + 1) / (M : ℝ) := by
        field_simp [hM_pos.ne']; ring
      rw [h1]
      exact (le_div_iff₀ hM_pos).mpr h_upper
    · rw [sub_le_iff_le_add']
      have h2 : 1 / (2 * (M : ℝ)) + s = (2 * (s * (M : ℝ)) + 1) / (2 * (M : ℝ)) := by
        field_simp [hM_pos.ne']; ring
      rw [add_comm s _, h2]
      gcongr
  let z : ℂ := ofRatPair (px0, py0) + (s : ℂ) * ofRatPair (dx, dy)
  have hp_eq : ofRatPair p = ofRatPair (px0, py0) + ((sk : ℝ) : ℂ) * ofRatPair (dx, dy) := by
    apply Complex.ext <;> simp [p, ofRatPair_def]
  have hz_diff : ‖z - ofRatPair p‖ ≤ (((|dx| + |dy|) / (2 * (M : ℚ)) : ℚ) : ℝ) := by
    have hsub : z - ofRatPair p = ((s - (sk : ℝ) : ℝ) : ℂ) * ofRatPair (dx, dy) := by
      rw [hp_eq]; dsimp [z]; push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real]
    have hd_norm : ‖ofRatPair (dx, dy)‖ ≤ ((|dx| + |dy| : ℚ) : ℝ) := by
      rw [ofRatPair_def]
      calc ‖(dx : ℂ) + (dy : ℂ) * Complex.I‖
          ≤ ‖(dx : ℂ)‖ + ‖(dy : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |(dx : ℝ)| + |(dy : ℝ)| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_ratCast, Complex.norm_ratCast]
        _ = ((|dx| + |dy| : ℚ) : ℝ) := by push_cast; rfl
    have hcast : (((|dx| + |dy|) / (2 * (M : ℚ)) : ℚ) : ℝ) =
        (1 / (2 * (M : ℝ))) * ((|dx| + |dy| : ℚ) : ℝ) := by
      push_cast; ring
    rw [hcast]
    exact mul_le_mul hs_diff hd_norm (norm_nonneg _) (by positivity)
  have hp_box : ‖ofRatPair p‖ ≤ (17 / 4 : ℝ) := by
    rw [hp_eq]
    have hsk0 : (0 : ℝ) ≤ (sk : ℝ) := by dsimp [sk]; positivity
    have hsk1 : (sk : ℝ) ≤ 1 := by
      dsimp [sk]; push_cast
      rw [div_le_one (by positivity)]
      have hk1 : (k : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hk_lt
      linarith
    exact hbox (sk : ℝ) ⟨hsk0, hsk1⟩
  have hlip : |hatF 4 z - hatF 4 (ofRatPair p)| ≤
      (((54 : ℚ) * ((|dx| + |dy|) / (2 * (M : ℚ))) : ℚ) : ℝ) := by
    have htri := abs_norm_sub_norm_le (Dahlquist.expTaylorPoly 6 z)
      (Dahlquist.expTaylorPoly 6 (ofRatPair p))
    have hpoly := expTaylorPoly_sub_norm_le (K := 6) (hbox s hs) hp_box
    have hsum_num : ∑ j ∈ Finset.range 7, (j : ℝ) * (17 / 4 : ℝ) ^ (j - 1) / (j.factorial : ℝ) ≤
        (54 : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
    have hprod : ‖z - ofRatPair p‖ *
        ∑ j ∈ Finset.range 7, (j : ℝ) * (17 / 4 : ℝ) ^ (j - 1) / (j.factorial : ℝ) ≤
        (((54 : ℚ) * ((|dx| + |dy|) / (2 * (M : ℚ))) : ℚ) : ℝ) := by
      have hcast : (((54 : ℚ) * ((|dx| + |dy|) / (2 * (M : ℚ))) : ℚ) : ℝ) =
          (((|dx| + |dy|) / (2 * (M : ℚ)) : ℚ) : ℝ) * 54 := by
        push_cast; ring
      rw [hcast]
      exact mul_le_mul hz_diff hsum_num (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
    rw [hatF_def, hatF_def]
    exact htri.trans (hpoly.trans hprod)
  have hp_sq : (((1 + 54 * ((|dx| + |dy|) / (2 * (M : ℚ))) : ℚ) : ℝ)) ^ 2 <
      hatF 4 (ofRatPair p) ^ 2 := by
    rw [hatF_sq_eq_hatFSqQ]
    dsimp [p, sk]
    exact_mod_cast hstep.2
  have hp_gt : ((1 + 54 * ((|dx| + |dy|) / (2 * (M : ℚ))) : ℚ) : ℝ) ≤ hatF 4 (ofRatPair p) := by
    nlinarith [hatF_nonneg 4 (ofRatPair p)]
  rw [abs_sub_le_iff] at hlip
  push_cast at hp_gt hlip
  linarith

private theorem hcert_ref0a : checkHatFEdgeAux (5 / 4) 3 0 (1 / 2) 50 50 = true := by
  norm_num [checkHatFEdgeAux_zero, checkHatFEdgeAux_succ, hatFSqQ_def, expTaylorQ_zero,
    expTaylorQ_succ, cpowQ_zero, cpowQ_succ, cmulQ_def, caddQ_def]

private theorem hcert_ref0b : checkHatFEdgeAux (5 / 4) (7 / 2) 0 (1 / 2) 50 50 = true := by
  norm_num [checkHatFEdgeAux_zero, checkHatFEdgeAux_succ, hatFSqQ_def, expTaylorQ_zero,
    expTaylorQ_succ, cpowQ_zero, cpowQ_succ, cmulQ_def, caddQ_def]

private theorem hcert_ref1a : checkHatFEdgeAux (1 / 4) 3 0 (1 / 2) 50 50 = true := by
  norm_num [checkHatFEdgeAux_zero, checkHatFEdgeAux_succ, hatFSqQ_def, expTaylorQ_zero,
    expTaylorQ_succ, cpowQ_zero, cpowQ_succ, cmulQ_def, caddQ_def]

private theorem hcert_ref1b : checkHatFEdgeAux (1 / 4) (7 / 2) 0 (1 / 2) 50 50 = true := by
  norm_num [checkHatFEdgeAux_zero, checkHatFEdgeAux_succ, hatFSqQ_def, expTaylorQ_zero,
    expTaylorQ_succ, cpowQ_zero, cpowQ_succ, cmulQ_def, caddQ_def]

private theorem hcert_ref2a : checkHatFEdgeAux (1 / 4) 4 (1 / 2) 0 50 50 = true := by
  norm_num [checkHatFEdgeAux_zero, checkHatFEdgeAux_succ, hatFSqQ_def, expTaylorQ_zero,
    expTaylorQ_succ, cpowQ_zero, cpowQ_succ, cmulQ_def, caddQ_def]

private theorem hcert_ref2b : checkHatFEdgeAux (3 / 4) 4 (1 / 2) 0 50 50 = true := by
  norm_num [checkHatFEdgeAux_zero, checkHatFEdgeAux_succ, hatFSqQ_def, expTaylorQ_zero,
    expTaylorQ_succ, cpowQ_zero, cpowQ_succ, cmulQ_def, caddQ_def]

private theorem hcert_ref3a : checkHatFEdgeAux (1 / 4) 3 (1 / 2) 0 50 50 = true := by
  norm_num [checkHatFEdgeAux_zero, checkHatFEdgeAux_succ, hatFSqQ_def, expTaylorQ_zero,
    expTaylorQ_succ, cpowQ_zero, cpowQ_succ, cmulQ_def, caddQ_def]

private theorem hcert_ref3b : checkHatFEdgeAux (3 / 4) 3 (1 / 2) 0 50 50 = true := by
  norm_num [checkHatFEdgeAux_zero, checkHatFEdgeAux_succ, hatFSqQ_def, expTaylorQ_zero,
    expTaylorQ_succ, cpowQ_zero, cpowQ_succ, cmulQ_def, caddQ_def]

/-- Counterexample (`\label{remark:connect}`, first part): `refRegion 4` is disconnected (and
in particular non-convex), witnessed by `z_1 = 0.75 + 3.5i` and `z_2 = -0.25 + 2.5i` separated by
the open square `|z.re - 3/4| < 1/2 ∧ |z.im - 7/2| < 1/2`. -/
theorem not_isConnected_refRegion_four : ¬ IsConnected (refRegion 4) := by
  rintro ⟨_, hpre⟩
  let z1 : ℂ := ofRatPair (3 / 4, 7 / 2)
  let z2 : ℂ := ofRatPair (-1 / 4, 5 / 2)
  have hz1_sq : hatF 4 z1 ^ 2 < 1 := by
    rw [hatF_sq_eq_hatFSqQ]
    norm_num [hatFSqQ_def, expTaylorQ_zero, expTaylorQ_succ, cpowQ_zero, cpowQ_succ,
      cmulQ_def, caddQ_def]
  have hz2_sq : hatF 4 z2 ^ 2 < 1 := by
    rw [hatF_sq_eq_hatFSqQ]
    norm_num [hatFSqQ_def, expTaylorQ_zero, expTaylorQ_succ, cpowQ_zero, cpowQ_succ,
      cmulQ_def, caddQ_def]
  have hz1_mem : z1 ∈ refRegion 4 := by
    rw [mem_refRegion_iff]; nlinarith [hatF_nonneg 4 z1]
  have hz2_mem : z2 ∈ refRegion 4 := by
    rw [mem_refRegion_iff]; nlinarith [hatF_nonneg 4 z2]
  let U : Set ℂ := {z : ℂ | |z.re - 3 / 4| < 1 / 2 ∧ |z.im - 7 / 2| < 1 / 2}
  let V : Set ℂ := {z : ℂ | 1 / 2 < |z.re - 3 / 4| ∨ 1 / 2 < |z.im - 7 / 2|}
  have hU_open : IsOpen U :=
    (isOpen_lt ((Complex.continuous_re.sub continuous_const).abs) continuous_const).inter
      (isOpen_lt ((Complex.continuous_im.sub continuous_const).abs) continuous_const)
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const ((Complex.continuous_re.sub continuous_const).abs)).union
      (isOpen_lt continuous_const ((Complex.continuous_im.sub continuous_const).abs))
  have hbox_norm {px0 py0 dx dy : ℚ} (hx0 : |px0 - 3 / 4| ≤ 1 / 2) (hy0 : |py0 - 7 / 2| ≤ 1 / 2)
      (hx1 : |px0 + dx - 3 / 4| ≤ 1 / 2) (hy1 : |py0 + dy - 7 / 2| ≤ 1 / 2)
      (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      ‖ofRatPair (px0, py0) + (s : ℂ) * ofRatPair (dx, dy)‖ ≤ (17 / 4 : ℝ) := by
    let w : ℂ := ofRatPair (px0, py0) + (s : ℂ) * ofRatPair (dx, dy)
    have hw_re : w.re = (1 - s) * (px0 : ℝ) + s * ((px0 : ℝ) + (dx : ℝ)) := by
      simp [w, ofRatPair_def]; ring
    have hw_im : w.im = (1 - s) * (py0 : ℝ) + s * ((py0 : ℝ) + (dy : ℝ)) := by
      simp [w, ofRatPair_def]; ring
    have hx0' : |(px0 : ℝ) - 3 / 4| ≤ 1 / 2 := by
      have h : ((|px0 - 3 / 4| : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hx0
      simpa using h
    have hy0' : |(py0 : ℝ) - 7 / 2| ≤ 1 / 2 := by
      have h : ((|py0 - 7 / 2| : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hy0
      simpa using h
    have hx1' : |(px0 : ℝ) + (dx : ℝ) - 3 / 4| ≤ 1 / 2 := by
      have h : ((|px0 + dx - 3 / 4| : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hx1
      simpa using h
    have hy1' : |(py0 : ℝ) + (dy : ℝ) - 7 / 2| ≤ 1 / 2 := by
      have h : ((|py0 + dy - 7 / 2| : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hy1
      simpa using h
    have hre_b : |w.re| ≤ 5 / 4 := by
      rw [abs_le] at hx0' hx1' ⊢
      constructor <;> nlinarith [hs.1, hs.2]
    have him_b : |w.im| ≤ 4 := by
      rw [abs_le] at hy0' hy1' ⊢
      constructor <;> nlinarith [hs.1, hs.2]
    have hsq : ‖w‖ ^ 2 ≤ (17 / 4 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      rw [← sq, ← sq, ← sq_abs w.re, ← sq_abs w.im]
      nlinarith [abs_nonneg w.re, abs_nonneg w.im]
    nlinarith [norm_nonneg w]
  have hedge0a : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      1 ≤ hatF 4 (ofRatPair (5 / 4, 3) + (s : ℂ) * ofRatPair (0, 1 / 2)) :=
    hatF_four_ge_one_on_segment (by norm_num : 0 < 50)
      (hbox_norm (by norm_num) (by norm_num) (by norm_num) (by norm_num)) hcert_ref0a
  have hedge0b : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      1 ≤ hatF 4 (ofRatPair (5 / 4, 7 / 2) + (s : ℂ) * ofRatPair (0, 1 / 2)) :=
    hatF_four_ge_one_on_segment (by norm_num : 0 < 50)
      (hbox_norm (by norm_num) (by norm_num) (by norm_num) (by norm_num)) hcert_ref0b
  have hedge1a : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      1 ≤ hatF 4 (ofRatPair (1 / 4, 3) + (s : ℂ) * ofRatPair (0, 1 / 2)) :=
    hatF_four_ge_one_on_segment (by norm_num : 0 < 50)
      (hbox_norm (by norm_num) (by norm_num) (by norm_num) (by norm_num)) hcert_ref1a
  have hedge1b : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      1 ≤ hatF 4 (ofRatPair (1 / 4, 7 / 2) + (s : ℂ) * ofRatPair (0, 1 / 2)) :=
    hatF_four_ge_one_on_segment (by norm_num : 0 < 50)
      (hbox_norm (by norm_num) (by norm_num) (by norm_num) (by norm_num)) hcert_ref1b
  have hedge2a : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      1 ≤ hatF 4 (ofRatPair (1 / 4, 4) + (s : ℂ) * ofRatPair (1 / 2, 0)) :=
    hatF_four_ge_one_on_segment (by norm_num : 0 < 50)
      (hbox_norm (by norm_num) (by norm_num) (by norm_num) (by norm_num)) hcert_ref2a
  have hedge2b : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      1 ≤ hatF 4 (ofRatPair (3 / 4, 4) + (s : ℂ) * ofRatPair (1 / 2, 0)) :=
    hatF_four_ge_one_on_segment (by norm_num : 0 < 50)
      (hbox_norm (by norm_num) (by norm_num) (by norm_num) (by norm_num)) hcert_ref2b
  have hedge3a : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      1 ≤ hatF 4 (ofRatPair (1 / 4, 3) + (s : ℂ) * ofRatPair (1 / 2, 0)) :=
    hatF_four_ge_one_on_segment (by norm_num : 0 < 50)
      (hbox_norm (by norm_num) (by norm_num) (by norm_num) (by norm_num)) hcert_ref3a
  have hedge3b : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      1 ≤ hatF 4 (ofRatPair (3 / 4, 3) + (s : ℂ) * ofRatPair (1 / 2, 0)) :=
    hatF_four_ge_one_on_segment (by norm_num : 0 < 50)
      (hbox_norm (by norm_num) (by norm_num) (by norm_num) (by norm_num)) hcert_ref3b
  have hsub : refRegion 4 ⊆ U ∪ V := by
    intro z hz
    by_cases hU : z ∈ U
    · exact Or.inl hU
    · by_cases hV : z ∈ V
      · exact Or.inr hV
      · exfalso
        simp only [U, V, Set.mem_ofPred_eq, not_and_or, not_or, not_lt] at hU hV
        rw [mem_refRegion_iff] at hz
        rcases hU with hre_ge | him_ge
        · have hre_eq : |z.re - 3 / 4| = 1 / 2 := le_antisymm hV.1 hre_ge
          have him_bound : 3 ≤ z.im ∧ z.im ≤ 4 := by
            have h := abs_le.mp hV.2; constructor <;> linarith [h.1, h.2]
          rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp hre_eq with hpos | hneg
          · by_cases hy_half : z.im ≤ 7 / 2
            · let s : ℝ := 2 * (z.im - 3)
              have hs : s ∈ Set.Icc (0 : ℝ) 1 := by
                dsimp [s]; constructor <;> linarith [him_bound.1]
              have hz_eq : z = ofRatPair (5 / 4, 3) + (s : ℂ) * ofRatPair (0, 1 / 2) := by
                apply Complex.ext <;> simp [s, ofRatPair_def] <;> linarith
              rw [hz_eq] at hz; linarith [hedge0a s hs]
            · push Not at hy_half
              let s : ℝ := 2 * (z.im - 7 / 2)
              have hs : s ∈ Set.Icc (0 : ℝ) 1 := by
                dsimp [s]; constructor <;> linarith [him_bound.2]
              have hz_eq : z = ofRatPair (5 / 4, 7 / 2) + (s : ℂ) * ofRatPair (0, 1 / 2) := by
                apply Complex.ext <;> simp [s, ofRatPair_def] <;> linarith
              rw [hz_eq] at hz; linarith [hedge0b s hs]
          · by_cases hy_half : z.im ≤ 7 / 2
            · let s : ℝ := 2 * (z.im - 3)
              have hs : s ∈ Set.Icc (0 : ℝ) 1 := by
                dsimp [s]; constructor <;> linarith [him_bound.1]
              have hz_eq : z = ofRatPair (1 / 4, 3) + (s : ℂ) * ofRatPair (0, 1 / 2) := by
                apply Complex.ext <;> simp [s, ofRatPair_def] <;> linarith
              rw [hz_eq] at hz; linarith [hedge1a s hs]
            · push Not at hy_half
              let s : ℝ := 2 * (z.im - 7 / 2)
              have hs : s ∈ Set.Icc (0 : ℝ) 1 := by
                dsimp [s]; constructor <;> linarith [him_bound.2]
              have hz_eq : z = ofRatPair (1 / 4, 7 / 2) + (s : ℂ) * ofRatPair (0, 1 / 2) := by
                apply Complex.ext <;> simp [s, ofRatPair_def] <;> linarith
              rw [hz_eq] at hz; linarith [hedge1b s hs]
        · have him_eq : |z.im - 7 / 2| = 1 / 2 := le_antisymm hV.2 him_ge
          have hre_bound : 1 / 4 ≤ z.re ∧ z.re ≤ 5 / 4 := by
            have h := abs_le.mp hV.1; constructor <;> linarith [h.1, h.2]
          rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp him_eq with hpos | hneg
          · by_cases hx_half : z.re ≤ 3 / 4
            · let s : ℝ := 2 * (z.re - 1 / 4)
              have hs : s ∈ Set.Icc (0 : ℝ) 1 := by
                dsimp [s]; constructor <;> linarith [hre_bound.1]
              have hz_eq : z = ofRatPair (1 / 4, 4) + (s : ℂ) * ofRatPair (1 / 2, 0) := by
                apply Complex.ext <;> simp [s, ofRatPair_def] <;> linarith
              rw [hz_eq] at hz; linarith [hedge2a s hs]
            · push Not at hx_half
              let s : ℝ := 2 * (z.re - 3 / 4)
              have hs : s ∈ Set.Icc (0 : ℝ) 1 := by
                dsimp [s]; constructor <;> linarith [hre_bound.2]
              have hz_eq : z = ofRatPair (3 / 4, 4) + (s : ℂ) * ofRatPair (1 / 2, 0) := by
                apply Complex.ext <;> simp [s, ofRatPair_def] <;> linarith
              rw [hz_eq] at hz; linarith [hedge2b s hs]
          · by_cases hx_half : z.re ≤ 3 / 4
            · let s : ℝ := 2 * (z.re - 1 / 4)
              have hs : s ∈ Set.Icc (0 : ℝ) 1 := by
                dsimp [s]; constructor <;> linarith [hre_bound.1]
              have hz_eq : z = ofRatPair (1 / 4, 3) + (s : ℂ) * ofRatPair (1 / 2, 0) := by
                apply Complex.ext <;> simp [s, ofRatPair_def] <;> linarith
              rw [hz_eq] at hz; linarith [hedge3a s hs]
            · push Not at hx_half
              let s : ℝ := 2 * (z.re - 3 / 4)
              have hs : s ∈ Set.Icc (0 : ℝ) 1 := by
                dsimp [s]; constructor <;> linarith [hre_bound.2]
              have hz_eq : z = ofRatPair (3 / 4, 3) + (s : ℂ) * ofRatPair (1 / 2, 0) := by
                apply Complex.ext <;> simp [s, ofRatPair_def] <;> linarith
              rw [hz_eq] at hz; linarith [hedge3b s hs]
  have hdisj : Disjoint (refRegion 4 ∩ U) (refRegion 4 ∩ V) := by
    rw [Set.disjoint_left]
    intro z ⟨_, hU⟩ ⟨_, hV⟩
    simp only [U, V, Set.mem_ofPred_eq] at hU hV
    rcases hV with h1 | h2 <;> linarith [hU.1, hU.2]
  have hz1_U : (refRegion 4 ∩ U).Nonempty := ⟨z1, hz1_mem, by simp [U, z1, ofRatPair_def]⟩
  have hz2_V : (refRegion 4 ∩ V).Nonempty := ⟨z2, hz2_mem, by simp [V, z2, ofRatPair_def]; norm_num⟩
  rcases hpre U V hU_open hV_open hsub hz1_U hz2_V with ⟨z, hz_mem, hU, hV⟩
  exact Set.disjoint_left.mp hdisj ⟨hz_mem, hU⟩ ⟨hz_mem, hV⟩

/-- Counterexample (`\label{remark:connect}`, first part): `refRegion r` is not connected for
every `r : ℕ`. -/
theorem not_isConnected_refRegion : ∃ r : ℕ, ¬ IsConnected (refRegion r) :=
  ⟨4, not_isConnected_refRegion_four⟩

/-! ### 2. Disconnectedness of `asRegion 4` -/

private lemma poly_second_order_bound {z w : ℂ} (hz : ‖z‖ ≤ 6) (hw : ‖w‖ ≤ 5) :
    ∀ (n : ℕ), n ≤ 6 →
      ‖z ^ n - w ^ n - (n : ℂ) * w ^ (n - 1) * (z - w)‖ ≤
        (Nat.choose n 2 : ℝ) * 6 ^ (n - 2) * ‖z - w‖ ^ 2 := by
  intro n hn
  clear hn
  cases n with
  | zero => simp
  | succ n =>
    cases n with
    | zero => simp
    | succ n =>
      have hid :
          z ^ (n + 2) - w ^ (n + 2) - ((n + 2 : ℕ) : ℂ) * w ^ (n + 1) * (z - w) =
            (z - w) ^ 2 * ∑ k ∈ Finset.range (n + 1),
              ((k + 1 : ℕ) : ℂ) * z ^ (n - k) * w ^ k := by
        induction n with
        | zero => simp; ring
        | succ n ih =>
          have hsum_split :
              ∑ k ∈ Finset.range (n + 2), ((k + 1 : ℕ) : ℂ) * z ^ (n + 1 - k) * w ^ k =
                z * (∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℂ) * z ^ (n - k) * w ^ k) +
                  ((n + 2 : ℕ) : ℂ) * w ^ (n + 1) := by
            rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have hexp : n + 1 - k = (n - k) + 1 := by omega
            rw [hexp, pow_succ']
            ring
          rw [hsum_split, mul_add, ← mul_assoc, mul_comm ((z - w) ^ 2) z,
            mul_assoc z ((z - w) ^ 2), ← ih]
          push_cast
          ring
      have hsum_le :
          ‖∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℂ) * z ^ (n - k) * w ^ k‖ ≤
            (Nat.choose (n + 2) 2 : ℝ) * 6 ^ n := by
        have hw6 : ‖w‖ ≤ 6 := hw.trans (by norm_num)
        have htri := norm_sum_le (Finset.range (n + 1))
          (fun k ↦ ((k + 1 : ℕ) : ℂ) * z ^ (n - k) * w ^ k)
        have hterm :
            ∑ k ∈ Finset.range (n + 1), ‖((k + 1 : ℕ) : ℂ) * z ^ (n - k) * w ^ k‖ ≤
              (∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℝ)) * 6 ^ n := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow, mul_assoc]
          have hpow : ‖z‖ ^ (n - k) * ‖w‖ ^ k ≤ 6 ^ n := by
            calc ‖z‖ ^ (n - k) * ‖w‖ ^ k
                ≤ 6 ^ (n - k) * 6 ^ k :=
                  mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz _)
                    (pow_le_pow_left₀ (norm_nonneg _) hw6 _) (pow_nonneg (norm_nonneg _) _)
                    (by positivity)
              _ = 6 ^ (n - k + k) := (pow_add 6 (n - k) k).symm
              _ = 6 ^ n := by congr 1; omega
          exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg (k + 1))
        have hnat_sum :
            ∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℝ) =
              (Nat.choose (n + 2) 2 : ℝ) := by
          have hs := Finset.sum_range_id (n + 2)
          rw [Finset.sum_range_succ', ← Nat.choose_two_right] at hs
          exact_mod_cast hs
        rw [hnat_sum] at hterm
        exact htri.trans hterm
      have hsub1 : n + 1 + 1 - 1 = n + 1 := by omega
      have hsub2 : n + 1 + 1 - 2 = n := by omega
      rw [hsub1, hsub2, hid, norm_mul, norm_pow]
      calc ‖z - w‖ ^ 2 * ‖∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℂ) * z ^ (n - k) * w ^ k‖
          ≤ ‖z - w‖ ^ 2 * ((Nat.choose (n + 2) 2 : ℝ) * 6 ^ n) := by gcongr
        _ = (Nat.choose (n + 2) 2 : ℝ) * 6 ^ n * ‖z - w‖ ^ 2 := by ring

private lemma ampFactor_four_perturb_le {z p₀ : ℂ} (hp₀ : ‖p₀‖ ≤ 5) (hdiff : ‖z - p₀‖ ≤ 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖ampFactor 4 p₀ t‖ -
      (‖Dahlquist.expTaylorPoly 4 p₀‖ + t ^ 5 * (‖p₀‖ ^ 5 / 20)) * ‖z - p₀‖ -
      200 * ‖z - p₀‖ ^ 2 ≤ ‖ampFactor 4 z t‖ := by
  have hz6 : ‖z‖ ≤ 6 := by
    have htri := norm_add_le (z - p₀) p₀
    have heq : (z - p₀) + p₀ = z := by ring
    rw [heq] at htri
    linarith
  let remPoly : ℂ :=
    (∑ j ∈ Finset.range 6,
      (z ^ j - p₀ ^ j - (j : ℂ) * p₀ ^ (j - 1) * (z - p₀)) / (j.factorial : ℂ)) +
    ((t : ℂ) ^ 5 / 120) * (z ^ 6 - p₀ ^ 6 - 6 * p₀ ^ 5 * (z - p₀))
  have hdecomp :
      ampFactor 4 z t - ampFactor 4 p₀ t =
        (Dahlquist.expTaylorPoly 4 p₀ +
          ((t : ℂ) ^ 5 / 20) * p₀ ^ 5) * (z - p₀) + remPoly := by
    rw [ampFactor_eq_sum, ampFactor_eq_sum, Dahlquist.expTaylorPoly_def]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
      Nat.factorial_one, Nat.cast_one, pow_zero, pow_one, remPoly]
    norm_num
    ring
  have hrem_norm : ‖remPoly‖ ≤ 200 * ‖z - p₀‖ ^ 2 := by
    dsimp [remPoly]
    refine (norm_add_le _ _).trans ?_
    have hsum_b :
        ‖∑ j ∈ Finset.range 6,
          (z ^ j - p₀ ^ j - (j : ℂ) * p₀ ^ (j - 1) * (z - p₀)) / (j.factorial : ℂ)‖ ≤
        (∑ j ∈ Finset.range 6,
          (Nat.choose j 2 : ℝ) * 6 ^ (j - 2) / (j.factorial : ℝ)) * ‖z - p₀‖ ^ 2 := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
      rw [norm_div, Complex.norm_natCast]
      have h2 := poly_second_order_bound hz6 hp₀ j (Finset.mem_range.mp hj).le
      calc ‖z ^ j - p₀ ^ j - (j : ℂ) * p₀ ^ (j - 1) * (z - p₀)‖ / (j.factorial : ℝ)
          ≤ ((Nat.choose j 2 : ℝ) * 6 ^ (j - 2) * ‖z - p₀‖ ^ 2) / (j.factorial : ℝ) := by
            gcongr
        _ = (Nat.choose j 2 : ℝ) * 6 ^ (j - 2) / (j.factorial : ℝ) * ‖z - p₀‖ ^ 2 := by ring
    have htail_b :
        ‖((t : ℂ) ^ 5 / 120) * (z ^ 6 - p₀ ^ 6 - 6 * p₀ ^ 5 * (z - p₀))‖ ≤
          (15 * 6 ^ 4 / 120 : ℝ) * ‖z - p₀‖ ^ 2 := by
      rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0]
      have h120 : ‖(120 : ℂ)‖ = 120 := by norm_num
      rw [h120]
      have h6 := poly_second_order_bound hz6 hp₀ 6 le_rfl
      have h6' : ‖z ^ 6 - p₀ ^ 6 - 6 * p₀ ^ 5 * (z - p₀)‖ ≤ 15 * 6 ^ 4 * ‖z - p₀‖ ^ 2 := by
        simpa [Nat.choose] using h6
      have ht5 : t ^ 5 ≤ 1 := pow_le_one₀ ht0 ht1
      calc t ^ 5 / 120 * ‖z ^ 6 - p₀ ^ 6 - 6 * p₀ ^ 5 * (z - p₀)‖
          ≤ 1 / 120 * (15 * 6 ^ 4 * ‖z - p₀‖ ^ 2) := by gcongr
        _ = (15 * 6 ^ 4 / 120 : ℝ) * ‖z - p₀‖ ^ 2 := by ring
    have hnum :
        (∑ j ∈ Finset.range 6, (Nat.choose j 2 : ℝ) * 6 ^ (j - 2) / (j.factorial : ℝ)) +
          (15 * 6 ^ 4 / 120 : ℝ) ≤ 200 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]
      norm_num
    nlinarith [sq_nonneg ‖z - p₀‖]
  have hlin_norm :
      ‖(Dahlquist.expTaylorPoly 4 p₀ + ((t : ℂ) ^ 5 / 20) * p₀ ^ 5) * (z - p₀)‖ ≤
        (‖Dahlquist.expTaylorPoly 4 p₀‖ + t ^ 5 * (‖p₀‖ ^ 5 / 20)) * ‖z - p₀‖ := by
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0]
    have h20 : ‖(20 : ℂ)‖ = 20 := by norm_num
    rw [h20]
    have heq : t ^ 5 / 20 * ‖p₀‖ ^ 5 = t ^ 5 * (‖p₀‖ ^ 5 / 20) := by ring
    rw [heq]
  have htri := norm_add_le (ampFactor 4 z t) (ampFactor 4 p₀ t - ampFactor 4 z t)
  have heq_sum :
      ampFactor 4 z t + (ampFactor 4 p₀ t - ampFactor 4 z t) = ampFactor 4 p₀ t := by ring
  rw [heq_sum, norm_sub_rev, hdecomp] at htri
  have hdiff_norm := (norm_add_le _ _).trans (add_le_add hlin_norm hrem_norm)
  linarith

private lemma normSq_ofRatPair' (p : ℚ × ℚ) :
    Complex.normSq (ofRatPair p) = ((p.1 ^ 2 + p.2 ^ 2 : ℚ) : ℝ) := by
  simp only [ofRatPair_def, Complex.normSq_apply, Complex.add_re, Complex.ratCast_re,
    Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_self, add_zero,
    Complex.add_im, Complex.ratCast_im, Complex.mul_im, zero_add]
  push_cast
  ring

private lemma prod_list_range_eq_finset_prod' {α : Type*} [CommMonoid α] (f : ℕ → α) (N : ℕ) :
    ((List.range N).map f).prod = ∏ i ∈ Finset.range N, f i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, Finset.prod_range_succ, ih]

private theorem G_four_gt_zero_of_checkGSegCert {c : GSegCert}
    (hcert : checkGSegCert c = true) :
    ∀ z : ℂ, ‖z - ofRatPair c.p‖ ≤ (c.eta : ℝ) → 0 < G 4 z := by
  rw [checkGSegCert_def] at hcert
  simp only [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true, List.mem_range] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨heta0, heta1⟩, hap⟩, hd0_nn⟩, hd0_sq⟩, hd1_nn⟩, hd1_sq⟩, hall⟩, hprod⟩
  intro z hz_diff
  have heta0' : (0 : ℝ) ≤ (c.eta : ℝ) := by exact_mod_cast heta0
  have heta1' : (c.eta : ℝ) ≤ 1 := by exact_mod_cast heta1
  have hz_diff1 : ‖z - ofRatPair c.p‖ ≤ 1 := hz_diff.trans heta1'
  have hp5 : ‖ofRatPair c.p‖ ≤ 5 := by
    have hsq : ‖ofRatPair c.p‖ ^ 2 ≤ 25 := by
      rw [← Complex.normSq_eq_norm_sq, normSq_ofRatPair']
      exact_mod_cast hap
    nlinarith [norm_nonneg (ofRatPair c.p)]
  have hd0_le : ‖Dahlquist.expTaylorPoly 4 (ofRatPair c.p)‖ ≤ (c.d0Ub : ℝ) := by
    have hsq : ‖Dahlquist.expTaylorPoly 4 (ofRatPair c.p)‖ ^ 2 =
        (((expTaylorQ 4 c.p).1 ^ 2 + (expTaylorQ 4 c.p).2 ^ 2 : ℚ) : ℝ) := by
      rw [← Complex.normSq_eq_norm_sq, ← ofRatPair_expTaylorQ, normSq_ofRatPair']
    have hceil : (((expTaylorQ 4 c.p).1 ^ 2 + (expTaylorQ 4 c.p).2 ^ 2 : ℚ) : ℝ) ≤
        (c.d0Ub : ℝ) ^ 2 := by exact_mod_cast hd0_sq
    have hc_nonneg : (0 : ℝ) ≤ (c.d0Ub : ℝ) := by exact_mod_cast hd0_nn
    nlinarith [norm_nonneg (Dahlquist.expTaylorPoly 4 (ofRatPair c.p))]
  have hd1_le : ‖ofRatPair c.p‖ ^ 5 / 20 ≤ (c.d1Ub : ℝ) := by
    have hsq : ‖ofRatPair c.p‖ ^ 2 = ((c.p.1 ^ 2 + c.p.2 ^ 2 : ℚ) : ℝ) := by
      rw [← Complex.normSq_eq_norm_sq, normSq_ofRatPair']
    have hpow10 : (‖ofRatPair c.p‖ ^ 5) ^ 2 = (((c.p.1 ^ 2 + c.p.2 ^ 2) ^ 5 : ℚ) : ℝ) := by
      have : (‖ofRatPair c.p‖ ^ 5) ^ 2 = (‖ofRatPair c.p‖ ^ 2) ^ 5 := by ring
      rw [this, hsq]; push_cast; rfl
    have hceil : (((c.p.1 ^ 2 + c.p.2 ^ 2) ^ 5 : ℚ) : ℝ) ≤ (20 * (c.d1Ub : ℝ)) ^ 2 := by
      exact_mod_cast hd1_sq
    have hc_nonneg : (0 : ℝ) ≤ (c.d1Ub : ℝ) := by exact_mod_cast hd1_nn
    nlinarith [pow_nonneg (norm_nonneg (ofRatPair c.p)) 5]
  let binFn : ℕ → ℚ := fun i ↦ c.bins.getD i 0
  have hbin_pos (i : ℕ) (hi : i < 24) : (0 : ℝ) < (binFn i : ℝ) := by
    exact_mod_cast (hall i hi).1
  have hbin_ge (i : ℕ) (hi : i < 24) :
      (1 / 24 : ℝ) * Real.log (binFn i : ℝ) ≤
      ∫ t in ((i : ℝ) / 24)..(((i + 1 : ℕ) : ℝ) / 24), Real.log ‖ampFactor 4 z t‖ := by
    have hab : (i : ℝ) / 24 ≤ ((i + 1 : ℕ) : ℝ) / 24 := by
      gcongr; exact Nat.cast_le.mpr (Nat.le_succ i)
    have ha0 : (0 : ℝ) ≤ (i : ℝ) / 24 := by positivity
    have hb1 : ((i + 1 : ℕ) : ℝ) / 24 ≤ 1 := by
      rw [div_le_one (by norm_num)]; exact Nat.cast_le.mpr hi
    have hint_r : IntervalIntegrable (fun t : ℝ ↦ Real.log ‖ampFactor 4 z t‖) volume
        ((i : ℝ) / 24) (((i + 1 : ℕ) : ℝ) / 24) := by
      have h01 := integrable_log_norm_ampFactor (isUniform_canonicalTau 0) 4 z
      have hmap := (isUniform_canonicalTau 0).map_eq
      have hae : AEStronglyMeasurable (fun t : ℝ ↦ Real.log ‖ampFactor 4 z t‖)
          (Measure.map (canonicalTau 0) canonicalMeasure) := by
        rw [hmap]
        exact (continuous_ampFactor 4 z).norm.measurable.log.aestronglyMeasurable
      have hint_u : Integrable (fun t : ℝ ↦ Real.log ‖ampFactor 4 z t‖) unitUniformMeasure := by
        rw [unitUniformMeasure_def, ← hmap]
        exact (integrable_map_measure hae (isUniform_canonicalTau 0).aemeasurable).mpr h01
      rw [unitUniformMeasure_eq_restrict] at hint_u
      have hi01 :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mpr hint_u
      exact hi01.mono_set (by
        rw [Set.uIcc_of_le hab, Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
        exact fun t ht ↦ ⟨ha0.trans ht.1, ht.2.trans hb1⟩)
    have hconst_val :
        ∫ _ in ((i : ℝ) / 24)..(((i + 1 : ℕ) : ℝ) / 24), Real.log (binFn i : ℝ) =
        (1 / 24 : ℝ) * Real.log (binFn i : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      congr 1; push_cast; ring
    rw [← hconst_val]
    refine intervalIntegral.integral_mono_on hab intervalIntegrable_const hint_r fun t ht ↦ ?_
    refine Real.log_le_log (hbin_pos i hi) ?_
    have hpert := ampFactor_four_perturb_le hp5 hz_diff1 (ha0.trans ht.1) (ht.2.trans hb1)
    have hC_nonneg : (0 : ℝ) ≤ ((polyCoeffsQ 4 c.p).2.2 : ℝ) := by
      rw [polyCoeffsQ_def]; positivity
    have hu0 : ((i : ℝ) / 24) ^ 5 ≤ t ^ 5 := pow_le_pow_left₀ ha0 ht.1 5
    have hu1 : t ^ 5 ≤ (((i + 1 : ℕ) : ℝ) / 24) ^ 5 := pow_le_pow_left₀ (ha0.trans ht.1) ht.2 5
    have hp0_sq := le_quad_lower (A := ((polyCoeffsQ 4 c.p).1 : ℝ))
      (B := ((polyCoeffsQ 4 c.p).2.1 : ℝ)) hC_nonneg hu0 hu1
    rw [← norm_ampFactor_sq_eq_polyCoeffsQ 4 c.p t] at hp0_sq
    let ub_q : ℚ := (((i + 1 : ℕ) : ℚ) / 24) ^ 5
    let err_q : ℚ := (c.d0Ub + ub_q * c.d1Ub) * c.eta + 200 * c.eta ^ 2
    let m_sq_q : ℚ :=
      let (A, B, C) := polyCoeffsQ 4 c.p
      let ua : ℚ := ((i : ℚ) / 24) ^ 5
      (A + B * ua + C * ua ^ 2) + min 0 (B + 2 * C * ua) * (ub_q - ua)
    have hsq_le : ((binFn i + err_q : ℚ) : ℝ) ^ 2 ≤ ‖ampFactor 4 (ofRatPair c.p) t‖ ^ 2 := by
      have h1 : ((binFn i + err_q : ℚ) : ℝ) ^ 2 ≤ (m_sq_q : ℝ) := by
        exact_mod_cast (hall i hi).2
      have h2 : (m_sq_q : ℝ) ≤ ‖ampFactor 4 (ofRatPair c.p) t‖ ^ 2 := by
        simpa [m_sq_q, ub_q] using hp0_sq
      linarith
    have hd1_nonneg : (0 : ℝ) ≤ (c.d1Ub : ℝ) := by exact_mod_cast hd1_nn
    have hd0_nonneg : (0 : ℝ) ≤ (c.d0Ub : ℝ) := by exact_mod_cast hd0_nn
    have hub_nonneg : (0 : ℝ) ≤ (ub_q : ℝ) := by dsimp [ub_q]; positivity
    have herr_nonneg : (0 : ℝ) ≤ (err_q : ℝ) := by
      have hq : (0 : ℚ) ≤ err_q := by
        dsimp [err_q, ub_q]
        positivity
      exact_mod_cast hq
    have hsum_nonneg : (0 : ℝ) ≤ ((binFn i + err_q : ℚ) : ℝ) := by
      rw [Rat.cast_add]; linarith [hbin_pos i hi]
    have hle_amp0 : ((binFn i + err_q : ℚ) : ℝ) ≤ ‖ampFactor 4 (ofRatPair c.p) t‖ := by
      nlinarith [norm_nonneg (ampFactor 4 (ofRatPair c.p) t)]
    have ht5_le : t ^ 5 ≤ (ub_q : ℝ) := by
      have h : t ^ 5 ≤ (((i + 1 : ℕ) : ℝ) / 24) ^ 5 := pow_le_pow_left₀ (ha0.trans ht.1) ht.2 5
      have hub_cast : (ub_q : ℝ) = (((i + 1 : ℕ) : ℝ) / 24) ^ 5 := by
        dsimp [ub_q]; push_cast; rfl
      linarith
    have hlin_bound :
        (‖Dahlquist.expTaylorPoly 4 (ofRatPair c.p)‖ + t ^ 5 * (‖ofRatPair c.p‖ ^ 5 / 20)) *
          ‖z - ofRatPair c.p‖ ≤
        ((c.d0Ub : ℝ) + (ub_q : ℝ) * (c.d1Ub : ℝ)) * (c.eta : ℝ) := by
      refine mul_le_mul ?_ hz_diff (norm_nonneg _) (by positivity)
      refine add_le_add hd0_le ?_
      exact mul_le_mul ht5_le hd1_le (by positivity) (by positivity)
    have hquad_bound : 200 * ‖z - ofRatPair c.p‖ ^ 2 ≤ 200 * (c.eta : ℝ) ^ 2 := by
      gcongr
    have herr_cast : (err_q : ℝ) =
        ((c.d0Ub : ℝ) + (ub_q : ℝ) * (c.d1Ub : ℝ)) * (c.eta : ℝ) + 200 * (c.eta : ℝ) ^ 2 := by
      dsimp [err_q]; push_cast; ring
    rw [Rat.cast_add, herr_cast] at hle_amp0
    linarith
  rw [G_def, integral_split_uniform (by norm_num : 0 < 24) fun i hi ↦ by
    have hab : (i : ℝ) / 24 ≤ ((i + 1 : ℕ) : ℝ) / 24 := by
      gcongr; exact Nat.cast_le.mpr (Nat.le_succ i)
    have ha0 : (0 : ℝ) ≤ (i : ℝ) / 24 := by positivity
    have hb1 : ((i + 1 : ℕ) : ℝ) / 24 ≤ 1 := by
      rw [div_le_one (by norm_num)]; exact Nat.cast_le.mpr (Finset.mem_range.mp hi)
    have h01 := integrable_log_norm_ampFactor (isUniform_canonicalTau 0) 4 z
    have hmap := (isUniform_canonicalTau 0).map_eq
    have hae : AEStronglyMeasurable (fun t : ℝ ↦ Real.log ‖ampFactor 4 z t‖)
        (Measure.map (canonicalTau 0) canonicalMeasure) := by
      rw [hmap]
      exact (continuous_ampFactor 4 z).norm.measurable.log.aestronglyMeasurable
    have hint_u : Integrable (fun t : ℝ ↦ Real.log ‖ampFactor 4 z t‖) unitUniformMeasure := by
      rw [unitUniformMeasure_def, ← hmap]
      exact (integrable_map_measure hae (isUniform_canonicalTau 0).aemeasurable).mpr h01
    rw [unitUniformMeasure_eq_restrict] at hint_u
    have hi01 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mpr hint_u
    have hab' : (i : ℝ) / ((24 : ℕ) : ℝ) ≤ ((i + 1 : ℕ) : ℝ) / ((24 : ℕ) : ℝ) := by
      simpa using hab
    have ha0' : (0 : ℝ) ≤ (i : ℝ) / ((24 : ℕ) : ℝ) := by simpa using ha0
    have hb1' : ((i + 1 : ℕ) : ℝ) / ((24 : ℕ) : ℝ) ≤ 1 := by simpa using hb1
    exact hi01.mono_set (by
      rw [Set.uIcc_of_le hab', Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      exact fun t ht ↦ ⟨ha0'.trans ht.1, ht.2.trans hb1'⟩)]
  have hsum_ge :
      (1 / 24 : ℝ) * ∑ i ∈ Finset.range 24, Real.log (binFn i : ℝ) ≤
      ∑ i ∈ Finset.range 24,
        ∫ t in ((i : ℝ) / 24)..(((i + 1 : ℕ) : ℝ) / 24), Real.log ‖ampFactor 4 z t‖ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi ↦ hbin_ge i (Finset.mem_range.mp hi)
  have hlog_prod :
      ∑ i ∈ Finset.range 24, Real.log (binFn i : ℝ) =
        Real.log (((List.range 24).map binFn).prod : ℝ) := by
    push_cast
    rw [List.map_map]
    change ∑ i ∈ Finset.range 24, Real.log (binFn i : ℝ) =
      Real.log ((List.range 24).map (fun i ↦ (binFn i : ℝ))).prod
    rw [prod_list_range_eq_finset_prod' (fun i ↦ (binFn i : ℝ)) 24,
      Real.log_prod fun i hi ↦ (hbin_pos i (Finset.mem_range.mp hi)).ne']
  have hlog_gt : 0 < Real.log (((List.range 24).map binFn).prod : ℝ) := by
    refine Real.log_pos ?_
    exact_mod_cast hprod
  linarith

private theorem G_four_gt_zero_vert_chain {x : ℚ} : ∀ {cs : List GSegCert} {y₀ y₁ : ℚ},
    checkGChainVert x y₀ y₁ cs = true → (y₀ : ℝ) < (y₁ : ℝ) →
    ∀ z : ℂ, z.re = (x : ℝ) → (y₀ : ℝ) ≤ z.im → z.im ≤ (y₁ : ℝ) → 0 < G 4 z
  | [], y₀, y₁, hcert, hy_lt, _, _, _, _ => by
    rw [checkGChainVert_nil, decide_eq_true_iff] at hcert
    exact False.elim (not_lt_of_ge (by exact_mod_cast hcert) hy_lt)
  | c :: rest, y₀, y₁, hcert, _, z, hre, hy0, hy1 => by
    rw [checkGChainVert_cons] at hcert
    simp only [Bool.and_eq_true, decide_eq_true_iff] at hcert
    rcases hcert with ⟨⟨⟨hpx, hlow⟩, hseg⟩, hrest⟩
    by_cases hy_hi : z.im ≤ ((c.p.2 + c.eta : ℚ) : ℝ)
    · have hz_diff : ‖z - ofRatPair c.p‖ ≤ (c.eta : ℝ) := by
        have hpx' : (c.p.1 : ℝ) = (x : ℝ) := by exact_mod_cast hpx
        have hlow' : (c.p.2 : ℝ) - (c.eta : ℝ) ≤ (y₀ : ℝ) := by exact_mod_cast hlow
        have hhi' : z.im ≤ (c.p.2 : ℝ) + (c.eta : ℝ) := by simpa using hy_hi
        have hsub : z - ofRatPair c.p = ((z.im - (c.p.2 : ℝ) : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [ofRatPair_def, hre, hpx']
        rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith
      exact G_four_gt_zero_of_checkGSegCert hseg z hz_diff
    · push Not at hy_hi
      exact G_four_gt_zero_vert_chain hrest (hy_hi.trans_le hy1) z hre hy_hi.le hy1

private theorem G_four_gt_zero_horiz_chain {y : ℚ} : ∀ {cs : List GSegCert} {x₀ x₁ : ℚ},
    checkGChainHoriz y x₀ x₁ cs = true → (x₀ : ℝ) < (x₁ : ℝ) →
    ∀ z : ℂ, z.im = (y : ℝ) → (x₀ : ℝ) ≤ z.re → z.re ≤ (x₁ : ℝ) → 0 < G 4 z
  | [], x₀, x₁, hcert, hx_lt, _, _, _, _ => by
    rw [checkGChainHoriz_nil, decide_eq_true_iff] at hcert
    exact False.elim (not_lt_of_ge (by exact_mod_cast hcert) hx_lt)
  | c :: rest, x₀, x₁, hcert, _, z, him, hx0, hx1 => by
    rw [checkGChainHoriz_cons] at hcert
    simp only [Bool.and_eq_true, decide_eq_true_iff] at hcert
    rcases hcert with ⟨⟨⟨hpy, hlow⟩, hseg⟩, hrest⟩
    by_cases hx_hi : z.re ≤ ((c.p.1 + c.eta : ℚ) : ℝ)
    · have hz_diff : ‖z - ofRatPair c.p‖ ≤ (c.eta : ℝ) := by
        have hpy' : (c.p.2 : ℝ) = (y : ℝ) := by exact_mod_cast hpy
        have hlow' : (c.p.1 : ℝ) - (c.eta : ℝ) ≤ (x₀ : ℝ) := by exact_mod_cast hlow
        have hhi' : z.re ≤ (c.p.1 : ℝ) + (c.eta : ℝ) := by simpa using hx_hi
        have hsub : z - ofRatPair c.p = ((z.re - (c.p.1 : ℝ) : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [ofRatPair_def, him, hpy']
        rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith
      exact G_four_gt_zero_of_checkGSegCert hseg z hz_diff
    · push Not at hx_hi
      exact G_four_gt_zero_horiz_chain hrest (hx_hi.trans_le hx1) z him hx_hi.le hx1

/-- Counterexample (`\label{remark:connect}`, second part): `asRegion 4` is disconnected (and
in particular non-convex), witnessed by `z_3 = -0.5 + 2i` and `z_4 = 0.25 + 3.25i` separated by
an L-shaped open neighborhood of `z_4`. -/
theorem not_isConnected_asRegion_four : ¬ IsConnected (asRegion 4) := by
  rintro ⟨_, hpre⟩
  let z3 : ℂ := ofRatPair (-1 / 2, 2)
  let z4 : ℂ := ofRatPair (1 / 4, 13 / 4)
  have hcert_z3 : checkUpperGrid 4 (-1 / 2, 2) 2 = true := by
    norm_num [checkUpperGrid_def, upperBinQ_def, polyCoeffsQ_def, expTaylorQ_zero,
      expTaylorQ_succ, cpowQ_zero, cpowQ_succ, cmulQ_def, caddQ_def, List.range_succ]
  have hcert_z4 : checkUpperGrid 4 (1 / 4, 13 / 4) 8 = true := by
    norm_num [checkUpperGrid_def, upperBinQ_def, polyCoeffsQ_def, expTaylorQ_zero,
      expTaylorQ_succ, cpowQ_zero, cpowQ_succ, cmulQ_def, caddQ_def, List.range_succ]
  have hz3_G : G 4 z3 < 0 := G_lt_zero_of_checkUpperGrid (by norm_num : 0 < 2) hcert_z3
  have hz4_G : G 4 z4 < 0 := G_lt_zero_of_checkUpperGrid (by norm_num : 0 < 8) hcert_z4
  have hz3_mem : z3 ∈ asRegion 4 := (mem_asRegion_iff 4 z3).mpr hz3_G
  have hz4_mem : z4 ∈ asRegion 4 := (mem_asRegion_iff 4 z4).mpr hz4_G
  let U₁ : Set ℂ := {z : ℂ | -1 / 4 < z.re ∧ z.re < 5 / 4 ∧ 11 / 4 < z.im ∧ z.im < 9 / 2}
  let U₂ : Set ℂ := {z : ℂ | 1 < z.re ∧ z.re < 2 ∧ 3 / 2 < z.im ∧ z.im < 9 / 2}
  let U : Set ℂ := U₁ ∪ U₂
  let K₁ : Set ℂ := {z : ℂ | -1 / 4 ≤ z.re ∧ z.re ≤ 5 / 4 ∧ 11 / 4 ≤ z.im ∧ z.im ≤ 9 / 2}
  let K₂ : Set ℂ := {z : ℂ | 1 ≤ z.re ∧ z.re ≤ 2 ∧ 3 / 2 ≤ z.im ∧ z.im ≤ 9 / 2}
  let V : Set ℂ := (K₁ ∪ K₂)ᶜ
  have hU₁_open : IsOpen U₁ := by
    have h1 : IsOpen {z : ℂ | (-1 / 4 : ℝ) < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have h2 : IsOpen {z : ℂ | z.re < (5 / 4 : ℝ)} :=
      isOpen_lt Complex.continuous_re continuous_const
    have h3 : IsOpen {z : ℂ | (11 / 4 : ℝ) < z.im} :=
      isOpen_lt continuous_const Complex.continuous_im
    have h4 : IsOpen {z : ℂ | z.im < (9 / 2 : ℝ)} :=
      isOpen_lt Complex.continuous_im continuous_const
    simpa only [U₁, Set.ofPred_and] using h1.inter (h2.inter (h3.inter h4))
  have hU₂_open : IsOpen U₂ := by
    have h1 : IsOpen {z : ℂ | (1 : ℝ) < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have h2 : IsOpen {z : ℂ | z.re < (2 : ℝ)} :=
      isOpen_lt Complex.continuous_re continuous_const
    have h3 : IsOpen {z : ℂ | (3 / 2 : ℝ) < z.im} :=
      isOpen_lt continuous_const Complex.continuous_im
    have h4 : IsOpen {z : ℂ | z.im < (9 / 2 : ℝ)} :=
      isOpen_lt Complex.continuous_im continuous_const
    simpa only [U₂, Set.ofPred_and] using h1.inter (h2.inter (h3.inter h4))
  have hU_open : IsOpen U := hU₁_open.union hU₂_open
  have hK₁_closed : IsClosed K₁ := by
    have h1 : IsClosed {z : ℂ | (-1 / 4 : ℝ) ≤ z.re} :=
      isClosed_le continuous_const Complex.continuous_re
    have h2 : IsClosed {z : ℂ | z.re ≤ (5 / 4 : ℝ)} :=
      isClosed_le Complex.continuous_re continuous_const
    have h3 : IsClosed {z : ℂ | (11 / 4 : ℝ) ≤ z.im} :=
      isClosed_le continuous_const Complex.continuous_im
    have h4 : IsClosed {z : ℂ | z.im ≤ (9 / 2 : ℝ)} :=
      isClosed_le Complex.continuous_im continuous_const
    simpa only [K₁, Set.ofPred_and] using h1.inter (h2.inter (h3.inter h4))
  have hK₂_closed : IsClosed K₂ := by
    have h1 : IsClosed {z : ℂ | (1 : ℝ) ≤ z.re} :=
      isClosed_le continuous_const Complex.continuous_re
    have h2 : IsClosed {z : ℂ | z.re ≤ (2 : ℝ)} :=
      isClosed_le Complex.continuous_re continuous_const
    have h3 : IsClosed {z : ℂ | (3 / 2 : ℝ) ≤ z.im} :=
      isClosed_le continuous_const Complex.continuous_im
    have h4 : IsClosed {z : ℂ | z.im ≤ (9 / 2 : ℝ)} :=
      isClosed_le Complex.continuous_im continuous_const
    simpa only [K₂, Set.ofPred_and] using h1.inter (h2.inter (h3.inter h4))
  have hV_open : IsOpen V := (hK₁_closed.union hK₂_closed).isOpen_compl
  have hLeft : ∀ z : ℂ, z.re = (-1 / 4 : ℚ) → ((11 / 4 : ℚ) : ℝ) ≤ z.im →
      z.im ≤ ((9 / 2 : ℚ) : ℝ) → 0 < G 4 z := by
    intro z hre hy0 hy1
    by_cases h1 : z.im ≤ ((1443 / 512 : ℚ) : ℝ)
    · exact G_four_gt_zero_vert_chain hcLeft1 (by norm_num) z hre hy0 h1
    · push Not at h1
      by_cases h2 : z.im ≤ ((753 / 256 : ℚ) : ℝ)
      · exact G_four_gt_zero_vert_chain hcLeft2 (by norm_num) z hre h1.le h2
      · push Not at h2
        by_cases h3 : z.im ≤ ((197 / 64 : ℚ) : ℝ)
        · exact G_four_gt_zero_vert_chain hcLeft3 (by norm_num) z hre h2.le h3
        · push Not at h3
          by_cases h4 : z.im ≤ ((429 / 128 : ℚ) : ℝ)
          · exact G_four_gt_zero_vert_chain hcLeft4 (by norm_num) z hre h3.le h4
          · push Not at h4
            by_cases h5 : z.im ≤ ((239 / 64 : ℚ) : ℝ)
            · exact G_four_gt_zero_vert_chain hcLeft5 (by norm_num) z hre h4.le h5
            · push Not at h5
              by_cases h6 : z.im ≤ ((137 / 32 : ℚ) : ℝ)
              · exact G_four_gt_zero_vert_chain hcLeft6 (by norm_num) z hre h5.le h6
              · push Not at h6
                exact G_four_gt_zero_vert_chain hcLeft7 (by norm_num) z hre h6.le hy1
  have hTop : ∀ z : ℂ, z.im = ((9 / 2 : ℚ) : ℝ) → ((-1 / 4 : ℚ) : ℝ) ≤ z.re →
      z.re ≤ ((2 : ℚ) : ℝ) → 0 < G 4 z := by
    intro z him hx0 hx1
    by_cases h1 : z.re ≤ ((29 / 64 : ℚ) : ℝ)
    · exact G_four_gt_zero_horiz_chain hcTop1 (by norm_num) z him hx0 h1
    · push Not at h1
      by_cases h2 : z.re ≤ ((37 / 32 : ℚ) : ℝ)
      · exact G_four_gt_zero_horiz_chain hcTop2 (by norm_num) z him h1.le h2
      · push Not at h2
        exact G_four_gt_zero_horiz_chain hcTop3 (by norm_num) z him h2.le hx1
  have hBot1a : ∀ z : ℂ, z.im = ((11 / 4 : ℚ) : ℝ) → ((-1 / 4 : ℚ) : ℝ) ≤ z.re →
      z.re ≤ ((1 / 16 : ℚ) : ℝ) → 0 < G 4 z := by
    intro z him hx0 hx1
    by_cases h1 : z.re ≤ ((-103 / 512 : ℚ) : ℝ)
    · exact G_four_gt_zero_horiz_chain hcBot1a1 (by norm_num) z him hx0 h1
    · push Not at h1
      by_cases h2 : z.re ≤ ((-39 / 256 : ℚ) : ℝ)
      · exact G_four_gt_zero_horiz_chain hcBot1a2 (by norm_num) z him h1.le h2
      · push Not at h2
        by_cases h3 : z.re ≤ ((-53 / 512 : ℚ) : ℝ)
        · exact G_four_gt_zero_horiz_chain hcBot1a3 (by norm_num) z him h2.le h3
        · push Not at h3
          by_cases h4 : z.re ≤ ((-7 / 128 : ℚ) : ℝ)
          · exact G_four_gt_zero_horiz_chain hcBot1a4 (by norm_num) z him h3.le h4
          · push Not at h4
            by_cases h5 : z.re ≤ ((-1 / 64 : ℚ) : ℝ)
            · exact G_four_gt_zero_horiz_chain hcBot1a5 (by norm_num) z him h4.le h5
            · push Not at h5
              by_cases h6 : z.re ≤ ((9 / 1024 : ℚ) : ℝ)
              · exact G_four_gt_zero_horiz_chain hcBot1a6 (by norm_num) z him h5.le h6
              · push Not at h6
                by_cases h7 : z.re ≤ ((17 / 512 : ℚ) : ℝ)
                · exact G_four_gt_zero_horiz_chain hcBot1a7 (by norm_num) z him h6.le h7
                · push Not at h7
                  by_cases h8 : z.re ≤ ((59 / 1024 : ℚ) : ℝ)
                  · exact G_four_gt_zero_horiz_chain hcBot1a8 (by norm_num) z him h7.le h8
                  · push Not at h8
                    exact G_four_gt_zero_horiz_chain hcBot1a9 (by norm_num) z him h8.le hx1
  have hBot1b : ∀ z : ℂ, z.im = ((11 / 4 : ℚ) : ℝ) → ((1 / 16 : ℚ) : ℝ) ≤ z.re →
      z.re ≤ ((1 : ℚ) : ℝ) → 0 < G 4 z := by
    intro z him hx0 hx1
    by_cases h1 : z.re ≤ ((89 / 1024 : ℚ) : ℝ)
    · exact G_four_gt_zero_horiz_chain hcBot1b1 (by norm_num) z him hx0 h1
    · push Not at h1
      by_cases h2 : z.re ≤ ((67 / 512 : ℚ) : ℝ)
      · exact G_four_gt_zero_horiz_chain hcBot1b2 (by norm_num) z him h1.le h2
      · push Not at h2
        by_cases h3 : z.re ≤ ((23 / 128 : ℚ) : ℝ)
        · exact G_four_gt_zero_horiz_chain hcBot1b3 (by norm_num) z him h2.le h3
        · push Not at h3
          by_cases h4 : z.re ≤ ((33 / 128 : ℚ) : ℝ)
          · exact G_four_gt_zero_horiz_chain hcBot1b4 (by norm_num) z him h3.le h4
          · push Not at h4
            by_cases h5 : z.re ≤ ((3 / 8 : ℚ) : ℝ)
            · exact G_four_gt_zero_horiz_chain hcBot1b5 (by norm_num) z him h4.le h5
            · push Not at h5
              by_cases h6 : z.re ≤ ((39 / 64 : ℚ) : ℝ)
              · exact G_four_gt_zero_horiz_chain hcBot1b6 (by norm_num) z him h5.le h6
              · push Not at h6
                exact G_four_gt_zero_horiz_chain hcBot1b7 (by norm_num) z him h6.le hx1
  have hV1 : ∀ z : ℂ, z.re = ((1 : ℚ) : ℝ) → ((3 / 2 : ℚ) : ℝ) ≤ z.im →
      z.im ≤ ((11 / 4 : ℚ) : ℝ) → 0 < G 4 z := by
    intro z hre hy0 hy1
    by_cases h1 : z.im ≤ ((73 / 32 : ℚ) : ℝ)
    · exact G_four_gt_zero_vert_chain hcV11 (by norm_num) z hre hy0 h1
    · push Not at h1
      exact G_four_gt_zero_vert_chain hcV12 (by norm_num) z hre h1.le hy1
  have hBot2 : ∀ z : ℂ, z.im = ((3 / 2 : ℚ) : ℝ) → ((1 : ℚ) : ℝ) ≤ z.re →
      z.re ≤ ((2 : ℚ) : ℝ) → 0 < G 4 z := by
    intro z him hx0 hx1
    by_cases h1 : z.re ≤ ((7 / 4 : ℚ) : ℝ)
    · exact G_four_gt_zero_horiz_chain hcBot21 (by norm_num) z him hx0 h1
    · push Not at h1
      exact G_four_gt_zero_horiz_chain hcBot22 (by norm_num) z him h1.le hx1
  have hRight : ∀ z : ℂ, z.re = ((2 : ℚ) : ℝ) → ((3 / 2 : ℚ) : ℝ) ≤ z.im →
      z.im ≤ ((9 / 2 : ℚ) : ℝ) → 0 < G 4 z := by
    intro z hre hy0 hy1
    by_cases h1 : z.im ≤ ((75 / 32 : ℚ) : ℝ)
    · exact G_four_gt_zero_vert_chain hcRight1 (by norm_num) z hre hy0 h1
    · push Not at h1
      by_cases h2 : z.im ≤ ((45 / 16 : ℚ) : ℝ)
      · exact G_four_gt_zero_vert_chain hcRight2 (by norm_num) z hre h1.le h2
      · push Not at h2
        by_cases h3 : z.im ≤ ((105 / 32 : ℚ) : ℝ)
        · exact G_four_gt_zero_vert_chain hcRight3 (by norm_num) z hre h2.le h3
        · push Not at h3
          by_cases h4 : z.im ≤ ((33 / 8 : ℚ) : ℝ)
          · exact G_four_gt_zero_vert_chain hcRight4 (by norm_num) z hre h3.le h4
          · push Not at h4
            exact G_four_gt_zero_vert_chain hcRight5 (by norm_num) z hre h4.le hy1
  have hsub : asRegion 4 ⊆ U ∪ V := by
    intro z hz
    by_cases hU : z ∈ U
    · exact Or.inl hU
    · by_cases hV : z ∈ V
      · exact Or.inr hV
      · exfalso
        rw [mem_asRegion_iff] at hz
        have hK : z ∈ K₁ ∪ K₂ := Classical.not_not.mp hV
        have hnot1 : z ∉ U₁ := fun h ↦ hU (Or.inl h)
        have hnot2 : z ∉ U₂ := fun h ↦ hU (Or.inr h)
        have hnot1' := hnot1
        have hnot2' := hnot2
        simp only [U₁, U₂, Set.mem_ofPred_eq, not_and_or, not_lt] at hnot1' hnot2'
        have hG_pos : 0 < G 4 z := by
          rcases hK with hK1 | hK2
          · simp only [K₁, Set.mem_ofPred_eq] at hK1
            rcases hnot1' with h1 | h2 | h3 | h4
            · exact hLeft z (by push_cast; linarith) (by push_cast; exact hK1.2.2.1)
                (by push_cast; exact hK1.2.2.2)
            · by_cases him_top : z.im = 9 / 2
              · exact hTop z (by push_cast; exact him_top) (by push_cast; exact hK1.1)
                  (by push_cast; linarith [hK1.2.1])
              · exfalso
                apply hnot2
                refine ⟨by linarith, by linarith [hK1.2.1], by linarith [hK1.2.2.1],
                  lt_of_le_of_ne hK1.2.2.2 him_top⟩
            · by_cases hmid : z.re ≤ 1 / 16
              · exact hBot1a z (by push_cast; linarith [hK1.2.2.1]) (by push_cast; exact hK1.1)
                  (by push_cast; exact hmid)
              · push Not at hmid
                by_cases hle1 : z.re ≤ 1
                · exact hBot1b z (by push_cast; linarith [hK1.2.2.1]) (by push_cast; exact hmid.le)
                    (by push_cast; exact hle1)
                · push Not at hle1
                  exfalso
                  apply hnot2
                  refine ⟨hle1, by linarith [hK1.2.1], by linarith [hK1.2.2.1],
                    by linarith [hK1.2.2.2]⟩
            · exact hTop z (by push_cast; linarith [hK1.2.2.2]) (by push_cast; exact hK1.1)
                (by push_cast; linarith [hK1.2.1])
          · simp only [K₂, Set.mem_ofPred_eq] at hK2
            rcases hnot2' with h1 | h2 | h3 | h4
            · have hre_eq : z.re = 1 := le_antisymm h1 hK2.1
              by_cases him_le : z.im ≤ 11 / 4
              · exact hV1 z (by push_cast; exact hre_eq) (by push_cast; exact hK2.2.2.1)
                  (by push_cast; exact him_le)
              · push Not at him_le
                by_cases him_top : z.im = 9 / 2
                · exact hTop z (by push_cast; exact him_top) (by push_cast; linarith)
                    (by push_cast; exact hK2.2.1)
                · exfalso
                  apply hnot1
                  refine ⟨by linarith, by linarith, him_le, lt_of_le_of_ne hK2.2.2.2 him_top⟩
            · exact hRight z (by push_cast; linarith [hK2.2.1]) (by push_cast; exact hK2.2.2.1)
                (by push_cast; exact hK2.2.2.2)
            · exact hBot2 z (by push_cast; linarith [hK2.2.2.1]) (by push_cast; exact hK2.1)
                (by push_cast; exact hK2.2.1)
            · exact hTop z (by push_cast; linarith [hK2.2.2.2]) (by push_cast; linarith [hK2.1])
                (by push_cast; exact hK2.2.1)
        linarith
  have hdisj : Disjoint (asRegion 4 ∩ U) (asRegion 4 ∩ V) := by
    rw [Set.disjoint_left]
    intro z ⟨_, hU⟩ ⟨_, hV⟩
    apply hV
    rcases hU with h1 | h2
    · exact Or.inl ⟨h1.1.le, h1.2.1.le, h1.2.2.1.le, h1.2.2.2.le⟩
    · exact Or.inr ⟨h2.1.le, h2.2.1.le, h2.2.2.1.le, h2.2.2.2.le⟩
  have hz4_U : (asRegion 4 ∩ U).Nonempty :=
    ⟨z4, hz4_mem, Or.inl (by simp [U₁, z4, ofRatPair_def]; norm_num)⟩
  have hz3_V : (asRegion 4 ∩ V).Nonempty := by
    refine ⟨z3, hz3_mem, ?_⟩
    simp only [V, K₁, K₂, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, z3, ofRatPair_def]
    push Not
    constructor <;> intro h <;> norm_num at h
  rcases hpre U V hU_open hV_open hsub hz4_U hz3_V with ⟨z, hz_mem, hU, hV⟩
  exact Set.disjoint_left.mp hdisj ⟨hz_mem, hU⟩ ⟨hz_mem, hV⟩

/-- Counterexample (`\label{remark:connect}`, second part): `asRegion r` is not connected for
every `r : ℕ`. -/
theorem not_isConnected_asRegion : ∃ r : ℕ, ¬ IsConnected (asRegion r) :=
  ⟨4, not_isConnected_asRegion_four⟩

/-! ### 3. Midpoint Witness and Formalization Notes for `\label{remark:connect}` -/

/-- Exact evaluation of `hatF 4 z ^ 2` and `hatF 4 z ^ 4` at `z1 = 3/4 + (7/2)i`,
`z2 = -1/4 + (5/2)i`, and their midpoint `zm = (z1 + z2) / 2 = 1/4 + 3i`: the exact fractions
printed in `\label{remark:connect}` for `|∑_{j=0}^6 z^j / j!|^2` are the fourth powers
`hatF 4 z ^ 4`, while `z1, z2 ∈ refRegion 4` and `zm ∉ refRegion 4` still hold. -/
theorem erratum_remark_connect_fourth_power :
    let z1 : ℂ := ofRatPair (3 / 4, 7 / 2)
    let z2 : ℂ := ofRatPair (-1 / 4, 5 / 2)
    let zm : ℂ := (z1 + z2) / 2
    (hatF 4 z1 ^ 2 = 165750405361 / 347892350976 ∧
      hatF 4 z1 ^ 4 = 27473196877335817540321 / 121029087867608368152576 ∧
      hatF 4 z1 ^ 2 ≠ 27473196877335817540321 / 121029087867608368152576) ∧
    (hatF 4 z2 ^ 2 = 6979637066329 / 8697308774400 ∧
      hatF 4 z2 ^ 4 = 48715333577673689545536241 / 75643179917255230095360000 ∧
      hatF 4 z2 ^ 2 ≠ 48715333577673689545536241 / 75643179917255230095360000) ∧
    (hatF 4 zm ^ 2 = 3070363102493 / 1739461754880 ∧
      hatF 4 zm ^ 4 = 9427129581150440422815049 / 3025727196690209203814400 ∧
      hatF 4 zm ^ 2 ≠ 9427129581150440422815049 / 3025727196690209203814400) ∧
    (z1 ∈ refRegion 4 ∧ z2 ∈ refRegion 4 ∧ zm ∉ refRegion 4) := by
  dsimp only
  have hzm_eq :
      (ofRatPair (3 / 4, 7 / 2) + ofRatPair (-1 / 4, 5 / 2)) / 2 =
        ofRatPair (1 / 4, 3) := by
    apply Complex.ext <;> simp [ofRatPair_def] <;> norm_num
  have hz1_sq : hatF 4 (ofRatPair (3 / 4, 7 / 2)) ^ 2 = 165750405361 / 347892350976 := by
    rw [hatF_sq_eq_hatFSqQ]
    norm_num [hatFSqQ_def, expTaylorQ_zero, expTaylorQ_succ, cpowQ_zero, cpowQ_succ,
      cmulQ_def, caddQ_def]
  have hz2_sq : hatF 4 (ofRatPair (-1 / 4, 5 / 2)) ^ 2 = 6979637066329 / 8697308774400 := by
    rw [hatF_sq_eq_hatFSqQ]
    norm_num [hatFSqQ_def, expTaylorQ_zero, expTaylorQ_succ, cpowQ_zero, cpowQ_succ,
      cmulQ_def, caddQ_def]
  have hzm_sq :
      hatF 4 ((ofRatPair (3 / 4, 7 / 2) + ofRatPair (-1 / 4, 5 / 2)) / 2) ^ 2 =
        3070363102493 / 1739461754880 := by
    rw [hzm_eq, hatF_sq_eq_hatFSqQ]
    norm_num [hatFSqQ_def, expTaylorQ_zero, expTaylorQ_succ, cpowQ_zero, cpowQ_succ,
      cmulQ_def, caddQ_def]
  have hpow4 (z : ℂ) : hatF 4 z ^ 4 = (hatF 4 z ^ 2) ^ 2 := by ring
  refine ⟨⟨hz1_sq, ?_, ?_⟩, ⟨hz2_sq, ?_, ?_⟩, ⟨hzm_sq, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hpow4, hz1_sq]; norm_num
  · rw [hz1_sq]; norm_num
  · rw [hpow4, hz2_sq]; norm_num
  · rw [hz2_sq]; norm_num
  · rw [hpow4, hzm_sq]; norm_num
  · rw [hzm_sq]; norm_num
  · rw [mem_refRegion_iff]; nlinarith [hatF_nonneg 4 (ofRatPair (3 / 4, 7 / 2))]
  · rw [mem_refRegion_iff]; nlinarith [hatF_nonneg 4 (ofRatPair (-1 / 4, 5 / 2))]
  · rw [mem_refRegion_iff]
    nlinarith [hatF_nonneg 4 ((ofRatPair (3 / 4, 7 / 2) + ofRatPair (-1 / 4, 5 / 2)) / 2)]

/-- Disproof of the literal variable-label slip writing `z_3, z_4 ∈ refRegion 4` in
`\label{remark:connect}`: at `z4 = 1/4 + (13/4)i`, `1 < hatF 4 z4 ^ 2` and hence
`z4 ∉ refRegion 4`. -/
theorem erratum_remark_connect_z4_not_mem_refRegion :
    let z4 : ℂ := ofRatPair (1 / 4, 13 / 4)
    1 < hatF 4 z4 ^ 2 ∧ z4 ∉ refRegion 4 := by
  dsimp only
  have hz4_sq : 1 < hatF 4 (ofRatPair (1 / 4, 13 / 4)) ^ 2 := by
    rw [hatF_sq_eq_hatFSqQ]
    norm_num [hatFSqQ_def, expTaylorQ_zero, expTaylorQ_succ, cpowQ_zero, cpowQ_succ,
      cmulQ_def, caddQ_def]
  refine ⟨hz4_sq, fun hmem ↦ ?_⟩
  rw [mem_refRegion_iff] at hmem
  nlinarith [hatF_nonneg 4 (ofRatPair (1 / 4, 13 / 4))]

private def certMidpointZ3Z4 : GSegCert :=
  ⟨(-1 / 8, 21 / 8), 0, 1, 7,
    [13 / 16, 13 / 16, 13 / 16, 13 / 16, 13 / 16, 13 / 16, 13 / 16, 13 / 16,
     13 / 16, 13 / 16, 13 / 16, 13 / 16, 13 / 16, 27 / 32, 7 / 8, 29 / 32,
     31 / 32, 33 / 32, 37 / 32, 21 / 16, 49 / 32, 57 / 32, 17 / 8, 81 / 32]⟩

private theorem hcMidpointZ3Z4 : checkGSegCert certMidpointZ3Z4 = true := by
  norm_num [checkGSegCert_def, polyCoeffsQ_def, expTaylorQ_zero, expTaylorQ_succ,
    cpowQ_zero, cpowQ_succ, cmulQ_def, caddQ_def, certMidpointZ3Z4, List.range_succ]

/-- Midpoint witness from `\label{remark:connect}`: for `z3 = -1/2 + 2i` and
`z4 = 1/4 + (13/4)i`, the midpoint `(z3 + z4) / 2 = -1/8 + (21/8)i` satisfies
`0 < G 4 ((z3 + z4) / 2)` and hence `(z3 + z4) / 2 ∉ asRegion 4`. -/
theorem midpoint_z3_z4_not_mem_asRegion_four :
    let z3 : ℂ := ofRatPair (-1 / 2, 2)
    let z4 : ℂ := ofRatPair (1 / 4, 13 / 4)
    0 < G 4 ((z3 + z4) / 2) ∧ (z3 + z4) / 2 ∉ asRegion 4 := by
  dsimp only
  have hmid_eq :
      (ofRatPair (-1 / 2, 2) + ofRatPair (1 / 4, 13 / 4)) / 2 =
        ofRatPair certMidpointZ3Z4.p := by
    apply Complex.ext <;> simp [certMidpointZ3Z4, ofRatPair_def] <;> norm_num
  have hG_pos : 0 < G 4 ((ofRatPair (-1 / 2, 2) + ofRatPair (1 / 4, 13 / 4)) / 2) := by
    refine G_four_gt_zero_of_checkGSegCert hcMidpointZ3Z4 _ ?_
    rw [hmid_eq, sub_self, norm_zero]
    simp [certMidpointZ3Z4]
  refine ⟨hG_pos, fun hmem ↦ ?_⟩
  rw [mem_asRegion_iff] at hmem
  linarith

end Papers.arxiv_2205_10908
