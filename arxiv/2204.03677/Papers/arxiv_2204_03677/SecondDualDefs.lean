module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha Feigin, Martin Vrabec, "Bispectrality
   of $AG_2$ Calogero-Moser-Sutherland system", arXiv:2204.03677 (v1),
   https://arxiv.org/abs/2204.03677, DOI: https://doi.org/10.1007/s11040-022-09440-7. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03677.AG2WeylGroup

/-!
# Second Dual Difference Operator $\mathcal{D}_2$ for $AG_2$: Definitions, Symmetry, and Expansion

This module constructs, under standard Lean axioms, the second rational difference operator
$\mathcal{D}_2 = \sum_{\tau \in 2AG_2} a_\tau^{(2)}(z)(T_\tau - 1)$ for the configuration $AG_2$,
its coupling weights $\lambda_\tau = g_{\tau / 2}$, its rational coefficient functions
$a_\tau^{(2)}(z)$ on the three $W$-orbits $\{\pm 4\beta_j\}$, $\{\pm 2\beta_j\}$, and
$\{\pm 2\alpha_j\}$, its $G_2$ Weyl-group symmetry and total degree zero property, and the
degree-`(-1)` asymptotic expansion of $a_\tau^{(2)}(z)$.

## Main declarations

* `ag2SecondLambda`, `ag2SecondLambda_eq_couplingConst`, `ag2SecondLambda_four_smul_ag2Beta`,
  `ag2SecondLambda_two_smul_ag2Beta`, `ag2SecondLambda_two_smul_ag2Alpha`,
  `ag2SecondLambda_weylGroup`, `ag2SecondLambda_ne_zero`: coupling weights $\lambda_\tau =
  \frac{1}{4} m_{\tau/2}(m_{\tau/2} + 2m_\tau + 1)\tau^2$, orbit evaluations, $W$-invariance, and
  non-vanishing on `twoAG2Shifts ω`.
* `ag2SecondCoeff`, `ag2SecondCoeff_four_smul_ag2Beta`, `ag2SecondCoeff_neg_four_smul_ag2Beta`,
  `ag2SecondCoeff_two_smul_ag2Beta`, `ag2SecondCoeff_neg_two_smul_ag2Beta`,
  `ag2SecondCoeff_two_smul_ag2Alpha`, `ag2SecondCoeff_neg_two_smul_ag2Alpha`, `ag2SecondDualOp`:
  rational coefficients $a_\tau^{(2)}(z)$ and the difference operator $\mathcal{D}_2$.
* `ratMapLinearEquiv_ag2SecondCoeff`, `satisfiesSymmetryCond_ag2SecondCoeff`,
  `satisfiesDegreeZeroCond_ag2SecondCoeff`: $G_2$ Weyl equivariance $w a_\tau^{(2)} =
  a_{w\tau}^{(2)}$ and degree-zero condition $\deg a_\tau^{(2)} = 0$.
* `ag2SecondCoeff_four_smul_ag2Beta_zero_unrolled`,
  `ag2SecondCoeff_two_smul_ag2Beta_zero_unrolled`,
  `ag2SecondCoeff_two_smul_ag2Alpha_zero_unrolled`, `exists_ag2SecondCoeff_expanded`: explicit
  positive-root linear-factor decompositions on orbit representatives and the $z^{-1}$ asymptotic
  expansion of $a_\tau^{(2)}(z)$ across `twoAG2Shifts ω`.

## Source correspondence

In `AG2RationalBispectrality.tex` (`arXiv:2204.03677v1`),
Section 6 (, lines 1053–1131):

* Lines 1053–1061: `ag2SecondLambda`,
  `ag2SecondLambda_eq_couplingConst`, `ag2SecondLambda_four_smul_ag2Beta`,
  `ag2SecondLambda_two_smul_ag2Beta`, `ag2SecondLambda_two_smul_ag2Alpha`, `ag2SecondDualOp`.
* Lines 1063–1118:
  `ag2SecondCoeff`, `ag2SecondCoeff_four_smul_ag2Beta`, `ag2SecondCoeff_neg_four_smul_ag2Beta`,
  `ag2SecondCoeff_two_smul_ag2Beta`, `ag2SecondCoeff_neg_two_smul_ag2Beta`,
  `ag2SecondCoeff_two_smul_ag2Alpha`, `ag2SecondCoeff_neg_two_smul_ag2Alpha`.
* Lines 1124–1131: `ratMapLinearEquiv_ag2SecondCoeff`,
  `satisfiesSymmetryCond_ag2SecondCoeff`, `satisfiesDegreeZeroCond_ag2SecondCoeff`,
  `exists_ag2SecondCoeff_expanded`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_03677

/-! ### 1. Orbit Decomposition of `twoAG2Shifts ω` and Coupling Weights $\lambda_\tau$ -/

section OrbitsAndLambda

/-- Negation invariance of `ratLinFactor` in the direction argument:
`ratLinFactor (-γ) num pole = ratLinFactor γ (-num) (-pole)`. -/
theorem ratLinFactor_neg_left {n : ℕ} (γ : Fin n → ℂ) (num pole : ℂ) :
    ratLinFactor (-γ) num pole = ratLinFactor γ (-num) (-pole) := by
  have h := ratLinFactor_smul (c := -1) (by norm_num) γ (-num) (-pole)
  simpa using h

/-- Characterization of `twoAG2Shifts ω` as the union of the three scaled $G_2$ root orbits
$\{\pm 4\beta_j\}$, $\{\pm 2\beta_j\}$, and $\{\pm 2\alpha_j\}$. -/
theorem mem_twoAG2Shifts_iff_orbits {ω : ℂ} {τ : Fin 2 → ℂ} :
    τ ∈ twoAG2Shifts ω ↔
      (1 / 4 : ℂ) • τ ∈ g2ShortRoots ω ∨
      (1 / 2 : ℂ) • τ ∈ g2ShortRoots ω ∨
      (1 / 2 : ℂ) • τ ∈ g2LongRoots ω := by
  rw [mem_twoAG2Shifts]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rcases mem_ag2Roots.mp hu with hp | ⟨v, hv, rfl⟩
    · simp only [mem_ag2PosRoots, mem_g2PosRoots, mem_g2LongPosRoots, mem_g2ShortPosRoots,
        mem_a2PosRoots] at hp
      rcases hp with (⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩
      · refine Or.inr (Or.inr ?_)
        rw [smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
        exact mem_g2LongRoots.mpr ⟨j, Or.inl rfl⟩
      · refine Or.inr (Or.inl ?_)
        rw [smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
        exact mem_g2ShortRoots.mpr ⟨j, Or.inl rfl⟩
      · refine Or.inl ?_
        rw [smul_smul, smul_smul, show (1 / 4 : ℂ) * 2 * 2 = 1 by norm_num, one_smul]
        exact mem_g2ShortRoots.mpr ⟨j, Or.inl rfl⟩
    · simp only [mem_ag2PosRoots, mem_g2PosRoots, mem_g2LongPosRoots, mem_g2ShortPosRoots,
        mem_a2PosRoots] at hv
      rcases hv with (⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩
      · refine Or.inr (Or.inr ?_)
        rw [smul_neg, smul_neg, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
        exact mem_g2LongRoots.mpr ⟨j, Or.inr rfl⟩
      · refine Or.inr (Or.inl ?_)
        rw [smul_neg, smul_neg, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
        exact mem_g2ShortRoots.mpr ⟨j, Or.inr rfl⟩
      · refine Or.inl ?_
        rw [smul_neg, smul_neg, smul_smul, smul_smul,
          show (1 / 4 : ℂ) * 2 * 2 = 1 by norm_num, one_smul]
        exact mem_g2ShortRoots.mpr ⟨j, Or.inr rfl⟩
  · rintro (h4 | h2s | h2l)
    · rcases mem_g2ShortRoots.mp h4 with ⟨j, hj | hj⟩
      · refine ⟨(2 : ℂ) • ag2Beta ω j,
          mem_ag2Roots.mpr (Or.inl (mem_ag2PosRoots.mpr (Or.inr (mem_a2PosRoots.mpr ⟨j, rfl⟩)))),
          ?_⟩
        rw [← hj, smul_smul, smul_smul]; norm_num
      · refine ⟨-((2 : ℂ) • ag2Beta ω j),
          mem_ag2Roots.mpr (Or.inr ⟨(2 : ℂ) • ag2Beta ω j,
            mem_ag2PosRoots.mpr (Or.inr (mem_a2PosRoots.mpr ⟨j, rfl⟩)), rfl⟩), ?_⟩
        calc (2 : ℂ) • (-((2 : ℂ) • ag2Beta ω j))
            = (4 : ℂ) • (-ag2Beta ω j) := by rw [smul_neg, smul_smul, ← smul_neg]; norm_num
          _ = (4 : ℂ) • ((1 / 4 : ℂ) • τ) := by rw [hj]
          _ = τ := by rw [smul_smul]; norm_num
    · rcases mem_g2ShortRoots.mp h2s with ⟨j, hj | hj⟩
      · refine ⟨ag2Beta ω j, mem_ag2Roots.mpr (Or.inl (mem_ag2PosRoots.mpr
          (Or.inl (mem_g2PosRoots.mpr (Or.inr (mem_g2ShortPosRoots.mpr ⟨j, rfl⟩)))))), ?_⟩
        rw [← hj, smul_smul]; norm_num
      · refine ⟨-ag2Beta ω j, mem_ag2Roots.mpr (Or.inr ⟨ag2Beta ω j, mem_ag2PosRoots.mpr
          (Or.inl (mem_g2PosRoots.mpr (Or.inr (mem_g2ShortPosRoots.mpr ⟨j, rfl⟩)))), rfl⟩), ?_⟩
        rw [← hj, smul_smul]; norm_num
    · rcases mem_g2LongRoots.mp h2l with ⟨j, hj | hj⟩
      · refine ⟨ag2Alpha ω j, mem_ag2Roots.mpr (Or.inl (mem_ag2PosRoots.mpr
          (Or.inl (mem_g2PosRoots.mpr (Or.inl (mem_g2LongPosRoots.mpr ⟨j, rfl⟩)))))), ?_⟩
        rw [← hj, smul_smul]; norm_num
      · refine ⟨-ag2Alpha ω j, mem_ag2Roots.mpr (Or.inr ⟨ag2Alpha ω j, mem_ag2PosRoots.mpr
          (Or.inl (mem_g2PosRoots.mpr (Or.inl (mem_g2LongPosRoots.mpr ⟨j, rfl⟩)))), rfl⟩), ?_⟩
        rw [← hj, smul_smul]; norm_num

theorem four_smul_ag2Beta_mem_twoAG2Shifts (ω : ℂ) (j : Fin 3) :
    (4 : ℂ) • ag2Beta ω j ∈ twoAG2Shifts ω :=
  mem_twoAG2Shifts_iff_orbits.mpr <| Or.inl <| by
    rw [smul_smul, show (1 / 4 : ℂ) * 4 = 1 by norm_num, one_smul]
    exact mem_g2ShortRoots.mpr ⟨j, Or.inl rfl⟩

theorem neg_four_smul_ag2Beta_mem_twoAG2Shifts (ω : ℂ) (j : Fin 3) :
    -((4 : ℂ) • ag2Beta ω j) ∈ twoAG2Shifts ω :=
  mem_twoAG2Shifts_iff_orbits.mpr <| Or.inl <| by
    rw [smul_neg, smul_smul, show (1 / 4 : ℂ) * 4 = 1 by norm_num, one_smul]
    exact mem_g2ShortRoots.mpr ⟨j, Or.inr rfl⟩

theorem two_smul_ag2Beta_mem_twoAG2Shifts (ω : ℂ) (j : Fin 3) :
    (2 : ℂ) • ag2Beta ω j ∈ twoAG2Shifts ω :=
  mem_twoAG2Shifts_iff_orbits.mpr <| Or.inr <| Or.inl <| by
    rw [smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
    exact mem_g2ShortRoots.mpr ⟨j, Or.inl rfl⟩

theorem neg_two_smul_ag2Beta_mem_twoAG2Shifts (ω : ℂ) (j : Fin 3) :
    -((2 : ℂ) • ag2Beta ω j) ∈ twoAG2Shifts ω :=
  mem_twoAG2Shifts_iff_orbits.mpr <| Or.inr <| Or.inl <| by
    rw [smul_neg, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
    exact mem_g2ShortRoots.mpr ⟨j, Or.inr rfl⟩

theorem two_smul_ag2Alpha_mem_twoAG2Shifts (ω : ℂ) (j : Fin 3) :
    (2 : ℂ) • ag2Alpha ω j ∈ twoAG2Shifts ω :=
  mem_twoAG2Shifts_iff_orbits.mpr <| Or.inr <| Or.inr <| by
    rw [smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
    exact mem_g2LongRoots.mpr ⟨j, Or.inl rfl⟩

theorem neg_two_smul_ag2Alpha_mem_twoAG2Shifts (ω : ℂ) (j : Fin 3) :
    -((2 : ℂ) • ag2Alpha ω j) ∈ twoAG2Shifts ω :=
  mem_twoAG2Shifts_iff_orbits.mpr <| Or.inr <| Or.inr <| by
    rw [smul_neg, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
    exact mem_g2LongRoots.mpr ⟨j, Or.inr rfl⟩

private lemma quarter_notMem_g2ShortRoots_of_half_short {ω : ℂ} (hω : ω ≠ 0) {τ : Fin 2 → ℂ}
    (h : (1 / 2 : ℂ) • τ ∈ g2ShortRoots ω) : (1 / 4 : ℂ) • τ ∉ g2ShortRoots ω := by
  intro h4
  have h1 := bilinPair_self_of_mem_g2ShortRoots h
  have h2 := bilinPair_self_of_mem_g2ShortRoots h4
  rw [bilinPair_smul_left, bilinPair_smul_right] at h1 h2
  exact pow_ne_zero 2 hω (by linear_combination (4 * h1 - 16 * h2) / 12)

private lemma quarter_notMem_g2ShortRoots_of_half_long {ω : ℂ} (hω : ω ≠ 0) {τ : Fin 2 → ℂ}
    (h : (1 / 2 : ℂ) • τ ∈ g2LongRoots ω) : (1 / 4 : ℂ) • τ ∉ g2ShortRoots ω := by
  intro h4
  have h1 := bilinPair_self_of_mem_g2LongRoots h
  have h2 := bilinPair_self_of_mem_g2ShortRoots h4
  rw [bilinPair_smul_left, bilinPair_smul_right] at h1 h2
  exact pow_ne_zero 2 hω (by linear_combination (4 * h1 - 16 * h2) / 4)

/-- Every shift `τ ∈ twoAG2Shifts ω` (`ω ≠ 0`) lies in the `weylGroup (ag2Config ω hω m hm)`-orbit
of `(4 : ℂ) • ag2Beta ω 0`, `(2 : ℂ) • ag2Beta ω 0`, or `(2 : ℂ) • ag2Alpha ω 0`. -/
theorem exists_weylGroup_rep_of_mem_twoAG2Shifts {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m)
    {τ : Fin 2 → ℂ} (hτ : τ ∈ twoAG2Shifts ω) :
    ∃ w ∈ weylGroup (ag2Config ω hω m hm),
      τ = w ((4 : ℂ) • ag2Beta ω 0) ∨
      τ = w ((2 : ℂ) • ag2Beta ω 0) ∨
      τ = w ((2 : ℂ) • ag2Alpha ω 0) := by
  rcases mem_twoAG2Shifts_iff_orbits.mp hτ with h4 | h2s | h2l
  · obtain ⟨w, hw, heq⟩ := exists_weylGroup_ag2Beta_zero hω m hm h4
    exact ⟨w, hw, Or.inl (by rw [map_smul, heq, smul_smul]; norm_num)⟩
  · obtain ⟨w, hw, heq⟩ := exists_weylGroup_ag2Beta_zero hω m hm h2s
    exact ⟨w, hw, Or.inr (Or.inl (by rw [map_smul, heq, smul_smul]; norm_num))⟩
  · obtain ⟨w, hw, heq⟩ := exists_weylGroup_ag2Alpha_zero hω m hm h2l
    exact ⟨w, hw, Or.inr (Or.inr (by rw [map_smul, heq, smul_smul]; norm_num))⟩

/-- Coupling weight $\lambda_\tau = \frac{1}{4} m_{\tau/2}(m_{\tau/2} + 2m_\tau + 1)\tau^2$
for the second difference operator $\mathcal{D}_2$ on $AG_2$. -/
noncomputable def ag2SecondLambda (ω : ℂ) (m : ℕ) (τ : Fin 2 → ℂ) : ℂ :=
  (1 / 4 : ℂ) * (ag2Mult ω m ((1 / 2 : ℂ) • τ) : ℂ) *
    ((ag2Mult ω m ((1 / 2 : ℂ) • τ) + 2 * ag2Mult ω m τ + 1 : ℕ) : ℂ) *
    bilinPair τ τ

theorem ag2SecondLambda_def (ω : ℂ) (m : ℕ) (τ : Fin 2 → ℂ) :
    ag2SecondLambda ω m τ =
      (1 / 4 : ℂ) * (ag2Mult ω m ((1 / 2 : ℂ) • τ) : ℂ) *
        ((ag2Mult ω m ((1 / 2 : ℂ) • τ) + 2 * ag2Mult ω m τ + 1 : ℕ) : ℂ) *
        bilinPair τ τ := by rfl

/-- Identification $\lambda_\tau = g_{\tau / 2}$ with the `RootConfig` coupling constant of
`ag2Config ω hω m hm`. -/
theorem ag2SecondLambda_eq_couplingConst {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m)
    (τ : Fin 2 → ℂ) :
    ag2SecondLambda ω m τ = (ag2Config ω hω m hm).couplingConst ((1 / 2 : ℂ) • τ) := by
  rw [ag2SecondLambda_def, RootConfig.couplingConst_def, ag2Config_mult,
    smul_smul, show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num, one_smul,
    bilinPair_smul_left, bilinPair_smul_right]
  ring

/-- Negation invariance $\lambda_{-\tau} = \lambda_\tau$. -/
@[simp]
theorem ag2SecondLambda_neg (ω : ℂ) (m : ℕ) (τ : Fin 2 → ℂ) :
    ag2SecondLambda ω m (-τ) = ag2SecondLambda ω m τ := by
  rw [ag2SecondLambda_def, ag2SecondLambda_def, smul_neg, ag2Mult_neg, ag2Mult_neg,
    bilinPair_neg_left, bilinPair_neg_right, neg_neg]

private lemma ag2SecondLambda_weylGroup_of_subset {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) {cfg : RootConfig 2}
    (hsub : cfg.roots ⊆ ag2Roots ω) {w : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)}
    (hw : w ∈ weylGroup cfg) (τ : Fin 2 → ℂ) :
    ag2SecondLambda ω m (w τ) = ag2SecondLambda ω m τ := by
  rw [ag2SecondLambda_def, ag2SecondLambda_def, ← map_smul,
    ag2Mult_weylGroup_of_subset hω m hsub hw, ag2Mult_weylGroup_of_subset hω m hsub hw,
    bilinPair_weylGroup hw]

/-- Weyl-group invariance $\lambda_{w\tau} = \lambda_\tau$ for `w ∈ weylGroup (ag2Config ...)`. -/
theorem ag2SecondLambda_weylGroup {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m)
    {w : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)} (hw : w ∈ weylGroup (ag2Config ω hω m hm))
    (τ : Fin 2 → ℂ) :
    ag2SecondLambda ω m (w τ) = ag2SecondLambda ω m τ :=
  ag2SecondLambda_weylGroup_of_subset hω m (by simp) hw τ

/-- Explicit value $\lambda_{4\beta_j} = 8\beta_j^2$. -/
theorem ag2SecondLambda_four_smul_ag2Beta {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (j : Fin 3) :
    ag2SecondLambda ω m ((4 : ℂ) • ag2Beta ω j) =
      8 * bilinPair (ag2Beta ω j) (ag2Beta ω j) := by
  have h4 : (4 : ℂ) • ag2Beta ω j = (2 : ℂ) • ((2 : ℂ) • ag2Beta ω j) := by
    rw [smul_smul]; norm_num
  have h2 : (1 / 2 : ℂ) • ((4 : ℂ) • ag2Beta ω j) = (2 : ℂ) • ag2Beta ω j := by
    rw [smul_smul]; norm_num
  rw [ag2SecondLambda_def, h2, ag2Mult_two_smul_ag2Beta hω, h4, ag2Mult_four_smul_ag2Beta hω,
    bilinPair_smul_left, bilinPair_smul_right, bilinPair_smul_left, bilinPair_smul_right]
  norm_num
  ring

theorem ag2SecondLambda_neg_four_smul_ag2Beta {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (j : Fin 3) :
    ag2SecondLambda ω m (-((4 : ℂ) • ag2Beta ω j)) =
      8 * bilinPair (ag2Beta ω j) (ag2Beta ω j) := by
  rw [ag2SecondLambda_neg, ag2SecondLambda_four_smul_ag2Beta hω]

/-- Explicit value $\lambda_{2\beta_j} = 9m(m + 1)\beta_j^2$. -/
theorem ag2SecondLambda_two_smul_ag2Beta {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (j : Fin 3) :
    ag2SecondLambda ω m ((2 : ℂ) • ag2Beta ω j) =
      9 * (m : ℂ) * (m + 1 : ℂ) * bilinPair (ag2Beta ω j) (ag2Beta ω j) := by
  have h1 : (1 / 2 : ℂ) • ((2 : ℂ) • ag2Beta ω j) = ag2Beta ω j := by
    rw [smul_smul]; norm_num
  rw [ag2SecondLambda_def, h1, ag2Mult_ag2Beta hω, ag2Mult_two_smul_ag2Beta hω,
    bilinPair_smul_left, bilinPair_smul_right]
  push_cast
  ring

theorem ag2SecondLambda_neg_two_smul_ag2Beta {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (j : Fin 3) :
    ag2SecondLambda ω m (-((2 : ℂ) • ag2Beta ω j)) =
      9 * (m : ℂ) * (m + 1 : ℂ) * bilinPair (ag2Beta ω j) (ag2Beta ω j) := by
  rw [ag2SecondLambda_neg, ag2SecondLambda_two_smul_ag2Beta hω]

/-- Explicit value $\lambda_{2\alpha_j} = m(m + 1)\alpha_j^2$. -/
theorem ag2SecondLambda_two_smul_ag2Alpha {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (j : Fin 3) :
    ag2SecondLambda ω m ((2 : ℂ) • ag2Alpha ω j) =
      (m : ℂ) * (m + 1 : ℂ) * bilinPair (ag2Alpha ω j) (ag2Alpha ω j) := by
  have h1 : (1 / 2 : ℂ) • ((2 : ℂ) • ag2Alpha ω j) = ag2Alpha ω j := by
    rw [smul_smul]; norm_num
  rw [ag2SecondLambda_def, h1, ag2Mult_ag2Alpha, ag2Mult_two_smul_ag2Alpha hω,
    bilinPair_smul_left, bilinPair_smul_right]
  push_cast
  ring

theorem ag2SecondLambda_neg_two_smul_ag2Alpha {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (j : Fin 3) :
    ag2SecondLambda ω m (-((2 : ℂ) • ag2Alpha ω j)) =
      (m : ℂ) * (m + 1 : ℂ) * bilinPair (ag2Alpha ω j) (ag2Alpha ω j) := by
  rw [ag2SecondLambda_neg, ag2SecondLambda_two_smul_ag2Alpha hω]

/-- Outside `twoAG2Shifts ω`, `ag2SecondLambda ω m τ = 0`. -/
theorem ag2SecondLambda_of_notMem_twoAG2Shifts {ω : ℂ} {m : ℕ} {τ : Fin 2 → ℂ}
    (hτ : τ ∉ twoAG2Shifts ω) : ag2SecondLambda ω m τ = 0 := by
  have hnot : (1 / 2 : ℂ) • τ ∉ ag2Roots ω := fun hm ↦
    hτ (mem_twoAG2Shifts.mpr ⟨(1 / 2 : ℂ) • τ, hm, by rw [smul_smul]; norm_num⟩)
  rw [ag2SecondLambda_def, ag2Mult_of_notMem hnot]
  simp

/-- Non-vanishing of $\lambda_\tau$ for `ω ≠ 0`, `1 ≤ m`, and `τ ∈ twoAG2Shifts ω`. -/
theorem ag2SecondLambda_ne_zero {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    {τ : Fin 2 → ℂ} (hτ : τ ∈ twoAG2Shifts ω) : ag2SecondLambda ω m τ ≠ 0 := by
  obtain ⟨w, hw, rfl | rfl | rfl⟩ := exists_weylGroup_rep_of_mem_twoAG2Shifts hω m hm hτ <;>
    rw [ag2SecondLambda_weylGroup hω m hm hw]
  · rw [ag2SecondLambda_four_smul_ag2Beta hω]
    exact mul_ne_zero (by norm_num) (bilinPair_ag2Beta_self_ne_zero hω 0)
  · rw [ag2SecondLambda_two_smul_ag2Beta hω]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_)
      (bilinPair_ag2Beta_self_ne_zero hω 0)
    · exact Nat.cast_ne_zero.mpr (by omega)
    · exact_mod_cast (by omega : m + 1 ≠ 0)
  · rw [ag2SecondLambda_two_smul_ag2Alpha hω]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (bilinPair_ag2Alpha_self_ne_zero hω 0)
    · exact Nat.cast_ne_zero.mpr (by omega)
    · exact_mod_cast (by omega : m + 1 ≠ 0)

end OrbitsAndLambda

/-! ### 2. Coefficient Functions $a_\tau^{(2)}(z)$, Operator $\mathcal{D}_2$, Symmetry & Degree -/

section SecondCoeffAndOperator

private noncomputable def coeffBranch4Beta (ω : ℂ) (m : ℕ) (τ : Fin 2 → ℂ) : RatFuncn 2 := by
  classical
  let u := (1 / 4 : ℂ) • τ
  exact algebraMap ℂ (RatFuncn 2) (ag2SecondLambda ω m τ) *
    (∏ γ ∈ (g2LongRoots ω).filter (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = 2),
      ratLinFactor γ ((m : ℂ) * bilinPair γ γ) 0 *
        ratLinFactor γ ((m : ℂ) * bilinPair γ γ) (-bilinPair γ γ)) *
    (∏ γ ∈ (g2ShortRoots ω).filter (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = 2),
      ratLinFactor γ ((3 * (m : ℂ) + 2) * bilinPair γ γ) 0 *
        ratLinFactor γ (3 * (m : ℂ) * bilinPair γ γ) (-bilinPair γ γ)) *
    (ratLinFactor u ((3 * (m : ℂ) + 2) * bilinPair u u) 0 *
      ratLinFactor u (3 * (m : ℂ) * bilinPair u u) (-bilinPair u u) *
      ratLinFactor u ((3 * (m : ℂ) + 2) * bilinPair u u) (-2 * bilinPair u u) *
      ratLinFactor u (3 * (m : ℂ) * bilinPair u u) (-3 * bilinPair u u))

private noncomputable def coeffBranch2Beta (ω : ℂ) (m : ℕ) (τ : Fin 2 → ℂ) : RatFuncn 2 := by
  classical
  let u := (1 / 2 : ℂ) • τ
  exact algebraMap ℂ (RatFuncn 2) (ag2SecondLambda ω m τ) *
    (∏ γ ∈ (g2LongRoots ω).filter (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = 0),
      ratLinFactor γ ((2 / 3 : ℂ) * bilinPair γ γ) (bilinPair γ γ)) *
    (∏ γ ∈ (g2LongRoots ω).filter (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = 1),
      ratLinFactor γ ((m : ℂ) * bilinPair γ γ) 0) *
    (∏ γ ∈ (g2ShortRoots ω).filter (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = 1),
      ratLinFactor γ ((3 * (m : ℂ) + 2) * bilinPair γ γ) 0 *
        ratLinFactor γ (-(3 * (m : ℂ)) * bilinPair γ γ) (-2 * bilinPair γ γ) *
        ratLinFactor γ ((3 * (m : ℂ) - 1) * bilinPair γ γ) (bilinPair γ γ)) *
    (ratLinFactor u ((3 * (m : ℂ) + 2) * bilinPair u u) 0 *
      ratLinFactor u (3 * (m : ℂ) * bilinPair u u) (-bilinPair u u) *
      ratLinFactor u (-4 * bilinPair u u) (-3 * bilinPair u u) *
      ratLinFactor u (4 * bilinPair u u) (bilinPair u u))

private noncomputable def coeffBranch2Alpha (ω : ℂ) (m : ℕ) (τ : Fin 2 → ℂ) : RatFuncn 2 := by
  classical
  let u := (1 / 2 : ℂ) • τ
  exact algebraMap ℂ (RatFuncn 2) (ag2SecondLambda ω m τ) *
    (∏ γ ∈ (g2ShortRoots ω).filter (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = 3),
      ratLinFactor γ ((3 * (m : ℂ) + 2) * bilinPair γ γ) 0 *
        ratLinFactor γ ((3 * (m : ℂ) + 1) * bilinPair γ γ) (-bilinPair γ γ) *
        ratLinFactor γ (3 * (m : ℂ) * bilinPair γ γ) (-2 * bilinPair γ γ)) *
    (∏ γ ∈ (g2ShortRoots ω).filter (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = 0),
      ratLinFactor γ (6 * bilinPair γ γ) (bilinPair γ γ)) *
    (∏ γ ∈ (g2LongRoots ω).filter (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = 1),
      ratLinFactor γ ((m : ℂ) * bilinPair γ γ) 0) *
    (ratLinFactor u ((m : ℂ) * bilinPair u u) 0 *
      ratLinFactor u ((m : ℂ) * bilinPair u u) (-bilinPair u u))

/-- Rational coefficient function $a_\tau^{(2)}(z) \in \mathbb{C}(z_1, z_2)$ of the second
difference operator $\mathcal{D}_2$ on $AG_2$, supported on `twoAG2Shifts ω`. -/
noncomputable def ag2SecondCoeff (ω : ℂ) (m : ℕ) (τ : Fin 2 → ℂ) : RatFuncn 2 := by
  classical
  exact if (1 / 4 : ℂ) • τ ∈ g2ShortRoots ω then coeffBranch4Beta ω m τ
    else if (1 / 2 : ℂ) • τ ∈ g2ShortRoots ω then coeffBranch2Beta ω m τ
    else if (1 / 2 : ℂ) • τ ∈ g2LongRoots ω then coeffBranch2Alpha ω m τ
    else 0

private lemma ag2SecondCoeff_of_quarter_short {ω : ℂ} {m : ℕ} {τ : Fin 2 → ℂ}
    (h : (1 / 4 : ℂ) • τ ∈ g2ShortRoots ω) :
    ag2SecondCoeff ω m τ = coeffBranch4Beta ω m τ := by
  classical simp only [ag2SecondCoeff, h, ↓reduceIte]

private lemma ag2SecondCoeff_of_half_short {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} {τ : Fin 2 → ℂ}
    (h : (1 / 2 : ℂ) • τ ∈ g2ShortRoots ω) :
    ag2SecondCoeff ω m τ = coeffBranch2Beta ω m τ := by
  have hnot4 := quarter_notMem_g2ShortRoots_of_half_short hω h
  classical simp only [ag2SecondCoeff, hnot4, h, ↓reduceIte]

private lemma ag2SecondCoeff_of_half_long {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} {τ : Fin 2 → ℂ}
    (h : (1 / 2 : ℂ) • τ ∈ g2LongRoots ω) :
    ag2SecondCoeff ω m τ = coeffBranch2Alpha ω m τ := by
  have hnot4 := quarter_notMem_g2ShortRoots_of_half_long hω h
  have hnotS : (1 / 2 : ℂ) • τ ∉ g2ShortRoots ω :=
    Finset.disjoint_left.mp (disjoint_g2LongRoots_g2ShortRoots hω) h
  classical simp only [ag2SecondCoeff, hnot4, hnotS, h, ↓reduceIte]

/-- Outside `twoAG2Shifts ω`, `ag2SecondCoeff ω m τ = 0`. -/
theorem ag2SecondCoeff_of_notMem_twoAG2Shifts {ω : ℂ} {m : ℕ} {τ : Fin 2 → ℂ}
    (hτ : τ ∉ twoAG2Shifts ω) : ag2SecondCoeff ω m τ = 0 := by
  rw [mem_twoAG2Shifts_iff_orbits] at hτ
  push Not at hτ
  classical simp only [ag2SecondCoeff, hτ.1, hτ.2.1, hτ.2.2, ↓reduceIte]

/-- Explicit defining formula for $a_{4\beta_j}^{(2)}(z)$. -/
theorem ag2SecondCoeff_four_smul_ag2Beta {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (j : Fin 3) :
    ag2SecondCoeff ω m ((4 : ℂ) • ag2Beta ω j) = by
      classical
      let τ := (4 : ℂ) • ag2Beta ω j
      let b2 := bilinPair (ag2Beta ω j) (ag2Beta ω j)
      exact algebraMap ℂ (RatFuncn 2) (ag2SecondLambda ω m τ) *
        (∏ γ ∈ (g2LongRoots ω).filter (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = 2),
          ratLinFactor γ ((m : ℂ) * bilinPair γ γ) 0 *
            ratLinFactor γ ((m : ℂ) * bilinPair γ γ) (-bilinPair γ γ)) *
        (∏ γ ∈ (g2ShortRoots ω).filter (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = 2),
          ratLinFactor γ ((3 * (m : ℂ) + 2) * bilinPair γ γ) 0 *
            ratLinFactor γ (3 * (m : ℂ) * bilinPair γ γ) (-bilinPair γ γ)) *
        (ratLinFactor (ag2Beta ω j) ((3 * (m : ℂ) + 2) * b2) 0 *
          ratLinFactor (ag2Beta ω j) (3 * (m : ℂ) * b2) (-b2) *
          ratLinFactor (ag2Beta ω j) ((3 * (m : ℂ) + 2) * b2) (-2 * b2) *
          ratLinFactor (ag2Beta ω j) (3 * (m : ℂ) * b2) (-3 * b2)) := by
  let _ := hω
  have hq : (1 / 4 : ℂ) • ((4 : ℂ) • ag2Beta ω j) = ag2Beta ω j := by
    rw [smul_smul]; norm_num
  have hmem : (1 / 4 : ℂ) • ((4 : ℂ) • ag2Beta ω j) ∈ g2ShortRoots ω := by
    rw [hq]; exact mem_g2ShortRoots.mpr ⟨j, Or.inl rfl⟩
  rw [ag2SecondCoeff_of_quarter_short hmem]
  classical
  dsimp only [coeffBranch4Beta]
  rw [hq]

/-- Explicit defining formula for $a_{-4\beta_j}^{(2)}(z)$. -/
theorem ag2SecondCoeff_neg_four_smul_ag2Beta {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (j : Fin 3) :
    ag2SecondCoeff ω m (-((4 : ℂ) • ag2Beta ω j)) = by
      classical
      let τ := -((4 : ℂ) • ag2Beta ω j)
      let b2 := bilinPair (ag2Beta ω j) (ag2Beta ω j)
      exact algebraMap ℂ (RatFuncn 2) (ag2SecondLambda ω m τ) *
        (∏ γ ∈ (g2LongRoots ω).filter (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = 2),
          ratLinFactor γ ((m : ℂ) * bilinPair γ γ) 0 *
            ratLinFactor γ ((m : ℂ) * bilinPair γ γ) (-bilinPair γ γ)) *
        (∏ γ ∈ (g2ShortRoots ω).filter (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = 2),
          ratLinFactor γ ((3 * (m : ℂ) + 2) * bilinPair γ γ) 0 *
            ratLinFactor γ (3 * (m : ℂ) * bilinPair γ γ) (-bilinPair γ γ)) *
        (ratLinFactor (-ag2Beta ω j) ((3 * (m : ℂ) + 2) * b2) 0 *
          ratLinFactor (-ag2Beta ω j) (3 * (m : ℂ) * b2) (-b2) *
          ratLinFactor (-ag2Beta ω j) ((3 * (m : ℂ) + 2) * b2) (-2 * b2) *
          ratLinFactor (-ag2Beta ω j) (3 * (m : ℂ) * b2) (-3 * b2)) := by
  let _ := hω
  have hq : (1 / 4 : ℂ) • (-((4 : ℂ) • ag2Beta ω j)) = -ag2Beta ω j := by
    rw [smul_neg, smul_smul]; norm_num
  have hmem : (1 / 4 : ℂ) • (-((4 : ℂ) • ag2Beta ω j)) ∈ g2ShortRoots ω := by
    rw [hq]; exact mem_g2ShortRoots.mpr ⟨j, Or.inr rfl⟩
  rw [ag2SecondCoeff_of_quarter_short hmem]
  classical
  dsimp only [coeffBranch4Beta]
  rw [hq, bilinPair_neg_left, bilinPair_neg_right, neg_neg]

/-- Explicit defining formula for $a_{2\beta_j}^{(2)}(z)$. -/
theorem ag2SecondCoeff_two_smul_ag2Beta {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (j : Fin 3) :
    ag2SecondCoeff ω m ((2 : ℂ) • ag2Beta ω j) = by
      classical
      let τ := (2 : ℂ) • ag2Beta ω j
      let b2 := bilinPair (ag2Beta ω j) (ag2Beta ω j)
      exact algebraMap ℂ (RatFuncn 2) (ag2SecondLambda ω m τ) *
        (∏ γ ∈ (g2LongRoots ω).filter (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = 0),
          ratLinFactor γ ((2 / 3 : ℂ) * bilinPair γ γ) (bilinPair γ γ)) *
        (∏ γ ∈ (g2LongRoots ω).filter (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = 1),
          ratLinFactor γ ((m : ℂ) * bilinPair γ γ) 0) *
        (∏ γ ∈ (g2ShortRoots ω).filter (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = 1),
          ratLinFactor γ ((3 * (m : ℂ) + 2) * bilinPair γ γ) 0 *
            ratLinFactor γ (-(3 * (m : ℂ)) * bilinPair γ γ) (-2 * bilinPair γ γ) *
            ratLinFactor γ ((3 * (m : ℂ) - 1) * bilinPair γ γ) (bilinPair γ γ)) *
        (ratLinFactor (ag2Beta ω j) ((3 * (m : ℂ) + 2) * b2) 0 *
          ratLinFactor (ag2Beta ω j) (3 * (m : ℂ) * b2) (-b2) *
          ratLinFactor (ag2Beta ω j) (-4 * b2) (-3 * b2) *
          ratLinFactor (ag2Beta ω j) (4 * b2) b2) := by
  have hh : (1 / 2 : ℂ) • ((2 : ℂ) • ag2Beta ω j) = ag2Beta ω j := by
    rw [smul_smul]; norm_num
  have hmem : (1 / 2 : ℂ) • ((2 : ℂ) • ag2Beta ω j) ∈ g2ShortRoots ω := by
    rw [hh]; exact mem_g2ShortRoots.mpr ⟨j, Or.inl rfl⟩
  rw [ag2SecondCoeff_of_half_short hω hmem]
  classical
  dsimp only [coeffBranch2Beta]
  rw [hh]

/-- Explicit defining formula for $a_{-2\beta_j}^{(2)}(z)$. -/
theorem ag2SecondCoeff_neg_two_smul_ag2Beta {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (j : Fin 3) :
    ag2SecondCoeff ω m (-((2 : ℂ) • ag2Beta ω j)) = by
      classical
      let τ := -((2 : ℂ) • ag2Beta ω j)
      let b2 := bilinPair (ag2Beta ω j) (ag2Beta ω j)
      exact algebraMap ℂ (RatFuncn 2) (ag2SecondLambda ω m τ) *
        (∏ γ ∈ (g2LongRoots ω).filter (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = 0),
          ratLinFactor γ ((2 / 3 : ℂ) * bilinPair γ γ) (bilinPair γ γ)) *
        (∏ γ ∈ (g2LongRoots ω).filter (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = 1),
          ratLinFactor γ ((m : ℂ) * bilinPair γ γ) 0) *
        (∏ γ ∈ (g2ShortRoots ω).filter (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = 1),
          ratLinFactor γ ((3 * (m : ℂ) + 2) * bilinPair γ γ) 0 *
            ratLinFactor γ (-(3 * (m : ℂ)) * bilinPair γ γ) (-2 * bilinPair γ γ) *
            ratLinFactor γ ((3 * (m : ℂ) - 1) * bilinPair γ γ) (bilinPair γ γ)) *
        (ratLinFactor (-ag2Beta ω j) ((3 * (m : ℂ) + 2) * b2) 0 *
          ratLinFactor (-ag2Beta ω j) (3 * (m : ℂ) * b2) (-b2) *
          ratLinFactor (-ag2Beta ω j) (-4 * b2) (-3 * b2) *
          ratLinFactor (-ag2Beta ω j) (4 * b2) b2) := by
  have hh : (1 / 2 : ℂ) • (-((2 : ℂ) • ag2Beta ω j)) = -ag2Beta ω j := by
    rw [smul_neg, smul_smul]; norm_num
  have hmem : (1 / 2 : ℂ) • (-((2 : ℂ) • ag2Beta ω j)) ∈ g2ShortRoots ω := by
    rw [hh]; exact mem_g2ShortRoots.mpr ⟨j, Or.inr rfl⟩
  rw [ag2SecondCoeff_of_half_short hω hmem]
  classical
  dsimp only [coeffBranch2Beta]
  rw [hh, bilinPair_neg_left, bilinPair_neg_right, neg_neg]

/-- Explicit defining formula for $a_{2\alpha_j}^{(2)}(z)$. -/
theorem ag2SecondCoeff_two_smul_ag2Alpha {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (j : Fin 3) :
    ag2SecondCoeff ω m ((2 : ℂ) • ag2Alpha ω j) = by
      classical
      let τ := (2 : ℂ) • ag2Alpha ω j
      let a2 := bilinPair (ag2Alpha ω j) (ag2Alpha ω j)
      exact algebraMap ℂ (RatFuncn 2) (ag2SecondLambda ω m τ) *
        (∏ γ ∈ (g2ShortRoots ω).filter (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = 3),
          ratLinFactor γ ((3 * (m : ℂ) + 2) * bilinPair γ γ) 0 *
            ratLinFactor γ ((3 * (m : ℂ) + 1) * bilinPair γ γ) (-bilinPair γ γ) *
            ratLinFactor γ (3 * (m : ℂ) * bilinPair γ γ) (-2 * bilinPair γ γ)) *
        (∏ γ ∈ (g2ShortRoots ω).filter (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = 0),
          ratLinFactor γ (6 * bilinPair γ γ) (bilinPair γ γ)) *
        (∏ γ ∈ (g2LongRoots ω).filter (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = 1),
          ratLinFactor γ ((m : ℂ) * bilinPair γ γ) 0) *
        (ratLinFactor (ag2Alpha ω j) ((m : ℂ) * a2) 0 *
          ratLinFactor (ag2Alpha ω j) ((m : ℂ) * a2) (-a2)) := by
  have hh : (1 / 2 : ℂ) • ((2 : ℂ) • ag2Alpha ω j) = ag2Alpha ω j := by
    rw [smul_smul]; norm_num
  have hmem : (1 / 2 : ℂ) • ((2 : ℂ) • ag2Alpha ω j) ∈ g2LongRoots ω := by
    rw [hh]; exact mem_g2LongRoots.mpr ⟨j, Or.inl rfl⟩
  rw [ag2SecondCoeff_of_half_long hω hmem]
  classical
  dsimp only [coeffBranch2Alpha]
  rw [hh]

/-- Explicit defining formula for $a_{-2\alpha_j}^{(2)}(z)$. -/
theorem ag2SecondCoeff_neg_two_smul_ag2Alpha {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (j : Fin 3) :
    ag2SecondCoeff ω m (-((2 : ℂ) • ag2Alpha ω j)) = by
      classical
      let τ := -((2 : ℂ) • ag2Alpha ω j)
      let a2 := bilinPair (ag2Alpha ω j) (ag2Alpha ω j)
      exact algebraMap ℂ (RatFuncn 2) (ag2SecondLambda ω m τ) *
        (∏ γ ∈ (g2ShortRoots ω).filter (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = 3),
          ratLinFactor γ ((3 * (m : ℂ) + 2) * bilinPair γ γ) 0 *
            ratLinFactor γ ((3 * (m : ℂ) + 1) * bilinPair γ γ) (-bilinPair γ γ) *
            ratLinFactor γ (3 * (m : ℂ) * bilinPair γ γ) (-2 * bilinPair γ γ)) *
        (∏ γ ∈ (g2ShortRoots ω).filter (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = 0),
          ratLinFactor γ (6 * bilinPair γ γ) (bilinPair γ γ)) *
        (∏ γ ∈ (g2LongRoots ω).filter (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = 1),
          ratLinFactor γ ((m : ℂ) * bilinPair γ γ) 0) *
        (ratLinFactor (-ag2Alpha ω j) ((m : ℂ) * a2) 0 *
          ratLinFactor (-ag2Alpha ω j) ((m : ℂ) * a2) (-a2)) := by
  have hh : (1 / 2 : ℂ) • (-((2 : ℂ) • ag2Alpha ω j)) = -ag2Alpha ω j := by
    rw [smul_neg, smul_smul]; norm_num
  have hmem : (1 / 2 : ℂ) • (-((2 : ℂ) • ag2Alpha ω j)) ∈ g2LongRoots ω := by
    rw [hh]; exact mem_g2LongRoots.mpr ⟨j, Or.inr rfl⟩
  rw [ag2SecondCoeff_of_half_long hω hmem]
  classical
  dsimp only [coeffBranch2Alpha]
  rw [hh, bilinPair_neg_left, bilinPair_neg_right, neg_neg]

/-- The second rational difference operator
$\mathcal{D}_2 = \sum_{\tau \in 2AG_2} a_\tau^{(2)}(z)(T_\tau - 1)$ on $AG_2$. -/
noncomputable def ag2SecondDualOp (ω : ℂ) (m : ℕ) : RationalShiftOp 2 :=
  diffOp (twoAG2Shifts ω) (ag2SecondCoeff ω m)

theorem ag2SecondDualOp_def (ω : ℂ) (m : ℕ) :
    ag2SecondDualOp ω m = diffOp (twoAG2Shifts ω) (ag2SecondCoeff ω m) := by rfl

private lemma ratMapLinearEquiv_prod_filter_roots {S : Finset (Fin 2 → ℂ)}
    {w : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)}
    (hw_ip : ∀ u v : Fin 2 → ℂ, bilinPair (w u) (w v) = bilinPair u v)
    (hw_S : ∀ γ : Fin 2 → ℂ, w γ ∈ S ↔ γ ∈ S)
    (τ : Fin 2 → ℂ) (c : ℂ) (F : (Fin 2 → ℂ) → RatFuncn 2)
    (hF : ∀ γ ∈ S, ratMapLinearEquiv w (F γ) = F (w γ)) :
    ratMapLinearEquiv w
        (∏ γ ∈ (by classical exact S.filter (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = c)),
          F γ) =
      ∏ γ ∈ (by classical exact S.filter (fun γ ↦ bilinPair (w τ) (coroot ((2 : ℂ) • γ)) = c)),
        F γ := by
  classical
  rw [map_prod]
  have hcor : ∀ γ : Fin 2 → ℂ,
      bilinPair (w τ) (coroot ((2 : ℂ) • (w γ))) = bilinPair τ (coroot ((2 : ℂ) • γ)) := fun γ ↦ by
    rw [bilinPair_coroot_two_smul, bilinPair_coroot_two_smul, hw_ip, hw_ip]
  refine Finset.prod_nbij' (fun γ ↦ w γ) (fun γ ↦ w.symm γ)
    (fun γ hγ ↦ ?_) (fun γ hγ ↦ ?_)
    (fun γ _ ↦ w.symm_apply_apply γ) (fun γ _ ↦ w.apply_symm_apply γ)
    (fun γ hγ ↦ hF γ (Finset.mem_filter.mp hγ).1)
  · obtain ⟨hS, hp⟩ := Finset.mem_filter.mp hγ
    exact Finset.mem_filter.mpr ⟨(hw_S γ).mpr hS, (hcor γ).trans hp⟩
  · obtain ⟨hS, hp⟩ := Finset.mem_filter.mp hγ
    have hs : w (w.symm γ) = γ := w.apply_symm_apply γ
    exact Finset.mem_filter.mpr ⟨(hw_S _).mp (hs.symm ▸ hS), by
      rw [← hcor (w.symm γ), hs]; exact hp⟩

private lemma ratMapLinearEquiv_prod_filter_g2Long {ω : ℂ} (hω : ω ≠ 0) {cfg : RootConfig 2}
    (hsub : cfg.roots ⊆ ag2Roots ω) {w : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)}
    (hw : w ∈ weylGroup cfg) (τ : Fin 2 → ℂ) (c : ℂ) (F : (Fin 2 → ℂ) → RatFuncn 2)
    (hF : ∀ γ ∈ g2LongRoots ω, ratMapLinearEquiv w (F γ) = F (w γ)) :
    ratMapLinearEquiv w
        (∏ γ ∈ (by classical exact ((g2LongRoots ω).filter
            (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = c))), F γ) =
      ∏ γ ∈ (by classical exact ((g2LongRoots ω).filter
          (fun γ ↦ bilinPair (w τ) (coroot ((2 : ℂ) • γ)) = c))), F γ :=
  ratMapLinearEquiv_prod_filter_roots (bilinPair_weylGroup hw)
    (fun _ ↦ weylGroup_mem_g2LongRoots_iff_of_subset hω hsub hw) τ c F hF

private lemma ratMapLinearEquiv_prod_filter_g2Short {ω : ℂ} (hω : ω ≠ 0) {cfg : RootConfig 2}
    (hsub : cfg.roots ⊆ ag2Roots ω) {w : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)}
    (hw : w ∈ weylGroup cfg) (τ : Fin 2 → ℂ) (c : ℂ) (F : (Fin 2 → ℂ) → RatFuncn 2)
    (hF : ∀ γ ∈ g2ShortRoots ω, ratMapLinearEquiv w (F γ) = F (w γ)) :
    ratMapLinearEquiv w
        (∏ γ ∈ (by classical exact ((g2ShortRoots ω).filter
            (fun γ ↦ bilinPair τ (coroot ((2 : ℂ) • γ)) = c))), F γ) =
      ∏ γ ∈ (by classical exact ((g2ShortRoots ω).filter
          (fun γ ↦ bilinPair (w τ) (coroot ((2 : ℂ) • γ)) = c))), F γ :=
  ratMapLinearEquiv_prod_filter_roots (bilinPair_weylGroup hw)
    (fun _ ↦ weylGroup_mem_g2ShortRoots_iff_of_subset hω hsub hw) τ c F hF

private lemma ratMapLinearEquiv_coeffBranch4Beta {ω : ℂ} (hω : ω ≠ 0) (m : ℕ)
    {cfg : RootConfig 2} (hsub : cfg.roots ⊆ ag2Roots ω)
    {w : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)} (hw : w ∈ weylGroup cfg) (τ : Fin 2 → ℂ) :
    ratMapLinearEquiv w (coeffBranch4Beta ω m τ) = coeffBranch4Beta ω m (w τ) := by
  have hw_ip := bilinPair_weylGroup hw
  classical
  dsimp only [coeffBranch4Beta]
  repeat rw [map_mul]
  rw [AlgEquiv.commutes, ag2SecondLambda_weylGroup_of_subset hω m hsub hw,
    ratMapLinearEquiv_prod_filter_g2Long hω hsub hw τ 2 _ (fun _ _ ↦ by
      rw [map_mul, ratMapLinearEquiv_ratLinFactor hw_ip, ratMapLinearEquiv_ratLinFactor hw_ip,
        hw_ip]),
    ratMapLinearEquiv_prod_filter_g2Short hω hsub hw τ 2 _ (fun _ _ ↦ by
      rw [map_mul, ratMapLinearEquiv_ratLinFactor hw_ip, ratMapLinearEquiv_ratLinFactor hw_ip,
        hw_ip]),
    ratMapLinearEquiv_ratLinFactor hw_ip, ratMapLinearEquiv_ratLinFactor hw_ip,
    ratMapLinearEquiv_ratLinFactor hw_ip, ratMapLinearEquiv_ratLinFactor hw_ip,
    map_smul, ← map_smul w (1 / 4 : ℂ) τ, hw_ip]

private lemma ratMapLinearEquiv_coeffBranch2Beta {ω : ℂ} (hω : ω ≠ 0) (m : ℕ)
    {cfg : RootConfig 2} (hsub : cfg.roots ⊆ ag2Roots ω)
    {w : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)} (hw : w ∈ weylGroup cfg) (τ : Fin 2 → ℂ) :
    ratMapLinearEquiv w (coeffBranch2Beta ω m τ) = coeffBranch2Beta ω m (w τ) := by
  have hw_ip := bilinPair_weylGroup hw
  classical
  dsimp only [coeffBranch2Beta]
  repeat rw [map_mul]
  rw [AlgEquiv.commutes, ag2SecondLambda_weylGroup_of_subset hω m hsub hw,
    ratMapLinearEquiv_prod_filter_g2Long hω hsub hw τ 0 _ (fun _ _ ↦ by
      rw [ratMapLinearEquiv_ratLinFactor hw_ip, hw_ip]),
    ratMapLinearEquiv_prod_filter_g2Long hω hsub hw τ 1 _ (fun _ _ ↦ by
      rw [ratMapLinearEquiv_ratLinFactor hw_ip, hw_ip]),
    ratMapLinearEquiv_prod_filter_g2Short hω hsub hw τ 1 _ (fun _ _ ↦ by
      rw [map_mul, map_mul, ratMapLinearEquiv_ratLinFactor hw_ip,
        ratMapLinearEquiv_ratLinFactor hw_ip, ratMapLinearEquiv_ratLinFactor hw_ip, hw_ip]),
    ratMapLinearEquiv_ratLinFactor hw_ip, ratMapLinearEquiv_ratLinFactor hw_ip,
    ratMapLinearEquiv_ratLinFactor hw_ip, ratMapLinearEquiv_ratLinFactor hw_ip,
    map_smul, ← map_smul w (1 / 2 : ℂ) τ, hw_ip]

private lemma ratMapLinearEquiv_coeffBranch2Alpha {ω : ℂ} (hω : ω ≠ 0) (m : ℕ)
    {cfg : RootConfig 2} (hsub : cfg.roots ⊆ ag2Roots ω)
    {w : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)} (hw : w ∈ weylGroup cfg) (τ : Fin 2 → ℂ) :
    ratMapLinearEquiv w (coeffBranch2Alpha ω m τ) = coeffBranch2Alpha ω m (w τ) := by
  have hw_ip := bilinPair_weylGroup hw
  classical
  dsimp only [coeffBranch2Alpha]
  repeat rw [map_mul]
  rw [AlgEquiv.commutes, ag2SecondLambda_weylGroup_of_subset hω m hsub hw,
    ratMapLinearEquiv_prod_filter_g2Short hω hsub hw τ 3 _ (fun _ _ ↦ by
      rw [map_mul, map_mul, ratMapLinearEquiv_ratLinFactor hw_ip,
        ratMapLinearEquiv_ratLinFactor hw_ip, ratMapLinearEquiv_ratLinFactor hw_ip, hw_ip]),
    ratMapLinearEquiv_prod_filter_g2Short hω hsub hw τ 0 _ (fun _ _ ↦ by
      rw [ratMapLinearEquiv_ratLinFactor hw_ip, hw_ip]),
    ratMapLinearEquiv_prod_filter_g2Long hω hsub hw τ 1 _ (fun _ _ ↦ by
      rw [ratMapLinearEquiv_ratLinFactor hw_ip, hw_ip]),
    ratMapLinearEquiv_ratLinFactor hw_ip, ratMapLinearEquiv_ratLinFactor hw_ip,
    map_smul, ← map_smul w (1 / 2 : ℂ) τ, hw_ip]

private lemma ratMapLinearEquiv_ag2SecondCoeff_of_subset {ω : ℂ} (hω : ω ≠ 0) (m : ℕ)
    {cfg : RootConfig 2} (hsub : cfg.roots ⊆ ag2Roots ω)
    {w : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)} (hw : w ∈ weylGroup cfg) (τ : Fin 2 → ℂ) :
    ratMapLinearEquiv w (ag2SecondCoeff ω m τ) = ag2SecondCoeff ω m (w τ) := by
  have h1 : (1 / 4 : ℂ) • (w τ) ∈ g2ShortRoots ω ↔ (1 / 4 : ℂ) • τ ∈ g2ShortRoots ω := by
    rw [← map_smul, weylGroup_mem_g2ShortRoots_iff_of_subset hω hsub hw]
  have h2 : (1 / 2 : ℂ) • (w τ) ∈ g2ShortRoots ω ↔ (1 / 2 : ℂ) • τ ∈ g2ShortRoots ω := by
    rw [← map_smul, weylGroup_mem_g2ShortRoots_iff_of_subset hω hsub hw]
  have h3 : (1 / 2 : ℂ) • (w τ) ∈ g2LongRoots ω ↔ (1 / 2 : ℂ) • τ ∈ g2LongRoots ω := by
    rw [← map_smul, weylGroup_mem_g2LongRoots_iff_of_subset hω hsub hw]
  classical
  dsimp only [ag2SecondCoeff]
  by_cases c1 : (1 / 4 : ℂ) • τ ∈ g2ShortRoots ω
  · simp only [c1, h1.mpr c1, ↓reduceIte]
    exact ratMapLinearEquiv_coeffBranch4Beta hω m hsub hw τ
  · simp only [c1, mt h1.mp c1, ↓reduceIte]
    by_cases c2 : (1 / 2 : ℂ) • τ ∈ g2ShortRoots ω
    · simp only [c2, h2.mpr c2, ↓reduceIte]
      exact ratMapLinearEquiv_coeffBranch2Beta hω m hsub hw τ
    · simp only [c2, mt h2.mp c2, ↓reduceIte]
      by_cases c3 : (1 / 2 : ℂ) • τ ∈ g2LongRoots ω
      · simp only [c3, h3.mpr c3, ↓reduceIte]
        exact ratMapLinearEquiv_coeffBranch2Alpha hω m hsub hw τ
      · simp only [c3, mt h3.mp c3, ↓reduceIte, map_zero]

/-- $G_2$ Weyl-group symmetry $w a_\tau^{(2)} = a_{w\tau}^{(2)}$ for all
`w ∈ weylGroup (ag2Config ω hω m hm)` and `τ : Fin 2 → ℂ`. -/
theorem ratMapLinearEquiv_ag2SecondCoeff {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m)
    {w : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)} (hw : w ∈ weylGroup (ag2Config ω hω m hm))
    (τ : Fin 2 → ℂ) :
    ratMapLinearEquiv w (ag2SecondCoeff ω m τ) = ag2SecondCoeff ω m (w τ) :=
  ratMapLinearEquiv_ag2SecondCoeff_of_subset hω m (by simp) hw τ

/-- Symmetry condition `(D₃)` for `ag2SecondCoeff ω m` on `twoAG2Shifts ω`. -/
theorem satisfiesSymmetryCond_ag2SecondCoeff {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    SatisfiesSymmetryCond (ag2Config ω hω m hm) (twoAG2Shifts ω) (ag2SecondCoeff ω m) :=
  fun _ hw τ _ ↦ ratMapLinearEquiv_ag2SecondCoeff hω m hm hw τ

private lemma ne_zero_of_mem_g2LongRoots {ω : ℂ} (hω : ω ≠ 0) {γ : Fin 2 → ℂ}
    (hγ : γ ∈ g2LongRoots ω) : γ ≠ 0 :=
  ne_zero_of_bilinPair_self_ne_zero (by
    rw [bilinPair_self_of_mem_g2LongRoots hγ]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hω))

private lemma ne_zero_of_mem_g2ShortRoots {ω : ℂ} (hω : ω ≠ 0) {γ : Fin 2 → ℂ}
    (hγ : γ ∈ g2ShortRoots ω) : γ ≠ 0 :=
  ne_zero_of_bilinPair_self_ne_zero (by
    rw [bilinPair_self_of_mem_g2ShortRoots hγ]
    exact pow_ne_zero 2 hω)

/-- Every coefficient `ag2SecondCoeff ω m τ` (`ω ≠ 0`, `1 ≤ m`, `τ ∈ twoAG2Shifts ω`) has
total degree zero. -/
theorem ratFuncDeg_ag2SecondCoeff {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    {τ : Fin 2 → ℂ} (hτ : τ ∈ twoAG2Shifts ω) :
    ratFuncDeg (ag2SecondCoeff ω m τ) = 0 := by
  classical
  have hlam0 : ratFuncDeg (algebraMap ℂ (RatFuncn 2) (ag2SecondLambda ω m τ)) = 0 :=
    ratFuncDeg_algebraMap_C_of_ne_zero (ag2SecondLambda_ne_zero hω hm hτ)
  rcases mem_twoAG2Shifts_iff_orbits.mp hτ with h4 | h2s | h2l
  · have hu : (1 / 4 : ℂ) • τ ≠ 0 := ne_zero_of_mem_g2ShortRoots hω h4
    rw [ag2SecondCoeff_of_quarter_short h4]
    dsimp only [coeffBranch4Beta]
    repeat rw [ratFuncDeg_mul]
    rw [hlam0, ratFuncDeg_prod_of_eq_zero _ _ fun γ hγ ↦ by
        have hγ0 := ne_zero_of_mem_g2LongRoots hω (Finset.mem_filter.mp hγ).1
        rw [ratFuncDeg_mul, ratFuncDeg_ratLinFactor hγ0, ratFuncDeg_ratLinFactor hγ0, add_zero],
      ratFuncDeg_prod_of_eq_zero _ _ fun γ hγ ↦ by
        have hγ0 := ne_zero_of_mem_g2ShortRoots hω (Finset.mem_filter.mp hγ).1
        rw [ratFuncDeg_mul, ratFuncDeg_ratLinFactor hγ0, ratFuncDeg_ratLinFactor hγ0, add_zero],
      ratFuncDeg_ratLinFactor hu, ratFuncDeg_ratLinFactor hu,
      ratFuncDeg_ratLinFactor hu, ratFuncDeg_ratLinFactor hu]
    simp
  · have hu : (1 / 2 : ℂ) • τ ≠ 0 := ne_zero_of_mem_g2ShortRoots hω h2s
    rw [ag2SecondCoeff_of_half_short hω h2s]
    dsimp only [coeffBranch2Beta]
    repeat rw [ratFuncDeg_mul]
    rw [hlam0,
      ratFuncDeg_prod_of_eq_zero _ _ fun γ hγ ↦
        ratFuncDeg_ratLinFactor (ne_zero_of_mem_g2LongRoots hω (Finset.mem_filter.mp hγ).1) _ _,
      ratFuncDeg_prod_of_eq_zero _ _ fun γ hγ ↦
        ratFuncDeg_ratLinFactor (ne_zero_of_mem_g2LongRoots hω (Finset.mem_filter.mp hγ).1) _ _,
      ratFuncDeg_prod_of_eq_zero _ _ fun γ hγ ↦ by
        have hγ0 := ne_zero_of_mem_g2ShortRoots hω (Finset.mem_filter.mp hγ).1
        rw [ratFuncDeg_mul, ratFuncDeg_mul, ratFuncDeg_ratLinFactor hγ0,
          ratFuncDeg_ratLinFactor hγ0, ratFuncDeg_ratLinFactor hγ0]; simp,
      ratFuncDeg_ratLinFactor hu, ratFuncDeg_ratLinFactor hu,
      ratFuncDeg_ratLinFactor hu, ratFuncDeg_ratLinFactor hu]
    simp
  · have hu : (1 / 2 : ℂ) • τ ≠ 0 := ne_zero_of_mem_g2LongRoots hω h2l
    rw [ag2SecondCoeff_of_half_long hω h2l]
    dsimp only [coeffBranch2Alpha]
    repeat rw [ratFuncDeg_mul]
    rw [hlam0,
      ratFuncDeg_prod_of_eq_zero _ _ fun γ hγ ↦ by
        have hγ0 := ne_zero_of_mem_g2ShortRoots hω (Finset.mem_filter.mp hγ).1
        rw [ratFuncDeg_mul, ratFuncDeg_mul, ratFuncDeg_ratLinFactor hγ0,
          ratFuncDeg_ratLinFactor hγ0, ratFuncDeg_ratLinFactor hγ0]; simp,
      ratFuncDeg_prod_of_eq_zero _ _ fun γ hγ ↦
        ratFuncDeg_ratLinFactor (ne_zero_of_mem_g2ShortRoots hω (Finset.mem_filter.mp hγ).1) _ _,
      ratFuncDeg_prod_of_eq_zero _ _ fun γ hγ ↦
        ratFuncDeg_ratLinFactor (ne_zero_of_mem_g2LongRoots hω (Finset.mem_filter.mp hγ).1) _ _,
      ratFuncDeg_ratLinFactor hu, ratFuncDeg_ratLinFactor hu]
    simp

/-- Degree-zero condition `(D₁)` for `ag2SecondCoeff ω m` on `twoAG2Shifts ω`. -/
theorem satisfiesDegreeZeroCond_ag2SecondCoeff {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    SatisfiesDegreeZeroCond (twoAG2Shifts ω) (ag2SecondCoeff ω m) :=
  fun _ hτ ↦ ratFuncDeg_ag2SecondCoeff hω hm hτ

end SecondCoeffAndOperator

/-! ### 3. Explicit Orbit-Representative Decompositions and $z^{-1}$ Asymptotic Expansion -/

section AsymptoticExpansion

private lemma coroot2_ag2Beta_zero_ag2Alpha {ω : ℂ} (hω : ω ≠ 0) (i : Fin 3) :
    bilinPair (ag2Beta ω 0) (coroot ((2 : ℂ) • ag2Alpha ω i)) =
      match i with | 0 => 0 | 1 => -(1 / 2 : ℂ) | 2 => (1 / 2 : ℂ) := by
  have hω2 := pow_ne_zero 2 hω
  rw [bilinPair_coroot_two_smul, bilinPair_ag2Alpha_self, bilinPair_comm (ag2Beta ω 0)]
  fin_cases i <;> dsimp
  · rw [bilinPair_ag2Alpha_ag2Beta_same, zero_div]
  · rw [bilinPair_ag2Alpha_one_ag2Beta_zero]; field_simp [hω2]
  · rw [bilinPair_ag2Alpha_two_ag2Beta_zero]; field_simp [hω2]

private lemma coroot2_ag2Beta_zero_ag2Beta {ω : ℂ} (hω : ω ≠ 0) (i : Fin 3) :
    bilinPair (ag2Beta ω 0) (coroot ((2 : ℂ) • ag2Beta ω i)) =
      match i with | 0 => 1 | 1 => (1 / 2 : ℂ) | 2 => -(1 / 2 : ℂ) := by
  have hω2 := pow_ne_zero 2 hω
  rw [bilinPair_coroot_two_smul, bilinPair_ag2Beta_self]
  fin_cases i <;> dsimp
  · rw [bilinPair_ag2Beta_self]; field_simp [hω2]
  · rw [bilinPair_ag2Beta_zero_one]; field_simp [hω2]
  · rw [bilinPair_ag2Beta_zero_two]; field_simp [hω2]

private lemma coroot2_ag2Alpha_zero_ag2Alpha {ω : ℂ} (hω : ω ≠ 0) (i : Fin 3) :
    bilinPair (ag2Alpha ω 0) (coroot ((2 : ℂ) • ag2Alpha ω i)) =
      match i with | 0 => 1 | 1 => (1 / 2 : ℂ) | 2 => (1 / 2 : ℂ) := by
  have hω2 := pow_ne_zero 2 hω
  rw [bilinPair_coroot_two_smul, bilinPair_ag2Alpha_self]
  fin_cases i <;> dsimp
  · rw [bilinPair_ag2Alpha_self]; field_simp [hω2]
  · rw [bilinPair_ag2Alpha_zero_one]; field_simp [hω2]
  · rw [bilinPair_ag2Alpha_zero_two]; field_simp [hω2]

private lemma coroot2_ag2Alpha_zero_ag2Beta {ω : ℂ} (hω : ω ≠ 0) (i : Fin 3) :
    bilinPair (ag2Alpha ω 0) (coroot ((2 : ℂ) • ag2Beta ω i)) =
      match i with | 0 => 0 | 1 => (3 / 2 : ℂ) | 2 => (3 / 2 : ℂ) := by
  have hω2 := pow_ne_zero 2 hω
  rw [bilinPair_coroot_two_smul, bilinPair_ag2Beta_self]
  fin_cases i <;> dsimp
  · rw [bilinPair_ag2Alpha_ag2Beta_same, zero_div]
  · rw [bilinPair_ag2Alpha_zero_ag2Beta_one]; field_simp [hω2]
  · rw [bilinPair_ag2Alpha_zero_ag2Beta_two]; field_simp [hω2]

private lemma coroot_two_smul_neg {n : ℕ} (v : Fin n → ℂ) :
    coroot ((2 : ℂ) • (-v)) = -coroot ((2 : ℂ) • v) := by
  rw [coroot_def, coroot_def, smul_neg, bilinPair_neg_left, bilinPair_neg_right, neg_neg, smul_neg]

private lemma filter_g2Long_pair {ω : ℂ} {P : (Fin 2 → ℂ) → Prop} {u₁ u₂ : Fin 2 → ℂ}
    (h1 : u₁ ∈ g2LongRoots ω ∧ P u₁) (h2 : u₂ ∈ g2LongRoots ω ∧ P u₂)
    (honly : ∀ i : Fin 3,
      (P (ag2Alpha ω i) → ag2Alpha ω i = u₁ ∨ ag2Alpha ω i = u₂) ∧
      (P (-ag2Alpha ω i) → -ag2Alpha ω i = u₁ ∨ -ag2Alpha ω i = u₂)) :
    (by classical exact (g2LongRoots ω).filter P) = by classical exact {u₁, u₂} := by
  classical
  ext γ
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, mem_g2LongRoots]
  refine ⟨fun ⟨⟨i, hγ⟩, hP⟩ ↦ ?_, ?_⟩
  · rcases hγ with rfl | rfl
    · exact (honly i).1 hP
    · exact (honly i).2 hP
  · rintro (rfl | rfl)
    · exact ⟨mem_g2LongRoots.mp h1.1, h1.2⟩
    · exact ⟨mem_g2LongRoots.mp h2.1, h2.2⟩

private lemma filter_g2Short_pair {ω : ℂ} {P : (Fin 2 → ℂ) → Prop} {u₁ u₂ : Fin 2 → ℂ}
    (h1 : u₁ ∈ g2ShortRoots ω ∧ P u₁) (h2 : u₂ ∈ g2ShortRoots ω ∧ P u₂)
    (honly : ∀ i : Fin 3,
      (P (ag2Beta ω i) → ag2Beta ω i = u₁ ∨ ag2Beta ω i = u₂) ∧
      (P (-ag2Beta ω i) → -ag2Beta ω i = u₁ ∨ -ag2Beta ω i = u₂)) :
    (by classical exact (g2ShortRoots ω).filter P) = by classical exact {u₁, u₂} := by
  classical
  ext γ
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, mem_g2ShortRoots]
  refine ⟨fun ⟨⟨i, hγ⟩, hP⟩ ↦ ?_, ?_⟩
  · rcases hγ with rfl | rfl
    · exact (honly i).1 hP
    · exact (honly i).2 hP
  · rintro (rfl | rfl)
    · exact ⟨mem_g2ShortRoots.mp h1.1, h1.2⟩
    · exact ⟨mem_g2ShortRoots.mp h2.1, h2.2⟩

private lemma neg_ag2Alpha_one_ne_two {ω : ℂ} (hω : ω ≠ 0) :
    -ag2Alpha ω 1 ≠ ag2Alpha ω 2 := fun h ↦ by
  have h1 := congrFun h 1
  simp only [Pi.neg_apply, ag2Alpha_one_one, ag2Alpha_two_one] at h1
  exact mul_ne_zero sqrt3C_ne_zero hω (by linear_combination -h1)

private lemma ag2Beta_one_ne_neg_two {ω : ℂ} (hω : ω ≠ 0) :
    ag2Beta ω 1 ≠ -ag2Beta ω 2 := fun h ↦ by
  have h1 := congrFun h 1
  simp only [Pi.neg_apply, ag2Beta_one_one, ag2Beta_two_one] at h1
  exact mul_ne_zero sqrt3C_ne_zero hω (by linear_combination h1)

private lemma ag2Alpha_zero_ne_neg {ω : ℂ} (hω : ω ≠ 0) :
    ag2Alpha ω 0 ≠ -ag2Alpha ω 0 := fun h ↦ by
  have h1 := congrFun h 1
  simp only [Pi.neg_apply, ag2Alpha_zero_one] at h1
  exact mul_ne_zero hω sqrt3C_ne_zero (by linear_combination h1 / 2)

private lemma ag2Beta_zero_ne_neg {ω : ℂ} (hω : ω ≠ 0) :
    ag2Beta ω 0 ≠ -ag2Beta ω 0 := fun h ↦ by
  have h0 := congrFun h 0
  simp only [Pi.neg_apply, ag2Beta_zero_zero] at h0
  exact hω (by linear_combination h0 / 2)

/-- Positive-root unrolled `ratLinFactor` product formula for $a_{4\beta_1}^{(2)}(z)$. -/
theorem ag2SecondCoeff_four_smul_ag2Beta_zero_unrolled {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) :
    ag2SecondCoeff ω m ((4 : ℂ) • ag2Beta ω 0) =
      algebraMap ℂ (RatFuncn 2) (ag2SecondLambda ω m ((4 : ℂ) • ag2Beta ω 0)) *
        (ratLinFactor (ag2Alpha ω 1) (-(3 * (m : ℂ) * ω ^ 2)) 0 *
          ratLinFactor (ag2Alpha ω 1) (-(3 * (m : ℂ) * ω ^ 2)) (3 * ω ^ 2) *
          ratLinFactor (ag2Alpha ω 2) (3 * (m : ℂ) * ω ^ 2) 0 *
          ratLinFactor (ag2Alpha ω 2) (3 * (m : ℂ) * ω ^ 2) (-(3 * ω ^ 2)) *
          ratLinFactor (ag2Beta ω 1) ((3 * (m : ℂ) + 2) * ω ^ 2) 0 *
          ratLinFactor (ag2Beta ω 1) (3 * (m : ℂ) * ω ^ 2) (-ω ^ 2) *
          ratLinFactor (ag2Beta ω 2) (-((3 * (m : ℂ) + 2) * ω ^ 2)) 0 *
          ratLinFactor (ag2Beta ω 2) (-(3 * (m : ℂ) * ω ^ 2)) (ω ^ 2) *
          ratLinFactor (ag2Beta ω 0) ((3 * (m : ℂ) + 2) * ω ^ 2) 0 *
          ratLinFactor (ag2Beta ω 0) (3 * (m : ℂ) * ω ^ 2) (-ω ^ 2) *
          ratLinFactor (ag2Beta ω 0) ((3 * (m : ℂ) + 2) * ω ^ 2) (-2 * ω ^ 2) *
          ratLinFactor (ag2Beta ω 0) (3 * (m : ℂ) * ω ^ 2) (-3 * ω ^ 2)) := by
  classical
  have hfL : (g2LongRoots ω).filter
      (fun γ ↦ bilinPair ((4 : ℂ) • ag2Beta ω 0) (coroot ((2 : ℂ) • γ)) = 2) =
      {-ag2Alpha ω 1, ag2Alpha ω 2} :=
    filter_g2Long_pair
      ⟨mem_g2LongRoots.mpr ⟨1, Or.inr rfl⟩, by
        rw [bilinPair_smul_left, coroot_two_smul_neg, bilinPair_neg_right,
          coroot2_ag2Beta_zero_ag2Alpha hω]; norm_num⟩
      ⟨mem_g2LongRoots.mpr ⟨2, Or.inl rfl⟩, by
        rw [bilinPair_smul_left, coroot2_ag2Beta_zero_ag2Alpha hω]; norm_num⟩
      fun i ↦ by
        simp only [bilinPair_smul_left, coroot_two_smul_neg, bilinPair_neg_right,
          coroot2_ag2Beta_zero_ag2Alpha hω]
        fin_cases i <;> dsimp <;> norm_num
  have hfS : (g2ShortRoots ω).filter
      (fun γ ↦ bilinPair ((4 : ℂ) • ag2Beta ω 0) (coroot ((2 : ℂ) • γ)) = 2) =
      {ag2Beta ω 1, -ag2Beta ω 2} :=
    filter_g2Short_pair
      ⟨mem_g2ShortRoots.mpr ⟨1, Or.inl rfl⟩, by
        rw [bilinPair_smul_left, coroot2_ag2Beta_zero_ag2Beta hω]; norm_num⟩
      ⟨mem_g2ShortRoots.mpr ⟨2, Or.inr rfl⟩, by
        rw [bilinPair_smul_left, coroot_two_smul_neg, bilinPair_neg_right,
          coroot2_ag2Beta_zero_ag2Beta hω]; norm_num⟩
      fun i ↦ by
        simp only [bilinPair_smul_left, coroot_two_smul_neg, bilinPair_neg_right,
          coroot2_ag2Beta_zero_ag2Beta hω]
        fin_cases i <;> dsimp <;> norm_num
  rw [ag2SecondCoeff_four_smul_ag2Beta hω m 0]
  dsimp only
  rw [hfL, hfS, Finset.prod_pair (neg_ag2Alpha_one_ne_two hω),
    Finset.prod_pair (ag2Beta_one_ne_neg_two hω)]
  simp only [bilinPair_neg_left, bilinPair_neg_right, neg_neg, bilinPair_ag2Alpha_self,
    bilinPair_ag2Beta_self, ratLinFactor_neg_left, neg_zero]
  rw [show (m : ℂ) * (3 * ω ^ 2) = 3 * (m : ℂ) * ω ^ 2 by ring]
  ring

/-- Positive-root unrolled `ratLinFactor` product formula for $a_{2\beta_1}^{(2)}(z)$. -/
theorem ag2SecondCoeff_two_smul_ag2Beta_zero_unrolled {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) :
    ag2SecondCoeff ω m ((2 : ℂ) • ag2Beta ω 0) =
      algebraMap ℂ (RatFuncn 2) (ag2SecondLambda ω m ((2 : ℂ) • ag2Beta ω 0)) *
        (ratLinFactor (ag2Alpha ω 0) (2 * ω ^ 2) (3 * ω ^ 2) *
          ratLinFactor (ag2Alpha ω 0) (-(2 * ω ^ 2)) (-(3 * ω ^ 2)) *
          ratLinFactor (ag2Alpha ω 1) (-(3 * (m : ℂ) * ω ^ 2)) 0 *
          ratLinFactor (ag2Alpha ω 2) (3 * (m : ℂ) * ω ^ 2) 0 *
          ratLinFactor (ag2Beta ω 1) ((3 * (m : ℂ) + 2) * ω ^ 2) 0 *
          ratLinFactor (ag2Beta ω 1) (-(3 * (m : ℂ) * ω ^ 2)) (-2 * ω ^ 2) *
          ratLinFactor (ag2Beta ω 1) ((3 * (m : ℂ) - 1) * ω ^ 2) (ω ^ 2) *
          ratLinFactor (ag2Beta ω 2) (-((3 * (m : ℂ) + 2) * ω ^ 2)) 0 *
          ratLinFactor (ag2Beta ω 2) (3 * (m : ℂ) * ω ^ 2) (2 * ω ^ 2) *
          ratLinFactor (ag2Beta ω 2) (-((3 * (m : ℂ) - 1) * ω ^ 2)) (-ω ^ 2) *
          ratLinFactor (ag2Beta ω 0) ((3 * (m : ℂ) + 2) * ω ^ 2) 0 *
          ratLinFactor (ag2Beta ω 0) (3 * (m : ℂ) * ω ^ 2) (-ω ^ 2) *
          ratLinFactor (ag2Beta ω 0) (-4 * ω ^ 2) (-3 * ω ^ 2) *
          ratLinFactor (ag2Beta ω 0) (4 * ω ^ 2) (ω ^ 2)) := by
  classical
  have hfL0 : (g2LongRoots ω).filter
      (fun γ ↦ bilinPair ((2 : ℂ) • ag2Beta ω 0) (coroot ((2 : ℂ) • γ)) = 0) =
      {ag2Alpha ω 0, -ag2Alpha ω 0} :=
    filter_g2Long_pair
      ⟨mem_g2LongRoots.mpr ⟨0, Or.inl rfl⟩, by
        rw [bilinPair_smul_left, coroot2_ag2Beta_zero_ag2Alpha hω]; norm_num⟩
      ⟨mem_g2LongRoots.mpr ⟨0, Or.inr rfl⟩, by
        rw [bilinPair_smul_left, coroot_two_smul_neg, bilinPair_neg_right,
          coroot2_ag2Beta_zero_ag2Alpha hω]; norm_num⟩
      fun i ↦ by
        simp only [bilinPair_smul_left, coroot_two_smul_neg, bilinPair_neg_right,
          coroot2_ag2Beta_zero_ag2Alpha hω]
        fin_cases i <;> dsimp <;> norm_num
  have hfL1 : (g2LongRoots ω).filter
      (fun γ ↦ bilinPair ((2 : ℂ) • ag2Beta ω 0) (coroot ((2 : ℂ) • γ)) = 1) =
      {-ag2Alpha ω 1, ag2Alpha ω 2} :=
    filter_g2Long_pair
      ⟨mem_g2LongRoots.mpr ⟨1, Or.inr rfl⟩, by
        rw [bilinPair_smul_left, coroot_two_smul_neg, bilinPair_neg_right,
          coroot2_ag2Beta_zero_ag2Alpha hω]; norm_num⟩
      ⟨mem_g2LongRoots.mpr ⟨2, Or.inl rfl⟩, by
        rw [bilinPair_smul_left, coroot2_ag2Beta_zero_ag2Alpha hω]; norm_num⟩
      fun i ↦ by
        simp only [bilinPair_smul_left, coroot_two_smul_neg, bilinPair_neg_right,
          coroot2_ag2Beta_zero_ag2Alpha hω]
        fin_cases i <;> dsimp <;> norm_num
  have hfS1 : (g2ShortRoots ω).filter
      (fun γ ↦ bilinPair ((2 : ℂ) • ag2Beta ω 0) (coroot ((2 : ℂ) • γ)) = 1) =
      {ag2Beta ω 1, -ag2Beta ω 2} :=
    filter_g2Short_pair
      ⟨mem_g2ShortRoots.mpr ⟨1, Or.inl rfl⟩, by
        rw [bilinPair_smul_left, coroot2_ag2Beta_zero_ag2Beta hω]; norm_num⟩
      ⟨mem_g2ShortRoots.mpr ⟨2, Or.inr rfl⟩, by
        rw [bilinPair_smul_left, coroot_two_smul_neg, bilinPair_neg_right,
          coroot2_ag2Beta_zero_ag2Beta hω]; norm_num⟩
      fun i ↦ by
        simp only [bilinPair_smul_left, coroot_two_smul_neg, bilinPair_neg_right,
          coroot2_ag2Beta_zero_ag2Beta hω]
        fin_cases i <;> dsimp <;> norm_num
  rw [ag2SecondCoeff_two_smul_ag2Beta hω m 0]
  dsimp only
  rw [hfL0, hfL1, hfS1,
    Finset.prod_pair (ag2Alpha_zero_ne_neg hω),
    Finset.prod_pair (neg_ag2Alpha_one_ne_two hω),
    Finset.prod_pair (ag2Beta_one_ne_neg_two hω)]
  simp only [bilinPair_neg_left, bilinPair_neg_right, neg_neg, bilinPair_ag2Alpha_self,
    bilinPair_ag2Beta_self, ratLinFactor_neg_left, neg_zero]
  rw [show (2 / 3 : ℂ) * (3 * ω ^ 2) = 2 * ω ^ 2 by ring,
    show (m : ℂ) * (3 * ω ^ 2) = 3 * (m : ℂ) * ω ^ 2 by ring,
    show -(3 * (m : ℂ)) * ω ^ 2 = -(3 * (m : ℂ) * ω ^ 2) by ring,
    show -(-(3 * (m : ℂ) * ω ^ 2)) = 3 * (m : ℂ) * ω ^ 2 by ring,
    show -(-2 * ω ^ 2) = 2 * ω ^ 2 by ring]
  ring

/-- Positive-root unrolled `ratLinFactor` product formula for $a_{2\alpha_1}^{(2)}(z)$. -/
theorem ag2SecondCoeff_two_smul_ag2Alpha_zero_unrolled {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) :
    ag2SecondCoeff ω m ((2 : ℂ) • ag2Alpha ω 0) =
      algebraMap ℂ (RatFuncn 2) (ag2SecondLambda ω m ((2 : ℂ) • ag2Alpha ω 0)) *
        (ratLinFactor (ag2Beta ω 1) ((3 * (m : ℂ) + 2) * ω ^ 2) 0 *
          ratLinFactor (ag2Beta ω 1) ((3 * (m : ℂ) + 1) * ω ^ 2) (-ω ^ 2) *
          ratLinFactor (ag2Beta ω 1) (3 * (m : ℂ) * ω ^ 2) (-2 * ω ^ 2) *
          ratLinFactor (ag2Beta ω 2) ((3 * (m : ℂ) + 2) * ω ^ 2) 0 *
          ratLinFactor (ag2Beta ω 2) ((3 * (m : ℂ) + 1) * ω ^ 2) (-ω ^ 2) *
          ratLinFactor (ag2Beta ω 2) (3 * (m : ℂ) * ω ^ 2) (-2 * ω ^ 2) *
          ratLinFactor (ag2Beta ω 0) (6 * ω ^ 2) (ω ^ 2) *
          ratLinFactor (ag2Beta ω 0) (-(6 * ω ^ 2)) (-ω ^ 2) *
          ratLinFactor (ag2Alpha ω 1) (3 * (m : ℂ) * ω ^ 2) 0 *
          ratLinFactor (ag2Alpha ω 2) (3 * (m : ℂ) * ω ^ 2) 0 *
          ratLinFactor (ag2Alpha ω 0) (3 * (m : ℂ) * ω ^ 2) 0 *
          ratLinFactor (ag2Alpha ω 0) (3 * (m : ℂ) * ω ^ 2) (-(3 * ω ^ 2))) := by
  classical
  have hfS3 : (g2ShortRoots ω).filter
      (fun γ ↦ bilinPair ((2 : ℂ) • ag2Alpha ω 0) (coroot ((2 : ℂ) • γ)) = 3) =
      {ag2Beta ω 1, ag2Beta ω 2} :=
    filter_g2Short_pair
      ⟨mem_g2ShortRoots.mpr ⟨1, Or.inl rfl⟩, by
        rw [bilinPair_smul_left, coroot2_ag2Alpha_zero_ag2Beta hω]; norm_num⟩
      ⟨mem_g2ShortRoots.mpr ⟨2, Or.inl rfl⟩, by
        rw [bilinPair_smul_left, coroot2_ag2Alpha_zero_ag2Beta hω]; norm_num⟩
      fun i ↦ by
        simp only [bilinPair_smul_left, coroot_two_smul_neg, bilinPair_neg_right,
          coroot2_ag2Alpha_zero_ag2Beta hω]
        fin_cases i <;> dsimp <;> norm_num
  have hfS0 : (g2ShortRoots ω).filter
      (fun γ ↦ bilinPair ((2 : ℂ) • ag2Alpha ω 0) (coroot ((2 : ℂ) • γ)) = 0) =
      {ag2Beta ω 0, -ag2Beta ω 0} :=
    filter_g2Short_pair
      ⟨mem_g2ShortRoots.mpr ⟨0, Or.inl rfl⟩, by
        rw [bilinPair_smul_left, coroot2_ag2Alpha_zero_ag2Beta hω]; norm_num⟩
      ⟨mem_g2ShortRoots.mpr ⟨0, Or.inr rfl⟩, by
        rw [bilinPair_smul_left, coroot_two_smul_neg, bilinPair_neg_right,
          coroot2_ag2Alpha_zero_ag2Beta hω]; norm_num⟩
      fun i ↦ by
        simp only [bilinPair_smul_left, coroot_two_smul_neg, bilinPair_neg_right,
          coroot2_ag2Alpha_zero_ag2Beta hω]
        fin_cases i <;> dsimp <;> norm_num
  have hfL1 : (g2LongRoots ω).filter
      (fun γ ↦ bilinPair ((2 : ℂ) • ag2Alpha ω 0) (coroot ((2 : ℂ) • γ)) = 1) =
      {ag2Alpha ω 1, ag2Alpha ω 2} :=
    filter_g2Long_pair
      ⟨mem_g2LongRoots.mpr ⟨1, Or.inl rfl⟩, by
        rw [bilinPair_smul_left, coroot2_ag2Alpha_zero_ag2Alpha hω]; norm_num⟩
      ⟨mem_g2LongRoots.mpr ⟨2, Or.inl rfl⟩, by
        rw [bilinPair_smul_left, coroot2_ag2Alpha_zero_ag2Alpha hω]; norm_num⟩
      fun i ↦ by
        simp only [bilinPair_smul_left, coroot_two_smul_neg, bilinPair_neg_right,
          coroot2_ag2Alpha_zero_ag2Alpha hω]
        fin_cases i <;> dsimp <;> norm_num
  rw [ag2SecondCoeff_two_smul_ag2Alpha hω m 0]
  dsimp only
  rw [hfS3, hfS0, hfL1,
    Finset.prod_pair ((ag2Beta_injective hω).ne (by decide : (1 : Fin 3) ≠ 2)),
    Finset.prod_pair (ag2Beta_zero_ne_neg hω),
    Finset.prod_pair ((ag2Alpha_injective hω).ne (by decide : (1 : Fin 3) ≠ 2))]
  simp only [bilinPair_neg_left, bilinPair_neg_right, neg_neg, bilinPair_ag2Alpha_self,
    bilinPair_ag2Beta_self, ratLinFactor_neg_left]
  rw [show (m : ℂ) * (3 * ω ^ 2) = 3 * (m : ℂ) * ω ^ 2 by ring]
  ring

private noncomputable def invDotTerm (γ : Fin 2 → ℂ) (c : ℂ) : RatFuncn 2 :=
  algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (MvPolynomial.C c) /
    algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (MvPolynomial.dotLinearForm γ)

private lemma invDotTerm_add (γ : Fin 2 → ℂ) (c₁ c₂ : ℂ) :
    invDotTerm γ c₁ + invDotTerm γ c₂ = invDotTerm γ (c₁ + c₂) := by
  rw [invDotTerm, invDotTerm, invDotTerm, ← add_div, ← map_add, ← map_add]

private lemma invDotTerm_zero (γ : Fin 2 → ℂ) : invDotTerm γ 0 = 0 := by
  simp [invDotTerm]

private lemma invDotTerm_neg_vec (γ : Fin 2 → ℂ) (c : ℂ) :
    invDotTerm (-γ) (-c) = invDotTerm γ c := by
  have hdot : MvPolynomial.dotLinearForm (-γ) = -MvPolynomial.dotLinearForm γ := by
    rw [← neg_one_smul ℂ γ, MvPolynomial.dotLinearForm_smul, neg_one_smul]
  simp [invDotTerm, hdot]

private lemma ratFuncDeg_invDotTerm_le {γ : Fin 2 → ℂ} (hγ : γ ≠ 0) (c : ℂ) :
    ratFuncDeg (invDotTerm γ c) ≤ ((-1 : ℤ) : WithBot ℤ) := by
  by_cases hc : c = 0
  · rw [hc, invDotTerm_zero, ratFuncDeg_zero]; exact bot_le
  · have hC : (MvPolynomial.C c : MvPolynomial (Fin 2) ℂ) ≠ 0 := by simpa using hc
    have hL : MvPolynomial.dotLinearForm γ ≠ 0 :=
      mt MvPolynomial.dotLinearForm_eq_zero_iff.mp hγ
    rw [invDotTerm, ratFuncDeg_div hC hL, MvPolynomial.totalDegree_C,
      MvPolynomial.totalDegree_dotLinearForm hγ]
    simp

private lemma ratFuncDeg_list_sum_invDotTerm_le
    (ls : List ((Fin 2 → ℂ) × ℂ × ℂ)) (hne : ∀ p ∈ ls, p.1 ≠ 0) :
    ratFuncDeg (ls.map fun p ↦ invDotTerm p.1 p.2.1).sum ≤ ((-1 : ℤ) : WithBot ℤ) := by
  induction ls with
  | nil => simp
  | cons q qs ih =>
    rw [List.map_cons, List.sum_cons]
    exact (ratFuncDeg_add_le _ _).trans (max_le
      (ratFuncDeg_invDotTerm_le (hne q List.mem_cons_self) _)
      (ih fun p hp ↦ hne p (List.mem_cons_of_mem _ hp)))

private lemma exists_list_ratLinFactor_expanded
    (fs : List ((Fin 2 → ℂ) × ℂ × ℂ)) (hne : ∀ p ∈ fs, p.1 ≠ 0) :
    ∃ R : RatFuncn 2, ratFuncDeg R ≤ ((-2 : ℤ) : WithBot ℤ) ∧
      (fs.map fun p ↦ ratLinFactor p.1 p.2.1 p.2.2).prod =
        1 - (fs.map fun p ↦ invDotTerm p.1 p.2.1).sum + R := by
  induction fs with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons hd tl ih =>
    obtain ⟨R_tl, hR_tl, hprod_tl⟩ := ih fun p hp ↦ hne p (List.mem_cons_of_mem _ hp)
    have hhd : hd.1 ≠ 0 := hne hd List.mem_cons_self
    set L₀ := -invDotTerm hd.1 hd.2.1
    set R₀ := ratLinFactor hd.1 hd.2.1 hd.2.2 - (1 + L₀)
    have hR₀ : ratFuncDeg R₀ ≤ ((-2 : ℤ) : WithBot ℤ) := by
      have h := ratFuncDeg_ratLinFactor_sub_inv hhd hd.2.1 hd.2.2
      simpa [R₀, L₀, invDotTerm, sub_eq_add_neg] using h
    have hL₀ : ratFuncDeg L₀ ≤ ((-1 : ℤ) : WithBot ℤ) := by
      rw [ratFuncDeg_neg]; exact ratFuncDeg_invDotTerm_le hhd hd.2.1
    set S_tl := -(tl.map fun p ↦ invDotTerm p.1 p.2.1).sum
    have hS_tl : ratFuncDeg S_tl ≤ ((-1 : ℤ) : WithBot ℤ) := by
      rw [ratFuncDeg_neg]
      exact ratFuncDeg_list_sum_invDotTerm_le tl fun p hp ↦ hne p (List.mem_cons_of_mem _ hp)
    let R_new := R_tl + R₀ * (1 + S_tl + R_tl) + L₀ * (S_tl + R_tl)
    refine ⟨R_new, ?_, ?_⟩
    · have h1_deg : ratFuncDeg (1 + S_tl + R_tl) ≤ 0 := by
        refine (ratFuncDeg_add_le _ _).trans (max_le ?_ (hR_tl.trans (by decide)))
        exact (ratFuncDeg_add_le _ _).trans (max_le (by simp) (hS_tl.trans (by decide)))
      have hSr_deg : ratFuncDeg (S_tl + R_tl) ≤ ((-1 : ℤ) : WithBot ℤ) :=
        (ratFuncDeg_add_le _ _).trans (max_le hS_tl (hR_tl.trans (by decide)))
      have ht2 : ratFuncDeg (R₀ * (1 + S_tl + R_tl)) ≤ ((-2 : ℤ) : WithBot ℤ) := by
        rw [ratFuncDeg_mul]
        exact (add_le_add hR₀ h1_deg).trans_eq (by rfl)
      have ht3 : ratFuncDeg (L₀ * (S_tl + R_tl)) ≤ ((-2 : ℤ) : WithBot ℤ) := by
        rw [ratFuncDeg_mul]
        exact (add_le_add hL₀ hSr_deg).trans_eq (by rfl)
      exact (ratFuncDeg_add_le _ _).trans
        (max_le ((ratFuncDeg_add_le _ _).trans (max_le hR_tl ht2)) ht3)
    · have hhd_eq : ratLinFactor hd.1 hd.2.1 hd.2.2 = 1 + L₀ + R₀ := by dsimp [R₀]; ring
      rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, hprod_tl, hhd_eq]
      dsimp only [R_new, S_tl, L₀]
      ring

private noncomputable def ag2AsympSum (ω : ℂ) (m : ℕ) (τ : Fin 2 → ℂ) : RatFuncn 2 :=
  ∑ γ ∈ g2PosRoots ω,
    invDotTerm γ (bilinPair τ γ * ((ag2Mult ω m γ + ag2Mult ω m ((2 : ℂ) • γ) : ℕ) : ℂ))

private lemma ag2AsympSum_unrolled {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (τ : Fin 2 → ℂ) :
    ag2AsympSum ω m τ =
      invDotTerm (ag2Alpha ω 0) (bilinPair τ (ag2Alpha ω 0) * (m : ℂ)) +
      invDotTerm (ag2Alpha ω 1) (bilinPair τ (ag2Alpha ω 1) * (m : ℂ)) +
      invDotTerm (ag2Alpha ω 2) (bilinPair τ (ag2Alpha ω 2) * (m : ℂ)) +
      invDotTerm (ag2Beta ω 0) (bilinPair τ (ag2Beta ω 0) * (3 * (m : ℂ) + 1)) +
      invDotTerm (ag2Beta ω 1) (bilinPair τ (ag2Beta ω 1) * (3 * (m : ℂ) + 1)) +
      invDotTerm (ag2Beta ω 2) (bilinPair τ (ag2Beta ω 2) * (3 * (m : ℂ) + 1)) := by
  classical
  have hdisj : Disjoint (g2LongPosRoots ω) (g2ShortPosRoots ω) :=
    (disjoint_g2LongRoots_g2ShortRoots hω).mono
      (by rw [g2LongRoots_def]; exact Finset.subset_union_left)
      (by rw [g2ShortRoots_def]; exact Finset.subset_union_left)
  rw [ag2AsympSum, g2PosRoots_def, Finset.sum_union hdisj, g2LongPosRoots_def, g2ShortPosRoots_def,
    Finset.sum_image (fun i _ j _ hij ↦ ag2Alpha_injective hω hij),
    Finset.sum_image (fun i _ j _ hij ↦ ag2Beta_injective hω hij),
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [ag2Mult_ag2Alpha, ag2Mult_two_smul_ag2Alpha hω, add_zero, ag2Mult_ag2Beta hω,
    ag2Mult_two_smul_ag2Beta hω, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring

private lemma ratMapLinearEquiv_ag2AsympSum_of_subset {ω : ℂ} (hω : ω ≠ 0) (m : ℕ)
    {cfg : RootConfig 2} (hsub : cfg.roots ⊆ ag2Roots ω)
    {w : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)} (hw : w ∈ weylGroup cfg) (τ : Fin 2 → ℂ) :
    ratMapLinearEquiv w (ag2AsympSum ω m τ) = ag2AsympSum ω m (w τ) := by
  classical
  have hw_ip := bilinPair_weylGroup hw
  let term : (Fin 2 → ℂ) → (Fin 2 → ℂ) → RatFuncn 2 := fun σ γ ↦
    invDotTerm γ (bilinPair σ γ * ((ag2Mult ω m γ + ag2Mult ω m ((2 : ℂ) • γ) : ℕ) : ℂ))
  have hfull : ∀ σ : Fin 2 → ℂ,
      ag2AsympSum ω m σ = algebraMap ℂ (RatFuncn 2) (1 / 2 : ℂ) * ∑ γ ∈ g2Roots ω, term σ γ := by
    intro σ
    have hg2 : g2Roots ω = g2PosRoots ω ∪ (g2PosRoots ω).image Neg.neg := by
      ext v
      simp only [mem_g2Roots, mem_g2LongRoots, mem_g2ShortRoots, Finset.mem_union,
        Finset.mem_image, mem_g2PosRoots, mem_g2LongPosRoots, mem_g2ShortPosRoots]
      constructor
      · rintro (⟨i, rfl | rfl⟩ | ⟨i, rfl | rfl⟩)
        · exact Or.inl (Or.inl ⟨i, rfl⟩)
        · exact Or.inr ⟨ag2Alpha ω i, Or.inl ⟨i, rfl⟩, rfl⟩
        · exact Or.inl (Or.inr ⟨i, rfl⟩)
        · exact Or.inr ⟨ag2Beta ω i, Or.inr ⟨i, rfl⟩, rfl⟩
      · rintro ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨_, (⟨i, rfl⟩ | ⟨i, rfl⟩), rfl⟩)
        · exact Or.inl ⟨i, Or.inl rfl⟩
        · exact Or.inr ⟨i, Or.inl rfl⟩
        · exact Or.inl ⟨i, Or.inr rfl⟩
        · exact Or.inr ⟨i, Or.inr rfl⟩
    have hsub_pos : g2PosRoots ω ⊆ ag2PosRoots ω := by
      rw [ag2PosRoots_def]; exact Finset.subset_union_left
    have hdisj : Disjoint (g2PosRoots ω) ((g2PosRoots ω).image Neg.neg) :=
      (disjoint_ag2PosRoots_neg hω).mono hsub_pos (Finset.image_subset_image hsub_pos)
    rw [hg2, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ neg_injective h)]
    have hneg_eq : ∀ γ : Fin 2 → ℂ, term σ (-γ) = term σ γ := fun γ ↦ by
      dsimp only [term]
      rw [bilinPair_neg_right, neg_mul, smul_neg, ag2Mult_neg, ag2Mult_neg, invDotTerm_neg_vec]
    rw [Finset.sum_congr rfl fun γ _ ↦ hneg_eq γ, ← two_mul]
    have h2c : (2 : RatFuncn 2) = algebraMap ℂ (RatFuncn 2) 2 :=
      (map_ofNat (algebraMap ℂ (RatFuncn 2)) 2).symm
    rw [h2c, ← mul_assoc, ← map_mul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, map_one, one_mul]
    rfl
  rw [hfull τ, hfull (w τ), map_mul, AlgEquiv.commutes, map_sum]
  congr 1
  refine Finset.sum_nbij' (fun γ ↦ w γ) (fun γ ↦ w.symm γ)
    (fun γ hγ ↦ (weylGroup_mem_g2Roots_iff_of_subset hω hsub hw).mpr hγ)
    (fun γ hγ ↦ (weylGroup_mem_g2Roots_iff_of_subset hω hsub (inv_mem hw)).mpr hγ)
    (fun γ _ ↦ w.symm_apply_apply γ) (fun γ _ ↦ w.apply_symm_apply γ)
    fun γ _ ↦ ?_
  dsimp only [term, invDotTerm]
  rw [map_div₀, ratMapLinearEquiv_algebraMap, ratMapLinearEquiv_algebraMap]
  have hC : polyMapLinearEquiv w
      (MvPolynomial.C (bilinPair τ γ * ((ag2Mult ω m γ + ag2Mult ω m ((2 : ℂ) • γ) : ℕ) : ℂ))) =
      MvPolynomial.C
        (bilinPair (w τ) (w γ) *
          ((ag2Mult ω m (w γ) + ag2Mult ω m ((2 : ℂ) • (w γ)) : ℕ) : ℂ)) := by
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, MvPolynomial.algebraMap_eq, hw_ip,
      ← map_smul, ag2Mult_weylGroup_of_subset hω m hsub hw,
      ag2Mult_weylGroup_of_subset hω m hsub hw]
  have hL : polyMapLinearEquiv w (MvPolynomial.dotLinearForm γ) =
      MvPolynomial.dotLinearForm (w γ) := by
    have h := polyMapLinearEquiv_affineLinearForm hw_ip γ 0
    simpa using h
  rw [hC, hL]

private lemma scale_expanded {ω : ℂ} (m : ℕ) (τ : Fin 2 → ℂ) {P : RatFuncn 2}
    (ha : ag2SecondCoeff ω m τ = algebraMap ℂ (RatFuncn 2) (ag2SecondLambda ω m τ) * P)
    (hexp : ∃ R₀ : RatFuncn 2, ratFuncDeg R₀ ≤ ((-2 : ℤ) : WithBot ℤ) ∧
      P = 1 - ag2AsympSum ω m τ + R₀) :
    ∃ R : RatFuncn 2, ratFuncDeg R ≤ ((-2 : ℤ) : WithBot ℤ) ∧
      ag2SecondCoeff ω m τ =
        algebraMap ℂ (RatFuncn 2) (ag2SecondLambda ω m τ) -
        algebraMap ℂ (RatFuncn 2) (ag2SecondLambda ω m τ) * ag2AsympSum ω m τ + R := by
  obtain ⟨R₀, hR₀, hP⟩ := hexp
  let Lc := algebraMap ℂ (RatFuncn 2) (ag2SecondLambda ω m τ)
  refine ⟨Lc * R₀, ?_, ?_⟩
  · by_cases h0 : ag2SecondLambda ω m τ = 0
    · simp [Lc, h0]
    · rw [ratFuncDeg_mul, ratFuncDeg_algebraMap_C_of_ne_zero h0, zero_add]; exact hR₀
  · rw [ha, hP]; dsimp only [Lc]; ring

private lemma ag2Alpha_ne_zero {ω : ℂ} (hω : ω ≠ 0) (i : Fin 3) : ag2Alpha ω i ≠ 0 :=
  ne_zero_of_bilinPair_self_ne_zero (bilinPair_ag2Alpha_self_ne_zero hω i)

private lemma ag2Beta_ne_zero {ω : ℂ} (hω : ω ≠ 0) (i : Fin 3) : ag2Beta ω i ≠ 0 :=
  ne_zero_of_bilinPair_self_ne_zero (bilinPair_ag2Beta_self_ne_zero hω i)

private lemma exists_expanded_four_beta_zero {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) :
    ∃ R : RatFuncn 2, ratFuncDeg R ≤ ((-2 : ℤ) : WithBot ℤ) ∧
      ag2SecondCoeff ω m ((4 : ℂ) • ag2Beta ω 0) =
        algebraMap ℂ (RatFuncn 2) (ag2SecondLambda ω m ((4 : ℂ) • ag2Beta ω 0)) -
        algebraMap ℂ (RatFuncn 2) (ag2SecondLambda ω m ((4 : ℂ) • ag2Beta ω 0)) *
          ag2AsympSum ω m ((4 : ℂ) • ag2Beta ω 0) + R := by
  refine scale_expanded m _ (ag2SecondCoeff_four_smul_ag2Beta_zero_unrolled hω m) ?_
  let fs : List ((Fin 2 → ℂ) × ℂ × ℂ) :=
    [(ag2Alpha ω 1, -(3 * (m : ℂ) * ω ^ 2), 0),
     (ag2Alpha ω 1, -(3 * (m : ℂ) * ω ^ 2), 3 * ω ^ 2),
     (ag2Alpha ω 2, 3 * (m : ℂ) * ω ^ 2, 0),
     (ag2Alpha ω 2, 3 * (m : ℂ) * ω ^ 2, -(3 * ω ^ 2)),
     (ag2Beta ω 1, (3 * (m : ℂ) + 2) * ω ^ 2, 0),
     (ag2Beta ω 1, 3 * (m : ℂ) * ω ^ 2, -ω ^ 2),
     (ag2Beta ω 2, -((3 * (m : ℂ) + 2) * ω ^ 2), 0),
     (ag2Beta ω 2, -(3 * (m : ℂ) * ω ^ 2), ω ^ 2),
     (ag2Beta ω 0, (3 * (m : ℂ) + 2) * ω ^ 2, 0),
     (ag2Beta ω 0, 3 * (m : ℂ) * ω ^ 2, -ω ^ 2),
     (ag2Beta ω 0, (3 * (m : ℂ) + 2) * ω ^ 2, -2 * ω ^ 2),
     (ag2Beta ω 0, 3 * (m : ℂ) * ω ^ 2, -3 * ω ^ 2)]
  obtain ⟨R₀, hR₀, hprod⟩ := exists_list_ratLinFactor_expanded fs (by
    simp only [fs, List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      dsimp only <;> first | exact ag2Alpha_ne_zero hω _ | exact ag2Beta_ne_zero hω _)
  refine ⟨R₀, hR₀, ?_⟩
  have hsum : (fs.map fun p ↦ invDotTerm p.1 p.2.1).sum =
      ag2AsympSum ω m ((4 : ℂ) • ag2Beta ω 0) := by
    simp only [fs, List.map, List.sum_cons, List.sum_nil, add_zero]
    rw [ag2AsympSum_unrolled hω]
    simp only [bilinPair_smul_left, bilinPair_ag2Beta_ag2Alpha_same,
      bilinPair_comm (ag2Beta ω 0) (ag2Alpha ω 1), bilinPair_ag2Alpha_one_ag2Beta_zero,
      bilinPair_comm (ag2Beta ω 0) (ag2Alpha ω 2), bilinPair_ag2Alpha_two_ag2Beta_zero,
      bilinPair_ag2Beta_self, bilinPair_ag2Beta_zero_one, bilinPair_ag2Beta_zero_two,
      mul_zero, zero_mul, invDotTerm_zero, zero_add]
    rw [show 4 * (-(3 / 2 : ℂ) * ω ^ 2) * (m : ℂ) =
          -(3 * (m : ℂ) * ω ^ 2) + -(3 * (m : ℂ) * ω ^ 2) by ring,
      show 4 * ((3 / 2 : ℂ) * ω ^ 2) * (m : ℂ) =
          3 * (m : ℂ) * ω ^ 2 + 3 * (m : ℂ) * ω ^ 2 by ring,
      show 4 * ((1 / 2 : ℂ) * ω ^ 2) * (3 * (m : ℂ) + 1) =
          (3 * (m : ℂ) + 2) * ω ^ 2 + 3 * (m : ℂ) * ω ^ 2 by ring,
      show 4 * (-(1 / 2 : ℂ) * ω ^ 2) * (3 * (m : ℂ) + 1) =
          -((3 * (m : ℂ) + 2) * ω ^ 2) + -(3 * (m : ℂ) * ω ^ 2) by ring,
      show 4 * ω ^ 2 * (3 * (m : ℂ) + 1) =
          (3 * (m : ℂ) + 2) * ω ^ 2 + 3 * (m : ℂ) * ω ^ 2 +
            (3 * (m : ℂ) + 2) * ω ^ 2 + 3 * (m : ℂ) * ω ^ 2 by ring]
    simp only [← invDotTerm_add]
    ring
  rw [hsum] at hprod
  simp only [fs, List.map, List.prod_cons, List.prod_nil, mul_one] at hprod
  linear_combination hprod

private lemma exists_expanded_two_beta_zero {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) :
    ∃ R : RatFuncn 2, ratFuncDeg R ≤ ((-2 : ℤ) : WithBot ℤ) ∧
      ag2SecondCoeff ω m ((2 : ℂ) • ag2Beta ω 0) =
        algebraMap ℂ (RatFuncn 2) (ag2SecondLambda ω m ((2 : ℂ) • ag2Beta ω 0)) -
        algebraMap ℂ (RatFuncn 2) (ag2SecondLambda ω m ((2 : ℂ) • ag2Beta ω 0)) *
          ag2AsympSum ω m ((2 : ℂ) • ag2Beta ω 0) + R := by
  refine scale_expanded m _ (ag2SecondCoeff_two_smul_ag2Beta_zero_unrolled hω m) ?_
  let fs : List ((Fin 2 → ℂ) × ℂ × ℂ) :=
    [(ag2Alpha ω 0, 2 * ω ^ 2, 3 * ω ^ 2),
     (ag2Alpha ω 0, -(2 * ω ^ 2), -(3 * ω ^ 2)),
     (ag2Alpha ω 1, -(3 * (m : ℂ) * ω ^ 2), 0),
     (ag2Alpha ω 2, 3 * (m : ℂ) * ω ^ 2, 0),
     (ag2Beta ω 1, (3 * (m : ℂ) + 2) * ω ^ 2, 0),
     (ag2Beta ω 1, -(3 * (m : ℂ) * ω ^ 2), -2 * ω ^ 2),
     (ag2Beta ω 1, (3 * (m : ℂ) - 1) * ω ^ 2, ω ^ 2),
     (ag2Beta ω 2, -((3 * (m : ℂ) + 2) * ω ^ 2), 0),
     (ag2Beta ω 2, 3 * (m : ℂ) * ω ^ 2, 2 * ω ^ 2),
     (ag2Beta ω 2, -((3 * (m : ℂ) - 1) * ω ^ 2), -ω ^ 2),
     (ag2Beta ω 0, (3 * (m : ℂ) + 2) * ω ^ 2, 0),
     (ag2Beta ω 0, 3 * (m : ℂ) * ω ^ 2, -ω ^ 2),
     (ag2Beta ω 0, -4 * ω ^ 2, -3 * ω ^ 2),
     (ag2Beta ω 0, 4 * ω ^ 2, ω ^ 2)]
  obtain ⟨R₀, hR₀, hprod⟩ := exists_list_ratLinFactor_expanded fs (by
    simp only [fs, List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      dsimp only <;> first | exact ag2Alpha_ne_zero hω _ | exact ag2Beta_ne_zero hω _)
  refine ⟨R₀, hR₀, ?_⟩
  have hsum : (fs.map fun p ↦ invDotTerm p.1 p.2.1).sum =
      ag2AsympSum ω m ((2 : ℂ) • ag2Beta ω 0) := by
    simp only [fs, List.map, List.sum_cons, List.sum_nil, add_zero]
    rw [ag2AsympSum_unrolled hω]
    simp only [bilinPair_smul_left, bilinPair_ag2Beta_ag2Alpha_same,
      bilinPair_comm (ag2Beta ω 0) (ag2Alpha ω 1), bilinPair_ag2Alpha_one_ag2Beta_zero,
      bilinPair_comm (ag2Beta ω 0) (ag2Alpha ω 2), bilinPair_ag2Alpha_two_ag2Beta_zero,
      bilinPair_ag2Beta_self, bilinPair_ag2Beta_zero_one, bilinPair_ag2Beta_zero_two,
      mul_zero, zero_mul, invDotTerm_zero, zero_add]
    have h0 : invDotTerm (ag2Alpha ω 0) (2 * ω ^ 2) +
        invDotTerm (ag2Alpha ω 0) (-(2 * ω ^ 2)) = 0 := by
      rw [invDotTerm_add, add_neg_cancel, invDotTerm_zero]
    rw [show 2 * (-(3 / 2 : ℂ) * ω ^ 2) * (m : ℂ) = -(3 * (m : ℂ) * ω ^ 2) by ring,
      show 2 * ((3 / 2 : ℂ) * ω ^ 2) * (m : ℂ) = 3 * (m : ℂ) * ω ^ 2 by ring,
      show 2 * ((1 / 2 : ℂ) * ω ^ 2) * (3 * (m : ℂ) + 1) =
          (3 * (m : ℂ) + 2) * ω ^ 2 + -(3 * (m : ℂ) * ω ^ 2) + (3 * (m : ℂ) - 1) * ω ^ 2 by ring,
      show 2 * (-(1 / 2 : ℂ) * ω ^ 2) * (3 * (m : ℂ) + 1) =
          -((3 * (m : ℂ) + 2) * ω ^ 2) + 3 * (m : ℂ) * ω ^ 2 +
            -((3 * (m : ℂ) - 1) * ω ^ 2) by ring,
      show 2 * ω ^ 2 * (3 * (m : ℂ) + 1) =
          (3 * (m : ℂ) + 2) * ω ^ 2 + 3 * (m : ℂ) * ω ^ 2 + -4 * ω ^ 2 + 4 * ω ^ 2 by ring]
    simp only [← invDotTerm_add]
    linear_combination h0
  rw [hsum] at hprod
  simp only [fs, List.map, List.prod_cons, List.prod_nil, mul_one] at hprod
  linear_combination hprod

private lemma exists_expanded_two_alpha_zero {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) :
    ∃ R : RatFuncn 2, ratFuncDeg R ≤ ((-2 : ℤ) : WithBot ℤ) ∧
      ag2SecondCoeff ω m ((2 : ℂ) • ag2Alpha ω 0) =
        algebraMap ℂ (RatFuncn 2) (ag2SecondLambda ω m ((2 : ℂ) • ag2Alpha ω 0)) -
        algebraMap ℂ (RatFuncn 2) (ag2SecondLambda ω m ((2 : ℂ) • ag2Alpha ω 0)) *
          ag2AsympSum ω m ((2 : ℂ) • ag2Alpha ω 0) + R := by
  refine scale_expanded m _ (ag2SecondCoeff_two_smul_ag2Alpha_zero_unrolled hω m) ?_
  let fs : List ((Fin 2 → ℂ) × ℂ × ℂ) :=
    [(ag2Beta ω 1, (3 * (m : ℂ) + 2) * ω ^ 2, 0),
     (ag2Beta ω 1, (3 * (m : ℂ) + 1) * ω ^ 2, -ω ^ 2),
     (ag2Beta ω 1, 3 * (m : ℂ) * ω ^ 2, -2 * ω ^ 2),
     (ag2Beta ω 2, (3 * (m : ℂ) + 2) * ω ^ 2, 0),
     (ag2Beta ω 2, (3 * (m : ℂ) + 1) * ω ^ 2, -ω ^ 2),
     (ag2Beta ω 2, 3 * (m : ℂ) * ω ^ 2, -2 * ω ^ 2),
     (ag2Beta ω 0, 6 * ω ^ 2, ω ^ 2),
     (ag2Beta ω 0, -(6 * ω ^ 2), -ω ^ 2),
     (ag2Alpha ω 1, 3 * (m : ℂ) * ω ^ 2, 0),
     (ag2Alpha ω 2, 3 * (m : ℂ) * ω ^ 2, 0),
     (ag2Alpha ω 0, 3 * (m : ℂ) * ω ^ 2, 0),
     (ag2Alpha ω 0, 3 * (m : ℂ) * ω ^ 2, -(3 * ω ^ 2))]
  obtain ⟨R₀, hR₀, hprod⟩ := exists_list_ratLinFactor_expanded fs (by
    simp only [fs, List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      dsimp only <;> first | exact ag2Alpha_ne_zero hω _ | exact ag2Beta_ne_zero hω _)
  refine ⟨R₀, hR₀, ?_⟩
  have hsum : (fs.map fun p ↦ invDotTerm p.1 p.2.1).sum =
      ag2AsympSum ω m ((2 : ℂ) • ag2Alpha ω 0) := by
    simp only [fs, List.map, List.sum_cons, List.sum_nil, add_zero]
    rw [ag2AsympSum_unrolled hω]
    simp only [bilinPair_smul_left, bilinPair_ag2Alpha_self, bilinPair_ag2Alpha_zero_one,
      bilinPair_ag2Alpha_zero_two, bilinPair_ag2Alpha_ag2Beta_same,
      bilinPair_ag2Alpha_zero_ag2Beta_one, bilinPair_ag2Alpha_zero_ag2Beta_two,
      mul_zero, zero_mul, invDotTerm_zero]
    have h0 : invDotTerm (ag2Beta ω 0) (6 * ω ^ 2) +
        invDotTerm (ag2Beta ω 0) (-(6 * ω ^ 2)) = 0 := by
      rw [invDotTerm_add, add_neg_cancel, invDotTerm_zero]
    rw [show 2 * (3 * ω ^ 2) * (m : ℂ) = 3 * (m : ℂ) * ω ^ 2 + 3 * (m : ℂ) * ω ^ 2 by ring,
      show 2 * ((3 / 2 : ℂ) * ω ^ 2) * (m : ℂ) = 3 * (m : ℂ) * ω ^ 2 by ring,
      show 2 * ((3 / 2 : ℂ) * ω ^ 2) * (3 * (m : ℂ) + 1) =
          (3 * (m : ℂ) + 2) * ω ^ 2 + (3 * (m : ℂ) + 1) * ω ^ 2 + 3 * (m : ℂ) * ω ^ 2 by ring]
    simp only [← invDotTerm_add]
    linear_combination h0
  rw [hsum] at hprod
  simp only [fs, List.map, List.prod_cons, List.prod_nil, mul_one] at hprod
  linear_combination hprod

/-- Degree-`(-1)` asymptotic expansion of $a_\tau^{(2)}(z)$ across `τ ∈ twoAG2Shifts ω`:
$$a_\tau^{(2)}(z) = \lambda_\tau - \lambda_\tau \sum_{\gamma \in G_{2,+}}
\frac{\langle \tau, \gamma \rangle (m_\gamma + m_{2\gamma})}{\langle \gamma, z \rangle} + R(z)$$
with $\deg R \le -2$. -/
theorem exists_ag2SecondCoeff_expanded {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) {τ : Fin 2 → ℂ}
    (hτ : τ ∈ twoAG2Shifts ω) :
    ∃ R : RatFuncn 2, ratFuncDeg R ≤ ((-2 : ℤ) : WithBot ℤ) ∧
      ag2SecondCoeff ω m τ =
        algebraMap ℂ (RatFuncn 2) (ag2SecondLambda ω m τ) -
        algebraMap ℂ (RatFuncn 2) (ag2SecondLambda ω m τ) *
          ∑ γ ∈ g2PosRoots ω,
            algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
              (MvPolynomial.C (bilinPair τ γ *
                ((ag2Mult ω m γ + ag2Mult ω m ((2 : ℂ) • γ) : ℕ) : ℂ))) /
            algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
              (MvPolynomial.dotLinearForm γ) + R := by
  have hsub : (ag2Config ω hω 1 le_rfl).roots ⊆ ag2Roots ω := by simp
  obtain ⟨w, hw, hrep⟩ := exists_weylGroup_rep_of_mem_twoAG2Shifts hω 1 le_rfl hτ
  have hbase : ∀ τ₀ : Fin 2 → ℂ,
      (τ₀ = (4 : ℂ) • ag2Beta ω 0 ∨ τ₀ = (2 : ℂ) • ag2Beta ω 0 ∨ τ₀ = (2 : ℂ) • ag2Alpha ω 0) →
      ∃ R₀ : RatFuncn 2, ratFuncDeg R₀ ≤ ((-2 : ℤ) : WithBot ℤ) ∧
        ag2SecondCoeff ω m τ₀ =
          algebraMap ℂ (RatFuncn 2) (ag2SecondLambda ω m τ₀) -
          algebraMap ℂ (RatFuncn 2) (ag2SecondLambda ω m τ₀) * ag2AsympSum ω m τ₀ + R₀ := by
    rintro _ (rfl | rfl | rfl)
    · exact exists_expanded_four_beta_zero hω m
    · exact exists_expanded_two_beta_zero hω m
    · exact exists_expanded_two_alpha_zero hω m
  rcases hrep with rfl | rfl | rfl <;>
    [obtain ⟨R₀, hR₀, hexp₀⟩ := hbase _ (Or.inl rfl);
     obtain ⟨R₀, hR₀, hexp₀⟩ := hbase _ (Or.inr (Or.inl rfl));
     obtain ⟨R₀, hR₀, hexp₀⟩ := hbase _ (Or.inr (Or.inr rfl))] <;>
  · refine ⟨ratMapLinearEquiv w R₀, by rw [ratFuncDeg_ratMapLinearEquiv]; exact hR₀, ?_⟩
    have himg := congrArg (ratMapLinearEquiv w) hexp₀
    rw [ratMapLinearEquiv_ag2SecondCoeff_of_subset hω m hsub hw, map_add, map_sub, map_mul,
      AlgEquiv.commutes, ← ag2SecondLambda_weylGroup_of_subset hω m hsub hw,
      ratMapLinearEquiv_ag2AsympSum_of_subset hω m hsub hw] at himg
    exact himg

end AsymptoticExpansion

end Papers.arxiv_2204_03677
