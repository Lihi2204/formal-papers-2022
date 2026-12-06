module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debasmita Mukherjee, Sishu Shankar Muni,
   Hammed Olawale Fatoyinbo, "Dynamical Model of Mild Atherosclerosis: Applied Mathematical
   Aspects", arXiv:2205.14982, https://arxiv.org/abs/2205.14982. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_14982.TwoParamPlane
public import PaperLib.Analysis.ODE.Chetaev

import Papers.arxiv_2205_14982.HopfLyapunovBridge
import Papers.arxiv_2205_14982.SubcriticalHopfLimitCycle

/-!
# Two-Parameter `(b, d)` Bifurcation Analysis: Saddle-Node (`LP`), Bogdanov–Takens (`BT`), and `GH`

This module formalizes Section 3.2 (two-parameter `(b, d)` bifurcation diagrams for `e = 1`
and `e = 5`, and Table 2) of Mukherjee, Muni, and Fatoyinbo (`arXiv:2205.14982`):

1. **Two-parameter `(b, d)` saddle-node (`LP`) locus (`table1_twoParam_saddleNode_curve`,
   `table1_no_interior_equil_of_d_le_three_div_22`)**: along the interior equilibrium manifold
   `(m, M) = (3 (M e + 1) / W, M)` with `W = 22 d - 3 (M e + 1) > 0`, the saddle-node condition
   `det J = 0` holds along `d = 3 (M e + 1)^2 / 22`, `b = 5 / (12 e M^2)`; moreover, for
   `0 < d ≤ 3 / 22`, no positive interior equilibrium exists for any `b > 0`.
2. **Bogdanov–Takens (`BT`) cubic (`bogdanovTakensCubic`, `table1_unique_bogdanovTakens`,
   `table1_bogdanovTakens_e1_and_e5`)**: imposing `tr J = 0` together with `det J = 0` reduces
   for every `e > 0` to the monotone cubic `132 e^2 M^3 - 15 e M - 125 = 0`, which has a unique
   positive root `M_BT(e)`. For `e = 1` (`M_BT ∈ (1.02, 1.03)`, `d_BT ∈ (0.55, 0.57)`,
   `b_BT ∈ (0.39, 0.41)`) and `e = 5` (`M_BT ∈ (0.35, 0.36)`, `d_BT ∈ (1.03, 1.08)`,
   `b_BT ∈ (0.64, 0.69)`), this gives the unique codimension-2 Bogdanov–Takens point
   (`tr J = 0` and `det J = 0`) corresponding to the numerical MATCONT points `(0.42, 0.543)` and
   `(0.6489, 1.063)`.
3. **Table 2 three-region dynamical classification and subcritical Hopf limit cycle
   (`table1_d3_subcritical_unstable_limit_cycle`, `table1_twoParam_region_classification`)**:
   formalizes all three dynamical regimes over the full `(b, d)`-plane (`0 < b`, `0 < d`, `e = 1`)
   — Region III (unique Lyapunov-stable boundary branch, no interior equilibria, and no non-constant
   periodic orbits in the nonnegative quadrant), Region I (`d > d_BT`, `b_LP(d) < b < b_HB(d)`:
   two unstable interior equilibria plus Lyapunov-stable boundary branch), and Region II
   (`3/22 < d ≤ d_BT, b > b_LP(d)` or `d > d_BT, b > b_HB(d)`: bistability between `upperEquil`
   and the boundary branch plus unstable lower saddle) — together with the continuous branch of
   orbitally unstable non-constant periodic orbits emitted at `d = 3, b = table1HopfB` into
   Region II (`table1HopfB < b s`).
4. **Generalized Hopf (`GH`) criticality sign change (`table1_e5_hopf_criticality_sign_change`)**:
   along the `e = 5` Hopf curve (`tr J = 0`, `det J > 0`), the first Lyapunov coefficient
   `matcontHopfAlpha` is strictly negative (supercritical) at `M = 3` (`d₁ ∈ (2.75, 2.76)`,
   `b₁ ∈ (0.52, 0.54)`) and strictly positive (subcritical) at `M = 4` (`d₂ ∈ (3.48, 3.49)`,
   `b₂ ∈ (0.47, 0.49)`), transitioning from supercritical (`α < 0`) to subcritical (`α > 0`) as
   `d` increases. Note that `Athero.tex:640` writes `(d, b) = (0.5004, 3.146)` with
   transposed coordinates and describes the criticality change as subcritical-to-supercritical with
   increasing `d`, whereas the exact first Lyapunov coefficient transitions from supercritical
   (`α < 0` at `d₁ ∈ (2.75, 2.76)`) to subcritical (`α > 0` at `d₂ ∈ (3.48, 3.49)`) as `d`
   increases.
-/

public section

namespace Papers.arxiv_2205_14982

open Filter Matrix Real Set Topology
open scoped Topology

/-- Intake parameter `d_LP(e, M) = 3 (M e + 1)^2 / 22` along the two-parameter `(b, d)`
saddle-node (`LP`) curve of `table1Params b d e`. -/
@[expose] noncomputable def table1SaddleNodeD (e M : ℝ) : ℝ :=
  3 * (M * e + 1) ^ 2 / 22

/-- Explicit defining formula for `table1SaddleNodeD`. -/
theorem table1SaddleNodeD_def (e M : ℝ) :
    table1SaddleNodeD e M = 3 * (M * e + 1) ^ 2 / 22 := rfl

/-- Equational unfolding of `table1SaddleNodeD`. -/
@[simp, grind =] theorem table1SaddleNodeD_apply (e M : ℝ) :
    table1SaddleNodeD e M = 3 * (M * e + 1) ^ 2 / 22 := rfl

/-- Ingestion parameter `b_LP(e, M) = 5 / (12 e M^2)` along the two-parameter `(b, d)`
saddle-node (`LP`) curve of `table1Params b d e`. -/
@[expose] noncomputable def table1SaddleNodeB2 (e M : ℝ) : ℝ :=
  5 / (12 * e * M ^ 2)

/-- Explicit defining formula for `table1SaddleNodeB2`. -/
theorem table1SaddleNodeB2_def (e M : ℝ) :
    table1SaddleNodeB2 e M = 5 / (12 * e * M ^ 2) := rfl

/-- Equational unfolding of `table1SaddleNodeB2`. -/
@[simp, grind =] theorem table1SaddleNodeB2_apply (e M : ℝ) :
    table1SaddleNodeB2 e M = 5 / (12 * e * M ^ 2) := rfl

/-- **Two-parameter `(b, d)` saddle-node (`LP`) locus**: for every `0 < e` and `0 < M`,
`(b, d) = (table1SaddleNodeB2 e M, table1SaddleNodeD e M)` gives a positive interior equilibrium
`(1 / (M * e), M)` of `table1Params b d e` at which `det J = 0` and
`tr J = (132 * e ^ 2 * M ^ 3 - 15 * e * M - 125) / (2500 * M ^ 2 * e * (M * e + 1))`. -/
theorem table1_twoParam_saddleNode_curve {e M : ℝ} (he : 0 < e) (hM : 0 < M) :
    let d := table1SaddleNodeD e M
    let b := table1SaddleNodeB2 e M
    let m := 1 / (M * e)
    let p := table1Params b d e
    let J := reducedJacobian p m M
    0 < d ∧ 0 < b ∧ 0 < 22 * d - 3 * (M * e + 1) ∧
      3 * (M * e + 1) / (22 * d - 3 * (M * e + 1)) = m ∧
      5 * (M * e + 1) / (4 * M * (22 * d - 3 * (M * e + 1))) = b ∧
      p.IsPositive ∧ (m, M) ∈ admissibleDom p ∧ reducedField p (m, M) = (0, 0) ∧
      J.det = 0 ∧
      J.trace =
        (132 * e ^ 2 * M ^ 3 - 15 * e * M - 125) / (2500 * M ^ 2 * e * (M * e + 1)) := by
  intro d b m p J
  have hMe : 0 < M * e := mul_pos hM he
  have hX : 0 < M * e + 1 := by linarith
  have hd : 0 < d := by dsimp only [d]; rw [table1SaddleNodeD_apply]; positivity
  have hb : 0 < b := by dsimp only [b]; rw [table1SaddleNodeB2_apply]; positivity
  have hW_eq : 22 * d - 3 * (M * e + 1) = 3 * (M * e) * (M * e + 1) := by
    dsimp only [d]; rw [table1SaddleNodeD_apply]; field_simp; ring
  have hW : 0 < 22 * d - 3 * (M * e + 1) := by rw [hW_eq]; positivity
  have hm_eq : 3 * (M * e + 1) / (22 * d - 3 * (M * e + 1)) = m := by
    rw [hW_eq]; dsimp only [m]; field_simp [hMe.ne', hX.ne']
  have hb_eq : 5 * (M * e + 1) / (4 * M * (22 * d - 3 * (M * e + 1))) = b := by
    rw [hW_eq]; dsimp only [b]; rw [table1SaddleNodeB2_apply]; field_simp [hM.ne', he.ne', hX.ne']
    ring
  obtain ⟨_, _, hp, _, hdom, heq, _, _, _, _, htr_eq, hdet_eq, _⟩ := table1_gen_jac hd he hM hW
  rw [hb_eq] at hp
  rw [hm_eq] at hdom
  rw [hm_eq, hb_eq] at heq htr_eq hdet_eq
  refine ⟨hd, hb, hW, hm_eq, hb_eq, hp, hdom, heq, ?_, ?_⟩
  · change (reducedJacobian p m M).det = 0
    rw [hdet_eq]; dsimp only [d]; rw [table1SaddleNodeD_apply]; field_simp [hd.ne', hM.ne', hW.ne']
    ring
  · change (reducedJacobian p m M).trace = _
    rw [htr_eq]
    have hD_ne : 2500 * d * M * (22 * d - 3 * (M * e + 1)) ≠ 0 := by positivity
    field_simp [hd.ne', hM.ne', he.ne', hX.ne', hW.ne', hD_ne]
    dsimp only [d]; rw [table1SaddleNodeD_apply]; ring

/-- **Non-existence of positive interior equilibria for `0 < d ≤ 3 / 22`**: for every `0 < b`,
`0 < e`, and `0 < d ≤ 3 / 22`, `table1Params b d e` has no positive interior equilibrium
`(m, M)` (`0 < m`, `0 < M`), lying inside the grey non-existence region of the Section 3.1–3.2
two-parameter `(b, d)` stability and bifurcation diagrams. -/
theorem table1_no_interior_equil_of_d_le_three_div_22 {b d e : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hd_le : d ≤ 3 / 22) (he : 0 < e) :
    ¬ ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ reducedField (table1Params b d e) (m, M) = (0, 0) := by
  rintro ⟨m, M, hm, hM, heq⟩
  have hp : (table1Params b d e).IsPositive := isPositive_table1Params hb hd he
  have hdom : (m, M) ∈ admissibleDom (table1Params b d e) :=
    nonneg_quadrant_subset_admissibleDom hp ⟨hm.le, hM.le⟩
  have h1 : reducedField1 (table1Params b d e) (m, M).1 (m, M).2 = 0 := congrArg Prod.fst heq
  rw [reducedField1_eq_div_reducedDenom hdom.1.ne' hdom.2.1.ne'] at h1
  have h1' : (table1Params b d e).a * (table1Params b d e).d * m /
      ((1 + (table1Params b d e).σ) * reducedDenom (table1Params b d e) m M) -
      (table1Params b d e).ε - (table1Params b d e).c = 0 :=
    (mul_eq_zero.mp h1).resolve_right hm.ne'
  have hD_pos : 0 < (1 + (table1Params b d e).σ) * reducedDenom (table1Params b d e) m M :=
    mul_pos hp.one_add_σ_pos hdom.2.2
  rw [sub_eq_zero, sub_eq_iff_eq_add, div_eq_iff hD_pos.ne', reducedDenom_apply, table1Params_a,
    table1Params_d, table1Params_e, table1Params_f, table1Params_ε, table1Params_c,
    table1Params_σ] at h1'
  have hMe : 0 < M * e := mul_pos hM he
  nlinarith

/-- Bogdanov–Takens (`BT`) polynomial `132 e^2 M^3 - 15 e M - 125` along the `(b, d)`
saddle-node curve `table1_twoParam_saddleNode_curve`. -/
@[expose] def bogdanovTakensCubic (e M : ℝ) : ℝ :=
  132 * e ^ 2 * M ^ 3 - 15 * e * M - 125

/-- Explicit defining formula for `bogdanovTakensCubic`. -/
theorem bogdanovTakensCubic_def (e M : ℝ) :
    bogdanovTakensCubic e M = 132 * e ^ 2 * M ^ 3 - 15 * e * M - 125 := rfl

/-- Equational unfolding of `bogdanovTakensCubic`. -/
@[simp, grind =] theorem bogdanovTakensCubic_apply (e M : ℝ) :
    bogdanovTakensCubic e M = 132 * e ^ 2 * M ^ 3 - 15 * e * M - 125 := rfl

private lemma bogdanovTakensCubic_unique_pos {e : ℝ} (he : 0 < e) :
    ∃ M : ℝ, 0 < M ∧ bogdanovTakensCubic e M = 0 ∧
      ∀ M' : ℝ, 0 < M' → bogdanovTakensCubic e M' = 0 → M' = M := by
  have hcont : Continuous (bogdanovTakensCubic e) := by
    rw [show bogdanovTakensCubic e = fun M : ℝ ↦ 132 * e ^ 2 * M ^ 3 - 15 * e * M - 125 from rfl]
    fun_prop
  let hi : ℝ := 2 / e + 2
  have hhi_pos : 0 < hi := by positivity
  have h0 : bogdanovTakensCubic e 0 ≤ 0 := by rw [bogdanovTakensCubic_apply]; norm_num
  have hhi : 0 ≤ bogdanovTakensCubic e hi := by
    rw [bogdanovTakensCubic_apply]
    have hehi : e * hi = 2 + 2 * e := by dsimp only [hi]; field_simp [he.ne']
    have hcub : 132 * e ^ 2 * hi ^ 3 = 132 * (e * hi) ^ 2 * hi := by ring
    rw [hcub, hehi]
    nlinarith [sq_nonneg e]
  obtain ⟨M, hM_mem, hzM⟩ := intermediate_value_Icc hhi_pos.le hcont.continuousOn ⟨h0, hhi⟩
  have hM_pos : 0 < M := lt_of_le_of_ne hM_mem.1 fun h ↦ by
    rw [← h, bogdanovTakensCubic_apply] at hzM; norm_num at hzM
  have hquad_pos : 15 * e < 132 * e ^ 2 * M ^ 2 := by
    have hz := hzM
    rw [bogdanovTakensCubic_apply] at hz
    have h1 : 132 * e ^ 2 * M ^ 3 = 15 * e * M + 125 := by linarith
    have h2 : 15 * e * M < 132 * e ^ 2 * M ^ 3 := by linarith
    have h3 : (15 * e) * M < (132 * e ^ 2 * M ^ 2) * M := by linarith
    exact lt_of_mul_lt_mul_right h3 hM_pos.le
  refine ⟨M, hM_pos, hzM, fun M' hM' hzM' ↦ ?_⟩
  have hsub : bogdanovTakensCubic e M' - bogdanovTakensCubic e M =
      (M' - M) * (132 * e ^ 2 * (M' ^ 2 + M' * M + M ^ 2) - 15 * e) := by
    rw [bogdanovTakensCubic_apply, bogdanovTakensCubic_apply]; ring
  rw [hzM', hzM, sub_self, eq_comm, mul_eq_zero] at hsub
  rcases hsub with hMM | hfac
  · exact sub_eq_zero.mp hMM
  · exfalso
    have hpos_terms : 0 < 132 * e ^ 2 * (M' ^ 2 + M' * M) := by positivity
    nlinarith

/-- Unique positive root `M_BT(e) > 0` of `132 e^2 M^3 - 15 e M - 125 = 0` at the codimension-2
Bogdanov–Takens (`BT`) point for any `e > 0`. -/
noncomputable def bogdanovTakensM {e : ℝ} (he : 0 < e) : ℝ :=
  Classical.choose (bogdanovTakensCubic_unique_pos he)

/-- **Bogdanov–Takens (`BT`) characterization for every `e > 0`**: setting
`M_BT := bogdanovTakensM he`, `d_BT := table1SaddleNodeD e M_BT`,
`b_BT := table1SaddleNodeB2 e M_BT`, and `m_BT := 1 / (M_BT * e)`, `(m_BT, M_BT)` is the unique
positive interior equilibrium on the `table1_gen_jac` manifold where `J` simultaneously satisfies
`det J = 0` and `tr J = 0` (codimension-2 double zero eigenvalue). -/
theorem table1_unique_bogdanovTakens {e : ℝ} (he : 0 < e) :
    let M_BT := bogdanovTakensM he
    let d_BT := table1SaddleNodeD e M_BT
    let b_BT := table1SaddleNodeB2 e M_BT
    let m_BT := 1 / (M_BT * e)
    let p_BT := table1Params b_BT d_BT e
    let J_BT := reducedJacobian p_BT m_BT M_BT
    0 < M_BT ∧ 0 < d_BT ∧ 0 < b_BT ∧
      reducedField p_BT (m_BT, M_BT) = (0, 0) ∧
      J_BT.det = 0 ∧ J_BT.trace = 0 ∧
      ∀ d M : ℝ, 0 < d → 0 < M → 0 < 22 * d - 3 * (M * e + 1) →
        let X := M * e + 1; let W := 22 * d - 3 * X
        let J := reducedJacobian (table1Params (5 * X / (4 * M * W)) d e) (3 * X / W) M
        J.det = 0 → J.trace = 0 → M = M_BT ∧ d = d_BT := by
  intro M_BT d_BT b_BT m_BT p_BT J_BT
  obtain ⟨hM_pos, hzM, huniq⟩ := Classical.choose_spec (bogdanovTakensCubic_unique_pos he)
  change 0 < M_BT at hM_pos
  change bogdanovTakensCubic e M_BT = 0 at hzM
  obtain ⟨hd_pos, hb_pos, _, _, _, _, _, heq, hdet, htr⟩ :=
    table1_twoParam_saddleNode_curve he hM_pos
  rw [← bogdanovTakensCubic_apply, hzM, zero_div] at htr
  have heq' : reducedField p_BT (m_BT, M_BT) = (0, 0) := by
    dsimp only [p_BT, b_BT, d_BT, m_BT]; exact heq
  have hdet' : J_BT.det = 0 := by dsimp only [J_BT, p_BT, b_BT, d_BT, m_BT]; exact hdet
  have htr' : J_BT.trace = 0 := by dsimp only [J_BT, p_BT, b_BT, d_BT, m_BT]; exact htr
  refine ⟨hM_pos, hd_pos, hb_pos, heq', hdet', htr', ?_⟩
  intro d M hd hM hW X W J hJdet hJtr
  obtain ⟨_, _, _, _, _, _, _, _, _, _, htr_eq, hdet_eq, _⟩ := table1_gen_jac hd he hM hW
  rw [hdet_eq, div_eq_zero_iff, or_iff_left (by positivity), mul_eq_zero,
    or_iff_right (by norm_num : (9 : ℝ) ≠ 0), sub_eq_zero] at hJdet
  have hd_eq : d = table1SaddleNodeD e M := by
    rw [table1SaddleNodeD_apply]; linarith
  obtain ⟨_, _, _, hm_eq, hb_eq, _, _, _, _, htr_sn⟩ := table1_twoParam_saddleNode_curve he hM
  have hJ_eq : J = reducedJacobian (table1Params (table1SaddleNodeB2 e M)
      (table1SaddleNodeD e M) e) (1 / (M * e)) M := by
    dsimp only [J, W, X]; rw [hd_eq, hm_eq, hb_eq]
  rw [hJ_eq, htr_sn, div_eq_zero_iff, or_iff_left (by positivity),
    ← bogdanovTakensCubic_apply] at hJtr
  have hM_eq : M = M_BT := huniq M hM hJtr
  exact ⟨hM_eq, by rw [hd_eq, hM_eq]⟩

/-- **Bogdanov–Takens (`BT`) parameter enclosures for `e = 1` and `e = 5`** (Section 3.2):
- At `e = 1` (two-parameter `(b, d)` diagram, `e = 1`): `M_BT ∈ (1.02, 1.03)`,
  `d_BT ∈ (0.55, 0.57)`, `b_BT ∈ (0.39, 0.41)`.
- At `e = 5` (two-parameter `(b, d)` diagram, `e = 5`): `M_BT ∈ (0.35, 0.36)`,
  `d_BT ∈ (1.03, 1.08)`, `b_BT ∈ (0.64, 0.69)`. -/
theorem table1_bogdanovTakens_e1_and_e5 :
    let he1 : (0 : ℝ) < 1 := by norm_num
    let he5 : (0 : ℝ) < 5 := by norm_num
    let M₁ := bogdanovTakensM he1; let d₁ := table1SaddleNodeD 1 M₁
    let b₁ := table1SaddleNodeB2 1 M₁
    let M₅ := bogdanovTakensM he5; let d₅ := table1SaddleNodeD 5 M₅
    let b₅ := table1SaddleNodeB2 5 M₅
    M₁ ∈ Ioo (102 / 100 : ℝ) (103 / 100 : ℝ) ∧
      d₁ ∈ Ioo (55 / 100 : ℝ) (57 / 100 : ℝ) ∧
      b₁ ∈ Ioo (39 / 100 : ℝ) (41 / 100 : ℝ) ∧
      M₅ ∈ Ioo (35 / 100 : ℝ) (36 / 100 : ℝ) ∧
      d₅ ∈ Ioo (103 / 100 : ℝ) (108 / 100 : ℝ) ∧
      b₅ ∈ Ioo (64 / 100 : ℝ) (69 / 100 : ℝ) := by
  intro he1 he5 M₁ d₁ b₁ M₅ d₅ b₅
  have hM1_spec := Classical.choose_spec (bogdanovTakensCubic_unique_pos he1)
  have hM5_spec := Classical.choose_spec (bogdanovTakensCubic_unique_pos he5)
  have hM1_0 : 0 < M₁ := hM1_spec.1
  have hz1 : bogdanovTakensCubic 1 M₁ = 0 := hM1_spec.2.1
  have hM5_0 : 0 < M₅ := hM5_spec.1
  have hz5 : bogdanovTakensCubic 5 M₅ = 0 := hM5_spec.2.1
  have hM1_lo : (102 / 100 : ℝ) < M₁ := by
    by_contra hle; push Not at hle
    have hfac : (M₁ - 102 / 100) *
        (132 * (M₁ ^ 2 + (102 / 100) * M₁ + (102 / 100) ^ 2) - 15) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith)
    rw [bogdanovTakensCubic_apply] at hz1; linarith
  have hM1_hi : M₁ < (103 / 100 : ℝ) := by
    by_contra hle; push Not at hle
    have hfac : 0 ≤ (M₁ - 103 / 100) *
        (132 * (M₁ ^ 2 + (103 / 100) * M₁ + (103 / 100) ^ 2) - 15) :=
      mul_nonneg (by linarith) (by nlinarith)
    rw [bogdanovTakensCubic_apply] at hz1; linarith
  have hM5_lo : (35 / 100 : ℝ) < M₅ := by
    by_contra hle; push Not at hle
    have hfac : (M₅ - 35 / 100) *
        (3300 * (M₅ ^ 2 + (35 / 100) * M₅ + (35 / 100) ^ 2) - 75) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith)
    rw [bogdanovTakensCubic_apply] at hz5; linarith
  have hM5_hi : M₅ < (36 / 100 : ℝ) := by
    by_contra hle; push Not at hle
    have hfac : 0 ≤ (M₅ - 36 / 100) *
        (3300 * (M₅ ^ 2 + (36 / 100) * M₅ + (36 / 100) ^ 2) - 75) :=
      mul_nonneg (by linarith) (by nlinarith)
    rw [bogdanovTakensCubic_apply] at hz5; linarith
  refine ⟨⟨hM1_lo, hM1_hi⟩, ?_, ?_, ⟨hM5_lo, hM5_hi⟩, ?_, ?_⟩
  · dsimp only [d₁]; rw [table1SaddleNodeD_apply]; constructor <;> nlinarith
  · dsimp only [b₁]; rw [table1SaddleNodeB2_apply]
    exact ⟨by rw [lt_div_iff₀ (by positivity)]; nlinarith,
      by rw [div_lt_iff₀ (by positivity)]; nlinarith⟩
  · dsimp only [d₅]; rw [table1SaddleNodeD_apply]; constructor <;> nlinarith
  · dsimp only [b₅]; rw [table1SaddleNodeB2_apply]
    exact ⟨by rw [lt_div_iff₀ (by positivity)]; nlinarith,
      by rw [div_lt_iff₀ (by positivity)]; nlinarith⟩

/-- Consistency between `TwoParamPlane.table1BTM` / `table1BTD` / `table1BTB` and
`bogdanovTakensM` at `e = 1`. -/
theorem table1BTM_eq_bogdanovTakensM :
    table1BTM = bogdanovTakensM (by norm_num : (0 : ℝ) < 1) ∧
      table1BTD = table1SaddleNodeD 1 (bogdanovTakensM (by norm_num : (0 : ℝ) < 1)) ∧
      table1BTB = table1SaddleNodeB2 1 (bogdanovTakensM (by norm_num : (0 : ℝ) < 1)) := by
  have he1 : (0 : ℝ) < 1 := by norm_num
  have hspec := Classical.choose_spec (bogdanovTakensCubic_unique_pos he1)
  have hM_pos : 0 < bogdanovTakensM he1 := hspec.1
  have hz : 132 * bogdanovTakensM he1 ^ 3 - 15 * bogdanovTakensM he1 - 125 = 0 := by
    have h0 : bogdanovTakensCubic 1 (bogdanovTakensM he1) = 0 := hspec.2.1
    rw [bogdanovTakensCubic_apply] at h0
    linarith
  have hM_eq : bogdanovTakensM he1 = table1BTM :=
    table1BTM_bounds.2.2.2.2 _ hM_pos hz
  refine ⟨hM_eq.symm, ?_, ?_⟩
  · rw [table1BTD_def, table1SaddleNodeD_apply, hM_eq]; ring
  · rw [table1BTB_def, table1SaddleNodeB2_apply, hM_eq]; ring

/-- **Subcritical Hopf (`HB`) orbitally unstable limit-cycle branch at `d = 3, e = 1`**:
at `table1HopfB` (inside `Ioi table1SaddleNodeB`), the subcritical Hopf bifurcation
(`0 < l₁`, `d(tr J)/db < 0`) emits a continuous family of non-constant `T s`-periodic
solutions `γ s` (`s ∈ Ioo 0 ε`) strictly on the Region II side `table1HopfB < b s` that shrink
uniformly to `upperEquil (table1Params table1HopfB 3 1)` as `s → 0⁺` and fail orbital
stability in both `admissibleDom (table1Params (b s) 3 1)` and `Set.univ`. -/
theorem table1_d3_subcritical_unstable_limit_cycle :
    ∃ (ε : ℝ) (b T : ℝ → ℝ) (γ : ℝ → ℝ → ℝ × ℝ),
      0 < ε ∧ ContinuousOn b (Ico 0 ε) ∧ b 0 = table1HopfB ∧
      (∀ s ∈ Ioo 0 ε, table1HopfB < b s) ∧
      ContinuousOn T (Ico 0 ε) ∧
      T 0 = 2 * Real.pi / Real.sqrt
        (reducedJacobian (table1Params table1HopfB 3 1)
          (upperEquil (table1Params table1HopfB 3 1)).1
          (upperEquil (table1Params table1HopfB 3 1)).2).det ∧
      ContinuousOn (Function.uncurry γ) (Ioo 0 ε ×ˢ univ) ∧
      (∀ s ∈ Ioo 0 ε,
        Bifurcation.IsNonconstantPeriodicSol (reducedField (table1Params (b s) 3 1))
          (admissibleDom (table1Params (b s) 3 1)) (T s) (γ s) ∧
        ¬ ODE.IsOrbitallyStableIn (reducedField (table1Params (b s) 3 1))
          (admissibleDom (table1Params (b s) 3 1))
          (admissibleDom (table1Params (b s) 3 1)) (γ s) ∧
        ¬ ODE.IsOrbitallyStableIn (reducedField (table1Params (b s) 3 1)) univ univ (γ s)) ∧
      (∀ δ > 0, ∀ᶠ s in 𝓝[>] 0, ∀ t : ℝ,
        ‖γ s t - upperEquil (table1Params table1HopfB 3 1)‖ < δ) := by
  let F : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun b q ↦ reducedField (table1Params b 3 1) q
  let U : Set (ℝ × ℝ) := admissibleDom (table1Params 1 3 1)
  let I : Set ℝ := Ioi table1SaddleNodeB
  let xEq : ℝ → ℝ × ℝ := fun b ↦ upperEquil (table1Params b 3 1)
  have hU_eq : ∀ b : ℝ, admissibleDom (table1Params b 3 1) = U := fun b ↦ by
    ext q
    simp [U, admissibleDom_def]
  have hI : IsOpen I := isOpen_Ioi
  have hμ₀ : table1HopfB ∈ I := table1_unique_hopfBifurcation.2.2.2.1
  have hU : IsOpen U := isOpen_admissibleDom (table1Params 1 3 1)
  have h3_gt : (3 / 22 : ℝ) < 3 := by norm_num
  have h3_bt : table1BTD < (3 : ℝ) := by linarith [table1BTM_bounds.2.1.2]
  have h_equil_mem : ∀ b ∈ I,
      let p := table1Params b 3 1
      p.IsPositive ∧ quadB p < 0 ∧ 0 < quadDisc p ∧
        0 < (xEq b).1 ∧ 0 < (xEq b).2 ∧ xEq b ∈ U ∧ F b (xEq b) = (0, 0) := by
    intro b hb
    have hb' : table1SaddleNodeBOfD 3 < b := by
      rw [table1SaddleNodeBOfD_three]; exact hb
    obtain ⟨_, hp, hB_neg, hdisc_pos, _, _, _, _, _, _, _, _, hm_pos, hM_pos, _, heq, _⟩ :=
      table1_2d_two_equil_of_gt_saddleNodeB h3_gt hb'
    have hdom : xEq b ∈ U := by
      rw [← hU_eq b]
      exact nonneg_quadrant_subset_admissibleDom hp ⟨hm_pos.le, hM_pos.le⟩
    exact ⟨hp, hB_neg, hdisc_pos, hm_pos, hM_pos, hdom, heq⟩
  have hx₀ : xEq table1HopfB ∈ U := (h_equil_mem _ hμ₀).2.2.2.2.2.1
  have hzero : ∀ᶠ b in 𝓝 table1HopfB, F b (xEq b) = 0 :=
    Eventually.mono (Ioi_mem_nhds hμ₀) fun b hb ↦ (h_equil_mem b hb).2.2.2.2.2.2
  have hF : ContDiffOn ℝ 4 (fun p : ℝ × (ℝ × ℝ) ↦ F p.1 p.2) (I ×ˢ U) := by
    let p₀ := table1Params 1 3 1
    have hp₀ : p₀.IsPositive := isPositive_table1Params one_pos (by norm_num) one_pos
    have hD_smooth : ContDiff ℝ ⊤
        (fun pq : ℝ × (ℝ × ℝ) ↦ reducedDenom p₀ pq.2.1 pq.2.2) := by
      rw [show (fun pq : ℝ × (ℝ × ℝ) ↦ reducedDenom p₀ pq.2.1 pq.2.2) =
        fun pq ↦ (p₀.f + pq.2.1) * (pq.2.2 * p₀.e + 1) + p₀.d * pq.2.1 from rfl]
      fun_prop
    let g : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun pq ↦
      ((p₀.a * p₀.d * pq.2.1 / ((1 + p₀.σ) * reducedDenom p₀ pq.2.1 pq.2.2) - p₀.ε - p₀.c) *
          pq.2.1,
        p₀.c * pq.2.1 - pq.1 * pq.2.2 * p₀.d * pq.2.1 / reducedDenom p₀ pq.2.1 pq.2.2)
    have hg : ContDiffOn ℝ ⊤ g (I ×ˢ U) := by
      have hm_cont : ContDiffOn ℝ ⊤ (fun pq : ℝ × (ℝ × ℝ) ↦ pq.2.1) (I ×ˢ U) :=
        (contDiff_fst.comp contDiff_snd).contDiffOn
      have hM_cont : ContDiffOn ℝ ⊤ (fun pq : ℝ × (ℝ × ℝ) ↦ pq.2.2) (I ×ˢ U) :=
        (contDiff_snd.comp contDiff_snd).contDiffOn
      refine ContDiffOn.prodMk ?_ ?_
      · have hnum1 : ContDiffOn ℝ ⊤ (fun pq : ℝ × (ℝ × ℝ) ↦ p₀.a * p₀.d * pq.2.1) (I ×ˢ U) :=
          contDiffOn_const.mul hm_cont
        have hden1 : ContDiffOn ℝ ⊤
            (fun pq : ℝ × (ℝ × ℝ) ↦ (1 + p₀.σ) * reducedDenom p₀ pq.2.1 pq.2.2) (I ×ˢ U) :=
          contDiffOn_const.mul hD_smooth.contDiffOn
        exact (((hnum1.div hden1 fun pq hpq ↦ mul_ne_zero hp₀.one_add_σ_pos.ne'
          hpq.2.2.2.ne').sub contDiffOn_const).sub contDiffOn_const).mul hm_cont
      · have hnum2 : ContDiffOn ℝ ⊤
            (fun pq : ℝ × (ℝ × ℝ) ↦ pq.1 * pq.2.2 * p₀.d * pq.2.1) (I ×ˢ U) :=
          ((contDiffOn_fst.mul hM_cont).mul contDiffOn_const).mul hm_cont
        exact (contDiffOn_const.mul hm_cont).sub
          (hnum2.div hD_smooth.contDiffOn fun pq hpq ↦ hpq.2.2.2.ne')
    refine (hg.of_le le_top).congr fun pq hpq ↦ ?_
    have hq : pq.2 ∈ admissibleDom (table1Params pq.1 3 1) := by
      rw [hU_eq]; exact hpq.2
    have h1 := reducedField1_eq_div_reducedDenom (p := table1Params pq.1 3 1) hq.1.ne' hq.2.1.ne'
    have h2 := reducedField2_eq_div_reducedDenom (p := table1Params pq.1 3 1) hq.1.ne' hq.2.1.ne'
    have hD_eq : reducedDenom (table1Params pq.1 3 1) pq.2.1 pq.2.2 =
        reducedDenom p₀ pq.2.1 pq.2.2 := by
      dsimp only [p₀]
      simp only [reducedDenom_apply, table1Params_f, table1Params_e, table1Params_d]
    rw [hD_eq] at h1 h2
    dsimp only [p₀] at h1 h2
    refine Prod.ext ?_ ?_
    · dsimp only [g, F, p₀]
      simpa only [reducedField_fst, table1Params_a, table1Params_d, table1Params_σ,
        table1Params_ε, table1Params_c] using h1
    · dsimp only [g, F, p₀]
      simpa only [reducedField_snd, table1Params_c, table1Params_b, table1Params_d] using h2
  have hxEq : ContinuousAt xEq table1HopfB := by
    have hA_cont : Continuous fun b : ℝ ↦ quadA (table1Params b 3 1) := by
      rw [show (fun b : ℝ ↦ quadA (table1Params b 3 1)) = fun b ↦
          b * 1 * (1 / 100 + 1 / 20) * (1 + 1) from funext fun b ↦ by
        rw [quadA_eq, table1Params_b, table1Params_e, table1Params_ε, table1Params_c,
          table1Params_σ]]
      fun_prop
    have hB_cont : Continuous fun b : ℝ ↦ quadB (table1Params b 3 1) := by
      rw [show (fun b : ℝ ↦ quadB (table1Params b 3 1)) = fun b ↦
          1 * (1 / 20) * 1 * 1 - 1 * b * 3 + b * (3 + 1) * (1 / 100 + 1 / 20) * (1 + 1) from
        funext fun b ↦ by
          rw [quadB_eq, table1Params_a, table1Params_b, table1Params_c, table1Params_d,
            table1Params_e, table1Params_f, table1Params_ε, table1Params_σ]]
      fun_prop
    have hdisc_cont : Continuous fun b : ℝ ↦ quadDisc (table1Params b 3 1) := by
      rw [show (fun b : ℝ ↦ quadDisc (table1Params b 3 1)) = fun b ↦
          quadB (table1Params b 3 1) ^ 2 - 4 * quadA (table1Params b 3 1) * (1 * (1 / 20) * 1) from
        funext fun b ↦ by
          rw [quadDisc_def, quadC_apply, table1Params_a, table1Params_c, table1Params_f]]
      exact (hB_cont.pow 2).sub ((continuous_const.mul hA_cont).mul continuous_const)
    have hA_ne : quadA (table1Params table1HopfB 3 1) ≠ 0 := by
      have hb0 := (h_equil_mem _ hμ₀).1.b_pos
      rw [table1Params_b] at hb0
      rw [quadA_eq, table1Params_b, table1Params_e, table1Params_ε, table1Params_c, table1Params_σ]
      positivity
    have hM_cont : ContinuousAt (fun b : ℝ ↦ upperEquilM (table1Params b 3 1)) table1HopfB := by
      rw [show (fun b : ℝ ↦ upperEquilM (table1Params b 3 1)) = fun b ↦
          (-quadB (table1Params b 3 1) + Real.sqrt (quadDisc (table1Params b 3 1))) /
            (2 * quadA (table1Params b 3 1)) from funext fun b ↦ upperEquilM_def _]
      exact (hB_cont.continuousAt.neg.add
        hdisc_cont.sqrt.continuousAt).div
        (continuousAt_const.mul hA_cont.continuousAt) (mul_ne_zero two_ne_zero hA_ne)
    have hm_den_ne : (1 / 20 : ℝ) * (upperEquilM (table1Params table1HopfB 3 1) * 1 + 3 + 1) ≠
        0 := by
      have hM_pos : 0 < upperEquilM (table1Params table1HopfB 3 1) := (h_equil_mem _ hμ₀).2.2.2.2.1
      positivity
    have hm_cont : ContinuousAt
        (fun b : ℝ ↦ interiorMonocyte (table1Params b 3 1) (upperEquilM (table1Params b 3 1)))
        table1HopfB := by
      rw [show (fun b : ℝ ↦ interiorMonocyte (table1Params b 3 1)
            (upperEquilM (table1Params b 3 1))) = fun b ↦
          (-upperEquilM (table1Params b 3 1) * (1 / 20) * 1 * 1 +
              upperEquilM (table1Params b 3 1) * b * 3 - (1 / 20) * 1) /
            ((1 / 20) * (upperEquilM (table1Params b 3 1) * 1 + 3 + 1)) from funext fun b ↦ by
        rw [interiorMonocyte_def, table1Params_b, table1Params_c, table1Params_d, table1Params_e,
          table1Params_f]]
      have hnum : ContinuousAt (fun b : ℝ ↦
          -upperEquilM (table1Params b 3 1) * (1 / 20) * 1 * 1 +
            upperEquilM (table1Params b 3 1) * b * 3 - (1 / 20) * 1) table1HopfB :=
        ((((hM_cont.neg.mul continuousAt_const).mul continuousAt_const).mul continuousAt_const).add
          ((hM_cont.mul continuousAt_id).mul continuousAt_const)).sub continuousAt_const
      have hden : ContinuousAt (fun b : ℝ ↦
          (1 / 20 : ℝ) * (upperEquilM (table1Params b 3 1) * 1 + 3 + 1)) table1HopfB :=
        continuousAt_const.mul (((hM_cont.mul continuousAt_const).add continuousAt_const).add
          continuousAt_const)
      exact hnum.div hden hm_den_ne
    exact hm_cont.prodMk hM_cont
  have h_jac_eq : ∀ b ∈ I, PaperLib.Dynamics.planarDerivMatrix (F b) (xEq b) =
      reducedJacobian (table1Params b 3 1) (xEq b).1 (xEq b).2 := by
    intro b hb
    have hdom : xEq b ∈ admissibleDom (table1Params b 3 1) := by
      rw [hU_eq]; exact (h_equil_mem b hb).2.2.2.2.2.1
    have hf' := (hasFDerivAt_reducedField (h_equil_mem b hb).1.one_add_σ_pos.ne' hdom).fderiv
    rw [PaperLib.Dynamics.planarDerivMatrix_def, hf']
    ext i j; fin_cases i <;> fin_cases j <;> simp
  obtain ⟨_, htr_J, hdet_J, _, _, _⟩ := table1Hopf_properties
  have hdet : 0 < (PaperLib.Dynamics.planarDerivMatrix (F table1HopfB) (xEq table1HopfB)).det := by
    rwa [h_jac_eq table1HopfB hμ₀]
  have htr : (PaperLib.Dynamics.planarDerivMatrix (F table1HopfB) (xEq table1HopfB)).trace = 0 := by
    rwa [h_jac_eq table1HopfB hμ₀]
  have htrans : deriv (fun b ↦ (PaperLib.Dynamics.planarDerivMatrix (F b) (xEq b)).trace)
      table1HopfB < 0 := by
    have h_ev :
        (fun b ↦ (PaperLib.Dynamics.planarDerivMatrix (F b) (xEq b)).trace) =ᶠ[𝓝 table1HopfB]
        fun b ↦ (reducedJacobian (table1Params b 3 1) (xEq b).1 (xEq b).2).trace :=
      Eventually.mono (Ioi_mem_nhds hμ₀) fun b hb ↦ congrArg Matrix.trace (h_jac_eq b hb)
    have h_locus := (table1_2d_hopf_locus h3_bt).2.2.2.2.2.2.2
    rw [table1HopfBOfD_three] at h_locus
    rwa [h_ev.deriv_eq]
  have h01_ne : reducedJacobian (table1Params table1HopfB 3 1)
      (xEq table1HopfB).1 (xEq table1HopfB).2 0 1 ≠ 0 := by
    set J := reducedJacobian (table1Params table1HopfB 3 1) (xEq table1HopfB).1 (xEq table1HopfB).2
    have htr' := htr_J
    have hdet' := hdet_J
    rw [Matrix.trace_fin_two] at htr'
    rw [Matrix.det_fin_two] at hdet'
    have h11 : J 1 1 = -J 0 0 := by linarith
    rw [h11] at hdet'
    have hprod : J 0 1 * J 1 0 < 0 := by nlinarith [sq_nonneg (J 0 0)]
    exact left_ne_zero_of_mul hprod.ne
  have hV_c3 : ContDiffAt ℝ 3 (F table1HopfB) (xEq table1HopfB) :=
    ((contDiffOn_reducedField (h_equil_mem _ hμ₀).1.one_add_σ_pos.ne').contDiffAt
      ((isOpen_admissibleDom _).mem_nhds (hU_eq _ ▸ hx₀))).of_le le_top
  have hlyap : 0 < Bifurcation.hopfFirstLyapunov (F table1HopfB) (xEq table1HopfB) := by
    rw [hopfFirstLyapunov_eq_mul_planarHopfCubicCoeff (h_equil_mem _ hμ₀).2.2.2.2.2.2 hV_c3
      (h_jac_eq table1HopfB hμ₀).symm hdet_J htr_J h01_ne]
    exact mul_pos (sq_pos_iff.mpr h01_ne) table1Hopf_subcritical_bounds.2.2.1
  obtain ⟨ε, b, T, γ, hε, hb_cont, hb0, hb_gt, hT_cont, hT0, hγ_cont, hγ_props, hγ_lim⟩ :=
    exists_subcriticalHopf_unstable_periodic_branch
      hI hμ₀ hU hx₀ hF hxEq hzero hdet htr htrans hlyap
  refine ⟨ε, b, T, γ, hε, hb_cont, hb0, hb_gt, hT_cont, ?_, hγ_cont, fun s hs ↦ ?_, hγ_lim⟩
  · simpa only [h_jac_eq table1HopfB hμ₀] using hT0
  · obtain ⟨hper, hunstU, hunstUniv⟩ := hγ_props s hs
    rw [← hU_eq (b s)] at hper hunstU
    exact ⟨hper, hunstU, hunstUniv⟩

/-- **Table 2 two-parameter `(b, d)`-plane three-region dynamical
classification (`e = 1`)**:
- **Region III** (`0 < b`, `0 < d`, `d ≤ 3 / 22 ∨ b < table1SaddleNodeBOfD d`): no positive
  interior equilibria, every boundary equilibrium `(0, M₁)` (`M₁ ≥ 0`) is Lyapunov stable, and
  no non-constant periodic orbit remains in `{q | 0 ≤ q.1 ∧ 0 ≤ q.2}`.
- **Region I** (`table1BTD < d`, `b ∈ Ioo (table1SaddleNodeBOfD d) (table1HopfBOfD d)`): two
  positive interior equilibria (`upperEquil` with `tr J > 0, det J > 0`, and `lowerEquil` with
  `det J < 0`), both failing Lyapunov stability alongside the Lyapunov-stable boundary branch.
- **Region II** (`(3 / 22 < d ∧ d ≤ table1BTD ∧ table1SaddleNodeBOfD d < b)` or
  `(table1BTD < d ∧ table1HopfBOfD d < b)`): two stable equilibria (`upperEquil` locally
  asymptotically stable and every `(0, M₁)` (`M₁ ≥ 0`) Lyapunov stable) plus the unstable lower
  saddle `lowerEquil`.
- **Subcritical Hopf unstable limit cycle emerging into Region II (`d = 3, e = 1`)**: at
  `b = table1HopfB`, a continuous family of non-constant orbitally unstable `T s`-periodic
  solutions `γ s` (`s ∈ Ioo 0 ε`) emerges strictly on the Region II side `table1HopfB < b s`
  and shrinks uniformly to `upperEquil (table1Params table1HopfB 3 1)` as `s → 0⁺`. -/
theorem table1_twoParam_region_classification :
    (∀ b d : ℝ, 0 < b → 0 < d → (d ≤ 3 / 22 ∨ b < table1SaddleNodeBOfD d) →
      (∀ m M : ℝ, 0 < m → 0 < M → reducedField (table1Params b d 1) (m, M) ≠ (0, 0)) ∧
      (∀ M₁ ≥ 0, ODE.IsLyapunovStable (reducedField (table1Params b d 1)) (0, M₁)) ∧
      ¬ ∃ (T : ℝ) (γ : ℝ → ℝ × ℝ), Bifurcation.IsNonconstantPeriodicSol
        (reducedField (table1Params b d 1)) {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} T γ) ∧
    (∀ b d : ℝ, table1BTD < d → b ∈ Ioo (table1SaddleNodeBOfD d) (table1HopfBOfD d) →
      ¬ ODE.IsLyapunovStable (reducedField (table1Params b d 1))
        (upperEquil (table1Params b d 1)) ∧
      ¬ ODE.IsLyapunovStable (reducedField (table1Params b d 1))
        (lowerEquil (table1Params b d 1)) ∧
      ∀ M₁ ≥ 0, ODE.IsLyapunovStable (reducedField (table1Params b d 1)) (0, M₁)) ∧
    (∀ b d : ℝ,
      ((3 / 22 < d ∧ d ≤ table1BTD ∧ table1SaddleNodeBOfD d < b) ∨
        (table1BTD < d ∧ table1HopfBOfD d < b)) →
      ODE.IsLocallyAsymptoticallyStable (reducedField (table1Params b d 1))
        (upperEquil (table1Params b d 1)) ∧
      ¬ ODE.IsLyapunovStable (reducedField (table1Params b d 1))
        (lowerEquil (table1Params b d 1)) ∧
      ∀ M₁ ≥ 0, ODE.IsLyapunovStable (reducedField (table1Params b d 1)) (0, M₁)) ∧
    (∃ (ε : ℝ) (b T : ℝ → ℝ) (γ : ℝ → ℝ → ℝ × ℝ),
      0 < ε ∧ ContinuousOn b (Ico 0 ε) ∧ b 0 = table1HopfB ∧
      (∀ s ∈ Ioo 0 ε, table1HopfB < b s) ∧
      ContinuousOn T (Ico 0 ε) ∧
      T 0 = 2 * Real.pi / Real.sqrt
        (reducedJacobian (table1Params table1HopfB 3 1)
          (upperEquil (table1Params table1HopfB 3 1)).1
          (upperEquil (table1Params table1HopfB 3 1)).2).det ∧
      ContinuousOn (Function.uncurry γ) (Ioo 0 ε ×ˢ univ) ∧
      (∀ s ∈ Ioo 0 ε,
        Bifurcation.IsNonconstantPeriodicSol (reducedField (table1Params (b s) 3 1))
          (admissibleDom (table1Params (b s) 3 1)) (T s) (γ s) ∧
        ¬ ODE.IsOrbitallyStableIn (reducedField (table1Params (b s) 3 1))
          (admissibleDom (table1Params (b s) 3 1))
          (admissibleDom (table1Params (b s) 3 1)) (γ s) ∧
        ¬ ODE.IsOrbitallyStableIn (reducedField (table1Params (b s) 3 1)) univ univ (γ s)) ∧
      (∀ δ > 0, ∀ᶠ s in 𝓝[>] 0, ∀ t : ℝ,
        ‖γ s t - upperEquil (table1Params table1HopfB 3 1)‖ < δ)) := by
  refine ⟨fun b d hb hd hIII ↦ table1_regionIII_2d hb hd hIII,
    fun b d hd hb ↦ table1_2d_regionI hd hb,
    fun b d hII ↦ ?_,
    table1_d3_subcritical_unstable_limit_cycle⟩
  rcases hII with ⟨hd_gt, hd_le, hb⟩ | ⟨hd_bt, hb⟩
  · exact table1_postLP_le_BT_regionII hd_gt hd_le hb
  · exact table1_2d_regionII hd_bt hb

private lemma exists_hopfD_supercritical_M3_e5 :
    ∃ d ∈ Ioo (275 / 100 : ℝ) (276 / 100 : ℝ),
      let b := 5 * 16 / (4 * 3 * (22 * d - 48))
      let m := 3 * 16 / (22 * d - 48)
      let p := table1Params b d 5
      let J := reducedJacobian p m 3
      0 < 22 * d - 48 ∧ 0 < b ∧ p.IsPositive ∧
        reducedField p (m, 3) = (0, 0) ∧
        J.trace = 0 ∧ 0 < J.det ∧
        matcontHopfAlpha (reducedField p) (m, 3) J < 0 := by
  let q : ℝ → ℝ := fun d ↦ 2904 * d ^ 2 - 13022 * d + 13824
  have hcont : Continuous q := by
    rw [show q = fun d : ℝ ↦ 2904 * d ^ 2 - 13022 * d + 13824 from rfl]; fun_prop
  obtain ⟨d, hd_mem, hzq⟩ := intermediate_value_Icc
    (by norm_num : (275 / 100 : ℝ) ≤ 276 / 100) hcont.continuousOn
    (by dsimp only [q]; norm_num : (0 : ℝ) ∈ Icc (q (275 / 100)) (q (276 / 100)))
  have hd_lo : (275 / 100 : ℝ) < d := lt_of_le_of_ne hd_mem.1 fun h ↦ by
    rw [← h] at hzq; dsimp only [q] at hzq; norm_num at hzq
  have hd_hi : d < (276 / 100 : ℝ) := lt_of_le_of_ne hd_mem.2 fun h ↦ by
    rw [h] at hzq; dsimp only [q] at hzq; norm_num at hzq
  have hd_pos : 0 < d := by linarith
  have hW : 0 < 22 * d - 3 * ((3 : ℝ) * 5 + 1) := by linarith
  have hW48 : 0 < 22 * d - 48 := by linarith
  obtain ⟨_, hb_pos, hp, _, hdom, heq, h00, h01, _, _, htr_eq, hdet_eq, hnorm⟩ :=
    table1_gen_jac hd_pos (by norm_num : (0 : ℝ) < 5) (by norm_num : (0 : ℝ) < 3) hW
  have h16 : (3 : ℝ) * 5 + 1 = 16 := by norm_num
  have hW48_eq : 22 * d - 3 * 16 = 22 * d - 48 := by ring
  rw [h16, hW48_eq] at hb_pos hp hdom heq h00 h01 htr_eq hdet_eq hnorm
  have htr0 : (reducedJacobian (table1Params (5 * 16 / (4 * 3 * (22 * d - 48))) d 5)
      (3 * 16 / (22 * d - 48)) 3).trace = 0 := by
    rw [htr_eq, div_eq_zero_iff, or_iff_left (by positivity)]
    dsimp only [q] at hzq; linear_combination 3 * hzq
  have hdet_pos : 0 < (reducedJacobian (table1Params (5 * 16 / (4 * 3 * (22 * d - 48))) d 5)
      (3 * 16 / (22 * d - 48)) 3).det := by
    rw [hdet_eq]; exact div_pos (by linarith) (by positivity)
  have h01_ne : reducedJacobian (table1Params (5 * 16 / (4 * 3 * (22 * d - 48))) d 5)
      (3 * 16 / (22 * d - 48)) 3 0 1 ≠ 0 := by
    rw [h01]; exact div_ne_zero (by norm_num) (by positivity)
  have hnorm_pos : 0 < 1 -
      reducedJacobian (table1Params (5 * 16 / (4 * 3 * (22 * d - 48))) d 5)
        (3 * 16 / (22 * d - 48)) 3 1 0 /
      reducedJacobian (table1Params (5 * 16 / (4 * 3 * (22 * d - 48))) d 5)
        (3 * 16 / (22 * d - 48)) 3 0 1 := by
    rw [hnorm]; positivity
  have hg := atheroHopfCubicFromDet_table1_gen hd_pos (by norm_num : (0 : ℝ) < 5)
    (by norm_num : (0 : ℝ) < 3) hW (by rw [h16, hW48_eq]; exact htr0)
  dsimp only at hg
  rw [h16, hW48_eq] at hg
  have hc_neg : atheroHopfCubicFromDet (table1Params (5 * 16 / (4 * 3 * (22 * d - 48))) d 5)
      (3 * 16 / (22 * d - 48)) 3
      (reducedJacobian (table1Params (5 * 16 / (4 * 3 * (22 * d - 48))) d 5)
        (3 * 16 / (22 * d - 48)) 3 0 0)
      (reducedJacobian (table1Params (5 * 16 / (4 * 3 * (22 * d - 48))) d 5)
        (3 * 16 / (22 * d - 48)) 3 0 1)
      (reducedJacobian (table1Params (5 * 16 / (4 * 3 * (22 * d - 48))) d 5)
        (3 * 16 / (22 * d - 48)) 3).det < 0 := by
    rw [hg, hdet_eq]
    have hden_pos : 0 < -174240000000 * d ^ 4 * (11 * d - 384) := by
      have : 11 * d - 384 < 0 := by linarith
      nlinarith [sq_pos_of_pos hd_pos, sq_pos_of_pos (sq_pos_of_pos hd_pos)]
    have hrem_neg : 1569441873890625 * d / 14641 - 4536278964000000 / 14641 < 0 := by linarith
    have hdiv_eq :
        (2 * (9 * (3 * 16 ^ 2 - 22 * d) / (25000 * d * 3 * (22 * d - 48))) *
          (50 * (22 * d - 48) ^ 2 * (3 * 16 - 11 * d) / (297 * d * 16 ^ 2)) +
          2 * -((22 * d - 48) / (3 * 16) *
            (-1 / (20 * 3) + (22 * d - 48) * (2 * 3 * (22 * d - 48) + 5 * 16) /
              (2500 * d * 3 * 16) + 3 * ((22 * d - 48) ^ 2 + 55 * d * 5) / (27500 * d ^ 2)) +
            50 * (22 * d - 48) / (9 * 16) *
              (9 * (22 * d - 48) * ((22 * d - 48) ^ 2 + 55 * d * 5) / (34375000 * d ^ 3)) +
            25 * (22 * d - 48) ^ 2 / (99 * d * 16) *
              (-9 * (2 * 3 * (22 * d - 48) + 5 * 16) / (125000 * d * 3))) +
          -(22 * d - 48) / (22 * d) * (2 * (-3 * (22 * d - 48) ^ 2 / (27500 * d ^ 2)) +
            2 * (9 * (3 * 16 ^ 2 - 22 * d) / (25000 * d * 3 * (22 * d - 48))) *
              (50 * (22 * d - 48) / (9 * 16))) -
          (-1 / (20 * 3) + (22 * d - 48) * (2 * 3 * (22 * d - 48) + 5 * 16) /
            (2500 * d * 3 * 16) + 3 * ((22 * d - 48) ^ 2 + 55 * d * 5) / (27500 * d ^ 2)) *
            (2 * (9 * (22 * d - 48) * ((22 * d - 48) ^ 2 + 55 * d * 5) / (34375000 * d ^ 3)) /
              (9 * (3 * 16 ^ 2 - 22 * d) / (25000 * d * 3 * (22 * d - 48)))) -
          2 * (-3 * (22 * d - 48) ^ 2 / (27500 * d ^ 2)) *
            (2 * (9 * (22 * d - 48) * ((22 * d - 48) ^ 2 + 55 * d * 5) / (34375000 * d ^ 3))) /
            (9 * (3 * 16 ^ 2 - 22 * d) / (25000 * d * 3 * (22 * d - 48)))) / 16 =
        (q d * (-(90935251 / 2) * d ^ 5 + 445698660 * d ^ 4 - 2015434080 * d ^ 3 +
          4768555320 * d ^ 2 - (667398348090 / 121) * d + 67806818478159 / 29282) +
          (1569441873890625 * d / 14641 - 4536278964000000 / 14641)) /
          (-174240000000 * d ^ 4 * (11 * d - 384)) := by
      have h384 : 3 * 16 ^ 2 - 22 * d ≠ 0 := by linarith
      dsimp only [q]
      rw [eq_div_iff hden_pos.ne']
      field_simp [hd_pos.ne', hW48.ne', h384]
      ring
    rw [hdiv_eq, hzq, zero_mul, zero_add]
    exact div_neg_of_neg_of_pos hrem_neg hden_pos
  have halpha_neg : matcontHopfAlpha (reducedField (table1Params
      (5 * 16 / (4 * 3 * (22 * d - 48))) d 5)) (3 * 16 / (22 * d - 48), 3)
      (reducedJacobian (table1Params (5 * 16 / (4 * 3 * (22 * d - 48))) d 5)
        (3 * 16 / (22 * d - 48)) 3) < 0 := by
    rw [matcontHopfAlpha_reducedField_eq_fromDet hdom (by rw [table1Params_σ]; norm_num)
      h01_ne hdet_pos]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hc_neg) hnorm_pos
  exact ⟨d, ⟨hd_lo, hd_hi⟩, hW48, hb_pos, hp, heq, htr0, hdet_pos, halpha_neg⟩

private lemma exists_hopfD_subcritical_M4_e5 :
    ∃ d ∈ Ioo (348 / 100 : ℝ) (349 / 100 : ℝ),
      let b := 5 * 21 / (4 * 4 * (22 * d - 63))
      let m := 3 * 21 / (22 * d - 63)
      let p := table1Params b d 5
      let J := reducedJacobian p m 4
      0 < 22 * d - 63 ∧ 0 < b ∧ p.IsPositive ∧
        reducedField p (m, 4) = (0, 0) ∧
        J.trace = 0 ∧ 0 < J.det ∧
        0 < matcontHopfAlpha (reducedField p) (m, 4) J := by
  let q : ℝ → ℝ := fun d ↦ 3872 * d ^ 2 - 22601 * d + 31752
  have hcont : Continuous q := by
    rw [show q = fun d : ℝ ↦ 3872 * d ^ 2 - 22601 * d + 31752 from rfl]; fun_prop
  obtain ⟨d, hd_mem, hzq⟩ := intermediate_value_Icc
    (by norm_num : (348 / 100 : ℝ) ≤ 349 / 100) hcont.continuousOn
    (by dsimp only [q]; norm_num : (0 : ℝ) ∈ Icc (q (348 / 100)) (q (349 / 100)))
  have hd_lo : (348 / 100 : ℝ) < d := lt_of_le_of_ne hd_mem.1 fun h ↦ by
    rw [← h] at hzq; dsimp only [q] at hzq; norm_num at hzq
  have hd_hi : d < (349 / 100 : ℝ) := lt_of_le_of_ne hd_mem.2 fun h ↦ by
    rw [h] at hzq; dsimp only [q] at hzq; norm_num at hzq
  have hd_pos : 0 < d := by linarith
  have hW : 0 < 22 * d - 3 * ((4 : ℝ) * 5 + 1) := by linarith
  have hW63 : 0 < 22 * d - 63 := by linarith
  obtain ⟨_, hb_pos, hp, _, hdom, heq, h00, h01, _, _, htr_eq, hdet_eq, hnorm⟩ :=
    table1_gen_jac hd_pos (by norm_num : (0 : ℝ) < 5) (by norm_num : (0 : ℝ) < 4) hW
  have h21 : (4 : ℝ) * 5 + 1 = 21 := by norm_num
  have hW63_eq : 22 * d - 3 * 21 = 22 * d - 63 := by ring
  rw [h21, hW63_eq] at hb_pos hp hdom heq h00 h01 htr_eq hdet_eq hnorm
  have htr0 : (reducedJacobian (table1Params (5 * 21 / (4 * 4 * (22 * d - 63))) d 5)
      (3 * 21 / (22 * d - 63)) 4).trace = 0 := by
    rw [htr_eq, div_eq_zero_iff, or_iff_left (by positivity)]
    dsimp only [q] at hzq; linear_combination 3 * hzq
  have hdet_pos : 0 < (reducedJacobian (table1Params (5 * 21 / (4 * 4 * (22 * d - 63))) d 5)
      (3 * 21 / (22 * d - 63)) 4).det := by
    rw [hdet_eq]; exact div_pos (by linarith) (by positivity)
  have h01_ne : reducedJacobian (table1Params (5 * 21 / (4 * 4 * (22 * d - 63))) d 5)
      (3 * 21 / (22 * d - 63)) 4 0 1 ≠ 0 := by
    rw [h01]; exact div_ne_zero (by norm_num) (by positivity)
  have hnorm_pos : 0 < 1 -
      reducedJacobian (table1Params (5 * 21 / (4 * 4 * (22 * d - 63))) d 5)
        (3 * 21 / (22 * d - 63)) 4 1 0 /
      reducedJacobian (table1Params (5 * 21 / (4 * 4 * (22 * d - 63))) d 5)
        (3 * 21 / (22 * d - 63)) 4 0 1 := by
    rw [hnorm]; positivity
  have hg := atheroHopfCubicFromDet_table1_gen hd_pos (by norm_num : (0 : ℝ) < 5)
    (by norm_num : (0 : ℝ) < 4) hW (by rw [h21, hW63_eq]; exact htr0)
  dsimp only at hg
  rw [h21, hW63_eq] at hg
  have hc_pos : 0 < atheroHopfCubicFromDet (table1Params (5 * 21 / (4 * 4 * (22 * d - 63))) d 5)
      (3 * 21 / (22 * d - 63)) 4
      (reducedJacobian (table1Params (5 * 21 / (4 * 4 * (22 * d - 63))) d 5)
        (3 * 21 / (22 * d - 63)) 4 0 0)
      (reducedJacobian (table1Params (5 * 21 / (4 * 4 * (22 * d - 63))) d 5)
        (3 * 21 / (22 * d - 63)) 4 0 1)
      (reducedJacobian (table1Params (5 * 21 / (4 * 4 * (22 * d - 63))) d 5)
        (3 * 21 / (22 * d - 63)) 4).det := by
    rw [hg, hdet_eq]
    have hden_pos : 0 < -3201660000000 * d ^ 4 * (22 * d - 1323) := by
      have : 22 * d - 1323 < 0 := by linarith
      nlinarith [sq_pos_of_pos hd_pos, sq_pos_of_pos (sq_pos_of_pos hd_pos)]
    have hrem_pos : 0 < 833752718073368296875 * d / 59969536 -
        355895178486691921875 / 7496192 := by linarith
    have hdiv_eq :
        (2 * (9 * (3 * 21 ^ 2 - 22 * d) / (25000 * d * 4 * (22 * d - 63))) *
          (50 * (22 * d - 63) ^ 2 * (3 * 21 - 11 * d) / (297 * d * 21 ^ 2)) +
          2 * -((22 * d - 63) / (3 * 21) *
            (-1 / (20 * 4) + (22 * d - 63) * (2 * 4 * (22 * d - 63) + 5 * 21) /
              (2500 * d * 4 * 21) + 3 * ((22 * d - 63) ^ 2 + 55 * d * 5) / (27500 * d ^ 2)) +
            50 * (22 * d - 63) / (9 * 21) *
              (9 * (22 * d - 63) * ((22 * d - 63) ^ 2 + 55 * d * 5) / (34375000 * d ^ 3)) +
            25 * (22 * d - 63) ^ 2 / (99 * d * 21) *
              (-9 * (2 * 4 * (22 * d - 63) + 5 * 21) / (125000 * d * 4))) +
          -(22 * d - 63) / (22 * d) * (2 * (-3 * (22 * d - 63) ^ 2 / (27500 * d ^ 2)) +
            2 * (9 * (3 * 21 ^ 2 - 22 * d) / (25000 * d * 4 * (22 * d - 63))) *
              (50 * (22 * d - 63) / (9 * 21))) -
          (-1 / (20 * 4) + (22 * d - 63) * (2 * 4 * (22 * d - 63) + 5 * 21) /
            (2500 * d * 4 * 21) + 3 * ((22 * d - 63) ^ 2 + 55 * d * 5) / (27500 * d ^ 2)) *
            (2 * (9 * (22 * d - 63) * ((22 * d - 63) ^ 2 + 55 * d * 5) / (34375000 * d ^ 3)) /
              (9 * (3 * 21 ^ 2 - 22 * d) / (25000 * d * 4 * (22 * d - 63)))) -
          2 * (-3 * (22 * d - 63) ^ 2 / (27500 * d ^ 2)) *
            (2 * (9 * (22 * d - 63) * ((22 * d - 63) ^ 2 + 55 * d * 5) / (34375000 * d ^ 3))) /
            (9 * (3 * 21 ^ 2 - 22 * d) / (25000 * d * 4 * (22 * d - 63)))) / 16 =
        (q d * (-1284074264 * d ^ 5 + 16934951880 * d ^ 4 - 99464370390 * d ^ 3 +
          (1211932701315 / 4) * d ^ 2 - (7021854797730885 / 15488) * d +
          15087690393532741971 / 59969536) +
          (833752718073368296875 * d / 59969536 - 355895178486691921875 / 7496192)) /
          (-3201660000000 * d ^ 4 * (22 * d - 1323)) := by
      have h1323 : 3 * 21 ^ 2 - 22 * d ≠ 0 := by linarith
      dsimp only [q]
      rw [eq_div_iff hden_pos.ne']
      field_simp [hd_pos.ne', hW63.ne', h1323]
      ring
    rw [hdiv_eq, hzq, zero_mul, zero_add]
    exact div_pos hrem_pos hden_pos
  have halpha_pos : 0 < matcontHopfAlpha (reducedField (table1Params
      (5 * 21 / (4 * 4 * (22 * d - 63))) d 5)) (3 * 21 / (22 * d - 63), 4)
      (reducedJacobian (table1Params (5 * 21 / (4 * 4 * (22 * d - 63))) d 5)
        (3 * 21 / (22 * d - 63)) 4) := by
    rw [matcontHopfAlpha_reducedField_eq_fromDet hdom (by rw [table1Params_σ]; norm_num)
      h01_ne hdet_pos]
    exact div_pos (mul_pos (by norm_num) hc_pos) hnorm_pos
  exact ⟨d, ⟨hd_lo, hd_hi⟩, hW63, hb_pos, hp, heq, htr0, hdet_pos, halpha_pos⟩

/-- **Generalized Hopf (`GH`) criticality reversal along the `e = 5` Hopf branch (Section 3.2)**:
- At `M = 3`, there is a Hopf bifurcation parameter `(b₁, d₁)` with `d₁ ∈ (275/100, 276/100)` and
  `b₁ ∈ (52/100, 54/100)` (`tr J = 0`, `det J > 0`) at which the first Lyapunov coefficient is
  strictly negative (`matcontHopfAlpha < 0`, supercritical Hopf).
- At `M = 4`, there is a Hopf bifurcation parameter `(b₂, d₂)` with `d₂ ∈ (348/100, 349/100)` and
  `b₂ ∈ (47/100, 49/100)` (`tr J = 0`, `det J > 0`) at which the first Lyapunov coefficient is
  strictly positive (`matcontHopfAlpha > 0`, subcritical Hopf).
Note that `Athero.tex:640` writes `(d, b) = (0.5004, 3.146)` with transposed coordinates and
describes the criticality change as subcritical-to-supercritical with increasing `d`, whereas the
exact first Lyapunov coefficient transitions from supercritical (`α < 0` at `d₁ ∈ (2.75, 2.76)`) to
subcritical (`α > 0` at `d₂ ∈ (3.48, 3.49)`) as `d` increases. -/
theorem table1_e5_hopf_criticality_sign_change :
    (∃ b₁ d₁ m₁ : ℝ, b₁ ∈ Ioo (52 / 100 : ℝ) (54 / 100 : ℝ) ∧
      d₁ ∈ Ioo (275 / 100 : ℝ) (276 / 100 : ℝ) ∧ 0 < m₁ ∧
      (m₁, (3 : ℝ)) ∈ admissibleDom (table1Params b₁ d₁ 5) ∧
      reducedField (table1Params b₁ d₁ 5) (m₁, 3) = (0, 0) ∧
      (reducedJacobian (table1Params b₁ d₁ 5) m₁ 3).trace = 0 ∧
      0 < (reducedJacobian (table1Params b₁ d₁ 5) m₁ 3).det ∧
      matcontHopfAlpha (reducedField (table1Params b₁ d₁ 5)) (m₁, 3)
        (reducedJacobian (table1Params b₁ d₁ 5) m₁ 3) < 0) ∧
    (∃ b₂ d₂ m₂ : ℝ, b₂ ∈ Ioo (47 / 100 : ℝ) (49 / 100 : ℝ) ∧
      d₂ ∈ Ioo (348 / 100 : ℝ) (349 / 100 : ℝ) ∧ 0 < m₂ ∧
      (m₂, (4 : ℝ)) ∈ admissibleDom (table1Params b₂ d₂ 5) ∧
      reducedField (table1Params b₂ d₂ 5) (m₂, 4) = (0, 0) ∧
      (reducedJacobian (table1Params b₂ d₂ 5) m₂ 4).trace = 0 ∧
      0 < (reducedJacobian (table1Params b₂ d₂ 5) m₂ 4).det ∧
      0 < matcontHopfAlpha (reducedField (table1Params b₂ d₂ 5)) (m₂, 4)
        (reducedJacobian (table1Params b₂ d₂ 5) m₂ 4)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨d₁, hd₁, hW₁, hb₁, hp₁, heq₁, htr₁, hdet₁, halpha₁⟩ := exists_hopfD_supercritical_M3_e5
    set b₁ := 5 * 16 / (4 * 3 * (22 * d₁ - 48))
    set m₁ := 3 * 16 / (22 * d₁ - 48)
    have hm₁ : 0 < m₁ := div_pos (by norm_num) hW₁
    have hdom₁ : (m₁, (3 : ℝ)) ∈ admissibleDom (table1Params b₁ d₁ 5) :=
      nonneg_quadrant_subset_admissibleDom hp₁ ⟨hm₁.le, by norm_num⟩
    have hb₁_lo : (52 / 100 : ℝ) < b₁ := by
      dsimp only [b₁]; rw [lt_div_iff₀ (by positivity)]; linarith [hd₁.2]
    have hb₁_hi : b₁ < (54 / 100 : ℝ) := by
      dsimp only [b₁]; rw [div_lt_iff₀ (by positivity)]; linarith [hd₁.1]
    exact ⟨b₁, d₁, m₁, ⟨hb₁_lo, hb₁_hi⟩, hd₁, hm₁, hdom₁, heq₁, htr₁, hdet₁, halpha₁⟩
  · obtain ⟨d₂, hd₂, hW₂, hb₂, hp₂, heq₂, htr₂, hdet₂, halpha₂⟩ := exists_hopfD_subcritical_M4_e5
    set b₂ := 5 * 21 / (4 * 4 * (22 * d₂ - 63))
    set m₂ := 3 * 21 / (22 * d₂ - 63)
    have hm₂ : 0 < m₂ := div_pos (by norm_num) hW₂
    have hdom₂ : (m₂, (4 : ℝ)) ∈ admissibleDom (table1Params b₂ d₂ 5) :=
      nonneg_quadrant_subset_admissibleDom hp₂ ⟨hm₂.le, by norm_num⟩
    have hb₂_lo : (47 / 100 : ℝ) < b₂ := by
      dsimp only [b₂]; rw [lt_div_iff₀ (by positivity)]; linarith [hd₂.2]
    have hb₂_hi : b₂ < (49 / 100 : ℝ) := by
      dsimp only [b₂]; rw [div_lt_iff₀ (by positivity)]; linarith [hd₂.1]
    exact ⟨b₂, d₂, m₂, ⟨hb₂_lo, hb₂_hi⟩, hd₂, hm₂, hdom₂, heq₂, htr₂, hdet₂, halpha₂⟩

end Papers.arxiv_2205_14982

end
