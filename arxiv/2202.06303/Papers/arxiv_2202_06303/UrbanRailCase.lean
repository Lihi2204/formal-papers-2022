module

/- Source paper attribution (adapted work):
   Adapted from: Shaofeng Lu, Minling Feng, and Kunpeng Wu, "On the Exactness of an
   Energy-efficient Train Control model based on Convex Optimization", arXiv:2202.06303 (v1),
   https://arxiv.org/abs/2202.06303. Copyright (c) 2022 Shaofeng Lu, Minling Feng, Kunpeng Wu;
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2202_06303.ExactnessTheorem

/-!
# Steep-Gradient Urban Rail Exactness Verification

Lean 4 formalization of the Section 4 numerical verification case study on a steep-gradient urban
rail route from Shaofeng Lu, Minling Feng, and Kunpeng Wu, *On the Exactness of an
Energy-efficient Train Control model based on Convex Optimization* (`arXiv:2202.06303v1`),
covering Table 1, the general Table 1 parametric family `Papers.arxiv_2202_06303.table1TrainParams`,
the 4000 m steep-downhill route profile (Section 4, line 599), a priori trajectory bounds across the
full-horizon relaxed feasible set, and unconditional parameter-level relaxation exactness (Figure 2,
lines 604–608).

## Main declarations

* **Table 1 traction system parameters and SI unit conversions**:
  `Papers.arxiv_2202_06303.urbanRail_davisB_si`, `Papers.arxiv_2202_06303.urbanRail_davisC_si`,
  `Papers.arxiv_2202_06303.table1TrainParams`, `Papers.arxiv_2202_06303.table1TrainParams_def`,
  `Papers.arxiv_2202_06303.table1TrainParams_isPhysical`,
  `Papers.arxiv_2202_06303.table1TrainParams_lossy_regen`,
  `Papers.arxiv_2202_06303.table1TrainParams_exactness`,
  `Papers.arxiv_2202_06303.urbanRailParams`, `Papers.arxiv_2202_06303.urbanRailParams_def`,
  `Papers.arxiv_2202_06303.urbanRailParams_eq_table1TrainParams`,
  `Papers.arxiv_2202_06303.urbanRailParams_totalDistance`,
  `Papers.arxiv_2202_06303.urbanRailParams_isPhysical`,
  `Papers.arxiv_2202_06303.urbanRailParams_flatStart`,
  `Papers.arxiv_2202_06303.urbanRailParams_lossy_regen`.
* **Feasible cruise trajectory and a priori feasible-set regime bounds**:
  `Papers.arxiv_2202_06303.urbanRailCruiseTraj`,
  `Papers.arxiv_2202_06303.urbanRailCruiseTraj_def`,
  `Papers.arxiv_2202_06303.urbanRailCruiseTraj_isNonconvexFeasible`,
  `Papers.arxiv_2202_06303.urbanRailCruiseTraj_isFullRelaxedFeasible`,
  `Papers.arxiv_2202_06303.urbanRail_feasible_regime`.
* **Unconditional parameter-level relaxation exactness**:
  `Papers.arxiv_2202_06303.urbanRail_exactness`.

## Source correspondence

* `arXiv:2202.06303v1`, Section 4, Table 1 (lines 569–590):
  `Papers.arxiv_2202_06303.urbanRail_davisB_si`, `Papers.arxiv_2202_06303.urbanRail_davisC_si`,
  `Papers.arxiv_2202_06303.table1TrainParams`,
  `Papers.arxiv_2202_06303.table1TrainParams_isPhysical`,
  `Papers.arxiv_2202_06303.table1TrainParams_lossy_regen`,
  `Papers.arxiv_2202_06303.table1TrainParams_exactness`,
  `Papers.arxiv_2202_06303.urbanRailParams`,
  `Papers.arxiv_2202_06303.urbanRailParams_isPhysical`,
  `Papers.arxiv_2202_06303.urbanRailParams_lossy_regen`.
* `arXiv:2202.06303v1`, Section 4, Figure 1 (lines 592–599):
  `Papers.arxiv_2202_06303.urbanRailParams_totalDistance`,
  `Papers.arxiv_2202_06303.urbanRailParams_flatStart`,
  `Papers.arxiv_2202_06303.urbanRailCruiseTraj`,
  `Papers.arxiv_2202_06303.urbanRailCruiseTraj_isNonconvexFeasible`,
  `Papers.arxiv_2202_06303.urbanRail_feasible_regime`.
* `arXiv:2202.06303v1`, Section 4, Figure 2 (lines 601–608):
  `Papers.arxiv_2202_06303.urbanRail_exactness`.

## Formalization Notes

Table 1 (`arXiv:2202.06303v1`, lines 569–590) specifies all 11 traction system parameters (`T`,
`M`, `F_{t,\max}`, `F_{b,\max}`, `P_{t,\max}`, `P_{b,\max}`, `\eta_t`, `\eta_b`, `A`, `B`, `C`),
whereas the discretization `N`, segment length `\Delta d`, gravitational constant `g`, gradient
magnitude `\Delta H_i`, and varying speed-limit profile `V_{i,\lim}` are omitted from the LaTeX
text and appear only in the external figure `Images/Figure1_speed_effort.pdf` (not included in the
arXiv TeX source archive). Accordingly, `Papers.arxiv_2202_06303.table1TrainParams` formalizes the
exact 11-parameter Table 1 family over arbitrary route data `(N, segLen, gravity, altDiff,
speedLimit)` with general exactness (`Papers.arxiv_2202_06303.table1TrainParams_exactness`), while
`Papers.arxiv_2202_06303.urbanRailParams` specializes it to a concrete 4-segment `4000` m route
(`N = 4`, `segLen = 1000` m, `g = 9.8` m/s², uniform `16` m/s speed limit, and `-3%` steep
downhill grade on `3000–4000` m) consistent with the prose description (`main_v1.tex:599`). See
`README.md#formalization-notes` (Item 4).
-/

public section

namespace Papers.arxiv_2202_06303

/-! ### 1. Table 1 Traction System Parameters and SI Unit Conversions -/

private theorem urbanRail_forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (h3 : P 3) (k : Fin 4) : P k := by
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Conversion of the Table 1 linear Davis resistance coefficient
$B = 2.016 \times 10^{-2}\text{ kN/(km/h)}$ to consistent SI-compatible $\text{kN/(m/s)}$ units
via $1\text{ m/s} = 3.6\text{ km/h}$. -/
theorem urbanRail_davisB_si : (2016 / 100000 : ℝ) * (36 / 10) = 72576 / 1000000 := by
  norm_num

/-- Conversion of the Table 1 quadratic Davis resistance coefficient
$C = 6.9692 \times 10^{-4}\text{ kN/(km/h)}^2$ to consistent SI-compatible $\text{kN/(m/s)}^2$
units via $(3.6\text{ km/h})^2 = (36 / 10)^2$. -/
theorem urbanRail_davisC_si : (69692 / 100000000 : ℝ) * (36 / 10) ^ 2 = 90320832 / 10000000000 := by
  norm_num

/-- General `TrainParams N` family matching all 11 traction system parameters of Section 4, Table 1
(`T = 260` s, `M = 144` t, `F_{max} = 230.81` kN, `P_{t,max} = P_{b,max} = 2520` kW, `\eta_t = 0.9`,
`\eta_b = 0.6`, `A = 3.0016` kN, `B = 0.072576` kN/(m/s), `C = 0.0090320832` kN/(m/s)^2) over
arbitrary route discretization and profile `(N, segLen, gravity, altDiff, speedLimit)`. -/
noncomputable def table1TrainParams (N : ℕ) (segLen gravity : ℝ)
    (altDiff speedLimit : Fin N → ℝ) : TrainParams N where
  segLen := segLen
  totalTime := 260
  mass := 144
  gravity := gravity
  altDiff := altDiff
  davisA := 30016 / 10000
  davisB := 72576 / 1000000
  davisC := 90320832 / 10000000000
  maxForce := 23081 / 100
  maxBrakePower := 2520
  maxTractPower := 2520
  tractEff := 9 / 10
  brakeEff := 6 / 10
  speedLimit := speedLimit

/-- Definitional equation for `Papers.arxiv_2202_06303.table1TrainParams`. -/
theorem table1TrainParams_def (N : ℕ) (segLen gravity : ℝ)
    (altDiff speedLimit : Fin N → ℝ) :
    table1TrainParams N segLen gravity altDiff speedLimit =
      { segLen := segLen
        totalTime := 260
        mass := 144
        gravity := gravity
        altDiff := altDiff
        davisA := 30016 / 10000
        davisB := 72576 / 1000000
        davisC := 90320832 / 10000000000
        maxForce := 23081 / 100
        maxBrakePower := 2520
        maxTractPower := 2520
        tractEff := 9 / 10
        brakeEff := 6 / 10
        speedLimit := speedLimit } := by rfl

/-- Any `table1TrainParams` route with `0 < segLen`, `0 ≤ gravity`, and positive speed limits
satisfies `TrainParams.IsPhysical`. -/
theorem table1TrainParams_isPhysical {N : ℕ} {segLen gravity : ℝ}
    {altDiff speedLimit : Fin N → ℝ} (hSeg : 0 < segLen) (hGrav : 0 ≤ gravity)
    (hLim : ∀ i : Fin N, 0 < speedLimit i) :
    (table1TrainParams N segLen gravity altDiff speedLimit).IsPhysical := by
  rw [table1TrainParams_def, TrainParams.isPhysical_iff]
  refine ⟨hSeg, by norm_num, by norm_num, hGrav, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hLim⟩

/-- Any `table1TrainParams` route with segment length `segLen < 6790` m lies strictly in the
lossy-regeneration regime (`¬ (0.5 M / η_t < η_b (0.5 M + C Δd))`). -/
theorem table1TrainParams_lossy_regen {N : ℕ} {segLen gravity : ℝ}
    {altDiff speedLimit : Fin N → ℝ} (hSeg : segLen < 6790) :
    ¬ (0.5 * (table1TrainParams N segLen gravity altDiff speedLimit).mass /
          (table1TrainParams N segLen gravity altDiff speedLimit).tractEff <
        (table1TrainParams N segLen gravity altDiff speedLimit).brakeEff *
          (0.5 * (table1TrainParams N segLen gravity altDiff speedLimit).mass +
            (table1TrainParams N segLen gravity altDiff speedLimit).davisC *
              (table1TrainParams N segLen gravity altDiff speedLimit).segLen)) := by
  rw [table1TrainParams_def]; dsimp only; linarith

/-- General exactness theorem for any physical route profile instantiating Table 1
(`table1TrainParams`) under flat start and the trajectory-level slack and transition conditions
of `exactness_of_isFullRelaxedOptimal`. -/
theorem table1TrainParams_exactness {N : ℕ} {segLen gravity : ℝ}
    {altDiff speedLimit : Fin N → ℝ} (hSeg : 0 < segLen) (hGrav : 0 ≤ gravity)
    (hLim : ∀ i : Fin N, 0 < speedLimit i)
    (hH0 : ∀ hN : 0 < N,
      (table1TrainParams N segLen gravity altDiff speedLimit).mass *
        (table1TrainParams N segLen gravity altDiff speedLimit).gravity *
        (table1TrainParams N segLen gravity altDiff speedLimit).altDiff ⟨0, hN⟩ = 0)
    {S₂ : RelaxedTraj N}
    (hopt : IsFullRelaxedOptimal (table1TrainParams N segLen gravity altDiff speedLimit) S₂)
    (hbrake : ∀ i : Fin N, 0 < i.val →
      -(table1TrainParams N segLen gravity altDiff speedLimit).maxBrakePower * S₂.α i < S₂.F i)
    (hint : ∀ (i : Fin N) (hi : i.val + 1 < N),
      (-(table1TrainParams N segLen gravity altDiff speedLimit).maxForce < S₂.F i ∧
        -(table1TrainParams N segLen gravity altDiff speedLimit).maxBrakePower * S₂.α i <
          S₂.F i) ∧
      (S₂.F ⟨i.val + 1, hi⟩ <
        (table1TrainParams N segLen gravity altDiff speedLimit).maxForce ∧
        S₂.F ⟨i.val + 1, hi⟩ <
          (table1TrainParams N segLen gravity altDiff speedLimit).maxTractPower *
            S₂.α ⟨i.val + 1, hi⟩) ∧
      (0 < S₂.F i ∨ S₂.F ⟨i.val + 1, hi⟩ < 0 ∨
        0.5 * (table1TrainParams N segLen gravity altDiff speedLimit).mass /
            (table1TrainParams N segLen gravity altDiff speedLimit).tractEff <
          (table1TrainParams N segLen gravity altDiff speedLimit).brakeEff *
            (0.5 * (table1TrainParams N segLen gravity altDiff speedLimit).mass +
              (table1TrainParams N segLen gravity altDiff speedLimit).davisC *
                (table1TrainParams N segLen gravity altDiff speedLimit).segLen))) :
    (∀ i : Fin N, S₂.α i = 1 / S₂.v i.succ) ∧
      (∀ i : Fin N, S₂.β i.succ = S₂.v i.succ ^ 2) ∧
      IsNonconvexOptimal (table1TrainParams N segLen gravity altDiff speedLimit)
        S₂.toNonconvexTraj ∧
      (∀ S₁ : NonconvexTraj N,
        IsNonconvexOptimal (table1TrainParams N segLen gravity altDiff speedLimit) S₁ →
        S₂.objective = S₁.objective) :=
  exactness_of_isFullRelaxedOptimal (table1TrainParams_isPhysical hSeg hGrav hLim) hopt hH0
    hbrake hint

/-- Four-segment (`segLen = 1000` m, total distance `4000` m) urban rail traction system instance
from Section 4, Table 1 in consistent `m / s / t / kN / kW / kJ` units:
journey time `T = 260` s, train mass `M = 144` t, `g = 9.8` m/s², flat profile on `0–3000` m
followed by a steep `-3%` (`ΔH = -30` m) downhill gradient on `3000–4000` m, `F_max = 230.81` kN,
`P_max = 2520` kW, `η_t = 0.9`, `η_b = 0.6`, Davis coefficients `A = 3.0016` kN,
`B = 0.072576` kN/(m/s), `C = 0.0090320832` kN/(m/s)², and uniform speed limit `16` m/s. -/
noncomputable def urbanRailParams : TrainParams 4 where
  segLen := 1000
  totalTime := 260
  mass := 144
  gravity := 98 / 10
  altDiff := ![0, 0, 0, -30]
  davisA := 30016 / 10000
  davisB := 72576 / 1000000
  davisC := 90320832 / 10000000000
  maxForce := 23081 / 100
  maxBrakePower := 2520
  maxTractPower := 2520
  tractEff := 9 / 10
  brakeEff := 6 / 10
  speedLimit := ![16, 16, 16, 16]

/-- Definitional equation for `Papers.arxiv_2202_06303.urbanRailParams`. -/
theorem urbanRailParams_def :
    urbanRailParams =
      { segLen := 1000
        totalTime := 260
        mass := 144
        gravity := 98 / 10
        altDiff := ![0, 0, 0, -30]
        davisA := 30016 / 10000
        davisB := 72576 / 1000000
        davisC := 90320832 / 10000000000
        maxForce := 23081 / 100
        maxBrakePower := 2520
        maxTractPower := 2520
        tractEff := 9 / 10
        brakeEff := 6 / 10
        speedLimit := ![16, 16, 16, 16] } := by rfl

/-- `urbanRailParams` is the `N = 4`, `1000` m segment specialization of `table1TrainParams`. -/
theorem urbanRailParams_eq_table1TrainParams :
    urbanRailParams =
      table1TrainParams 4 1000 (98 / 10) ![0, 0, 0, -30] ![16, 16, 16, 16] := by rfl

/-- The total route length of `urbanRailParams` is `4000` m. -/
theorem urbanRailParams_totalDistance : urbanRailParams.totalDistance = 4000 := by
  simp only [TrainParams.totalDistance_eq, urbanRailParams_def]; norm_num

/-- `urbanRailParams` satisfies all physical positivity and efficiency-range conditions. -/
theorem urbanRailParams_isPhysical : urbanRailParams.IsPhysical := by
  rw [urbanRailParams_def, TrainParams.isPhysical_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    urbanRail_forall_fin4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩ <;> norm_num

/-- `urbanRailParams` satisfies the flat-start condition `M g ΔH_0 = 0` on the first segment. -/
theorem urbanRailParams_flatStart :
    urbanRailParams.mass * urbanRailParams.gravity * urbanRailParams.altDiff 0 = 0 := by
  rw [urbanRailParams_def]; norm_num

/-- `urbanRailParams` has lossy regenerative braking (`0.5 M / η_t = 80` vs.
`η_b (0.5 M + C Δd) ≈ 48.62`), so it lies strictly outside the sign-independent high-regeneration
regime of `Papers.arxiv_2202_06303.exactness_of_highRegenEff` and genuinely requires the
sign-aware interior
transition analysis of `Papers.arxiv_2202_06303.exactness_of_isFullRelaxedOptimal`. -/
theorem urbanRailParams_lossy_regen :
    ¬ (0.5 * urbanRailParams.mass / urbanRailParams.tractEff <
      urbanRailParams.brakeEff *
        (0.5 * urbanRailParams.mass + urbanRailParams.davisC * urbanRailParams.segLen)) := by
  rw [urbanRailParams_def]; norm_num

/-! ### 2. Feasible Cruise Trajectory and A Priori Regime Bounds -/

/-- Constant-speed (`200 / 13` m/s `≈ 15.38` m/s) nonconvex trajectory across the `4000` m
urban rail route in `260` s. -/
noncomputable def urbanRailCruiseTraj : NonconvexTraj 4 :=
  NonconvexTraj.ofSpeeds urbanRailParams ![200 / 13, 200 / 13, 200 / 13, 200 / 13]

/-- Definitional equation for `Papers.arxiv_2202_06303.urbanRailCruiseTraj`. -/
theorem urbanRailCruiseTraj_def :
    urbanRailCruiseTraj =
      NonconvexTraj.ofSpeeds urbanRailParams ![200 / 13, 200 / 13, 200 / 13, 200 / 13] := by rfl

/-- `urbanRailCruiseTraj` is feasible for the nonconvex EETC problem on `urbanRailParams`. -/
theorem urbanRailCruiseTraj_isNonconvexFeasible :
    IsNonconvexFeasible urbanRailParams urbanRailCruiseTraj := by
  rw [urbanRailCruiseTraj_def,
    isNonconvexFeasible_ofSpeeds_iff urbanRailParams_isPhysical.segLen_pos]
  let u : Fin 4 → ℝ := ![200 / 13, 200 / 13, 200 / 13, 200 / 13]
  have hc1 : Fin.cases (motive := fun _ ↦ ℝ) 0 u (1 : Fin 4).castSucc = 200 / 13 := rfl
  have hc2 : Fin.cases (motive := fun _ ↦ ℝ) 0 u (2 : Fin 4).castSucc = 200 / 13 := rfl
  have hc3 : Fin.cases (motive := fun _ ↦ ℝ) 0 u (3 : Fin 4).castSucc = 200 / 13 := rfl
  have hsum : (∑ i : Fin 4, urbanRailParams.segLen / u i) = urbanRailParams.totalTime := by
    rw [Fin.sum_univ_four]
    change urbanRailParams.segLen / (200 / 13) + urbanRailParams.segLen / (200 / 13) +
      urbanRailParams.segLen / (200 / 13) + urbanRailParams.segLen / (200 / 13) =
      urbanRailParams.totalTime
    rw [urbanRailParams_def]; norm_num
  have hu3 : (![200 / 13, 200 / 13, 200 / 13, 200 / 13] : Fin 4 → ℝ) 3 = 200 / 13 := rfl
  have halt3 : urbanRailParams.altDiff 3 = -30 := rfl
  refine ⟨urbanRail_forall_fin4 (by norm_num [u, urbanRailParams_def])
      (by norm_num [u, urbanRailParams_def]) (by norm_num [u, urbanRailParams_def])
      (by rw [hu3, show urbanRailParams.speedLimit 3 = 16 from rfl]; norm_num),
    hsum,
    urbanRail_forall_fin4
      (by norm_num [u, urbanRailParams_def, TrainParams.segmentWork_def, TrainParams.davisDrag_def])
      (by rw [hc1]; norm_num [u, urbanRailParams_def, TrainParams.segmentWork_def,
        TrainParams.davisDrag_def])
      (by rw [hc2]; norm_num [u, urbanRailParams_def, TrainParams.segmentWork_def,
        TrainParams.davisDrag_def])
      (by rw [hc3, TrainParams.segmentWork_def, TrainParams.davisDrag_def, hu3, halt3]
          norm_num [urbanRailParams_def]),
    urbanRail_forall_fin4
      (by norm_num [u, urbanRailParams_def, TrainParams.segmentWork_def, TrainParams.davisDrag_def])
      (by rw [hc1]; norm_num [u, urbanRailParams_def, TrainParams.segmentWork_def,
        TrainParams.davisDrag_def])
      (by rw [hc2]; norm_num [u, urbanRailParams_def, TrainParams.segmentWork_def,
        TrainParams.davisDrag_def])
      (by rw [hc3, TrainParams.segmentWork_def, TrainParams.davisDrag_def, hu3, halt3]
          norm_num [urbanRailParams_def])⟩

/-- The canonical lift `urbanRailCruiseTraj.toRelaxedTraj` is feasible for the full-horizon relaxed
EETC problem on `urbanRailParams`. -/
theorem urbanRailCruiseTraj_isFullRelaxedFeasible :
    IsFullRelaxedFeasible urbanRailParams urbanRailCruiseTraj.toRelaxedTraj :=
  urbanRailCruiseTraj_isNonconvexFeasible.isFullRelaxedFeasible_toRelaxedTraj

private theorem urbanRail_forces_eq {S : RelaxedTraj 4}
    (hS : IsRelaxedFeasible urbanRailParams S) :
    1000 * S.F 0 = 72 * S.β 1 + 1000 * urbanRailParams.relaxedDavisDrag (S.v 1) (S.β 1) ∧
      1000 * S.F 1 =
        72 * (S.β 2 - S.β 1) + 1000 * urbanRailParams.relaxedDavisDrag (S.v 2) (S.β 2) ∧
      1000 * S.F 2 =
        72 * (S.β 3 - S.β 2) + 1000 * urbanRailParams.relaxedDavisDrag (S.v 3) (S.β 3) ∧
      1000 * S.F 3 = 72 * (S.β 4 - S.β 3) +
        1000 * urbanRailParams.relaxedDavisDrag (S.v 4) (S.β 4) - 42336 := by
  rw [isRelaxedFeasible_iff] at hS
  rcases hS with ⟨_, hβ0, _, _, _, _, _, _, hfd, hwork, _, _, _⟩
  have hw0 := hwork 0; have hfd0 := hfd 0; have hw1 := hwork 1; have hfd1 := hfd 1
  have hw2 := hwork 2; have hfd2 := hfd 2; have hw3 := hwork 3; have hfd3 := hfd 3
  rw [hfd0, show (0 : Fin 4).castSucc = 0 from rfl, show (0 : Fin 4).succ = 1 from rfl, hβ0,
    show urbanRailParams.altDiff 0 = 0 from rfl] at hw0
  rw [hfd1, show (1 : Fin 4).castSucc = 1 from rfl, show (1 : Fin 4).succ = 2 from rfl,
    show urbanRailParams.altDiff 1 = 0 from rfl] at hw1
  rw [hfd2, show (2 : Fin 4).castSucc = 2 from rfl, show (2 : Fin 4).succ = 3 from rfl,
    show urbanRailParams.altDiff 2 = 0 from rfl] at hw2
  rw [hfd3, show (3 : Fin 4).castSucc = 3 from rfl, show (3 : Fin 4).succ = 4 from rfl,
    show urbanRailParams.altDiff 3 = -30 from rfl] at hw3
  have hlen : urbanRailParams.segLen = 1000 := rfl
  have hmass : urbanRailParams.mass = 144 := rfl
  have hgrav : urbanRailParams.gravity = 98 / 10 := rfl
  rw [hlen, hmass, hgrav] at hw0 hw1 hw2 hw3
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- A priori trajectory, traction/braking-regime, and strict boundary-slack bounds across the entire
full-horizon relaxed feasible set of `urbanRailParams`:
1. Every segment `k : Fin 4` satisfies `1 / 16 ≤ S.α k ≤ 29 / 400`,
   `400 / 29 ≤ S.v k.succ ≤ 16`, and `(400 / 29) ^ 2 ≤ S.β k.succ ≤ 256`;
2. Flat segments `0, 1, 2` (`0–3000` m) operate in strict traction (`0 < S.F k`), while the steep
   `-3%` downhill segment `3` (`3000–4000` m) operates in strict regenerative braking (`S.F 3 < 0`),
   matching the physical regime described in Section 4 (line 599);
3. Every segment `k : Fin 4` has strict force-boundary slack and strict power-boundary slack. -/
theorem urbanRail_feasible_regime {S : RelaxedTraj 4}
    (hS : IsFullRelaxedFeasible urbanRailParams S) :
    (∀ k : Fin 4,
      (1 / 16 ≤ S.α k ∧ S.α k ≤ 29 / 400) ∧
        (400 / 29 ≤ S.v k.succ ∧ S.v k.succ ≤ 16) ∧
        ((400 / 29 : ℝ) ^ 2 ≤ S.β k.succ ∧ S.β k.succ ≤ 256)) ∧
      (0 < S.F 0 ∧ 0 < S.F 1 ∧ 0 < S.F 2 ∧ S.F 3 < 0) ∧
      (∀ k : Fin 4,
        (-urbanRailParams.maxForce < S.F k ∧ S.F k < urbanRailParams.maxForce) ∧
          (-urbanRailParams.maxBrakePower * S.α k < S.F k ∧
            S.F k < urbanRailParams.maxTractPower * S.α k)) := by
  have hvpos := (isRelaxedFeasible_iff _ _ |>.mp hS.1).2.2.1
  have hSα := (isRelaxedFeasible_iff _ _ |>.mp hS.1).2.2.2.2.1
  have hβlim := (isRelaxedFeasible_iff _ _ |>.mp hS.1).2.2.2.2.2.2.1
  have htime := (isRelaxedFeasible_iff _ _ |>.mp hS.1).2.2.2.2.2.2.2.1
  have hv_hi : ∀ k : Fin 4, S.v k.succ ≤ 16 := fun k ↦ by
    have h := hS.vel_le_speedLimit (fun j ↦ (urbanRailParams_isPhysical.speedLimit_pos j).le) k
    fin_cases k <;>
      (rw [show urbanRailParams.speedLimit _ = 16 from rfl] at h; exact h)
  have hβ_hi : ∀ k : Fin 4, S.β k.succ ≤ 256 := fun k ↦ by
    have h := hβlim k
    fin_cases k <;>
      (rw [show urbanRailParams.speedLimit _ = 16 from rfl] at h; norm_num at h; exact h)
  have hα_lo : ∀ k : Fin 4, 1 / 16 ≤ S.α k := fun k ↦
    (one_div_le_one_div_of_le (hvpos k) (hv_hi k)).trans (hSα k)
  have hα_sum : S.α 0 + S.α 1 + S.α 2 + S.α 3 = 13 / 50 := by
    rw [Fin.sum_univ_four] at htime
    have hlen : urbanRailParams.segLen = 1000 := rfl
    have htot : urbanRailParams.totalTime = 260 := rfl
    rw [hlen, htot] at htime; linarith
  have hα0 := hα_lo 0; have hα1 := hα_lo 1; have hα2 := hα_lo 2; have hα3 := hα_lo 3
  have hα_hi : ∀ k : Fin 4, S.α k ≤ 29 / 400 :=
    urbanRail_forall_fin4 (by linarith) (by linarith) (by linarith) (by linarith)
  have hv_lo : ∀ k : Fin 4, 400 / 29 ≤ S.v k.succ := fun k ↦ by
    have hmul := hS.1.one_le_alpha_mul_vel k
    have hle := mul_le_mul_of_nonneg_right (hα_hi k) (hvpos k).le
    linarith
  have hβ_lo : ∀ k : Fin 4, (400 / 29 : ℝ) ^ 2 ≤ S.β k.succ := fun k ↦
    (pow_le_pow_left₀ (by norm_num) (hv_lo k) 2).trans (hS.2 k)
  obtain ⟨hF0, hF1, hF2, hF3⟩ := urbanRail_forces_eq hS.1
  simp only [TrainParams.relaxedDavisDrag_def,
    show urbanRailParams.davisA = 30016 / 10000 from rfl,
    show urbanRailParams.davisB = 72576 / 1000000 from rfl,
    show urbanRailParams.davisC = 90320832 / 10000000000 from rfl] at hF0 hF1 hF2 hF3
  have hv1_lo : 400 / 29 ≤ S.v 1 := hv_lo 0; have hv1_hi : S.v 1 ≤ 16 := hv_hi 0
  have hv2_lo : 400 / 29 ≤ S.v 2 := hv_lo 1; have hv2_hi : S.v 2 ≤ 16 := hv_hi 1
  have hv3_lo : 400 / 29 ≤ S.v 3 := hv_lo 2; have hv3_hi : S.v 3 ≤ 16 := hv_hi 2
  have hv4_lo : 400 / 29 ≤ S.v 4 := hv_lo 3; have hv4_hi : S.v 4 ≤ 16 := hv_hi 3
  have hβ1_lo : (400 / 29 : ℝ) ^ 2 ≤ S.β 1 := hβ_lo 0; have hβ1_hi : S.β 1 ≤ 256 := hβ_hi 0
  have hβ2_lo : (400 / 29 : ℝ) ^ 2 ≤ S.β 2 := hβ_lo 1; have hβ2_hi : S.β 2 ≤ 256 := hβ_hi 1
  have hβ3_lo : (400 / 29 : ℝ) ^ 2 ≤ S.β 3 := hβ_lo 2; have hβ3_hi : S.β 3 ≤ 256 := hβ_hi 2
  have hβ4_lo : (400 / 29 : ℝ) ^ 2 ≤ S.β 4 := hβ_lo 3; have hβ4_hi : S.β 4 ≤ 256 := hβ_hi 3
  have hF0_bd : 19 < S.F 0 ∧ S.F 0 < 25 := ⟨by linarith, by linarith⟩
  have hF1_bd : 9 / 10 < S.F 1 ∧ S.F 1 < 12 := ⟨by linarith, by linarith⟩
  have hF2_bd : 9 / 10 < S.F 2 ∧ S.F 2 < 12 := ⟨by linarith, by linarith⟩
  have hF3_bd : -42 < S.F 3 ∧ S.F 3 < -31 := ⟨by linarith, by linarith⟩
  refine ⟨fun k ↦ ⟨⟨hα_lo k, hα_hi k⟩, ⟨hv_lo k, hv_hi k⟩, ⟨hβ_lo k, hβ_hi k⟩⟩,
    ⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
  rw [show urbanRailParams.maxForce = 23081 / 100 from rfl,
    show urbanRailParams.maxBrakePower = 2520 from rfl,
    show urbanRailParams.maxTractPower = 2520 from rfl]
  exact urbanRail_forall_fin4
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-! ### 3. Unconditional Parameter-Level Relaxation Exactness -/

private theorem urbanRail_interior_transition {S : RelaxedTraj 4}
    (hS : IsFullRelaxedFeasible urbanRailParams S) (i : Fin 4) (hi : i.val + 1 < 4) :
    (-urbanRailParams.maxForce < S.F i ∧ -urbanRailParams.maxBrakePower * S.α i < S.F i) ∧
      (S.F ⟨i.val + 1, hi⟩ < urbanRailParams.maxForce ∧
        S.F ⟨i.val + 1, hi⟩ < urbanRailParams.maxTractPower * S.α ⟨i.val + 1, hi⟩) ∧
      (0 < S.F i ∨ S.F ⟨i.val + 1, hi⟩ < 0 ∨
        0.5 * urbanRailParams.mass / urbanRailParams.tractEff <
          urbanRailParams.brakeEff *
            (0.5 * urbanRailParams.mass + urbanRailParams.davisC * urbanRailParams.segLen)) := by
  obtain ⟨_, ⟨hF0, hF1, hF2, _⟩, hslack⟩ := urbanRail_feasible_regime hS
  refine ⟨⟨(hslack i).1.1, (hslack i).2.1⟩,
    ⟨(hslack ⟨i.val + 1, hi⟩).1.2, (hslack ⟨i.val + 1, hi⟩).2.2⟩, Or.inl ?_⟩
  fin_cases i
  · exact hF0
  · exact hF1
  · exact hF2
  · exact absurd hi (by decide)

/-- Unconditional parameter-level relaxation exactness theorem for the Section 4 steep-gradient
urban rail case (`urbanRailParams`), requiring zero trajectory-level slack hypotheses:
1. Both the nonconvex EETC problem and the full-horizon relaxed convex EETC problem attain global
   optima on `urbanRailParams`;
2. Every full-horizon relaxed optimum `S₂` attains exactness in both relaxation constraints
   (`S₂.α i = 1 / S₂.v i.succ` and `S₂.β i.succ = S₂.v i.succ ^ 2` for all `i : Fin 4`), projects
   to a global optimum `S₂.toNonconvexTraj` of the nonconvex problem, and matches the nonconvex
   optimal objective value;
3. Conversely, every nonconvex global optimum `S₁` lifts via `S₁.toRelaxedTraj` to a global
   optimum of the full-horizon relaxed convex problem with tight auxiliary variables. -/
theorem urbanRail_exactness :
    (∃ S₁ : NonconvexTraj 4, IsNonconvexOptimal urbanRailParams S₁) ∧
      (∃ S₂ : RelaxedTraj 4, IsFullRelaxedOptimal urbanRailParams S₂) ∧
      (∀ S₂ : RelaxedTraj 4, IsFullRelaxedOptimal urbanRailParams S₂ →
        (∀ i : Fin 4, S₂.α i = 1 / S₂.v i.succ) ∧
          (∀ i : Fin 4, S₂.β i.succ = S₂.v i.succ ^ 2) ∧
          IsNonconvexOptimal urbanRailParams S₂.toNonconvexTraj ∧
          (∀ S₁ : NonconvexTraj 4, IsNonconvexOptimal urbanRailParams S₁ →
            S₂.objective = S₁.objective)) ∧
      (∀ S₁ : NonconvexTraj 4, IsNonconvexOptimal urbanRailParams S₁ →
        IsFullRelaxedOptimal urbanRailParams S₁.toRelaxedTraj ∧
          (∀ i : Fin 4, S₁.toRelaxedTraj.α i = 1 / S₁.v i.succ) ∧
          (∀ i : Fin 4, S₁.toRelaxedTraj.β i.succ = S₁.v i.succ ^ 2)) := by
  have hex₁ := exists_isNonconvexOptimal_of_feasible urbanRailParams_isPhysical
    ⟨urbanRailCruiseTraj, urbanRailCruiseTraj_isNonconvexFeasible⟩
  have hex₂ := exists_isFullRelaxedOptimal_of_feasible urbanRailParams_isPhysical
    ⟨urbanRailCruiseTraj.toRelaxedTraj, urbanRailCruiseTraj_isFullRelaxedFeasible⟩
  have hH0 : ∀ hN : 0 < 4,
      urbanRailParams.mass * urbanRailParams.gravity * urbanRailParams.altDiff ⟨0, hN⟩ = 0 :=
    fun _ ↦ urbanRailParams_flatStart
  refine ⟨hex₁, hex₂, fun S₂ hopt₂ ↦ ?_, fun S₁ hopt₁ ↦ ?_⟩
  · exact exactness_of_isFullRelaxedOptimal urbanRailParams_isPhysical hopt₂ hH0
      (fun i _ ↦ (urbanRail_feasible_regime hopt₂.1).2.2 i |>.2.1)
      (urbanRail_interior_transition hopt₂.1)
  · obtain ⟨S₂, hopt₂⟩ := hex₂
    exact isFullRelaxedOptimal_toRelaxedTraj_of_isNonconvexOptimal urbanRailParams_isPhysical
      hopt₁ hopt₂ hH0 (fun i _ ↦ (urbanRail_feasible_regime hopt₂.1).2.2 i |>.2.1)
      (urbanRail_interior_transition hopt₂.1)

end Papers.arxiv_2202_06303
