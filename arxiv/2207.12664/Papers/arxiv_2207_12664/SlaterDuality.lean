module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Bhardwaj, Wilhiam de Carvalho,
   Nanduni Nimalsiri, Elizabeth Ratnam, Norak Rin, "Communication-Censored-ADMM for Electric
   Vehicle Charging in Unbalanced Distribution Grids", arXiv:2207.12664,
   https://arxiv.org/abs/2207.12664v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Convex.FenchelRockafellar
public import Papers.arxiv_2207_12664.DualConsensus

import Mathlib.Data.EReal.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Slater Strong Duality and Consensus KKT Attainment for (P1)–(P3)

Formalization of weak duality and repaired strong duality / consensus KKT attainment for
`(P1)`–`(P3)` from `arXiv:2207.12664v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source correspondence and repair note

- Assumption 1 (`G.Connected`) and Assumption 2 (primal optimality of `(P2)`) do not alone
  guarantee dual attainment in `(P3)` or strong duality when voltage bounds hold only tightly
  without constraint qualification.
- Adding Slater's strict voltage-feasibility condition `HasP1Slater` together with `0 < N` and
  `∀ n, 0 ≤ (ev n).regCoeff` guarantees primal-dual optima, strong duality (`weakDuality_p1_p3`),
  and `Optimization.IsConsensusKKT` (`exists_consensusKKT_of_hasP1Slater`, and with `G.Connected`
  giving `IsP3Optimal` in `exists_isConsensusKKT_of_hasP1Slater`).
-/

public section

noncomputable section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2207_12664

section SlaterStrongDuality

private theorem ereal_finset_sum_ne_bot {ι : Type*} (s : Finset ι) (g : ι → EReal)
    (hg : ∀ i ∈ s, g i ≠ ⊥) : ∑ i ∈ s, g i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact EReal.add_ne_bot_iff.mpr
      ⟨hg i (Finset.mem_insert_self i s), ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)⟩

private theorem ereal_finset_sum_eq_top_of_mem {ι : Type*} (s : Finset ι)
    (g : ι → EReal) (hg : ∀ i ∈ s, g i ≠ ⊥) {i₀ : ι} (hi₀ : i₀ ∈ s) (htop : g i₀ = ⊤) :
    ∑ i ∈ s, g i = ⊤ := by
  classical
  rw [← Finset.add_sum_erase s g hi₀, htop]
  exact EReal.top_add_of_ne_bot
    (ereal_finset_sum_ne_bot _ g fun j hj ↦ hg j (Finset.mem_of_mem_erase hj))

/-- Slater's strict voltage-feasibility condition for `(P1)`: there exists a charger profile
`∀ n, (p n, q n) ∈ evFeasibleSet T (ev n) Δ` that satisfies every nodal voltage inequality
strictly. -/
def HasP1Slater {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0) {N : ℕ}
    (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ) : Prop :=
  ∃ p q : Fin N → Fin T → ℝ,
    (∀ n : Fin N, (p n, q n) ∈ evFeasibleSet T (ev n) Δ) ∧
      ∀ r : VoltBoundIdx F T,
        (∑ n : Fin N, (gammaMat F supplyOf T n *ᵥ p n + xiMat F supplyOf T n *ᵥ q n)) r <
          voltSlackRhs F T v0 pBase qBase vMin vMax r

theorem hasP1Slater_def {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ) :
    HasP1Slater F supplyOf T ev Δ v0 pBase qBase vMin vMax ↔
      ∃ p q : Fin N → Fin T → ℝ,
        (∀ n : Fin N, (p n, q n) ∈ evFeasibleSet T (ev n) Δ) ∧
          ∀ r : VoltBoundIdx F T,
            (∑ n : Fin N, (gammaMat F supplyOf T n *ᵥ p n + xiMat F supplyOf T n *ᵥ q n)) r <
              voltSlackRhs F T v0 pBase qBase vMin vMax r :=
  Iff.rfl

@[simp]
theorem hasP1Slater_iff {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ) :
    HasP1Slater F supplyOf T ev Δ v0 pBase qBase vMin vMax ↔
      ∃ p q : Fin N → Fin T → ℝ,
        (∀ n : Fin N, (p n, q n) ∈ evFeasibleSet T (ev n) Δ) ∧
          ∀ r : VoltBoundIdx F T,
            (∑ n : Fin N, (gammaMat F supplyOf T n *ᵥ p n + xiMat F supplyOf T n *ᵥ q n)) r <
              voltSlackRhs F T v0 pBase qBase vMin vMax r :=
  Iff.rfl

theorem HasP1Slater.exists_p1Feasible {V0 : Type*} [Fintype V0] [DecidableEq V0]
    {F : RadialFeeder V0} {N : ℕ} {supplyOf : Fin N → F.SupplyPoint} {T : ℕ}
    {ev : Fin N → EVCharger} {Δ v0 : ℝ} {pBase qBase : Fin T → F.SupplyPoint → ℝ}
    {vMin vMax : F.SupplyPoint → ℝ}
    (hsl : HasP1Slater F supplyOf T ev Δ v0 pBase qBase vMin vMax) :
    ∃ p q : Fin N → Fin T → ℝ, IsP1Feasible F supplyOf T ev Δ v0 pBase qBase vMin vMax p q := by
  obtain ⟨p, q, hF, hV⟩ := (hasP1Slater_iff F supplyOf T ev Δ v0 pBase qBase vMin vMax).mp hsl
  exact ⟨p, q, (isP1Feasible_iff F supplyOf T ev Δ v0 pBase qBase vMin vMax p q).mpr
    ⟨hF, fun r ↦ (hV r).le⟩⟩

/-- Weak duality between `(P1)` and the consensus dual `(P3)`. -/
theorem weakDuality_p1_p3 {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (ev : Fin N → EVCharger) (Δ v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ)
    (price : Fin T → ℝ) {p q : Fin N → Fin T → ℝ}
    (hfeas : IsP1Feasible F supplyOf T ev Δ v0 pBase qBase vMin vMax p q) (lam : DualVec F T) :
    ((-p1Objective T ev Δ price p : ℝ) : EReal) ≤
      ∑ n : Fin N, dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price n lam := by
  obtain ⟨hfeas_ev, hfeas_volt⟩ :=
    (isP1Feasible_iff F supplyOf T ev Δ v0 pBase qBase vMin vMax p q).mp hfeas
  by_cases hN : N = 0
  · subst hN; simp [p1Objective_apply]
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    by_cases hlam : ∀ r : VoltBoundIdx F T, 0 ≤ lam.ofLp r
    · have hterm : ∀ n : Fin N,
          ((-evOperationCost T (ev n) Δ price (p n) -
            ⟪lam, psiDualVec F supplyOf T n ((p n, q n), 0)⟫_ℝ +
            (1 / (N : ℝ)) * ⟪lam, voltSlackDualVec F T v0 pBase qBase vMin vMax⟫_ℝ : ℝ) : EReal) ≤
            dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price n lam := fun n ↦ by
        rw [dualNodeObj_apply, EReal.coe_add]
        exact add_le_add
          (le_dualPhi_of_mem F supplyOf T ev Δ price n lam (u := ((p n, q n), 0))
            ((mem_admmLocalSet_iff _ _ _ _).mpr
              ⟨hfeas_ev n, (mem_slackCone_iff _ _).mpr fun _ ↦ le_rfl⟩))
          le_rfl
      refine le_trans ?_ (Finset.sum_le_sum fun n _ ↦ hterm n)
      rw [← EReal.coe_finsetSum, EReal.coe_le_coe_iff]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hconst : (N : ℝ) * ((1 / (N : ℝ)) *
          ⟪lam, voltSlackDualVec F T v0 pBase qBase vMin vMax⟫_ℝ) =
          ⟪lam, voltSlackDualVec F T v0 pBase qBase vMin vMax⟫_ℝ := by
        field_simp [hN_pos.ne']
      rw [hconst]
      have hinner_diff : ⟪lam, voltSlackDualVec F T v0 pBase qBase vMin vMax⟫_ℝ -
          ∑ n : Fin N, ⟪lam, psiDualVec F supplyOf T n ((p n, q n), 0)⟫_ℝ =
          ∑ r : VoltBoundIdx F T,
            (voltSlackRhs F T v0 pBase qBase vMin vMax r -
              (∑ n : Fin N, (gammaMat F supplyOf T n *ᵥ p n +
                xiMat F supplyOf T n *ᵥ q n)) r) * lam.ofLp r := by
        simp only [PiLp.inner_apply, voltSlackDualVec_apply, psiDualVec_apply, psiOp_apply,
          Pi.add_apply, Pi.zero_apply, add_zero, RCLike.inner_apply, conj_trivial]
        rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [Finset.sum_apply, Pi.add_apply, ← Finset.sum_mul]
        ring
      have hnonneg : 0 ≤ ⟪lam, voltSlackDualVec F T v0 pBase qBase vMin vMax⟫_ℝ -
          ∑ n : Fin N, ⟪lam, psiDualVec F supplyOf T n ((p n, q n), 0)⟫_ℝ := by
        rw [hinner_diff]
        exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (sub_nonneg.mpr (hfeas_volt r)) (hlam r)
      simp only [p1Objective_apply, Finset.sum_neg_distrib]
      linarith
    · push Not at hlam
      obtain ⟨r₀, hr₀⟩ := hlam
      have hbot : ∀ n ∈ (Finset.univ : Finset (Fin N)),
          dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price n lam ≠ ⊥ := fun n _ ↦
        dualNodeObj_ne_bot F supplyOf T ev Δ v0 pBase qBase vMin vMax price n
          ⟨(p n, q n), hfeas_ev n⟩ lam
      let n₀ : Fin N := ⟨0, Nat.pos_of_ne_zero hN⟩
      have htop_n0 : dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price n₀ lam = ⊤ := by
        rw [dualNodeObj_apply,
          dualPhi_eq_top_of_neg_coord F supplyOf T ev Δ price n₀ ⟨(p n₀, q n₀), hfeas_ev n₀⟩ hr₀,
          EReal.top_add_coe]
      have htop : ∑ n : Fin N,
          dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price n lam = ⊤ :=
        ereal_finset_sum_eq_top_of_mem Finset.univ _ hbot (Finset.mem_univ n₀) htop_n0
      rw [htop]
      exact le_top

/-- **Repaired Strong Duality & Consensus KKT Attainment** (graph-free form):
When `N ≥ 1`, `∀ n, 0 ≤ (ev n).regCoeff`, and `(P1)` satisfies Slater's condition `HasP1Slater`,
there exist primal-dual optima `(pStar, qStar)`, `uStar`, `lamStar ≥ 0`, and balanced multipliers
`nuStar` satisfying `IsP1Optimal`, `IsP2Optimal`, `Optimization.IsConsensusKKT`,
`Optimization.IsConsensusMin`, and strong duality. -/
theorem exists_consensusKKT_of_hasP1Slater {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) {N : ℕ} [NeZero N] (supplyOf : Fin N → F.SupplyPoint) (T : ℕ)
    (ev : Fin N → EVCharger) (Δ v0 : ℝ) (pBase qBase : Fin T → F.SupplyPoint → ℝ)
    (vMin vMax : F.SupplyPoint → ℝ) (price : Fin T → ℝ)
    (hreg : ∀ n : Fin N, 0 ≤ (ev n).regCoeff)
    (hsl : HasP1Slater F supplyOf T ev Δ v0 pBase qBase vMin vMax) :
    ∃ (pStar qStar : Fin N → Fin T → ℝ) (uStar : Fin N → EVAdmmVar F T)
      (lamStar : DualVec F T) (nuStar : Fin N → DualVec F T),
      IsP1Optimal F supplyOf T ev Δ v0 pBase qBase vMin vMax price pStar qStar ∧
      IsP2Optimal F supplyOf T ev Δ v0 pBase qBase vMin vMax price uStar ∧
      (∀ r : VoltBoundIdx F T, 0 ≤ lamStar.ofLp r) ∧
      Optimization.IsConsensusKKT
        (dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price) lamStar nuStar ∧
      Optimization.IsConsensusMin
        (dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price) lamStar ∧
      (∑ n : Fin N, dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price n lamStar =
        ((-p1Objective T ev Δ price pStar : ℝ) : EReal)) := by
  classical
  obtain ⟨pStar, qStar, hpqStar⟩ :=
    exists_isP1Optimal_of_feasible F supplyOf T ev Δ v0 pBase qBase vMin vMax price
      hsl.exists_p1Feasible
  obtain ⟨hpqStar_feas, hpqStar_min⟩ :=
    (isP1Optimal_iff F supplyOf T ev Δ v0 pBase qBase vMin vMax price pStar qStar).mp hpqStar
  obtain ⟨hpqStar_ev, hpqStar_volt⟩ :=
    (isP1Feasible_iff F supplyOf T ev Δ v0 pBase qBase vMin vMax pStar qStar).mp hpqStar_feas
  let E_N := Fin N → (Fin T → ℝ) × (Fin T → ℝ)
  let C : Set E_N := Set.univ.pi fun n ↦ evFeasibleSet T (ev n) Δ
  let f₀ : E_N → ℝ := fun x ↦ ∑ n : Fin N, evOperationCost T (ev n) Δ price (x n).1
  let wVec : VoltBoundIdx F T → ℝ := voltSlackRhs F T v0 pBase qBase vMin vMax
  let g : VoltBoundIdx F T → E_N → ℝ := fun r x ↦
    (∑ n : Fin N, (gammaMat F supplyOf T n *ᵥ (x n).1 + xiMat F supplyOf T n *ᵥ (x n).2)) r -
      wVec r
  have hC : Convex ℝ C := convex_pi fun n _ ↦ convex_evFeasibleSet T (ev n) Δ
  have hf₀ : ConvexOn ℝ C f₀ := by
    refine ⟨hC, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [f₀, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    have hfst : ((a • x + b • y) n).1 = a • (x n).1 + b • (y n).1 := rfl
    rw [hfst]
    simpa only [smul_eq_mul] using
      (convexOn_evOperationCost T (ev n) Δ price (hreg n)).2 (Set.mem_univ (x n).1)
        (Set.mem_univ (y n).1) ha hb hab
  have hg : ∀ r : VoltBoundIdx F T, ConvexOn ℝ C (g r) := fun r ↦ by
    refine ⟨hC, fun x _ y _ a b _ _ hab ↦ ?_⟩
    have h1 : ∀ n t, ((a • x + b • y) n).1 t = a * (x n).1 t + b * (y n).1 t := fun _ _ ↦ rfl
    have h2 : ∀ n t, ((a • x + b • y) n).2 t = a * (x n).2 t + b * (y n).2 t := fun _ _ ↦ rfl
    have hlin : g r (a • x + b • y) = a * g r x + b * g r y := by
      simp only [g, Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, h1, h2, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum, mul_sub]
      have hw : wVec r = a * wVec r + b * wVec r := by rw [← add_mul, hab, one_mul]
      have hmul1 : ∀ (n : Fin N) (t : Fin T),
          gammaMat F supplyOf T n r t * (a * (x n).1 t) =
            a * (gammaMat F supplyOf T n r t * (x n).1 t) := fun _ _ ↦ by ring
      have hmul2 : ∀ (n : Fin N) (t : Fin T),
          gammaMat F supplyOf T n r t * (b * (y n).1 t) =
            b * (gammaMat F supplyOf T n r t * (y n).1 t) := fun _ _ ↦ by ring
      have hmul3 : ∀ (n : Fin N) (t : Fin T),
          xiMat F supplyOf T n r t * (a * (x n).2 t) =
            a * (xiMat F supplyOf T n r t * (x n).2 t) := fun _ _ ↦ by ring
      have hmul4 : ∀ (n : Fin N) (t : Fin T),
          xiMat F supplyOf T n r t * (b * (y n).2 t) =
            b * (xiMat F supplyOf T n r t * (y n).2 t) := fun _ _ ↦ by ring
      simp_rw [hmul1, hmul2, hmul3, hmul4]
      linarith
    simp only [smul_eq_mul, hlin, le_refl]
  obtain ⟨p₀, q₀, hF₀, hV₀⟩ := (hasP1Slater_iff F supplyOf T ev Δ v0 pBase qBase vMin vMax).mp hsl
  have hSlater : TauCeti.HasSlaterCondition C g :=
    TauCeti.hasSlaterCondition_iff.mpr
      ⟨fun n ↦ (p₀ n, q₀ n), fun n _ ↦ hF₀ n, fun r ↦ sub_lt_zero.mpr (hV₀ r)⟩
  let xBar : E_N := fun n ↦ (pStar n, qStar n)
  have hxBar_g : ∀ r : VoltBoundIdx F T, g r xBar ≤ 0 := fun r ↦
    sub_nonpos.mpr (hpqStar_volt r)
  have hxBar_feas : xBar ∈ TauCeti.ineqFeasibleSet C g :=
    TauCeti.mem_ineqFeasibleSet_iff.mpr ⟨fun n _ ↦ hpqStar_ev n, hxBar_g⟩
  have hxBar_min : IsMinOn f₀ (TauCeti.ineqFeasibleSet C g) xBar := fun x hx ↦ by
    obtain ⟨hxC, hxg⟩ := TauCeti.mem_ineqFeasibleSet_iff.mp hx
    simpa only [Set.mem_ofPred_eq, f₀, xBar, p1Objective_apply] using
      hpqStar_min (fun n ↦ (x n).1) (fun n ↦ (x n).2)
        ((isP1Feasible_iff F supplyOf T ev Δ v0 pBase qBase vMin vMax _ _).mpr
          ⟨fun n ↦ hxC n trivial, fun r ↦ sub_nonpos.mp (hxg r)⟩)
  obtain ⟨lamVec, hSaddle⟩ := TauCeti.exists_isLagrangianSaddleOn_of_hasSlaterCondition
    hC hf₀ hg hSlater hxBar_feas hxBar_min
  obtain ⟨_, hlam_nn, hcompl, hmin_L⟩ :=
    (TauCeti.isLagrangianSaddleOn_iff_feasible_compl (C := C) (f₀ := f₀) (g := g)
      (xBar := xBar) (lamBar := lamVec)).1 hSaddle
  let lamStar : DualVec F T := WithLp.toLp 2 lamVec
  let sStar : Fin N → VoltBoundIdx F T → ℝ := fun n r ↦
    if n = (0 : Fin N) then -g r xBar else 0
  let uStar : Fin N → EVAdmmVar F T := fun n ↦ ((pStar n, qStar n), sStar n)
  let wDual : DualVec F T := voltSlackDualVec F T v0 pBase qBase vMin vMax
  let nuStar : Fin N → DualVec F T := fun n ↦
    psiDualVec F supplyOf T n (uStar n) - (1 / (N : ℝ)) • wDual
  have huStar_mem : ∀ n : Fin N, uStar n ∈ admmLocalSet F T (ev n) Δ := fun n ↦
    (mem_admmLocalSet_iff _ _ _ _).mpr ⟨hpqStar_ev n, (mem_slackCone_iff _ _).mpr fun r ↦ by
      dsimp only [uStar, sStar]; split_ifs
      · exact neg_nonneg.mpr (hxBar_g r)
      · exact le_rfl⟩
  have huStar_eq : ∑ n : Fin N, psiOp F supplyOf T n (uStar n) =
      voltSlackRhs F T v0 pBase qBase vMin vMax := by
    ext r
    have hs : ∑ n : Fin N, sStar n r = -g r xBar := by
      simp only [sStar]
      rw [Finset.sum_eq_single (0 : Fin N)]
      · simp
      · intro n _ hn; simp [hn]
      · intro h0; exact absurd (Finset.mem_univ (0 : Fin N)) h0
    simp only [Finset.sum_apply, psiOp_apply, Pi.add_apply, Finset.sum_add_distrib]
    dsimp only [uStar]
    rw [hs]
    dsimp only [g, xBar, wVec]
    simp only [Finset.sum_apply, Pi.add_apply, Finset.sum_add_distrib]
    ring
  have huStar_feas : IsP2Feasible F supplyOf T ev Δ v0 pBase qBase vMin vMax uStar :=
    (isP2Feasible_iff F supplyOf T ev Δ v0 pBase qBase vMin vMax uStar).mpr
      ⟨huStar_mem, huStar_eq⟩
  have huStar_opt : IsP2Optimal F supplyOf T ev Δ v0 pBase qBase vMin vMax price uStar := by
    refine (isP2Optimal_iff F supplyOf T ev Δ v0 pBase qBase vMin vMax price uStar).mpr
      ⟨huStar_feas, fun u hu_eq ↦ ?_⟩
    by_cases hu_mem : ∀ n : Fin N, u n ∈ admmLocalSet F T (ev n) Δ
    · have hp1 := p1Feasible_of_p2Feasible F supplyOf T ev Δ v0 pBase qBase vMin vMax
        ((isP2Feasible_iff F supplyOf T ev Δ v0 pBase qBase vMin vMax u).mpr ⟨hu_mem, hu_eq⟩)
      rw [sum_admmLocalObj_of_feasible huStar_mem, sum_admmLocalObj_of_feasible hu_mem,
        EReal.coe_le_coe_iff]
      exact hpqStar_min (fun n ↦ (u n).1.1) (fun n ↦ (u n).1.2) hp1
    · push Not at hu_mem
      obtain ⟨n₀, hn₀⟩ := hu_mem
      have htop : ∑ n : Fin N, admmLocalObj F T (ev n) Δ price (u n) = ⊤ :=
        ereal_finset_sum_eq_top_of_mem Finset.univ _
          (fun n _ ↦ admmLocalObj_ne_bot F T (ev n) Δ price (u n))
          (Finset.mem_univ n₀) (admmLocalObj_of_notMem hn₀)
      rw [htop]; exact le_top
  have hnu_sum : ∑ n : Fin N, nuStar n = 0 := by
    ext r
    have hpsi_sum : ∑ n : Fin N, (psiDualVec F supplyOf T n (uStar n)).ofLp r = wVec r := by
      simpa only [psiDualVec_apply, Finset.sum_apply] using congrFun huStar_eq r
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    simp only [nuStar, WithLp.ofLp_sum, Finset.sum_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, PiLp.zero_apply, wDual, voltSlackDualVec_apply]
    rw [hpsi_sum]
    dsimp only [wVec]
    field_simp [hN_ne]; ring
  have hs_inner : ∀ n : Fin N, ⟪lamStar, WithLp.toLp 2 (sStar n)⟫_ℝ = 0 := fun n ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    dsimp only [sStar]; split_ifs
    · have hcr := hcompl r
      change lamVec r * g r xBar = 0 at hcr
      change (-g r xBar) * lamVec r = 0
      linarith
    · simp
  have hlocal_min : ∀ (n : Fin N) (p q : Fin T → ℝ),
      (p, q) ∈ evFeasibleSet T (ev n) Δ →
      evOperationCost T (ev n) Δ price (pStar n) +
        ⟪lamStar, WithLp.toLp 2 (gammaMat F supplyOf T n *ᵥ pStar n +
          xiMat F supplyOf T n *ᵥ qStar n)⟫_ℝ ≤
      evOperationCost T (ev n) Δ price p +
        ⟪lamStar, WithLp.toLp 2 (gammaMat F supplyOf T n *ᵥ p +
          xiMat F supplyOf T n *ᵥ q)⟫_ℝ := fun n p q hpq ↦ by
    let x' : E_N := Function.update xBar n (p, q)
    have hx'_C : x' ∈ C := fun m _ ↦ by
      by_cases hm : m = n
      · subst hm; simp [x', hpq]
      · simp [x', hm, xBar, hpqStar_ev m]
    have hle := hmin_L x' hx'_C
    simp only [TauCeti.ineqLagrangian_def, hcompl, Finset.sum_const_zero, add_zero] at hle
    have hf₀_diff : f₀ x' - f₀ xBar =
        evOperationCost T (ev n) Δ price p - evOperationCost T (ev n) Δ price (pStar n) := by
      simp only [f₀]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ n)]
      have hrest : ∑ m ∈ Finset.univ.erase n, evOperationCost T (ev m) Δ price (x' m).1 =
          ∑ m ∈ Finset.univ.erase n, evOperationCost T (ev m) Δ price (xBar m).1 :=
        Finset.sum_congr rfl fun m hm ↦ by simp [x', Finset.ne_of_mem_erase hm]
      rw [hrest]; simp only [x', xBar, Function.update_self]; ring
    have hg_diff : ∀ r : VoltBoundIdx F T, g r x' - g r xBar =
        ((gammaMat F supplyOf T n *ᵥ p + xiMat F supplyOf T n *ᵥ q) r) -
          ((gammaMat F supplyOf T n *ᵥ pStar n + xiMat F supplyOf T n *ᵥ qStar n) r) := fun r ↦ by
      simp only [g, Finset.sum_apply, Pi.add_apply]
      have hs1 := Finset.add_sum_erase Finset.univ
        (fun m ↦ (gammaMat F supplyOf T m *ᵥ (x' m).1) r + (xiMat F supplyOf T m *ᵥ (x' m).2) r)
        (Finset.mem_univ n)
      have hs2 := Finset.add_sum_erase Finset.univ
        (fun m ↦ (gammaMat F supplyOf T m *ᵥ (xBar m).1) r + (xiMat F supplyOf T m *ᵥ (xBar m).2) r)
        (Finset.mem_univ n)
      have hrest : ∑ m ∈ Finset.univ.erase n,
          ((gammaMat F supplyOf T m *ᵥ (x' m).1) r + (xiMat F supplyOf T m *ᵥ (x' m).2) r) =
          ∑ m ∈ Finset.univ.erase n,
            ((gammaMat F supplyOf T m *ᵥ (xBar m).1) r +
              (xiMat F supplyOf T m *ᵥ (xBar m).2) r) :=
        Finset.sum_congr rfl fun m hm ↦ by simp [x', Finset.ne_of_mem_erase hm]
      rw [← hs1, ← hs2, hrest]; simp only [x', xBar, Function.update_self]; ring
    have hlam_diff : ∑ r : VoltBoundIdx F T, lamVec r * g r x' =
        ∑ r : VoltBoundIdx F T, lamVec r * (g r x' - g r xBar) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      conv_rhs => rw [mul_sub, hcompl r, sub_zero]
    rw [hlam_diff] at hle
    have hinner_diff : ∑ r : VoltBoundIdx F T, lamVec r * (g r x' - g r xBar) =
        ⟪lamStar, WithLp.toLp 2 (gammaMat F supplyOf T n *ᵥ p +
          xiMat F supplyOf T n *ᵥ q)⟫_ℝ -
        ⟪lamStar, WithLp.toLp 2 (gammaMat F supplyOf T n *ᵥ pStar n +
          xiMat F supplyOf T n *ᵥ qStar n)⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hg_diff r]; dsimp only [lamStar]; simp only [Pi.add_apply]; ring
    linarith [hf₀_diff, hinner_diff]
  have hphi_val : ∀ n : Fin N, dualPhi F supplyOf T ev Δ price n lamStar =
      ((-evOperationCost T (ev n) Δ price (pStar n) -
        ⟪lamStar, psiDualVec F supplyOf T n (uStar n)⟫_ℝ : ℝ) : EReal) := fun n ↦ by
    have hpsi_split : ⟪lamStar, psiDualVec F supplyOf T n (uStar n)⟫_ℝ =
        ⟪lamStar, WithLp.toLp 2 (gammaMat F supplyOf T n *ᵥ pStar n +
          xiMat F supplyOf T n *ᵥ qStar n)⟫_ℝ := by
      have hs0 := hs_inner n
      simp only [PiLp.inner_apply, psiDualVec_apply, psiOp_apply, Pi.add_apply,
        RCLike.inner_apply, conj_trivial] at hs0 ⊢
      have hsplit : ∀ r : VoltBoundIdx F T,
          ((gammaMat F supplyOf T n *ᵥ pStar n) r + (xiMat F supplyOf T n *ᵥ qStar n) r +
            sStar n r) * lamVec r =
          ((gammaMat F supplyOf T n *ᵥ pStar n) r + (xiMat F supplyOf T n *ᵥ qStar n) r) *
            lamVec r + sStar n r * lamVec r := fun r ↦ by ring
      simp only [lamStar, uStar] at hs0 ⊢
      simp_rw [hsplit, Finset.sum_add_distrib]
      linarith
    refine le_antisymm ?_
      (le_dualPhi_of_mem F supplyOf T ev Δ price n lamStar (huStar_mem n))
    rw [dualPhi_le_iff]
    rintro ⟨⟨p, q⟩, s⟩ hu_mem
    obtain ⟨hpq, hs'⟩ := (mem_admmLocalSet_iff F T (ev n) Δ).mp hu_mem
    have hs := (mem_slackCone_iff F T).mp hs'
    rw [EReal.coe_le_coe_iff]
    have hs_nn : 0 ≤ ⟪lamStar, WithLp.toLp 2 s⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (hs r) (hlam_nn r)
    have hsplit : ⟪lamStar, psiDualVec F supplyOf T n ((p, q), s)⟫_ℝ =
        ⟪lamStar, WithLp.toLp 2 (gammaMat F supplyOf T n *ᵥ p + xiMat F supplyOf T n *ᵥ q)⟫_ℝ +
          ⟪lamStar, WithLp.toLp 2 s⟫_ℝ := by
      simp only [PiLp.inner_apply, psiDualVec_apply, psiOp_apply, Pi.add_apply, RCLike.inner_apply,
        conj_trivial, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    have hl := hlocal_min n p q hpq
    change -evOperationCost T (ev n) Δ price p -
        ⟪lamStar, psiDualVec F supplyOf T n ((p, q), s)⟫_ℝ ≤
      -evOperationCost T (ev n) Δ price (pStar n) -
        ⟪lamStar, psiDualVec F supplyOf T n (uStar n)⟫_ℝ
    linarith [hpsi_split, hsplit, hs_nn]
  have hkkt : Optimization.IsConsensusKKT
      (dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price) lamStar nuStar := by
    rw [Optimization.isConsensusKKT_iff]
    refine ⟨hnu_sum, fun n ↦ ?_⟩
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨dualNodeObj_ne_bot F supplyOf T ev Δ v0 pBase qBase vMin vMax price n
      ⟨(pStar n, qStar n), hpqStar_ev n⟩ lamStar, ?_, fun z ↦ ?_⟩
    · rw [dualNodeObj_apply, hphi_val n, ← EReal.coe_add]; exact EReal.coe_ne_top _
    · have hle_z := le_dualPhi_of_mem F supplyOf T ev Δ price n z (huStar_mem n)
      have hterm := add_le_add hle_z
        (le_refl (((1 / (N : ℝ)) * ⟪z, wDual⟫_ℝ : ℝ) : EReal))
      rw [← dualNodeObj_apply] at hterm
      refine le_trans ?_ hterm
      rw [dualNodeObj_apply, hphi_val n, innerₗ_apply_apply, ← EReal.coe_add, ← EReal.coe_add,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      simp only [nuStar, inner_neg_right, inner_sub_right, inner_smul_right,
        inner_sub_left, real_inner_comm]
      dsimp only [wDual, uStar]
      linarith
  have hstrong : ∑ n : Fin N,
      dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price n lamStar =
      ((-p1Objective T ev Δ price pStar : ℝ) : EReal) := by
    have hterm : ∀ n : Fin N,
        dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price n lamStar =
        ((-evOperationCost T (ev n) Δ price (pStar n) -
          ⟪lamStar, psiDualVec F supplyOf T n (uStar n)⟫_ℝ +
          (1 / (N : ℝ)) * ⟪lamStar, wDual⟫_ℝ : ℝ) : EReal) := fun n ↦ by
      rw [dualNodeObj_apply, hphi_val n, ← EReal.coe_add]
    simp_rw [hterm, ← EReal.coe_finsetSum, p1Objective_apply]
    congr 1
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hpsi_sum : ∑ n : Fin N, ⟪lamStar, psiDualVec F supplyOf T n (uStar n)⟫_ℝ =
        ⟪lamStar, wDual⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.sum_mul]
      have hr : ∑ n : Fin N, (psiDualVec F supplyOf T n (uStar n)).ofLp r = wDual.ofLp r := by
        simpa only [psiDualVec_apply, Finset.sum_apply, wDual, voltSlackDualVec_apply] using
          congrFun huStar_eq r
      rw [hr]
    rw [hpsi_sum]
    field_simp [hN_ne]; ring
  exact ⟨pStar, qStar, uStar, lamStar, nuStar,
    hpqStar, huStar_opt, hlam_nn, hkkt, hkkt.isConsensusMin, hstrong⟩

/-- **Repaired Strong Duality & Consensus KKT Attainment** (with `(P3)` optimality under
Assumption 1 `G.Connected`). -/
theorem exists_isConsensusKKT_of_hasP1Slater {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) {N : ℕ} [NeZero N] (supplyOf : Fin N → F.SupplyPoint) (T : ℕ)
    (ev : Fin N → EVCharger) (Δ v0 : ℝ) (pBase qBase : Fin T → F.SupplyPoint → ℝ)
    (vMin vMax : F.SupplyPoint → ℝ) (price : Fin T → ℝ) (G : SimpleGraph (Fin N))
    (hconn : G.Connected) (hreg : ∀ n : Fin N, 0 ≤ (ev n).regCoeff)
    (hsl : HasP1Slater F supplyOf T ev Δ v0 pBase qBase vMin vMax) :
    ∃ (pStar qStar : Fin N → Fin T → ℝ) (uStar : Fin N → EVAdmmVar F T)
      (lamStar : DualVec F T) (nuStar : Fin N → DualVec F T),
      IsP1Optimal F supplyOf T ev Δ v0 pBase qBase vMin vMax price pStar qStar ∧
      IsP2Optimal F supplyOf T ev Δ v0 pBase qBase vMin vMax price uStar ∧
      (∀ r : VoltBoundIdx F T, 0 ≤ lamStar.ofLp r) ∧
      Optimization.IsConsensusKKT
        (dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price) lamStar nuStar ∧
      (∑ n : Fin N, dualNodeObj F supplyOf T ev Δ v0 pBase qBase vMin vMax price n lamStar =
        ((-p1Objective T ev Δ price pStar : ℝ) : EReal)) ∧
      IsP3Optimal F supplyOf T ev Δ v0 pBase qBase vMin vMax price G
        (fun _ ↦ lamStar) (fun _ _ ↦ lamStar) := by
  obtain ⟨pStar, qStar, uStar, lamStar, nuStar, hpq, hu, hlam, hkkt, hmin, hstrong⟩ :=
    exists_consensusKKT_of_hasP1Slater F supplyOf T ev Δ v0 pBase qBase vMin vMax price hreg hsl
  obtain ⟨betaStar, hp3⟩ :=
    (isP3Optimal_iff_isConsensusMin F supplyOf T ev Δ v0 pBase qBase vMin vMax price hconn
      (fun _ ↦ lamStar)).mpr ⟨lamStar, fun _ ↦ rfl, hmin⟩
  have hp3' : IsP3Optimal F supplyOf T ev Δ v0 pBase qBase vMin vMax price G
      (fun _ ↦ lamStar) (fun _ _ ↦ lamStar) := by
    refine (isP3Optimal_iff F supplyOf T ev Δ v0 pBase qBase vMin vMax price G _ _).mpr
      ⟨(isP3Feasible_iff G _ _).mpr fun _ _ _ ↦ ⟨rfl, rfl⟩, fun lam beta hbeta ↦ ?_⟩
    exact ((isP3Optimal_iff F supplyOf T ev Δ v0 pBase qBase vMin vMax price G _ _).mp hp3).2
      lam beta hbeta
  exact ⟨pStar, qStar, uStar, lamStar, nuStar, hpq, hu, hlam, hkkt, hstrong, hp3'⟩

end SlaterStrongDuality

end Papers.arxiv_2207_12664
