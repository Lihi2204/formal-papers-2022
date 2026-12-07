module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Kuruzov, Mohammad Alkousa, Fedor
   Stonyakin, Alexander Gasnikov, "Gradient-Type Methods For Decentralized Optimization Problems
   With Polyak-{\L}ojasiewicz Condition Over Time-Varying Networks", arXiv:2210.03810 (v2),
   https://arxiv.org/abs/2210.03810. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_03810.Consensus
public import Papers.arxiv_2210_03810.Defs
public import Papers.arxiv_2210_03810.MinimizationDet
public import Papers.arxiv_2210_03810.Oracles
public import Papers.arxiv_2210_03810.SaddleEnvelope

/-!
# Deterministic Decentralized Multi-Step Gradient Descent Ascent (MGDA)

Formalizes the consensus saddle-point reformulation, deterministic Multi-step Gradient Descent
Ascent (MGDA) over time-varying networks with global communication clock, inner and outer gradient
inexactness analyses, explicit a-priori consensus and gap drift bounds, the main deterministic
complexity theorem, gradient and communication count identities, and concrete counterexamples on
genuine carriers under standard Lean axioms for Kuruzov–Alkousa–Stonyakin–Gasnikov
(`arXiv:2210.03810v2`).

## Main declarations

* **Consensus saddle reformulation**: `stackedSaddle_consensusLift`, `stackedSaddle_consensusProj`,
  `netAvg_stackedGradX_consensusLift`, `netAvg_stackedGradY_consensusLift`,
  `netAvg_stackedGradX_consensusProj`, `netAvg_stackedGradY_consensusProj`,
  `sSup_stackedSaddle_consensusSubspace_eq`, `sInf_primalEnvelope_consensusSubspace_eq`.
* **MGDA recurrence and global communication clock**: `IsMixingMatrixSeq.shift`, `mgdaInnerDet`,
  `mgdaInnerDet_eq_dgdConsensus`, `mgdaOuterClock`, `mgdaOuterClock_const`, `mgdaIterDet`,
  `mgdaFinalDualDet`, `mgdaOuterGradCount`, `mgdaInnerGradCount`,
  `mgdaTotalClockWithPolish_const`.
* **Saddle parameters, error bounds, and main deterministic convergence theorem**:
  `saddleEnvelopeLip`, `saddleStackedLipX`, `saddleStackedLipY`, `detSaddleDeltaY`,
  `detSaddleDeltaX`, `detInnerGapBound`, `detInnerOptGradBound`, `detInnerConsensusBound`,
  `detOuterConsensusBoundSqrt`, `detOuterConsensusBound`, `mgdaInnerDet_guarantee`,
  `norm_netAvg_gradX_sub_primalEnvelopeGrad_le`, `theorem_main_theorem_sp_det`.
* **Verified counterexamples**: `paperDetSaddleDeltaX`, `erratum3_counterexample_det_deltaX`,
  `erratum3_counterexample_initial_inner_gap`, `erratum3_counterexample_missing_final_inner_loop`.

## Source correspondence

Read against `main.tex` (`arXiv:2210.03810v2`, Sections 1 and 2.5):

* `\label{base_saddle_point_problem_G}`, `\label{base_big_x_problem}` (lines 204–212):
  `stackedSaddle_consensusLift`, `stackedSaddle_consensusProj`,
  `sSup_stackedSaddle_consensusSubspace_eq`, `sInf_primalEnvelope_consensusSubspace_eq`.
* `\label{alg:base_alg_sp}` (lines 570–587): `mgdaInnerDet`, `mgdaOuterClock`, `mgdaIterDet`,
  `mgdaFinalDualDet`.
* `\label{sdfghh}`, `\label{D_x^y_est}`, `\label{1hhg0}` (lines 604–655): `detSaddleDeltaY`,
  `detSaddleDeltaX`, `mgdaInnerDet_guarantee`, `norm_netAvg_gradX_sub_primalEnvelopeGrad_le`,
  `detInnerGapBound`, `detInnerOptGradBound`, `detInnerConsensusBound`, `detOuterConsensusBound`.
* `\label{theorem:main_theorem_sp}`, `\label{quality_sp1}`, `\label{quality_sp2}` (lines 659–679):
  `theorem_main_theorem_sp_det`.
* Remarks 2–3 (lines 681–695): `mgdaOuterGradCount`, `mgdaInnerGradCount`,
  `mgdaOuterClock_const`.

## Formalization notes

* **Erratum 3 (Deterministic saddle-point analysis in Section 2.5)**:
  1. The outer gradient error `paperDetSaddleDeltaX` (lines 649, 661) omits `2 * √n` factors on
     the `εy` and `Δy` terms when lifting quadratic growth to `NetSpace n Ey`
     (`erratum3_counterexample_det_deltaX`).
  2. Defining `Ny` from `f(x̄^0) - φ(x̄^0, ȳ^0)` alone (line 669) yields `Ny = 0` when `ȳ^0`
     maximizes `φ(x̄^0, ·)` (`erratum3_counterexample_initial_inner_gap`); `detInnerGapBound`
     supplies a uniform a-priori bound over all outer steps.
  3. Returning `(X^{Nx}, Y^{Nx})` directly from Algorithm 3 (line 585) evaluates `Y^{Nx}` at
     `X^{Nx - 1}` rather than `X^{Nx}`, violating `\label{quality_sp2}`
     (`erratum3_counterexample_missing_final_inner_loop`); `mgdaFinalDualDet` adds a final inner
     ascent loop at `X^{Nx}`.
-/

public section

open Finset Metric Set
open scoped BigOperators Matrix RealInnerProductSpace

namespace Papers.arxiv_2210_03810

/-! ### 1. Consensus Saddle-Point Reformulation Bridges -/

section ConsensusSaddleReformulation

section BasicBridges
variable {n : ℕ} {Ex Ey : Type*}

/-- Stacked saddle payoff on replicated consensus states equals `(n : ℝ) * sumSaddle φ x y`. -/
theorem stackedSaddle_consensusLift [NeZero n] (φ : Fin n → Ex → Ey → ℝ) (x : Ex) (y : Ey) :
    stackedSaddle φ (consensusLift n x) (consensusLift n y) = (n : ℝ) * sumSaddle φ x y := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [stackedSaddle_apply, sumSaddle_apply]; simp only [consensusLift_apply]
  rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]

/-- Stacked saddle payoff on consensus-projected states equals `(n : ℝ) * sumSaddle φ x̄ ȳ`. -/
theorem stackedSaddle_consensusProj [NeZero n] [AddCommMonoid Ex] [Module ℝ Ex]
    [AddCommMonoid Ey] [Module ℝ Ey] (φ : Fin n → Ex → Ey → ℝ) (X : NetSpace n Ex)
    (Y : NetSpace n Ey) : stackedSaddle φ (consensusProj X) (consensusProj Y) =
      (n : ℝ) * sumSaddle φ (netAvg X) (netAvg Y) := by
  rw [consensusProj_def, consensusProj_def, stackedSaddle_consensusLift]

/-- Network average of `stackedGradX` on consensus lifts equals `sumGradX`. -/
@[simp, grind =] theorem netAvg_stackedGradX_consensusLift [NormedAddCommGroup Ex]
    [InnerProductSpace ℝ Ex] (gx : Fin n → Ex → Ey → Ex) (x : Ex) (y : Ey) :
    netAvg (stackedGradX gx (consensusLift n x) (consensusLift n y)) = sumGradX gx x y := by
  rw [netAvg_def, sumGradX_apply]; simp only [stackedGradX_apply, consensusLift_apply]

/-- Network average of `stackedGradY` on consensus lifts equals `sumGradY`. -/
@[simp, grind =] theorem netAvg_stackedGradY_consensusLift [NormedAddCommGroup Ey]
    [InnerProductSpace ℝ Ey] (gy : Fin n → Ex → Ey → Ey) (x : Ex) (y : Ey) :
    netAvg (stackedGradY gy (consensusLift n x) (consensusLift n y)) = sumGradY gy x y := by
  rw [netAvg_def, sumGradY_apply]; simp only [stackedGradY_apply, consensusLift_apply]

/-- Network average of `stackedGradX` on consensus projections equals `sumGradX`. -/
@[simp, grind =] theorem netAvg_stackedGradX_consensusProj [NormedAddCommGroup Ex]
    [InnerProductSpace ℝ Ex] [AddCommMonoid Ey] [Module ℝ Ey] (gx : Fin n → Ex → Ey → Ex)
    (X : NetSpace n Ex) (Y : NetSpace n Ey) :
    netAvg (stackedGradX gx (consensusProj X) (consensusProj Y)) =
      sumGradX gx (netAvg X) (netAvg Y) := by
  rw [consensusProj_def, consensusProj_def, netAvg_stackedGradX_consensusLift]

/-- Network average of `stackedGradY` on consensus projections equals `sumGradY`. -/
@[simp, grind =] theorem netAvg_stackedGradY_consensusProj [AddCommMonoid Ex] [Module ℝ Ex]
    [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] (gy : Fin n → Ex → Ey → Ey)
    (X : NetSpace n Ex) (Y : NetSpace n Ey) :
    netAvg (stackedGradY gy (consensusProj X) (consensusProj Y)) =
      sumGradY gy (netAvg X) (netAvg Y) := by
  rw [consensusProj_def, consensusProj_def, netAvg_stackedGradY_consensusLift]
end BasicBridges

section SupInfBridges
variable {n : ℕ} [NeZero n] {Ex Ey : Type*} [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex]
  [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey]

/-- Maximizing `stackedSaddle φ X Y` over `Y ∈ consensusSubspace n Ey` at any
`X ∈ consensusSubspace n Ex` reproduces `(n : ℝ) * primalEnvelope (sumSaddle φ) (netAvg X)`. -/
theorem sSup_stackedSaddle_consensusSubspace_eq {μx μy : ℝ} {φ : Fin n → Ex → Ey → ℝ}
    {gx : Fin n → Ex → Ey → Ex} {gy : Fin n → Ex → Ey → Ey}
    (hPL : IsTwoSidedPL μx μy (sumSaddle φ) (sumGradX gx) (sumGradY gy))
    {X : NetSpace n Ex} (hX : X ∈ consensusSubspace n Ex) :
    sSup ((fun Y ↦ stackedSaddle φ X Y) '' (consensusSubspace n Ey : Set (NetSpace n Ey))) =
      (n : ℝ) * primalEnvelope (sumSaddle φ) (netAvg X) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hX_eq : X = consensusLift n (netAvg X) := by
    rw [← consensusProj_def, mem_consensusSubspace_iff.mp hX]
  have himg : (fun Y ↦ stackedSaddle φ X Y) '' (consensusSubspace n Ey : Set (NetSpace n Ey)) =
      Set.range (fun y : Ey ↦ (n : ℝ) * sumSaddle φ (netAvg X) y) := by
    ext r; constructor
    · rintro ⟨Y, hY, rfl⟩; obtain ⟨y, rfl⟩ := mem_consensusSubspace_iff_exists.mp hY
      exact ⟨y, by dsimp only; conv_rhs => rw [hX_eq]; rw [stackedSaddle_consensusLift]⟩
    · rintro ⟨y, rfl⟩; refine ⟨consensusLift n y, consensusLift_mem_consensusSubspace y, ?_⟩
      dsimp only; conv_lhs => rw [hX_eq]; rw [stackedSaddle_consensusLift]
  rw [himg, primalEnvelope_def]
  have hbdd := hPL.bddAbove_range_snd (netAvg X)
  have hbdd' : BddAbove (Set.range (fun y : Ey ↦ (n : ℝ) * sumSaddle φ (netAvg X) y)) :=
    let ⟨M, hM⟩ := hbdd
    ⟨(n : ℝ) * M, by rintro _ ⟨y, rfl⟩; exact mul_le_mul_of_nonneg_left (hM ⟨y, rfl⟩) hn_pos.le⟩
  refine le_antisymm (csSup_le (Set.range_nonempty _) fun _ ⟨y, hy⟩ ↦
      hy ▸ mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨y, rfl⟩) hn_pos.le) ?_
  rw [← le_div_iff₀' hn_pos]; refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨y, rfl⟩; rw [le_div_iff₀' hn_pos]; exact le_csSup hbdd' ⟨y, rfl⟩

/-- Minimizing `(n : ℝ) * primalEnvelope (sumSaddle φ) (netAvg X)` over
`X ∈ consensusSubspace n Ex` equals `(n : ℝ) * sInf (Set.range (primalEnvelope (sumSaddle φ)))`. -/
theorem sInf_primalEnvelope_consensusSubspace_eq {μx μy : ℝ} {φ : Fin n → Ex → Ey → ℝ}
    {gx : Fin n → Ex → Ey → Ex} {gy : Fin n → Ex → Ey → Ey}
    (hPL : IsTwoSidedPL μx μy (sumSaddle φ) (sumGradX gx) (sumGradY gy)) :
    sInf ((fun X ↦ (n : ℝ) * primalEnvelope (sumSaddle φ) (netAvg X)) ''
        (consensusSubspace n Ex : Set (NetSpace n Ex))) =
      (n : ℝ) * sInf (Set.range (primalEnvelope (sumSaddle φ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have himg : (fun X ↦ (n : ℝ) * primalEnvelope (sumSaddle φ) (netAvg X)) ''
      (consensusSubspace n Ex : Set (NetSpace n Ex)) =
      Set.range (fun x : Ex ↦ (n : ℝ) * primalEnvelope (sumSaddle φ) x) := by
    ext r; constructor
    · rintro ⟨X, _, rfl⟩; exact ⟨netAvg X, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨consensusLift n x, consensusLift_mem_consensusSubspace x, by simp⟩
  rw [himg]
  have hbdd := bddBelow_range_primalEnvelope hPL
  have hbdd' : BddBelow (Set.range (fun x : Ex ↦ (n : ℝ) * primalEnvelope (sumSaddle φ) x)) :=
    let ⟨m, hm⟩ := hbdd
    ⟨(n : ℝ) * m, by rintro _ ⟨x, rfl⟩; exact mul_le_mul_of_nonneg_left (hm ⟨x, rfl⟩) hn_pos.le⟩
  refine le_antisymm ?_ (le_csInf (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦
    hx ▸ mul_le_mul_of_nonneg_left (csInf_le hbdd ⟨x, rfl⟩) hn_pos.le)
  rw [← div_le_iff₀' hn_pos]; refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩; rw [div_le_iff₀' hn_pos]; exact csInf_le hbdd' ⟨x, rfl⟩
end SupInfBridges
end ConsensusSaddleReformulation

/-! ### 2. Multi-Step Gradient Descent Ascent (MGDA) and Global Communication Clock -/

section MGDAAlgorithm

private lemma transitionProd_shift {n : ℕ} (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (t₀ s d : ℕ) :
    Matrix.transitionProd (fun t ↦ W (t₀ + t)) s d = Matrix.transitionProd W (t₀ + s) d := by
  induction d with
  | zero => simp
  | succ d ih => rw [Matrix.transitionProd_succ, Matrix.transitionProd_succ, ih, Nat.add_assoc]

/-- Time-shifting a mixing matrix sequence by `t₀` preserves `IsMixingMatrixSeq`. -/
theorem IsMixingMatrixSeq.shift {n : ℕ} {G : ℕ → SimpleGraph (Fin n)}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {τ : ℕ} {lam : ℝ} (hW : IsMixingMatrixSeq G W τ lam)
    (t₀ : ℕ) : IsMixingMatrixSeq (fun t ↦ G (t₀ + t)) (fun t ↦ W (t₀ + t)) τ lam := by
  refine ⟨hW.tau_pos, hW.lam_pos, hW.lam_lt_one,
    fun k i j hij hnadj ↦ hW.zero_of_not_adj (t₀ + k) hij hnadj,
    fun k ↦ hW.mulVec_one (t₀ + k), fun k ↦ hW.one_vecMul (t₀ + k), fun k hk x ↦ ?_⟩
  have hwin : windowProd (fun t ↦ W (t₀ + t)) k τ = windowProd W (t₀ + k) τ := by
    rw [windowProd_def, windowProd_def, transitionProd_shift]; congr 1; omega
  rw [hwin]; exact hW.norm_windowProd_sub_consensusProj_real_le (by omega) x

private lemma consensusRun_shift {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (t₀ s T : ℕ) (Z : NetSpace n E) :
    consensusRun (fun t ↦ W (t₀ + t)) s T Z = consensusRun W (t₀ + s) T Z := by
  induction T with
  | zero => rfl
  | succ T ih => ext i; simp only [consensusRun_succ_apply, ih, Nat.add_assoc]

/-- Outer communication clock accumulating consensus rounds before outer iteration `k`. -/
def mgdaOuterClock (Ny : ℕ) (Tx : ℕ → ℕ) (Ty : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => mgdaOuterClock Ny Tx Ty k + commClock (Ty k) Ny + Tx k

/-- Initial value of `mgdaOuterClock`. -/
@[simp, grind =] theorem mgdaOuterClock_zero (Ny : ℕ) (Tx : ℕ → ℕ) (Ty : ℕ → ℕ → ℕ) :
    mgdaOuterClock Ny Tx Ty 0 = 0 := by rfl
/-- Step recurrence of `mgdaOuterClock`. -/
@[simp, grind =] theorem mgdaOuterClock_succ (Ny : ℕ) (Tx : ℕ → ℕ) (Ty : ℕ → ℕ → ℕ) (k : ℕ) :
    mgdaOuterClock Ny Tx Ty (k + 1) = mgdaOuterClock Ny Tx Ty k + commClock (Ty k) Ny + Tx k := by
  rfl
/-- Defining recurrence characterization of `mgdaOuterClock`. -/
theorem mgdaOuterClock_def (Ny : ℕ) (Tx : ℕ → ℕ) (Ty : ℕ → ℕ → ℕ) (k : ℕ) :
    mgdaOuterClock Ny Tx Ty k = Nat.casesOn k 0
      (fun m ↦ mgdaOuterClock Ny Tx Ty m + commClock (Ty m) Ny + Tx m) := by cases k <;> rfl

/-- Under constant communication schedules `T_x` and `T_y`, total loop communication rounds over
`Nx` outer and `Ny` inner steps equal `Nx * T_x + Nx * Ny * T_y`. -/
@[simp] theorem mgdaOuterClock_const (Ny T_x T_y Nx : ℕ) :
    mgdaOuterClock Ny (fun _ ↦ T_x) (fun _ _ ↦ T_y) Nx = Nx * T_x + Nx * Ny * T_y := by
  induction Nx with
  | zero => simp
  | succ k ih => rw [mgdaOuterClock_succ, ih, commClock_const]; ring

/-- Total outer gradient evaluations performed at each node during `Nx` outer iterations. -/
def mgdaOuterGradCount (Nx : ℕ) : ℕ := Nx
/-- Evaluation identity for `mgdaOuterGradCount`. -/
@[simp, grind =] theorem mgdaOuterGradCount_apply (Nx : ℕ) : mgdaOuterGradCount Nx = Nx := by rfl

/-- Total inner gradient evaluations at each node over `Nx` outer and `Ny` inner steps. -/
def mgdaInnerGradCount (Nx Ny : ℕ) : ℕ := Nx * Ny
/-- Evaluation identity for `mgdaInnerGradCount`. -/
@[simp, grind =] theorem mgdaInnerGradCount_apply (Nx Ny : ℕ) :
    mgdaInnerGradCount Nx Ny = Nx * Ny := by rfl

/-- Total communication rounds over `Nx` outer steps plus the final inner-loop polish at `X^{Nx}`
under constant communication schedules `T_x` and `T_y`. -/
theorem mgdaTotalClockWithPolish_const (Ny T_x T_y Nx : ℕ) :
    mgdaOuterClock Ny (fun _ ↦ T_x) (fun _ _ ↦ T_y) Nx + commClock (fun _ ↦ T_y) Ny =
      Nx * T_x + (Nx + 1) * Ny * T_y := by rw [mgdaOuterClock_const, commClock_const]; ring

section MGDAInnerIterates
variable {n : ℕ} {Ex Ey : Type*} [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey]
  (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (gyTil : NetSpace n Ex → NetSpace n Ey → NetSpace n Ey)
  (γy : ℝ) (Ty : ℕ → ℕ) (t₀ : ℕ) (X : NetSpace n Ex) (Y₀ : NetSpace n Ey)

/-- Deterministic inner gradient ascent loop of MGDA starting at global time `t₀`. -/
def mgdaInnerDet : ℕ → NetSpace n Ey
  | 0 => Y₀
  | j + 1 => consensusRun W (t₀ + commClock Ty j) (Ty j)
      (mgdaInnerDet j + γy • gyTil X (mgdaInnerDet j))

/-- Initial iterate of `mgdaInnerDet`. -/
@[simp, grind =] theorem mgdaInnerDet_zero : mgdaInnerDet W gyTil γy Ty t₀ X Y₀ 0 = Y₀ := by rfl
/-- Step recurrence of `mgdaInnerDet`. -/
@[simp, grind =] theorem mgdaInnerDet_succ (j : ℕ) :
    mgdaInnerDet W gyTil γy Ty t₀ X Y₀ (j + 1) = consensusRun W (t₀ + commClock Ty j) (Ty j)
      (mgdaInnerDet W gyTil γy Ty t₀ X Y₀ j +
        γy • gyTil X (mgdaInnerDet W gyTil γy Ty t₀ X Y₀ j)) := by rfl
/-- Defining recurrence characterization of `mgdaInnerDet`. -/
theorem mgdaInnerDet_def (j : ℕ) :
    mgdaInnerDet W gyTil γy Ty t₀ X Y₀ j = Nat.casesOn j Y₀ (fun m ↦
      consensusRun W (t₀ + commClock Ty m) (Ty m)
        (mgdaInnerDet W gyTil γy Ty t₀ X Y₀ m +
          γy • gyTil X (mgdaInnerDet W gyTil γy Ty t₀ X Y₀ m))) := by cases j <;> rfl

/-- Identification of `mgdaInnerDet` with `dgdConsensus` on `W (t₀ + ·)` and `-gyTil X ·`. -/
theorem mgdaInnerDet_eq_dgdConsensus (j : ℕ) :
    mgdaInnerDet W gyTil γy Ty t₀ X Y₀ j =
      dgdConsensus (fun t ↦ W (t₀ + t)) (fun Y ↦ -gyTil X Y) γy Ty Y₀ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [mgdaInnerDet_succ, dgdConsensus_succ, ih, consensusRun_shift, smul_neg, sub_neg_eq_add]
end MGDAInnerIterates

section MGDAOuterIterates
variable {n : ℕ} {Ex Ey : Type*} [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex]
  [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey]
  (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (gxTil : NetSpace n Ex → NetSpace n Ey → NetSpace n Ex)
  (gyTil : NetSpace n Ex → NetSpace n Ey → NetSpace n Ey)
  (γx γy : ℝ) (Ny : ℕ) (Tx : ℕ → ℕ) (Ty : ℕ → ℕ → ℕ) (X₀ : NetSpace n Ex) (Y₀ : NetSpace n Ey)

/-- Outer deterministic MGDA recurrence producing `(X^k, Y^k)` at outer step `k`. -/
def mgdaIterDet : ℕ → NetSpace n Ex × NetSpace n Ey
  | 0 => (X₀, Y₀)
  | k + 1 =>
    let p := mgdaIterDet k; let t₀ := mgdaOuterClock Ny Tx Ty k
    let Y' := mgdaInnerDet W gyTil γy (Ty k) t₀ p.1 p.2 Ny
    (consensusRun W (t₀ + commClock (Ty k) Ny) (Tx k) (p.1 - γx • gxTil p.1 Y'), Y')

/-- Initial pair of `mgdaIterDet`. -/
@[simp, grind =] theorem mgdaIterDet_zero :
    mgdaIterDet W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ 0 = (X₀, Y₀) := by rfl
/-- Step recurrence of `mgdaIterDet`. -/
@[simp, grind =] theorem mgdaIterDet_succ (k : ℕ) :
    mgdaIterDet W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ (k + 1) =
      let p := mgdaIterDet W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ k
      let t₀ := mgdaOuterClock Ny Tx Ty k; let Y' := mgdaInnerDet W gyTil γy (Ty k) t₀ p.1 p.2 Ny
      (consensusRun W (t₀ + commClock (Ty k) Ny) (Tx k) (p.1 - γx • gxTil p.1 Y'), Y') := by rfl
/-- Defining recurrence characterization of `mgdaIterDet`. -/
theorem mgdaIterDet_def (k : ℕ) :
    mgdaIterDet W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ k = Nat.casesOn k (X₀, Y₀) (fun m ↦
      let p := mgdaIterDet W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ m
      let t₀ := mgdaOuterClock Ny Tx Ty m; let Y' := mgdaInnerDet W gyTil γy (Ty m) t₀ p.1 p.2 Ny
      (consensusRun W (t₀ + commClock (Ty m) Ny) (Tx m) (p.1 - γx • gxTil p.1 Y'), Y')) := by
  cases k <;> rfl
end MGDAOuterIterates

/-- Final inner-loop dual polish run at the terminal primal iterate `X^{Nx}`. -/
def mgdaFinalDualDet {n : ℕ} {Ex Ey : Type*} [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex]
    [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] (W : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (gxTil : NetSpace n Ex → NetSpace n Ey → NetSpace n Ex)
    (gyTil : NetSpace n Ex → NetSpace n Ey → NetSpace n Ey)
    (γx γy : ℝ) (Nx Ny : ℕ) (Tx : ℕ → ℕ) (Ty : ℕ → ℕ → ℕ)
    (X₀ : NetSpace n Ex) (Y₀ : NetSpace n Ey) : NetSpace n Ey :=
  let p := mgdaIterDet W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ Nx
  mgdaInnerDet W gyTil γy (Ty Nx) (mgdaOuterClock Ny Tx Ty Nx) p.1 p.2 Ny

/-- Defining formula for `mgdaFinalDualDet`. -/
theorem mgdaFinalDualDet_def {n : ℕ} {Ex Ey : Type*} [NormedAddCommGroup Ex]
    [InnerProductSpace ℝ Ex] [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey]
    (W : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (gxTil : NetSpace n Ex → NetSpace n Ey → NetSpace n Ex)
    (gyTil : NetSpace n Ex → NetSpace n Ey → NetSpace n Ey)
    (γx γy : ℝ) (Nx Ny : ℕ) (Tx : ℕ → ℕ) (Ty : ℕ → ℕ → ℕ)
    (X₀ : NetSpace n Ex) (Y₀ : NetSpace n Ey) :
    mgdaFinalDualDet W gxTil gyTil γx γy Nx Ny Tx Ty X₀ Y₀ =
      let p := mgdaIterDet W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ Nx
      mgdaInnerDet W gyTil γy (Ty Nx) (mgdaOuterClock Ny Tx Ty Nx) p.1 p.2 Ny := by rfl

end MGDAAlgorithm

/-! ### 3. Saddle Parameters, Inner-Loop Guarantee, and Outer Gradient Error Bounds -/

section SaddleParameters
variable {n : ℕ} (Lxx Lxy Lyx Lyy : Fin n → ℝ) (μy δ δ'x δ'y εy Δy : ℝ)

/-- Repaired primal-envelope smoothness constant `L_x = L_{xx,g} + L_{xy,g} * L_{yx,g} / μ_y`. -/
noncomputable def saddleEnvelopeLip : ℝ := globalLip Lxx + globalLip Lxy * globalLip Lyx / μy
/-- Defining formula for `saddleEnvelopeLip`. -/
theorem saddleEnvelopeLip_def :
    saddleEnvelopeLip Lxx Lxy Lyx μy = globalLip Lxx + globalLip Lxy * globalLip Lyx / μy := by rfl
/-- Evaluation lemma for `saddleEnvelopeLip`. -/
@[simp, grind =] theorem saddleEnvelopeLip_apply :
    saddleEnvelopeLip Lxx Lxy Lyx μy = globalLip Lxx + globalLip Lxy * globalLip Lyx / μy := by rfl

/-- Effective stacked primal Lipschitz constant `L_{xx,l} + L_{xy,l} * L_{yx,g} / μ_y`. -/
noncomputable def saddleStackedLipX : ℝ := localLip Lxx + localLip Lxy * globalLip Lyx / μy
/-- Defining formula for `saddleStackedLipX`. -/
theorem saddleStackedLipX_def :
    saddleStackedLipX Lxx Lxy Lyx μy = localLip Lxx + localLip Lxy * globalLip Lyx / μy := by rfl
/-- Evaluation lemma for `saddleStackedLipX`. -/
@[simp, grind =] theorem saddleStackedLipX_apply :
    saddleStackedLipX Lxx Lxy Lyx μy = localLip Lxx + localLip Lxy * globalLip Lyx / μy := by rfl

/-- Effective stacked dual Lipschitz constant `L_{yx,l} + L_{yy,l} * L_{yx,g} / μ_y`. -/
noncomputable def saddleStackedLipY : ℝ := localLip Lyx + localLip Lyy * globalLip Lyx / μy
/-- Defining formula for `saddleStackedLipY`. -/
theorem saddleStackedLipY_def :
    saddleStackedLipY Lyx Lyy μy = localLip Lyx + localLip Lyy * globalLip Lyx / μy := by rfl
/-- Evaluation lemma for `saddleStackedLipY`. -/
@[simp, grind =] theorem saddleStackedLipY_apply :
    saddleStackedLipY Lyx Lyy μy = localLip Lyx + localLip Lyy * globalLip Lyx / μy := by rfl

/-- Deterministic inner-loop effective bias `Δ_y = δ + L_{yy,l} √δ'_y + L_{yx,l} √δ'_x`. -/
noncomputable def detSaddleDeltaY : ℝ :=
  δ + localLip Lyy * Real.sqrt δ'y + localLip Lyx * Real.sqrt δ'x
/-- Defining formula for `detSaddleDeltaY`. -/
theorem detSaddleDeltaY_def : detSaddleDeltaY Lyx Lyy δ δ'x δ'y =
    δ + localLip Lyy * Real.sqrt δ'y + localLip Lyx * Real.sqrt δ'x := by rfl
/-- Evaluation lemma for `detSaddleDeltaY`. -/
@[simp, grind =] theorem detSaddleDeltaY_apply : detSaddleDeltaY Lyx Lyy δ δ'x δ'y =
    δ + localLip Lyy * Real.sqrt δ'y + localLip Lyx * Real.sqrt δ'x := by rfl

/-- Repaired deterministic outer-loop gradient inexactness `Δ_x`. -/
noncomputable def detSaddleDeltaX (n : ℕ) (Lxx Lxy : Fin n → ℝ) (μy δ δ'x δ'y εy Δy : ℝ) : ℝ :=
  δ + localLip Lxx * Real.sqrt δ'x +
    localLip Lxy * (Real.sqrt (2 * (n : ℝ) * εy / μy) + Δy / μy + Real.sqrt δ'y)
/-- Defining formula for `detSaddleDeltaX`. -/
theorem detSaddleDeltaX_def (n : ℕ) (Lxx Lxy : Fin n → ℝ) (μy δ δ'x δ'y εy Δy : ℝ) :
    detSaddleDeltaX n Lxx Lxy μy δ δ'x δ'y εy Δy = δ + localLip Lxx * Real.sqrt δ'x +
      localLip Lxy * (Real.sqrt (2 * (n : ℝ) * εy / μy) + Δy / μy + Real.sqrt δ'y) := by rfl
/-- Evaluation lemma for `detSaddleDeltaX`. -/
@[simp, grind =] theorem detSaddleDeltaX_apply (n : ℕ) (Lxx Lxy : Fin n → ℝ)
    (μy δ δ'x δ'y εy Δy : ℝ) :
    detSaddleDeltaX n Lxx Lxy μy δ δ'x δ'y εy Δy = δ + localLip Lxx * Real.sqrt δ'x +
      localLip Lxy * (Real.sqrt (2 * (n : ℝ) * εy / μy) + Δy / μy + Real.sqrt δ'y) := by rfl

end SaddleParameters

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine le_of_sq_le_sq ?_ (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt (add_nonneg ha hb)]
  linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

private lemma le_of_forall_mem_dist {E : Type*} [PseudoMetricSpace E] {s : Set E}
    (hs : s.Nonempty) {a b C : ℝ} (hC : 0 ≤ C) {x : E}
    (h : ∀ y ∈ s, a ≤ b + C * dist x y) : a ≤ b + C * infDist x s := by
  refine le_of_forall_pos_lt_add fun η hη ↦ ?_
  have hC1 : 0 < C + 1 := by linarith
  obtain ⟨y, hy, hlt⟩ := (infDist_lt_iff hs).mp (lt_add_of_pos_right _ (div_pos hη hC1))
  have h1 := h y hy; have h2 := mul_le_mul_of_nonneg_left hlt.le hC
  have h3 : C * (η / (C + 1)) < η := by rw [← mul_div_assoc, div_lt_iff₀ hC1]; nlinarith
  linarith

private lemma pow_one_sub_mul_sub_le_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L μ fStar γ : ℝ} {f : E → ℝ} {g : E → E}
    (hL : TauCeti.HasLipschitzGrad L f g) (hL_pos : 0 < L)
    (hPL : TauCeti.IsPolyakLojasiewicz μ fStar f g)
    (hγ₀ : 0 ≤ γ) (hγL : γ ≤ L⁻¹) (x₀ : E) (k : ℕ) :
    (1 - γ * μ) ^ k * (f x₀ - fStar) ≤ f x₀ - fStar := by
  by_cases hne : ∃ y : E, f y ≠ fStar
  · obtain ⟨xStar, hxStar⟩ := optSet_nonempty hL hPL
    have hμL := mu_le_of_hasLipschitzGrad_of_isPolyakLojasiewicz hL hPL hxStar hne
    have h1_nn : 0 ≤ 1 - γ * μ := by
      have hγμ : γ * μ ≤ L⁻¹ * L := mul_le_mul hγL hμL hPL.pos.le (inv_pos.mpr hL_pos).le
      rw [inv_mul_cancel₀ hL_pos.ne'] at hγμ; linarith
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (n := k) h1_nn
      (by linarith [mul_nonneg hγ₀ hPL.pos.le])) (hPL.sub_nonneg x₀)).trans_eq (one_mul _)
  · push Not at hne; simp [hne x₀]

section InnerAndOuterBounds
variable {n : ℕ} [NeZero n] {Ex Ey : Type*} [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex]
  [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey]

/-- At any outer state `X` with `‖X - consensusProj X‖ ≤ √δ'x`, `fun Y ↦ -gyTil X Y` is a
`(δ + localLip Lyx * √δ'x)`-biased deterministic oracle for the negated stacked `y`-gradient at
`consensusProj X`. -/
theorem isDetBiasedOracle_inner_neg {Lxx Lxy Lyx Lyy : Fin n → ℝ} {φ : Fin n → Ex → Ey → ℝ}
    {gx : Fin n → Ex → Ey → Ex} {gy : Fin n → Ex → Ey → Ey}
    {δ δ'x : ℝ} {gyTil : NetSpace n Ex → NetSpace n Ey → NetSpace n Ey}
    (hS : IsLocalBlockSmoothFamily Lxx Lxy Lyx Lyy φ gx gy)
    (hOracleY : IsDetBiasedOracle δ (Function.uncurry (stackedGradY gy)) (Function.uncurry gyTil))
    {X : NetSpace n Ex} (hX : ‖X - consensusProj X‖ ≤ Real.sqrt δ'x) :
    IsDetBiasedOracle (δ + localLip Lyx * Real.sqrt δ'x)
      (stackedGrad (fun i y ↦ -gy i (netAvg X) y)) (fun Y ↦ -gyTil X Y) := by
  have hLyx_nn : 0 ≤ localLip Lyx := localLip_nonneg fun i ↦ (hS i).2.2.1.le
  refine ⟨add_nonneg hOracleY.1 (mul_nonneg hLyx_nn (Real.sqrt_nonneg δ'x)), fun Y ↦ ?_⟩
  have hstack_eq : stackedGrad (fun i y ↦ -gy i (netAvg X) y) Y =
      -stackedGradY gy (consensusProj X) Y := by
    ext i; simp [stackedGrad_apply, stackedGradY_apply, consensusProj_apply]
  rw [hstack_eq, neg_sub_neg, norm_sub_rev]
  have htri : ‖gyTil X Y - stackedGradY gy (consensusProj X) Y‖ ≤
      ‖gyTil X Y - stackedGradY gy X Y‖ +
        ‖stackedGradY gy X Y - stackedGradY gy (consensusProj X) Y‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (gyTil X Y - stackedGradY gy X Y)
      (stackedGradY gy X Y - stackedGradY gy (consensusProj X) Y)
  have h2 : ‖stackedGradY gy X Y - stackedGradY gy (consensusProj X) Y‖ ≤
      localLip Lyx * ‖X - consensusProj X‖ := by
    simpa using (isBlockSmooth_iff.1 hS.isBlockSmooth_stackedSaddle).2.2.2.2.2.2.2 X
      (consensusProj X) Y Y
  exact htri.trans (add_le_add (hOracleY.2 (X, Y))
    (h2.trans (mul_le_mul_of_nonneg_left hX hLyx_nn)))

/-- Deterministic inner-loop guarantee for `mgdaInnerDet` at fixed outer state `X`: reduces via
`mgdaInnerDet_eq_dgdConsensus` and `IsMixingMatrixSeq.shift` to `dgdConsensus_invariance_and_rate`.
-/
theorem mgdaInnerDet_guarantee [CompleteSpace Ey] {Lxx Lxy Lyx Lyy : Fin n → ℝ}
    {φ : Fin n → Ex → Ey → ℝ} {gx : Fin n → Ex → Ey → Ex} {gy : Fin n → Ex → Ey → Ey}
    {μx μy δ δ'x δ'y γy Gy_opt : ℝ} {gyTil : NetSpace n Ex → NetSpace n Ey → NetSpace n Ey}
    {G : ℕ → SimpleGraph (Fin n)} {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {τ : ℕ} {lam : ℝ}
    {Ty : ℕ → ℕ} (t₀ : ℕ) {X : NetSpace n Ex} {Y₀ : NetSpace n Ey}
    (hS : IsLocalBlockSmoothFamily Lxx Lxy Lyx Lyy φ gx gy)
    (hPL : IsTwoSidedPL μx μy (sumSaddle φ) (sumGradX gx) (sumGradY gy))
    (hOracleY : IsDetBiasedOracle δ (Function.uncurry (stackedGradY gy)) (Function.uncurry gyTil))
    (hW : IsMixingMatrixSeq G W τ lam) (hδ'y : 0 < δ'y) (hγy₀ : 0 ≤ γy)
    (hγyL : γy ≤ (globalLip Lyy)⁻¹) (hX : ‖X - consensusProj X‖ ≤ Real.sqrt δ'x)
    (hY₀ : ‖Y₀ - consensusProj Y₀‖ ≤ Real.sqrt δ'y)
    (hGy : ∀ yStar : Ey, sumSaddle φ (netAvg X) yStar = primalEnvelope (sumSaddle φ) (netAvg X) →
      ‖stackedGradY gy (consensusProj X) (consensusLift n yStar)‖ ≤ Gy_opt)
    (hdvd : ∀ j : ℕ, τ ∣ Ty j)
    (hTy : ∀ j : ℕ, commSteps τ lam
      (detConsensusBound Lyy μy (δ + localLip Lyx * Real.sqrt δ'x) δ'y γy
        ((n : ℝ) * (primalEnvelope (sumSaddle φ) (netAvg X) -
          sumSaddle φ (netAvg X) (netAvg Y₀))) Gy_opt) δ'y ≤ Ty j) :
    let Y := mgdaInnerDet W gyTil γy Ty t₀ X Y₀
    let Δy := detSaddleDeltaY Lyx Lyy δ δ'x δ'y
    (∀ j : ℕ, ‖Y j - consensusProj (Y j)‖ ≤ Real.sqrt δ'y) ∧
      (∀ j : ℕ, primalEnvelope (sumSaddle φ) (netAvg X) - sumSaddle φ (netAvg X) (netAvg (Y j)) ≤
        (1 - γy * μy) ^ j *
          (primalEnvelope (sumSaddle φ) (netAvg X) - sumSaddle φ (netAvg X) (netAvg Y₀)) +
          Δy ^ 2 / (2 * μy * (n : ℝ))) := by
  intro Y Δy
  let f_in : Fin n → Ey → ℝ := fun i y ↦ -φ i (netAvg X) y
  let g_in : Fin n → Ey → Ey := fun i y ↦ -gy i (netAvg X) y
  let fStar_in : ℝ := -primalEnvelope (sumSaddle φ) (netAvg X)
  have hSmooth_in : IsLocalSmoothFamily Lyy f_in g_in := fun i ↦
    ⟨(hS i).2.2.2.1, (hS i).2.2.2.2.hasLipschitzGrad_neg_snd (netAvg X)⟩
  have hsum_f : sumObj f_in = fun y ↦ -sumSaddle φ (netAvg X) y := by
    ext y; simp [f_in, sumObj_apply, sumSaddle_apply, Finset.sum_neg_distrib]
  have hsum_g : sumGrad g_in = fun y ↦ -sumGradY gy (netAvg X) y := by
    ext y; simp [g_in, sumGrad_apply, sumGradY_apply, Finset.sum_neg_distrib]
  have hPL_in : TauCeti.IsPolyakLojasiewicz μy fStar_in (sumObj f_in) (sumGrad g_in) := by
    rw [hsum_f, hsum_g]; exact hPL.isPolyakLojasiewicz_neg_snd hS.isBlockSmooth_sumSaddle (netAvg X)
  have hGopt_in : ∀ yStar ∈ optSet (sumObj f_in) fStar_in,
      ‖stackedGrad g_in (consensusLift n yStar)‖ ≤ Gy_opt := fun yStar hyStar ↦ by
    have hy_eq : sumSaddle φ (netAvg X) yStar = primalEnvelope (sumSaddle φ) (netAvg X) := by
      rw [mem_optSet_iff, hsum_f] at hyStar; linarith
    have heq : stackedGrad g_in (consensusLift n yStar) =
        -stackedGradY gy (consensusProj X) (consensusLift n yStar) := by
      ext i; simp [g_in, stackedGrad_apply, stackedGradY_apply, consensusProj_apply]
    rw [heq, norm_neg]; exact hGy yStar hy_eq
  have hgap_in : stackedObj f_in (consensusProj Y₀) - (n : ℝ) * fStar_in =
      (n : ℝ) * (primalEnvelope (sumSaddle φ) (netAvg X) - sumSaddle φ (netAvg X) (netAvg Y₀)) := by
    rw [stackedObj_consensusProj, hsum_f]; dsimp only [fStar_in]; ring
  obtain ⟨hcons, hrate⟩ := dgdConsensus_invariance_and_rate hSmooth_in hPL_in
    (isDetBiasedOracle_inner_neg hS hOracleY hX) (hW.shift t₀) hδ'y hγy₀ hγyL hY₀ hGopt_in hdvd
    (fun j ↦ by rw [hgap_in]; exact hTy j)
  have hY_eq : ∀ j, Y j = dgdConsensus (fun t ↦ W (t₀ + t)) (fun U ↦ -gyTil X U) γy Ty Y₀ j :=
    mgdaInnerDet_eq_dgdConsensus W gyTil γy Ty t₀ X Y₀
  have hΔy_eq : δ + localLip Lyx * Real.sqrt δ'x + localLip Lyy * Real.sqrt δ'y = Δy := by
    dsimp only [Δy]; rw [detSaddleDeltaY_apply]; ring
  refine ⟨fun j ↦ by rw [hY_eq j]; exact hcons j, fun j ↦ ?_⟩
  have hr := hrate j; rw [← hY_eq j, hsum_f, hΔy_eq] at hr; dsimp only [fStar_in] at hr; linarith

/-- Outer gradient inexactness and dual-distance bounds from inner-loop suboptimality and primal
and dual consensus accuracy. -/
theorem norm_netAvg_gradX_sub_primalEnvelopeGrad_le [CompleteSpace Ey]
    {Lxx Lxy Lyx Lyy : Fin n → ℝ} {φ : Fin n → Ex → Ey → ℝ}
    {gx : Fin n → Ex → Ey → Ex} {gy : Fin n → Ex → Ey → Ey}
    {μx μy δ δ'x δ'y εy Δy : ℝ} {gxTil : NetSpace n Ex → NetSpace n Ey → NetSpace n Ex}
    {X : NetSpace n Ex} {Y : NetSpace n Ey}
    (hS : IsLocalBlockSmoothFamily Lxx Lxy Lyx Lyy φ gx gy)
    (hPL : IsTwoSidedPL μx μy (sumSaddle φ) (sumGradX gx) (sumGradY gy))
    (hOracleX : IsDetBiasedOracle δ (Function.uncurry (stackedGradX gx)) (Function.uncurry gxTil))
    (hεy : 0 ≤ εy) (hΔy : 0 ≤ Δy)
    (hX : ‖X - consensusProj X‖ ≤ Real.sqrt δ'x) (hY : ‖Y - consensusProj Y‖ ≤ Real.sqrt δ'y)
    (hgap : primalEnvelope (sumSaddle φ) (netAvg X) - sumSaddle φ (netAvg X) (netAvg Y) ≤
      εy + Δy ^ 2 / (2 * μy * (n : ℝ))) :
    let f := primalEnvelope (sumSaddle φ)
    let gradF := primalEnvelopeGrad (sumSaddle φ) (sumGradX gx)
    let Δx := detSaddleDeltaX n Lxx Lxy μy δ δ'x δ'y εy Δy
    ‖netAvg (gxTil X Y) - gradF (netAvg X)‖ ≤ Δx / Real.sqrt n ∧
      infDist (netAvg Y) (optSet (fun y ↦ -sumSaddle φ (netAvg X) y) (-f (netAvg X))) ≤
        Real.sqrt (2 * εy / μy) + Δy / (μy * Real.sqrt n) := by
  intro f gradF Δx
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hμy_pos : 0 < μy := hPL.muy_pos
  have hS_sum := hS.isBlockSmooth_sumSaddle; have hS_stack := hS.isBlockSmooth_stackedSaddle
  have hinf_sq :
      infDist (netAvg Y) (optSet (fun y ↦ -sumSaddle φ (netAvg X) y) (-f (netAvg X))) ^ 2 ≤
        2 * εy / μy + (Δy / (μy * Real.sqrt n)) ^ 2 := by
    have hqg := infDist_optSet_sq_le (hS_sum.hasLipschitzGrad_neg_snd (netAvg X))
      (hPL.isPolyakLojasiewicz_neg_snd hS_sum (netAvg X)) (netAvg Y)
    rw [show -sumSaddle φ (netAvg X) (netAvg Y) - -f (netAvg X) =
      f (netAvg X) - sumSaddle φ (netAvg X) (netAvg Y) by ring] at hqg
    calc _ ≤ (2 / μy) * (εy + Δy ^ 2 / (2 * μy * (n : ℝ))) :=
            hqg.trans (mul_le_mul_of_nonneg_left hgap (div_nonneg zero_le_two hμy_pos.le))
      _ = 2 * εy / μy + (Δy / (μy * Real.sqrt n)) ^ 2 := by
          rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le]
          have := hμy_pos.ne'; have := hn_pos.ne'; field_simp
  have ha_nn : 0 ≤ 2 * εy / μy := by positivity
  have hinf_le :
      infDist (netAvg Y) (optSet (fun y ↦ -sumSaddle φ (netAvg X) y) (-f (netAvg X))) ≤
        Real.sqrt (2 * εy / μy) + Δy / (μy * Real.sqrt n) :=
    (le_of_sq_le_sq (by rwa [Real.sq_sqrt (add_nonneg ha_nn (sq_nonneg _))])
      (Real.sqrt_nonneg _)).trans ((sqrt_add_le_sqrt_add_sqrt ha_nn (sq_nonneg _)).trans_eq
        (by rw [Real.sqrt_sq (by positivity)]))
  refine ⟨?_, hinf_le⟩
  have hLxx_nn : 0 ≤ localLip Lxx := localLip_nonneg fun i ↦ (hS i).1.le
  have hLxy_nn : 0 ≤ localLip Lxy := localLip_nonneg fun i ↦ (hS i).2.1.le
  have hpt : ∀ yStar ∈ optSet (fun y ↦ -sumSaddle φ (netAvg X) y) (-f (netAvg X)),
      ‖netAvg (gxTil X Y) - gradF (netAvg X)‖ ≤
        (Real.sqrt n)⁻¹ * (δ + localLip Lxx * Real.sqrt δ'x + localLip Lxy * Real.sqrt δ'y) +
        localLip Lxy * dist (netAvg Y) yStar := by
    intro yStar hyStar
    have hy_eq : sumSaddle φ (netAvg X) yStar = f (netAvg X) := by
      rw [mem_optSet_iff] at hyStar; linarith
    have hgrad_eq : gradF (netAvg X) =
        netAvg (stackedGradX gx (consensusProj X) (consensusLift n yStar)) := by
      dsimp only [gradF]; rw [primalEnvelopeGrad_eq_of_eq hS_sum hPL hy_eq, consensusProj_def,
        netAvg_stackedGradX_consensusLift]
    rw [hgrad_eq, ← netAvg_sub]
    have htri : ‖gxTil X Y - stackedGradX gx (consensusProj X) (consensusLift n yStar)‖ ≤
        ‖gxTil X Y - stackedGradX gx X Y‖ +
          ‖stackedGradX gx X Y - stackedGradX gx (consensusProj X) (consensusLift n yStar)‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (gxTil X Y - stackedGradX gx X Y)
        (stackedGradX gx X Y - stackedGradX gx (consensusProj X) (consensusLift n yStar))
    have hlip := (isBlockSmooth_iff.1 hS_stack).2.2.2.2.2.2.1 X (consensusProj X) Y
      (consensusLift n yStar)
    have hY_tri : ‖Y - consensusLift n yStar‖ ≤
        Real.sqrt n * dist (netAvg Y) yStar + Real.sqrt δ'y := by
      have h1 := norm_sub_le_norm_sub_add_norm_sub Y (consensusProj Y) (consensusLift n yStar)
      have h2 : ‖consensusProj Y - consensusLift n yStar‖ =
          Real.sqrt n * dist (netAvg Y) yStar := by
        rw [consensusProj_def, ← consensusLift_sub, norm_consensusLift, dist_eq_norm]
      linarith
    have hstack : ‖gxTil X Y - stackedGradX gx (consensusProj X) (consensusLift n yStar)‖ ≤
        δ + localLip Lxx * Real.sqrt δ'x + localLip Lxy * Real.sqrt δ'y +
          localLip Lxy * (Real.sqrt n * dist (netAvg Y) yStar) := by
      have h1 : ‖gxTil X Y - stackedGradX gx X Y‖ ≤ δ := hOracleX.2 (X, Y)
      linarith [mul_le_mul_of_nonneg_left hX hLxx_nn, mul_le_mul_of_nonneg_left hY_tri hLxy_nn]
    have hsn_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hcancel : (Real.sqrt n)⁻¹ * (localLip Lxy * (Real.sqrt n * dist (netAvg Y) yStar)) =
        localLip Lxy * dist (netAvg Y) yStar := by field_simp
    exact (norm_netAvg_le _).trans ((mul_le_mul_of_nonneg_left hstack (by positivity)).trans_eq
      (by rw [mul_add, hcancel]))
  have hinf_bound := le_of_forall_mem_dist (hPL.primalArgmax_nonempty hS_sum (netAvg X)) hLxy_nn hpt
  have hsn_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hrhs : (Real.sqrt n)⁻¹ * (δ + localLip Lxx * Real.sqrt δ'x + localLip Lxy * Real.sqrt δ'y) +
      localLip Lxy * (Real.sqrt (2 * εy / μy) + Δy / (μy * Real.sqrt n)) = Δx / Real.sqrt n := by
    dsimp only [Δx]; rw [detSaddleDeltaX_apply]
    have hsqrt : Real.sqrt (2 * (n : ℝ) * εy / μy) = Real.sqrt n * Real.sqrt (2 * εy / μy) := by
      rw [← Real.sqrt_mul hn_pos.le]; congr 1; ring
    rw [hsqrt]; have := hμy_pos.ne'; field_simp; ring
  have hmul := mul_le_mul_of_nonneg_left hinf_le hLxy_nn
  linarith

end InnerAndOuterBounds

/-! ### 4. A-Priori Drift Bounds and Main Deterministic Saddle-Point Theorem -/

section MainTheoremSPDet

section APrioriBoundDefs
variable (n : ℕ) (Lxx Lxy Lyx Lyy : Fin n → ℝ)
  (μx μy δ δ'x δ'y γx γy εy Δx Δy gap_x0 gap_y0 Gx_opt Gy_opt : ℝ)

/-- Uniform a-priori bound on the inner suboptimality gap `f(x̄^k) - φ(x̄^k, ȳ^k)` across all
outer iterations `k`, combining `gap_y0` with the one-step primal drift bound. -/
noncomputable def detInnerGapBound : ℝ :=
  let Lx := saddleEnvelopeLip Lxx Lxy Lyx μy
  let stepX := γx * (Real.sqrt (2 * Lx * (gap_x0 + Δx ^ 2 / (2 * μx * (n : ℝ)))) +
    Δx / Real.sqrt n)
  max gap_y0 ((globalLip Lyy / 2) *
    (Real.sqrt ((2 / μy) * (εy + Δy ^ 2 / (2 * μy * (n : ℝ)))) +
      (globalLip Lyx / μy) * stepX) ^ 2)

/-- Defining formula for `detInnerGapBound`. -/
theorem detInnerGapBound_def : detInnerGapBound n Lxx Lxy Lyx Lyy μx μy γx εy Δx Δy gap_x0 gap_y0 =
    max gap_y0 ((globalLip Lyy / 2) *
      (Real.sqrt ((2 / μy) * (εy + Δy ^ 2 / (2 * μy * (n : ℝ)))) +
        (globalLip Lyx / μy) * (γx * (Real.sqrt (2 * saddleEnvelopeLip Lxx Lxy Lyx μy *
          (gap_x0 + Δx ^ 2 / (2 * μx * (n : ℝ)))) + Δx / Real.sqrt n))) ^ 2) := by rfl

/-- Evaluation lemma for `detInnerGapBound`. -/
@[simp, grind =] theorem detInnerGapBound_apply :
    detInnerGapBound n Lxx Lxy Lyx Lyy μx μy γx εy Δx Δy gap_x0 gap_y0 =
      max gap_y0 ((globalLip Lyy / 2) *
        (Real.sqrt ((2 / μy) * (εy + Δy ^ 2 / (2 * μy * (n : ℝ)))) +
          (globalLip Lyx / μy) * (γx * (Real.sqrt (2 * saddleEnvelopeLip Lxx Lxy Lyx μy *
            (gap_x0 + Δx ^ 2 / (2 * μx * (n : ℝ)))) + Δx / Real.sqrt n))) ^ 2) := by rfl

/-- Uniform a-priori bound on `‖stackedGradY gy (consensusLift n x̄^k) (consensusLift n yStar)‖`
for all outer iterations `k` and all dual maximizers `yStar` of `sumSaddle φ x̄^k`. -/
noncomputable def detInnerOptGradBound : ℝ :=
  Gy_opt + saddleStackedLipY Lyx Lyy μy *
    (Real.sqrt ((2 / μx) * ((n : ℝ) * gap_x0)) + Δx / μx)
/-- Defining formula for `detInnerOptGradBound`. -/
theorem detInnerOptGradBound_def : detInnerOptGradBound n Lyx Lyy μx μy Δx gap_x0 Gy_opt =
    Gy_opt + saddleStackedLipY Lyx Lyy μy *
      (Real.sqrt ((2 / μx) * ((n : ℝ) * gap_x0)) + Δx / μx) := by rfl
/-- Evaluation lemma for `detInnerOptGradBound`. -/
@[simp, grind =] theorem detInnerOptGradBound_apply :
    detInnerOptGradBound n Lyx Lyy μx μy Δx gap_x0 Gy_opt =
      Gy_opt + saddleStackedLipY Lyx Lyy μy *
        (Real.sqrt ((2 / μx) * ((n : ℝ) * gap_x0)) + Δx / μx) := by rfl

/-- Uniform a-priori squared pre-consensus disagreement bound `D_Y` for inner ascent loops. -/
noncomputable def detInnerConsensusBound : ℝ :=
  detConsensusBound Lyy μy (δ + localLip Lyx * Real.sqrt δ'x) δ'y γy
    ((n : ℝ) * detInnerGapBound n Lxx Lxy Lyx Lyy μx μy γx εy Δx Δy gap_x0 gap_y0)
    (detInnerOptGradBound n Lyx Lyy μx μy Δx gap_x0 Gy_opt)
/-- Defining formula for `detInnerConsensusBound`. -/
theorem detInnerConsensusBound_def :
    detInnerConsensusBound n Lxx Lxy Lyx Lyy μx μy δ δ'x δ'y γx γy εy Δx Δy gap_x0 gap_y0 Gy_opt =
      detConsensusBound Lyy μy (δ + localLip Lyx * Real.sqrt δ'x) δ'y γy
        ((n : ℝ) * detInnerGapBound n Lxx Lxy Lyx Lyy μx μy γx εy Δx Δy gap_x0 gap_y0)
        (detInnerOptGradBound n Lyx Lyy μx μy Δx gap_x0 Gy_opt) := by rfl
/-- Evaluation lemma for `detInnerConsensusBound`. -/
@[simp, grind =] theorem detInnerConsensusBound_apply :
    detInnerConsensusBound n Lxx Lxy Lyx Lyy μx μy δ δ'x δ'y γx γy εy Δx Δy gap_x0 gap_y0 Gy_opt =
      detConsensusBound Lyy μy (δ + localLip Lyx * Real.sqrt δ'x) δ'y γy
        ((n : ℝ) * detInnerGapBound n Lxx Lxy Lyx Lyy μx μy γx εy Δx Δy gap_x0 gap_y0)
        (detInnerOptGradBound n Lyx Lyy μx μy Δx gap_x0 Gy_opt) := by rfl

/-- Square-root form of the uniform a-priori outer pre-consensus disagreement bound `√D_X`. -/
noncomputable def detOuterConsensusBoundSqrt : ℝ :=
  let Lx_l := saddleStackedLipX Lxx Lxy Lyx μy
  γx * Gx_opt + Real.sqrt δ'x + γx * (1 + Lx_l / μx) * Δx +
    γx * Lx_l * Real.sqrt ((2 / μx) * ((n : ℝ) * gap_x0))
/-- Defining formula for `detOuterConsensusBoundSqrt`. -/
theorem detOuterConsensusBoundSqrt_def :
    detOuterConsensusBoundSqrt n Lxx Lxy Lyx μx μy δ'x γx Δx gap_x0 Gx_opt =
      γx * Gx_opt + Real.sqrt δ'x + γx * (1 + saddleStackedLipX Lxx Lxy Lyx μy / μx) * Δx +
        γx * saddleStackedLipX Lxx Lxy Lyx μy * Real.sqrt ((2 / μx) * ((n : ℝ) * gap_x0)) := by rfl
/-- Evaluation lemma for `detOuterConsensusBoundSqrt`. -/
@[simp, grind =] theorem detOuterConsensusBoundSqrt_apply :
    detOuterConsensusBoundSqrt n Lxx Lxy Lyx μx μy δ'x γx Δx gap_x0 Gx_opt =
      γx * Gx_opt + Real.sqrt δ'x + γx * (1 + saddleStackedLipX Lxx Lxy Lyx μy / μx) * Δx +
        γx * saddleStackedLipX Lxx Lxy Lyx μy * Real.sqrt ((2 / μx) * ((n : ℝ) * gap_x0)) := by rfl

/-- Uniform a-priori squared outer pre-consensus disagreement bound `D_X = (√D_X)^2`. -/
noncomputable def detOuterConsensusBound : ℝ :=
  (detOuterConsensusBoundSqrt n Lxx Lxy Lyx μx μy δ'x γx Δx gap_x0 Gx_opt) ^ 2
/-- Defining formula for `detOuterConsensusBound`. -/
theorem detOuterConsensusBound_def :
    detOuterConsensusBound n Lxx Lxy Lyx μx μy δ'x γx Δx gap_x0 Gx_opt =
      (detOuterConsensusBoundSqrt n Lxx Lxy Lyx μx μy δ'x γx Δx gap_x0 Gx_opt) ^ 2 := by rfl
/-- Evaluation lemma for `detOuterConsensusBound`. -/
@[simp, grind =] theorem detOuterConsensusBound_apply :
    detOuterConsensusBound n Lxx Lxy Lyx μx μy δ'x γx Δx gap_x0 Gx_opt =
      (detOuterConsensusBoundSqrt n Lxx Lxy Lyx μx μy δ'x γx Δx gap_x0 Gx_opt) ^ 2 := by rfl

end APrioriBoundDefs

section DriftHelpers
variable {n : ℕ} [NeZero n] {Ex Ey : Type*} [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex]
  [CompleteSpace Ex] [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey]

private lemma sqrt_n_mul_infDist_primal_le {Lxx Lxy Lyx Lyy : Fin n → ℝ}
    {φ : Fin n → Ex → Ey → ℝ} {gx : Fin n → Ex → Ey → Ex} {gy : Fin n → Ex → Ey → Ey}
    {μx μy Δx gap_x0 : ℝ}
    (hS : IsLocalBlockSmoothFamily Lxx Lxy Lyx Lyy φ gx gy)
    (hPL : IsTwoSidedPL μx μy (sumSaddle φ) (sumGradX gx) (sumGradY gy))
    (hΔx : 0 ≤ Δx) (hgap0 : 0 ≤ gap_x0) {x : Ex}
    (hx : primalEnvelope (sumSaddle φ) x - sInf (Set.range (primalEnvelope (sumSaddle φ))) ≤
      gap_x0 + Δx ^ 2 / (2 * μx * (n : ℝ))) :
    Real.sqrt n * infDist x
        (optSet (primalEnvelope (sumSaddle φ)) (sInf (Set.range (primalEnvelope (sumSaddle φ))))) ≤
      Real.sqrt ((2 / μx) * ((n : ℝ) * gap_x0)) + Δx / μx := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hμx_pos : 0 < μx := hPL.mux_pos
  have hqg := infDist_optSet_sq_le (hasLipschitzGrad_primalEnvelope_sumSaddle hS hPL)
    (isPolyakLojasiewicz_primalEnvelope_sumSaddle hS hPL) x
  have hsq : (Real.sqrt n * infDist x (optSet (primalEnvelope (sumSaddle φ))
        (sInf (Set.range (primalEnvelope (sumSaddle φ)))))) ^ 2 ≤
      (2 / μx) * ((n : ℝ) * gap_x0) + (Δx / μx) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hn_pos.le]
    calc _ ≤ (n : ℝ) * ((2 / μx) * (gap_x0 + Δx ^ 2 / (2 * μx * (n : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (hqg.trans (mul_le_mul_of_nonneg_left hx (div_nonneg zero_le_two hμx_pos.le)))
              hn_pos.le
      _ = _ := by have := hμx_pos.ne'; have := hn_pos.ne'; field_simp
  have ha_nn : 0 ≤ (2 / μx) * ((n : ℝ) * gap_x0) := by positivity
  exact (le_of_sq_le_sq (by rwa [Real.sq_sqrt (add_nonneg ha_nn (sq_nonneg _))])
    (Real.sqrt_nonneg _)).trans ((sqrt_add_le_sqrt_add_sqrt ha_nn (sq_nonneg _)).trans_eq
      (by rw [Real.sqrt_sq (div_nonneg hΔx hμx_pos.le)]))

private lemma norm_stackedGradY_opt_le {Lxx Lxy Lyx Lyy : Fin n → ℝ}
    {φ : Fin n → Ex → Ey → ℝ} {gx : Fin n → Ex → Ey → Ex} {gy : Fin n → Ex → Ey → Ey}
    {μx μy Δx gap_x0 Gy_opt : ℝ}
    (hS : IsLocalBlockSmoothFamily Lxx Lxy Lyx Lyy φ gx gy)
    (hPL : IsTwoSidedPL μx μy (sumSaddle φ) (sumGradX gx) (sumGradY gy))
    (hΔx : 0 ≤ Δx) (hgap0 : 0 ≤ gap_x0)
    (hGy_opt : ∀ xStar ∈ optSet (primalEnvelope (sumSaddle φ))
        (sInf (Set.range (primalEnvelope (sumSaddle φ)))),
      ∀ yStar : Ey, sumSaddle φ xStar yStar = sInf (Set.range (primalEnvelope (sumSaddle φ))) →
        ‖stackedGradY gy (consensusLift n xStar) (consensusLift n yStar)‖ ≤ Gy_opt)
    {x : Ex} (hx : primalEnvelope (sumSaddle φ) x -
        sInf (Set.range (primalEnvelope (sumSaddle φ))) ≤ gap_x0 + Δx ^ 2 / (2 * μx * (n : ℝ)))
    {yStar : Ey} (hyStar : sumSaddle φ x yStar = primalEnvelope (sumSaddle φ) x) :
    ‖stackedGradY gy (consensusLift n x) (consensusLift n yStar)‖ ≤
      detInnerOptGradBound n Lyx Lyy μx μy Δx gap_x0 Gy_opt := by
  let f := primalEnvelope (sumSaddle φ); let fStar := sInf (Set.range f)
  have hS_sum := hS.isBlockSmooth_sumSaddle; have hS_stack := hS.isBlockSmooth_stackedSaddle
  have hLyy_nn : 0 ≤ localLip Lyy := localLip_nonneg fun i ↦ (hS i).2.2.2.1.le
  have hLipY_nn : 0 ≤ saddleStackedLipY Lyx Lyy μy := by
    have := localLip_nonneg fun i ↦ (hS i).2.2.1.le
    have := globalLip_nonneg fun i ↦ (hS i).2.2.1.le
    have := hPL.muy_pos; rw [saddleStackedLipY_apply]; positivity
  have hpt : ∀ xStar ∈ optSet f fStar,
      ‖stackedGradY gy (consensusLift n x) (consensusLift n yStar)‖ ≤
        Gy_opt + (saddleStackedLipY Lyx Lyy μy * Real.sqrt n) * dist x xStar := by
    intro xStar hxStar
    have hpt_y : ∀ y0 ∈ optSet (fun y ↦ -sumSaddle φ xStar y) (-f xStar),
        ‖stackedGradY gy (consensusLift n x) (consensusLift n yStar)‖ ≤
          (Gy_opt + localLip Lyx * Real.sqrt n * dist x xStar) +
          (localLip Lyy * Real.sqrt n) * dist yStar y0 := by
      intro y0 hy0
      have hy0_eq : sumSaddle φ xStar y0 = fStar := by
        have h1 : sumSaddle φ xStar y0 = f xStar := by rw [mem_optSet_iff] at hy0; linarith
        rw [h1, mem_optSet_iff.mp hxStar]
      have htri : ‖stackedGradY gy (consensusLift n x) (consensusLift n yStar)‖ ≤
          ‖stackedGradY gy (consensusLift n x) (consensusLift n yStar) -
            stackedGradY gy (consensusLift n xStar) (consensusLift n y0)‖ +
          ‖stackedGradY gy (consensusLift n xStar) (consensusLift n y0)‖ :=
        norm_le_norm_sub_add _ _
      have hlip := (isBlockSmooth_iff.1 hS_stack).2.2.2.2.2.2.2
        (consensusLift n x) (consensusLift n xStar) (consensusLift n yStar) (consensusLift n y0)
      have hcx : ‖consensusLift n x - consensusLift n xStar‖ = Real.sqrt n * dist x xStar := by
        rw [← consensusLift_sub, norm_consensusLift, dist_eq_norm]
      have hcy : ‖consensusLift n yStar - consensusLift n y0‖ = Real.sqrt n * dist yStar y0 := by
        rw [← consensusLift_sub, norm_consensusLift, dist_eq_norm]
      rw [hcx, hcy] at hlip
      have hGy0 := hGy_opt xStar hxStar y0 hy0_eq
      linarith
    have hinf := le_of_forall_mem_dist (hPL.primalArgmax_nonempty hS_sum xStar)
      (mul_nonneg hLyy_nn (Real.sqrt_nonneg (n : ℝ))) hpt_y
    have hstab := primalArgmax_infDist_le hS_sum hPL xStar hyStar
    rw [← dist_eq_norm] at hstab
    have hmul := mul_le_mul_of_nonneg_left hstab (mul_nonneg hLyy_nn (Real.sqrt_nonneg (n : ℝ)))
    have halg : Gy_opt + localLip Lyx * Real.sqrt n * dist x xStar +
        localLip Lyy * Real.sqrt n * (globalLip Lyx / μy * dist x xStar) =
        Gy_opt + (saddleStackedLipY Lyx Lyy μy * Real.sqrt n) * dist x xStar := by
      rw [saddleStackedLipY_apply]; ring
    linarith
  have hinf := le_of_forall_mem_dist
    (optSet_nonempty (hasLipschitzGrad_primalEnvelope_sumSaddle hS hPL)
      (isPolyakLojasiewicz_primalEnvelope_sumSaddle hS hPL))
    (mul_nonneg hLipY_nn (Real.sqrt_nonneg (n : ℝ))) hpt
  rw [mul_assoc] at hinf; rw [detInnerOptGradBound_apply]
  exact hinf.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (sqrt_n_mul_infDist_primal_le hS hPL hΔx hgap0 hx) hLipY_nn) Gy_opt)

private lemma inner_gap_drift_le {Lxx Lxy Lyx Lyy : Fin n → ℝ}
    {φ : Fin n → Ex → Ey → ℝ} {gx : Fin n → Ex → Ey → Ex} {gy : Fin n → Ex → Ey → Ey}
    {μx μy γx εy Δx Δy gap_x0 : ℝ}
    (hS : IsLocalBlockSmoothFamily Lxx Lxy Lyx Lyy φ gx gy)
    (hPL : IsTwoSidedPL μx μy (sumSaddle φ) (sumGradX gx) (sumGradY gy))
    (hγx₀ : 0 ≤ γx) (hεy : 0 ≤ εy) (hgap0 : 0 ≤ gap_x0) {x x' : Ex} {y : Ey}
    (hx : primalEnvelope (sumSaddle φ) x - sInf (Set.range (primalEnvelope (sumSaddle φ))) ≤
      gap_x0 + Δx ^ 2 / (2 * μx * (n : ℝ)))
    (hy : primalEnvelope (sumSaddle φ) x - sumSaddle φ x y ≤ εy + Δy ^ 2 / (2 * μy * (n : ℝ)))
    {g' : Ex} (hg' : ‖g' - primalEnvelopeGrad (sumSaddle φ) (sumGradX gx) x‖ ≤ Δx / Real.sqrt n)
    (hx' : x' = x - γx • g') :
    let Lx := saddleEnvelopeLip Lxx Lxy Lyx μy
    let stepX := γx * (Real.sqrt (2 * Lx * (gap_x0 + Δx ^ 2 / (2 * μx * (n : ℝ)))) +
      Δx / Real.sqrt n)
    primalEnvelope (sumSaddle φ) x' - sumSaddle φ x' y ≤
      (globalLip Lyy / 2) * (Real.sqrt ((2 / μy) * (εy + Δy ^ 2 / (2 * μy * (n : ℝ)))) +
        (globalLip Lyx / μy) * stepX) ^ 2 := by
  intro Lx stepX; let f := primalEnvelope (sumSaddle φ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hμx_pos : 0 < μx := hPL.mux_pos; have hμy_pos : 0 < μy := hPL.muy_pos
  have hS_sum := hS.isBlockSmooth_sumSaddle
  have hL_env := hasLipschitzGrad_primalEnvelope_sumSaddle hS hPL
  have hPL_env := isPolyakLojasiewicz_primalEnvelope_sumSaddle hS hPL
  have hLx_nn : 0 ≤ Lx := by
    have := globalLip_nonneg fun i ↦ (hS i).1.le; have := globalLip_nonneg fun i ↦ (hS i).2.1.le
    have := globalLip_nonneg fun i ↦ (hS i).2.2.1.le
    dsimp only [Lx]; rw [saddleEnvelopeLip_apply]; positivity
  have hgrad_le : ‖primalEnvelopeGrad (sumSaddle φ) (sumGradX gx) x‖ ≤
      Real.sqrt (2 * Lx * (gap_x0 + Δx ^ 2 / (2 * μx * (n : ℝ)))) := by
    obtain ⟨xStar, hxStar⟩ := optSet_nonempty hL_env hPL_env
    have hsq := hL_env.norm_grad_sq_le_two_mul_sub_of_isMin (isMinOn_of_mem_optSet hPL_env hxStar) x
    rw [mem_optSet_iff.mp hxStar] at hsq
    have hbound := hsq.trans (mul_le_mul_of_nonneg_left hx (mul_nonneg zero_le_two hLx_nn))
    have hrad_nn : 0 ≤ 2 * Lx * (gap_x0 + Δx ^ 2 / (2 * μx * (n : ℝ))) := by positivity
    exact le_of_sq_le_sq (by rwa [Real.sq_sqrt hrad_nn]) (Real.sqrt_nonneg _)
  have hstep : ‖x - x'‖ ≤ stepX := by
    rw [hx', sub_sub_cancel, norm_smul, Real.norm_of_nonneg hγx₀]
    have htri := norm_le_norm_sub_add g' (primalEnvelopeGrad (sumSaddle φ) (sumGradX gx) x)
    exact mul_le_mul_of_nonneg_left (by linarith) hγx₀
  have hinf_y : infDist y (optSet (fun y' ↦ -sumSaddle φ x y') (-f x)) ≤
      Real.sqrt ((2 / μy) * (εy + Δy ^ 2 / (2 * μy * (n : ℝ)))) := by
    have hqg := infDist_optSet_sq_le (hS_sum.hasLipschitzGrad_neg_snd x)
      (hPL.isPolyakLojasiewicz_neg_snd hS_sum x) y
    rw [show -sumSaddle φ x y - -f x = f x - sumSaddle φ x y by ring] at hqg
    have hsq := hqg.trans (mul_le_mul_of_nonneg_left hy (div_nonneg zero_le_two hμy_pos.le))
    exact le_of_sq_le_sq (by rwa [Real.sq_sqrt (by positivity)]) (Real.sqrt_nonneg _)
  have hinf_y' : infDist y (optSet (fun y' ↦ -sumSaddle φ x' y') (-f x')) ≤
      Real.sqrt ((2 / μy) * (εy + Δy ^ 2 / (2 * μy * (n : ℝ)))) +
        (globalLip Lyx / μy) * stepX := by
    have hpt1 : ∀ y1 ∈ optSet (fun y' ↦ -sumSaddle φ x y') (-f x),
        infDist y (optSet (fun y' ↦ -sumSaddle φ x' y') (-f x')) ≤
          (globalLip Lyx / μy) * stepX + 1 * dist y y1 := fun y1 hy1 ↦ by
      have hy1_eq : sumSaddle φ x y1 = f x := by rw [mem_optSet_iff] at hy1; linarith
      have hstab := (primalArgmax_infDist_le hS_sum hPL x' hy1_eq).trans
        (mul_le_mul_of_nonneg_left hstep
          (div_nonneg (globalLip_nonneg fun i ↦ (hS i).2.2.1.le) hμy_pos.le))
      have htri := infDist_le_infDist_add_dist (x := y) (y := y1)
        (s := optSet (fun y' ↦ -sumSaddle φ x' y') (-f x'))
      linarith
    linarith [le_of_forall_mem_dist (hPL.primalArgmax_nonempty hS_sum x) zero_le_one hpt1]
  have hLyy_nn : 0 ≤ globalLip Lyy := globalLip_nonneg fun i ↦ (hS i).2.2.2.1.le
  have hgap_pt : ∀ y2 ∈ optSet (fun y' ↦ -sumSaddle φ x' y') (-f x'),
      Real.sqrt (f x' - sumSaddle φ x' y) ≤ 0 + Real.sqrt (globalLip Lyy / 2) * dist y y2 := by
    intro y2 hy2
    have hy2_eq : sumSaddle φ x' y2 = f x' := by rw [mem_optSet_iff] at hy2; linarith
    have hgrad0 : sumGradY gy x' y2 = 0 := gradY_eq_zero_of_eq_primalEnvelope hS_sum hPL hy2_eq
    have hquad := (hS_sum.hasLipschitzGrad_neg_snd x').apply_le_add_inner_add_div_norm_sq y2 y
    rw [hgrad0, neg_zero, inner_zero_left, add_zero, hy2_eq, ← dist_eq_norm] at hquad
    have hsq : f x' - sumSaddle φ x' y ≤ (Real.sqrt (globalLip Lyy / 2) * dist y y2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hLyy_nn zero_le_two)]; linarith
    rw [zero_add]; exact le_of_sq_le_sq
      (by rwa [Real.sq_sqrt (sub_nonneg.2 (le_primalEnvelope hPL x' y))])
      (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
  have hsqrt_le := le_of_forall_mem_dist (hPL.primalArgmax_nonempty hS_sum x')
    (Real.sqrt_nonneg _) hgap_pt
  rw [zero_add] at hsqrt_le
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (hsqrt_le.trans (mul_le_mul_of_nonneg_left hinf_y' (Real.sqrt_nonneg _))) 2
  rwa [Real.sq_sqrt (sub_nonneg.2 (le_primalEnvelope hPL x' y)), mul_pow,
    Real.sq_sqrt (div_nonneg hLyy_nn zero_le_two)] at hsq

private lemma norm_outer_preStep_sub_consensusProj_le {Lxx Lxy Lyx Lyy : Fin n → ℝ}
    {φ : Fin n → Ex → Ey → ℝ} {gx : Fin n → Ex → Ey → Ex} {gy : Fin n → Ex → Ey → Ey}
    {μx μy δ δ'x δ'y εy γx Δy gap_x0 Gx_opt : ℝ}
    {gxTil : NetSpace n Ex → NetSpace n Ey → NetSpace n Ex}
    (hS : IsLocalBlockSmoothFamily Lxx Lxy Lyx Lyy φ gx gy)
    (hPL : IsTwoSidedPL μx μy (sumSaddle φ) (sumGradX gx) (sumGradY gy))
    (hOracleX : IsDetBiasedOracle δ (Function.uncurry (stackedGradX gx)) (Function.uncurry gxTil))
    (hγx₀ : 0 ≤ γx) (hεy : 0 ≤ εy) (hΔy : 0 ≤ Δy) (hgap0 : 0 ≤ gap_x0)
    (hGx_opt : ∀ xStar ∈ optSet (primalEnvelope (sumSaddle φ))
        (sInf (Set.range (primalEnvelope (sumSaddle φ)))),
      ∀ yStar : Ey, sumSaddle φ xStar yStar = sInf (Set.range (primalEnvelope (sumSaddle φ))) →
        ‖stackedGradX gx (consensusLift n xStar) (consensusLift n yStar)‖ ≤ Gx_opt)
    {X : NetSpace n Ex} {Y : NetSpace n Ey}
    (hX : ‖X - consensusProj X‖ ≤ Real.sqrt δ'x) (hY : ‖Y - consensusProj Y‖ ≤ Real.sqrt δ'y)
    (hx_gap : primalEnvelope (sumSaddle φ) (netAvg X) -
        sInf (Set.range (primalEnvelope (sumSaddle φ))) ≤
      gap_x0 + (detSaddleDeltaX n Lxx Lxy μy δ δ'x δ'y εy Δy) ^ 2 / (2 * μx * (n : ℝ)))
    (hy_gap : primalEnvelope (sumSaddle φ) (netAvg X) - sumSaddle φ (netAvg X) (netAvg Y) ≤
      εy + Δy ^ 2 / (2 * μy * (n : ℝ))) :
    let Δx := detSaddleDeltaX n Lxx Lxy μy δ δ'x δ'y εy Δy
    let Z := X - γx • gxTil X Y
    ‖Z - consensusProj Z‖ ^ 2 ≤
      detOuterConsensusBound n Lxx Lxy Lyx μx μy δ'x γx Δx gap_x0 Gx_opt := by
  intro Δx Z; let f := primalEnvelope (sumSaddle φ); let fStar := sInf (Set.range f)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hμy_pos : 0 < μy := hPL.muy_pos
  have hS_sum := hS.isBlockSmooth_sumSaddle; have hS_stack := hS.isBlockSmooth_stackedSaddle
  have hLxx_nn : 0 ≤ localLip Lxx := localLip_nonneg fun i ↦ (hS i).1.le
  have hLxy_nn : 0 ≤ localLip Lxy := localLip_nonneg fun i ↦ (hS i).2.1.le
  have hLipX_nn : 0 ≤ saddleStackedLipX Lxx Lxy Lyx μy := by
    have := globalLip_nonneg fun i ↦ (hS i).2.2.1.le; rw [saddleStackedLipX_apply]; positivity
  have hΔx_nn : 0 ≤ Δx := by
    dsimp only [Δx]; rw [detSaddleDeltaX_apply]; have := hOracleX.1; positivity
  have hinf_y := (norm_netAvg_gradX_sub_primalEnvelopeGrad_le hS hPL hOracleX hεy hΔy hX hY
    hy_gap).2
  have hsqrt_y : Real.sqrt n *
      infDist (netAvg Y) (optSet (fun y ↦ -sumSaddle φ (netAvg X) y) (-f (netAvg X))) ≤
      Real.sqrt (2 * (n : ℝ) * εy / μy) + Δy / μy := by
    have hsn_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    refine (mul_le_mul_of_nonneg_left hinf_y (Real.sqrt_nonneg n)).trans_eq ?_
    rw [mul_add, ← Real.sqrt_mul hn_pos.le,
      show (n : ℝ) * (2 * εy / μy) = 2 * (n : ℝ) * εy / μy by ring]
    congr 1; have := hμy_pos.ne'; field_simp
  have hgx_pt : ∀ xStar ∈ optSet f fStar, ‖gxTil X Y‖ ≤
      (Gx_opt + Δx) + (saddleStackedLipX Lxx Lxy Lyx μy * Real.sqrt n) * dist (netAvg X) xStar := by
    intro xStar hxStar
    have hpt_yk : ∀ yk ∈ optSet (fun y ↦ -sumSaddle φ (netAvg X) y) (-f (netAvg X)),
        ‖gxTil X Y‖ ≤ (Gx_opt + δ + localLip Lxx * Real.sqrt δ'x + localLip Lxy * Real.sqrt δ'y +
          saddleStackedLipX Lxx Lxy Lyx μy * Real.sqrt n * dist (netAvg X) xStar) +
          (localLip Lxy * Real.sqrt n) * dist (netAvg Y) yk := fun yk hyk ↦ by
      have hyk_eq : sumSaddle φ (netAvg X) yk = f (netAvg X) := by
        rw [mem_optSet_iff] at hyk; linarith
      have hpt_y0 : ∀ y0 ∈ optSet (fun y ↦ -sumSaddle φ xStar y) (-f xStar),
          ‖gxTil X Y‖ ≤ (Gx_opt + δ + localLip Lxx * Real.sqrt δ'x + localLip Lxy * Real.sqrt δ'y +
            localLip Lxy * Real.sqrt n * dist (netAvg Y) yk +
            localLip Lxx * Real.sqrt n * dist (netAvg X) xStar) +
            (localLip Lxy * Real.sqrt n) * dist yk y0 := fun y0 hy0 ↦ by
        have hy0_eq : sumSaddle φ xStar y0 = fStar := by
          have h1 : sumSaddle φ xStar y0 = f xStar := by rw [mem_optSet_iff] at hy0; linarith
          rw [h1, mem_optSet_iff.mp hxStar]
        have h1 := norm_le_norm_sub_add (gxTil X Y) (stackedGradX gx X Y)
        have h2 := norm_le_norm_sub_add (stackedGradX gx X Y)
          (stackedGradX gx (consensusLift n xStar) (consensusLift n y0))
        have hlip := (isBlockSmooth_iff.1 hS_stack).2.2.2.2.2.2.1 X (consensusLift n xStar) Y
          (consensusLift n y0)
        have hX_tri : ‖X - consensusLift n xStar‖ ≤
            Real.sqrt δ'x + Real.sqrt n * dist (netAvg X) xStar := by
          have h3 := norm_sub_le_norm_sub_add_norm_sub X (consensusProj X) (consensusLift n xStar)
          have h4 : ‖consensusProj X - consensusLift n xStar‖ =
              Real.sqrt n * dist (netAvg X) xStar := by
            rw [consensusProj_def, ← consensusLift_sub, norm_consensusLift, dist_eq_norm]
          linarith
        have hY_tri : ‖Y - consensusLift n y0‖ ≤
            Real.sqrt δ'y + Real.sqrt n * (dist (netAvg Y) yk + dist yk y0) := by
          have h3 := norm_sub_le_norm_sub_add_norm_sub Y (consensusProj Y) (consensusLift n y0)
          have h4 : ‖consensusProj Y - consensusLift n y0‖ = Real.sqrt n * dist (netAvg Y) y0 := by
            rw [consensusProj_def, ← consensusLift_sub, norm_consensusLift, dist_eq_norm]
          linarith [mul_le_mul_of_nonneg_left (dist_triangle (netAvg Y) yk y0) (Real.sqrt_nonneg n)]
        have hhor : ‖gxTil X Y - stackedGradX gx X Y‖ ≤ δ := hOracleX.2 (X, Y)
        have hG0 := hGx_opt xStar hxStar y0 hy0_eq
        have hmX := mul_le_mul_of_nonneg_left hX_tri hLxx_nn
        have hmY := mul_le_mul_of_nonneg_left hY_tri hLxy_nn
        linarith
      have hinf0 := le_of_forall_mem_dist (hPL.primalArgmax_nonempty hS_sum xStar)
        (mul_nonneg hLxy_nn (Real.sqrt_nonneg (n : ℝ))) hpt_y0
      have hstab := primalArgmax_infDist_le hS_sum hPL xStar hyk_eq
      rw [← dist_eq_norm] at hstab
      have hmul := mul_le_mul_of_nonneg_left hstab (mul_nonneg hLxy_nn (Real.sqrt_nonneg (n : ℝ)))
      have halg : localLip Lxx * Real.sqrt n * dist (netAvg X) xStar +
          localLip Lxy * Real.sqrt n * (globalLip Lyx / μy * dist (netAvg X) xStar) =
          saddleStackedLipX Lxx Lxy Lyx μy * Real.sqrt n * dist (netAvg X) xStar := by
        rw [saddleStackedLipX_apply]; ring
      linarith
    have hinf_k := le_of_forall_mem_dist (hPL.primalArgmax_nonempty hS_sum (netAvg X))
      (mul_nonneg hLxy_nn (Real.sqrt_nonneg (n : ℝ))) hpt_yk
    have hmul_y := mul_le_mul_of_nonneg_left hsqrt_y hLxy_nn
    rw [← mul_assoc] at hmul_y; dsimp only [Δx]; rw [detSaddleDeltaX_apply]; linarith
  have hgx_inf := le_of_forall_mem_dist
    (optSet_nonempty (hasLipschitzGrad_primalEnvelope_sumSaddle hS hPL)
      (isPolyakLojasiewicz_primalEnvelope_sumSaddle hS hPL))
    (mul_nonneg hLipX_nn (Real.sqrt_nonneg (n : ℝ))) hgx_pt
  have hgx_bound : ‖gxTil X Y‖ ≤ Gx_opt + Δx + saddleStackedLipX Lxx Lxy Lyx μy *
      (Real.sqrt ((2 / μx) * ((n : ℝ) * gap_x0)) + Δx / μx) := by
    rw [mul_assoc] at hgx_inf
    exact hgx_inf.trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (sqrt_n_mul_infDist_primal_le hS hPL hΔx_nn hgap0 hx_gap) hLipX_nn) (Gx_opt + Δx))
  have hproj_le := norm_sub_consensusProj_le_of_mem_consensusSubspace Z
    (consensusProj_mem_consensusSubspace X)
  have hZ_step : ‖Z - consensusProj X‖ ≤ ‖X - consensusProj X‖ + γx * ‖gxTil X Y‖ := by
    rw [show Z - consensusProj X = (X - consensusProj X) - γx • gxTil X Y by dsimp only [Z]; abel]
    exact (norm_sub_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg hγx₀])
  have hZ_norm : ‖Z - consensusProj Z‖ ≤
      detOuterConsensusBoundSqrt n Lxx Lxy Lyx μx μy δ'x γx Δx gap_x0 Gx_opt := by
    rw [detOuterConsensusBoundSqrt_apply]
    have hmul := mul_le_mul_of_nonneg_left hgx_bound hγx₀
    have halg : γx * (Gx_opt + Δx + saddleStackedLipX Lxx Lxy Lyx μy *
        (Real.sqrt ((2 / μx) * ((n : ℝ) * gap_x0)) + Δx / μx)) =
        γx * Gx_opt + γx * (1 + saddleStackedLipX Lxx Lxy Lyx μy / μx) * Δx +
          γx * saddleStackedLipX Lxx Lxy Lyx μy * Real.sqrt ((2 / μx) * ((n : ℝ) * gap_x0)) := by
      ring
    linarith
  rw [detOuterConsensusBound_apply]; exact pow_le_pow_left₀ (norm_nonneg _) hZ_norm 2

omit [NeZero n] in
private lemma detConsensusBound_mono_gap {L : Fin n → ℝ} {μ δ δ' γ gap₁ gap₂ Gopt : ℝ}
    (hL : ∀ i, 0 ≤ L i) (hμ : 0 < μ) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hGopt : 0 ≤ Gopt)
    (hle : gap₁ ≤ gap₂) :
    detConsensusBound L μ δ δ' γ gap₁ Gopt ≤ detConsensusBound L μ δ δ' γ gap₂ Gopt := by
  have hLl_nn : 0 ≤ localLip L := localLip_nonneg hL
  have hs1_nn : 0 ≤ detConsensusBoundSqrt L μ δ δ' γ gap₁ Gopt := by
    rw [detConsensusBoundSqrt_apply]; positivity
  have hs_le : detConsensusBoundSqrt L μ δ δ' γ gap₁ Gopt ≤
      detConsensusBoundSqrt L μ δ δ' γ gap₂ Gopt := by
    rw [detConsensusBoundSqrt_apply, detConsensusBoundSqrt_apply]
    have hsqrt := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hle (div_nonneg zero_le_two hμ.le))
    linarith [mul_le_mul_of_nonneg_left hsqrt (mul_nonneg hγ hLl_nn)]
  rw [detConsensusBound_apply, detConsensusBound_apply]; exact pow_le_pow_left₀ hs1_nn hs_le 2

end DriftHelpers

/-- **Main Deterministic Decentralized MGDA Convergence Theorem:** under local block smoothness,
two-sided Polyak–Łojasiewicz conditions, deterministic `δ`-biased stacked gradient oracles, and a
time-varying mixing sequence `W`, multi-step gradient descent ascent with consensus using repaired
envelope smoothness `Lx`, uniform inner gap bound `detInnerGapBound`, uniform consensus bounds
`D_X, D_Y`, and final inner-loop polish at `X^{Nx}` achieves both primal and dual accuracy and
consensus guarantees. -/
theorem theorem_main_theorem_sp_det {n : ℕ} [NeZero n] {Ex Ey : Type*}
    [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex] [CompleteSpace Ex]
    [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey]
    {Lxx Lxy Lyx Lyy : Fin n → ℝ} {φ : Fin n → Ex → Ey → ℝ}
    {gx : Fin n → Ex → Ey → Ex} {gy : Fin n → Ex → Ey → Ey}
    {μx μy δ δ'x δ'y εx εy Gx_opt Gy_opt : ℝ}
    {gxTil : NetSpace n Ex → NetSpace n Ey → NetSpace n Ex}
    {gyTil : NetSpace n Ex → NetSpace n Ey → NetSpace n Ey}
    {G : ℕ → SimpleGraph (Fin n)} {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {τ : ℕ} {lam : ℝ}
    {X₀ : NetSpace n Ex} {Y₀ : NetSpace n Ey}
    (hS : IsLocalBlockSmoothFamily Lxx Lxy Lyx Lyy φ gx gy)
    (hPL : IsTwoSidedPL μx μy (sumSaddle φ) (sumGradX gx) (sumGradY gy))
    (hOracleX : IsDetBiasedOracle δ (Function.uncurry (stackedGradX gx)) (Function.uncurry gxTil))
    (hOracleY : IsDetBiasedOracle δ (Function.uncurry (stackedGradY gy)) (Function.uncurry gyTil))
    (hW : IsMixingMatrixSeq G W τ lam)
    (hδ'x : 0 < δ'x) (hδ'y : 0 < δ'y) (hεx : 0 < εx) (hεy : 0 < εy)
    (hX₀ : X₀ ∈ consensusSubspace n Ex) (hY₀ : Y₀ ∈ consensusSubspace n Ey)
    (hGx_opt : ∀ xStar ∈ optSet (primalEnvelope (sumSaddle φ))
        (sInf (Set.range (primalEnvelope (sumSaddle φ)))),
      ∀ yStar : Ey, sumSaddle φ xStar yStar = sInf (Set.range (primalEnvelope (sumSaddle φ))) →
        ‖stackedGradX gx (consensusLift n xStar) (consensusLift n yStar)‖ ≤ Gx_opt)
    (hGy_opt : ∀ xStar ∈ optSet (primalEnvelope (sumSaddle φ))
        (sInf (Set.range (primalEnvelope (sumSaddle φ)))),
      ∀ yStar : Ey, sumSaddle φ xStar yStar = sInf (Set.range (primalEnvelope (sumSaddle φ))) →
        ‖stackedGradY gy (consensusLift n xStar) (consensusLift n yStar)‖ ≤ Gy_opt) :
    let f := primalEnvelope (sumSaddle φ); let fStar := sInf (Set.range f)
    let Lx := saddleEnvelopeLip Lxx Lxy Lyx μy; let γx := Lx⁻¹; let γy := (globalLip Lyy)⁻¹
    let Δy := detSaddleDeltaY Lyx Lyy δ δ'x δ'y
    let Δx := detSaddleDeltaX n Lxx Lxy μy δ δ'x δ'y εy Δy
    let gap_x0 := f (netAvg X₀) - fStar
    let gap_y0 := f (netAvg X₀) - sumSaddle φ (netAvg X₀) (netAvg Y₀)
    let gap_y := detInnerGapBound n Lxx Lxy Lyx Lyy μx μy γx εy Δx Δy gap_x0 gap_y0
    let D_Y := detInnerConsensusBound n Lxx Lxy Lyx Lyy μx μy δ δ'x δ'y γx γy εy Δx Δy
      gap_x0 gap_y0 Gy_opt
    let D_X := detOuterConsensusBound n Lxx Lxy Lyx μx μy δ'x γx Δx gap_x0 Gx_opt
    let Nx := gradSteps Lx μx gap_x0 εx; let Ny := gradSteps (globalLip Lyy) μy gap_y εy
    let Tx := commSteps τ lam D_X δ'x; let Ty := commSteps τ lam D_Y δ'y
    let X_out := (mgdaIterDet W gxTil gyTil γx γy Ny (fun _ ↦ Tx) (fun _ _ ↦ Ty) X₀ Y₀ Nx).1
    let Y_out := mgdaFinalDualDet W gxTil gyTil γx γy Nx Ny (fun _ ↦ Tx) (fun _ _ ↦ Ty) X₀ Y₀
    (f (netAvg X_out) - fStar ≤ εx + Δx ^ 2 / (2 * μx * (n : ℝ)) ∧
      ‖X_out - consensusProj X_out‖ ≤ Real.sqrt δ'x) ∧
    (f (netAvg X_out) - sumSaddle φ (netAvg X_out) (netAvg Y_out) ≤
      εy + Δy ^ 2 / (2 * μy * (n : ℝ)) ∧
      ‖Y_out - consensusProj Y_out‖ ≤ Real.sqrt δ'y) := by
  intro f fStar Lx γx γy Δy Δx gap_x0 gap_y0 gap_y D_Y D_X Nx Ny Tx Ty X_out Y_out
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hμx_pos : 0 < μx := hPL.mux_pos; have hμy_pos : 0 < μy := hPL.muy_pos
  have hS_sum := hS.isBlockSmooth_sumSaddle
  have hL_env : TauCeti.HasLipschitzGrad Lx f (primalEnvelopeGrad (sumSaddle φ) (sumGradX gx)) :=
    hasLipschitzGrad_primalEnvelope_sumSaddle hS hPL
  have hPL_env := isPolyakLojasiewicz_primalEnvelope_sumSaddle hS hPL
  have hLyy_pos : 0 < globalLip Lyy := globalLip_pos fun i ↦ (hS i).2.2.2.1
  have hLx_pos : 0 < Lx := by
    have := globalLip_pos fun i ↦ (hS i).1; have := globalLip_nonneg fun i ↦ (hS i).2.1.le
    have := globalLip_nonneg fun i ↦ (hS i).2.2.1.le
    dsimp only [Lx]; rw [saddleEnvelopeLip_apply]; positivity
  have hγx_nn : 0 ≤ γx := (inv_pos.mpr hLx_pos).le
  have hγy_nn : 0 ≤ γy := (inv_pos.mpr hLyy_pos).le
  have hΔy_nn : 0 ≤ Δy := by
    have := localLip_nonneg fun i ↦ (hS i).2.2.1.le
    have := localLip_nonneg fun i ↦ (hS i).2.2.2.1.le; have := hOracleY.1
    dsimp only [Δy]; rw [detSaddleDeltaY_apply]; positivity
  have hΔx_nn : 0 ≤ Δx := by
    have := localLip_nonneg fun i ↦ (hS i).1.le; have := localLip_nonneg fun i ↦ (hS i).2.1.le
    have := hOracleX.1; dsimp only [Δx]; rw [detSaddleDeltaX_apply]; positivity
  have hgap_x0_nn : 0 ≤ gap_x0 := hPL_env.sub_nonneg (netAvg X₀)
  have hgap_y_nn : 0 ≤ gap_y :=
    (sub_nonneg.2 (le_primalEnvelope hPL (netAvg X₀) (netAvg Y₀))).trans (le_max_left _ _)
  have hGy_opt_nn : 0 ≤ Gy_opt := by
    obtain ⟨xStar, hxStar⟩ := optSet_nonempty hL_env hPL_env
    obtain ⟨yStar, hyStar⟩ := hPL.exists_eq_primalEnvelope hS_sum xStar
    exact (norm_nonneg _).trans (hGy_opt xStar hxStar yStar
      (hyStar.trans (mem_optSet_iff.mp hxStar)))
  have hGy_bnd_nn : 0 ≤ detInnerOptGradBound n Lyx Lyy μx μy Δx gap_x0 Gy_opt := by
    have := localLip_nonneg fun i ↦ (hS i).2.2.1.le
    have := localLip_nonneg fun i ↦ (hS i).2.2.2.1.le
    have := globalLip_nonneg fun i ↦ (hS i).2.2.1.le
    rw [detInnerOptGradBound_apply, saddleStackedLipY_apply]; positivity
  let iter := mgdaIterDet W gxTil gyTil γx γy Ny (fun _ ↦ Tx) (fun _ _ ↦ Ty) X₀ Y₀
  have hinner : ∀ (t₀ : ℕ) (X : NetSpace n Ex) (Y : NetSpace n Ey),
      ‖X - consensusProj X‖ ≤ Real.sqrt δ'x → ‖Y - consensusProj Y‖ ≤ Real.sqrt δ'y →
      f (netAvg X) - fStar ≤ gap_x0 + Δx ^ 2 / (2 * μx * (n : ℝ)) →
      f (netAvg X) - sumSaddle φ (netAvg X) (netAvg Y) ≤ gap_y →
      let Y' := mgdaInnerDet W gyTil γy (fun _ ↦ Ty) t₀ X Y Ny
      ‖Y' - consensusProj Y'‖ ≤ Real.sqrt δ'y ∧
        f (netAvg X) - sumSaddle φ (netAvg X) (netAvg Y') ≤
          εy + Δy ^ 2 / (2 * μy * (n : ℝ)) := by
    intro t₀ X Y hX hY hx_gap hy_gap Y'
    have hGy_X : ∀ yStar : Ey, sumSaddle φ (netAvg X) yStar = f (netAvg X) →
        ‖stackedGradY gy (consensusProj X) (consensusLift n yStar)‖ ≤
          detInnerOptGradBound n Lyx Lyy μx μy Δx gap_x0 Gy_opt := fun yStar hyStar ↦ by
      rw [consensusProj_def]
      exact norm_stackedGradY_opt_le hS hPL hΔx_nn hgap_x0_nn hGy_opt hx_gap hyStar
    have hD_le : detConsensusBound Lyy μy (δ + localLip Lyx * Real.sqrt δ'x) δ'y γy
        ((n : ℝ) * (f (netAvg X) - sumSaddle φ (netAvg X) (netAvg Y)))
        (detInnerOptGradBound n Lyx Lyy μx μy Δx gap_x0 Gy_opt) ≤ D_Y := by
      dsimp only [D_Y]; rw [detInnerConsensusBound_apply]
      exact detConsensusBound_mono_gap (fun i ↦ (hS i).2.2.2.1.le) hμy_pos
        (add_nonneg hOracleY.1
          (mul_nonneg (localLip_nonneg fun i ↦ (hS i).2.2.1.le) (Real.sqrt_nonneg δ'x)))
        hγy_nn hGy_bnd_nn (mul_le_mul_of_nonneg_left hy_gap hn_pos.le)
    obtain ⟨hY_cons, hY_rate⟩ := mgdaInnerDet_guarantee t₀ hS hPL hOracleY hW hδ'y hγy_nn le_rfl
      hX hY hGy_X (fun _ ↦ dvd_commSteps τ lam D_Y δ'y)
      (fun _ ↦ commSteps_mono_D hW.lam_pos hδ'y (detConsensusBound_nonneg _ _ _ _ _ _ _) hD_le)
    refine ⟨hY_cons Ny, ?_⟩
    by_cases hne : ∃ y : Ey, -sumSaddle φ (netAvg X) y ≠ -f (netAvg X)
    · obtain ⟨yStar, hyStar⟩ := hPL.primalArgmax_nonempty hS_sum (netAvg X)
      have hμyL := mu_le_of_hasLipschitzGrad_of_isPolyakLojasiewicz
        (hS_sum.hasLipschitzGrad_neg_snd (netAvg X))
        (hPL.isPolyakLojasiewicz_neg_snd hS_sum (netAvg X)) hyStar hne
      have h1_nn : 0 ≤ 1 - μy / globalLip Lyy := sub_nonneg.2 ((div_le_one hLyy_pos).2 hμyL)
      have hrate_Ny := hY_rate Ny; rw [inv_mul_eq_div (globalLip Lyy) μy] at hrate_Ny
      have hdecay := pow_one_sub_div_mul_le_of_gradSteps_le hLyy_pos hμy_pos hμyL hgap_y_nn hεy
        (le_rfl : Ny ≤ Ny)
      linarith [mul_le_mul_of_nonneg_left hy_gap (pow_nonneg h1_nn Ny)]
    · push Not at hne
      rw [show f (netAvg X) - sumSaddle φ (netAvg X) (netAvg Y') = 0 by linarith [hne (netAvg Y')]]
      positivity
  have havg_step : ∀ j : ℕ, netAvg (iter (j + 1)).1 =
      netAvg (iter j).1 - γx • netAvg (gxTil (iter j).1 (iter (j + 1)).2) := fun j ↦ by
    dsimp only [iter]; rw [mgdaIterDet_succ]
    exact (netAvg_consensusRun hW.one_vecMul _ _ _).trans (by rw [netAvg_sub, netAvg_smul])
  have he_sq : (Δx / Real.sqrt n) ^ 2 / (2 * μx) = Δx ^ 2 / (2 * μx * (n : ℝ)) := by
    rw [div_pow, Real.sq_sqrt hn_pos.le]; have := hμx_pos.ne'; have := hn_pos.ne'; field_simp
  have hinv : ∀ k : ℕ, ‖(iter k).1 - consensusProj (iter k).1‖ ≤ Real.sqrt δ'x ∧
      ‖(iter k).2 - consensusProj (iter k).2‖ ≤ Real.sqrt δ'y ∧
      f (netAvg (iter k).1) - fStar ≤ gap_x0 + Δx ^ 2 / (2 * μx * (n : ℝ)) ∧
      f (netAvg (iter k).1) - sumSaddle φ (netAvg (iter k).1) (netAvg (iter k).2) ≤ gap_y ∧
      ∀ j < k, ‖netAvg (gxTil (iter j).1 (iter (j + 1)).2) -
          primalEnvelopeGrad (sumSaddle φ) (sumGradX gx) (netAvg (iter j).1)‖ ≤
        Δx / Real.sqrt n := fun k ↦ by
    induction k with
    | zero =>
      have hX₀_n : ‖X₀ - consensusProj X₀‖ ≤ Real.sqrt δ'x := by
        rw [mem_consensusSubspace_iff.mp hX₀, sub_self, norm_zero]; exact Real.sqrt_nonneg _
      have hY₀_n : ‖Y₀ - consensusProj Y₀‖ ≤ Real.sqrt δ'y := by
        rw [mem_consensusSubspace_iff.mp hY₀, sub_self, norm_zero]; exact Real.sqrt_nonneg _
      have hnn : 0 ≤ Δx ^ 2 / (2 * μx * (n : ℝ)) := by positivity
      exact ⟨hX₀_n, hY₀_n, by change gap_x0 ≤ gap_x0 + _; linarith,
        le_max_left _ _, fun j hj ↦ False.elim (Nat.not_lt_zero j hj)⟩
    | succ k ih =>
      obtain ⟨hXk, hYk, hfxk, hgap_yk, herr_prev⟩ := ih
      set t₀ := mgdaOuterClock Ny (fun _ ↦ Tx) (fun _ _ ↦ Ty) k
      obtain ⟨hY'_cons, hY'_gap⟩ := hinner t₀ (iter k).1 (iter k).2 hXk hYk hfxk hgap_yk
      have herr_k := (norm_netAvg_gradX_sub_primalEnvelopeGrad_le hS hPL hOracleX hεy.le hΔy_nn
        hXk hY'_cons hY'_gap).1
      have herr_all : ∀ j < k + 1, ‖netAvg (gxTil (iter j).1 (iter (j + 1)).2) -
          primalEnvelopeGrad (sumSaddle φ) (sumGradX gx) (netAvg (iter j).1)‖ ≤
          Δx / Real.sqrt n := fun j hj ↦
        (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (herr_prev j) (fun h ↦ h ▸ herr_k)
      have hiter_f := inexact_pl_descent_iter_le hL_env hLx_pos hPL_env hγx_nn le_rfl
        (x := fun j ↦ netAvg (iter j).1) (g' := fun j ↦ netAvg (gxTil (iter j).1 (iter (j + 1)).2))
        (fun j _ ↦ havg_step j) herr_all
      have hfx_next : f (netAvg (iter (k + 1)).1) - fStar ≤
          gap_x0 + Δx ^ 2 / (2 * μx * (n : ℝ)) := by
        rw [he_sq] at hiter_f; have h0 : netAvg (iter 0).1 = netAvg X₀ := rfl
        rw [h0] at hiter_f
        linarith [pow_one_sub_mul_sub_le_self hL_env hLx_pos hPL_env hγx_nn le_rfl
          (netAvg X₀) (k + 1)]
      have hZ_sq := norm_outer_preStep_sub_consensusProj_le hS hPL hOracleX hγx_nn hεy.le hΔy_nn
        hgap_x0_nn hGx_opt hXk hY'_cons hfxk hY'_gap
      have hX_next : ‖(iter (k + 1)).1 - consensusProj (iter (k + 1)).1‖ ≤ Real.sqrt δ'x := by
        have hstep_eq : (iter (k + 1)).1 = consensusRun W (t₀ + commClock (fun _ ↦ Ty) Ny) Tx
            ((iter k).1 - γx • gxTil (iter k).1 (iter (k + 1)).2) := rfl
        rw [hstep_eq, consensusProj_consensusRun hW.one_vecMul]
        exact hW.norm_consensusRun_sub_consensusProj_le_sqrt_of_commSteps_le _ hδ'x
          (dvd_commSteps τ lam D_X δ'x) le_rfl hZ_sq
      have hgap_next : f (netAvg (iter (k + 1)).1) -
          sumSaddle φ (netAvg (iter (k + 1)).1) (netAvg (iter (k + 1)).2) ≤ gap_y :=
        (inner_gap_drift_le hS hPL hγx_nn hεy.le hgap_x0_nn hfxk hY'_gap herr_k
          (havg_step k)).trans (by
            dsimp only [gap_y]; rw [detInnerGapBound_apply]; exact le_max_right _ _)
      exact ⟨hX_next, hY'_cons, hfx_next, hgap_next, herr_all⟩
  obtain ⟨hX_out, hY_Nx, hfx_Nx, hgap_Nx, herr_Nx⟩ := hinv Nx
  have hprimal_out : f (netAvg X_out) - fStar ≤ εx + Δx ^ 2 / (2 * μx * (n : ℝ)) := by
    have hiter_N := inexact_pl_descent_iter_le hL_env hLx_pos hPL_env hγx_nn le_rfl
      (x := fun j ↦ netAvg (iter j).1) (g' := fun j ↦ netAvg (gxTil (iter j).1 (iter (j + 1)).2))
      (fun j _ ↦ havg_step j) herr_Nx
    rw [he_sq, inv_mul_eq_div Lx μx] at hiter_N
    have hdecay_N : (1 - μx / Lx) ^ Nx * gap_x0 ≤ εx := by
      by_cases hne : ∃ x : Ex, f x ≠ fStar
      · obtain ⟨xStar, hxStar⟩ := optSet_nonempty hL_env hPL_env
        exact pow_one_sub_div_mul_le_of_gradSteps_le hLx_pos hμx_pos
          (mu_le_of_hasLipschitzGrad_of_isPolyakLojasiewicz hL_env hPL_env hxStar hne)
          hgap_x0_nn hεx le_rfl
      · push Not at hne
        rw [show gap_x0 = 0 by change f (netAvg X₀) - fStar = 0; rw [hne (netAvg X₀), sub_self],
          mul_zero]
        exact hεx.le
    have h0 : netAvg (iter 0).1 = netAvg X₀ := rfl
    rw [h0] at hiter_N; linarith
  obtain ⟨hY_out_cons, hY_out_gap⟩ := hinner
    (mgdaOuterClock Ny (fun _ ↦ Tx) (fun _ _ ↦ Ty) Nx) (iter Nx).1 (iter Nx).2
    hX_out hY_Nx hfx_Nx hgap_Nx
  dsimp only [Y_out]
  rw [mgdaFinalDualDet_def W gxTil gyTil γx γy Nx Ny (fun _ ↦ Tx) (fun _ _ ↦ Ty) X₀ Y₀]
  exact ⟨⟨hprimal_out, hX_out⟩, ⟨hY_out_gap, hY_out_cons⟩⟩

end MainTheoremSPDet

/-! ### 5. Literal Deterministic Outer Error Formula and Verified Counterexamples -/

section Erratum3Counterexamples

/-- Literal deterministic outer gradient inexactness formula `Δ_x` from the paper. -/
noncomputable def paperDetSaddleDeltaX (n : ℕ) (Lxx Lxy : Fin n → ℝ)
    (μy δ δ'x δ'y εy Δy : ℝ) : ℝ :=
  δ + localLip Lxx * Real.sqrt δ'x +
    localLip Lxy * (Real.sqrt (εy / (2 * μy)) + Δy / (2 * μy * Real.sqrt n) + Real.sqrt δ'y)

/-- Defining formula for `paperDetSaddleDeltaX`. -/
theorem paperDetSaddleDeltaX_def (n : ℕ) (Lxx Lxy : Fin n → ℝ) (μy δ δ'x δ'y εy Δy : ℝ) :
    paperDetSaddleDeltaX n Lxx Lxy μy δ δ'x δ'y εy Δy = δ + localLip Lxx * Real.sqrt δ'x +
      localLip Lxy * (Real.sqrt (εy / (2 * μy)) + Δy / (2 * μy * Real.sqrt n) +
        Real.sqrt δ'y) := by rfl

/-- Evaluation lemma for `paperDetSaddleDeltaX`. -/
@[simp, grind =] theorem paperDetSaddleDeltaX_apply (n : ℕ) (Lxx Lxy : Fin n → ℝ)
    (μy δ δ'x δ'y εy Δy : ℝ) :
    paperDetSaddleDeltaX n Lxx Lxy μy δ δ'x δ'y εy Δy = δ + localLip Lxx * Real.sqrt δ'x +
      localLip Lxy * (Real.sqrt (εy / (2 * μy)) + Δy / (2 * μy * Real.sqrt n) +
        Real.sqrt δ'y) := by rfl

private lemma isLocalBlockSmoothFamily_const_coupledQuad (n : ℕ) :
    IsLocalBlockSmoothFamily (fun _ : Fin n ↦ (1 : ℝ)) (fun _ ↦ 10) (fun _ ↦ 10) (fun _ ↦ 1)
      (fun _ ↦ coupledQuadSaddle) (fun _ ↦ coupledQuadGradX) (fun _ ↦ coupledQuadGradY) :=
  fun _ ↦ ⟨by norm_num, by norm_num, by norm_num, by norm_num, isBlockSmooth_coupledQuadSaddle⟩

private lemma sumSaddle_const_eq {n : ℕ} [NeZero n] {Ex Ey : Type*} (φ₀ : Ex → Ey → ℝ) :
    sumSaddle (fun _ : Fin n ↦ φ₀) = φ₀ := by
  ext x y; have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp [sumSaddle_apply, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hn]

private lemma sumGradX_const_eq {n : ℕ} [NeZero n] {Ex Ey : Type*} [NormedAddCommGroup Ex]
    [InnerProductSpace ℝ Ex] (gx₀ : Ex → Ey → Ex) : sumGradX (fun _ : Fin n ↦ gx₀) = gx₀ := by
  ext x y; have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp [sumGradX_apply, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn]

private lemma sumGradY_const_eq {n : ℕ} [NeZero n] {Ex Ey : Type*} [NormedAddCommGroup Ey]
    [InnerProductSpace ℝ Ey] (gy₀ : Ex → Ey → Ey) : sumGradY (fun _ : Fin n ↦ gy₀) = gy₀ := by
  ext x y; have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp [sumGradY_apply, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn]

private lemma isMixingMatrixSeq_one :
    IsMixingMatrixSeq (fun _ ↦ (⊤ : SimpleGraph (Fin 1)))
      (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 (1 / 2) := by
  refine ⟨Nat.zero_lt_one, by norm_num, by norm_num,
    fun _ _ _ hij hnadj ↦ False.elim (hnadj hij), fun _ ↦ by simp, fun _ ↦ by simp,
    fun k _ x ↦ ?_⟩
  have hx0 : x - consensusProj x = 0 := by
    ext i; fin_cases i; simp [consensusProj_apply, netAvg_def]
  have hwin : windowProd (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) k 1 = 1 := by
    simp [windowProd_def, Matrix.transitionProd_succ]
  rw [hwin, Matrix.kronIdMap_id, LinearMap.id_apply, hx0, norm_zero, mul_zero]

private lemma consensusRun_one {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (t₀ T : ℕ) (Z : NetSpace 1 E) :
    consensusRun (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) t₀ T Z = Z := by
  induction T with
  | zero => rfl
  | succ T ih => ext i; fin_cases i; simp [consensusRun_succ_apply, ih]

/-- **Counterexample 3a (missing `2 * √n` factor in `paperDetSaddleDeltaX`):** on `n = 2`,
`Ex = Ey = ℝ`, with identical `coupledQuadSaddle` node payoffs, `δ = δ'x = δ'y = 0`, and
`εy = 1 / 2`, the consensus states `X = (0, 0)` and `Y = (1, 1)` attain exact inner gap
`f(0) - φ(0, 1) = 1 / 2 = εy` while `‖netAvg (stackedGradX gx X Y) - ∇f(0)‖ = 10`, strictly
exceeding `paperDetSaddleDeltaX ... / √2 = 5 / √2`. -/
theorem erratum3_counterexample_det_deltaX :
    let Lxx : Fin 2 → ℝ := fun _ ↦ 1; let Lxy : Fin 2 → ℝ := fun _ ↦ 10
    let Lyx : Fin 2 → ℝ := fun _ ↦ 10; let Lyy : Fin 2 → ℝ := fun _ ↦ 1
    let φ : Fin 2 → ℝ → ℝ → ℝ := fun _ ↦ coupledQuadSaddle
    let gx : Fin 2 → ℝ → ℝ → ℝ := fun _ ↦ coupledQuadGradX
    let gy : Fin 2 → ℝ → ℝ → ℝ := fun _ ↦ coupledQuadGradY
    let X : NetSpace 2 ℝ := consensusLift 2 (0 : ℝ)
    let Y : NetSpace 2 ℝ := consensusLift 2 (1 : ℝ)
    let εy : ℝ := 1 / 2; let Δy := detSaddleDeltaY Lyx Lyy 0 0 0
    IsLocalBlockSmoothFamily Lxx Lxy Lyx Lyy φ gx gy ∧
      IsTwoSidedPL 1 1 (sumSaddle φ) (sumGradX gx) (sumGradY gy) ∧
      IsDetBiasedOracle 0 (Function.uncurry (stackedGradX gx))
        (Function.uncurry (stackedGradX gx)) ∧
      X ∈ consensusSubspace 2 ℝ ∧ Y ∈ consensusSubspace 2 ℝ ∧
      primalEnvelope (sumSaddle φ) (netAvg X) - sumSaddle φ (netAvg X) (netAvg Y) = εy ∧
      paperDetSaddleDeltaX 2 Lxx Lxy 1 0 0 0 εy Δy / Real.sqrt 2 <
        ‖netAvg (stackedGradX gx X Y) -
          primalEnvelopeGrad (sumSaddle φ) (sumGradX gx) (netAvg X)‖ := by
  intro Lxx Lxy Lyx Lyy φ gx gy X Y εy Δy
  have hsum_φ : sumSaddle φ = coupledQuadSaddle := sumSaddle_const_eq coupledQuadSaddle
  have hsum_gx : sumGradX gx = coupledQuadGradX := sumGradX_const_eq coupledQuadGradX
  have hsum_gy : sumGradY gy = coupledQuadGradY := sumGradY_const_eq coupledQuadGradY
  refine ⟨isLocalBlockSmoothFamily_const_coupledQuad 2,
    by rw [hsum_φ, hsum_gx, hsum_gy]; exact isTwoSidedPL_coupledQuadSaddle,
    ⟨le_rfl, fun _ ↦ by simp⟩,
    consensusLift_mem_consensusSubspace 0, consensusLift_mem_consensusSubspace 1, ?_, ?_⟩
  · dsimp only [X, Y, εy]
    rw [netAvg_consensusLift, netAvg_consensusLift, hsum_φ, primalEnvelope_coupledQuadSaddle,
      coupledQuadSaddle_apply]; norm_num
  · have hLxy : localLip Lxy = 10 := by
      rw [localLip_apply]; exact le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
        (Finset.le_sup' Lxy (mem_univ 0))
    have hΔy : Δy = 0 := by dsimp only [Δy]; rw [detSaddleDeltaY_apply, Real.sqrt_zero]; ring
    have hpaper : paperDetSaddleDeltaX 2 Lxx Lxy 1 0 0 0 εy Δy = 5 := by
      rw [paperDetSaddleDeltaX_apply, hLxy, hΔy, Real.sqrt_zero]; dsimp only [εy]
      rw [show (1 / 2 : ℝ) / (2 * 1) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
    have hlhs : ‖netAvg (stackedGradX gx X Y) -
        primalEnvelopeGrad (sumSaddle φ) (sumGradX gx) (netAvg X)‖ = 10 := by
      dsimp only [X, Y]; rw [netAvg_stackedGradX_consensusLift, netAvg_consensusLift, hsum_φ,
        hsum_gx, primalEnvelopeGrad_coupledQuadSaddle, coupledQuadGradX_apply]; norm_num
    rw [hpaper, hlhs, div_lt_iff₀ (Real.sqrt_pos.mpr two_pos)]
    have hsqrt_gt : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    nlinarith

/-- **Counterexample 3b (initial inner gap alone produces `Ny = 0`):** on `n = 1`, `Ex = Ey = ℝ`,
`coupledQuadSaddle` (`Lxx = 1, Lxy = Lyx = 10, Lyy = 1, μx = μy = 1`), starting at the exact dual
maximizer `X₀ = (1)`, `Y₀ = (10)` makes the initial inner gap `0`, so the paper's literal inner
iteration count `Ny_lit := gradSteps 1 1 0 (1 / 100) = 0`. With `Nx = 1` (for `εx = 50`) and exact
oracles (`δ = 0`), MGDA keeps `Y^1 = Y₀ = (10)` while moving `X^1 = (0)`, leaving dual gap
`f(0) - φ(0, 10) = 50 > 1 / 100`. -/
theorem erratum3_counterexample_initial_inner_gap :
    let Lxx : Fin 1 → ℝ := fun _ ↦ 1; let Lxy : Fin 1 → ℝ := fun _ ↦ 10
    let Lyx : Fin 1 → ℝ := fun _ ↦ 10; let Lyy : Fin 1 → ℝ := fun _ ↦ 1
    let φ : Fin 1 → ℝ → ℝ → ℝ := fun _ ↦ coupledQuadSaddle
    let gx : Fin 1 → ℝ → ℝ → ℝ := fun _ ↦ coupledQuadGradX
    let gy : Fin 1 → ℝ → ℝ → ℝ := fun _ ↦ coupledQuadGradY
    let W : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let X₀ : NetSpace 1 ℝ := consensusLift 1 (1 : ℝ)
    let Y₀ : NetSpace 1 ℝ := consensusLift 1 (10 : ℝ)
    let γx := (saddleEnvelopeLip Lxx Lxy Lyx 1)⁻¹; let γy := (globalLip Lyy)⁻¹
    let gap_y0 := primalEnvelope (sumSaddle φ) (netAvg X₀) - sumSaddle φ (netAvg X₀) (netAvg Y₀)
    let Ny_lit := gradSteps (globalLip Lyy) 1 gap_y0 (1 / 100)
    let p1 := mgdaIterDet W (stackedGradX gx) (stackedGradY gy) γx γy Ny_lit (fun _ ↦ 1)
      (fun _ _ ↦ 1) X₀ Y₀ 1
    IsLocalBlockSmoothFamily Lxx Lxy Lyx Lyy φ gx gy ∧
      IsTwoSidedPL 1 1 (sumSaddle φ) (sumGradX gx) (sumGradY gy) ∧
      IsMixingMatrixSeq (fun _ ↦ ⊤) W 1 (1 / 2) ∧
      X₀ ∈ consensusSubspace 1 ℝ ∧ Y₀ ∈ consensusSubspace 1 ℝ ∧
      gap_y0 = 0 ∧ Ny_lit = 0 ∧
      (1 / 100 : ℝ) < primalEnvelope (sumSaddle φ) (netAvg p1.1) -
        sumSaddle φ (netAvg p1.1) (netAvg p1.2) := by
  intro Lxx Lxy Lyx Lyy φ gx gy W X₀ Y₀ γx γy gap_y0 Ny_lit p1
  have hsum_φ : sumSaddle φ = coupledQuadSaddle := sumSaddle_const_eq coupledQuadSaddle
  have hsum_gx : sumGradX gx = coupledQuadGradX := sumGradX_const_eq coupledQuadGradX
  have hsum_gy : sumGradY gy = coupledQuadGradY := sumGradY_const_eq coupledQuadGradY
  have hgap0 : gap_y0 = 0 := by
    dsimp only [gap_y0, X₀, Y₀]
    rw [netAvg_consensusLift, netAvg_consensusLift, hsum_φ, primalEnvelope_coupledQuadSaddle,
      coupledQuadSaddle_apply]; norm_num
  have hNy : Ny_lit = 0 := by
    dsimp only [Ny_lit]; rw [hgap0, gradSteps_def, zero_div, Real.log_zero, mul_zero]; simp
  have hLx : saddleEnvelopeLip Lxx Lxy Lyx 1 = 101 := by
    rw [saddleEnvelopeLip_apply]; simp [globalLip_apply, Lxx, Lxy, Lyx]; norm_num
  have hp1_x : netAvg p1.1 = 0 := by
    dsimp only [p1]; rw [mgdaIterDet_succ, mgdaIterDet_zero]; dsimp only
    rw [hNy, mgdaInnerDet_zero, consensusRun_one, netAvg_sub, netAvg_smul]; dsimp only [X₀, Y₀, γx]
    rw [netAvg_consensusLift, netAvg_stackedGradX_consensusLift, hsum_gx, hLx,
      coupledQuadGradX_apply]; norm_num
  have hp1_y : netAvg p1.2 = 10 := by
    dsimp only [p1]; rw [mgdaIterDet_succ, mgdaIterDet_zero]; dsimp only
    rw [hNy, mgdaInnerDet_zero]; exact netAvg_consensusLift 10
  refine ⟨isLocalBlockSmoothFamily_const_coupledQuad 1,
    by rw [hsum_φ, hsum_gx, hsum_gy]; exact isTwoSidedPL_coupledQuadSaddle,
    isMixingMatrixSeq_one, consensusLift_mem_consensusSubspace 1,
    consensusLift_mem_consensusSubspace 10, hgap0, hNy, ?_⟩
  rw [hp1_x, hp1_y, hsum_φ, primalEnvelope_coupledQuadSaddle, coupledQuadSaddle_apply]; norm_num

/-- **Counterexample 3c (missing final inner loop at `X^{Nx}`):** on `n = 1`, `Ex = Ey = ℝ`,
`coupledQuadSaddle` with exact oracles (`δ = 0`), starting from `X₀ = (1)`, `Y₀ = (0)` with
`γx = 1 / 101`, `γy = 1`, and ANY positive `Ny ≥ 1`, one inner ascent step reaches `y = 10` at
`x = 1` (fixed point for all `j ≥ 1`), so the raw MGDA output `(X^1, Y^1)` has `X^1 = (0)` and
`Y^1 = (10)`, giving dual gap `f(0) - φ(0, 10) = 50 > 1 / 100`. -/
theorem erratum3_counterexample_missing_final_inner_loop (Ny : ℕ) (hNy : 1 ≤ Ny) :
    let Lxx : Fin 1 → ℝ := fun _ ↦ 1; let Lxy : Fin 1 → ℝ := fun _ ↦ 10
    let Lyx : Fin 1 → ℝ := fun _ ↦ 10; let Lyy : Fin 1 → ℝ := fun _ ↦ 1
    let φ : Fin 1 → ℝ → ℝ → ℝ := fun _ ↦ coupledQuadSaddle
    let gx : Fin 1 → ℝ → ℝ → ℝ := fun _ ↦ coupledQuadGradX
    let gy : Fin 1 → ℝ → ℝ → ℝ := fun _ ↦ coupledQuadGradY
    let W : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let X₀ : NetSpace 1 ℝ := consensusLift 1 (1 : ℝ)
    let Y₀ : NetSpace 1 ℝ := consensusLift 1 (0 : ℝ)
    let γx := (saddleEnvelopeLip Lxx Lxy Lyx 1)⁻¹; let γy := (globalLip Lyy)⁻¹
    let p1 := mgdaIterDet W (stackedGradX gx) (stackedGradY gy) γx γy Ny (fun _ ↦ 1)
      (fun _ _ ↦ 1) X₀ Y₀ 1
    IsLocalBlockSmoothFamily Lxx Lxy Lyx Lyy φ gx gy ∧
      IsTwoSidedPL 1 1 (sumSaddle φ) (sumGradX gx) (sumGradY gy) ∧
      IsMixingMatrixSeq (fun _ ↦ ⊤) W 1 (1 / 2) ∧
      X₀ ∈ consensusSubspace 1 ℝ ∧ Y₀ ∈ consensusSubspace 1 ℝ ∧
      (1 / 100 : ℝ) < primalEnvelope (sumSaddle φ) (netAvg p1.1) -
        sumSaddle φ (netAvg p1.1) (netAvg p1.2) := by
  intro Lxx Lxy Lyx Lyy φ gx gy W X₀ Y₀ γx γy p1
  have hsum_φ : sumSaddle φ = coupledQuadSaddle := sumSaddle_const_eq coupledQuadSaddle
  have hsum_gx : sumGradX gx = coupledQuadGradX := sumGradX_const_eq coupledQuadGradX
  have hsum_gy : sumGradY gy = coupledQuadGradY := sumGradY_const_eq coupledQuadGradY
  have hLx : saddleEnvelopeLip Lxx Lxy Lyx 1 = 101 := by
    rw [saddleEnvelopeLip_apply]; simp [globalLip_apply, Lxx, Lxy, Lyx]; norm_num
  have hγy : γy = 1 := by dsimp only [γy]; rw [globalLip_apply]; simp [Lyy]
  have hinner_eq : ∀ j : ℕ, 1 ≤ j →
      mgdaInnerDet W (stackedGradY gy) γy (fun _ ↦ 1) 0 X₀ Y₀ j = consensusLift 1 (10 : ℝ) := by
    intro j hj; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
    induction m with
    | zero =>
      rw [mgdaInnerDet_succ, mgdaInnerDet_zero, consensusRun_one, hγy, one_smul]
      ext i; fin_cases i; simp [X₀, Y₀, gy, coupledQuadGradY_apply]
    | succ m ih =>
      rw [show m + 1 + 1 = (m + 1) + 1 by omega, mgdaInnerDet_succ, ih (by omega),
        consensusRun_one, hγy, one_smul]
      ext i; fin_cases i; simp [X₀, gy, coupledQuadGradY_apply]
  have hp1_y_vec : p1.2 = consensusLift 1 (10 : ℝ) := by
    dsimp only [p1]; rw [mgdaIterDet_succ, mgdaIterDet_zero]; dsimp only
    rw [mgdaOuterClock_zero]; exact hinner_eq Ny hNy
  have hp1_x : netAvg p1.1 = 0 := by
    dsimp only [p1]; rw [mgdaIterDet_succ, mgdaIterDet_zero]; dsimp only
    rw [mgdaOuterClock_zero, hinner_eq Ny hNy, consensusRun_one, netAvg_sub, netAvg_smul]
    dsimp only [X₀, γx]
    rw [netAvg_consensusLift, netAvg_stackedGradX_consensusLift, hsum_gx, hLx,
      coupledQuadGradX_apply]; norm_num
  have hp1_y : netAvg p1.2 = 10 := by rw [hp1_y_vec, netAvg_consensusLift]
  refine ⟨isLocalBlockSmoothFamily_const_coupledQuad 1,
    by rw [hsum_φ, hsum_gx, hsum_gy]; exact isTwoSidedPL_coupledQuadSaddle,
    isMixingMatrixSeq_one, consensusLift_mem_consensusSubspace 1,
    consensusLift_mem_consensusSubspace 0, ?_⟩
  rw [hp1_x, hp1_y, hsum_φ, primalEnvelope_coupledQuadSaddle, coupledQuadSaddle_apply]; norm_num

end Erratum3Counterexamples

end Papers.arxiv_2210_03810
