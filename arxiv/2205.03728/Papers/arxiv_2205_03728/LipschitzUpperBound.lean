module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Changlong Wu, Mohsen Heidari, Ananth Grama, and Wojciech Szpankowski,
"Precise Regret Bounds for Log-loss via a Truncated Bayesian Algorithm",
arXiv:2205.03728 (v1, 2022), https://arxiv.org/abs/2205.03728.
Original paper copyright (c) 2022 Changlong Wu, Mohsen Heidari, Ananth Grama, and
Wojciech Szpankowski, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2205_03728.SmoothTruncation
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Lipschitz Parametric Classes and Regret Upper Bounds (`arXiv:2205.03728v1`, Section 3.1)

Formalizes parametric hypothesis classes $\mathcal{H}_f$, the volumetric covering bound for
$\ell_s$-balls in $\mathbb{R}^d$ (`PiLp s (fun _ : Fin d ↦ ℝ)`), the $d \log(2RLT/d + 1) + 2d$
sequential minimax regret upper bound for $L$-Lipschitz parametric classes (Theorem 2 `\label{th2}`
/ `\label{eq-th2}`), and the logistic regression specialization (Example 1) from Section 3 of
Changlong Wu, Mohsen Heidari, Ananth Grama, and Wojciech Szpankowski,
*"Precise Regret Bounds for Log-loss via a Truncated Bayesian Algorithm"* (`arXiv:2205.03728v1`).

## Main declarations

- **Parametric classes & $\ell_s$-ball covering bound**:
  `Papers.«arxiv-2205.03728».parametricClass`,
  `Papers.«arxiv-2205.03728».lpBall_covering_bound`.
- **Theorem 2 (`\label{th2}`) & Example 1 (logistic regression)**:
  `Papers.«arxiv-2205.03728».th2_lipschitz_seqRegret_le`,
  `Papers.«arxiv-2205.03728».logisticFun`,
  `Papers.«arxiv-2205.03728».logisticFun_mem_Ioo`,
  `Papers.«arxiv-2205.03728».logisticFun_lipschitz`,
  `Papers.«arxiv-2205.03728».logisticFun_seqRegret_le`,
  `Papers.«arxiv-2205.03728».logisticFun_seqRegret_le_one`.

## Source correspondence

- `nips22.tex` (`arXiv:2205.03728v1`):
  - Parametric class $\mathcal{H}_f$ (line 816): `parametricClass`.
  - Volumetric covering of $\mathcal{B}_s^d(R)$ (lines 843–847, citing Wainwright 2019 Lem. 5.7
    & Ex. 5.8): `lpBall_covering_bound`.
  - `\label{th2}` / `\label{eq-th2}` (lines 833–858): `th2_lipschitz_seqRegret_le`.
  - Example 1 (lines 860–868): `logisticFun`, `logisticFun_lipschitz`,
    `logisticFun_seqRegret_le`, `logisticFun_seqRegret_le_one`.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2205_03728

/-! ### 1. Parametric Hypothesis Classes and $\ell_s$-Ball Covering Bound -/

/-- Parametric hypothesis class $\mathcal{H}_f = \{f(\mathbf{w}, \cdot) : \mathbf{w} \in
\mathcal{W}\}$ (line 816). -/
def parametricClass {W X : Type*} (Wset : Set W) (f : W → X → ℝ) : Set (X → ℝ) :=
  {h | ∃ w ∈ Wset, h = f w}

lemma mem_parametricClass_iff {W X : Type*} {Wset : Set W} {f : W → X → ℝ} {h : X → ℝ} :
    h ∈ parametricClass Wset f ↔ ∃ w ∈ Wset, h = f w := by
  unfold parametricClass
  rfl

private def IsRSeparatedInBall {d : ℕ} {s : ℝ≥0∞} [Fact (1 ≤ s)] (R r : ℝ)
    (S : Finset (PiLp s (fun _ : Fin d ↦ ℝ))) : Prop :=
  (∀ w ∈ S, w ∈ Metric.closedBall (0 : PiLp s (fun _ : Fin d ↦ ℝ)) R) ∧
    (∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ ≠ w₂ → r < dist w₁ w₂)

private lemma lpBall_rSeparated_card_le {d : ℕ} {s : ℝ≥0∞} [Fact (1 ≤ s)]
    {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    {S : Finset (PiLp s (fun _ : Fin d ↦ ℝ))} (hSep : IsRSeparatedInBall R r S) :
    (S.card : ℝ) ≤ (2 * R / r + 1) ^ d := by
  let E := PiLp s (fun _ : Fin d ↦ ℝ)
  let μ : Measure E := Measure.addHaar
  have hFinrank : Module.finrank ℝ E = d := by
    rw [Module.finrank_eq_card_basis (PiLp.basisFun s ℝ (Fin d)), Fintype.card_fin]
  have hSub :
      (⋃ w ∈ S, Metric.ball w (r / 2)) ⊆ Metric.closedBall (0 : E) (R + r / 2) := by
    refine Set.iUnion₂_subset fun w hw z hz ↦ ?_
    rw [Metric.mem_closedBall]
    rw [Metric.mem_ball] at hz
    have hwBall : dist w (0 : E) ≤ R := Metric.mem_closedBall.mp (hSep.1 w hw)
    linarith [dist_triangle z w (0 : E)]
  have hDisj :
      (S : Set E).PairwiseDisjoint (fun w ↦ Metric.ball w (r / 2)) := by
    intro w₁ hw₁ w₂ hw₂ hne
    refine Metric.ball_disjoint_ball ?_
    have hDist := hSep.2 w₁ hw₁ w₂ hw₂ hne
    linarith
  have hMeasUnion :
      μ (⋃ w ∈ S, Metric.ball w (r / 2)) = ∑ w ∈ S, μ (Metric.ball w (r / 2)) :=
    measure_biUnion_finset hDisj fun _ _ ↦ measurableSet_ball
  have hSumLe :
      (∑ w ∈ S, μ (Metric.ball w (r / 2))) ≤ μ (Metric.closedBall (0 : E) (R + r / 2)) := by
    rw [← hMeasUnion]
    exact measure_mono hSub
  have hBallVol : ∀ w : E,
      μ (Metric.ball w (r / 2)) =
        ENNReal.ofReal ((r / 2) ^ d) * μ (Metric.ball (0 : E) 1) := by
    intro w
    rw [Measure.addHaar_ball_of_pos μ w (half_pos hr), hFinrank]
  have hClosedVol :
      μ (Metric.closedBall (0 : E) (R + r / 2)) =
        ENNReal.ofReal ((R + r / 2) ^ d) * μ (Metric.ball (0 : E) 1) := by
    rw [Measure.addHaar_closedBall μ (0 : E) (by linarith), hFinrank]
  simp_rw [hBallVol, Finset.sum_const, nsmul_eq_mul, hClosedVol] at hSumLe
  have hUnitPos : 0 < μ (Metric.ball (0 : E) 1) :=
    Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr zero_lt_one)
  have hUnitFin : μ (Metric.ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hRealLe := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hUnitFin) hSumLe
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (pow_nonneg (half_pos hr).le d),
    ENNReal.toReal_ofReal (pow_nonneg (by linarith) d), ← mul_assoc] at hRealLe
  have hUnitRealPos : 0 < (μ (Metric.ball (0 : E) 1)).toReal :=
    ENNReal.toReal_pos hUnitPos.ne' hUnitFin
  have hCancel : (S.card : ℝ) * (r / 2) ^ d ≤ (R + r / 2) ^ d :=
    (mul_le_mul_iff_left₀ hUnitRealPos).mp hRealLe
  have hr2Pos : 0 < (r / 2) ^ d := pow_pos (half_pos hr) d
  calc
    (S.card : ℝ) = ((S.card : ℝ) * (r / 2) ^ d) / (r / 2) ^ d :=
      (mul_div_cancel_right₀ _ hr2Pos.ne').symm
    _ ≤ (R + r / 2) ^ d / (r / 2) ^ d :=
      div_le_div_of_nonneg_right hCancel hr2Pos.le
    _ = ((R + r / 2) / (r / 2)) ^ d := (div_pow _ _ d).symm
    _ = (2 * R / r + 1) ^ d := by
      congr 1
      field_simp [hr.ne']

private noncomputable def greedyRSep {d : ℕ} {s : ℝ≥0∞} [Fact (1 ≤ s)] (R r : ℝ) :
    ℕ → Finset (PiLp s (fun _ : Fin d ↦ ℝ)) → Finset (PiLp s (fun _ : Fin d ↦ ℝ))
  | 0, S => S
  | k + 1, S => by
    classical
    exact if h : ∀ w ∈ Metric.closedBall (0 : PiLp s (fun _ : Fin d ↦ ℝ)) R,
        ∃ w' ∈ S, dist w w' ≤ r then
      S
    else
      greedyRSep R r k (insert (Classical.choose (not_forall.mp h)) S)

private lemma greedyRSep_preserves {d : ℕ} {s : ℝ≥0∞} [Fact (1 ≤ s)] {R r : ℝ} (hr : 0 < r) :
    ∀ (k : ℕ) (S : Finset (PiLp s (fun _ : Fin d ↦ ℝ))),
      IsRSeparatedInBall R r S → IsRSeparatedInBall R r (greedyRSep R r k S)
  | 0, S, hSep => hSep
  | k + 1, S, hSep => by
    simp only [greedyRSep]
    split_ifs with hCov
    · exact hSep
    · set w₀ := Classical.choose (not_forall.mp hCov)
      have hSpec : ¬(w₀ ∈ Metric.closedBall (0 : PiLp s (fun _ : Fin d ↦ ℝ)) R →
          ∃ w' ∈ S, dist w₀ w' ≤ r) :=
        Classical.choose_spec (not_forall.mp hCov)
      obtain ⟨hwBall, hNotClose⟩ := not_imp.mp hSpec
      push Not at hNotClose
      refine greedyRSep_preserves hr k (insert w₀ S) ⟨?_, ?_⟩
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hwS
        · exact hwBall
        · exact hSep.1 w hwS
      · intro w₁ hw₁ w₂ hw₂ hne
        rcases Finset.mem_insert.mp hw₁ with rfl | hw₁S <;>
          rcases Finset.mem_insert.mp hw₂ with rfl | hw₂S
        · exact absurd rfl hne
        · exact hNotClose w₂ hw₂S
        · rw [dist_comm]
          exact hNotClose w₁ hw₁S
        · exact hSep.2 w₁ hw₁S w₂ hw₂S hne

private lemma greedyRSep_nonempty {d : ℕ} {s : ℝ≥0∞} [Fact (1 ≤ s)] (R r : ℝ) :
    ∀ (k : ℕ) (S : Finset (PiLp s (fun _ : Fin d ↦ ℝ))),
      S.Nonempty → (greedyRSep R r k S).Nonempty
  | 0, _, hS => hS
  | k + 1, S, hS => by
    simp only [greedyRSep]
    split_ifs
    · exact hS
    · exact greedyRSep_nonempty R r k _ (Finset.insert_nonempty _ _)

private lemma greedyRSep_covers_or_card_ge {d : ℕ} {s : ℝ≥0∞} [Fact (1 ≤ s)] {R r : ℝ}
    (hr : 0 < r) :
    ∀ (k : ℕ) (S : Finset (PiLp s (fun _ : Fin d ↦ ℝ))),
      (∀ w ∈ Metric.closedBall (0 : PiLp s (fun _ : Fin d ↦ ℝ)) R,
        ∃ w' ∈ greedyRSep R r k S, dist w w' ≤ r) ∨
        S.card + k ≤ (greedyRSep R r k S).card
  | 0, S => Or.inr (by simp [greedyRSep])
  | k + 1, S => by
    simp only [greedyRSep]
    split_ifs with hCov
    · exact Or.inl hCov
    · set w₀ := Classical.choose (not_forall.mp hCov)
      have hSpec : ¬(w₀ ∈ Metric.closedBall (0 : PiLp s (fun _ : Fin d ↦ ℝ)) R →
          ∃ w' ∈ S, dist w₀ w' ≤ r) :=
        Classical.choose_spec (not_forall.mp hCov)
      obtain ⟨_, hNotClose⟩ := not_imp.mp hSpec
      push Not at hNotClose
      have hw₀NotMem : w₀ ∉ S := fun hw₀Mem ↦ by
        have := hNotClose w₀ hw₀Mem
        rw [dist_self] at this
        linarith
      have hCardIns : (insert w₀ S).card = S.card + 1 :=
        Finset.card_insert_of_notMem hw₀NotMem
      rcases greedyRSep_covers_or_card_ge hr k (insert w₀ S) with hDone | hCard
      · exact Or.inl hDone
      · refine Or.inr ?_
        omega

/-- Volumetric $r$-covering number upper bound for the $\ell_s$-ball $\mathcal{B}_s^d(R)$
(Wainwright 2019, Lemma 5.7 / Example 5.8, cited at line 845): for any $d \in \mathbb{N}$,
$s \in [1, \infty]$, $R > 0$, and $r > 0$, there exists a nonempty finite $r$-cover $M \subseteq
\mathcal{B}_s^d(R)$ with $|M| \le (2R/r + 1)^d$. -/
theorem lpBall_covering_bound (d : ℕ) (s : ℝ≥0∞) [Fact (1 ≤ s)]
    {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    ∃ M : Finset (PiLp s (fun _ : Fin d ↦ ℝ)),
      M.Nonempty ∧
      (M : Set (PiLp s (fun _ : Fin d ↦ ℝ))) ⊆
        Metric.closedBall (0 : PiLp s (fun _ : Fin d ↦ ℝ)) R ∧
      (∀ w ∈ Metric.closedBall (0 : PiLp s (fun _ : Fin d ↦ ℝ)) R,
        ∃ w' ∈ M, dist w w' ≤ r) ∧
      (M.card : ℝ) ≤ (2 * R / r + 1) ^ d := by
  let E := PiLp s (fun _ : Fin d ↦ ℝ)
  let B : ℕ := Nat.floor ((2 * R / r + 1) ^ d)
  let S₀ : Finset E := {0}
  have hSep₀ : IsRSeparatedInBall R r S₀ := by
    refine ⟨?_, ?_⟩
    · intro w hw
      rw [Finset.mem_singleton.mp hw]
      exact Metric.mem_closedBall_self hR.le
    · intro w₁ hw₁ w₂ hw₂ hne
      rw [Finset.mem_singleton.mp hw₁, Finset.mem_singleton.mp hw₂] at hne
      exact absurd rfl hne
  let M := greedyRSep R r (B + 1) S₀
  have hSepM : IsRSeparatedInBall R r M := greedyRSep_preserves hr (B + 1) S₀ hSep₀
  have hNonemptyM : M.Nonempty := greedyRSep_nonempty R r (B + 1) S₀ (Finset.singleton_nonempty 0)
  have hCardReal : (M.card : ℝ) ≤ (2 * R / r + 1) ^ d :=
    lpBall_rSeparated_card_le hR hr hSepM
  have hCardNat : M.card ≤ B := Nat.le_floor hCardReal
  have hCovM : ∀ w ∈ Metric.closedBall (0 : E) R, ∃ w' ∈ M, dist w w' ≤ r := by
    rcases greedyRSep_covers_or_card_ge hr (B + 1) S₀ with hCov | hGe
    · exact hCov
    · have hS₀Card : S₀.card = 1 := Finset.card_singleton 0
      dsimp [M] at hCardNat
      omega
  exact ⟨M, hNonemptyM, fun w hw ↦ hSepM.1 w (Finset.mem_coe.mp hw), hCovM, hCardReal⟩

/-! ### 2. Theorem 2 (`\label{th2}`): Lipschitz Parametric Classes -/

/-- Theorem 2 (`\label{th2}` / `\label{eq-th2}`, lines 833–858): if $f : \mathcal{B}_s^d(R) \times
\mathcal{X} \to [0, 1]$ is $L$-Lipschitz in $\mathbf{w}$ with respect to the $\ell_s$ norm
($s \ge 1$, $R > 0$, $L > 0$) on a nonempty feature space $\mathcal{X}$, then
$$r_T^a(\mathcal{H}_f) \le \min\left\{ d \log\left(\frac{2RLT}{d} + 1\right) + 2d,\, T \right\}.$$
-/
theorem th2_lipschitz_seqRegret_le {T d : ℕ} {X : Type*} [Nonempty X]
    {s : ℝ≥0∞} [Fact (1 ≤ s)] {R L : ℝ} (hR : 0 < R) (hL : 0 < L)
    (f : PiLp s (fun _ : Fin d ↦ ℝ) → X → ℝ)
    (hf_bound : ∀ w ∈ Metric.closedBall (0 : PiLp s (fun _ : Fin d ↦ ℝ)) R,
      ∀ x : X, f w x ∈ Set.Icc (0 : ℝ) 1)
    (hf_lip : ∀ (x : X),
      ∀ w₁ ∈ Metric.closedBall (0 : PiLp s (fun _ : Fin d ↦ ℝ)) R,
      ∀ w₂ ∈ Metric.closedBall (0 : PiLp s (fun _ : Fin d ↦ ℝ)) R,
      |f w₁ x - f w₂ x| ≤ L * dist w₁ w₂) :
    seqRegret T (parametricClass (Metric.closedBall (0 : PiLp s (fun _ : Fin d ↦ ℝ)) R) f) ≤
      min (d * Real.log (2 * R * L * T / d + 1) + 2 * d) T := by
  let E := PiLp s (fun _ : Fin d ↦ ℝ)
  let Bset := Metric.closedBall (0 : E) R
  let H := parametricClass Bset f
  have hZeroMem : (0 : E) ∈ Bset := Metric.mem_closedBall_self hR.le
  have hH_nonempty : H.Nonempty := ⟨f 0, (mem_parametricClass_iff).mpr ⟨0, hZeroMem, rfl⟩⟩
  have hH_bound : ∀ h ∈ H, ∀ x : X, h x ∈ Set.Icc (0 : ℝ) 1 := by
    rintro h hh x
    obtain ⟨w, hw, rfl⟩ := (mem_parametricClass_iff).mp hh
    exact hf_bound w hw x
  have hLeT : seqRegret T H ≤ T := seqRegret_le_horizon hH_nonempty hH_bound
  refine le_min ?_ hLeT
  by_cases hd0 : d = 0
  · subst hd0
    simp only [Nat.cast_zero, zero_mul, zero_add]
    have hSub : ∀ w : E, w = 0 := fun w ↦ Subsingleton.elim w 0
    let Hfin : Finset (X → ℝ) := {f 0}
    have hEqH : H = (Hfin : Set (X → ℝ)) := by
      ext h
      rw [mem_parametricClass_iff, Finset.coe_singleton, Set.mem_singleton_iff]
      constructor
      · rintro ⟨w, _, rfl⟩
        rw [hSub w]
      · rintro rfl
        exact ⟨0, hZeroMem, rfl⟩
    change seqRegret T H ≤ 2 * 0
    rw [hEqH]
    calc
      seqRegret T (Hfin : Set (X → ℝ)) ≤ Real.log Hfin.card :=
        seqRegret_le_log_card Hfin (Finset.singleton_nonempty _) fun h hh x ↦ by
          rw [Finset.mem_singleton.mp hh]
          exact hf_bound 0 hZeroMem x
      _ = 2 * 0 := by simp [Hfin]
  · have hdPos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
    by_cases hTd : T ≤ d
    · have hArgGeOne : 1 ≤ 2 * R * L * T / d + 1 := by
        have hNumNonneg : 0 ≤ 2 * R * L * T := by positivity
        linarith [div_nonneg hNumNonneg hdPos.le]
      have hLogNonneg : 0 ≤ d * Real.log (2 * R * L * T / d + 1) :=
        mul_nonneg hdPos.le (Real.log_nonneg hArgGeOne)
      have hTleD : (T : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hTd
      linarith
    · push Not at hTd
      have hTPos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
      have hdLtT : (d : ℝ) < (T : ℝ) := Nat.cast_lt.mpr hTd
      let α : ℝ := (d : ℝ) / (T : ℝ)
      have hαPos : 0 < α := div_pos hdPos hTPos
      let r : ℝ := α / L
      have hrPos : 0 < r := div_pos hαPos hL
      obtain ⟨M, hM_nonempty, hM_sub, hM_cov, hM_card⟩ := lpBall_covering_bound d s hR hrPos
      classical
      let G : Finset (SeqFun T X) := M.image (fun w ↦ ofStaticFun (f w))
      have hG_nonempty : G.Nonempty := hM_nonempty.image _
      have hG_bound : ∀ g ∈ G, ∀ t xPref, g t xPref ∈ Set.Icc (0 : ℝ) 1 := by
        intro g hg t xPref
        rcases Finset.mem_image.mp hg with ⟨w, hwM, rfl⟩
        exact hf_bound w (hM_sub (Finset.mem_coe.mpr hwM)) _
      have hGCov : IsGlobalSeqCover H (G : Set (SeqFun T X)) α := by
        rw [isGlobalSeqCover_def]
        intro x h hh
        obtain ⟨w, hwB, rfl⟩ := (mem_parametricClass_iff).mp hh
        obtain ⟨w', hw'M, hDist⟩ := hM_cov w hwB
        refine ⟨ofStaticFun (f w'),
          Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hw'M), fun t ↦ ?_⟩
        rw [ofStaticFun_prefixOf]
        have hw'B : w' ∈ Bset := hM_sub (Finset.mem_coe.mpr hw'M)
        calc
          |f w (x t) - f w' (x t)| ≤ L * dist w w' := hf_lip (x t) w hwB w' hw'B
          _ ≤ L * r := mul_le_mul_of_nonneg_left hDist hL.le
          _ = α := mul_div_cancel₀ _ hL.ne'
      have hReg := th1_fixed_alpha hH_nonempty hH_bound hG_nonempty hG_bound hαPos hGCov
      have hLogCard : Real.log G.card ≤ d * Real.log (2 * R * L * T / d + 1) := by
        have hGCardPos : (0 : ℝ) < G.card := Nat.cast_pos.mpr hG_nonempty.card_pos
        have hCardLeM : (G.card : ℝ) ≤ M.card := Nat.cast_le.mpr Finset.card_image_le
        have hBasePos : 0 < 2 * R / r + 1 := by
          linarith [div_nonneg (by positivity : 0 ≤ 2 * R) hrPos.le]
        have hBaseEq : 2 * R / r + 1 = 2 * R * L * T / d + 1 := by
          dsimp [r, α]
          field_simp [hL.ne', hdPos.ne', hTPos.ne']
        calc
          Real.log G.card ≤ Real.log M.card := Real.log_le_log hGCardPos hCardLeM
          _ ≤ Real.log ((2 * R / r + 1) ^ d) :=
            Real.log_le_log (Nat.cast_pos.mpr hM_nonempty.card_pos) hM_card
          _ = d * Real.log (2 * R / r + 1) := Real.log_pow _ d
          _ = d * Real.log (2 * R * L * T / d + 1) := by rw [hBaseEq]
      have h2αT : 2 * α * T = 2 * d := by
        dsimp [α]
        field_simp [hTPos.ne']
      linarith

/-! ### 3. Example 1: Logistic Regression Class -/

/-- Logistic prediction model $f(\mathbf{w}, \mathbf{x}) = (1 + e^{-\langle \mathbf{w}, \mathbf{x}
\rangle})^{-1}$ from Example 1 (line 862). -/
noncomputable def logisticFun {d : ℕ} (w x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 + Real.exp (-inner ℝ w x))⁻¹

lemma logisticFun_apply {d : ℕ} (w x : EuclideanSpace ℝ (Fin d)) :
    logisticFun w x = (1 + Real.exp (-inner ℝ w x))⁻¹ := by
  dsimp [logisticFun]

lemma logisticFun_mem_Ioo {d : ℕ} (w x : EuclideanSpace ℝ (Fin d)) :
    logisticFun w x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [logisticFun_apply]
  have hexp : 0 < Real.exp (-inner ℝ w x) := Real.exp_pos _
  exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩

lemma logisticFun_mem_Icc {d : ℕ} (w x : EuclideanSpace ℝ (Fin d)) :
    logisticFun w x ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (logisticFun_mem_Ioo w x)

private lemma logisticScalar_lipschitz (a b : ℝ) :
    |(1 + Real.exp (-a))⁻¹ - (1 + Real.exp (-b))⁻¹| ≤ (1 / 4 : ℝ) * |a - b| := by
  let σ : ℝ → ℝ := fun t ↦ (1 + Real.exp (-t))⁻¹
  let σ' : ℝ → ℝ := fun t ↦ Real.exp (-t) / (1 + Real.exp (-t)) ^ 2
  have hDeriv : ∀ t ∈ (Set.univ : Set ℝ), HasDerivWithinAt σ (σ' t) Set.univ t := by
    intro t _
    rw [hasDerivWithinAt_univ]
    have hNeg : HasDerivAt (fun u : ℝ ↦ -u) (-1) t := (hasDerivAt_id t).neg
    have hExp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t hNeg
    have hDen : HasDerivAt (fun u : ℝ ↦ 1 + Real.exp (-u)) (Real.exp (-t) * (-1)) t :=
      hExp.const_add 1
    have hDenNe : 1 + Real.exp (-t) ≠ 0 := by linarith [Real.exp_pos (-t)]
    convert hDen.inv hDenNe using 1
    dsimp [σ']
    ring
  have hBound : ∀ t ∈ (Set.univ : Set ℝ), ‖σ' t‖ ≤ (1 / 4 : ℝ) := by
    intro t _
    have hexp : 0 < Real.exp (-t) := Real.exp_pos (-t)
    have hDenPos : 0 < 1 + Real.exp (-t) := by linarith
    have hNonneg : 0 ≤ σ' t := div_nonneg hexp.le (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hNonneg]
    have hIdentity : σ' t = σ t * (1 - σ t) := by
      dsimp [σ', σ]
      field_simp [hDenPos.ne']
      ring
    rw [hIdentity]
    nlinarith [sq_nonneg (σ t - 1 / 2)]
  have hMean := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    hDeriv hBound (Set.mem_univ b) (Set.mem_univ a)
  simpa [σ, Real.norm_eq_abs] using hMean

/-- For any $\mathbf{x} \in \mathcal{B}_2^d(1)$, $\mathbf{w} \mapsto f(\mathbf{w}, \mathbf{x})$
is $(1/4)$-Lipschitz (and hence $1$-Lipschitz) with respect to the Euclidean norm on
$\mathbb{R}^d$. -/
lemma logisticFun_lipschitz {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
    (w₁ w₂ : EuclideanSpace ℝ (Fin d)) :
    |logisticFun w₁ x - logisticFun w₂ x| ≤ (1 / 4 : ℝ) * dist w₁ w₂ := by
  rw [logisticFun_apply, logisticFun_apply]
  have hxNorm : ‖x‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hInner : |inner ℝ w₁ x - inner ℝ w₂ x| ≤ dist w₁ w₂ := by
    calc
      |inner ℝ w₁ x - inner ℝ w₂ x| = |inner ℝ (w₁ - w₂) x| := by
        rw [inner_sub_left]
      _ ≤ ‖w₁ - w₂‖ * ‖x‖ := abs_real_inner_le_norm (w₁ - w₂) x
      _ ≤ ‖w₁ - w₂‖ * 1 := mul_le_mul_of_nonneg_left hxNorm (norm_nonneg _)
      _ = dist w₁ w₂ := by rw [mul_one, dist_eq_norm]
  calc
    |(1 + Real.exp (-inner ℝ w₁ x))⁻¹ - (1 + Real.exp (-inner ℝ w₂ x))⁻¹| ≤
        (1 / 4 : ℝ) * |inner ℝ w₁ x - inner ℝ w₂ x| :=
      logisticScalar_lipschitz _ _
    _ ≤ (1 / 4 : ℝ) * dist w₁ w₂ :=
      mul_le_mul_of_nonneg_left hInner (by norm_num)

/-- Example 1 (lines 860–868): for the logistic regression class
$f(\mathbf{w}, \mathbf{x}) = (1 + e^{-\langle \mathbf{w}, \mathbf{x} \rangle})^{-1}$ with
$\mathbf{w} \in \mathcal{B}_2^d(R)$ and $\mathbf{x} \in \mathcal{B}_2^d(1)$, using the
$(1/4)$-Lipschitz constant of the logistic link gives
$$r_T^a(\mathcal{H}_f) \le \min\left\{ d \log\left(\frac{RT}{2d} + 1\right) + 2d,\, T \right\}.$$ -/
theorem logisticFun_seqRegret_le (T d : ℕ) {R : ℝ} (hR : 0 < R) :
    seqRegret T (parametricClass
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
      (fun w (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ↦
        logisticFun w x.1)) ≤
      min (d * Real.log (R * T / (2 * d) + 1) + 2 * d) T := by
  have : Nonempty (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  have h := th2_lipschitz_seqRegret_le (T := T) (d := d)
    (X := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
    (s := 2) hR (by norm_num : (0 : ℝ) < 1 / 4)
    (fun w x ↦ logisticFun w x.1)
    (fun w _ x ↦ logisticFun_mem_Icc w x.1)
    (fun x w₁ _ w₂ _ ↦ logisticFun_lipschitz x.2 w₁ w₂)
  have hEq : 2 * R * (1 / 4 : ℝ) * T / d + 1 = R * T / (2 * d) + 1 := by
    rw [← div_div]
    ring
  simpa only [hEq] using h

/-- Corollary of `logisticFun_seqRegret_le` using the $1$-Lipschitz constant of the logistic
model on $\mathcal{B}_2^d(1)$ (matching the $d \log(2RT/d + 1) + 2d$ expression in Example 1,
lines 860–868). -/
theorem logisticFun_seqRegret_le_one (T d : ℕ) {R : ℝ} (hR : 0 < R) :
    seqRegret T (parametricClass
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
      (fun w (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ↦
        logisticFun w x.1)) ≤
      min (d * Real.log (2 * R * T / d + 1) + 2 * d) T := by
  refine (logisticFun_seqRegret_le T d hR).trans (min_le_min_right (T : ℝ) ?_)
  by_cases hd0 : d = 0
  · subst hd0
    simp
  · have hdPos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
    have hTPos : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    have hNonneg : 0 ≤ R * T := mul_nonneg hR.le hTPos
    have hDivLe : R * T / (2 * (d : ℝ)) ≤ 2 * R * T / (d : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hdPos]
      nlinarith
    have hLogLe : Real.log (R * T / (2 * d) + 1) ≤ Real.log (2 * R * T / d + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    gcongr

end Papers.arxiv_2205_03728
