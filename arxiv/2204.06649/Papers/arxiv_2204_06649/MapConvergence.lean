module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Eduardo Osorio Acevedo, Henry Mauricio
   Sánchez Sanabria, "Pointed Gromov-Hausdorff Topological Stability for non-compact metric
   spaces", arXiv:2204.06649, https://arxiv.org/abs/2204.06649. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_06649.GromovHausdorffPrelims
import Mathlib.Topology.Sequences

/-!
# Pointed and Compact Gromov–Hausdorff Convergence of Maps

Formalization of Proposition 2.2 (Wong Prop. B.1, L520–525) and Lemma 2.2 (Rong Lemma 1.6.12,
`\label{Lem:1.6.12Rong}`, L549–560) from Section 2.3 of `arXiv:2204.06649v1`
(`pGHstable1.tex`) on canonical `Mathlib` carriers under standard
Lean axioms.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2204_06649

open Set Filter Function Metric GromovHausdorff Bornology
open scoped Topology ENNReal

universe u v

/-! ### Ball-localized pointed Gromov–Hausdorff convergence of maps -/

/-- Subsequential pointed Gromov–Hausdorff convergence of `fSeq k : Xk k → Yk k` to `f : X → Y`
along `iSeq` and `jSeq` for sequences staying within bounded distance of `pk (φ j)`. -/
def TendstoPointedGHMap {Xk Yk : ℕ → Type*} {X Y : Type*}
    [∀ k, PseudoMetricSpace (Xk k)] [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (pk : ∀ k, Xk k) (iSeq : ∀ k, Xk k → X) (jSeq : ∀ k, Yk k → Y)
    (fSeq : ∀ k, Xk k → Yk k) (f : X → Y) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∀ (pSeq : ∀ j, Xk (φ j)) (p : X),
      (∃ R : ℝ, ∀ᶠ j in atTop, dist (pSeq j) (pk (φ j)) ≤ R) →
      Tendsto (fun j ↦ dist (iSeq (φ j) (pSeq j)) p) atTop (𝓝 0) →
        Tendsto (fun j ↦ dist (jSeq (φ j) (fSeq (φ j) (pSeq j))) (f p)) atTop (𝓝 0)

/-- Unfolding lemma for `TendstoPointedGHMap`. -/
theorem tendstoPointedGHMap_iff {Xk Yk : ℕ → Type*} {X Y : Type*}
    [∀ k, PseudoMetricSpace (Xk k)] [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {pk : ∀ k, Xk k} {iSeq : ∀ k, Xk k → X} {jSeq : ∀ k, Yk k → Y}
    {fSeq : ∀ k, Xk k → Yk k} {f : X → Y} :
    TendstoPointedGHMap pk iSeq jSeq fSeq f ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ (pSeq : ∀ j, Xk (φ j)) (p : X),
          (∃ R : ℝ, ∀ᶠ j in atTop, dist (pSeq j) (pk (φ j)) ≤ R) →
          Tendsto (fun j ↦ dist (iSeq (φ j) (pSeq j)) p) atTop (𝓝 0) →
            Tendsto (fun j ↦ dist (jSeq (φ j) (fSeq (φ j) (pSeq j))) (f p)) atTop (𝓝 0) :=
  Iff.rfl

/-- Uniformly bounded domains promote `TendstoPointedGHMap` to `TendstoMapPointedGH`. -/
theorem tendstoMapPointedGH_of_tendstoPointedGHMap {Xk Yk : ℕ → Type*} {X Y : Type*}
    [∀ k, PseudoMetricSpace (Xk k)] [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {pk : ∀ k, Xk k} {iSeq : ∀ k, Xk k → X} {jSeq : ∀ k, Yk k → Y}
    {fSeq : ∀ k, Xk k → Yk k} {f : X → Y}
    (hRad : ∃ R : ℝ, ∀ᶠ k in atTop, ∀ w : Xk k, dist w (pk k) ≤ R)
    (hconv : TendstoPointedGHMap pk iSeq jSeq fSeq f) :
    TendstoMapPointedGH iSeq jSeq fSeq f := by
  obtain ⟨R, hR⟩ := hRad; obtain ⟨φ, hφ_mono, hφ⟩ := hconv
  exact ⟨φ, hφ_mono, fun pSeq p hp ↦
    hφ pSeq p ⟨R, (hφ_mono.tendsto_atTop.eventually hR).mono fun j hj ↦ hj (pSeq j)⟩ hp⟩

/-! ### Helper lemmas for approximations, lifting, and connected spaces -/

private theorem lt_inv_of {ε R : ℝ} (hε : 0 < ε) (hlt : ε < 1 / (R + 1)) : R < 1 / ε :=
  (lt_add_one R).trans (by simpa [one_div_one_div] using one_div_lt_one_div_of_lt hε hlt)

private theorem add_one_lt_inv {ε R : ℝ} (hε : 0 < ε) (hlt : ε < 1 / (R + 2)) : R + 1 < 1 / ε :=
  lt_inv_of hε (by rwa [show R + 2 = (R + 1) + 1 by ring] at hlt)

private theorem ev_lt {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ k in atTop, u k < c := (tendsto_order.mp hu).2 c hc

private theorem ev_lt_sub {u : ℕ → ℝ} {φ : ℕ → ℕ} (hu : Tendsto u atTop (𝓝 0))
    (hφ : StrictMono φ) {c : ℝ} (hc : 0 < c) : ∀ᶠ k in atTop, u (φ k) < c :=
  hφ.tendsto_atTop.eventually (ev_lt hu hc)

private theorem ev_lt_sub2 {u : ℕ → ℝ} {φ σ : ℕ → ℕ} (hu : Tendsto u atTop (𝓝 0))
    (hφ : StrictMono φ) (hσ : StrictMono σ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ m in atTop, u (φ (σ m)) < c := (hφ.comp hσ).tendsto_atTop.eventually (ev_lt hu hc)

private theorem tendsto_dist_zero_iff {α : Type*} [PseudoMetricSpace α] {u : ℕ → α} {a : α} :
    Tendsto (fun j ↦ dist (u j) a) atTop (𝓝 0) ↔ ∀ ε > 0, ∀ᶠ j in atTop, dist (u j) a < ε := by
  rw [Metric.tendsto_nhds]; simp only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]

private theorem mul_div_add_one_le {L c d δ : ℝ} (hL : 0 ≤ L) (hc : 0 ≤ c) (hd : 0 < d)
    (hδ : 0 ≤ δ) : L * (c * (δ / (d * (L + 1)))) ≤ (c / d) * δ := by
  have hL1 : 0 < L + 1 := by linarith only [hL]
  refine (mul_le_mul_of_nonneg_right (by linarith only : L ≤ L + 1) (by positivity)).trans_eq ?_
  have hd0 : d ≠ 0 := hd.ne'; have hL10 : L + 1 ≠ 0 := hL1.ne'; field_simp

private theorem dist_image_le_of_pointed {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    {a₀ : A} {b₀ : B} {ε : ℝ} {i : A → B} (hi : IsPointedGHApprox ε a₀ b₀ i) {u v : A}
    (hu : dist u a₀ < 1 / ε) (hv : dist v a₀ < 1 / ε) : dist (i u) (i v) ≤ dist u v + ε := by
  linarith only [(abs_le.mp (abs_dist_sub_le_of_edistortionOn_le hi.1.le hi.2.2.1.le
    (Metric.mem_ball.mpr hu) (Metric.mem_ball.mpr hv))).2]

private theorem dist_le_image_of_pointed {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    {a₀ : A} {b₀ : B} {ε : ℝ} {i : A → B} (hi : IsPointedGHApprox ε a₀ b₀ i) {u v : A}
    (hu : dist u a₀ < 1 / ε) (hv : dist v a₀ < 1 / ε) : dist u v ≤ dist (i u) (i v) + ε := by
  linarith only [(abs_le.mp (abs_dist_sub_le_of_edistortionOn_le hi.1.le hi.2.2.1.le
    (Metric.mem_ball.mpr hu) (Metric.mem_ball.mpr hv))).1]

private theorem dist_image_base_le {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    {a₀ : A} {b₀ : B} {ε : ℝ} {i : A → B} (hi : IsPointedGHApprox ε a₀ b₀ i) {u : A}
    (hu : dist u a₀ < 1 / ε) : dist (i u) b₀ ≤ dist u a₀ + ε :=
  hi.2.1 ▸ dist_image_le_of_pointed hi hu (by rw [dist_self]; exact one_div_pos.mpr hi.1)

private theorem dist_image_le_of_gh {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    {ε : ℝ} {i : A → B} (hi : IsGHApprox ε i) (u v : A) : dist (i u) (i v) ≤ dist u v + ε := by
  linarith only [(abs_le.mp (abs_dist_sub_le_of_edistortion_le hi.1.le hi.2.1.le u v)).2]

private theorem dist_le_image_of_gh {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    {ε : ℝ} {i : A → B} (hi : IsGHApprox ε i) (u v : A) : dist u v ≤ dist (i u) (i v) + ε := by
  linarith only [(abs_le.mp (abs_dist_sub_le_of_edistortion_le hi.1.le hi.2.1.le u v)).1]

private theorem exists_pointed_lift {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    {a₀ : A} {b₀ : B} {ε : ℝ} {i : A → B} (hi : IsPointedGHApprox ε a₀ b₀ i) (z : B) :
    ∃ w : A, ε < min 1 (1 / (dist z b₀ + 2)) →
      dist w a₀ < 1 / ε ∧ dist (i w) z < ε ∧ dist w a₀ < dist z b₀ + 2 := by
  by_cases hε : ε < min 1 (1 / (dist z b₀ + 2))
  · have hrad := add_one_lt_inv hi.1 (lt_min_iff.mp hε).2; have h1 := (lt_min_iff.mp hε).1
    obtain ⟨_, ⟨w, hwB, rfl⟩, hzw⟩ := mem_epsTube_iff.mp (hi.2.2.2 (Metric.mem_ball.mpr
      (lt_sub_iff_add_lt.mpr ((add_lt_add_of_le_of_lt le_rfl h1).trans hrad))))
    have hd := dist_le_image_of_pointed hi (Metric.mem_ball.mp hwB)
      (by rw [dist_self]; exact one_div_pos.mpr hi.1)
    rw [hi.2.1] at hd; have ht := dist_triangle (i w) z b₀; rw [dist_comm (i w) z] at ht
    exact ⟨w, fun _ ↦ ⟨Metric.mem_ball.mp hwB, dist_comm z _ ▸ hzw,
      by linarith only [hd, ht, hzw, h1]⟩⟩
  · exact ⟨a₀, fun h' ↦ (hε h').elim⟩

private theorem exists_pointed_lift_seq {Xk : ℕ → Type*} {X : Type*}
    [∀ k, PseudoMetricSpace (Xk k)] [PseudoMetricSpace X]
    {pk : ∀ k, Xk k} {p : X} {εX : ℕ → ℝ} {iSeq : ∀ k, Xk k → X}
    (hεX : Tendsto εX atTop (𝓝 0)) (hi : ∀ k, IsPointedGHApprox (εX k) (pk k) p (iSeq k))
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ) (z : X) :
    ∃ zSeq : ∀ j, Xk (φ j),
      (∃ R : ℝ, ∀ᶠ j in atTop, dist (zSeq j) (pk (φ j)) ≤ R) ∧
      Tendsto (fun j ↦ dist (iSeq (φ j) (zSeq j)) z) atTop (𝓝 0) := by
  choose zSeq hzSeq using fun j ↦ exists_pointed_lift (hi (φ j)) z
  have hev := ev_lt_sub hεX hφ_mono (lt_min zero_lt_one (by positivity : 0 < 1 / (dist z p + 2)))
  exact ⟨zSeq, ⟨dist z p + 2, hev.mono fun j hj ↦ (hzSeq j hj).2.2.le⟩,
    squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
      (hev.mono fun j hj ↦ (hzSeq j hj).2.1.le) (hεX.comp hφ_mono.tendsto_atTop)⟩

private theorem exists_chain_of_connected {X : Type*} [PseudoMetricSpace X] [ConnectedSpace X]
    {η : ℝ} (hη : 0 < η) (p u : X) :
    ∃ (N : ℕ) (c : ℕ → X), c 0 = p ∧ c N = u ∧ ∀ t < N, dist (c t) (c (t + 1)) < η := by
  let S : Set X := {w | ∃ (N : ℕ) (c : ℕ → X),
    c 0 = p ∧ c N = w ∧ ∀ t < N, dist (c t) (c (t + 1)) < η}
  have hstep : ∀ {w z : X}, w ∈ S → dist w z < η → z ∈ S :=
    fun {w z} ⟨N, c, hc0, hcN, hcd⟩ hwz ↦ by
      refine ⟨N + 1, fun t ↦ if t ≤ N then c t else z, by simp [hc0], by simp, fun t ht ↦ ?_⟩
      by_cases hlt : t < N
      · simp only [hlt.le, show t + 1 ≤ N from hlt, ↓reduceIte]; exact hcd t hlt
      · rw [show t = N by omega]; simp only [le_refl, Nat.not_succ_le_self, ↓reduceIte, hcN]
        exact hwz
  have hS : S = univ := IsClopen.eq_univ
    ⟨isOpen_compl_iff.mp <| Metric.isOpen_iff.mpr fun w hw ↦
        ⟨η, hη, fun z hz hmem ↦ hw (hstep hmem (mem_ball.mp hz))⟩,
      Metric.isOpen_iff.mpr fun w hw ↦
        ⟨η, hη, fun z hz ↦ hstep hw (dist_comm z w ▸ mem_ball.mp hz)⟩⟩
    ⟨p, 0, fun _ ↦ p, rfl, rfl, fun _ ht ↦ (Nat.not_lt_zero _ ht).elim⟩
  have huS : u ∈ S := by rw [hS]; exact mem_univ u
  exact huS

private theorem eventually_pair_approx {Xk Yk : ℕ → Type*} {X Y : Type*}
    [∀ k, PseudoMetricSpace (Xk k)] [∀ k, PseudoMetricSpace (Yk k)]
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {pk : ∀ k, Xk k} {qk : ∀ k, Yk k} {p : X} {q : Y}
    {εX εY : ℕ → ℝ} {iSeq : ∀ k, Xk k → X} {jSeq : ∀ k, Yk k → Y}
    (hεX : Tendsto εX atTop (𝓝 0)) (hεY : Tendsto εY atTop (𝓝 0))
    (hi : ∀ k, IsPointedGHApprox (εX k) (pk k) p (iSeq k))
    (hj : ∀ k, IsPointedGHApprox (εY k) (qk k) q (jSeq k))
    {fSeq : ∀ k, Xk k → Yk k} {f : X → Y} {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hφ : ∀ (pSeq : ∀ j, Xk (φ j)) (z : X),
      (∃ R : ℝ, ∀ᶠ j in atTop, dist (pSeq j) (pk (φ j)) ≤ R) →
      Tendsto (fun j ↦ dist (iSeq (φ j) (pSeq j)) z) atTop (𝓝 0) →
      Tendsto (fun j ↦ dist (jSeq (φ j) (fSeq (φ j) (pSeq j))) (f z)) atTop (𝓝 0))
    {L : NNReal} (hL : ∀ k, LipschitzWith L (fSeq k))
    {C : ℝ} (hbase : ∀ k, dist (fSeq k (pk k)) (qk k) ≤ C)
    (u v : X) {ηX ηY : ℝ} (hηX : 0 < ηX) (hηY : 0 < ηY) :
    ∃ (j : ℕ) (uj vj : Xk (φ j)),
      dist (iSeq (φ j) uj) u < ηX ∧ dist (iSeq (φ j) vj) v < ηX ∧
      dist (jSeq (φ j) (fSeq (φ j) uj)) (f u) < ηY ∧
      dist (jSeq (φ j) (fSeq (φ j) vj)) (f v) < ηY ∧
      εX (φ j) < ηX ∧ εY (φ j) < ηY ∧
      dist uj (pk (φ j)) < 1 / εX (φ j) ∧ dist vj (pk (φ j)) < 1 / εX (φ j) ∧
      dist (fSeq (φ j) uj) (qk (φ j)) < 1 / εY (φ j) ∧
      dist (fSeq (φ j) vj) (qk (φ j)) < 1 / εY (φ j) := by
  obtain ⟨uSeq, ⟨Ru, hRu⟩, hu_lim⟩ := exists_pointed_lift_seq hεX hi hφ_mono u
  obtain ⟨vSeq, ⟨Rv, hRv⟩, hv_lim⟩ := exists_pointed_lift_seq hεX hi hφ_mono v
  let R₀ : ℝ := max (max Ru Rv) 0 + 1; let M₀ : ℝ := (L : ℝ) * R₀ + max C 0 + 1
  have hR₀0 : 0 < R₀ := by dsimp only [R₀]; linarith only [le_max_right (max Ru Rv) (0 : ℝ)]
  have hM₀0 : 0 < M₀ := by
    dsimp only [M₀]; linarith only [mul_nonneg L.coe_nonneg hR₀0.le, le_max_right C (0 : ℝ)]
  obtain ⟨j, hjuR, hjvR, hju, hjv, hjfu, hjfv, hjX, hjY⟩ :=
    (hRu.and (hRv.and ((tendsto_dist_zero_iff.mp hu_lim ηX hηX).and
      ((tendsto_dist_zero_iff.mp hv_lim ηX hηX).and
        ((tendsto_dist_zero_iff.mp (hφ uSeq u ⟨Ru, hRu⟩ hu_lim) ηY hηY).and
          ((tendsto_dist_zero_iff.mp (hφ vSeq v ⟨Rv, hRv⟩ hv_lim) ηY hηY).and
            ((ev_lt_sub hεX hφ_mono (lt_min hηX (by positivity : 0 < 1 / (R₀ + 1)))).and
              (ev_lt_sub hεY hφ_mono
                (lt_min hηY (by positivity : 0 < 1 / (M₀ + 1))))))))))).exists
  have hradX := lt_inv_of (hi (φ j)).1 (lt_min_iff.mp hjX).2
  have hradY := lt_inv_of (hj (φ j)).1 (lt_min_iff.mp hjY).2
  have hu_lt : dist (uSeq j) (pk (φ j)) < R₀ :=
    hjuR.trans_lt ((le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt (lt_add_one _)))
  have hv_lt : dist (vSeq j) (pk (φ j)) < R₀ :=
    hjvR.trans_lt ((le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt (lt_add_one _)))
  have hfb : ∀ w : Xk (φ j), dist w (pk (φ j)) < R₀ → dist (fSeq (φ j) w) (qk (φ j)) < M₀ :=
    fun w hw ↦ by
      have ht := dist_triangle (fSeq (φ j) w) (fSeq (φ j) (pk (φ j))) (qk (φ j))
      dsimp only [M₀]
      linarith only [ht, (hL (φ j)).dist_le_mul w (pk (φ j)),
        mul_le_mul_of_nonneg_left hw.le L.coe_nonneg, hbase (φ j), le_max_left C (0 : ℝ)]
  exact ⟨j, uSeq j, vSeq j, hju, hjv, hjfu, hjfv, (lt_min_iff.mp hjX).1, (lt_min_iff.mp hjY).1,
    hu_lt.trans hradX, hv_lt.trans hradX, (hfb _ hu_lt).trans hradY, (hfb _ hv_lt).trans hradY⟩

/-! ### Equicontinuous, Lipschitz, and isometric pointed map convergence -/

/-- Master Arzelà–Ascoli limit theorem along pointed Gromov–Hausdorff convergence for proper
metric spaces `(X, p)` and `(Y, q)`. -/
theorem exists_uniformContinuous_tendstoPointedGHMap {Xk Yk : ℕ → Type*} {X Y : Type*}
    [∀ k, PseudoMetricSpace (Xk k)] [∀ k, PseudoMetricSpace (Yk k)]
    [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y]
    {pk : ∀ k, Xk k} {qk : ∀ k, Yk k} {p : X} {q : Y}
    {εX εY : ℕ → ℝ} {iSeq : ∀ k, Xk k → X} {jSeq : ∀ k, Yk k → Y}
    (hεX : Tendsto εX atTop (𝓝 0)) (hεY : Tendsto εY atTop (𝓝 0))
    (hi : ∀ k, IsPointedGHApprox (εX k) (pk k) p (iSeq k))
    (hj : ∀ k, IsPointedGHApprox (εY k) (qk k) q (jSeq k))
    {fSeq : ∀ k, Xk k → Yk k} (hequi : IsEquicontinuousFamily fSeq)
    (hbdd : ∀ r > 0, ∃ M : ℝ, ∀ᶠ k in atTop, ∀ w : Xk k,
      dist w (pk k) < r → dist (fSeq k w) (qk k) ≤ M) :
    ∃ f : X → Y, UniformContinuous f ∧
      (Tendsto (fun k ↦ dist (fSeq k (pk k)) (qk k)) atTop (𝓝 0) → f p = q) ∧
      TendstoPointedGHMap pk iSeq jSeq fSeq f := by
  have : Nonempty X := ⟨p⟩
  let a : ℕ → X := fun n ↦ Nat.casesOn n p (TopologicalSpace.denseSeq X)
  have ha_dense : Dense (range a) := (TopologicalSpace.denseRange_denseSeq X).mono fun _ ↦ by
    rintro ⟨k, rfl⟩; exact ⟨k + 1, rfl⟩
  choose xSeq hxSeq using fun n k ↦ exists_pointed_lift (hi k) (a n)
  choose M hM0 hMbdd using fun n ↦
    show ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ k in atTop, ∀ w : Xk k,
        dist w (pk k) < dist (a n) p + 2 → dist (fSeq k w) (qk k) ≤ M by
      obtain ⟨M, hMn⟩ := hbdd (dist (a n) p + 2) (by positivity)
      exact ⟨max M 0, le_max_right _ _,
        hMn.mono fun k hk w hw ↦ (hk w hw).trans (le_max_left _ _)⟩
  let K : ℕ → Set Y := fun n ↦ Metric.closedBall q (M n + 1)
  have _ : ∀ n, CompactSpace (K n) := fun n ↦
    isCompact_iff_compactSpace.mp (isCompact_closedBall q _)
  have hev_mem : ∀ n, ∀ᶠ k in atTop, jSeq k (fSeq k (xSeq n k)) ∈ K n := fun n ↦
    ((ev_lt hεX (lt_min zero_lt_one (by positivity : 0 < 1 / (dist (a n) p + 2)))).and
      ((ev_lt hεY (lt_min zero_lt_one
        (one_div_pos.mpr (by linarith only [hM0 n] : 0 < M n + 2)))).and
        (hMbdd n))).mono fun k ⟨hkX, hkY, hkM⟩ ↦ by
      have hfk := hkM _ (hxSeq n k hkX).2.2
      have hradY := add_one_lt_inv (hj k).1 (lt_min_iff.mp hkY).2
      have hd := dist_image_base_le (hj k) (hfk.trans_lt ((lt_add_one (M n)).trans hradY))
      exact Metric.mem_closedBall.mpr (by linarith only [hd, hfk, (lt_min_iff.mp hkY).1])
  classical
  let seqP : ℕ → ∀ n : ℕ, K n := fun k n ↦
    if h : jSeq k (fSeq k (xSeq n k)) ∈ K n then ⟨jSeq k (fSeq k (xSeq n k)), h⟩
    else ⟨q, Metric.mem_closedBall_self (by linarith only [hM0 n])⟩
  obtain ⟨limP, -, φ, hφ_mono, hφ_lim⟩ := IsCompact.tendsto_subseq
    (isCompact_univ : IsCompact (univ : Set (∀ n, K n))) fun k ↦ mem_univ (seqP k)
  let b : ℕ → Y := fun n ↦ (limP n).1
  have hb_lim : ∀ n, Tendsto (fun k ↦ jSeq (φ k) (fSeq (φ k) (xSeq n (φ k)))) atTop (𝓝 (b n)) :=
    fun n ↦
      (continuous_subtype_val.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hφ_lim) n)).congr'
        ((hφ_mono.tendsto_atTop.eventually (hev_mem n)).mono fun k hk ↦ by simp [seqP, hk])
  have hb_unif : ∀ ε > 0, ∃ δ > 0, ∀ m n, dist (a m) (a n) < δ → dist (b m) (b n) ≤ ε := by
    intro ε hε; obtain ⟨δ, hδ0, hδ⟩ := hequi (ε / 2) (by positivity)
    refine ⟨δ / 2, by positivity, fun m n hmn ↦ le_of_tendsto ((hb_lim m).dist (hb_lim n)) ?_⟩
    have hMmn : 0 < max (M m) (M n) + 2 := by linarith only [hM0 m, le_max_left (M m) (M n)]
    refine ((ev_lt_sub hεX hφ_mono (lt_min (lt_min zero_lt_one (by positivity : 0 < δ / 6))
      (by positivity : 0 < 1 / (max (dist (a m) p) (dist (a n) p) + 2)))).and
      ((ev_lt_sub hεY hφ_mono (lt_min (by positivity : 0 < ε / 2) (one_div_pos.mpr hMmn))).and
        ((hφ_mono.tendsto_atTop.eventually (hMbdd m)).and
          (hφ_mono.tendsto_atTop.eventually (hMbdd n))))).mono fun k ⟨hkX, hkY, hkMm, hkMn⟩ ↦ ?_
    have hkX_l := lt_min_iff.mp (lt_min_iff.mp hkX).1; have hkX_r := (lt_min_iff.mp hkX).2
    obtain ⟨hxmB, hxm_i, hxm_d⟩ := hxSeq m (φ k) (lt_min hkX_l.1 <| hkX_r.trans_le
      (one_div_le_one_div_of_le (by positivity) (add_le_add_left (le_max_left _ _) 2)))
    obtain ⟨hxnB, hxn_i, hxn_d⟩ := hxSeq n (φ k) (lt_min hkX_l.1 <| hkX_r.trans_le
      (one_div_le_one_div_of_le (by positivity) (add_le_add_left (le_max_right _ _) 2)))
    have htriX := dist_triangle4 (iSeq (φ k) (xSeq m (φ k))) (a m) (a n)
      (iSeq (φ k) (xSeq n (φ k)))
    rw [dist_comm (a n) (iSeq (φ k) (xSeq n (φ k)))] at htriX
    have hfx := hδ (φ k) (xSeq m (φ k)) (xSeq n (φ k)) (by
      linarith only [dist_le_image_of_pointed (hi (φ k)) hxmB hxnB,
        htriX, hxm_i, hxn_i, hmn, hkX_l.2])
    have hradY := add_one_lt_inv (hj (φ k)).1 (lt_min_iff.mp hkY).2
    linarith only [dist_image_le_of_pointed (hj (φ k))
      (((hkMm _ hxm_d).trans (le_max_left _ _)).trans_lt ((lt_add_one _).trans hradY))
      (((hkMn _ hxn_d).trans (le_max_right _ _)).trans_lt ((lt_add_one _).trans hradY)),
      hfx, (lt_min_iff.mp hkY).1]
  let g_sub : range a → Y := fun w ↦ b w.2.choose
  have hg_unif : UniformContinuous g_sub := Metric.uniformContinuous_iff.mpr fun ε hε ↦ by
    obtain ⟨δ, hδ0, hδ⟩ := hb_unif (ε / 2) (by positivity)
    refine ⟨δ, hδ0, fun u v huv ↦ (hδ u.2.choose v.2.choose ?_).trans_lt (by linarith only [hε])⟩
    rw [u.2.choose_spec, v.2.choose_spec]; exact huv
  let f : X → Y := ha_dense.extend g_sub
  have hf_unif : UniformContinuous f := ha_dense.uniformContinuous_extend hg_unif
  have hf_on : ∀ n, f (a n) = b n := fun n ↦
    (ha_dense.extend_of_ind hg_unif ⟨a n, ⟨n, rfl⟩⟩).trans <|
      eq_of_dist_eq_zero <| le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by
        rw [zero_add]; obtain ⟨δ, hδ0, hδ⟩ := hb_unif ε hε
        exact hδ _ n (by rw [(⟨n, rfl⟩ : a n ∈ range a).choose_spec, dist_self]; exact hδ0))
        dist_nonneg
  have hconv : TendstoPointedGHMap pk iSeq jSeq fSeq f := by
    refine ⟨φ, hφ_mono, fun pSeq u ⟨R, hR⟩ hp_lim ↦ tendsto_dist_zero_iff.mpr fun ε hε ↦ ?_⟩
    obtain ⟨δ₁, hδ₁0, hδ₁⟩ := hequi (ε / 4) (by positivity)
    obtain ⟨δ₂, hδ₂0, hδ₂⟩ := Metric.uniformContinuous_iff.mp hf_unif (ε / 4) (by positivity)
    obtain ⟨_, ⟨n, rfl⟩, hun⟩ :=
      Metric.mem_closure_iff.mp (ha_dense u) (min (δ₁ / 4) δ₂) (lt_min (by positivity) hδ₂0)
    have hfun : dist (b n) (f u) < ε / 4 :=
      hf_on n ▸ hδ₂ (dist_comm u (a n) ▸ hun.trans_le (min_le_right _ _))
    let R₀ : ℝ := max (max R 0) (dist (a n) p + 2) + 1
    obtain ⟨M₀, hM₀⟩ := hbdd R₀ (by
      dsimp only [R₀]
      linarith only [(le_max_right R (0 : ℝ)).trans (le_max_left (max R 0) (dist (a n) p + 2))])
    let M₁ : ℝ := max (max M₀ (M n)) 0
    have hM₁_pos : 0 < M₁ + 2 := by linarith only [le_max_right (max M₀ (M n)) (0 : ℝ)]
    refine (hR.and ((tendsto_dist_zero_iff.mp hp_lim (δ₁ / 4) (by positivity)).and
      ((Metric.tendsto_nhds.mp (hb_lim n) (ε / 4) (by positivity)).and
        ((ev_lt_sub hεX hφ_mono (lt_min (lt_min zero_lt_one (by positivity : 0 < δ₁ / 4))
          (by positivity : 0 < 1 / (R₀ + 1)))).and
        ((ev_lt_sub hεY hφ_mono
          (lt_min (by positivity : 0 < ε / 4) (one_div_pos.mpr hM₁_pos))).and
          ((hφ_mono.tendsto_atTop.eventually hM₀).and
            (hφ_mono.tendsto_atTop.eventually (hMbdd n)))))))).mono
      fun j ⟨hjR, hjp, hjb, hjX, hjY, hjM₀, hjMn⟩ ↦ ?_
    have hjX_l := lt_min_iff.mp (lt_min_iff.mp hjX).1
    have hradX := lt_inv_of (hi (φ j)).1 (lt_min_iff.mp hjX).2
    have hR0_ge : dist (a n) p + 2 ≤ R₀ + 1 := by
      dsimp only [R₀]; linarith only [le_max_right (max R 0) (dist (a n) p + 2)]
    obtain ⟨hxnB, hxn_i, hxn_d⟩ := hxSeq n (φ j) (lt_min hjX_l.1 <|
      (lt_min_iff.mp hjX).2.trans_le (one_div_le_one_div_of_le (by positivity) hR0_ge))
    have hp_lt : dist (pSeq j) (pk (φ j)) < R₀ :=
      hjR.trans_lt ((le_max_left R 0).trans_lt ((le_max_left _ _).trans_lt (lt_add_one _)))
    have htriX := dist_triangle4 (iSeq (φ j) (pSeq j)) u (a n) (iSeq (φ j) (xSeq n (φ j)))
    rw [dist_comm (a n) (iSeq (φ j) (xSeq n (φ j)))] at htriX
    have hfp := hδ₁ (φ j) (pSeq j) (xSeq n (φ j)) (by
      linarith only [dist_le_image_of_pointed (hi (φ j)) (hp_lt.trans hradX) hxnB,
        htriX, hjp, hun.trans_le (min_le_left _ _), hxn_i, hjX_l.2])
    have hradY := add_one_lt_inv (hj (φ j)).1 (lt_min_iff.mp hjY).2
    have htriY := dist_triangle4 (jSeq (φ j) (fSeq (φ j) (pSeq j)))
      (jSeq (φ j) (fSeq (φ j) (xSeq n (φ j)))) (b n) (f u)
    linarith only [htriY, dist_image_le_of_pointed (hj (φ j))
      (((hjM₀ _ hp_lt).trans ((le_max_left _ _).trans (le_max_left _ _))).trans_lt
        ((lt_add_one M₁).trans hradY))
      (((hjMn _ hxn_d).trans ((le_max_right _ _).trans (le_max_left _ _))).trans_lt
        ((lt_add_one M₁).trans hradY)), hfp, hjb, hfun, (lt_min_iff.mp hjY).1]
  refine ⟨f, hf_unif, fun hbase ↦ ?_, hconv⟩
  obtain ⟨ψ, hψ_mono, hψ⟩ := hconv
  have h1 := hψ (fun j ↦ pk (ψ j)) p ⟨0, Eventually.of_forall fun _ ↦ by simp⟩ (by
    simp_rw [(hi _).2.1, dist_self]; exact tendsto_const_nhds)
  have h2 : Tendsto (fun j ↦ dist (jSeq (ψ j) (fSeq (ψ j) (pk (ψ j)))) q) atTop (𝓝 0) :=
    tendsto_dist_zero_iff.mpr fun ε hε ↦
      ((ev_lt_sub hbase hψ_mono (lt_min (by positivity : 0 < ε / 2) zero_lt_one)).and
        (ev_lt_sub hεY hψ_mono (lt_min (by positivity : 0 < ε / 2)
          (by norm_num : (0 : ℝ) < 1 / 2)))).mono fun j ⟨hj1, hj2⟩ ↦ by
        have hrad : (1 : ℝ) < 1 / εY (ψ j) := lt_inv_of (hj (ψ j)).1 (by
          have h2' := (lt_min_iff.mp hj2).2; norm_num at h2' ⊢; exact h2')
        linarith only [dist_image_base_le (hj (ψ j)) ((lt_min_iff.mp hj1).2.trans hrad),
          (lt_min_iff.mp hj1).1, (lt_min_iff.mp hj2).1]
  exact tendsto_nhds_unique (Metric.tendsto_nhds.mpr (tendsto_dist_zero_iff.mp h1))
    (Metric.tendsto_nhds.mpr (tendsto_dist_zero_iff.mp h2))

/-- Equicontinuous pointed map convergence when `X` is connected and basepoint images stay
bounded. -/
theorem exists_uniformContinuous_tendstoPointedGHMap_of_connected
    {Xk Yk : ℕ → Type*} {X Y : Type*}
    [∀ k, PseudoMetricSpace (Xk k)] [∀ k, PseudoMetricSpace (Yk k)]
    [MetricSpace X] [ProperSpace X] [ConnectedSpace X] [MetricSpace Y] [ProperSpace Y]
    {pk : ∀ k, Xk k} {qk : ∀ k, Yk k} {p : X} {q : Y}
    {εX εY : ℕ → ℝ} {iSeq : ∀ k, Xk k → X} {jSeq : ∀ k, Yk k → Y}
    (hεX : Tendsto εX atTop (𝓝 0)) (hεY : Tendsto εY atTop (𝓝 0))
    (hi : ∀ k, IsPointedGHApprox (εX k) (pk k) p (iSeq k))
    (hj : ∀ k, IsPointedGHApprox (εY k) (qk k) q (jSeq k))
    {fSeq : ∀ k, Xk k → Yk k} (hequi : IsEquicontinuousFamily fSeq)
    {C : ℝ} (hbase : ∀ k, dist (fSeq k (pk k)) (qk k) ≤ C) :
    ∃ f : X → Y, UniformContinuous f ∧
      (Tendsto (fun k ↦ dist (fSeq k (pk k)) (qk k)) atTop (𝓝 0) → f p = q) ∧
      TendstoPointedGHMap pk iSeq jSeq fSeq f := by
  refine exists_uniformContinuous_tendstoPointedGHMap hεX hεY hi hj hequi fun r hr ↦ ?_
  obtain ⟨δ, hδ0, hδ⟩ := hequi 1 zero_lt_one
  obtain ⟨Fset, -, hFfin, hFcov⟩ := (isCompact_closedBall p (r + 1)).elim_finite_subcover_image
    (fun _ _ ↦ Metric.isOpen_ball) (fun u hu ↦
      mem_biUnion hu (Metric.mem_ball_self (by positivity : 0 < δ / 4)))
  let F : Finset X := hFfin.toFinset
  have hFcov' : ∀ z ∈ Metric.closedBall p (r + 1), ∃ u ∈ F, z ∈ Metric.ball u (δ / 4) :=
    fun z hz ↦ let ⟨u, hu, hzu⟩ := mem_iUnion₂.mp (hFcov hz); ⟨u, hFfin.mem_toFinset.mpr hu, hzu⟩
  obtain ⟨u₀, hu₀F, -⟩ := hFcov' p (Metric.mem_closedBall_self (by positivity : (0 : ℝ) ≤ r + 1))
  choose N_of c_of hc0 hcN hcd using fun u : F ↦
    exists_chain_of_connected (by positivity : 0 < δ / 4) p u.1
  let Nmax : ℕ := F.attach.sup N_of
  let rad_of : F → ℝ := fun u ↦ (Finset.range (N_of u + 1)).sup'
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ fun t ↦ dist (c_of u t) p
  let Rmax : ℝ := max (r + 2) (F.attach.sup' ⟨⟨u₀, hu₀F⟩, Finset.mem_attach _ _⟩ rad_of)
  have hRmax_ge : r + 2 ≤ Rmax := le_max_left _ _
  have hRmax : ∀ (u : F), ∀ t ≤ N_of u, dist (c_of u t) p ≤ Rmax := fun u t ht ↦
    ((Finset.le_sup' (fun t ↦ dist (c_of u t) p)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))).trans
      (Finset.le_sup' rad_of (Finset.mem_attach _ u))).trans (le_max_right _ _)
  refine ⟨C + (Nmax + 2 : ℝ), (ev_lt hεX (lt_min (lt_min zero_lt_one (by positivity : 0 < δ / 8))
    (one_div_pos.mpr (by linarith only [hr, hRmax_ge] : 0 < Rmax + 3)))).mono fun k hk w hw ↦ ?_⟩
  have hk_l := lt_min_iff.mp (lt_min_iff.mp hk).1
  have hradX := add_one_lt_inv (hi k).1
    (by have h2 := (lt_min_iff.mp hk).2; rwa [show Rmax + 3 = (Rmax + 1) + 2 by ring] at h2)
  have hwB : dist w (pk k) < 1 / εX k :=
    hw.trans ((by linarith only [hRmax_ge] : r < Rmax + 1 + 1).trans hradX)
  obtain ⟨u, huF, hiw_u⟩ := hFcov' (iSeq k w)
    (Metric.mem_closedBall.mpr (by linarith only [dist_image_base_le (hi k) hwB, hw, hk_l.1]))
  let uF : F := ⟨u, huF⟩
  choose z_seq hz_seq using fun t ↦ exists_pointed_lift (hi k) (c_of uF t)
  have hz_mem : ∀ t ≤ N_of uF, dist (z_seq t) (pk k) < 1 / εX k ∧
      dist (iSeq k (z_seq t)) (c_of uF t) < εX k := fun t ht ↦
    have hcond := lt_min hk_l.1 ((lt_min_iff.mp hk).2.trans_le
      (one_div_le_one_div_of_le (by positivity) (by linarith only [hRmax uF t ht])))
    ⟨(hz_seq t hcond).1, (hz_seq t hcond).2.1⟩
  have hwalk : ∀ m ≤ N_of uF, dist (fSeq k (z_seq m)) (fSeq k (z_seq 0)) ≤ (m : ℝ) := by
    intro m hm; induction m with
    | zero => simp
    | succ m ih =>
      have ⟨hz1, hd1⟩ := hz_mem m (Nat.le_of_succ_le hm); have ⟨hz2, hd2⟩ := hz_mem (m + 1) hm
      have htri := dist_triangle4 (iSeq k (z_seq m)) (c_of uF m) (c_of uF (m + 1))
        (iSeq k (z_seq (m + 1)))
      rw [dist_comm (c_of uF (m + 1)) (iSeq k (z_seq (m + 1)))] at htri
      have hst := hδ k (z_seq m) (z_seq (m + 1)) (by
        linarith only [dist_le_image_of_pointed (hi k) hz1 hz2,
          htri, hd1, hd2, hcd uF m hm, hk_l.2, hδ0])
      have ht := dist_triangle (fSeq k (z_seq (m + 1))) (fSeq k (z_seq m)) (fSeq k (z_seq 0))
      rw [dist_comm (fSeq k (z_seq (m + 1))) (fSeq k (z_seq m))] at ht
      push_cast; linarith only [ht, ih (Nat.le_of_succ_le hm), hst]
  have hfirst : dist (fSeq k (z_seq 0)) (fSeq k (pk k)) < 1 := by
    have ⟨hz0, hd0⟩ := hz_mem 0 (Nat.zero_le _); rw [hc0 uF] at hd0
    have hdd := dist_le_image_of_pointed (hi k) hz0
      (by rw [dist_self]; exact one_div_pos.mpr (hi k).1)
    rw [(hi k).2.1] at hdd; exact hδ k _ _ (by linarith only [hdd, hd0, hk_l.2, hδ0])
  have hlast : dist (fSeq k w) (fSeq k (z_seq (N_of uF))) < 1 := by
    have ⟨hzN, hdN⟩ := hz_mem (N_of uF) le_rfl; rw [hcN uF] at hdN; dsimp only [uF] at hdN
    have htri := dist_triangle (iSeq k w) u (iSeq k (z_seq (N_of uF)))
    rw [dist_comm u (iSeq k (z_seq (N_of uF)))] at htri
    exact hδ k w (z_seq (N_of uF)) (by
      linarith only [dist_le_image_of_pointed (hi k) hwB hzN,
        htri, mem_ball.mp hiw_u, hdN, hk_l.2, hδ0])
  have ht1 := dist_triangle (fSeq k w) (fSeq k (z_seq (N_of uF))) (qk k)
  have ht2 := dist_triangle4 (fSeq k (z_seq (N_of uF))) (fSeq k (z_seq 0)) (fSeq k (pk k)) (qk k)
  have hNle : (N_of uF : ℝ) ≤ (Nmax : ℝ) :=
    Nat.cast_le.mpr (Finset.le_sup (f := N_of) (Finset.mem_attach _ uF))
  linarith only [ht1, ht2, hlast, hwalk (N_of uF) le_rfl, hfirst, hbase k, hNle]

/-- Equicontinuous pointed map convergence when `Yk k` are uniformly bounded around `qk k`. -/
theorem exists_uniformContinuous_tendstoPointedGHMap_of_bounded
    {Xk Yk : ℕ → Type*} {X Y : Type*}
    [∀ k, PseudoMetricSpace (Xk k)] [∀ k, PseudoMetricSpace (Yk k)]
    [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y]
    {pk : ∀ k, Xk k} {qk : ∀ k, Yk k} {p : X} {q : Y}
    {εX εY : ℕ → ℝ} {iSeq : ∀ k, Xk k → X} {jSeq : ∀ k, Yk k → Y}
    (hεX : Tendsto εX atTop (𝓝 0)) (hεY : Tendsto εY atTop (𝓝 0))
    (hi : ∀ k, IsPointedGHApprox (εX k) (pk k) p (iSeq k))
    (hj : ∀ k, IsPointedGHApprox (εY k) (qk k) q (jSeq k))
    {fSeq : ∀ k, Xk k → Yk k} (hequi : IsEquicontinuousFamily fSeq)
    {M : ℝ} (hbddY : ∀ k (y : Yk k), dist y (qk k) ≤ M) :
    ∃ f : X → Y, UniformContinuous f ∧
      (Tendsto (fun k ↦ dist (fSeq k (pk k)) (qk k)) atTop (𝓝 0) → f p = q) ∧
      TendstoPointedGHMap pk iSeq jSeq fSeq f :=
  exists_uniformContinuous_tendstoPointedGHMap hεX hεY hi hj hequi fun _ _ ↦
    ⟨M, Eventually.of_forall fun k w _ ↦ hbddY k (fSeq k w)⟩

/-- Pointed Gromov–Hausdorff limit of `L`-Lipschitz maps with bounded basepoint images is
`L`-Lipschitz. -/
theorem exists_lipschitzWith_tendstoPointedGHMap {Xk Yk : ℕ → Type*} {X Y : Type*}
    [∀ k, PseudoMetricSpace (Xk k)] [∀ k, PseudoMetricSpace (Yk k)]
    [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y]
    {pk : ∀ k, Xk k} {qk : ∀ k, Yk k} {p : X} {q : Y}
    {εX εY : ℕ → ℝ} {iSeq : ∀ k, Xk k → X} {jSeq : ∀ k, Yk k → Y}
    (hεX : Tendsto εX atTop (𝓝 0)) (hεY : Tendsto εY atTop (𝓝 0))
    (hi : ∀ k, IsPointedGHApprox (εX k) (pk k) p (iSeq k))
    (hj : ∀ k, IsPointedGHApprox (εY k) (qk k) q (jSeq k))
    {L : NNReal} {fSeq : ∀ k, Xk k → Yk k} (hL : ∀ k, LipschitzWith L (fSeq k))
    {C : ℝ} (hbase : ∀ k, dist (fSeq k (pk k)) (qk k) ≤ C) :
    ∃ f : X → Y, LipschitzWith L f ∧
      (Tendsto (fun k ↦ dist (fSeq k (pk k)) (qk k)) atTop (𝓝 0) → f p = q) ∧
      TendstoPointedGHMap pk iSeq jSeq fSeq f := by
  obtain ⟨f, _, hpq, φ, hφ_mono, hφ⟩ := exists_uniformContinuous_tendstoPointedGHMap hεX hεY hi hj
    (fun ε hε ↦ ⟨ε / ((L : ℝ) + 1), by positivity, fun k x y hxy ↦ by
      have h2 := mul_le_mul_of_nonneg_right (by linarith only : (L : ℝ) ≤ (L : ℝ) + 1)
        (dist_nonneg (x := x) (y := y))
      linarith only [(hL k).dist_le_mul x y, h2,
        (lt_div_iff₀ (by positivity : (0 : ℝ) < (L : ℝ) + 1)).mp hxy]⟩)
    (fun r _ ↦ ⟨(L : ℝ) * r + C, Eventually.of_forall fun k w hw ↦ by
      have ht := dist_triangle (fSeq k w) (fSeq k (pk k)) (qk k)
      linarith only [ht, (hL k).dist_le_mul w (pk k),
        mul_le_mul_of_nonneg_left hw.le L.coe_nonneg, hbase k]⟩)
  refine ⟨f, LipschitzWith.of_dist_le_mul fun u v ↦ le_of_forall_pos_le_add fun δ hδ ↦ ?_,
    hpq, ⟨φ, hφ_mono, hφ⟩⟩
  obtain ⟨j, uj, vj, hju, hjv, hjfu, hjfv, hjX, hjY, huB, hvB, hfuB, hfvB⟩ :=
    eventually_pair_approx hεX hεY hi hj hφ_mono hφ hL hbase u v
      (by positivity : 0 < δ / (12 * ((L : ℝ) + 1))) (by positivity : 0 < δ / 4)
  have htriX := dist_triangle4 (iSeq (φ j) uj) u v (iSeq (φ j) vj)
  rw [dist_comm v (iSeq (φ j) vj)] at htriX
  have htriY := dist_triangle4 (f u) (jSeq (φ j) (fSeq (φ j) uj))
    (jSeq (φ j) (fSeq (φ j) vj)) (f v)
  rw [dist_comm (f u) (jSeq (φ j) (fSeq (φ j) uj))] at htriY
  have hXbd : dist uj vj < dist u v + 3 * (δ / (12 * ((L : ℝ) + 1))) := by
    linarith only [dist_le_image_of_pointed (hi (φ j)) huB hvB, htriX, hju, hjv, hjX]
  linarith only [htriY, dist_image_le_of_pointed (hj (φ j)) hfuB hfvB,
    (hL (φ j)).dist_le_mul uj vj, mul_le_mul_of_nonneg_left hXbd.le L.coe_nonneg,
    mul_div_add_one_le L.coe_nonneg (by norm_num : (0 : ℝ) ≤ 3)
      (by norm_num : (0 : ℝ) < 12) hδ.le, hjfu, hjfv, hjY]

/-- Pointed Gromov–Hausdorff limit of isometries with bounded basepoint images is an isometry. -/
theorem exists_isometry_tendstoPointedGHMap {Xk Yk : ℕ → Type*} {X Y : Type*}
    [∀ k, PseudoMetricSpace (Xk k)] [∀ k, PseudoMetricSpace (Yk k)]
    [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y]
    {pk : ∀ k, Xk k} {qk : ∀ k, Yk k} {p : X} {q : Y}
    {εX εY : ℕ → ℝ} {iSeq : ∀ k, Xk k → X} {jSeq : ∀ k, Yk k → Y}
    (hεX : Tendsto εX atTop (𝓝 0)) (hεY : Tendsto εY atTop (𝓝 0))
    (hi : ∀ k, IsPointedGHApprox (εX k) (pk k) p (iSeq k))
    (hj : ∀ k, IsPointedGHApprox (εY k) (qk k) q (jSeq k))
    {fSeq : ∀ k, Xk k → Yk k} (hisom : ∀ k, Isometry (fSeq k))
    {C : ℝ} (hbase : ∀ k, dist (fSeq k (pk k)) (qk k) ≤ C) :
    ∃ f : X → Y, Isometry f ∧
      (Tendsto (fun k ↦ dist (fSeq k (pk k)) (qk k)) atTop (𝓝 0) → f p = q) ∧
      TendstoPointedGHMap pk iSeq jSeq fSeq f := by
  obtain ⟨f, hf1, hpq, φ, hφ_mono, hφ⟩ := exists_lipschitzWith_tendstoPointedGHMap hεX hεY hi hj
    (L := 1) (fun k ↦ (hisom k).lipschitzWith) hbase
  refine ⟨f, Isometry.of_dist_eq fun u v ↦ le_antisymm (by simpa using hf1.dist_le_mul u v)
    (le_of_forall_pos_le_add fun δ hδ ↦ ?_), hpq, ⟨φ, hφ_mono, hφ⟩⟩
  obtain ⟨j, uj, vj, hju, hjv, hjfu, hjfv, hjX, hjY, huB, hvB, hfuB, hfvB⟩ :=
    eventually_pair_approx hεX hεY hi hj hφ_mono hφ (fun k ↦ (hisom k).lipschitzWith) hbase u v
      (by positivity : 0 < δ / 6) (by positivity : 0 < δ / 6)
  have htriX := dist_triangle4 u (iSeq (φ j) uj) (iSeq (φ j) vj) v
  rw [dist_comm u (iSeq (φ j) uj)] at htriX
  have htriY := dist_triangle4 (jSeq (φ j) (fSeq (φ j) uj)) (f u) (f v)
    (jSeq (φ j) (fSeq (φ j) vj))
  rw [dist_comm (f v) (jSeq (φ j) (fSeq (φ j) vj))] at htriY
  linarith only [htriX, htriY, dist_image_le_of_pointed (hi (φ j)) huB hvB,
    dist_le_image_of_pointed (hj (φ j)) hfuB hfvB, (hisom (φ j)).dist_eq uj vj,
    hju, hjv, hjfu, hjfv, hjX, hjY]

/-- Pointed Gromov–Hausdorff limit of surjective isometries with bounded basepoint images is a
surjective isometry. -/
theorem exists_isometry_surjective_tendstoPointedGHMap {Xk Yk : ℕ → Type*} {X Y : Type*}
    [∀ k, PseudoMetricSpace (Xk k)] [∀ k, PseudoMetricSpace (Yk k)]
    [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y]
    {pk : ∀ k, Xk k} {qk : ∀ k, Yk k} {p : X} {q : Y}
    {εX εY : ℕ → ℝ} {iSeq : ∀ k, Xk k → X} {jSeq : ∀ k, Yk k → Y}
    (hεX : Tendsto εX atTop (𝓝 0)) (hεY : Tendsto εY atTop (𝓝 0))
    (hi : ∀ k, IsPointedGHApprox (εX k) (pk k) p (iSeq k))
    (hj : ∀ k, IsPointedGHApprox (εY k) (qk k) q (jSeq k))
    {fSeq : ∀ k, Xk k → Yk k} (hisom : ∀ k, Isometry (fSeq k))
    (hsurj : ∀ k, Function.Surjective (fSeq k))
    {C : ℝ} (hbase : ∀ k, dist (fSeq k (pk k)) (qk k) ≤ C) :
    ∃ f : X → Y, Isometry f ∧ Function.Surjective f ∧
      (Tendsto (fun k ↦ dist (fSeq k (pk k)) (qk k)) atTop (𝓝 0) → f p = q) ∧
      TendstoPointedGHMap pk iSeq jSeq fSeq f := by
  obtain ⟨f, hf_isom, hpq, φ, hφ_mono, hφ⟩ :=
    exists_isometry_tendstoPointedGHMap hεX hεY hi hj hisom hbase
  refine ⟨f, hf_isom, fun y ↦ ?_, hpq, ⟨φ, hφ_mono, hφ⟩⟩
  let rX : ℝ := dist y q + 2 + max C 0 + 1
  have hrX0 : 0 < rX := by
    dsimp only [rX]; linarith only [dist_nonneg (x := y) (y := q), le_max_right C (0 : ℝ)]
  choose vSeq hvSeq using fun j ↦ exists_pointed_lift (hj (φ j)) y
  choose wSeq hwSeq using fun j ↦ hsurj (φ j) (vSeq j)
  have hev_cond := (ev_lt_sub hεY hφ_mono
    (lt_min zero_lt_one (by positivity : 0 < 1 / (dist y q + 2)))).and
      (ev_lt_sub hεX hφ_mono (lt_min zero_lt_one (by positivity : 0 < 1 / (rX + 1))))
  have hw_info : ∀ j, εY (φ j) < min 1 (1 / (dist y q + 2)) ∧ εX (φ j) < min 1 (1 / (rX + 1)) →
      dist (jSeq (φ j) (fSeq (φ j) (wSeq j))) y < εY (φ j) ∧ dist (wSeq j) (pk (φ j)) ≤ rX ∧
      iSeq (φ j) (wSeq j) ∈ Metric.closedBall p (rX + 1) := fun j ⟨hY, hX⟩ ↦ by
    obtain ⟨-, hv_i, hv_d⟩ := hvSeq j hY
    have hw_d : dist (wSeq j) (pk (φ j)) ≤ rX := by
      have ht := dist_triangle (fSeq (φ j) (wSeq j)) (qk (φ j)) (fSeq (φ j) (pk (φ j)))
      rw [(hisom (φ j)).dist_eq, dist_comm (qk (φ j)), hwSeq j] at ht
      dsimp only [rX]; linarith only [ht, hv_d, hbase (φ j), le_max_left C (0 : ℝ)]
    have hdw := dist_image_base_le (hi (φ j))
      (hw_d.trans_lt (lt_inv_of (hi (φ j)).1 (lt_min_iff.mp hX).2))
    exact ⟨hwSeq j ▸ hv_i, hw_d,
      Metric.mem_closedBall.mpr (by linarith only [hdw, hw_d, (lt_min_iff.mp hX).1])⟩
  classical
  let uPt : ℕ → X := fun j ↦
    if iSeq (φ j) (wSeq j) ∈ Metric.closedBall p (rX + 1) then iSeq (φ j) (wSeq j) else p
  have huPt : ∀ j, uPt j ∈ Metric.closedBall p (rX + 1) := fun j ↦ by
    dsimp only [uPt]; split_ifs with h; exacts [h, Metric.mem_closedBall_self (by positivity)]
  obtain ⟨x, -, σ, hσ_mono, hσ_lim⟩ :=
    IsCompact.tendsto_subseq (isCompact_closedBall p (rX + 1)) huPt
  have hlim_wx : Tendsto (fun m ↦ dist (iSeq (φ (σ m)) (wSeq (σ m))) x) atTop (𝓝 0) :=
    tendsto_dist_zero_iff.mpr fun δ hδ ↦
      ((Metric.tendsto_nhds.mp hσ_lim δ hδ).and (hσ_mono.tendsto_atTop.eventually hev_cond)).mono
        fun m ⟨hm1, hm2⟩ ↦
          (show uPt (σ m) = iSeq (φ (σ m)) (wSeq (σ m)) by
            dsimp only [uPt]; simp only [(hw_info (σ m) hm2).2.2, ↓reduceIte]) ▸ hm1
  obtain ⟨zSeq, ⟨Rz, hRz⟩, hz_lim⟩ := exists_pointed_lift_seq hεX hi hφ_mono x
  have hfz_lim := hφ zSeq x ⟨Rz, hRz⟩ hz_lim
  refine ⟨x, eq_of_dist_eq_zero <|
    le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) dist_nonneg⟩
  rw [zero_add]; let R₀ : ℝ := max (max rX Rz) 0 + 1; let M₀ : ℝ := R₀ + max C 0 + 1
  have hR₀0 : 0 < R₀ := by dsimp only [R₀]; linarith only [le_max_right (max rX Rz) (0 : ℝ)]
  have hM₀0 : 0 < M₀ := by dsimp only [M₀]; linarith only [hR₀0, le_max_right C (0 : ℝ)]
  obtain ⟨m, hm1, hm2, hm3, hm4, hm5, hmX, hmY⟩ :=
    ((hσ_mono.tendsto_atTop.eventually hev_cond).and ((hσ_mono.tendsto_atTop.eventually hRz).and
      ((tendsto_dist_zero_iff.mp hlim_wx (δ / 6) (by positivity)).and
        ((hσ_mono.tendsto_atTop.eventually (tendsto_dist_zero_iff.mp hz_lim (δ / 6)
          (by positivity))).and ((hσ_mono.tendsto_atTop.eventually
            (tendsto_dist_zero_iff.mp hfz_lim (δ / 6) (by positivity))).and
              ((ev_lt_sub2 hεX hφ_mono hσ_mono (lt_min (by positivity : 0 < δ / 6)
                (by positivity : 0 < 1 / (R₀ + 1)))).and (ev_lt_sub2 hεY hφ_mono hσ_mono
                  (lt_min (by positivity : 0 < δ / 6)
                    (by positivity : 0 < 1 / (M₀ + 1)))))))))).exists
  obtain ⟨hw_y, hw_rX, -⟩ := hw_info (σ m) hm1
  have hradX := lt_inv_of (hi (φ (σ m))).1 (lt_min_iff.mp hmX).2
  have hradY := lt_inv_of (hj (φ (σ m))).1 (lt_min_iff.mp hmY).2
  have hw_lt : dist (wSeq (σ m)) (pk (φ (σ m))) < R₀ :=
    hw_rX.trans_lt ((le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt (lt_add_one _)))
  have hz_lt : dist (zSeq (σ m)) (pk (φ (σ m))) < R₀ :=
    hm2.trans_lt ((le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt (lt_add_one _)))
  have hfb : ∀ w : Xk (φ (σ m)), dist w (pk (φ (σ m))) < R₀ →
      dist (fSeq (φ (σ m)) w) (qk (φ (σ m))) < M₀ := fun w hw ↦ by
    have ht := dist_triangle (fSeq (φ (σ m)) w) (fSeq (φ (σ m)) (pk (φ (σ m)))) (qk (φ (σ m)))
    rw [(hisom (φ (σ m))).dist_eq] at ht; dsimp only [M₀]
    linarith only [ht, hw, hbase (φ (σ m)), le_max_left C (0 : ℝ)]
  have htriX := dist_triangle (iSeq (φ (σ m)) (wSeq (σ m))) x (iSeq (φ (σ m)) (zSeq (σ m)))
  rw [dist_comm x (iSeq (φ (σ m)) (zSeq (σ m)))] at htriX
  have htriY := dist_triangle4 (f x) (jSeq (φ (σ m)) (fSeq (φ (σ m)) (zSeq (σ m))))
    (jSeq (φ (σ m)) (fSeq (φ (σ m)) (wSeq (σ m)))) y
  rw [dist_comm (f x) (jSeq (φ (σ m)) (fSeq (φ (σ m)) (zSeq (σ m)))),
    dist_comm (jSeq (φ (σ m)) (fSeq (φ (σ m)) (zSeq (σ m))))
      (jSeq (φ (σ m)) (fSeq (φ (σ m)) (wSeq (σ m))))] at htriY
  linarith only [htriY, dist_image_le_of_pointed (hj (φ (σ m))) ((hfb _ hw_lt).trans hradY)
    ((hfb _ hz_lt).trans hradY), (hisom (φ (σ m))).dist_eq (wSeq (σ m)) (zSeq (σ m)),
    dist_le_image_of_pointed (hi (φ (σ m))) (hw_lt.trans hradX) (hz_lt.trans hradX),
    htriX, hm3, hm4, hm5, hw_y, (lt_min_iff.mp hmX).1, (lt_min_iff.mp hmY).1]

/-! ### Compact Gromov–Hausdorff limits of `L`-Lipschitz maps -/

/-- Compact Gromov–Hausdorff limit of `L`-Lipschitz maps along explicit sequences of global
Gromov–Hausdorff approximations `iSeq k : Xk k → X` and `jSeq k : Yk k → Y`. -/
theorem exists_lipschitzWith_of_isGHApprox_seq {Xk Yk : ℕ → Type*} {X Y : Type*}
    [∀ k, PseudoMetricSpace (Xk k)] [∀ k, PseudoMetricSpace (Yk k)]
    [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    {εX εY : ℕ → ℝ} {iSeq : ∀ k, Xk k → X} {jSeq : ∀ k, Yk k → Y}
    (hεX : Tendsto εX atTop (𝓝 0)) (hεY : Tendsto εY atTop (𝓝 0))
    (hi : ∀ k, IsGHApprox (εX k) (iSeq k)) (hj : ∀ k, IsGHApprox (εY k) (jSeq k))
    {L : NNReal} {ψSeq : ∀ k, Yk k → Xk k} (hL : ∀ k, LipschitzWith L (ψSeq k)) :
    ∃ ψ : Y → X, LipschitzWith L ψ ∧ TendstoMapPointedGH jSeq iSeq ψSeq ψ ∧
      ((∀ k, Function.Surjective (ψSeq k)) → Function.Surjective ψ) := by
  let a : ℕ → Y := TopologicalSpace.denseSeq Y
  have ha_dense : Dense (range a) := TopologicalSpace.denseRange_denseSeq Y
  choose ySeq hySeq using fun n k ↦ show ∃ w : Yk k, dist (jSeq k w) (a n) < εY k by
    obtain ⟨_, ⟨w, rfl⟩, hyw⟩ := mem_epsTube_iff.mp ((hj k).2.2 ▸ mem_univ (a n))
    exact ⟨w, dist_comm (a n) _ ▸ hyw⟩
  obtain ⟨b, -, φ, hφ_mono, hφ_lim⟩ := IsCompact.tendsto_subseq
    (isCompact_univ : IsCompact (univ : Set (ℕ → X)))
    fun k ↦ mem_univ (fun n ↦ iSeq k (ψSeq k (ySeq n k)))
  have hb_lim : ∀ n, Tendsto (fun k ↦ iSeq (φ k) (ψSeq (φ k) (ySeq n (φ k)))) atTop (𝓝 (b n)) :=
    fun n ↦ (tendsto_pi_nhds.mp hφ_lim) n
  have hb_lip : ∀ m n, dist (b m) (b n) ≤ (L : ℝ) * dist (a m) (a n) := fun m n ↦
    le_of_forall_pos_le_add fun δ hδ ↦ le_of_tendsto ((hb_lim m).dist (hb_lim n)) <|
      ((ev_lt_sub hεX hφ_mono (by positivity : 0 < δ / 2)).and
        (ev_lt_sub hεY hφ_mono (by positivity : 0 < δ / (6 * ((L : ℝ) + 1))))).mono
        fun k ⟨hkX, hkY⟩ ↦ by
          have htriY := dist_triangle4 (jSeq (φ k) (ySeq m (φ k))) (a m) (a n)
            (jSeq (φ k) (ySeq n (φ k)))
          rw [dist_comm (a n) (jSeq (φ k) (ySeq n (φ k)))] at htriY
          have hy_bd : dist (ySeq m (φ k)) (ySeq n (φ k)) ≤
              dist (a m) (a n) + 3 * (δ / (6 * ((L : ℝ) + 1))) := by
            linarith only [dist_le_image_of_gh (hj (φ k)) (ySeq m (φ k)) (ySeq n (φ k)),
              htriY, hySeq m (φ k), hySeq n (φ k), hkY]
          linarith only [dist_image_le_of_gh (hi (φ k)) (ψSeq (φ k) (ySeq m (φ k)))
            (ψSeq (φ k) (ySeq n (φ k))), (hL (φ k)).dist_le_mul (ySeq m (φ k)) (ySeq n (φ k)),
            mul_le_mul_of_nonneg_left hy_bd L.coe_nonneg,
            mul_div_add_one_le L.coe_nonneg (by norm_num : (0 : ℝ) ≤ 3)
              (by norm_num : (0 : ℝ) < 6) hδ.le, hkX]
  let g_sub : range a → X := fun w ↦ b w.2.choose
  have hg_lip : LipschitzWith L g_sub := LipschitzWith.of_dist_le_mul fun u v ↦ by
    have h := hb_lip u.2.choose v.2.choose; rwa [u.2.choose_spec, v.2.choose_spec] at h
  let ψ : Y → X := ha_dense.extend g_sub
  have hψ_cont : Continuous ψ :=
    (ha_dense.uniformContinuous_extend hg_lip.uniformContinuous).continuous
  have hψ_on : ∀ n, ψ (a n) = b n := fun n ↦
    (ha_dense.extend_of_ind hg_lip.uniformContinuous ⟨a n, ⟨n, rfl⟩⟩).trans <|
      eq_of_dist_eq_zero <| le_antisymm (by
        have h := hb_lip (⟨n, rfl⟩ : a n ∈ range a).choose n
        rwa [(⟨n, rfl⟩ : a n ∈ range a).choose_spec, dist_self, mul_zero] at h) dist_nonneg
  have hψ_lip : LipschitzWith L ψ := LipschitzWith.of_dist_le_mul fun u v ↦ closure_minimal
    (by rintro ⟨_, _⟩ ⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩; simp [Set.mem_ofPred_eq, hψ_on, hb_lip])
    (isClosed_le ((hψ_cont.comp continuous_fst).dist (hψ_cont.comp continuous_snd))
      (continuous_const.mul (continuous_fst.dist continuous_snd)))
    ((ha_dense.prod ha_dense) (u, v))
  have hconv_sub : ∀ {σ : ℕ → ℕ} (_ : StrictMono σ) (qSeq : ∀ m, Yk (φ (σ m))) (y : Y),
      Tendsto (fun m ↦ dist (jSeq (φ (σ m)) (qSeq m)) y) atTop (𝓝 0) →
      Tendsto (fun m ↦ dist (iSeq (φ (σ m)) (ψSeq (φ (σ m)) (qSeq m))) (ψ y)) atTop (𝓝 0) := by
    intro σ hσ qSeq y hq_lim; refine tendsto_dist_zero_iff.mpr fun ε hε ↦ ?_
    let η : ℝ := ε / (16 * ((L : ℝ) + 1))
    obtain ⟨_, ⟨n, rfl⟩, hyn⟩ := Metric.mem_closure_iff.mp (ha_dense y) η (by positivity)
    have hψyn : dist (b n) (ψ y) ≤ ε / 4 := by
      rw [← hψ_on n]; have hl := hψ_lip.dist_le_mul (a n) y; rw [dist_comm (a n) y] at hl
      have h1 := mul_le_mul_of_nonneg_left hyn.le L.coe_nonneg
      have h2 := mul_div_add_one_le L.coe_nonneg (by norm_num : (0 : ℝ) ≤ 1)
        (by norm_num : (0 : ℝ) < 16) hε.le
      rw [one_mul] at h2; dsimp only [η] at h1; linarith only [hl, h1, h2, hε]
    refine ((tendsto_dist_zero_iff.mp hq_lim η (by positivity)).and
      ((hσ.tendsto_atTop.eventually
        (Metric.tendsto_nhds.mp (hb_lim n) (ε / 4) (by positivity))).and
        ((ev_lt_sub2 hεX hφ_mono hσ (by positivity : 0 < ε / 4)).and
          (ev_lt_sub2 hεY hφ_mono hσ (by positivity : 0 < η))))).mono
      fun m ⟨hmq, hmb, hmX, hmY⟩ ↦ ?_
    have htriY := dist_triangle4 (jSeq (φ (σ m)) (qSeq m)) y (a n)
      (jSeq (φ (σ m)) (ySeq n (φ (σ m))))
    rw [dist_comm (a n) (jSeq (φ (σ m)) (ySeq n (φ (σ m))))] at htriY
    have hqy : dist (qSeq m) (ySeq n (φ (σ m))) < 4 * η := by
      linarith only [dist_le_image_of_gh (hj (φ (σ m))) (qSeq m) (ySeq n (φ (σ m))),
        htriY, hmq, hyn, hySeq n (φ (σ m)), hmY]
    have hLstep : dist (ψSeq (φ (σ m)) (qSeq m)) (ψSeq (φ (σ m)) (ySeq n (φ (σ m)))) ≤ ε / 4 := by
      have h1 := mul_le_mul_of_nonneg_left hqy.le L.coe_nonneg; dsimp only [η] at h1
      linarith only [(hL (φ (σ m))).dist_le_mul (qSeq m) (ySeq n (φ (σ m))), h1,
        mul_div_add_one_le L.coe_nonneg (by norm_num : (0 : ℝ) ≤ 4)
          (by norm_num : (0 : ℝ) < 16) hε.le]
    have htriX := dist_triangle4 (iSeq (φ (σ m)) (ψSeq (φ (σ m)) (qSeq m)))
      (iSeq (φ (σ m)) (ψSeq (φ (σ m)) (ySeq n (φ (σ m))))) (b n) (ψ y)
    linarith only [htriX, dist_image_le_of_gh (hi (φ (σ m)))
      (ψSeq (φ (σ m)) (qSeq m)) (ψSeq (φ (σ m)) (ySeq n (φ (σ m)))), hLstep, hmb, hψyn, hmX]
  refine ⟨ψ, hψ_lip, ⟨φ, hφ_mono, hconv_sub strictMono_id⟩, fun hsurj x ↦ ?_⟩
  choose wSeq hwSeq using fun j ↦
    show ∃ w : Yk (φ j), dist (iSeq (φ j) (ψSeq (φ j) w)) x < εX (φ j) by
      obtain ⟨_, ⟨u, rfl⟩, hxu⟩ := mem_epsTube_iff.mp ((hi (φ j)).2.2 ▸ mem_univ x)
      obtain ⟨w, rfl⟩ := hsurj (φ j) u; exact ⟨w, dist_comm x _ ▸ hxu⟩
  obtain ⟨y, -, σ, hσ_mono, hσ_lim⟩ := IsCompact.tendsto_subseq
    (isCompact_univ : IsCompact (univ : Set Y)) fun j ↦ mem_univ (jSeq (φ j) (wSeq j))
  exact ⟨y, tendsto_nhds_unique (Metric.tendsto_nhds.mpr (tendsto_dist_zero_iff.mp
      (hconv_sub hσ_mono (fun m ↦ wSeq (σ m)) y (tendsto_dist_zero_iff.mpr fun ε hε ↦
        Metric.tendsto_nhds.mp hσ_lim ε hε))))
    (Metric.tendsto_nhds.mpr fun ε hε ↦
      (ev_lt_sub2 hεX hφ_mono hσ_mono hε).mono fun m hm ↦ (hwSeq (σ m)).trans hm)⟩

private theorem exists_ghApprox_lt_add (A B : Type*) [PseudoMetricSpace A] [Nonempty A]
    [BoundedSpace A] [PseudoMetricSpace B] [Nonempty B] [BoundedSpace B] (k : ℕ) :
    ∃ (ε : ℝ) (i : A → B), 0 < ε ∧ ε < ghApproxDist A B + 1 / (k + 1 : ℝ) ∧ IsGHApprox ε i := by
  let r := max (Metric.diam (univ : Set A)) (Metric.diam (univ : Set B)) + 1
  have hp := exists_isGHApprox_const_of_diam_lt (X := A) (Y := B) (ε := r)
    (lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one)
    (lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one)
  obtain ⟨ε, ⟨hε0, ⟨i, hi⟩, -⟩, hεlt⟩ := exists_lt_of_csInf_lt
    (⟨r, by positivity, hp.1, hp.2⟩ : {ε : ℝ | 0 < ε ∧ (∃ i : A → B, IsGHApprox ε i) ∧
      (∃ j : B → A, IsGHApprox ε j)}.Nonempty)
    (lt_add_of_pos_right (ghApproxDist A B) (by positivity : (0 : ℝ) < 1 / (k + 1 : ℝ)))
  exact ⟨ε, i, hε0, hεlt, hi⟩

/-- Compact Gromov–Hausdorff limit of `L`-Lipschitz maps with respect to `ghApproxDist`. -/
theorem exists_lipschitzWith_of_tendsto_ghApproxDist {Xk Yk : ℕ → Type*} {X Y : Type*}
    [∀ k, PseudoMetricSpace (Xk k)] [∀ k, Nonempty (Xk k)] [∀ k, BoundedSpace (Xk k)]
    [∀ k, PseudoMetricSpace (Yk k)] [∀ k, Nonempty (Yk k)] [∀ k, BoundedSpace (Yk k)]
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (hX : Tendsto (fun k ↦ ghApproxDist (Xk k) X) atTop (𝓝 0))
    (hY : Tendsto (fun k ↦ ghApproxDist (Yk k) Y) atTop (𝓝 0))
    {L : NNReal} {ψSeq : ∀ k, Yk k → Xk k} (hL : ∀ k, LipschitzWith L (ψSeq k)) :
    ∃ ψ : Y → X, LipschitzWith L ψ ∧
      ((∀ k, Function.Surjective (ψSeq k)) → Function.Surjective ψ) := by
  choose εX iSeq hεX0 hεXlt hi using fun k ↦ exists_ghApprox_lt_add (Xk k) X k
  choose εY jSeq hεY0 hεYlt hj using fun k ↦ exists_ghApprox_lt_add (Yk k) Y k
  obtain ⟨ψ, hψ_lip, -, hψ_surj⟩ := exists_lipschitzWith_of_isGHApprox_seq
    (squeeze_zero (fun k ↦ (hεX0 k).le) (fun k ↦ (hεXlt k).le)
      (by simpa only [add_zero] using hX.add tendsto_one_div_add_atTop_nhds_zero_nat))
    (squeeze_zero (fun k ↦ (hεY0 k).le) (fun k ↦ (hεYlt k).le)
      (by simpa only [add_zero] using hY.add tendsto_one_div_add_atTop_nhds_zero_nat)) hi hj hL
  exact ⟨ψ, hψ_lip, hψ_surj⟩

/-- Compact Gromov–Hausdorff limit of `L`-Lipschitz maps with respect to
`GromovHausdorff.ghDist`. -/
theorem exists_lipschitzWith_of_tendsto_ghDist {Xk : ℕ → Type u} {Yk : ℕ → Type v}
    {X : Type u} {Y : Type v}
    [∀ k, MetricSpace (Xk k)] [∀ k, CompactSpace (Xk k)] [∀ k, Nonempty (Xk k)]
    [∀ k, MetricSpace (Yk k)] [∀ k, CompactSpace (Yk k)] [∀ k, Nonempty (Yk k)]
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (hX : Tendsto (fun k ↦ GromovHausdorff.ghDist (Xk k) X) atTop (𝓝 0))
    (hY : Tendsto (fun k ↦ GromovHausdorff.ghDist (Yk k) Y) atTop (𝓝 0))
    {L : NNReal} {ψSeq : ∀ k, Yk k → Xk k} (hL : ∀ k, LipschitzWith L (ψSeq k)) :
    ∃ ψ : Y → X, LipschitzWith L ψ ∧
      ((∀ k, Function.Surjective (ψSeq k)) → Function.Surjective ψ) :=
  exists_lipschitzWith_of_tendsto_ghApproxDist
    (squeeze_zero (fun _ ↦ ghApproxDist_nonneg _ _) (fun k ↦ ghApproxDist_le_two_mul_ghDist _ _)
      (by simpa only [mul_zero] using hX.const_mul 2))
    (squeeze_zero (fun _ ↦ ghApproxDist_nonneg _ _) (fun k ↦ ghApproxDist_le_two_mul_ghDist _ _)
      (by simpa only [mul_zero] using hY.const_mul 2))
    hL

end Papers.arxiv_2204_06649
