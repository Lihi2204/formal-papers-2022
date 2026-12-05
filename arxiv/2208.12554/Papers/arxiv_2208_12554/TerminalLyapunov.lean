module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario E. Villanueva, Matthias A. Müller,
   Boris Houska, "Configuration-Constrained Tube MPC", arXiv:2208.12554,
   https://arxiv.org/abs/2208.12554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12554.PolytopicTubes
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.EReal.Operations
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Stage Cost, Rotated Cost-to-Travel, and Terminal Lyapunov Function

Formalizes Sections 5.1–5.3 of Villanueva, Müller, and Houska, *Configuration-Constrained Tube
MPC*, `arXiv:2208.12554`, under standard Lean axioms:

- **Section 5.1 (Example 1, `ex::eq::ell`)**: `vertexCenterMatrix`, `avgControl`,
  `quadraticStageCost`, and `strictConvexOn_quadraticStageCost`.
- **Section 5.2 (`eq::costToTravel`, `eq::steady`, Assumption 2 `ass::regular`, `eq::RDEF`)**:
  `feasibleControls`, `feasibleTransitionTriple`, `costToTravel`, `IsRegularSteadyState`,
  `steadyStateCost`, `rotatedCost`, Rockafellar sublevel compactness
  (`isCompact_sublevel_of_isCompact_min_sublevel`, `exists_isMinOn_of_isCompact_sublevel`),
  attainment (`costToTravel_attained`, `rotatedCost_attained`), and
  `rotatedCost_eq_zero_imp_fst_eq`.
- **Section 5.3 (`eq::rho`, `eq::M`, Theorem 3 `thm::Lyapunov`)**: `stateControlDist`,
  `terminalSlope`, `terminalCost`, `terminalCost_convex`, `terminalCost_attained`,
  `terminalCost_eq_zero_iff`, and `terminalCost_isLyapunov`.

## Formalization Notes

Two discrepancies in `arXiv:2208.12554` are repaired here and documented in
`README.md#formalization-notes`: (1) the Lagrange multiplier in Assumption 2 (`ass::regular`)
lives in $\mathbb{R}^m$ rather than $\mathbb{R}^{n_x}$; and (2) the reference control $u_\sigma$
in $\rho$ (`eq::rho`) is feasible at $(\sigma, \beta \sigma)$ rather than $(\sigma, \sigma)$.
-/

public section

namespace Papers.arxiv_2208_12554

open Matrix Set

private lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction with
  | empty => exact (continuous_const (y := (0 : ℝ))).congr fun _ ↦ by simp
  | insert i s hi ih =>
    exact ((hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))).congr fun a ↦ by
        simp [Finset.sum_insert hi]

private lemma continuous_mulVec {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    Continuous (fun x : Fin q → ℝ ↦ M *ᵥ x) :=
  LinearMap.continuous_of_finiteDimensional M.mulVecLin

private lemma continuous_dotProduct_right {m : ℕ} (v : Fin m → ℝ) :
    Continuous (fun w : Fin m → ℝ ↦ v ⬝ᵥ w) := by
  simp only [dotProduct]
  exact continuous_finset_sum' Finset.univ fun i _ ↦
    (continuous_const.mul (continuous_apply i)).congr fun _ ↦ rfl

private lemma ereal_add_coe_cancel (x : EReal) (r : ℝ) :
    x + (r : EReal) + ((-r : ℝ) : EReal) = x := by
  induction x using EReal.rec with
  | bot => simp
  | top => simp
  | coe t => rw [← EReal.coe_add, ← EReal.coe_add]; norm_cast; ring

private lemma ereal_le_sub_of_add_le {x : EReal} {r s : ℝ} (h : x + (r : EReal) ≤ (s : EReal)) :
    x ≤ ((s - r : ℝ) : EReal) := by
  have h1 := add_le_add h (le_refl ((-r : ℝ) : EReal))
  rw [ereal_add_coe_cancel] at h1
  simpa [sub_eq_add_neg, EReal.coe_add] using h1

private lemma ereal_le_coe_of_forall_pos {x : EReal} {r : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → x ≤ ((r + ε : ℝ) : EReal)) : x ≤ (r : EReal) := by
  induction x using EReal.rec with
  | bot => exact bot_le
  | top => exact absurd (h 1 zero_lt_one) (not_le.mpr (EReal.coe_lt_top _))
  | coe t =>
    exact EReal.coe_le_coe_iff.mpr
      (le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.mp (h ε hε))

private lemma ereal_sInf_add_coe (S : Set EReal) (r : ℝ) :
    sInf S + (r : EReal) = sInf ((fun x : EReal ↦ x + (r : EReal)) '' S) := by
  refine le_antisymm (le_sInf fun _ ⟨x, hx, h⟩ ↦ h ▸ add_le_add (sInf_le hx) le_rfl) ?_
  have hle : sInf ((fun x : EReal ↦ x + (r : EReal)) '' S) + ((-r : ℝ) : EReal) ≤ sInf S := by
    refine le_sInf fun x hx ↦ ?_
    have h1 : sInf ((fun z : EReal ↦ z + (r : EReal)) '' S) ≤ x + (r : EReal) :=
      sInf_le ⟨x, hx, rfl⟩
    exact (add_le_add h1 le_rfl).trans_eq (ereal_add_coe_cancel x r)
  have hback := ereal_add_coe_cancel (sInf ((fun x : EReal ↦ x + (r : EReal)) '' S)) (-r)
  rw [neg_neg] at hback; rw [← hback]; exact add_le_add hle le_rfl

section SublevelCompactness

/-- Rockafellar's sublevel compactness lemma: if $S$ is closed and convex in a finite-dimensional
real normed space, $f : E \to \mathbb{R}$ is continuous and convex on $S$, and
$\{z \in S \mid f(z) \le f(z_0)\}$ is bounded for some $z_0 \in S$, then every sublevel
$\{z \in S \mid f(z) \le c\}$ is compact. -/
theorem isCompact_sublevel_of_isCompact_min_sublevel
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {f : E → ℝ} (hf_cont : ContinuousOn f S) (hf_conv : ConvexOn ℝ S f)
    {z₀ : E} (hz₀ : z₀ ∈ S) (hbdd₀ : Bornology.IsBounded {z ∈ S | f z ≤ f z₀}) (c : ℝ) :
    IsCompact {z ∈ S | f z ≤ c} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (hf_cont.preimage_isClosed_of_isClosed hS_closed isClosed_Iic) ?_
  by_contra hnot
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall z₀).mp hbdd₀
  let R : ℝ := max R₀ 0 + 1
  have hR_pos : 0 < R := by linarith [le_max_right R₀ 0]
  have hR_gt : R₀ < R := by linarith [le_max_left R₀ 0]
  have hsphere_gt : ∀ w ∈ S, ‖w - z₀‖ = R → f z₀ < f w := fun w hwS hwn ↦ by
    by_contra hle; push Not at hle
    have hball : dist w z₀ ≤ R₀ := hR₀ ⟨hwS, hle⟩
    rw [dist_eq_norm, hwn] at hball; linarith
  rw [Metric.isBounded_iff_subset_closedBall z₀] at hnot; push Not at hnot
  have hex : ∀ k : ℕ, ∃ z ∈ S, f z ≤ c ∧ R * ((k : ℝ) + 1) < ‖z - z₀‖ := fun k ↦ by
    obtain ⟨z, ⟨hzS, hzf⟩, hdist⟩ := Set.not_subset.mp (hnot (R * ((k : ℝ) + 1)))
    exact ⟨z, hzS, hzf, by simpa [Metric.mem_closedBall, dist_eq_norm] using hdist⟩
  choose z hzS hzf hznorm using hex
  let t : ℕ → ℝ := fun k ↦ R / ‖z k - z₀‖
  have ht_pos : ∀ k, 0 < t k := fun k ↦ div_pos hR_pos (lt_trans (by positivity) (hznorm k))
  have ht_lt_inv : ∀ k, t k < 1 / ((k : ℝ) + 1) := fun k ↦ by
    have hk : 0 < (k : ℝ) + 1 := by positivity
    have hzk : 0 < ‖z k - z₀‖ := lt_trans (by positivity) (hznorm k)
    dsimp only [t]; rw [div_lt_div_iff₀ hzk hk, one_mul]; exact hznorm k
  have ht_le_one : ∀ k, t k ≤ 1 := fun k ↦ le_trans (ht_lt_inv k).le
    (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity))
  let w : ℕ → E := fun k ↦ (1 - t k) • z₀ + t k • z k
  have hwS : ∀ k, w k ∈ S := fun k ↦
    hS_conv hz₀ (hzS k) (sub_nonneg.mpr (ht_le_one k)) (ht_pos k).le (sub_add_cancel 1 (t k))
  have hw_sphere : ∀ k, w k ∈ Metric.sphere z₀ R := fun k ↦ by
    have hzk : 0 < ‖z k - z₀‖ := lt_trans (by positivity) (hznorm k)
    have hsub : w k - z₀ = t k • (z k - z₀) := by
      dsimp only [w]; rw [sub_smul, one_smul, smul_sub]; abel
    rw [Metric.mem_sphere, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (ht_pos k).le]
    exact div_mul_cancel₀ R hzk.ne'
  obtain ⟨wStar, hwStar_mem, φ, hφ_mono, hφ_lim⟩ :=
    tendsto_subseq_of_bounded (isCompact_sphere z₀ R).isBounded hw_sphere
  rw [(isCompact_sphere z₀ R).isClosed.closure_eq, Metric.mem_sphere, dist_eq_norm] at hwStar_mem
  have hwStar_S : wStar ∈ S :=
    hS_closed.mem_of_tendsto hφ_lim (Filter.Eventually.of_forall fun k ↦ hwS (φ k))
  have ht_lim : Filter.Tendsto (fun k ↦ t (φ k)) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun k ↦ (ht_pos (φ k)).le) (fun k ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hφk : (k : ℝ) + 1 ≤ (φ k : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (hφ_mono.id_le k) 1
    exact le_trans (ht_lt_inv (φ k)).le (one_div_le_one_div_of_le (by positivity) hφk)
  have hfw_lim : Filter.Tendsto (fun k ↦ f (w (φ k))) Filter.atTop (nhds (f wStar)) :=
    (hf_cont.continuousWithinAt hwStar_S).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
        (Filter.Eventually.of_forall fun k ↦ hwS (φ k)))
  have hrhs_lim :
      Filter.Tendsto (fun k ↦ (1 - t (φ k)) * f z₀ + t (φ k) * c) Filter.atTop (nhds (f z₀)) := by
    have h1 : Filter.Tendsto (fun k ↦ (1 : ℝ) - t (φ k)) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub ht_lim
    simpa using (h1.mul_const (f z₀)).add (ht_lim.mul_const c)
  have hle_lim : f wStar ≤ f z₀ := le_of_tendsto_of_tendsto' hfw_lim hrhs_lim fun k ↦ by
    have hck := hf_conv.2 hz₀ (hzS (φ k)) (sub_nonneg.mpr (ht_le_one (φ k)))
      (ht_pos (φ k)).le (sub_add_cancel 1 (t (φ k)))
    have hfc := mul_le_mul_of_nonneg_left (hzf (φ k)) (ht_pos (φ k)).le
    simpa only [w, smul_eq_mul] using le_trans hck (add_le_add le_rfl hfc)
  linarith [hsphere_gt wStar hwStar_S hwStar_mem]

/-- If $f$ is continuous on $S$ and $\{z \in S \mid f(z) \le f(z_1)\}$ is compact for some
$z_1 \in S$, then $f$ attains its minimum on $S$. -/
theorem exists_isMinOn_of_isCompact_sublevel
    {E : Type*} [TopologicalSpace E] {S : Set E} {f : E → ℝ}
    (hf_cont : ContinuousOn f S) {z₁ : E} (hz₁ : z₁ ∈ S)
    (hcomp : IsCompact {z ∈ S | f z ≤ f z₁}) :
    ∃ zStar ∈ S, IsMinOn f S zStar := by
  obtain ⟨zStar, hzStarK, hzStar_min⟩ :=
    hcomp.exists_isMinOn ⟨z₁, hz₁, le_rfl⟩ (hf_cont.mono fun _ hz ↦ hz.1)
  refine ⟨zStar, hzStarK.1, fun z hzS ↦ ?_⟩
  by_cases hle : f z ≤ f z₁
  · exact hzStar_min ⟨hzS, hle⟩
  · exact le_trans hzStarK.2 (le_of_not_ge hle)

end SublevelCompactness

section QuadraticStageCost

variable {m nx nu : ℕ}

/-- The vertex-averaging matrix $\overline V = \frac{1}{\overline m} \sum_{I \in \mathcal{V}} V_I$.
-/
noncomputable def vertexCenterMatrix (Y : Matrix (Fin m) (Fin nx) ℝ) (σ : Fin m → ℝ) :
    Matrix (Fin nx) (Fin m) ℝ :=
  let _ : Fintype {I // I ∈ vertexIndexSet Y σ} := Fintype.ofFinite _
  ((Fintype.card {I // I ∈ vertexIndexSet Y σ} : ℝ)⁻¹) •
    ∑ I : {I // I ∈ vertexIndexSet Y σ}, vertexMatrix Y I.1

theorem vertexCenterMatrix_def (Y : Matrix (Fin m) (Fin nx) ℝ) (σ : Fin m → ℝ) :
    vertexCenterMatrix Y σ =
      let _ : Fintype {I // I ∈ vertexIndexSet Y σ} := Fintype.ofFinite _
      ((Fintype.card {I // I ∈ vertexIndexSet Y σ} : ℝ)⁻¹) •
        ∑ I : {I // I ∈ vertexIndexSet Y σ}, vertexMatrix Y I.1 := by rfl

theorem vertexCenterMatrix_eq (Y : Matrix (Fin m) (Fin nx) ℝ) (σ : Fin m → ℝ)
    [Fintype {I // I ∈ vertexIndexSet Y σ}] :
    vertexCenterMatrix Y σ =
      ((Fintype.card {I // I ∈ vertexIndexSet Y σ} : ℝ)⁻¹) •
        ∑ I : {I // I ∈ vertexIndexSet Y σ}, vertexMatrix Y I.1 := by
  rw [vertexCenterMatrix_def]
  have h := Subsingleton.elim (Fintype.ofFinite {I // I ∈ vertexIndexSet Y σ}) ‹_›; subst h; rfl

/-- The average vertex control $\overline U u = \frac{1}{\overline m} \sum_{I \in \mathcal{V}} u_I$.
-/
noncomputable def avgControl (Y : Matrix (Fin m) (Fin nx) ℝ) (σ : Fin m → ℝ)
    (u : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) : Fin nu → ℝ :=
  let _ : Fintype {I // I ∈ vertexIndexSet Y σ} := Fintype.ofFinite _
  ((Fintype.card {I // I ∈ vertexIndexSet Y σ} : ℝ)⁻¹) •
    ∑ I : {I // I ∈ vertexIndexSet Y σ}, u I

theorem avgControl_def (Y : Matrix (Fin m) (Fin nx) ℝ) (σ : Fin m → ℝ)
    (u : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) :
    avgControl Y σ u =
      let _ : Fintype {I // I ∈ vertexIndexSet Y σ} := Fintype.ofFinite _
      ((Fintype.card {I // I ∈ vertexIndexSet Y σ} : ℝ)⁻¹) •
        ∑ I : {I // I ∈ vertexIndexSet Y σ}, u I := by rfl

theorem avgControl_eq (Y : Matrix (Fin m) (Fin nx) ℝ) (σ : Fin m → ℝ)
    [Fintype {I // I ∈ vertexIndexSet Y σ}] (u : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) :
    avgControl Y σ u =
      ((Fintype.card {I // I ∈ vertexIndexSet Y σ} : ℝ)⁻¹) •
        ∑ I : {I // I ∈ vertexIndexSet Y σ}, u I := by
  rw [avgControl_def]
  have h := Subsingleton.elim (Fintype.ofFinite {I // I ∈ vertexIndexSet Y σ}) ‹_›; subst h; rfl

/-- The quadratic stage cost trading off average vertex and control tracking against vertex spread
around the mean. -/
noncomputable def quadraticStageCost
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (S : Matrix (Fin nx) (Fin nx) ℝ) (T : Matrix (Fin nu) (Fin nu) ℝ)
    (Y : Matrix (Fin m) (Fin nx) ℝ) (σ : Fin m → ℝ)
    (p : (Fin m → ℝ) × ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ)) : ℝ :=
  let _ : Fintype {I // I ∈ vertexIndexSet Y σ} := Fintype.ofFinite _
  let yBar := vertexCenterMatrix Y σ *ᵥ p.1
  let uBar := avgControl Y σ p.2
  yBar ⬝ᵥ (Q *ᵥ yBar) + uBar ⬝ᵥ (R *ᵥ uBar) +
    ∑ I : {I // I ∈ vertexIndexSet Y σ},
      ((vertexMatrix Y I.1 *ᵥ p.1 - yBar) ⬝ᵥ (S *ᵥ (vertexMatrix Y I.1 *ᵥ p.1 - yBar)) +
        (p.2 I - uBar) ⬝ᵥ (T *ᵥ (p.2 I - uBar)))

theorem quadraticStageCost_def
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (S : Matrix (Fin nx) (Fin nx) ℝ) (T : Matrix (Fin nu) (Fin nu) ℝ)
    (Y : Matrix (Fin m) (Fin nx) ℝ) (σ : Fin m → ℝ)
    (p : (Fin m → ℝ) × ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ)) :
    quadraticStageCost Q R S T Y σ p =
      let _ : Fintype {I // I ∈ vertexIndexSet Y σ} := Fintype.ofFinite _
      let yBar := vertexCenterMatrix Y σ *ᵥ p.1
      let uBar := avgControl Y σ p.2
      yBar ⬝ᵥ (Q *ᵥ yBar) + uBar ⬝ᵥ (R *ᵥ uBar) +
        ∑ I : {I // I ∈ vertexIndexSet Y σ},
          ((vertexMatrix Y I.1 *ᵥ p.1 - yBar) ⬝ᵥ (S *ᵥ (vertexMatrix Y I.1 *ᵥ p.1 - yBar)) +
            (p.2 I - uBar) ⬝ᵥ (T *ᵥ (p.2 I - uBar))) := by rfl

theorem quadraticStageCost_eq
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (S : Matrix (Fin nx) (Fin nx) ℝ) (T : Matrix (Fin nu) (Fin nu) ℝ)
    (Y : Matrix (Fin m) (Fin nx) ℝ) (σ : Fin m → ℝ) [Fintype {I // I ∈ vertexIndexSet Y σ}]
    (p : (Fin m → ℝ) × ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ)) :
    quadraticStageCost Q R S T Y σ p =
      let yBar := vertexCenterMatrix Y σ *ᵥ p.1
      let uBar := avgControl Y σ p.2
      yBar ⬝ᵥ (Q *ᵥ yBar) + uBar ⬝ᵥ (R *ᵥ uBar) +
        ∑ I : {I // I ∈ vertexIndexSet Y σ},
          ((vertexMatrix Y I.1 *ᵥ p.1 - yBar) ⬝ᵥ (S *ᵥ (vertexMatrix Y I.1 *ᵥ p.1 - yBar)) +
            (p.2 I - uBar) ⬝ᵥ (T *ᵥ (p.2 I - uBar))) := by
  rw [quadraticStageCost_def]
  have h := Subsingleton.elim (Fintype.ofFinite {I // I ∈ vertexIndexSet Y σ}) ‹_›; subst h; rfl

private lemma quadForm_linear_defect {α : Type*} {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (f : α → Fin d → ℝ) (p₁ p₂ pcomb pdiff : α) {a b : ℝ} (hab : a + b = 1)
    (hcomb : f pcomb = a • f p₁ + b • f p₂) (hdiff : f pdiff = f p₁ - f p₂) :
    a * (f p₁ ⬝ᵥ (M *ᵥ f p₁)) + b * (f p₂ ⬝ᵥ (M *ᵥ f p₂)) - f pcomb ⬝ᵥ (M *ᵥ f pcomb) =
      a * b * (f pdiff ⬝ᵥ (M *ᵥ f pdiff)) := by
  rw [hcomb, hdiff]
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_add,
    dotProduct_sub, add_dotProduct, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  have hb : b = 1 - a := by linarith
  rw [hb]; ring

private lemma quadForm_nonneg_of_posDef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ v : Fin d → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (M *ᵥ v)) (v : Fin d → ℝ) :
    0 ≤ v ⬝ᵥ (M *ᵥ v) := by
  by_cases hv : v = 0
  · subst hv; simp
  · exact (hM v hv).le

/-- When $P(Y, \sigma)$ is entirely simple and every facet belongs to some vertex in $\mathcal{V}$,
the stacked vertex map $y \mapsto (V_I y)_{I \in \mathcal{V}}$ is injective. -/
theorem eq_zero_of_forall_vertexMatrix_mulVec_eq_zero
    {Y : Matrix (Fin m) (Fin nx) ℝ} {σ : Fin m → ℝ}
    (hsimple : IsEntirelySimple Y σ) (hcover : ∀ k : Fin m, ∃ I ∈ vertexIndexSet Y σ, k ∈ I)
    {y : Fin m → ℝ} (hy : ∀ I ∈ vertexIndexSet Y σ, vertexMatrix Y I *ᵥ y = 0) : y = 0 := by
  ext k; obtain ⟨I, hI, hkI⟩ := hcover k
  have hcard : I.card = nx := (mem_vertexIndexSet_iff.mp hI).1
  have hrank : (submatrixRows Y I).rank = nx := by
    rw [isEntirelySimple_iff.mp hsimple I (mem_vertexIndexSet_iff.mp hI).2, hcard]
  have hact := mulVec_vertexMatrix_apply_of_mem hcard hrank y hkI
  rw [hy I hI, Matrix.mulVec_zero] at hact; exact hact.symm

/-- The quadratic stage cost is strictly convex on all of
$\mathbb{R}^m \times (\mathbb{R}^{n_u})^{\mathcal{V}}$ whenever $Q, R, S, T$ are positive definite,
$P(Y, \sigma)$ is entirely simple, and every facet belongs to at least one vertex in $\mathcal{V}$.
-/
theorem strictConvexOn_quadraticStageCost
    {Q : Matrix (Fin nx) (Fin nx) ℝ} {R : Matrix (Fin nu) (Fin nu) ℝ}
    {S : Matrix (Fin nx) (Fin nx) ℝ} {T : Matrix (Fin nu) (Fin nu) ℝ}
    {Y : Matrix (Fin m) (Fin nx) ℝ} {σ : Fin m → ℝ}
    (hsimple : IsEntirelySimple Y σ) (hcover : ∀ k : Fin m, ∃ I ∈ vertexIndexSet Y σ, k ∈ I)
    (hQ : ∀ v : Fin nx → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (Q *ᵥ v))
    (hR : ∀ v : Fin nu → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (R *ᵥ v))
    (hS : ∀ v : Fin nx → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (S *ᵥ v))
    (hT : ∀ v : Fin nu → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (T *ᵥ v)) :
    StrictConvexOn ℝ Set.univ (quadraticStageCost Q R S T Y σ) := by
  have _ : Fintype {I // I ∈ vertexIndexSet Y σ} := Fintype.ofFinite _
  have havg_add (u₁ u₂ : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) :
      avgControl Y σ (u₁ + u₂) = avgControl Y σ u₁ + avgControl Y σ u₂ := by
    simp only [avgControl_eq, Pi.add_apply, Finset.sum_add_distrib, smul_add]
  have havg_sub (u₁ u₂ : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) :
      avgControl Y σ (u₁ - u₂) = avgControl Y σ u₁ - avgControl Y σ u₂ :=
    eq_sub_of_add_eq (by rw [← havg_add, sub_add_cancel])
  have havg_smul (c : ℝ) (u : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) :
      avgControl Y σ (c • u) = c • avgControl Y σ u := by
    rw [avgControl_eq, avgControl_eq]; simp only [Pi.smul_apply]
    rw [← Finset.smul_sum, smul_comm]
  refine ⟨convex_univ, fun p₁ _ p₂ _ hne a b ha hb hab ↦ ?_⟩
  let P := (Fin m → ℝ) × ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ)
  let fy : P → Fin nx → ℝ := fun p ↦ vertexCenterMatrix Y σ *ᵥ p.1
  let fu : P → Fin nu → ℝ := fun p ↦ avgControl Y σ p.2
  let fV : {I // I ∈ vertexIndexSet Y σ} → P → Fin nx → ℝ :=
    fun I p ↦ vertexMatrix Y I.1 *ᵥ p.1 - fy p
  let fU : {I // I ∈ vertexIndexSet Y σ} → P → Fin nu → ℝ := fun I p ↦ p.2 I - fu p
  have hQdef := quadForm_linear_defect Q fy p₁ p₂ (a • p₁ + b • p₂) (p₁ - p₂) hab
    (by simp [fy, Matrix.mulVec_add, Matrix.mulVec_smul]) (by simp [fy, Matrix.mulVec_sub])
  have hRdef := quadForm_linear_defect R fu p₁ p₂ (a • p₁ + b • p₂) (p₁ - p₂) hab
    (by simp [fu, havg_add, havg_smul]) (by simp [fu, havg_sub])
  have hsum_def :
      a * ∑ I, (fV I p₁ ⬝ᵥ S *ᵥ fV I p₁ + fU I p₁ ⬝ᵥ T *ᵥ fU I p₁) +
        b * ∑ I, (fV I p₂ ⬝ᵥ S *ᵥ fV I p₂ + fU I p₂ ⬝ᵥ T *ᵥ fU I p₂) -
        ∑ I, (fV I (a • p₁ + b • p₂) ⬝ᵥ S *ᵥ fV I (a • p₁ + b • p₂) +
          fU I (a • p₁ + b • p₂) ⬝ᵥ T *ᵥ fU I (a • p₁ + b • p₂)) =
      a * b * ∑ I, (fV I (p₁ - p₂) ⬝ᵥ S *ᵥ fV I (p₁ - p₂) +
        fU I (p₁ - p₂) ⬝ᵥ T *ᵥ fU I (p₁ - p₂)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    have hSdef := quadForm_linear_defect S (fV I) p₁ p₂ (a • p₁ + b • p₂) (p₁ - p₂) hab
      (by simp only [fV, fy, Prod.fst_add, Prod.smul_fst, Matrix.mulVec_add, Matrix.mulVec_smul,
            smul_sub]; abel)
      (by simp only [fV, fy, Prod.fst_sub, Matrix.mulVec_sub]; abel)
    have hTdef := quadForm_linear_defect T (fU I) p₁ p₂ (a • p₁ + b • p₂) (p₁ - p₂) hab
      (by simp only [fU, fu, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, havg_add,
            havg_smul, smul_sub]; abel)
      (by simp only [fU, fu, Prod.snd_sub, Pi.sub_apply, havg_sub]; abel)
    linarith
  have hdefect : a * quadraticStageCost Q R S T Y σ p₁ + b * quadraticStageCost Q R S T Y σ p₂ -
      quadraticStageCost Q R S T Y σ (a • p₁ + b • p₂) =
      a * b * quadraticStageCost Q R S T Y σ (p₁ - p₂) := by
    simp only [quadraticStageCost_eq]
    change a * (fy p₁ ⬝ᵥ Q *ᵥ fy p₁ + fu p₁ ⬝ᵥ R *ᵥ fu p₁ + _) +
        b * (fy p₂ ⬝ᵥ Q *ᵥ fy p₂ + fu p₂ ⬝ᵥ R *ᵥ fu p₂ + _) -
        (fy (a • p₁ + b • p₂) ⬝ᵥ Q *ᵥ fy (a • p₁ + b • p₂) +
          fu (a • p₁ + b • p₂) ⬝ᵥ R *ᵥ fu (a • p₁ + b • p₂) + _) =
      a * b * (fy (p₁ - p₂) ⬝ᵥ Q *ᵥ fy (p₁ - p₂) + fu (p₁ - p₂) ⬝ᵥ R *ᵥ fu (p₁ - p₂) + _)
    linarith [hQdef, hRdef, hsum_def]
  have hpos : 0 < quadraticStageCost Q R S T Y σ (p₁ - p₂) := by
    let d := p₁ - p₂
    have hnn_term : ∀ I, 0 ≤ fV I d ⬝ᵥ S *ᵥ fV I d + fU I d ⬝ᵥ T *ᵥ fU I d := fun I ↦
      add_nonneg (quadForm_nonneg_of_posDef hS _) (quadForm_nonneg_of_posDef hT _)
    have hnn_sum := Finset.sum_nonneg fun I (_ : I ∈ Finset.univ) ↦ hnn_term I
    have hnn_Q := quadForm_nonneg_of_posDef hQ (fy d)
    have hnn_R := quadForm_nonneg_of_posDef hR (fu d)
    have hge : 0 ≤ quadraticStageCost Q R S T Y σ d := by
      rw [quadraticStageCost_eq]; change 0 ≤ fy d ⬝ᵥ Q *ᵥ fy d + fu d ⬝ᵥ R *ᵥ fu d + _; linarith
    rcases hge.eq_or_lt with hzero | hlt
    · exfalso; replace hzero := hzero.symm; rw [quadraticStageCost_eq] at hzero
      change fy d ⬝ᵥ Q *ᵥ fy d + fu d ⬝ᵥ R *ᵥ fu d +
        ∑ I, (fV I d ⬝ᵥ S *ᵥ fV I d + fU I d ⬝ᵥ T *ᵥ fU I d) = 0 at hzero
      have hfy0 : fy d = 0 := by by_contra h0; linarith [hQ _ h0]
      have hfu0 : fu d = 0 := by by_contra h0; linarith [hR _ h0]
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun I _ ↦ hnn_term I).mp (by linarith)
      have hd1 : d.1 = 0 := eq_zero_of_forall_vertexMatrix_mulVec_eq_zero hsimple hcover
        fun I hI ↦ by
          have hI0 := hterm0 ⟨I, hI⟩ (Finset.mem_univ _)
          have hfV0 : fV ⟨I, hI⟩ d = 0 := by
            by_contra h0; linarith [hS _ h0, quadForm_nonneg_of_posDef hT (fU ⟨I, hI⟩ d)]
          simpa [fV, hfy0] using hfV0
      have hd2 : d.2 = 0 := funext fun I ↦ by
        have hI0 := hterm0 I (Finset.mem_univ _)
        have hfU0 : fU I d = 0 := by
          by_contra h0; linarith [hT _ h0, quadForm_nonneg_of_posDef hS (fV I d)]
        simpa [fU, hfu0] using hfU0
      exact sub_ne_zero.mpr hne (Prod.ext hd1 hd2)
    · exact hlt
  have hab_pos := mul_pos (mul_pos ha hb) hpos
  simp only [smul_eq_mul]; linarith

end QuadraticStageCost

section CostToTravel

variable {m nx nu nw l : ℕ}

section Defs

variable (Y : Matrix (Fin m) (Fin nx) ℝ) (σ : Fin m → ℝ)
  (Abar : Fin l → Matrix (Fin nx) (Fin nx) ℝ) (Bbar : Fin l → Matrix (Fin nx) (Fin nu) ℝ)
  (C : Matrix (Fin nx) (Fin nw) ℝ)
  (X : Set (Fin nx → ℝ)) (U : Set (Fin nu → ℝ)) (W : Set (Fin nw → ℝ))

/-- Feasible vertex controls $u = (u_I)_{I \in \mathcal{V}}$ for a tube transition from $y$ to
$y^+$. -/
def feasibleControls (y yPlus : Fin m → ℝ) :
    Set ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) :=
  {u | y ∈ configDomain Y (vertexIndexSet Y σ) ∧ yPlus ∈ configDomain Y (vertexIndexSet Y σ) ∧
    (∀ I : {I // I ∈ vertexIndexSet Y σ}, vertexMatrix Y I.1 *ᵥ y ∈ X) ∧
    (∀ I : {I // I ∈ vertexIndexSet Y σ}, vertexMatrix Y I.1 *ᵥ yPlus ∈ X) ∧
    (∀ I, u I ∈ U) ∧ ∀ I, ∀ j : Fin l,
      Y *ᵥ (Abar j *ᵥ (vertexMatrix Y I.1 *ᵥ y)) +
        Y *ᵥ (Bbar j *ᵥ u I) + disturbanceBound Y C W ≤ yPlus}

theorem feasibleControls_def (y yPlus : Fin m → ℝ) :
    feasibleControls Y σ Abar Bbar C X U W y yPlus =
      {u | y ∈ configDomain Y (vertexIndexSet Y σ) ∧ yPlus ∈ configDomain Y (vertexIndexSet Y σ) ∧
        (∀ I : {I // I ∈ vertexIndexSet Y σ}, vertexMatrix Y I.1 *ᵥ y ∈ X) ∧
        (∀ I : {I // I ∈ vertexIndexSet Y σ}, vertexMatrix Y I.1 *ᵥ yPlus ∈ X) ∧
        (∀ I, u I ∈ U) ∧ ∀ I, ∀ j : Fin l,
          Y *ᵥ (Abar j *ᵥ (vertexMatrix Y I.1 *ᵥ y)) +
            Y *ᵥ (Bbar j *ᵥ u I) + disturbanceBound Y C W ≤ yPlus} := by rfl

/-- Joint feasible transition triples $(y, y^+, u)$ satisfying all tube transition constraints. -/
def feasibleTransitionTriple :
    Set ((Fin m → ℝ) × (Fin m → ℝ) × ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ)) :=
  {t | t.2.2 ∈ feasibleControls Y σ Abar Bbar C X U W t.1 t.2.1}

theorem feasibleTransitionTriple_def :
    feasibleTransitionTriple Y σ Abar Bbar C X U W =
      {t | t.2.2 ∈ feasibleControls Y σ Abar Bbar C X U W t.1 t.2.1} := by rfl

/-- One-step cost-to-travel function $V(y, y^+) \in \overline{\mathbb{R}}$, equal to $\infty$
(`⊤`) whenever the transition is infeasible. -/
noncomputable def costToTravel
    (ℓ : (Fin m → ℝ) × ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) → ℝ)
    (y yPlus : Fin m → ℝ) : EReal :=
  sInf ((fun u ↦ (ℓ (y, u) : EReal)) '' feasibleControls Y σ Abar Bbar C X U W y yPlus)

theorem costToTravel_def
    (ℓ : (Fin m → ℝ) × ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) → ℝ) (y yPlus : Fin m → ℝ) :
    costToTravel Y σ Abar Bbar C X U W ℓ y yPlus =
      sInf ((fun u ↦ (ℓ (y, u) : EReal)) ''
        feasibleControls Y σ Abar Bbar C X U W y yPlus) := by rfl

end Defs

variable {Y : Matrix (Fin m) (Fin nx) ℝ} {σ : Fin m → ℝ}
  {Abar : Fin l → Matrix (Fin nx) (Fin nx) ℝ} {Bbar : Fin l → Matrix (Fin nx) (Fin nu) ℝ}
  {C : Matrix (Fin nx) (Fin nw) ℝ}
  {X : Set (Fin nx → ℝ)} {U : Set (Fin nu → ℝ)} {W : Set (Fin nw → ℝ)}

@[simp]
theorem mem_feasibleControls_iff {y yPlus : Fin m → ℝ}
    {u : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ} :
    u ∈ feasibleControls Y σ Abar Bbar C X U W y yPlus ↔
      y ∈ configDomain Y (vertexIndexSet Y σ) ∧ yPlus ∈ configDomain Y (vertexIndexSet Y σ) ∧
      (∀ I : {I // I ∈ vertexIndexSet Y σ}, vertexMatrix Y I.1 *ᵥ y ∈ X) ∧
      (∀ I : {I // I ∈ vertexIndexSet Y σ}, vertexMatrix Y I.1 *ᵥ yPlus ∈ X) ∧
      (∀ I, u I ∈ U) ∧ ∀ I, ∀ j : Fin l,
        Y *ᵥ (Abar j *ᵥ (vertexMatrix Y I.1 *ᵥ y)) +
          Y *ᵥ (Bbar j *ᵥ u I) + disturbanceBound Y C W ≤ yPlus := by rfl

@[simp]
theorem mem_feasibleTransitionTriple_iff
    {t : (Fin m → ℝ) × (Fin m → ℝ) × ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ)} :
    t ∈ feasibleTransitionTriple Y σ Abar Bbar C X U W ↔
      t.2.2 ∈ feasibleControls Y σ Abar Bbar C X U W t.1 t.2.1 := by rfl

private lemma mem_triple {y yPlus : Fin m → ℝ} {u : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ}
    (hu : u ∈ feasibleControls Y σ Abar Bbar C X U W y yPlus) :
    (y, yPlus, u) ∈ feasibleTransitionTriple Y σ Abar Bbar C X U W :=
  mem_feasibleTransitionTriple_iff.mpr hu

theorem mem_feasibleTubeTransitionSet_of_mem_feasibleControls {y yPlus : Fin m → ℝ}
    {u : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ}
    (hu : u ∈ feasibleControls Y σ Abar Bbar C X U W y yPlus) :
    (y, yPlus) ∈ feasibleTubeTransitionSet Y σ Abar Bbar C U W :=
  mem_feasibleTubeTransitionSet_iff.mpr ⟨hu.1, hu.2.1, u, hu.2.2.2.2.1, hu.2.2.2.2.2⟩

theorem feasibleControls_mono_right {y y₁ y₂ : Fin m → ℝ}
    {u : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ}
    (hu : u ∈ feasibleControls Y σ Abar Bbar C X U W y y₁) (hle : y₁ ≤ y₂)
    (hy₂ : y₂ ∈ configDomain Y (vertexIndexSet Y σ))
    (hy₂X : ∀ I : {I // I ∈ vertexIndexSet Y σ}, vertexMatrix Y I.1 *ᵥ y₂ ∈ X) :
    u ∈ feasibleControls Y σ Abar Bbar C X U W y y₂ :=
  ⟨hu.1, hy₂, hu.2.2.1, hy₂X, hu.2.2.2.2.1, fun I j ↦ le_trans (hu.2.2.2.2.2 I j) hle⟩

theorem isClosed_feasibleTransitionTriple (hXcl : IsClosed X) (hUcl : IsClosed U) :
    IsClosed (feasibleTransitionTriple Y σ Abar Bbar C X U W) := by
  let T := (Fin m → ℝ) × (Fin m → ℝ) × ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ)
  have heq : feasibleTransitionTriple Y σ Abar Bbar C X U W =
      {t : T | t.1 ∈ configDomain Y (vertexIndexSet Y σ)} ∩
      {t : T | t.2.1 ∈ configDomain Y (vertexIndexSet Y σ)} ∩
      (⋂ I : {I // I ∈ vertexIndexSet Y σ}, {t : T | vertexMatrix Y I.1 *ᵥ t.1 ∈ X}) ∩
      (⋂ I : {I // I ∈ vertexIndexSet Y σ}, {t : T | vertexMatrix Y I.1 *ᵥ t.2.1 ∈ X}) ∩
      (⋂ I : {I // I ∈ vertexIndexSet Y σ}, {t : T | t.2.2 I ∈ U}) ∩
      (⋂ I : {I // I ∈ vertexIndexSet Y σ}, ⋂ j : Fin l, ⋂ k : Fin m,
        {t : T | (Y *ᵥ (Abar j *ᵥ (vertexMatrix Y I.1 *ᵥ t.1))) k +
          (Y *ᵥ (Bbar j *ᵥ t.2.2 I)) k + disturbanceBound Y C W k ≤ t.2.1 k}) := by
    ext t
    simp only [mem_feasibleTransitionTriple_iff, mem_feasibleControls_iff, Set.mem_inter_iff,
      Set.mem_iInter, Pi.le_def, Pi.add_apply]
    exact ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩,
      fun ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩
  rw [heq]
  have hd := isClosed_configDomain Y (vertexIndexSet Y σ)
  have h1 : IsClosed {t : T | t.1 ∈ configDomain Y (vertexIndexSet Y σ)} :=
    hd.preimage continuous_fst
  have h2 : IsClosed {t : T | t.2.1 ∈ configDomain Y (vertexIndexSet Y σ)} :=
    hd.preimage (continuous_fst.comp continuous_snd)
  have h3 : IsClosed (⋂ I : {I // I ∈ vertexIndexSet Y σ},
      {t : T | vertexMatrix Y I.1 *ᵥ t.1 ∈ X}) :=
    isClosed_iInter fun I ↦ hXcl.preimage ((continuous_mulVec (vertexMatrix Y I.1)).comp
      continuous_fst)
  have h4 : IsClosed (⋂ I : {I // I ∈ vertexIndexSet Y σ},
      {t : T | vertexMatrix Y I.1 *ᵥ t.2.1 ∈ X}) :=
    isClosed_iInter fun I ↦ hXcl.preimage ((continuous_mulVec (vertexMatrix Y I.1)).comp
      (continuous_fst.comp continuous_snd))
  have h5 : IsClosed (⋂ I : {I // I ∈ vertexIndexSet Y σ}, {t : T | t.2.2 I ∈ U}) :=
    isClosed_iInter fun I ↦ hUcl.preimage ((continuous_apply I).comp
      (continuous_snd.comp continuous_snd))
  have h6 : IsClosed (⋂ I : {I // I ∈ vertexIndexSet Y σ}, ⋂ j : Fin l, ⋂ k : Fin m,
      {t : T | (Y *ᵥ (Abar j *ᵥ (vertexMatrix Y I.1 *ᵥ t.1))) k +
        (Y *ᵥ (Bbar j *ᵥ t.2.2 I)) k + disturbanceBound Y C W k ≤ t.2.1 k}) :=
    isClosed_iInter fun I ↦ isClosed_iInter fun j ↦ isClosed_iInter fun k ↦ by
      have hA : Continuous (fun t : T ↦ (Y *ᵥ (Abar j *ᵥ (vertexMatrix Y I.1 *ᵥ t.1))) k) :=
        (continuous_apply k).comp ((continuous_mulVec Y).comp ((continuous_mulVec (Abar j)).comp
          ((continuous_mulVec (vertexMatrix Y I.1)).comp continuous_fst)))
      have hB : Continuous (fun t : T ↦ (Y *ᵥ (Bbar j *ᵥ t.2.2 I)) k) :=
        (continuous_apply k).comp ((continuous_mulVec Y).comp ((continuous_mulVec (Bbar j)).comp
          ((continuous_apply I).comp (continuous_snd.comp continuous_snd))))
      exact isClosed_le
        (((hA.add hB).add (continuous_const (y := disturbanceBound Y C W k))).congr fun _ ↦ by simp)
        ((continuous_apply k).comp (continuous_fst.comp continuous_snd))
  exact ((((h1.inter h2).inter h3).inter h4).inter h5).inter h6

theorem convex_feasibleTransitionTriple (hXconv : Convex ℝ X) (hUconv : Convex ℝ U) :
    Convex ℝ (feasibleTransitionTriple Y σ Abar Bbar C X U W) := by
  rintro ⟨y₁, y₁', u₁⟩ h₁ ⟨y₂, y₂', u₂⟩ h₂ a b ha hb hab
  have hconvY := convex_configDomain Y (vertexIndexSet Y σ)
  refine ⟨hconvY h₁.1 h₂.1 ha hb hab, hconvY h₁.2.1 h₂.2.1 ha hb hab,
    fun I ↦ ?_, fun I ↦ ?_, fun I ↦ hUconv (h₁.2.2.2.2.1 I) (h₂.2.2.2.2.1 I) ha hb hab,
    fun I j k ↦ ?_⟩
  · simpa only [Prod.smul_fst, Prod.fst_add, Matrix.mulVec_add, Matrix.mulVec_smul] using
      hXconv (h₁.2.2.1 I) (h₂.2.2.1 I) ha hb hab
  · simpa only [Prod.smul_snd, Prod.snd_add, Prod.smul_fst, Prod.fst_add, Matrix.mulVec_add,
      Matrix.mulVec_smul] using hXconv (h₁.2.2.2.1 I) (h₂.2.2.2.1 I) ha hb hab
  · have h1k := h₁.2.2.2.2.2 I j k; have h2k := h₂.2.2.2.2.2 I j k
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec_add, Matrix.mulVec_smul] at h1k h2k ⊢
    have hw : (a + b) * disturbanceBound Y C W k = disturbanceBound Y C W k := by rw [hab, one_mul]
    linarith [add_le_add (mul_le_mul_of_nonneg_left h1k ha) (mul_le_mul_of_nonneg_left h2k hb)]

theorem isClosed_feasibleControls (hXcl : IsClosed X) (hUcl : IsClosed U) (y yPlus : Fin m → ℝ) :
    IsClosed (feasibleControls Y σ Abar Bbar C X U W y yPlus) :=
  (isClosed_feasibleTransitionTriple (Y := Y) (σ := σ) (Abar := Abar) (Bbar := Bbar)
    (C := C) (W := W) hXcl hUcl).preimage
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))

theorem convex_feasibleControls (hXconv : Convex ℝ X) (hUconv : Convex ℝ U)
    (y yPlus : Fin m → ℝ) : Convex ℝ (feasibleControls Y σ Abar Bbar C X U W y yPlus) := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  have hcomb := convex_feasibleTransitionTriple (Y := Y) (σ := σ) (Abar := Abar) (Bbar := Bbar)
    (C := C) (W := W) hXconv hUconv (mem_triple hu₁) (mem_triple hu₂) ha hb hab
  have hy : a • y + b • y = y := by rw [← add_smul, hab, one_smul]
  have hy' : a • yPlus + b • yPlus = yPlus := by rw [← add_smul, hab, one_smul]
  simpa only [Prod.smul_mk, Prod.mk_add_mk, hy, hy', mem_feasibleTransitionTriple_iff] using hcomb

/-- Existence of a feasible contractive control $u_\sigma$ at $(\sigma, \beta \sigma)$ when
$P(Y, \sigma)$ is $\beta$-contractive and $\sigma > 0$ componentwise. -/
theorem exists_contractive_control {β : ℝ}
    (hC : IsContractiveTemplate Y σ Abar Bbar C X U W β) (hσ_pos : ∀ i, 0 < σ i)
    (hUconv : Convex ℝ U) (hWcomp : IsCompact W) (hWne : W.Nonempty) :
    ∃ uσ, uσ ∈ feasibleControls Y σ Abar Bbar C X U W σ (β • σ) := by
  obtain ⟨hσ, hβσ, uσ, huσU, huσStep⟩ := mem_feasibleTubeTransitionSet_iff.mp
    (contractive_scale_mem_feasibleTubeTransitionSet hC hUconv hWcomp hWne)
  refine ⟨uσ, hσ, hβσ, fun I ↦ hC.subset_state
      ((mem_vertexConfigDomain_iff hC.isEntirelySimple).mp hσ I.1 I.2),
    fun I ↦ ?_, huσU, huσStep⟩
  have hmemβ := (mem_vertexConfigDomain_iff hC.isEntirelySimple).mp hβσ I.1 I.2
  refine hC.subset_state (Matrix.mem_halfspacePolyhedron_iff.mpr fun i ↦ ?_)
  have hle := (Matrix.mem_halfspacePolyhedron_iff.mp hmemβ) i
  simp only [Pi.smul_apply, smul_eq_mul] at hle; nlinarith [hC.beta_lt_one, hσ_pos i]

theorem costToTravel_le_of_mem
    {ℓ : (Fin m → ℝ) × ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) → ℝ}
    {y yPlus : Fin m → ℝ} {u : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ}
    (hu : u ∈ feasibleControls Y σ Abar Bbar C X U W y yPlus) :
    costToTravel Y σ Abar Bbar C X U W ℓ y yPlus ≤ (ℓ (y, u) : EReal) :=
  sInf_le ⟨u, hu, rfl⟩

theorem costToTravel_eq_top_of_empty
    {ℓ : (Fin m → ℝ) × ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) → ℝ} {y yPlus : Fin m → ℝ}
    (hempty : feasibleControls Y σ Abar Bbar C X U W y yPlus = ∅) :
    costToTravel Y σ Abar Bbar C X U W ℓ y yPlus = ⊤ := by
  rw [costToTravel_def, hempty, Set.image_empty, sInf_empty]

theorem costToTravel_lt_top_iff_nonempty
    {ℓ : (Fin m → ℝ) × ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) → ℝ} {y yPlus : Fin m → ℝ} :
    costToTravel Y σ Abar Bbar C X U W ℓ y yPlus < ⊤ ↔
      (feasibleControls Y σ Abar Bbar C X U W y yPlus).Nonempty :=
  ⟨fun hlt ↦ Set.nonempty_iff_ne_empty.mpr fun he ↦
      lt_irrefl _ (costToTravel_eq_top_of_empty he ▸ hlt),
    fun ⟨_, hu⟩ ↦ lt_of_le_of_lt (costToTravel_le_of_mem hu) (EReal.coe_lt_top _)⟩

/-- Convexity of the cost-to-travel function $V(y, y^+)$ in $(y, y^+)$ (epigraph form). -/
theorem costToTravel_convex
    {ℓ : (Fin m → ℝ) × ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) → ℝ}
    (hXconv : Convex ℝ X) (hUconv : Convex ℝ U) (hℓ_conv : ConvexOn ℝ Set.univ ℓ)
    {y₁ y₁' y₂ y₂' : Fin m → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    {v₁ v₂ : ℝ} (hv₁ : costToTravel Y σ Abar Bbar C X U W ℓ y₁ y₁' ≤ (v₁ : EReal))
    (hv₂ : costToTravel Y σ Abar Bbar C X U W ℓ y₂ y₂' ≤ (v₂ : EReal)) :
    costToTravel Y σ Abar Bbar C X U W ℓ (a • y₁ + b • y₂) (a • y₁' + b • y₂') ≤
      ((a * v₁ + b * v₂ : ℝ) : EReal) := by
  refine ereal_le_coe_of_forall_pos fun ε hε ↦ ?_
  have hlt₁ : costToTravel Y σ Abar Bbar C X U W ℓ y₁ y₁' < ((v₁ + ε : ℝ) : EReal) :=
    lt_of_le_of_lt hv₁ (EReal.coe_lt_coe_iff.mpr (by linarith))
  have hlt₂ : costToTravel Y σ Abar Bbar C X U W ℓ y₂ y₂' < ((v₂ + ε : ℝ) : EReal) :=
    lt_of_le_of_lt hv₂ (EReal.coe_lt_coe_iff.mpr (by linarith))
  rw [costToTravel_def, sInf_lt_iff] at hlt₁ hlt₂
  rcases hlt₁ with ⟨_, ⟨u₁, hu₁, rfl⟩, hu₁_lt⟩; rcases hlt₂ with ⟨_, ⟨u₂, hu₂, rfl⟩, hu₂_lt⟩
  have hcomb := mem_feasibleTransitionTriple_iff.mp
    (convex_feasibleTransitionTriple (Y := Y) (σ := σ) (Abar := Abar) (Bbar := Bbar)
      (C := C) (W := W) hXconv hUconv (mem_triple hu₁) (mem_triple hu₂) ha hb hab)
  simp only [Prod.smul_mk, Prod.mk_add_mk] at hcomb
  have hℓ_le := hℓ_conv.2 (Set.mem_univ (y₁, u₁)) (Set.mem_univ (y₂, u₂)) ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hℓ_le
  have h1 := (EReal.coe_lt_coe_iff.mp hu₁_lt).le; have h2 := (EReal.coe_lt_coe_iff.mp hu₂_lt).le
  have hmul := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have hε_eq : (a + b) * ε = ε := by rw [hab, one_mul]
  exact le_trans (costToTravel_le_of_mem hcomb) (EReal.coe_le_coe_iff.mpr (by linarith))

end CostToTravel

section SteadyStateAndRotatedCost

variable {m nx nu nw l : ℕ}

section Defs

variable (Y : Matrix (Fin m) (Fin nx) ℝ) (σ : Fin m → ℝ)
  (Abar : Fin l → Matrix (Fin nx) (Fin nx) ℝ) (Bbar : Fin l → Matrix (Fin nx) (Fin nu) ℝ)
  (C : Matrix (Fin nx) (Fin nw) ℝ)
  (X : Set (Fin nx → ℝ)) (U : Set (Fin nu → ℝ)) (W : Set (Fin nw → ℝ))
  (ℓ : (Fin m → ℝ) × ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) → ℝ)

/-- Regularity and exact strong duality of a steady-state pair $(y_{\mathrm{s}}, u_{\mathrm{s}})$:
it is a feasible steady-state minimizer with unique $y_{\mathrm{s}}$ and dual multiplier
$\lambda \in \mathbb{R}^m$ satisfying exact Lagrangian strong duality. -/
structure IsRegularSteadyState (ys : Fin m → ℝ)
    (us : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) (lam : Fin m → ℝ) : Prop where
  /-- Feasibility of $(y_{\mathrm{s}}, y_{\mathrm{s}}, u_{\mathrm{s}})$. -/
  feasible : us ∈ feasibleControls Y σ Abar Bbar C X U W ys ys
  /-- Steady-state optimality of $(y_{\mathrm{s}}, u_{\mathrm{s}})$. -/
  steady_min : ∀ y u, u ∈ feasibleControls Y σ Abar Bbar C X U W y y → ℓ (ys, us) ≤ ℓ (y, u)
  /-- Uniqueness of the steady-state tube parameter $y_{\mathrm{s}}$. -/
  steady_unique : ∀ y u, u ∈ feasibleControls Y σ Abar Bbar C X U W y y →
    ℓ (y, u) = ℓ (ys, us) → y = ys
  /-- Exact Lagrangian strong duality with dual multiplier $\lambda \in \mathbb{R}^m$. -/
  strong_duality : ∀ y yPlus u, u ∈ feasibleControls Y σ Abar Bbar C X U W y yPlus →
    ℓ (ys, us) ≤ ℓ (y, u) + lam ⬝ᵥ (y - yPlus)

/-- Rotated cost-to-travel function
$R(y, y^+) = V(y, y^+) + \lambda^\top (y - y^+) - V_{\mathrm{s}}$. -/
noncomputable def rotatedCost (ys : Fin m → ℝ)
    (us : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) (lam : Fin m → ℝ)
    (y yPlus : Fin m → ℝ) : EReal :=
  costToTravel Y σ Abar Bbar C X U W ℓ y yPlus + ((lam ⬝ᵥ (y - yPlus) - ℓ (ys, us) : ℝ) : EReal)

theorem rotatedCost_def (ys : Fin m → ℝ) (us : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ)
    (lam : Fin m → ℝ) (y yPlus : Fin m → ℝ) :
    rotatedCost Y σ Abar Bbar C X U W ℓ ys us lam y yPlus =
      costToTravel Y σ Abar Bbar C X U W ℓ y yPlus +
        ((lam ⬝ᵥ (y - yPlus) - ℓ (ys, us) : ℝ) : EReal) := by rfl

end Defs

/-- Optimal steady-state stage cost $V_{\mathrm{s}} = \ell(y_{\mathrm{s}}, u_{\mathrm{s}})$. -/
def steadyStateCost {Y : Matrix (Fin m) (Fin nx) ℝ} {σ : Fin m → ℝ}
    (ℓ : (Fin m → ℝ) × ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) → ℝ)
    (ys : Fin m → ℝ) (us : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) : ℝ := ℓ (ys, us)

theorem steadyStateCost_def {Y : Matrix (Fin m) (Fin nx) ℝ} {σ : Fin m → ℝ}
    (ℓ : (Fin m → ℝ) × ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) → ℝ)
    (ys : Fin m → ℝ) (us : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) :
    steadyStateCost ℓ ys us = ℓ (ys, us) := by rfl

variable {Y : Matrix (Fin m) (Fin nx) ℝ} {σ : Fin m → ℝ}
  {Abar : Fin l → Matrix (Fin nx) (Fin nx) ℝ} {Bbar : Fin l → Matrix (Fin nx) (Fin nu) ℝ}
  {C : Matrix (Fin nx) (Fin nw) ℝ} {X : Set (Fin nx → ℝ)} {U : Set (Fin nu → ℝ)}
  {W : Set (Fin nw → ℝ)} {ℓ : (Fin m → ℝ) × ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) → ℝ}
  {ys : Fin m → ℝ} {us : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ} {lam : Fin m → ℝ}

theorem rotatedCost_eq_sInf (y yPlus : Fin m → ℝ) :
    rotatedCost Y σ Abar Bbar C X U W ℓ ys us lam y yPlus =
      sInf ((fun u ↦ ((ℓ (y, u) + lam ⬝ᵥ (y - yPlus) - ℓ (ys, us) : ℝ) : EReal)) ''
        feasibleControls Y σ Abar Bbar C X U W y yPlus) := by
  rw [rotatedCost_def, costToTravel_def, ereal_sInf_add_coe, ← Set.image_comp]
  congr 1; ext x; simp only [Set.mem_image, Function.comp_apply]
  exact exists_congr fun u ↦ and_congr_right fun _ ↦ by rw [← EReal.coe_add, add_sub_assoc]

theorem rotatedCost_le_of_mem {y yPlus : Fin m → ℝ}
    {u : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ}
    (hu : u ∈ feasibleControls Y σ Abar Bbar C X U W y yPlus) :
    rotatedCost Y σ Abar Bbar C X U W ℓ ys us lam y yPlus ≤
      ((ℓ (y, u) + lam ⬝ᵥ (y - yPlus) - ℓ (ys, us) : ℝ) : EReal) := by
  rw [rotatedCost_eq_sInf]; exact sInf_le ⟨u, hu, rfl⟩

theorem rotatedCost_eq_top_of_empty {y yPlus : Fin m → ℝ}
    (hempty : feasibleControls Y σ Abar Bbar C X U W y yPlus = ∅) :
    rotatedCost Y σ Abar Bbar C X U W ℓ ys us lam y yPlus = ⊤ := by
  rw [rotatedCost_def, costToTravel_eq_top_of_empty hempty, EReal.top_add_coe]

theorem rotatedCost_lt_top_iff_nonempty {y yPlus : Fin m → ℝ} :
    rotatedCost Y σ Abar Bbar C X U W ℓ ys us lam y yPlus < ⊤ ↔
      (feasibleControls Y σ Abar Bbar C X U W y yPlus).Nonempty :=
  ⟨fun hlt ↦ Set.nonempty_iff_ne_empty.mpr fun he ↦
      lt_irrefl _ (rotatedCost_eq_top_of_empty he ▸ hlt),
    fun ⟨_, hu⟩ ↦ lt_of_le_of_lt (rotatedCost_le_of_mem hu) (EReal.coe_lt_top _)⟩

theorem rotatedCost_nonneg
    (hreg : IsRegularSteadyState Y σ Abar Bbar C X U W ℓ ys us lam) (y yPlus : Fin m → ℝ) :
    0 ≤ rotatedCost Y σ Abar Bbar C X U W ℓ ys us lam y yPlus := by
  rw [rotatedCost_eq_sInf]; refine le_sInf fun _ ⟨u, hu, h⟩ ↦ ?_
  subst h; exact EReal.coe_nonneg.mpr (by linarith [hreg.strong_duality y yPlus u hu])

theorem rotatedCost_self_eq_zero
    (hreg : IsRegularSteadyState Y σ Abar Bbar C X U W ℓ ys us lam) :
    rotatedCost Y σ Abar Bbar C X U W ℓ ys us lam ys ys = 0 := by
  refine le_antisymm ?_ (rotatedCost_nonneg hreg ys ys)
  have hle := rotatedCost_le_of_mem (ℓ := ℓ) (ys := ys) (us := us) (lam := lam) hreg.feasible
  simpa using hle

/-- Convexity of the rotated cost-to-travel function $R(y, y^+)$ (epigraph form). -/
theorem rotatedCost_convex
    (hXconv : Convex ℝ X) (hUconv : Convex ℝ U) (hℓ_conv : ConvexOn ℝ Set.univ ℓ)
    {y₁ y₁' y₂ y₂' : Fin m → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    {r₁ r₂ : ℝ} (hr₁ : rotatedCost Y σ Abar Bbar C X U W ℓ ys us lam y₁ y₁' ≤ (r₁ : EReal))
    (hr₂ : rotatedCost Y σ Abar Bbar C X U W ℓ ys us lam y₂ y₂' ≤ (r₂ : EReal)) :
    rotatedCost Y σ Abar Bbar C X U W ℓ ys us lam (a • y₁ + b • y₂) (a • y₁' + b • y₂') ≤
      ((a * r₁ + b * r₂ : ℝ) : EReal) := by
  let c₁ : ℝ := lam ⬝ᵥ (y₁ - y₁') - ℓ (ys, us); let c₂ : ℝ := lam ⬝ᵥ (y₂ - y₂') - ℓ (ys, us)
  have hV₁ : costToTravel Y σ Abar Bbar C X U W ℓ y₁ y₁' ≤ ((r₁ - c₁ : ℝ) : EReal) :=
    ereal_le_sub_of_add_le (by rwa [← rotatedCost_def])
  have hV₂ : costToTravel Y σ Abar Bbar C X U W ℓ y₂ y₂' ≤ ((r₂ - c₂ : ℝ) : EReal) :=
    ereal_le_sub_of_add_le (by rwa [← rotatedCost_def])
  have hV := costToTravel_convex hXconv hUconv hℓ_conv ha hb hab hV₁ hV₂
  have hc : lam ⬝ᵥ ((a • y₁ + b • y₂) - (a • y₁' + b • y₂')) - ℓ (ys, us) = a * c₁ + b * c₂ := by
    have hsub : (a • y₁ + b • y₂) - (a • y₁' + b • y₂') = a • (y₁ - y₁') + b • (y₂ - y₂') := by
      simp only [smul_sub]; abel
    rw [hsub, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have : (a + b) * ℓ (ys, us) = ℓ (ys, us) := by rw [hab, one_mul]
    dsimp only [c₁, c₂]; linarith
  rw [rotatedCost_def, hc]
  exact (add_le_add hV le_rfl).trans_eq
    (by rw [← EReal.coe_add]; congr 1; dsimp only [c₁, c₂]; ring)

/-- Strict convexity forces the rotated stage cost on a feasible triple $(y, y^+, u)$ to vanish
if and only if $y = y_{\mathrm{s}}$, $u = u_{\mathrm{s}}$, and $\lambda^\top (y - y^+) = 0$. -/
theorem rotatedStage_eq_zero_iff
    (hXconv : Convex ℝ X) (hUconv : Convex ℝ U) (hℓ_strict : StrictConvexOn ℝ Set.univ ℓ)
    (hreg : IsRegularSteadyState Y σ Abar Bbar C X U W ℓ ys us lam)
    {y yPlus : Fin m → ℝ} {u : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ}
    (hu : u ∈ feasibleControls Y σ Abar Bbar C X U W y yPlus) :
    ℓ (y, u) + lam ⬝ᵥ (y - yPlus) - ℓ (ys, us) = 0 ↔
      y = ys ∧ u = us ∧ lam ⬝ᵥ (y - yPlus) = 0 := by
  constructor
  · intro hzero; by_contra hnot
    have hpair_ne : (y, u) ≠ (ys, us) := fun heq ↦ by
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact hnot ⟨rfl, rfl, by linarith⟩
    have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
    have hhalf_sum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    have hmid_feas := mem_feasibleTransitionTriple_iff.mp
      (convex_feasibleTransitionTriple (Y := Y) (σ := σ) (Abar := Abar) (Bbar := Bbar)
        (C := C) (W := W) hXconv hUconv (mem_triple hu) (mem_triple hreg.feasible)
        hhalf_pos.le hhalf_pos.le hhalf_sum)
    have hsd := hreg.strong_duality _ _ _ hmid_feas
    have hstrict := hℓ_strict.2 (Set.mem_univ (y, u)) (Set.mem_univ (ys, us))
      hpair_ne hhalf_pos hhalf_pos hhalf_sum
    have hdot : lam ⬝ᵥ (((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • ys) -
          ((1 / 2 : ℝ) • yPlus + (1 / 2 : ℝ) • ys)) = (1 / 2 : ℝ) * (lam ⬝ᵥ (y - yPlus)) := by
      have hsub : ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • ys) -
          ((1 / 2 : ℝ) • yPlus + (1 / 2 : ℝ) • ys) = (1 / 2 : ℝ) • (y - yPlus) := by
        rw [smul_sub]; abel
      rw [hsub, dotProduct_smul, smul_eq_mul]
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hstrict hsd; linarith
  · rintro ⟨rfl, rfl, hdot⟩; linarith

/-- Ball-restricted sublevel compactness of the rotated stage cost on `feasibleTransitionTriple`.
-/
theorem isCompact_feasibleTransitionTriple_ball_sublevel
    (hXconv : Convex ℝ X) (hXcl : IsClosed X) (hUconv : Convex ℝ U) (hUcl : IsClosed U)
    (hℓ_cont : Continuous ℓ) (hℓ_strict : StrictConvexOn ℝ Set.univ ℓ)
    (hreg : IsRegularSteadyState Y σ Abar Bbar C X U W ℓ ys us lam) {R : ℝ} (hR : 0 ≤ R) (c : ℝ) :
    IsCompact {t : (Fin m → ℝ) × (Fin m → ℝ) ×
        ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) |
      (t ∈ feasibleTransitionTriple Y σ Abar Bbar C X U W ∧
        (t.1, t.2.1) ∈ Metric.closedBall (ys, ys) R) ∧
      ℓ (t.1, t.2.2) + lam ⬝ᵥ (t.1 - t.2.1) - ℓ (ys, us) ≤ c} := by
  have _ : Fintype {I // I ∈ vertexIndexSet Y σ} := Fintype.ofFinite _
  let T := (Fin m → ℝ) × (Fin m → ℝ) × ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ)
  let S : Set T := {t | t ∈ feasibleTransitionTriple Y σ Abar Bbar C X U W ∧
    (t.1, t.2.1) ∈ Metric.closedBall (ys, ys) R}
  let f : T → ℝ := fun t ↦ ℓ (t.1, t.2.2) + lam ⬝ᵥ (t.1 - t.2.1) - ℓ (ys, us)
  have hS_cl : IsClosed S := by
    change IsClosed (feasibleTransitionTriple Y σ Abar Bbar C X U W ∩
      (fun t : T ↦ (t.1, t.2.1)) ⁻¹' Metric.closedBall (ys, ys) R)
    exact (isClosed_feasibleTransitionTriple (Y := Y) (σ := σ) (Abar := Abar) (Bbar := Bbar)
      (C := C) (W := W) hXcl hUcl).inter
      (Metric.isClosed_closedBall.preimage
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
  have hS_conv : Convex ℝ S := fun t₁ ⟨h1a, h1b⟩ t₂ ⟨h2a, h2b⟩ a b ha hb hab ↦
    ⟨convex_feasibleTransitionTriple (Y := Y) (σ := σ) (Abar := Abar) (Bbar := Bbar)
        (C := C) (W := W) hXconv hUconv h1a h2a ha hb hab,
      convex_closedBall (ys, ys) R h1b h2b ha hb hab⟩
  have hf_cont : Continuous f :=
    ((hℓ_cont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).add
      ((continuous_dotProduct_right lam).comp
        (continuous_fst.sub (continuous_fst.comp continuous_snd)))).sub continuous_const
  have hf_conv : ConvexOn ℝ S f := ⟨hS_conv, fun ⟨y₁, y₁', u₁⟩ _ ⟨y₂, y₂', u₂⟩ _ a b ha hb hab ↦ by
    have hℓ_c := hℓ_strict.convexOn.2 (Set.mem_univ (y₁, u₁)) (Set.mem_univ (y₂, u₂)) ha hb hab
    have hdot : lam ⬝ᵥ ((a • y₁ + b • y₂) - (a • y₁' + b • y₂')) =
        a * (lam ⬝ᵥ (y₁ - y₁')) + b * (lam ⬝ᵥ (y₂ - y₂')) := by
      have hsub : (a • y₁ + b • y₂) - (a • y₁' + b • y₂') =
          a • (y₁ - y₁') + b • (y₂ - y₂') := by simp only [smul_sub]; abel
      rw [hsub, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hconst : (a + b) * ℓ (ys, us) = ℓ (ys, us) := by rw [hab, one_mul]
    have hcomb_eq : (a • (y₁, y₁', u₁) + b • (y₂, y₂', u₂) : T) =
        (a • y₁ + b • y₂, a • y₁' + b • y₂', a • u₁ + b • u₂) := rfl
    rw [hcomb_eq]; simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hℓ_c ⊢
    dsimp only [f]; linarith⟩
  have hz₀ : (ys, ys, us) ∈ S := ⟨hreg.feasible, Metric.mem_closedBall_self hR⟩
  have hfz₀ : f (ys, ys, us) = 0 := by simp [f]
  have hbdd₀ : Bornology.IsBounded {t ∈ S | f t ≤ f (ys, ys, us)} := by
    refine (Metric.isBounded_closedBall (x := (ys, ys, us)) (r := R)).subset ?_
    rintro ⟨y, yPlus, u⟩ ⟨⟨hfeas, hball⟩, hle⟩; rw [hfz₀] at hle
    have heq0 : f (y, yPlus, u) = 0 := le_antisymm hle (by
      have := hreg.strong_duality y yPlus u hfeas; dsimp only [f]; linarith)
    obtain ⟨rfl, rfl, _⟩ := (rotatedStage_eq_zero_iff hXconv hUconv hℓ_strict hreg hfeas).mp heq0
    rw [Metric.mem_closedBall, Prod.dist_eq] at hball ⊢
    rw [Prod.dist_eq, dist_self, dist_self, max_eq_left dist_nonneg, max_eq_right dist_nonneg]
    exact le_trans (le_max_right _ _) hball
  exact isCompact_sublevel_of_isCompact_min_sublevel hS_cl hS_conv hf_cont.continuousOn
    hf_conv hz₀ hbdd₀ c

/-- Attainment of the cost-to-travel infimum $V(y, y^+)$ whenever $(y, y^+)$ is feasible. -/
theorem costToTravel_attained
    (hXconv : Convex ℝ X) (hXcl : IsClosed X) (hUconv : Convex ℝ U) (hUcl : IsClosed U)
    (hℓ_cont : Continuous ℓ) (hℓ_strict : StrictConvexOn ℝ Set.univ ℓ)
    (hreg : IsRegularSteadyState Y σ Abar Bbar C X U W ℓ ys us lam) {y yPlus : Fin m → ℝ}
    (hne : (feasibleControls Y σ Abar Bbar C X U W y yPlus).Nonempty) :
    ∃ uStar ∈ feasibleControls Y σ Abar Bbar C X U W y yPlus,
      costToTravel Y σ Abar Bbar C X U W ℓ y yPlus = (ℓ (y, uStar) : EReal) := by
  have _ : Fintype {I // I ∈ vertexIndexSet Y σ} := Fintype.ofFinite _
  obtain ⟨u₀, hu₀⟩ := hne
  let R : ℝ := dist (y, yPlus) (ys, ys)
  let c : ℝ := ℓ (y, u₀) + lam ⬝ᵥ (y - yPlus) - ℓ (ys, us)
  have hK := isCompact_feasibleTransitionTriple_ball_sublevel hXconv hXcl hUconv hUcl
    hℓ_cont hℓ_strict hreg (hR := dist_nonneg (x := (y, yPlus)) (y := (ys, ys))) c
  let T := (Fin m → ℝ) × (Fin m → ℝ) × ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ)
  have hsl_cl : IsClosed {t : T | t.1 = y ∧ t.2.1 = yPlus} :=
    (isClosed_eq continuous_fst continuous_const).inter
      (isClosed_eq (continuous_fst.comp continuous_snd) continuous_const)
  have hsub_comp : IsCompact {u ∈ feasibleControls Y σ Abar Bbar C X U W y yPlus |
      ℓ (y, u) ≤ ℓ (y, u₀)} := by
    have himg : {u ∈ feasibleControls Y σ Abar Bbar C X U W y yPlus | ℓ (y, u) ≤ ℓ (y, u₀)} =
        (fun t : T ↦ t.2.2) '' ({t | (t ∈ feasibleTransitionTriple Y σ Abar Bbar C X U W ∧
          (t.1, t.2.1) ∈ Metric.closedBall (ys, ys) R) ∧
          ℓ (t.1, t.2.2) + lam ⬝ᵥ (t.1 - t.2.1) - ℓ (ys, us) ≤ c} ∩
          {t : T | t.1 = y ∧ t.2.1 = yPlus}) := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_inter_iff]
      exact ⟨fun ⟨hu, hle⟩ ↦ ⟨(y, yPlus, u), ⟨⟨⟨hu, Metric.mem_closedBall.mpr le_rfl⟩,
          by dsimp only [c]; linarith⟩, rfl, rfl⟩, rfl⟩,
        fun ⟨⟨_, _, _⟩, ⟨⟨⟨hu', _⟩, hle⟩, rfl, rfl⟩, rfl⟩ ↦
          ⟨hu', by dsimp only [c] at hle; linarith⟩⟩
    rw [himg]; exact (hK.inter_right hsl_cl).image (continuous_snd.comp continuous_snd)
  obtain ⟨uStar, huStar, hmin⟩ := exists_isMinOn_of_isCompact_sublevel
    (hℓ_cont.comp (continuous_const.prodMk continuous_id)).continuousOn hu₀ hsub_comp
  refine ⟨uStar, huStar, le_antisymm (costToTravel_le_of_mem huStar) ?_⟩
  rw [costToTravel_def]; refine le_sInf fun _ ⟨u, hu, h⟩ ↦ h ▸ EReal.coe_le_coe_iff.mpr (hmin hu)

/-- Attainment of the rotated cost $R(y, y^+)$ whenever $(y, y^+)$ is feasible. -/
theorem rotatedCost_attained
    (hXconv : Convex ℝ X) (hXcl : IsClosed X) (hUconv : Convex ℝ U) (hUcl : IsClosed U)
    (hℓ_cont : Continuous ℓ) (hℓ_strict : StrictConvexOn ℝ Set.univ ℓ)
    (hreg : IsRegularSteadyState Y σ Abar Bbar C X U W ℓ ys us lam) {y yPlus : Fin m → ℝ}
    (hne : (feasibleControls Y σ Abar Bbar C X U W y yPlus).Nonempty) :
    ∃ uStar ∈ feasibleControls Y σ Abar Bbar C X U W y yPlus,
      rotatedCost Y σ Abar Bbar C X U W ℓ ys us lam y yPlus =
        ((ℓ (y, uStar) + lam ⬝ᵥ (y - yPlus) - ℓ (ys, us) : ℝ) : EReal) := by
  obtain ⟨uStar, huStar, hV⟩ :=
    costToTravel_attained hXconv hXcl hUconv hUcl hℓ_cont hℓ_strict hreg hne
  exact ⟨uStar, huStar, by rw [rotatedCost_def, hV, ← EReal.coe_add, add_sub_assoc]⟩

/-- Positive-definiteness of $R(y, y^+)$ in its first argument: $R(y, y^+) = 0 \implies
y = y_{\mathrm{s}}$. -/
theorem rotatedCost_eq_zero_imp_fst_eq
    (hXconv : Convex ℝ X) (hXcl : IsClosed X) (hUconv : Convex ℝ U) (hUcl : IsClosed U)
    (hℓ_cont : Continuous ℓ) (hℓ_strict : StrictConvexOn ℝ Set.univ ℓ)
    (hreg : IsRegularSteadyState Y σ Abar Bbar C X U W ℓ ys us lam) {y yPlus : Fin m → ℝ}
    (hzero : rotatedCost Y σ Abar Bbar C X U W ℓ ys us lam y yPlus = 0) : y = ys := by
  have hne : (feasibleControls Y σ Abar Bbar C X U W y yPlus).Nonempty := by
    rw [← rotatedCost_lt_top_iff_nonempty (ℓ := ℓ) (ys := ys) (us := us) (lam := lam), hzero]
    exact EReal.coe_lt_top 0
  obtain ⟨uStar, huStar, hR⟩ :=
    rotatedCost_attained hXconv hXcl hUconv hUcl hℓ_cont hℓ_strict hreg hne
  rw [hzero] at hR
  exact ((rotatedStage_eq_zero_iff hXconv hUconv hℓ_strict hreg huStar).mp
    (EReal.coe_eq_zero.mp hR.symm)).1

end SteadyStateAndRotatedCost

section TerminalCostAndLyapunov

variable {m nx nu nw l : ℕ}

/-- Euclidean ($\ell_2$) distance on $\mathbb{R}^m \times (\mathbb{R}^{n_u})^{\mathcal{V}}$. -/
noncomputable def stateControlDist {Y : Matrix (Fin m) (Fin nx) ℝ} {σ : Fin m → ℝ}
    (p₁ p₂ : (Fin m → ℝ) × ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ)) : ℝ :=
  let _ : Fintype {I // I ∈ vertexIndexSet Y σ} := Fintype.ofFinite _
  Real.sqrt (∑ i, (p₁.1 i - p₂.1 i) ^ 2 + ∑ I, ∑ j, (p₁.2 I j - p₂.2 I j) ^ 2)

theorem stateControlDist_def {Y : Matrix (Fin m) (Fin nx) ℝ} {σ : Fin m → ℝ}
    (p₁ p₂ : (Fin m → ℝ) × ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ)) :
    stateControlDist p₁ p₂ =
      let _ : Fintype {I // I ∈ vertexIndexSet Y σ} := Fintype.ofFinite _
      Real.sqrt (∑ i, (p₁.1 i - p₂.1 i) ^ 2 + ∑ I, ∑ j, (p₁.2 I j - p₂.2 I j) ^ 2) := by rfl

theorem stateControlDist_eq (Y : Matrix (Fin m) (Fin nx) ℝ) (σ : Fin m → ℝ)
    [Fintype {I // I ∈ vertexIndexSet Y σ}]
    (p₁ p₂ : (Fin m → ℝ) × ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ)) :
    stateControlDist p₁ p₂ =
      Real.sqrt (∑ i, (p₁.1 i - p₂.1 i) ^ 2 + ∑ I, ∑ j, (p₁.2 I j - p₂.2 I j) ^ 2) := by
  rw [stateControlDist_def]
  have h := Subsingleton.elim (Fintype.ofFinite {I // I ∈ vertexIndexSet Y σ}) ‹_›; subst h; rfl

/-- The precomputed terminal slope
$\rho = \overline \ell \|(\sigma - y_{\mathrm{s}}, u_\sigma - u_{\mathrm{s}})\|_2 +
(1 - \gamma) |\lambda^\top (\sigma - y_{\mathrm{s}})|$. -/
noncomputable def terminalSlope {Y : Matrix (Fin m) (Fin nx) ℝ} (L_ell γ : ℝ)
    (σ ys : Fin m → ℝ) (uσ us : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) (lam : Fin m → ℝ) :
    ℝ :=
  L_ell * stateControlDist (σ, uσ) (ys, us) + (1 - γ) * |lam ⬝ᵥ (σ - ys)|

theorem terminalSlope_def {Y : Matrix (Fin m) (Fin nx) ℝ} (L_ell γ : ℝ) (σ ys : Fin m → ℝ)
    (uσ us : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) (lam : Fin m → ℝ) :
    terminalSlope L_ell γ σ ys uσ us lam =
      L_ell * stateControlDist (σ, uσ) (ys, us) + (1 - γ) * |lam ⬝ᵥ (σ - ys)| := by rfl

theorem terminalSlope_eq (Y : Matrix (Fin m) (Fin nx) ℝ) (L_ell γ : ℝ) (σ ys : Fin m → ℝ)
    [Fintype {I // I ∈ vertexIndexSet Y σ}]
    (uσ us : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) (lam : Fin m → ℝ) :
    terminalSlope L_ell γ σ ys uσ us lam =
      L_ell * Real.sqrt (∑ i, (σ i - ys i) ^ 2 + ∑ I, ∑ j, (uσ I j - us I j) ^ 2) +
        (1 - γ) * |lam ⬝ᵥ (σ - ys)| := by
  rw [terminalSlope_def, stateControlDist_eq Y σ]

section TermDefs

variable (Y : Matrix (Fin m) (Fin nx) ℝ) (σ : Fin m → ℝ)
  (Abar : Fin l → Matrix (Fin nx) (Fin nx) ℝ) (Bbar : Fin l → Matrix (Fin nx) (Fin nu) ℝ)
  (C : Matrix (Fin nx) (Fin nw) ℝ)
  (X : Set (Fin nx → ℝ)) (U : Set (Fin nu → ℝ)) (W : Set (Fin nw → ℝ))
  (ℓ : (Fin m → ℝ) × ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) → ℝ)
  (ys : Fin m → ℝ) (us : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ)
  (lam : Fin m → ℝ) (γ ρ : ℝ)

/-- The auxiliary terminal cost function
$M(y) = \inf_{\alpha \in [0, 1]} \left( R(y, y_{\mathrm{s}} + \alpha (\sigma - y_{\mathrm{s}})) +
\frac{\rho \alpha}{1 - \gamma} \right)$. -/
noncomputable def terminalCost (y : Fin m → ℝ) : EReal :=
  sInf ((fun α : ℝ ↦
    rotatedCost Y σ Abar Bbar C X U W ℓ ys us lam y (ys + α • (σ - ys)) +
      (((ρ * α / (1 - γ)) : ℝ) : EReal)) '' Set.Icc (0 : ℝ) 1)

theorem terminalCost_def (y : Fin m → ℝ) :
    terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ y =
      sInf ((fun α : ℝ ↦
        rotatedCost Y σ Abar Bbar C X U W ℓ ys us lam y (ys + α • (σ - ys)) +
          (((ρ * α / (1 - γ)) : ℝ) : EReal)) '' Set.Icc (0 : ℝ) 1) := by rfl

end TermDefs

variable {Y : Matrix (Fin m) (Fin nx) ℝ} {σ : Fin m → ℝ}
  {Abar : Fin l → Matrix (Fin nx) (Fin nx) ℝ} {Bbar : Fin l → Matrix (Fin nx) (Fin nu) ℝ}
  {C : Matrix (Fin nx) (Fin nw) ℝ}
  {X : Set (Fin nx → ℝ)} {U : Set (Fin nu → ℝ)} {W : Set (Fin nw → ℝ)}
  {ℓ : (Fin m → ℝ) × ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) → ℝ}
  {ys : Fin m → ℝ} {us : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ} {lam : Fin m → ℝ}

theorem stateControlDist_nonneg
    (p₁ p₂ : (Fin m → ℝ) × ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ)) :
    0 ≤ stateControlDist p₁ p₂ := by
  have _ : Fintype {I // I ∈ vertexIndexSet Y σ} := Fintype.ofFinite _
  rw [stateControlDist_eq Y σ]; exact Real.sqrt_nonneg _

@[simp]
theorem stateControlDist_self
    (p : (Fin m → ℝ) × ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ)) :
    stateControlDist p p = 0 := by
  have _ : Fintype {I // I ∈ vertexIndexSet Y σ} := Fintype.ofFinite _
  rw [stateControlDist_eq Y σ]; simp

theorem stateControlDist_ray {α : ℝ} (hα : 0 ≤ α)
    (y₁ y₂ : Fin m → ℝ) (u₁ u₂ : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) :
    stateControlDist (y₂ + α • (y₁ - y₂), u₂ + α • (u₁ - u₂)) (y₂, u₂) =
      α * stateControlDist (y₁, u₁) (y₂, u₂) := by
  have _ : Fintype {I // I ∈ vertexIndexSet Y σ} := Fintype.ofFinite _
  rw [stateControlDist_eq Y σ, stateControlDist_eq Y σ]
  have h1 : ∀ i, ((y₂ + α • (y₁ - y₂)) i - y₂ i) ^ 2 = α ^ 2 * (y₁ i - y₂ i) ^ 2 := fun i ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have h2 : ∀ I j, ((u₂ + α • (u₁ - u₂)) I j - u₂ I j) ^ 2 = α ^ 2 * (u₁ I j - u₂ I j) ^ 2 :=
    fun I j ↦ by simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hsum : (∑ i, ((y₂ + α • (y₁ - y₂)) i - y₂ i) ^ 2) +
        (∑ I, ∑ j, ((u₂ + α • (u₁ - u₂)) I j - u₂ I j) ^ 2) =
      α ^ 2 * ((∑ i, (y₁ i - y₂ i) ^ 2) + ∑ I, ∑ j, (u₁ I j - u₂ I j) ^ 2) := by
    simp only [h1, h2, ← Finset.mul_sum, ← mul_add]
  rw [hsum, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα]

/-- A strictly convex real-valued function on the finite-dimensional state-control space is
continuous. -/
theorem continuous_of_strictConvexOn_univ
    (hℓ_strict : StrictConvexOn ℝ Set.univ ℓ) : Continuous ℓ := by
  have _ : Fintype {I // I ∈ vertexIndexSet Y σ} := Fintype.ofFinite _
  exact continuousOn_univ.mp (hℓ_strict.convexOn.continuousOn isOpen_univ)

theorem mem_segment_ray {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (y₁ y₂ : Fin m → ℝ) (u₁ u₂ : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) :
    (y₂ + α • (y₁ - y₂), u₂ + α • (u₁ - u₂)) ∈ segment ℝ (y₂, u₂) (y₁, u₁) := by
  refine ⟨1 - α, α, sub_nonneg.mpr hα.2, hα.1, sub_add_cancel 1 α, ?_⟩
  ext i
  · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul]; ring
  · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul]; ring

theorem terminalSlope_nonneg_of_segment_lip {L_ell γ : ℝ} (hγ : γ ≤ 1)
    {uσ : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ}
    (hℓ_lip : ∀ p ∈ segment ℝ (ys, us) (σ, uσ), ∀ q ∈ segment ℝ (ys, us) (σ, uσ),
      |ℓ p - ℓ q| ≤ L_ell * stateControlDist p q) :
    0 ≤ terminalSlope L_ell γ σ ys uσ us lam := by
  rw [terminalSlope_def]
  exact add_nonneg
    (le_trans (abs_nonneg _)
      (hℓ_lip (σ, uσ) (right_mem_segment ℝ _ _) (ys, us) (left_mem_segment ℝ _ _)))
    (mul_nonneg (sub_nonneg.mpr hγ) (abs_nonneg _))

theorem terminalSlope_nonneg {L_ell γ : ℝ} (hL : 0 ≤ L_ell) (hγ : γ ≤ 1)
    {uσ : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ} :
    0 ≤ terminalSlope L_ell γ σ ys uσ us lam := by
  rw [terminalSlope_def]
  exact add_nonneg (mul_nonneg hL (stateControlDist_nonneg _ _))
    (mul_nonneg (sub_nonneg.mpr hγ) (abs_nonneg _))

theorem terminalCost_le_of_mem {γ ρ : ℝ} {y : Fin m → ℝ} {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ y ≤
      rotatedCost Y σ Abar Bbar C X U W ℓ ys us lam y (ys + α • (σ - ys)) +
        (((ρ * α / (1 - γ)) : ℝ) : EReal) :=
  sInf_le ⟨α, hα, rfl⟩

theorem terminalCost_le_of_feasible {γ ρ : ℝ} {y : Fin m → ℝ} {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {u : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ}
    (hu : u ∈ feasibleControls Y σ Abar Bbar C X U W y (ys + α • (σ - ys))) :
    terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ y ≤
      ((ℓ (y, u) + lam ⬝ᵥ (y - (ys + α • (σ - ys))) - ℓ (ys, us) +
        ρ * α / (1 - γ) : ℝ) : EReal) :=
  (terminalCost_le_of_mem hα).trans
    ((add_le_add (rotatedCost_le_of_mem hu) le_rfl).trans_eq (EReal.coe_add _ _).symm)

/-- Nonnegativity of the terminal cost $M(y) \ge 0$ for all $y \in \mathbb{R}^m$. -/
theorem terminalCost_nonneg
    (hreg : IsRegularSteadyState Y σ Abar Bbar C X U W ℓ ys us lam)
    {γ ρ : ℝ} (hγ1 : γ < 1) (hρ0 : 0 ≤ ρ) (y : Fin m → ℝ) :
    0 ≤ terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ y := by
  rw [terminalCost_def]; refine le_sInf fun _ ⟨α, hα, h⟩ ↦ ?_; subst h
  have h1 := rotatedCost_nonneg hreg y (ys + α • (σ - ys))
  have h2 : (0 : EReal) ≤ (((ρ * α / (1 - γ)) : ℝ) : EReal) :=
    EReal.coe_nonneg.mpr (div_nonneg (mul_nonneg hρ0 hα.1) (sub_pos.mpr hγ1).le)
  simpa using add_le_add h1 h2

theorem terminalCost_self_eq_zero
    (hreg : IsRegularSteadyState Y σ Abar Bbar C X U W ℓ ys us lam)
    {γ ρ : ℝ} (hγ1 : γ < 1) (hρ0 : 0 ≤ ρ) :
    terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ ys = 0 := by
  refine le_antisymm ?_ (terminalCost_nonneg hreg hγ1 hρ0 ys)
  have hle := terminalCost_le_of_mem (Y := Y) (σ := σ) (Abar := Abar) (Bbar := Bbar)
    (C := C) (X := X) (U := U) (W := W) (ℓ := ℓ) (ys := ys) (us := us) (lam := lam)
    (γ := γ) (ρ := ρ) (y := ys) (α := 0) ⟨le_rfl, zero_le_one⟩
  simpa [rotatedCost_self_eq_zero hreg] using hle

/-- Convexity of the terminal cost $M(y)$ (epigraph form). -/
theorem terminalCost_convex
    (hXconv : Convex ℝ X) (hUconv : Convex ℝ U) (hℓ_conv : ConvexOn ℝ Set.univ ℓ)
    {γ ρ : ℝ} {y₁ y₂ : Fin m → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    {v₁ v₂ : ℝ} (hv₁ : terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ y₁ ≤ (v₁ : EReal))
    (hv₂ : terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ y₂ ≤ (v₂ : EReal)) :
    terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ (a • y₁ + b • y₂) ≤
      ((a * v₁ + b * v₂ : ℝ) : EReal) := by
  refine ereal_le_coe_of_forall_pos fun ε hε ↦ ?_
  have hlt₁ : terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ y₁ < ((v₁ + ε : ℝ) : EReal) :=
    lt_of_le_of_lt hv₁ (EReal.coe_lt_coe_iff.mpr (by linarith))
  have hlt₂ : terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ y₂ < ((v₂ + ε : ℝ) : EReal) :=
    lt_of_le_of_lt hv₂ (EReal.coe_lt_coe_iff.mpr (by linarith))
  rw [terminalCost_def, sInf_lt_iff] at hlt₁ hlt₂
  rcases hlt₁ with ⟨_, ⟨α₁, hα₁, rfl⟩, hα₁_lt⟩; rcases hlt₂ with ⟨_, ⟨α₂, hα₂, rfl⟩, hα₂_lt⟩
  dsimp only at hα₁_lt hα₂_lt
  have hRcomb := rotatedCost_convex hXconv hUconv hℓ_conv ha hb hab
    (ereal_le_sub_of_add_le hα₁_lt.le) (ereal_le_sub_of_add_le hα₂_lt.le)
  let α := a * α₁ + b * α₂
  have hα_mem : α ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨add_nonneg (mul_nonneg ha hα₁.1) (mul_nonneg hb hα₂.1),
      by linarith [mul_le_mul_of_nonneg_left hα₁.2 ha, mul_le_mul_of_nonneg_left hα₂.2 hb]⟩
  have hy_eq : a • (ys + α₁ • (σ - ys)) + b • (ys + α₂ • (σ - ys)) = ys + α • (σ - ys) := by
    ext i; simp only [α, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have : (a + b) * ys i = ys i := by rw [hab, one_mul]
    linarith
  rw [hy_eq] at hRcomb
  have hval : a * (v₁ + ε - ρ * α₁ / (1 - γ)) + b * (v₂ + ε - ρ * α₂ / (1 - γ)) +
      ρ * α / (1 - γ) = a * v₁ + b * v₂ + ε := by
    have hε_eq : (a + b) * ε = ε := by rw [hab, one_mul]
    have hlin : ρ * α / (1 - γ) = a * (ρ * α₁ / (1 - γ)) + b * (ρ * α₂ / (1 - γ)) := by
      dsimp only [α]; ring
    linarith
  exact (terminalCost_le_of_mem hα_mem).trans
    ((add_le_add hRcomb le_rfl).trans_eq (by rw [← EReal.coe_add, hval]))

theorem convexOn_toReal_terminalCost
    (hXconv : Convex ℝ X) (hUconv : Convex ℝ U) (hℓ_conv : ConvexOn ℝ Set.univ ℓ)
    (hreg : IsRegularSteadyState Y σ Abar Bbar C X U W ℓ ys us lam)
    {γ ρ : ℝ} (hγ1 : γ < 1) (hρ0 : 0 ≤ ρ) :
    ConvexOn ℝ {y : Fin m → ℝ | terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ y < ⊤}
      (fun y ↦ (terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ y).toReal) := by
  have hfin : ∀ y, terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ y < ⊤ →
      terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ y =
        ((terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ y).toReal : EReal) := fun y hy ↦
    (EReal.coe_toReal hy.ne (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0)
      (terminalCost_nonneg hreg hγ1 hρ0 y)))).symm
  refine ⟨fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦
      lt_of_le_of_lt (terminalCost_convex hXconv hUconv hℓ_conv ha hb hab
        (hfin y₁ hy₁).le (hfin y₂ hy₂).le) (EReal.coe_lt_top _),
    fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
  have hcomb := terminalCost_convex hXconv hUconv hℓ_conv ha hb hab
    (hfin y₁ hy₁).le (hfin y₂ hy₂).le
  rw [hfin _ (lt_of_le_of_lt hcomb (EReal.coe_lt_top _))] at hcomb
  simpa only [smul_eq_mul] using EReal.coe_le_coe_iff.mp hcomb

theorem terminalCost_lt_top_iff {γ ρ : ℝ} {y : Fin m → ℝ} :
    terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ y < ⊤ ↔
      ∃ α ∈ Set.Icc (0 : ℝ) 1,
        (feasibleControls Y σ Abar Bbar C X U W y (ys + α • (σ - ys))).Nonempty := by
  rw [terminalCost_def, sInf_lt_iff]
  constructor
  · rintro ⟨_, ⟨α, hα, rfl⟩, hlt⟩; dsimp only at hlt
    refine ⟨α, hα, ?_⟩
    rw [← rotatedCost_lt_top_iff_nonempty (ℓ := ℓ) (ys := ys) (us := us) (lam := lam)]
    by_contra htop; rw [not_lt, top_le_iff] at htop; rw [htop, EReal.top_add_coe] at hlt
    exact lt_irrefl _ hlt
  · rintro ⟨α, hα, u, hu⟩; refine ⟨_, ⟨α, hα, rfl⟩, ?_⟩; dsimp only
    exact lt_of_le_of_lt ((add_le_add (rotatedCost_le_of_mem hu) le_rfl).trans_eq
      (EReal.coe_add _ _).symm) (EReal.coe_lt_top _)

/-- Attainment of $M(y)$ whenever $M(y) < \infty$. -/
theorem terminalCost_attained
    (hXconv : Convex ℝ X) (hXcl : IsClosed X) (hUconv : Convex ℝ U) (hUcl : IsClosed U)
    (hℓ_cont : Continuous ℓ) (hℓ_strict : StrictConvexOn ℝ Set.univ ℓ)
    (hreg : IsRegularSteadyState Y σ Abar Bbar C X U W ℓ ys us lam)
    {γ ρ : ℝ} (hγ1 : γ < 1) (hρ0 : 0 ≤ ρ) {y : Fin m → ℝ}
    (hfin : terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ y < ⊤) :
    ∃ αStar ∈ Set.Icc (0 : ℝ) 1,
      ∃ uStar ∈ feasibleControls Y σ Abar Bbar C X U W y (ys + αStar • (σ - ys)),
        terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ y =
          ((ℓ (y, uStar) + lam ⬝ᵥ (y - (ys + αStar • (σ - ys))) - ℓ (ys, us) +
            ρ * αStar / (1 - γ) : ℝ) : EReal) ∧
        terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ y =
          rotatedCost Y σ Abar Bbar C X U W ℓ ys us lam y (ys + αStar • (σ - ys)) +
            (((ρ * αStar / (1 - γ)) : ℝ) : EReal) := by
  have _ : Fintype {I // I ∈ vertexIndexSet Y σ} := Fintype.ofFinite _
  obtain ⟨α₀, hα₀, u₀, hu₀⟩ := terminalCost_lt_top_iff.mp hfin
  let P := ℝ × ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ)
  let D : Set P := {p | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧
    p.2 ∈ feasibleControls Y σ Abar Bbar C X U W y (ys + p.1 • (σ - ys))}
  let g : P → ℝ := fun p ↦
    ℓ (y, p.2) + lam ⬝ᵥ (y - (ys + p.1 • (σ - ys))) - ℓ (ys, us) + ρ * p.1 / (1 - γ)
  have hD_cl : IsClosed D :=
    (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_feasibleTransitionTriple (Y := Y) (σ := σ) (Abar := Abar) (Bbar := Bbar)
        (C := C) (W := W) hXcl hUcl).preimage
        (continuous_const.prodMk
          ((continuous_const.add (continuous_fst.smul continuous_const)).prodMk continuous_snd)))
  have hg_cont : Continuous g :=
    (((hℓ_cont.comp (continuous_const.prodMk continuous_snd)).add
      ((continuous_dotProduct_right lam).comp
        (continuous_const.sub (continuous_const.add (continuous_fst.smul continuous_const))))).sub
      continuous_const).add ((continuous_const.mul continuous_fst).div_const (1 - γ))
  let R : ℝ := max (dist (y, ys) (ys, ys)) (dist (y, σ) (ys, ys))
  have hR : 0 ≤ R := le_trans (dist_nonneg (x := (y, ys)) (y := (ys, ys))) (le_max_left _ _)
  have hK := isCompact_feasibleTransitionTriple_ball_sublevel hXconv hXcl hUconv hUcl
    hℓ_cont hℓ_strict hreg (R := R) hR (g (α₀, u₀))
  have hsub_bdd : Bornology.IsBounded {p ∈ D | g p ≤ g (α₀, u₀)} := by
    let T := (Fin m → ℝ) × (Fin m → ℝ) × ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ)
    refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).isBounded.prod
      (hK.image (continuous_snd.comp continuous_snd)).isBounded).subset ?_
    rintro ⟨α, u⟩ ⟨⟨hα, hu⟩, hgle⟩
    refine Set.mem_prod.mpr ⟨hα, (y, ys + α • (σ - ys), u), ⟨⟨hu, ?_⟩, ?_⟩, rfl⟩
    · have hcomb : (y, ys + α • (σ - ys)) = (1 - α) • (y, ys) + α • (y, σ) := Prod.ext
        (by ext i; simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
              smul_eq_mul]; ring)
        (by ext i; simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
              Pi.sub_apply, smul_eq_mul]; ring)
      rw [hcomb]; exact convex_closedBall (ys, ys) R (Metric.mem_closedBall.mpr (le_max_left _ _))
        (Metric.mem_closedBall.mpr (le_max_right _ _))
        (sub_nonneg.mpr hα.2) hα.1 (sub_add_cancel 1 α)
    · have hpen : 0 ≤ ρ * α / (1 - γ) := div_nonneg (mul_nonneg hρ0 hα.1) (sub_pos.mpr hγ1).le
      dsimp only [g] at hgle; linarith
  have hz₀D : (α₀, u₀) ∈ D := ⟨hα₀, hu₀⟩
  obtain ⟨⟨αStar, uStar⟩, ⟨hαStar, huStar⟩, hmin⟩ := exists_isMinOn_of_isCompact_sublevel
    hg_cont.continuousOn hz₀D
    (Metric.isCompact_of_isClosed_isBounded
      (hg_cont.continuousOn.preimage_isClosed_of_isClosed hD_cl isClosed_Iic) hsub_bdd)
  dsimp only at hαStar huStar
  have hM_le_R := terminalCost_le_of_mem (Y := Y) (σ := σ) (Abar := Abar) (Bbar := Bbar)
    (C := C) (X := X) (U := U) (W := W) (ℓ := ℓ) (ys := ys) (us := us) (lam := lam)
    (γ := γ) (ρ := ρ) (y := y) hαStar
  have hR_le_g : rotatedCost Y σ Abar Bbar C X U W ℓ ys us lam y (ys + αStar • (σ - ys)) +
      (((ρ * αStar / (1 - γ)) : ℝ) : EReal) ≤ (g (αStar, uStar) : EReal) :=
    (add_le_add (rotatedCost_le_of_mem huStar) le_rfl).trans_eq (EReal.coe_add _ _).symm
  have hg_le_M : (g (αStar, uStar) : EReal) ≤
      terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ y := by
    rw [terminalCost_def]; refine le_sInf fun _ ⟨α, hα, h⟩ ↦ ?_; subst h; dsimp only
    rw [rotatedCost_eq_sInf, ereal_sInf_add_coe]
    refine le_sInf fun _ ⟨_, ⟨u, hu, hu'⟩, h'⟩ ↦ ?_; subst h'; subst hu'; dsimp only
    rw [← EReal.coe_add]; exact EReal.coe_le_coe_iff.mpr (hmin (show (α, u) ∈ D from ⟨hα, hu⟩))
  exact ⟨αStar, hαStar, uStar, huStar, le_antisymm (hM_le_R.trans hR_le_g) hg_le_M,
    le_antisymm hM_le_R (hR_le_g.trans hg_le_M)⟩

/-- Positive definiteness of the terminal cost: $M(y) = 0 \iff y = y_{\mathrm{s}}$. -/
theorem terminalCost_eq_zero_iff
    (hXconv : Convex ℝ X) (hXcl : IsClosed X) (hUconv : Convex ℝ U) (hUcl : IsClosed U)
    (hℓ_cont : Continuous ℓ) (hℓ_strict : StrictConvexOn ℝ Set.univ ℓ)
    (hreg : IsRegularSteadyState Y σ Abar Bbar C X U W ℓ ys us lam)
    {γ ρ : ℝ} (hγ1 : γ < 1) (hρ0 : 0 ≤ ρ) (y : Fin m → ℝ) :
    terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ y = 0 ↔ y = ys := by
  refine ⟨fun hzero ↦ ?_, fun h ↦ h ▸ terminalCost_self_eq_zero hreg hγ1 hρ0⟩
  obtain ⟨αStar, hαStar, _, _, _, hM_eq⟩ := terminalCost_attained hXconv hXcl hUconv hUcl
    hℓ_cont hℓ_strict hreg hγ1 hρ0 (by rw [hzero]; exact EReal.coe_lt_top 0)
  rw [hzero] at hM_eq
  have hpen0 : (0 : EReal) ≤ (((ρ * αStar / (1 - γ)) : ℝ) : EReal) :=
    EReal.coe_nonneg.mpr (div_nonneg (mul_nonneg hρ0 hαStar.1) (sub_pos.mpr hγ1).le)
  have hR_le0 : rotatedCost Y σ Abar Bbar C X U W ℓ ys us lam y (ys + αStar • (σ - ys)) ≤ 0 := by
    have := add_le_add
      (le_refl (rotatedCost Y σ Abar Bbar C X U W ℓ ys us lam y (ys + αStar • (σ - ys)))) hpen0
    simpa [hM_eq.symm] using this
  exact rotatedCost_eq_zero_imp_fst_eq hXconv hXcl hUconv hUcl hℓ_cont hℓ_strict hreg
    (le_antisymm hR_le0 (rotatedCost_nonneg hreg y _))

section LyapunovTheorem

variable {β L_ell : ℝ} {uσ : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ}

/-- Feasibility of the auxiliary control $\widetilde u_0 = u_{\mathrm{s}} + \alpha (u_\sigma -
u_{\mathrm{s}})$ between $\widetilde y_0 = y_{\mathrm{s}} + \alpha (\sigma - y_{\mathrm{s}})$
and $\widetilde y_1 = y_{\mathrm{s}} + \alpha \gamma (\sigma - y_{\mathrm{s}})$, using a
contractive reference control $u_\sigma$ at $(\sigma, \beta \sigma)$. -/
theorem aux_control_mem_feasibleControls
    (hβ1 : β < 1) (hσ_pos : ∀ i, 0 < σ i) (hXconv : Convex ℝ X) (hUconv : Convex ℝ U)
    (hreg : IsRegularSteadyState Y σ Abar Bbar C X U W ℓ ys us lam) (hys_le : ys ≤ σ)
    (huσ : uσ ∈ feasibleControls Y σ Abar Bbar C X U W σ (β • σ))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    us + α • (uσ - us) ∈ feasibleControls Y σ Abar Bbar C X U W (ys + α • (σ - ys))
      (ys + (α * contractionRate β σ ys) • (σ - ys)) := by
  obtain ⟨hγ0, hγ1, hγ_ineq, _⟩ := contractionRate_mem_and_lt_one hβ1 hσ_pos hys_le
  let γ := contractionRate β σ ys
  have hcomb := convex_feasibleTransitionTriple (Y := Y) (σ := σ) (Abar := Abar) (Bbar := Bbar)
    (C := C) (W := W) hXconv hUconv (mem_triple hreg.feasible) (mem_triple huσ)
    (sub_nonneg.mpr hα.2) hα.1 (sub_add_cancel 1 α)
  have hy0 : (1 - α) • ys + α • σ = ys + α • (σ - ys) := by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hu0 : (1 - α) • us + α • uσ = us + α • (uσ - us) := by
    ext I j; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hcomb' : us + α • (uσ - us) ∈ feasibleControls Y σ Abar Bbar C X U W
      (ys + α • (σ - ys)) ((1 - α) • ys + α • (β • σ)) := by
    simpa only [Prod.smul_mk, Prod.mk_add_mk, hy0, hu0, mem_feasibleTransitionTriple_iff]
      using hcomb
  have hle : (1 - α) • ys + α • (β • σ) ≤ ys + (α * γ) • (σ - ys) := fun i ↦ by
    have hi := hγ_ineq i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; nlinarith [hα.1]
  have hαγ0 : 0 ≤ α * γ := mul_nonneg hα.1 hγ0
  have hαγ1 : α * γ ≤ 1 := by simpa using mul_le_mul hα.2 hγ1.le hγ0 zero_le_one
  have hy1_eq : ys + (α * γ) • (σ - ys) = (1 - α * γ) • ys + (α * γ) • σ := by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  exact feasibleControls_mono_right hcomb' hle
    (by
      rw [hy1_eq]
      exact convex_configDomain Y (vertexIndexSet Y σ) hreg.feasible.1 huσ.1
        (sub_nonneg.mpr hαγ1) hαγ0 (sub_add_cancel 1 (α * γ)))
    (fun I ↦ by
      rw [hy1_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      exact hXconv (hreg.feasible.2.2.1 I) (huσ.2.2.1 I)
        (sub_nonneg.mpr hαγ1) hαγ0 (sub_add_cancel 1 (α * γ)))

/-- Real-valued stage-cost bound at $(\widetilde y_0, \widetilde y_1, \widetilde u_0)$. -/
theorem aux_terminal_step_le (hβ1 : β < 1) (hσ_pos : ∀ i, 0 < σ i)
    (hℓ_lip : ∀ p ∈ segment ℝ (ys, us) (σ, uσ), ∀ q ∈ segment ℝ (ys, us) (σ, uσ),
      |ℓ p - ℓ q| ≤ L_ell * stateControlDist p q)
    (hys_le : ys ≤ σ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    let γ := contractionRate β σ ys
    let ρ := terminalSlope L_ell γ σ ys uσ us lam
    let yTilde0 := ys + α • (σ - ys)
    let yTilde1 := ys + (α * γ) • (σ - ys)
    let uTilde0 := us + α • (uσ - us)
    ℓ (yTilde0, uTilde0) + lam ⬝ᵥ (yTilde0 - yTilde1) - ℓ (ys, us) ≤ α * ρ ∧
      ℓ (yTilde0, uTilde0) + lam ⬝ᵥ (yTilde0 - yTilde1) - ℓ (ys, us) +
        ρ * (α * γ) / (1 - γ) ≤ ρ * α / (1 - γ) := by
  obtain ⟨_, hγ1, _, _⟩ := contractionRate_mem_and_lt_one hβ1 hσ_pos hys_le
  dsimp only; set γ := contractionRate β σ ys; set ρ := terminalSlope L_ell γ σ ys uσ us lam
  set yT0 := ys + α • (σ - ys); set yT1 := ys + (α * γ) • (σ - ys); set uT0 := us + α • (uσ - us)
  have h1 : ℓ (yT0, uT0) - ℓ (ys, us) ≤ α * (L_ell * stateControlDist (σ, uσ) (ys, us)) :=
    (le_abs_self _).trans
      ((hℓ_lip (yT0, uT0) (mem_segment_ray hα σ ys uσ us) (ys, us)
        (left_mem_segment ℝ _ _)).trans_eq (by rw [stateControlDist_ray hα.1 σ ys uσ us]; ring))
  have h2 : lam ⬝ᵥ (yT0 - yT1) ≤ α * ((1 - γ) * |lam ⬝ᵥ (σ - ys)|) := by
    have hdiff : yT0 - yT1 = (α * (1 - γ)) • (σ - ys) := by
      ext i; simp only [yT0, yT1, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hdiff, dotProduct_smul, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _)
      (mul_nonneg hα.1 (sub_pos.mpr hγ1).le)).trans_eq (by ring)
  have hbound : ℓ (yT0, uT0) + lam ⬝ᵥ (yT0 - yT1) - ℓ (ys, us) ≤ α * ρ := by
    dsimp only [ρ]; rw [terminalSlope_def]; linarith
  have halg : α * ρ + ρ * (α * γ) / (1 - γ) = ρ * α / (1 - γ) := by
    have hne : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ1.ne'; field_simp [hne]; ring
  exact ⟨hbound, by linarith⟩

/-- Auxiliary rotated cost bound $R(\widetilde y_0, \widetilde y_1) \le \alpha \rho$. -/
theorem rotatedCost_aux_le_mul_rho (hβ1 : β < 1) (hσ_pos : ∀ i, 0 < σ i)
    (hXconv : Convex ℝ X) (hUconv : Convex ℝ U)
    (hℓ_lip : ∀ p ∈ segment ℝ (ys, us) (σ, uσ), ∀ q ∈ segment ℝ (ys, us) (σ, uσ),
      |ℓ p - ℓ q| ≤ L_ell * stateControlDist p q)
    (hreg : IsRegularSteadyState Y σ Abar Bbar C X U W ℓ ys us lam) (hys_le : ys ≤ σ)
    (huσ : uσ ∈ feasibleControls Y σ Abar Bbar C X U W σ (β • σ))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    let γ := contractionRate β σ ys
    let ρ := terminalSlope L_ell γ σ ys uσ us lam
    rotatedCost Y σ Abar Bbar C X U W ℓ ys us lam
        (ys + α • (σ - ys)) (ys + (α * γ) • (σ - ys)) ≤ ((α * ρ : ℝ) : EReal) :=
  le_trans (rotatedCost_le_of_mem
      (aux_control_mem_feasibleControls hβ1 hσ_pos hXconv hUconv hreg hys_le huσ hα))
    (EReal.coe_le_coe_iff.mpr
      (aux_terminal_step_le (ℓ := ℓ) (us := us) (lam := lam) hβ1 hσ_pos hℓ_lip hys_le
        (uσ := uσ) hα).1)

/-- Auxiliary terminal-cost upper bound
$M(y_{\mathrm{s}} + \alpha (\sigma - y_{\mathrm{s}})) \le \frac{\rho \alpha}{1 - \gamma}$. -/
theorem terminalCost_aux_le (hβ1 : β < 1) (hσ_pos : ∀ i, 0 < σ i)
    (hXconv : Convex ℝ X) (hUconv : Convex ℝ U)
    (hℓ_lip : ∀ p ∈ segment ℝ (ys, us) (σ, uσ), ∀ q ∈ segment ℝ (ys, us) (σ, uσ),
      |ℓ p - ℓ q| ≤ L_ell * stateControlDist p q)
    (hreg : IsRegularSteadyState Y σ Abar Bbar C X U W ℓ ys us lam) (hys_le : ys ≤ σ)
    (huσ : uσ ∈ feasibleControls Y σ Abar Bbar C X U W σ (β • σ))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    let γ := contractionRate β σ ys
    let ρ := terminalSlope L_ell γ σ ys uσ us lam
    terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ (ys + α • (σ - ys)) ≤
      (((ρ * α / (1 - γ)) : ℝ) : EReal) := by
  obtain ⟨hγ0, hγ1, _, _⟩ := contractionRate_mem_and_lt_one hβ1 hσ_pos hys_le
  dsimp only; set γ := contractionRate β σ ys; set ρ := terminalSlope L_ell γ σ ys uσ us lam
  have hαγ : α * γ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hα.1 hγ0, by simpa using mul_le_mul hα.2 hγ1.le hγ0 zero_le_one⟩
  have hR := rotatedCost_aux_le_mul_rho hβ1 hσ_pos hXconv hUconv hℓ_lip hreg hys_le huσ hα
  have halg : α * ρ + ρ * (α * γ) / (1 - γ) = ρ * α / (1 - γ) := by
    have hne : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ1.ne'; field_simp [hne]; ring
  exact (terminalCost_le_of_mem hαγ).trans
    ((add_le_add hR le_rfl).trans_eq (by rw [← EReal.coe_add, halg]))

/-- Lyapunov descent inequality for the terminal cost:
$\inf_{y^+} \{ R(y, y^+) + M(y^+) \} \le M(y)$ for all $y \in \mathbb{R}^m$. -/
theorem terminalCost_lyapunov_descent (hβ1 : β < 1) (hσ_pos : ∀ i, 0 < σ i)
    (hXconv : Convex ℝ X) (hUconv : Convex ℝ U)
    (hℓ_lip : ∀ p ∈ segment ℝ (ys, us) (σ, uσ), ∀ q ∈ segment ℝ (ys, us) (σ, uσ),
      |ℓ p - ℓ q| ≤ L_ell * stateControlDist p q)
    (hreg : IsRegularSteadyState Y σ Abar Bbar C X U W ℓ ys us lam) (hys_le : ys ≤ σ)
    (huσ : uσ ∈ feasibleControls Y σ Abar Bbar C X U W σ (β • σ)) (y : Fin m → ℝ) :
    let γ := contractionRate β σ ys
    let ρ := terminalSlope L_ell γ σ ys uσ us lam
    (⨅ yPlus : Fin m → ℝ,
      (rotatedCost Y σ Abar Bbar C X U W ℓ ys us lam y yPlus +
        terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ yPlus)) ≤
      terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ y := by
  dsimp only; rw [terminalCost_def]
  refine le_sInf fun _ ⟨α, hα, h⟩ ↦ h ▸ le_trans (iInf_le _ (ys + α • (σ - ys)))
    (add_le_add le_rfl (terminalCost_aux_le hβ1 hσ_pos hXconv hUconv hℓ_lip hreg hys_le huσ hα))

/-- Witness form of Lyapunov descent for the terminal cost: whenever $M(y) < \infty$, there exists
$y^+ \in \mathbb{R}^m$ with $R(y, y^+) + M(y^+) \le M(y)$. -/
theorem exists_rotatedCost_add_terminalCost_le (hβ1 : β < 1) (hσ_pos : ∀ i, 0 < σ i)
    (hXconv : Convex ℝ X) (hXcl : IsClosed X) (hUconv : Convex ℝ U) (hUcl : IsClosed U)
    (hℓ_strict : StrictConvexOn ℝ Set.univ ℓ)
    (hℓ_lip : ∀ p ∈ segment ℝ (ys, us) (σ, uσ), ∀ q ∈ segment ℝ (ys, us) (σ, uσ),
      |ℓ p - ℓ q| ≤ L_ell * stateControlDist p q)
    (hreg : IsRegularSteadyState Y σ Abar Bbar C X U W ℓ ys us lam) (hys_le : ys ≤ σ)
    (huσ : uσ ∈ feasibleControls Y σ Abar Bbar C X U W σ (β • σ)) {y : Fin m → ℝ}
    (hfin : terminalCost Y σ Abar Bbar C X U W ℓ ys us lam (contractionRate β σ ys)
      (terminalSlope L_ell (contractionRate β σ ys) σ ys uσ us lam) y < ⊤) :
    let γ := contractionRate β σ ys
    let ρ := terminalSlope L_ell γ σ ys uσ us lam
    ∃ yPlus : Fin m → ℝ,
      rotatedCost Y σ Abar Bbar C X U W ℓ ys us lam y yPlus +
        terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ yPlus ≤
      terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ y := by
  obtain ⟨_, hγ1, _, _⟩ := contractionRate_mem_and_lt_one hβ1 hσ_pos hys_le
  have hρ0 := terminalSlope_nonneg_of_segment_lip (lam := lam) hγ1.le hℓ_lip
  obtain ⟨αStar, hαStar, _, _, _, hM_eq⟩ := terminalCost_attained hXconv hXcl hUconv hUcl
    (continuous_of_strictConvexOn_univ hℓ_strict) hℓ_strict hreg hγ1 hρ0 hfin
  refine ⟨ys + αStar • (σ - ys), ?_⟩
  rw [hM_eq]
  exact add_le_add le_rfl
    (terminalCost_aux_le hβ1 hσ_pos hXconv hUconv hℓ_lip hreg hys_le huσ hαStar)

/-- Positive definiteness and Lyapunov descent of the terminal cost $M$: for a contractive template
(`IsContractiveTemplate`) with $\sigma > 0$, a regular steady state (`IsRegularSteadyState`) with
$y_{\mathrm{s}} \le \sigma$, a contractive reference control $u_\sigma$ at $(\sigma, \beta \sigma)$,
and a strictly convex stage cost $\ell$ that is $\ell_2$-Lipschitz on the segment between
$(y_{\mathrm{s}}, u_{\mathrm{s}})$ and $(\sigma, u_\sigma)$, the terminal cost $M$ is nonnegative,
vanishes if and only if $y = y_{\mathrm{s}}$, and satisfies Lyapunov descent in both infimum and
witness forms. -/
theorem terminalCost_isLyapunov
    (hC : IsContractiveTemplate Y σ Abar Bbar C X U W β) (hσ_pos : ∀ i, 0 < σ i)
    (hXconv : Convex ℝ X) (hXcl : IsClosed X) (hUconv : Convex ℝ U) (hUcl : IsClosed U)
    (hℓ_strict : StrictConvexOn ℝ Set.univ ℓ)
    (hℓ_lip : ∀ p ∈ segment ℝ (ys, us) (σ, uσ), ∀ q ∈ segment ℝ (ys, us) (σ, uσ),
      |ℓ p - ℓ q| ≤ L_ell * stateControlDist p q)
    (hreg : IsRegularSteadyState Y σ Abar Bbar C X U W ℓ ys us lam) (hys_le : ys ≤ σ)
    (huσ : uσ ∈ feasibleControls Y σ Abar Bbar C X U W σ (β • σ)) :
    let γ := contractionRate β σ ys
    let ρ := terminalSlope L_ell γ σ ys uσ us lam
    (∀ y, 0 ≤ terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ y) ∧
    (∀ y, terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ y = 0 ↔ y = ys) ∧
    (∀ y, (⨅ yPlus : Fin m → ℝ,
        (rotatedCost Y σ Abar Bbar C X U W ℓ ys us lam y yPlus +
          terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ yPlus)) ≤
        terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ y) ∧
    (∀ y, terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ y < ⊤ →
      ∃ yPlus : Fin m → ℝ,
        rotatedCost Y σ Abar Bbar C X U W ℓ ys us lam y yPlus +
          terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ yPlus ≤
        terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ y) := by
  obtain ⟨_, hγ1, _, _⟩ := contractionRate_mem_and_lt_one hC.beta_lt_one hσ_pos hys_le
  have hℓ_cont := continuous_of_strictConvexOn_univ hℓ_strict
  have hρ0 := terminalSlope_nonneg_of_segment_lip (lam := lam) hγ1.le hℓ_lip
  exact ⟨fun y ↦ terminalCost_nonneg hreg hγ1 hρ0 y,
    fun y ↦ terminalCost_eq_zero_iff hXconv hXcl hUconv hUcl hℓ_cont hℓ_strict hreg hγ1 hρ0 y,
    fun y ↦ terminalCost_lyapunov_descent hC.beta_lt_one hσ_pos hXconv hUconv hℓ_lip hreg hys_le
      huσ y,
    fun y hfin ↦ exists_rotatedCost_add_terminalCost_le hC.beta_lt_one hσ_pos hXconv hXcl hUconv
      hUcl hℓ_strict hℓ_lip hreg hys_le huσ hfin⟩

end LyapunovTheorem

end TerminalCostAndLyapunov

end Papers.arxiv_2208_12554
