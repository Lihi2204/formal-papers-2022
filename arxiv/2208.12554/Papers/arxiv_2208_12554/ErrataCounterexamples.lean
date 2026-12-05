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

public import Papers.arxiv_2208_12554.TubeMPCStability
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples to Unrepaired Source Claims

Constructs concrete counterexamples on genuine one-dimensional uncertain linear systems documenting
the three discrepancies catalogued in `README.md#formalization-notes`, together with shared 1D
interval template helpers reused by `Papers.arxiv_2208_12554.JointWitnesses`, all formalized
under standard Lean axioms.

## Main declarations

- `intervalTemplate`, `box1D`, `sqrtStageCost`: reusable 1D interval template matrix
  $Y = [1, -1]^\top$, 1D closed interval box $[a, b] \subseteq \mathbb{R}^1$, and strictly convex,
  globally $\sqrt{2}$-Lipschitz regularized stage cost.
- `errata_lemma_gamma_infeasible_without_pos_sigma`,
  `errata_lemma_gamma_ge_one_at_zero_sigma`: Errata 1 (`lem::gamma`, `eq::gamma`), showing that
  omitting $\sigma > 0$ allows the contraction-rate program to be infeasible (at
  $\sigma = (2, -1)$) or to attain $\gamma = 1$ (at $\sigma = (1, 0)$).
- `errata_rotatedCost_zero_off_diagonal`: Errata 2 (`eq::RDEF`), showing that the rotated
  cost-to-travel $R(y, y^+)$ can vanish at $(y_{\mathrm{s}}, y^+)$ with $y^+ \neq y_{\mathrm{s}}$.
- `errata_lyapunov_descent_fails_at_sigma_sigma`: Errata 3 (`thm::Lyapunov`), showing that
  computing $u_\sigma$ at $(\sigma, \sigma)$ instead of $(\sigma, \beta \sigma)$ strictly violates
  the Lyapunov descent inequality at $y = \sigma$.

## Source correspondence

Documents the exact edge cases for Lemma 2 (`lem::gamma`), rotated cost positive-definiteness
(`eq::RDEF`), and Theorem 3 (`thm::Lyapunov`) of Villanueva, Müller, and Houska,
*Configuration-Constrained Tube MPC*, `arXiv:2208.12554`.
-/

public section

namespace Papers.arxiv_2208_12554

open Matrix Set

section IntervalTemplate1D

/-- The one-dimensional interval template matrix $Y = [1, -1]^\top \in \mathbb{R}^{2 \times 1}$,
for which $P(Y, y) = [-y_1, y_0]$. -/
def intervalTemplate : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = (0 : Fin 2) then (1 : ℝ) else -1

theorem intervalTemplate_def :
    intervalTemplate = Matrix.of fun i (_ : Fin 1) ↦ if i = (0 : Fin 2) then (1 : ℝ) else -1 := by
  rfl

@[simp]
theorem intervalTemplate_apply (i : Fin 2) (j : Fin 1) :
    intervalTemplate i j = if i = (0 : Fin 2) then (1 : ℝ) else -1 := by rfl

/-- Closed one-dimensional box $\{x \in \mathbb{R}^1 \mid a \le x_0 \le b\}$. -/
def box1D (a b : ℝ) : Set (Fin 1 → ℝ) := {x | a ≤ x 0 ∧ x 0 ≤ b}

theorem box1D_def (a b : ℝ) : box1D a b = {x : Fin 1 → ℝ | a ≤ x 0 ∧ x 0 ≤ b} := by rfl

@[simp]
theorem mem_box1D_iff {a b : ℝ} {x : Fin 1 → ℝ} : x ∈ box1D a b ↔ a ≤ x 0 ∧ x 0 ≤ b := by rfl

theorem convex_box1D (a b : ℝ) : Convex ℝ (box1D a b) := by
  rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ s t hs ht hst
  rw [mem_box1D_iff]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have ha : s * a + t * a = a := by rw [← add_mul, hst, one_mul]
  have hb : s * b + t * b = b := by rw [← add_mul, hst, one_mul]
  exact ⟨by nlinarith, by nlinarith⟩

theorem isClosed_box1D (a b : ℝ) : IsClosed (box1D a b) :=
  isClosed_Icc.preimage (continuous_apply (0 : Fin 1))

theorem isCompact_box1D (a b : ℝ) : IsCompact (box1D a b) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_box1D a b) ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 1 → ℝ)]
  refine ⟨|a| + |b|, fun x ⟨hx1, hx2⟩ ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
  intro j; obtain rfl : j = 0 := Subsingleton.elim j 0; rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_abs_le a, abs_nonneg b], by linarith [le_abs_self b, abs_nonneg a]⟩

/-- First component of `intervalTemplate *ᵥ x` is `x 0`. -/
theorem intervalTemplate_mulVec_zero (x : Fin 1 → ℝ) :
    (intervalTemplate *ᵥ x) 0 = x 0 := by simp [Matrix.mulVec, dotProduct]

/-- Second component of `intervalTemplate *ᵥ x` is `-x 0`. -/
theorem intervalTemplate_mulVec_one (x : Fin 1 → ℝ) :
    (intervalTemplate *ᵥ x) 1 = -x 0 := by simp [Matrix.mulVec, dotProduct]

/-- Membership characterization for the 1D interval polyhedron $P(Y, y) = [-y_1, y_0]$. -/
theorem mem_halfspacePolyhedron_intervalTemplate_iff {y : Fin 2 → ℝ} {x : Fin 1 → ℝ} :
    x ∈ intervalTemplate.halfspacePolyhedron y ↔ -y 1 ≤ x 0 ∧ x 0 ≤ y 0 := by
  rw [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Fin.forall_fin_two,
    intervalTemplate_mulVec_zero, intervalTemplate_mulVec_one]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linarith, h0⟩, fun ⟨h1, h0⟩ ↦ ⟨h0, by linarith⟩⟩

private lemma isBounded_halfspacePolyhedron_intervalTemplate (y : Fin 2 → ℝ) :
    Bornology.IsBounded (intervalTemplate.halfspacePolyhedron y) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 1 → ℝ)]
  refine ⟨|y 0| + |y 1|, fun x hx ↦ ?_⟩
  obtain ⟨h1, h0⟩ := mem_halfspacePolyhedron_intervalTemplate_iff.mp hx
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
  intro j; obtain rfl : j = 0 := Subsingleton.elim j 0; rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [le_abs_self (y 1), abs_nonneg (y 0)],
    by linarith [le_abs_self (y 0), abs_nonneg (y 1)]⟩

private lemma submatrixRows_intervalTemplate_rank_eq_card (I : Finset (Fin 2))
    (hcard : I.card ≤ 1) : (submatrixRows intervalTemplate I).rank = I.card := by
  have hinj : Function.Injective (submatrixRows intervalTemplate I)ᵀ.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have h0 : ((submatrixRows intervalTemplate I)ᵀ *ᵥ c) 0 = 0 := congrFun hc 0
    rw [Matrix.mulVec, dotProduct] at h0
    ext ⟨i, hi⟩; simp only [Pi.zero_apply]
    have hsub : I = {i} := by
      have h1 : ({i} : Finset (Fin 2)) ⊆ I := Finset.singleton_subset_iff.mpr hi
      have hcard_eq : ({i} : Finset (Fin 2)).card = I.card :=
        le_antisymm (Finset.card_le_card h1) (by simpa using hcard)
      exact (Finset.eq_of_subset_of_card_le h1 hcard_eq.ge).symm
    have hsingle : ∀ j : {k // k ∈ I}, j = ⟨i, hi⟩ := fun ⟨k, hk⟩ ↦ by
      subst hsub; exact Subtype.ext (Finset.mem_singleton.mp hk)
    rw [Fintype.sum_eq_single ⟨i, hi⟩ (fun j hj ↦ absurd (hsingle j) hj)] at h0
    simp only [Matrix.transpose_apply, submatrixRows_apply, intervalTemplate_apply] at h0
    by_cases hi0 : i = 0
    · simp only [hi0, ↓reduceIte, one_mul] at h0; simpa [hi0] using h0
    · simp only [hi0, ↓reduceIte, neg_mul, one_mul, neg_eq_zero] at h0; exact h0
  calc
    (submatrixRows intervalTemplate I).rank = (submatrixRows intervalTemplate I)ᵀ.rank :=
      (Matrix.rank_transpose _).symm
    _ = Module.finrank ℝ (LinearMap.range (submatrixRows intervalTemplate I)ᵀ.mulVecLin) := rfl
    _ = Module.finrank ℝ ({i // i ∈ I} → ℝ) := LinearMap.finrank_range_of_inj hinj
    _ = Fintype.card {i // i ∈ I} := Module.finrank_pi ℝ
    _ = I.card := Fintype.card_coe I

/-- Any non-degenerate 1D interval template ($\sigma_0 + \sigma_1 > 0$) is entirely simple. -/
theorem isEntirelySimple_intervalTemplate {σ : Fin 2 → ℝ} (hpos : 0 < σ 0 + σ 1) :
    IsEntirelySimple intervalTemplate σ := by
  rw [isEntirelySimple_iff]
  intro I ⟨x, hx⟩
  by_cases hcard : I.card ≤ 1
  · exact submatrixRows_intervalTemplate_rank_eq_card I hcard
  · exfalso
    have hle2 : I.card ≤ 2 := by simpa using Finset.card_le_univ I
    have hIuniv : I = Finset.univ := Finset.eq_univ_of_card I (by simp; omega)
    obtain ⟨_, hact⟩ := mem_face_iff_eq.mp hx
    have h0 := hact 0 (by simp [hIuniv]); have h1 := hact 1 (by simp [hIuniv])
    rw [intervalTemplate_mulVec_zero] at h0; rw [intervalTemplate_mulVec_one] at h1; linarith

/-- The vertex index set of a non-degenerate 1D interval template consists of `{0}` and `{1}`. -/
theorem mem_vertexIndexSet_intervalTemplate_iff {σ : Fin 2 → ℝ} (hpos : 0 < σ 0 + σ 1)
    {I : Finset (Fin 2)} : I ∈ vertexIndexSet intervalTemplate σ ↔ I = {0} ∨ I = {1} := by
  rw [mem_vertexIndexSet_iff]
  constructor
  · rintro ⟨hcard, _⟩
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · refine ⟨Finset.card_singleton 0, fun _ ↦ σ 0, mem_face_iff_eq.mpr ⟨?_, ?_⟩⟩
      · exact Matrix.mem_halfspacePolyhedron_iff.mp
          (mem_halfspacePolyhedron_intervalTemplate_iff.mpr ⟨by linarith, le_rfl⟩)
      · intro i hi; rw [Finset.mem_singleton.mp hi, intervalTemplate_mulVec_zero]
    · refine ⟨Finset.card_singleton 1, fun _ ↦ -σ 1, mem_face_iff_eq.mpr ⟨?_, ?_⟩⟩
      · exact Matrix.mem_halfspacePolyhedron_iff.mp
          (mem_halfspacePolyhedron_intervalTemplate_iff.mpr ⟨le_rfl, by linarith⟩)
      · intro i hi; rw [Finset.mem_singleton.mp hi, intervalTemplate_mulVec_one]; ring

/-- Vertex map $V_{\{0\}} y = y_0$ for the 1D interval template. -/
theorem vertexMatrix_intervalTemplate_zero_mulVec (y : Fin 2 → ℝ) :
    vertexMatrix intervalTemplate {0} *ᵥ y = fun _ ↦ y 0 :=
  (unique_eq_vertexMatrix_mulVec (Finset.card_singleton 0)
    (submatrixRows_intervalTemplate_rank_eq_card {0} (by simp)) (x := fun _ ↦ y 0) (y := y)
    fun i hi ↦ by rw [Finset.mem_singleton.mp hi, intervalTemplate_mulVec_zero]).symm

/-- Vertex map $V_{\{1\}} y = -y_1$ for the 1D interval template. -/
theorem vertexMatrix_intervalTemplate_one_mulVec (y : Fin 2 → ℝ) :
    vertexMatrix intervalTemplate {1} *ᵥ y = fun _ ↦ -y 1 :=
  (unique_eq_vertexMatrix_mulVec (Finset.card_singleton 1)
    (submatrixRows_intervalTemplate_rank_eq_card {1} (by simp)) (x := fun _ ↦ -y 1) (y := y)
    fun i hi ↦ by rw [Finset.mem_singleton.mp hi, intervalTemplate_mulVec_one]; ring).symm

/-- Configuration domain characterization for the 1D interval template: $y_0 + y_1 \ge 0$. -/
theorem mem_configDomain_intervalTemplate_iff {σ : Fin 2 → ℝ} (hpos : 0 < σ 0 + σ 1)
    {y : Fin 2 → ℝ} :
    y ∈ configDomain intervalTemplate (vertexIndexSet intervalTemplate σ) ↔ 0 ≤ y 0 + y 1 := by
  rw [mem_vertexConfigDomain_iff (isEntirelySimple_intervalTemplate hpos)]
  constructor
  · intro h
    have h0 := h {0} ((mem_vertexIndexSet_intervalTemplate_iff hpos).mpr (Or.inl rfl))
    rw [vertexMatrix_intervalTemplate_zero_mulVec,
      mem_halfspacePolyhedron_intervalTemplate_iff] at h0
    linarith
  · intro hsum I hI
    rcases (mem_vertexIndexSet_intervalTemplate_iff hpos).mp hI with rfl | rfl
    · rw [vertexMatrix_intervalTemplate_zero_mulVec, mem_halfspacePolyhedron_intervalTemplate_iff]
      exact ⟨by linarith, le_rfl⟩
    · rw [vertexMatrix_intervalTemplate_one_mulVec, mem_halfspacePolyhedron_intervalTemplate_iff]
      exact ⟨le_rfl, by linarith⟩

/-- Membership of both vertices of `intervalTemplate` in `box1D a b`. -/
theorem intervalTemplate_vertices_mem_box1D {σ y : Fin 2 → ℝ} {a b : ℝ}
    (hpos : 0 < σ 0 + σ 1) (h0a : a ≤ y 0) (h0b : y 0 ≤ b) (h1a : a ≤ -y 1) (h1b : -y 1 ≤ b) :
    ∀ I : {I // I ∈ vertexIndexSet intervalTemplate σ},
      vertexMatrix intervalTemplate I.1 *ᵥ y ∈ box1D a b := fun ⟨I, hI⟩ ↦ by
  rcases (mem_vertexIndexSet_intervalTemplate_iff hpos).mp hI with rfl | rfl
  · rw [vertexMatrix_intervalTemplate_zero_mulVec, mem_box1D_iff]; exact ⟨h0a, h0b⟩
  · rw [vertexMatrix_intervalTemplate_one_mulVec, mem_box1D_iff]; exact ⟨h1a, h1b⟩

/-- Expansion of a sum over the two vertices of `intervalTemplate`. -/
theorem sum_vertexIndexSet_intervalTemplate {σ : Fin 2 → ℝ} (hpos : 0 < σ 0 + σ 1)
    [Fintype {I // I ∈ vertexIndexSet intervalTemplate σ}]
    (f : {I // I ∈ vertexIndexSet intervalTemplate σ} → ℝ) :
    ∑ I, f I =
      f ⟨{0}, (mem_vertexIndexSet_intervalTemplate_iff hpos).mpr (Or.inl rfl)⟩ +
        f ⟨{1}, (mem_vertexIndexSet_intervalTemplate_iff hpos).mpr (Or.inr rfl)⟩ := by
  classical
  let v0 : {I // I ∈ vertexIndexSet intervalTemplate σ} :=
    ⟨{0}, (mem_vertexIndexSet_intervalTemplate_iff hpos).mpr (Or.inl rfl)⟩
  let v1 : {I // I ∈ vertexIndexSet intervalTemplate σ} :=
    ⟨{1}, (mem_vertexIndexSet_intervalTemplate_iff hpos).mpr (Or.inr rfl)⟩
  have hne : v0 ≠ v1 := fun heq ↦ by
    have hset : ({0} : Finset (Fin 2)) = {1} := congrArg Subtype.val heq
    have hmem : (0 : Fin 2) ∈ ({1} : Finset (Fin 2)) := hset ▸ Finset.mem_singleton_self 0
    simp at hmem
  have huniv :
      (Finset.univ : Finset {I // I ∈ vertexIndexSet intervalTemplate σ}) = {v0, v1} := by
    ext ⟨I, hI⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases (mem_vertexIndexSet_intervalTemplate_iff hpos).mp hI with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  rw [huniv, Finset.sum_pair hne]

/-- Characterization of a single-vertex matrix polytope (`Fin 1`). -/
theorem matrixPolytope_fin_one_iff {nx nu : ℕ}
    (Abar : Fin 1 → Matrix (Fin nx) (Fin nx) ℝ) (Bbar : Fin 1 → Matrix (Fin nx) (Fin nu) ℝ)
    (AB : Matrix (Fin nx) (Fin nx) ℝ × Matrix (Fin nx) (Fin nu) ℝ) :
    AB ∈ matrixPolytope Abar Bbar ↔ AB = (Abar 0, Bbar 0) := by
  rw [matrixPolytope_def]
  have hrange : Set.range (fun j : Fin 1 ↦ (Abar j, Bbar j)) = {(Abar 0, Bbar 0)} := by
    ext p; simp [Fin.exists_fin_one, eq_comm]
  rw [hrange, convexHull_singleton, Set.mem_singleton_iff]

private lemma disturbanceBound_zero_singleton {m nx nw : ℕ} (Y : Matrix (Fin m) (Fin nx) ℝ) :
    disturbanceBound Y (0 : Matrix (Fin nx) (Fin nw) ℝ) {(0 : Fin nw → ℝ)} = 0 := by
  ext i; rw [disturbanceBound_apply]; simp [Matrix.zero_mulVec, Matrix.mulVec_zero]

/-- Constructor for `IsContractiveTemplate` on the 1D interval template with a single-vertex
dynamics polytope. -/
theorem isContractiveTemplate_intervalTemplate
    {Abar Bbar : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ} {C : Matrix (Fin 1) (Fin 1) ℝ}
    {σ : Fin 2 → ℝ} {X U W : Set (Fin 1 → ℝ)} {β : ℝ}
    (hpos : 0 < σ 0 + σ 1) (hne : ∃ x : Fin 1 → ℝ, -σ 1 ≤ x 0 ∧ x 0 ≤ σ 0)
    (hX : ∀ x : Fin 1 → ℝ, -σ 1 ≤ x 0 → x 0 ≤ σ 0 → x ∈ X) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hstep : ∀ x : Fin 1 → ℝ, -σ 1 ≤ x 0 → x 0 ≤ σ 0 →
      ∃ u ∈ U, ∀ w ∈ W, ∃ z : Fin 1 → ℝ, (-σ 1 ≤ z 0 ∧ z 0 ≤ σ 0) ∧
        β • z = Abar 0 *ᵥ x + Bbar 0 *ᵥ u + C *ᵥ w) :
    IsContractiveTemplate intervalTemplate σ Abar Bbar C X U W β :=
  { nonempty := let ⟨x, hx⟩ := hne; ⟨x, mem_halfspacePolyhedron_intervalTemplate_iff.mpr hx⟩
    isBounded := isBounded_halfspacePolyhedron_intervalTemplate σ
    isEntirelySimple := isEntirelySimple_intervalTemplate hpos
    subset_state := fun x hx ↦
      let ⟨h1, h0⟩ := mem_halfspacePolyhedron_intervalTemplate_iff.mp hx; hX x h1 h0
    beta_nonneg := hβ0
    beta_lt_one := hβ1
    contractive := by
      rw [mem_setPropagationMap_iff]
      intro x hx
      obtain ⟨h1, h0⟩ := mem_halfspacePolyhedron_intervalTemplate_iff.mp hx
      obtain ⟨u, huU, hu⟩ := hstep x h1 h0
      refine ⟨u, huU, fun AB hAB w hw ↦ ?_⟩
      rw [matrixPolytope_fin_one_iff] at hAB; subst hAB
      obtain ⟨z, hz, hzeq⟩ := hu w hw
      exact ⟨z, mem_halfspacePolyhedron_intervalTemplate_iff.mpr hz, hzeq⟩ }

end IntervalTemplate1D

section SqrtStageCost

private lemma strictConvexOn_sqrt_one_add_sq {ι : Type*} [Fintype ι] :
    StrictConvexOn ℝ Set.univ (fun v : ι → ℝ ↦ Real.sqrt (1 + ∑ i, (v i) ^ 2)) := by
  refine ⟨convex_univ, fun v _ w _ hne a b ha hb hab ↦ ?_⟩
  have hsum_v : 0 ≤ ∑ i, (v i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_w : 0 ≤ ∑ i, (w i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hv_pos : 0 < 1 + ∑ i, (v i) ^ 2 := by linarith
  have hw_pos : 0 < 1 + ∑ i, (w i) ^ 2 := by linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w
  have hdiff_pos : 0 < ∑ i, (v i - w i) ^ 2 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀)⟩
  have hdot_lt : 1 + ∑ i, v i * w i <
      Real.sqrt (1 + ∑ i, (v i) ^ 2) * Real.sqrt (1 + ∑ i, (w i) ^ 2) := by
    by_cases hnonpos : 1 + ∑ i, v i * w i ≤ 0
    · exact lt_of_le_of_lt hnonpos (mul_pos (Real.sqrt_pos.mpr hv_pos) (Real.sqrt_pos.mpr hw_pos))
    · push Not at hnonpos
      rw [← Real.sqrt_mul hv_pos.le, Real.lt_sqrt hnonpos.le]
      have hdiff_eq : ∑ i, (v i - w i) ^ 2 =
          ∑ i, (v i) ^ 2 - 2 * ∑ i, v i * w i + ∑ i, (w i) ^ 2 := by
        have hterm : ∀ i : ι, (v i - w i) ^ 2 = (v i) ^ 2 - 2 * (v i * w i) + (w i) ^ 2 :=
          fun i ↦ by ring
        simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      nlinarith
  have hrhs_pos : 0 < a * Real.sqrt (1 + ∑ i, (v i) ^ 2) + b * Real.sqrt (1 + ∑ i, (w i) ^ 2) :=
    add_pos (mul_pos ha (Real.sqrt_pos.mpr hv_pos)) (mul_pos hb (Real.sqrt_pos.mpr hw_pos))
  simp only [smul_eq_mul]; rw [Real.sqrt_lt' hrhs_pos]
  have hexp : ∑ i, ((a • v + b • w) i) ^ 2 =
      a ^ 2 * ∑ i, (v i) ^ 2 + 2 * a * b * ∑ i, v i * w i + b ^ 2 * ∑ i, (w i) ^ 2 := by
    have hterm : ∀ i : ι, ((a • v + b • w) i) ^ 2 =
        a ^ 2 * (v i) ^ 2 + (2 * a * b) * (v i * w i) + b ^ 2 * (w i) ^ 2 := fun i ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp]
  have hsq_v := Real.sq_sqrt hv_pos.le; have hsq_w := Real.sq_sqrt hw_pos.le
  have h1 : (a + b) ^ 2 = 1 := by rw [hab]; norm_num
  have hmul_ab : 0 < 2 * a * b := by positivity
  nlinarith

private lemma abs_sub_sqrt_one_add_sq_le {ι : Type*} [Fintype ι] (v w : ι → ℝ) :
    |Real.sqrt (1 + ∑ i, (v i) ^ 2) - Real.sqrt (1 + ∑ i, (w i) ^ 2)| ≤
      Real.sqrt (∑ i, (v i - w i) ^ 2) := by
  have hstep : ∀ x z : ι → ℝ,
      Real.sqrt (1 + ∑ i, (x i) ^ 2) - Real.sqrt (1 + ∑ i, (z i) ^ 2) ≤
        Real.sqrt (∑ i, (x i - z i) ^ 2) := fun x z ↦ by
    have hsum_z : 0 ≤ ∑ i, (z i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsum_d : 0 ≤ ∑ i, (x i - z i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z (fun i ↦ x i - z i)
    have hdot_le : ∑ i, z i * (x i - z i) ≤
        Real.sqrt (1 + ∑ i, (z i) ^ 2) * Real.sqrt (∑ i, (x i - z i) ^ 2) := by
      rw [← Real.sqrt_mul (by linarith)]
      refine (le_abs_self _).trans ?_
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
    have hexp : ∑ i, (x i) ^ 2 =
        ∑ i, (z i) ^ 2 + 2 * ∑ i, z i * (x i - z i) + ∑ i, (x i - z i) ^ 2 := by
      have hterm : ∀ i : ι, (x i) ^ 2 =
          (z i) ^ 2 + 2 * (z i * (x i - z i)) + (x i - z i) ^ 2 := fun i ↦ by ring
      simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hle : Real.sqrt (1 + ∑ i, (x i) ^ 2) ≤
        Real.sqrt (1 + ∑ i, (z i) ^ 2) + Real.sqrt (∑ i, (x i - z i) ^ 2) := by
      rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), hexp]
      have h1 := Real.sq_sqrt (by linarith : 0 ≤ 1 + ∑ i, (z i) ^ 2)
      have h2 := Real.sq_sqrt hsum_d
      nlinarith
    linarith
  rw [abs_sub_le_iff]
  have hsymm : ∑ i, (w i - v i) ^ 2 = ∑ i, (v i - w i) ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  exact ⟨hstep v w, by simpa only [hsymm] using hstep w v⟩

/-- Strictly convex, globally $\sqrt{2}$-Lipschitz smooth stage cost centered at
$(y_{\mathrm{s}}, u_{\mathrm{s}})$:
$\ell(y, u) = \sqrt{1 + \|y - y_{\mathrm{s}}\|_2^2} + \sqrt{1 + \|u - u_{\mathrm{s}}\|_2^2}$. -/
noncomputable def sqrtStageCost {m nx nu : ℕ} (Y : Matrix (Fin m) (Fin nx) ℝ) (σ : Fin m → ℝ)
    (ys : Fin m → ℝ) (us : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ)
    (p : (Fin m → ℝ) × ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ)) : ℝ :=
  let _ : Fintype {I // I ∈ vertexIndexSet Y σ} := Fintype.ofFinite _
  Real.sqrt (1 + ∑ i, (p.1 i - ys i) ^ 2) +
    Real.sqrt (1 + ∑ I, ∑ j, (p.2 I j - us I j) ^ 2)

theorem sqrtStageCost_def {m nx nu : ℕ} (Y : Matrix (Fin m) (Fin nx) ℝ) (σ : Fin m → ℝ)
    (ys : Fin m → ℝ) (us : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ)
    (p : (Fin m → ℝ) × ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ)) :
    sqrtStageCost Y σ ys us p =
      let _ : Fintype {I // I ∈ vertexIndexSet Y σ} := Fintype.ofFinite _
      Real.sqrt (1 + ∑ i, (p.1 i - ys i) ^ 2) +
        Real.sqrt (1 + ∑ I, ∑ j, (p.2 I j - us I j) ^ 2) := by rfl

theorem sqrtStageCost_eq {m nx nu : ℕ} (Y : Matrix (Fin m) (Fin nx) ℝ) (σ : Fin m → ℝ)
    [Fintype {I // I ∈ vertexIndexSet Y σ}]
    (ys : Fin m → ℝ) (us : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ)
    (p : (Fin m → ℝ) × ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ)) :
    sqrtStageCost Y σ ys us p =
      Real.sqrt (1 + ∑ i, (p.1 i - ys i) ^ 2) +
        Real.sqrt (1 + ∑ I, ∑ j, (p.2 I j - us I j) ^ 2) := by
  rw [sqrtStageCost_def]
  have h := Subsingleton.elim (Fintype.ofFinite {I // I ∈ vertexIndexSet Y σ}) ‹_›; subst h; rfl

theorem sqrtStageCost_self {m nx nu : ℕ} (Y : Matrix (Fin m) (Fin nx) ℝ) (σ : Fin m → ℝ)
    (ys : Fin m → ℝ) (us : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) :
    sqrtStageCost Y σ ys us (ys, us) = 2 := by
  have _ : Fintype {I // I ∈ vertexIndexSet Y σ} := Fintype.ofFinite _
  rw [sqrtStageCost_eq]; norm_num

theorem two_le_sqrtStageCost {m nx nu : ℕ} (Y : Matrix (Fin m) (Fin nx) ℝ) (σ : Fin m → ℝ)
    (ys : Fin m → ℝ) (us : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ)
    (p : (Fin m → ℝ) × ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ)) :
    2 ≤ sqrtStageCost Y σ ys us p := by
  have _ : Fintype {I // I ∈ vertexIndexSet Y σ} := Fintype.ofFinite _
  rw [sqrtStageCost_eq]
  have hnn1 : 0 ≤ ∑ i, (p.1 i - ys i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnn2 : 0 ≤ ∑ I, ∑ j, (p.2 I j - us I j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1 : 1 ≤ Real.sqrt (1 + ∑ i, (p.1 i - ys i) ^ 2) := Real.one_le_sqrt.mpr (by linarith)
  have h2 : 1 ≤ Real.sqrt (1 + ∑ I, ∑ j, (p.2 I j - us I j) ^ 2) :=
    Real.one_le_sqrt.mpr (by linarith)
  linarith

theorem sqrtStageCost_eq_two_iff {m nx nu : ℕ} (Y : Matrix (Fin m) (Fin nx) ℝ) (σ : Fin m → ℝ)
    (ys : Fin m → ℝ) (us : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ)
    (p : (Fin m → ℝ) × ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ)) :
    sqrtStageCost Y σ ys us p = 2 ↔ p = (ys, us) := by
  have _ : Fintype {I // I ∈ vertexIndexSet Y σ} := Fintype.ofFinite _
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ sqrtStageCost_self Y σ ys us⟩
  rw [sqrtStageCost_eq] at heq
  have hnn1 : 0 ≤ ∑ i, (p.1 i - ys i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnn2 : 0 ≤ ∑ I, ∑ j, (p.2 I j - us I j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1 : 1 ≤ Real.sqrt (1 + ∑ i, (p.1 i - ys i) ^ 2) := Real.one_le_sqrt.mpr (by linarith)
  have h2 : 1 ≤ Real.sqrt (1 + ∑ I, ∑ j, (p.2 I j - us I j) ^ 2) :=
    Real.one_le_sqrt.mpr (by linarith)
  have hz1 : ∑ i, (p.1 i - ys i) ^ 2 = 0 := by
    have hsq := congrArg (· ^ 2) (by linarith : Real.sqrt (1 + ∑ i, (p.1 i - ys i) ^ 2) = 1)
    rw [Real.sq_sqrt (by linarith), one_pow] at hsq; linarith
  have hz2 : ∑ I, ∑ j, (p.2 I j - us I j) ^ 2 = 0 := by
    have hsq := congrArg (· ^ 2)
      (by linarith : Real.sqrt (1 + ∑ I, ∑ j, (p.2 I j - us I j) ^ 2) = 1)
    rw [Real.sq_sqrt (by linarith), one_pow] at hsq; linarith
  refine Prod.ext (funext fun i ↦ ?_) (funext fun I ↦ funext fun j ↦ ?_)
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (p.1 k - ys k)).mp hz1 i
        (Finset.mem_univ i)))
  · have hI := (Finset.sum_eq_zero_iff_of_nonneg fun K _ ↦
      Finset.sum_nonneg fun k _ ↦ sq_nonneg (p.2 K k - us K k)).mp hz2 I (Finset.mem_univ I)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (p.2 I k - us I k)).mp hI j
        (Finset.mem_univ j)))

/-- Strict convexity of `sqrtStageCost` on $\mathbb{R}^m \times (\mathbb{R}^{n_u})^{\mathcal{V}}$.
-/
theorem strictConvexOn_sqrtStageCost {m nx nu : ℕ} (Y : Matrix (Fin m) (Fin nx) ℝ) (σ : Fin m → ℝ)
    (ys : Fin m → ℝ) (us : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) :
    StrictConvexOn ℝ Set.univ (sqrtStageCost Y σ ys us) := by
  have _ : Fintype {I // I ∈ vertexIndexSet Y σ} := Fintype.ofFinite _
  refine ⟨convex_univ, fun p₁ _ p₂ _ hne a b ha hb hab ↦ ?_⟩
  let fy : (Fin m → ℝ) → ℝ := fun v ↦ Real.sqrt (1 + ∑ i, (v i) ^ 2)
  let fu : ({I // I ∈ vertexIndexSet Y σ} × Fin nu → ℝ) → ℝ :=
    fun v ↦ Real.sqrt (1 + ∑ k, (v k) ^ 2)
  have hfy : StrictConvexOn ℝ Set.univ fy := strictConvexOn_sqrt_one_add_sq
  have hfu : StrictConvexOn ℝ Set.univ fu := strictConvexOn_sqrt_one_add_sq
  let y₁ := p₁.1 - ys; let y₂ := p₂.1 - ys
  let u₁ : {I // I ∈ vertexIndexSet Y σ} × Fin nu → ℝ := fun k ↦ p₁.2 k.1 k.2 - us k.1 k.2
  let u₂ : {I // I ∈ vertexIndexSet Y σ} × Fin nu → ℝ := fun k ↦ p₂.2 k.1 k.2 - us k.1 k.2
  have hcomb_y : (a • p₁ + b • p₂).1 - ys = a • y₁ + b • y₂ := by
    ext i; simp only [y₁, y₂, Prod.fst_add, Prod.smul_fst, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    have : (a + b) * ys i = ys i := by rw [hab, one_mul]
    linarith
  have hcomb_u : (fun k : {I // I ∈ vertexIndexSet Y σ} × Fin nu ↦
      (a • p₁ + b • p₂).2 k.1 k.2 - us k.1 k.2) = a • u₁ + b • u₂ := by
    ext ⟨I, j⟩
    simp only [u₁, u₂, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : (a + b) * us I j = us I j := by rw [hab, one_mul]
    linarith
  have hval : ∀ (p : (Fin m → ℝ) × ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ)),
      sqrtStageCost Y σ ys us p =
        fy (p.1 - ys) + fu (fun k ↦ p.2 k.1 k.2 - us k.1 k.2) := fun p ↦ by
    rw [sqrtStageCost_eq]; simp only [fy, fu, Pi.sub_apply, Fintype.sum_prod_type]
  rw [hval (a • p₁ + b • p₂), hval p₁, hval p₂, hcomb_y, hcomb_u]
  change fy (a • y₁ + b • y₂) + fu (a • u₁ + b • u₂) <
    a * (fy y₁ + fu u₁) + b * (fy y₂ + fu u₂)
  have hcy := hfy.convexOn.2 (Set.mem_univ y₁) (Set.mem_univ y₂) ha.le hb.le hab
  have hcu := hfu.convexOn.2 (Set.mem_univ u₁) (Set.mem_univ u₂) ha.le hb.le hab
  simp only [smul_eq_mul] at hcy hcu
  by_cases hyne : y₁ ≠ y₂
  · have hsy := hfy.2 (Set.mem_univ y₁) (Set.mem_univ y₂) hyne ha hb hab
    simp only [smul_eq_mul] at hsy; linarith
  · push Not at hyne
    have hune : u₁ ≠ u₂ := fun hueq ↦ hne <| Prod.ext (sub_left_inj.mp hyne)
      (funext fun I ↦ funext fun j ↦ sub_left_inj.mp (congrFun hueq (I, j)))
    have hsu := hfu.2 (Set.mem_univ u₁) (Set.mem_univ u₂) hune ha hb hab
    simp only [smul_eq_mul] at hsu; linarith

/-- Global $\sqrt{2}$-Lipschitz bound of `sqrtStageCost` with respect to `stateControlDist`. -/
theorem sqrtStageCost_lip {m nx nu : ℕ} (Y : Matrix (Fin m) (Fin nx) ℝ) (σ : Fin m → ℝ)
    (ys : Fin m → ℝ) (us : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ)
    (y₁ : Fin m → ℝ) (u₁ : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ)
    (y₂ : Fin m → ℝ) (u₂ : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) :
    |sqrtStageCost Y σ ys us (y₁, u₁) - sqrtStageCost Y σ ys us (y₂, u₂)| ≤
      Real.sqrt 2 * stateControlDist (y₁, u₁) (y₂, u₂) := by
  have _ : Fintype {I // I ∈ vertexIndexSet Y σ} := Fintype.ofFinite _
  rw [sqrtStageCost_eq, sqrtStageCost_eq, stateControlDist_eq Y σ]
  set A := ∑ i, (y₁ i - y₂ i) ^ 2; set B := ∑ I, ∑ j, (u₁ I j - u₂ I j) ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1 : |Real.sqrt (1 + ∑ i, (y₁ i - ys i) ^ 2) - Real.sqrt (1 + ∑ i, (y₂ i - ys i) ^ 2)| ≤
      Real.sqrt A := by
    simpa only [sub_sub_sub_cancel_right] using
      abs_sub_sqrt_one_add_sq_le (fun i ↦ y₁ i - ys i) (fun i ↦ y₂ i - ys i)
  have h2 : |Real.sqrt (1 + ∑ I, ∑ j, (u₁ I j - us I j) ^ 2) -
      Real.sqrt (1 + ∑ I, ∑ j, (u₂ I j - us I j) ^ 2)| ≤ Real.sqrt B := by
    simpa only [Fintype.sum_prod_type, sub_sub_sub_cancel_right] using
      abs_sub_sqrt_one_add_sq_le
        (fun k : {I // I ∈ vertexIndexSet Y σ} × Fin nu ↦ u₁ k.1 k.2 - us k.1 k.2)
        (fun k : {I // I ∈ vertexIndexSet Y σ} × Fin nu ↦ u₂ k.1 k.2 - us k.1 k.2)
  have htri : |(Real.sqrt (1 + ∑ i, (y₁ i - ys i) ^ 2) +
        Real.sqrt (1 + ∑ I, ∑ j, (u₁ I j - us I j) ^ 2)) -
      (Real.sqrt (1 + ∑ i, (y₂ i - ys i) ^ 2) +
        Real.sqrt (1 + ∑ I, ∑ j, (u₂ I j - us I j) ^ 2))| ≤ Real.sqrt A + Real.sqrt B := by
    have heq : (Real.sqrt (1 + ∑ i, (y₁ i - ys i) ^ 2) +
          Real.sqrt (1 + ∑ I, ∑ j, (u₁ I j - us I j) ^ 2)) -
        (Real.sqrt (1 + ∑ i, (y₂ i - ys i) ^ 2) +
          Real.sqrt (1 + ∑ I, ∑ j, (u₂ I j - us I j) ^ 2)) =
      (Real.sqrt (1 + ∑ i, (y₁ i - ys i) ^ 2) - Real.sqrt (1 + ∑ i, (y₂ i - ys i) ^ 2)) +
      (Real.sqrt (1 + ∑ I, ∑ j, (u₁ I j - us I j) ^ 2) -
        Real.sqrt (1 + ∑ I, ∑ j, (u₂ I j - us I j) ^ 2)) := by ring
    rw [heq]; exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hcs2 : Real.sqrt A + Real.sqrt B ≤ Real.sqrt 2 * Real.sqrt (A + B) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.le_sqrt (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by linarith)]
    have hsqA := Real.sq_sqrt hA; have hsqB := Real.sq_sqrt hB
    nlinarith [sq_nonneg (Real.sqrt A - Real.sqrt B)]
  exact htri.trans hcs2

/-- Any steady-state feasible pair $(y_{\mathrm{s}}, u_{\mathrm{s}})$ is a regular steady state
with zero dual multiplier for `sqrtStageCost`. -/
theorem isRegularSteadyState_sqrtStageCost {m nx nu nw l : ℕ}
    {Y : Matrix (Fin m) (Fin nx) ℝ} {σ : Fin m → ℝ}
    {Abar : Fin l → Matrix (Fin nx) (Fin nx) ℝ} {Bbar : Fin l → Matrix (Fin nx) (Fin nu) ℝ}
    {C : Matrix (Fin nx) (Fin nw) ℝ} {X : Set (Fin nx → ℝ)} {U : Set (Fin nu → ℝ)}
    {W : Set (Fin nw → ℝ)} {ys : Fin m → ℝ} {us : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ}
    (hfeas : us ∈ feasibleControls Y σ Abar Bbar C X U W ys ys) :
    IsRegularSteadyState Y σ Abar Bbar C X U W (sqrtStageCost Y σ ys us) ys us 0 :=
  { feasible := hfeas
    steady_min := fun y u _ ↦ by
      rw [sqrtStageCost_self]; exact two_le_sqrtStageCost Y σ ys us (y, u)
    steady_unique := fun y u _ heq ↦ by
      rw [sqrtStageCost_self] at heq
      exact congrArg Prod.fst ((sqrtStageCost_eq_two_iff Y σ ys us (y, u)).mp heq)
    strong_duality := fun y yPlus u _ ↦ by
      rw [zero_dotProduct, add_zero, sqrtStageCost_self]
      exact two_le_sqrtStageCost Y σ ys us (y, u) }

end SqrtStageCost

section Errata1LemmaGamma

/-- Without componentwise $\sigma > 0$, a contractive template with $y_{\mathrm{s}} \le \sigma$
and $(y_{\mathrm{s}}, y_{\mathrm{s}}) \in \mathcal{F}$ exists for $Y = [1, -1]^\top$,
$\overline A = 0$, $\overline B = 1$, $C = 0$, $\mathbb{X} = \mathbb{U} = [0, 2]$,
$\mathbb{W} = \{0\}$, $\sigma = (2, -1)^\top$, $y_{\mathrm{s}} = (1, -1)^\top$, $\beta = 1/2$,
for which the contraction-rate feasible set is empty. -/
theorem errata_lemma_gamma_infeasible_without_pos_sigma :
    let Abar : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let Bbar : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := 0
    let W : Set (Fin 1 → ℝ) := {0}
    let σ : Fin 2 → ℝ := ![2, -1]
    let ys : Fin 2 → ℝ := ![1, -1]
    IsContractiveTemplate intervalTemplate σ Abar Bbar C (box1D 0 2) (box1D 0 2) W (1 / 2) ∧
      ys ≤ σ ∧
      (ys, ys) ∈ feasibleTubeTransitionSet intervalTemplate σ Abar Bbar C (box1D 0 2) W ∧
      {γ' : ℝ | 0 ≤ γ' ∧ (1 / 2 : ℝ) • σ - ys ≤ γ' • (σ - ys)} = ∅ := by
  dsimp only
  set Abar : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
  set Bbar : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  set C : Matrix (Fin 1) (Fin 1) ℝ := 0
  set W : Set (Fin 1 → ℝ) := {0}
  set σ : Fin 2 → ℝ := ![2, -1]
  set ys : Fin 2 → ℝ := ![1, -1]
  have hpos : 0 < σ 0 + σ 1 := by simp [σ]
  have hcontr : IsContractiveTemplate intervalTemplate σ Abar Bbar C (box1D 0 2) (box1D 0 2) W
      (1 / 2) :=
    isContractiveTemplate_intervalTemplate hpos ⟨fun _ ↦ 1, by simp [σ]⟩
      (fun x h1 h0 ↦ mem_box1D_iff.mpr
        ⟨by simp [σ] at h1; linarith, by simp [σ] at h0; linarith⟩)
      (by norm_num) (by norm_num) fun x h1 h0 ↦ by
        refine ⟨(1 / 2 : ℝ) • x,
          mem_box1D_iff.mpr
            ⟨by simp [σ] at h1 ⊢; linarith, by simp [σ] at h0 ⊢; linarith⟩,
          fun w hw ↦
            ⟨x, ⟨by simp [σ] at h1 ⊢; linarith, by simp [σ] at h0 ⊢; linarith⟩, ?_⟩⟩
        rw [Set.mem_singleton_iff] at hw; subst hw; simp [Abar, Bbar, C]
  have hys_cd : ys ∈ configDomain intervalTemplate (vertexIndexSet intervalTemplate σ) :=
    (mem_configDomain_intervalTemplate_iff hpos).mpr (by simp [ys])
  have hys_feas : (ys, ys) ∈
      feasibleTubeTransitionSet intervalTemplate σ Abar Bbar C (box1D 0 2) W := by
    rw [mem_feasibleTubeTransitionSet_iff]
    refine ⟨hys_cd, hys_cd, fun _ _ ↦ 1, fun _ ↦ mem_box1D_iff.mpr ⟨by norm_num, by norm_num⟩,
      fun _ _ ↦ ?_⟩
    rw [disturbanceBound_zero_singleton]
    intro k; fin_cases k <;>
      simp [Abar, Bbar, ys, intervalTemplate_mulVec_zero, intervalTemplate_mulVec_one]
  have hempty : {γ' : ℝ | 0 ≤ γ' ∧ (1 / 2 : ℝ) • σ - ys ≤ γ' • (σ - ys)} = ∅ := by
    ext γ'; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, hineq⟩
    have h1 := hineq 1
    simp only [σ, ys, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h1
    linarith
  exact ⟨hcontr, fun i ↦ by fin_cases i <;> simp [σ, ys], hys_feas, hempty⟩

/-- At the boundary $\sigma = (1, 0)^\top$ where $0 \in \partial P(Y, \sigma)$ ($\sigma \ge 0$ but
not $\sigma > 0$), a contractive template with $y_{\mathrm{s}} = (1/2, -1/2)^\top \le \sigma$,
$(y_{\mathrm{s}}, y_{\mathrm{s}}) \in \mathcal{F}$, and $\beta = 1/2$ forces every feasible
$\gamma'$ to satisfy $\gamma' \ge 1$ and `contractionRate (1 / 2) σ ys = 1`. -/
theorem errata_lemma_gamma_ge_one_at_zero_sigma :
    let Abar : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let Bbar : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := 0
    let W : Set (Fin 1 → ℝ) := {0}
    let σ : Fin 2 → ℝ := ![1, 0]
    let ys : Fin 2 → ℝ := ![1 / 2, -1 / 2]
    IsContractiveTemplate intervalTemplate σ Abar Bbar C (box1D 0 2) (box1D 0 2) W (1 / 2) ∧
      ys ≤ σ ∧
      (ys, ys) ∈ feasibleTubeTransitionSet intervalTemplate σ Abar Bbar C (box1D 0 2) W ∧
      (∀ γ' : ℝ, 0 ≤ γ' → (1 / 2 : ℝ) • σ - ys ≤ γ' • (σ - ys) → 1 ≤ γ') ∧
      contractionRate (1 / 2) σ ys = 1 := by
  dsimp only
  set Abar : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
  set Bbar : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  set C : Matrix (Fin 1) (Fin 1) ℝ := 0
  set W : Set (Fin 1 → ℝ) := {0}
  set σ : Fin 2 → ℝ := ![1, 0]
  set ys : Fin 2 → ℝ := ![1 / 2, -1 / 2]
  have hpos : 0 < σ 0 + σ 1 := by simp [σ]
  have hcontr : IsContractiveTemplate intervalTemplate σ Abar Bbar C (box1D 0 2) (box1D 0 2) W
      (1 / 2) :=
    isContractiveTemplate_intervalTemplate hpos ⟨0, by simp [σ]⟩
      (fun x h1 h0 ↦ mem_box1D_iff.mpr
        ⟨by simp [σ] at h1; linarith, by simp [σ] at h0; linarith⟩)
      (by norm_num) (by norm_num) fun x h1 h0 ↦ by
        refine ⟨(1 / 2 : ℝ) • x,
          mem_box1D_iff.mpr
            ⟨by simp [σ] at h1 ⊢; linarith, by simp [σ] at h0 ⊢; linarith⟩,
          fun w hw ↦ ⟨x, ⟨h1, h0⟩, ?_⟩⟩
        rw [Set.mem_singleton_iff] at hw; subst hw; simp [Abar, Bbar, C]
  have hys_cd : ys ∈ configDomain intervalTemplate (vertexIndexSet intervalTemplate σ) :=
    (mem_configDomain_intervalTemplate_iff hpos).mpr (by simp [ys]; norm_num)
  have hys_feas : (ys, ys) ∈
      feasibleTubeTransitionSet intervalTemplate σ Abar Bbar C (box1D 0 2) W := by
    rw [mem_feasibleTubeTransitionSet_iff]
    refine ⟨hys_cd, hys_cd, fun _ _ ↦ 1 / 2,
      fun _ ↦ mem_box1D_iff.mpr ⟨by norm_num, by norm_num⟩, fun _ _ ↦ ?_⟩
    rw [disturbanceBound_zero_singleton]
    intro k; fin_cases k
    · simp [Abar, Bbar, ys, intervalTemplate_mulVec_zero]
    · simp [Abar, Bbar, ys, intervalTemplate_mulVec_one]; norm_num
  have hge1 : ∀ γ' : ℝ, 0 ≤ γ' → (1 / 2 : ℝ) • σ - ys ≤ γ' • (σ - ys) → 1 ≤ γ' := by
    intro γ' _ hineq; have h1 := hineq 1
    simp only [σ, ys, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h1
    linarith
  have hrate : contractionRate (1 / 2) σ ys = 1 := by
    rw [contractionRate_def]
    refine IsLeast.csInf_eq ⟨⟨by norm_num, fun i ↦ ?_⟩, fun γ' ⟨h0, hineq⟩ ↦ hge1 γ' h0 hineq⟩
    fin_cases i
    · simp [σ, ys]; norm_num
    · simp [σ, ys]
  exact ⟨hcontr, fun i ↦ by fin_cases i <;> simp [σ, ys] <;> norm_num, hys_feas, hge1, hrate⟩

end Errata1LemmaGamma

section Errata2RotatedCost

/-- For a contractive template with $\sigma > 0$, $y_{\mathrm{s}} \le \sigma$, strictly convex
stage cost $\ell$, and regular steady state (`IsRegularSteadyState`) on $Y = [1, -1]^\top$,
$\overline A = \overline B = 0$, $C = 0$, $\mathbb{X} = [-2, 2]$, $\mathbb{U} = \mathbb{W} = \{0\}$,
$\sigma = (2, 2)^\top$, $y_{\mathrm{s}} = (1, 1)^\top$, $u_{\mathrm{s}} = 0$, $\lambda = 0$, the
rotated cost-to-travel vanishes off the diagonal: $R(y_{\mathrm{s}}, y^+) = 0$ at
$y^+ = (2, 2)^\top \neq y_{\mathrm{s}}$. -/
theorem errata_rotatedCost_zero_off_diagonal :
    let Abar : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let Bbar : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let C : Matrix (Fin 1) (Fin 1) ℝ := 0
    let U : Set (Fin 1 → ℝ) := {0}
    let W : Set (Fin 1 → ℝ) := {0}
    let σ : Fin 2 → ℝ := ![2, 2]
    let ys : Fin 2 → ℝ := ![1, 1]
    let us : {I // I ∈ vertexIndexSet intervalTemplate σ} → Fin 1 → ℝ := 0
    let lam : Fin 2 → ℝ := 0
    let ℓ := sqrtStageCost intervalTemplate σ ys us
    let yPlus : Fin 2 → ℝ := ![2, 2]
    IsContractiveTemplate intervalTemplate σ Abar Bbar C (box1D (-2) 2) U W (1 / 2) ∧
      (∀ i, 0 < σ i) ∧
      ys ≤ σ ∧
      StrictConvexOn ℝ Set.univ ℓ ∧
      IsRegularSteadyState intervalTemplate σ Abar Bbar C (box1D (-2) 2) U W ℓ ys us lam ∧
      yPlus ≠ ys ∧
      rotatedCost intervalTemplate σ Abar Bbar C (box1D (-2) 2) U W ℓ ys us lam ys yPlus = 0 := by
  dsimp only
  set Abar : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
  set Bbar : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
  set C : Matrix (Fin 1) (Fin 1) ℝ := 0
  set U : Set (Fin 1 → ℝ) := {0}
  set W : Set (Fin 1 → ℝ) := {0}
  set σ : Fin 2 → ℝ := ![2, 2]
  set ys : Fin 2 → ℝ := ![1, 1]
  set us : {I // I ∈ vertexIndexSet intervalTemplate σ} → Fin 1 → ℝ := 0
  set lam : Fin 2 → ℝ := 0
  set ℓ := sqrtStageCost intervalTemplate σ ys us
  set yPlus : Fin 2 → ℝ := ![2, 2]
  have hpos : 0 < σ 0 + σ 1 := by simp [σ]
  have hcontr : IsContractiveTemplate intervalTemplate σ Abar Bbar C (box1D (-2) 2) U W (1 / 2) :=
    isContractiveTemplate_intervalTemplate hpos ⟨0, by simp [σ]⟩
      (fun x h1 h0 ↦ mem_box1D_iff.mpr
        ⟨by simp [σ] at h1; linarith, by simp [σ] at h0; linarith⟩)
      (by norm_num) (by norm_num) fun x _ _ ↦
        ⟨0, Set.mem_singleton 0, fun w hw ↦ ⟨0, by simp [σ], by
          rw [Set.mem_singleton_iff] at hw; subst hw; simp [Abar, Bbar, C]⟩⟩
  have hys_cd : ys ∈ configDomain intervalTemplate (vertexIndexSet intervalTemplate σ) :=
    (mem_configDomain_intervalTemplate_iff hpos).mpr (by simp [ys])
  have hyPlus_cd : yPlus ∈ configDomain intervalTemplate (vertexIndexSet intervalTemplate σ) :=
    (mem_configDomain_intervalTemplate_iff hpos).mpr (by simp [yPlus])
  have hys_vert := intervalTemplate_vertices_mem_box1D hpos (y := ys) (a := -2) (b := 2)
    (by simp [ys]; norm_num) (by simp [ys]) (by simp [ys]) (by simp [ys]; norm_num)
  have hyPlus_vert := intervalTemplate_vertices_mem_box1D hpos (y := yPlus) (a := -2) (b := 2)
    (by simp [yPlus]) (by simp [yPlus]) (by simp [yPlus]) (by simp [yPlus])
  have hfeas_ys : us ∈
      feasibleControls intervalTemplate σ Abar Bbar C (box1D (-2) 2) U W ys ys := by
    rw [mem_feasibleControls_iff]
    refine ⟨hys_cd, hys_cd, hys_vert, hys_vert, fun _ ↦ Set.mem_singleton 0, fun _ _ ↦ ?_⟩
    rw [disturbanceBound_zero_singleton]; intro k; fin_cases k <;> simp [Abar, Bbar, ys]
  have hreg : IsRegularSteadyState intervalTemplate σ Abar Bbar C (box1D (-2) 2) U W
      ℓ ys us lam := isRegularSteadyState_sqrtStageCost hfeas_ys
  have hfeas_off : us ∈
      feasibleControls intervalTemplate σ Abar Bbar C (box1D (-2) 2) U W ys yPlus := by
    rw [mem_feasibleControls_iff]
    refine ⟨hys_cd, hyPlus_cd, hys_vert, hyPlus_vert, fun _ ↦ Set.mem_singleton 0, fun _ _ ↦ ?_⟩
    rw [disturbanceBound_zero_singleton]; intro k; fin_cases k <;> simp [Abar, Bbar, yPlus]
  have hR0 : rotatedCost intervalTemplate σ Abar Bbar C (box1D (-2) 2) U W
      ℓ ys us lam ys yPlus = 0 := by
    refine le_antisymm ?_ (rotatedCost_nonneg hreg ys yPlus)
    simpa [lam] using rotatedCost_le_of_mem (ℓ := ℓ) (ys := ys) (us := us) (lam := lam) hfeas_off
  exact ⟨hcontr, fun i ↦ by fin_cases i <;> simp [σ], fun i ↦ by fin_cases i <;> simp [σ, ys],
    strictConvexOn_sqrtStageCost intervalTemplate σ ys us, hreg,
    fun h ↦ by have h0 := congrFun h 0; simp [σ, ys] at h0, hR0⟩

end Errata2RotatedCost

section Errata3LyapunovDescent

/-- System input matrix $\overline B_1 = \frac{1}{100} I$ for the $(\sigma, \sigma)$ Lyapunov
descent counterexample. -/
noncomputable def errata3Bbar : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ ↦ (1 / 100 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)

theorem errata3Bbar_def :
    errata3Bbar = fun _ ↦ (1 / 100 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl

@[simp]
theorem errata3Bbar_apply (j : Fin 1) :
    errata3Bbar j = (1 / 100 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl

/-- Template vector $\sigma = (1, 1)^\top$ for the $(\sigma, \sigma)$ Lyapunov descent
counterexample. -/
def errata3Sigma : Fin 2 → ℝ := ![1, 1]

theorem errata3Sigma_def : errata3Sigma = ![1, 1] := by rfl

@[simp]
theorem errata3Sigma_zero : errata3Sigma 0 = 1 := by rfl

@[simp]
theorem errata3Sigma_one : errata3Sigma 1 = 1 := by rfl

/-- Stage cost $\ell(y, u) = \sqrt{1 + \|y\|_2^2} + \sqrt{1 + \|u\|_2^2}$ for the
$(\sigma, \sigma)$ Lyapunov descent counterexample. -/
noncomputable def errata3Ell :
    (Fin 2 → ℝ) × ({I // I ∈ vertexIndexSet intervalTemplate errata3Sigma} → Fin 1 → ℝ) → ℝ :=
  sqrtStageCost intervalTemplate errata3Sigma 0 0

theorem errata3Ell_def :
    errata3Ell = sqrtStageCost intervalTemplate errata3Sigma 0 0 := by rfl

private lemma errata3_step_lower_bound (yPlus : Fin 2 → ℝ)
    {u₁ : {I // I ∈ vertexIndexSet intervalTemplate errata3Sigma} → Fin 1 → ℝ}
    (hu₁ : u₁ ∈ feasibleControls intervalTemplate errata3Sigma (fun _ : Fin 1 ↦ 1) errata3Bbar
      (0 : Matrix (Fin 1) (Fin 1) ℝ) (box1D (-1) 1) (box1D (-100) 100) {0} errata3Sigma yPlus)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {u₂ : {I // I ∈ vertexIndexSet intervalTemplate errata3Sigma} → Fin 1 → ℝ}
    (hu₂ : u₂ ∈ feasibleControls intervalTemplate errata3Sigma (fun _ : Fin 1 ↦ 1) errata3Bbar
      (0 : Matrix (Fin 1) (Fin 1) ℝ) (box1D (-1) 1) (box1D (-100) 100) {0}
      yPlus (0 + α • (errata3Sigma - 0))) :
    (24 / 5 : ℝ) ≤ (errata3Ell (errata3Sigma, u₁) - 2) +
      (errata3Ell (yPlus, u₂) - 2 + 4 * α) := by
  have _ : Fintype {I // I ∈ vertexIndexSet intervalTemplate errata3Sigma} := Fintype.ofFinite _
  have hpos : 0 < errata3Sigma 0 + errata3Sigma 1 := by simp
  let v0 : {I // I ∈ vertexIndexSet intervalTemplate errata3Sigma} :=
    ⟨{0}, (mem_vertexIndexSet_intervalTemplate_iff hpos).mpr (Or.inl rfl)⟩
  let v1 : {I // I ∈ vertexIndexSet intervalTemplate errata3Sigma} :=
    ⟨{1}, (mem_vertexIndexSet_intervalTemplate_iff hpos).mpr (Or.inr rfl)⟩
  have hdyn1_v0 : 1 + (1 / 100 : ℝ) * u₁ v0 0 ≤ yPlus 0 := by
    have h := (mem_feasibleControls_iff.mp hu₁).2.2.2.2.2 v0 0 0
    rw [errata3Bbar_apply, disturbanceBound_zero_singleton] at h
    simpa [v0, vertexMatrix_intervalTemplate_zero_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul,
      intervalTemplate_mulVec_zero] using h
  have hdyn1_v1 : 1 - (1 / 100 : ℝ) * u₁ v1 0 ≤ yPlus 1 := by
    have h := (mem_feasibleControls_iff.mp hu₁).2.2.2.2.2 v1 0 1
    rw [errata3Bbar_apply, disturbanceBound_zero_singleton] at h
    simp only [v1, vertexMatrix_intervalTemplate_one_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul, add_zero, intervalTemplate_mulVec_one, errata3Sigma_one] at h
    linarith
  have hdyn2_v0 : yPlus 0 + (1 / 100 : ℝ) * u₂ v0 0 ≤ α := by
    have h := (mem_feasibleControls_iff.mp hu₂).2.2.2.2.2 v0 0 0
    rw [errata3Bbar_apply, disturbanceBound_zero_singleton] at h
    simpa [v0, vertexMatrix_intervalTemplate_zero_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul,
      intervalTemplate_mulVec_zero] using h
  rw [errata3Ell_def, sqrtStageCost_eq, sqrtStageCost_eq]; simp only [Pi.zero_apply, sub_zero]
  have hsum_σ : ∑ i : Fin 2, (errata3Sigma i) ^ 2 = 2 := by rw [Fin.sum_univ_two]; simp; norm_num
  have hsum_yPlus : ∑ i : Fin 2, (yPlus i) ^ 2 = (yPlus 0) ^ 2 + (yPlus 1) ^ 2 :=
    Fin.sum_univ_two _
  have hsum_u1 : ∑ I, ∑ j : Fin 1, (u₁ I j) ^ 2 = (u₁ v0 0) ^ 2 + (u₁ v1 0) ^ 2 := by
    rw [sum_vertexIndexSet_intervalTemplate hpos]; simp [v0, v1]
  have hsum_u2 : ∑ I, ∑ j : Fin 1, (u₂ I j) ^ 2 = (u₂ v0 0) ^ 2 + (u₂ v1 0) ^ 2 := by
    rw [sum_vertexIndexSet_intervalTemplate hpos]; simp [v0, v1]
  rw [hsum_σ, hsum_yPlus, hsum_u1, hsum_u2]
  have hsqrt3 : (173 / 100 : ℝ) < Real.sqrt (1 + 2) :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hge_u1 : 1 ≤ Real.sqrt (1 + ((u₁ v0 0) ^ 2 + (u₁ v1 0) ^ 2)) :=
    Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (u₁ v0 0), sq_nonneg (u₁ v1 0)])
  have hge_y : 1 ≤ Real.sqrt (1 + ((yPlus 0) ^ 2 + (yPlus 1) ^ 2)) :=
    Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (yPlus 0), sq_nonneg (yPlus 1)])
  have hge_u2 : 1 ≤ Real.sqrt (1 + ((u₂ v0 0) ^ 2 + (u₂ v1 0) ^ 2)) :=
    Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (u₂ v0 0), sq_nonneg (u₂ v1 0)])
  have hα0 : 0 ≤ α := hα.1
  by_cases hy0 : yPlus 0 ≤ 19 / 20
  · have hbig : (509 / 100 : ℝ) < Real.sqrt (1 + ((u₁ v0 0) ^ 2 + (u₁ v1 0) ^ 2)) :=
      (Real.lt_sqrt (by norm_num)).mpr (by nlinarith [sq_nonneg (u₁ v1 0)])
    linarith
  · push Not at hy0
    by_cases hy1 : yPlus 1 ≤ 19 / 20
    · have hbig : (509 / 100 : ℝ) < Real.sqrt (1 + ((u₁ v0 0) ^ 2 + (u₁ v1 0) ^ 2)) :=
        (Real.lt_sqrt (by norm_num)).mpr (by nlinarith [sq_nonneg (u₁ v0 0)])
      linarith
    · push Not at hy1
      by_cases hα_small : α ≤ 9 / 10
      · have hbig : (509 / 100 : ℝ) < Real.sqrt (1 + ((u₂ v0 0) ^ 2 + (u₂ v1 0) ^ 2)) :=
          (Real.lt_sqrt (by norm_num)).mpr (by nlinarith [sq_nonneg (u₂ v1 0)])
        linarith
      · push Not at hα_small
        have hbig_y : (167 / 100 : ℝ) < Real.sqrt (1 + ((yPlus 0) ^ 2 + (yPlus 1) ^ 2)) :=
          (Real.lt_sqrt (by norm_num)).mpr (by nlinarith)
        linarith

/-- On a 1D system satisfying `IsContractiveTemplate`, $\sigma > 0$, $y_{\mathrm{s}} \le \sigma$,
strict convexity and $\sqrt{2}$-Lipschitz continuity of $\ell$, and `IsRegularSteadyState`, the
unique minimizer $u_\sigma^{\mathrm{bad}} = 0$ of $V(\sigma, \sigma)$ yields $\gamma = 1/2$ and
$\rho_{\mathrm{bad}} = 2$, yet the resulting terminal cost $M_{\mathrm{bad}}$ strictly violates the
Lyapunov descent inequality at $y = \sigma$. -/
theorem errata_lyapunov_descent_fails_at_sigma_sigma :
    let Abar : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := 0
    let W : Set (Fin 1 → ℝ) := {0}
    let ys : Fin 2 → ℝ := 0
    let us : {I // I ∈ vertexIndexSet intervalTemplate errata3Sigma} → Fin 1 → ℝ := 0
    let uσBad : {I // I ∈ vertexIndexSet intervalTemplate errata3Sigma} → Fin 1 → ℝ := 0
    let lam : Fin 2 → ℝ := 0
    IsContractiveTemplate intervalTemplate errata3Sigma Abar errata3Bbar C
        (box1D (-1) 1) (box1D (-100) 100) W (1 / 2) ∧
      (∀ i, 0 < errata3Sigma i) ∧
      ys ≤ errata3Sigma ∧
      StrictConvexOn ℝ Set.univ errata3Ell ∧
      (∀ y₁ u₁ y₂ u₂,
        |errata3Ell (y₁, u₁) - errata3Ell (y₂, u₂)| ≤
          Real.sqrt 2 * stateControlDist (y₁, u₁) (y₂, u₂)) ∧
      IsRegularSteadyState intervalTemplate errata3Sigma Abar errata3Bbar C
        (box1D (-1) 1) (box1D (-100) 100) W errata3Ell ys us lam ∧
      uσBad ∈ feasibleControls intervalTemplate errata3Sigma Abar errata3Bbar C
        (box1D (-1) 1) (box1D (-100) 100) W errata3Sigma errata3Sigma ∧
      (∀ u ∈ feasibleControls intervalTemplate errata3Sigma Abar errata3Bbar C
          (box1D (-1) 1) (box1D (-100) 100) W errata3Sigma errata3Sigma,
        u ≠ uσBad → errata3Ell (errata3Sigma, uσBad) < errata3Ell (errata3Sigma, u)) ∧
      contractionRate (1 / 2) errata3Sigma ys = 1 / 2 ∧
      terminalSlope (Real.sqrt 2) (1 / 2) errata3Sigma ys uσBad us lam = 2 ∧
      terminalCost intervalTemplate errata3Sigma Abar errata3Bbar C
        (box1D (-1) 1) (box1D (-100) 100) W errata3Ell ys us lam (1 / 2) 2 errata3Sigma <
        ⨅ yPlus : Fin 2 → ℝ,
          (rotatedCost intervalTemplate errata3Sigma Abar errata3Bbar C
              (box1D (-1) 1) (box1D (-100) 100) W errata3Ell ys us lam errata3Sigma yPlus +
            terminalCost intervalTemplate errata3Sigma Abar errata3Bbar C
              (box1D (-1) 1) (box1D (-100) 100) W errata3Ell ys us lam (1 / 2) 2 yPlus) := by
  have _ : Fintype {I // I ∈ vertexIndexSet intervalTemplate errata3Sigma} := Fintype.ofFinite _
  dsimp only
  let C0 : Matrix (Fin 1) (Fin 1) ℝ := 0
  have hpos : 0 < errata3Sigma 0 + errata3Sigma 1 := by simp
  have hcontr : IsContractiveTemplate intervalTemplate errata3Sigma (fun _ : Fin 1 ↦ 1)
      errata3Bbar C0 (box1D (-1) 1) (box1D (-100) 100) {0} (1 / 2) :=
    isContractiveTemplate_intervalTemplate hpos ⟨0, by simp⟩
      (fun x h1 h0 ↦ mem_box1D_iff.mpr
        ⟨by simp at h1; linarith, by simp at h0; linarith⟩)
      (by norm_num) (by norm_num) fun x h1 h0 ↦ by
        refine ⟨(-50 : ℝ) • x,
          mem_box1D_iff.mpr ⟨by simp at h0 ⊢; linarith, by simp at h1 ⊢; linarith⟩,
          fun w hw ↦ ⟨x, ⟨h1, h0⟩, ?_⟩⟩
        rw [Set.mem_singleton_iff] at hw; subst hw
        ext j; obtain rfl : j = 0 := Subsingleton.elim j 0
        simp only [C0, errata3Bbar_apply, Matrix.one_mulVec, Matrix.smul_mulVec,
          Matrix.zero_mulVec, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, add_zero]
        ring
  have hstrict : StrictConvexOn ℝ Set.univ errata3Ell :=
    strictConvexOn_sqrtStageCost intervalTemplate errata3Sigma 0 0
  have hlip : ∀ y₁ u₁ y₂ u₂,
      |errata3Ell (y₁, u₁) - errata3Ell (y₂, u₂)| ≤
        Real.sqrt 2 * stateControlDist (y₁, u₁) (y₂, u₂) :=
    sqrtStageCost_lip intervalTemplate errata3Sigma 0 0
  have hreg : IsRegularSteadyState intervalTemplate errata3Sigma (fun _ : Fin 1 ↦ 1) errata3Bbar
      C0 (box1D (-1) 1) (box1D (-100) 100) {0} errata3Ell 0 0 0 := by
    rw [errata3Ell_def]
    refine isRegularSteadyState_sqrtStageCost (mem_feasibleControls_iff.mpr ?_)
    have h0_cd : (0 : Fin 2 → ℝ) ∈
        configDomain intervalTemplate (vertexIndexSet intervalTemplate errata3Sigma) :=
      (mem_configDomain_intervalTemplate_iff hpos).mpr (by simp)
    refine ⟨h0_cd, h0_cd, fun _ ↦ by rw [Matrix.mulVec_zero, mem_box1D_iff]; simp,
      fun _ ↦ by rw [Matrix.mulVec_zero, mem_box1D_iff]; simp,
      fun _ ↦ mem_box1D_iff.mpr (by simp), fun _ _ ↦ by rw [disturbanceBound_zero_singleton]; simp⟩
  have huσBad : (0 : {I // I ∈ vertexIndexSet intervalTemplate errata3Sigma} → Fin 1 → ℝ) ∈
      feasibleControls intervalTemplate errata3Sigma (fun _ : Fin 1 ↦ 1) errata3Bbar C0
        (box1D (-1) 1) (box1D (-100) 100) {0} errata3Sigma errata3Sigma := by
    have hσ_cd : errata3Sigma ∈
        configDomain intervalTemplate (vertexIndexSet intervalTemplate errata3Sigma) :=
      (mem_configDomain_intervalTemplate_iff hpos).mpr (by simp)
    have hσ_vert := intervalTemplate_vertices_mem_box1D hpos (y := errata3Sigma) (a := -1) (b := 1)
      (by simp) (by simp) (by simp) (by simp)
    rw [mem_feasibleControls_iff]
    refine ⟨hσ_cd, hσ_cd, hσ_vert, hσ_vert, fun _ ↦ mem_box1D_iff.mpr (by simp), fun ⟨I, hI⟩ _ ↦ ?_⟩
    rw [disturbanceBound_zero_singleton]
    rcases (mem_vertexIndexSet_intervalTemplate_iff hpos).mp hI with rfl | rfl
    · rw [vertexMatrix_intervalTemplate_zero_mulVec]
      intro k; fin_cases k <;> simp [intervalTemplate_mulVec_zero, intervalTemplate_mulVec_one]
    · rw [vertexMatrix_intervalTemplate_one_mulVec]
      intro k; fin_cases k <;> simp [intervalTemplate_mulVec_zero, intervalTemplate_mulVec_one]
  have huniq : ∀ u ∈ feasibleControls intervalTemplate errata3Sigma (fun _ : Fin 1 ↦ 1) errata3Bbar
        C0 (box1D (-1) 1) (box1D (-100) 100) {0} errata3Sigma errata3Sigma,
      u ≠ 0 → errata3Ell (errata3Sigma, 0) < errata3Ell (errata3Sigma, u) := fun u _ hne ↦ by
    rw [errata3Ell_def, sqrtStageCost_eq, sqrtStageCost_eq]
    simp only [Pi.zero_apply, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, add_zero, Real.sqrt_one]
    have hsum_pos : 0 < ∑ I, ∑ j, (u I j) ^ 2 := by
      have hex : ∃ I j, u I j ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (funext fun I ↦ funext fun j ↦ hall I j)
      obtain ⟨I₀, j₀, hne0⟩ := hex
      exact Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        ⟨I₀, Finset.mem_univ I₀, Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
          ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hne0⟩⟩
    have hlt : 1 < Real.sqrt (1 + ∑ I, ∑ j, (u I j) ^ 2) :=
      (Real.lt_sqrt zero_le_one).mpr (by linarith)
    linarith
  have hγ : contractionRate (1 / 2) errata3Sigma 0 = 1 / 2 := by
    rw [contractionRate_def]
    refine IsLeast.csInf_eq ⟨⟨by norm_num, fun i ↦ by fin_cases i <;> simp⟩,
      fun γ' ⟨_, hineq⟩ ↦ ?_⟩
    simpa [errata3Sigma_zero] using hineq 0
  have hρ : terminalSlope (Real.sqrt 2) (1 / 2) errata3Sigma 0
      (0 : {I // I ∈ vertexIndexSet intervalTemplate errata3Sigma} → Fin 1 → ℝ) 0 0 = 2 := by
    rw [terminalSlope_eq intervalTemplate]
    simp only [Pi.zero_apply, sub_zero, zero_dotProduct, abs_zero, mul_zero, add_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
    rw [Fin.sum_univ_two]; simp only [errata3Sigma_zero, errata3Sigma_one, one_pow]; norm_num
  have hM_upper : terminalCost intervalTemplate errata3Sigma (fun _ : Fin 1 ↦ 1) errata3Bbar C0
      (box1D (-1) 1) (box1D (-100) 100) {0} errata3Ell 0 0 0 (1 / 2) 2 errata3Sigma <
      ((24 / 5 : ℝ) : EReal) := by
    have hfeas1 : (0 : {I // I ∈ vertexIndexSet intervalTemplate errata3Sigma} → Fin 1 → ℝ) ∈
        feasibleControls intervalTemplate errata3Sigma (fun _ : Fin 1 ↦ 1) errata3Bbar C0
          (box1D (-1) 1) (box1D (-100) 100) {0} errata3Sigma
          (0 + (1 : ℝ) • (errata3Sigma - 0)) := by simpa using huσBad
    refine lt_of_le_of_lt (terminalCost_le_of_feasible (ℓ := errata3Ell) (ys := 0) (us := 0)
      (lam := 0) (γ := 1 / 2) (ρ := 2) ⟨by norm_num, le_rfl⟩ hfeas1) (EReal.coe_lt_coe_iff.mpr ?_)
    have hval0 : errata3Ell (0, 0) = 2 := sqrtStageCost_self intervalTemplate errata3Sigma 0 0
    have hvalσ : errata3Ell (errata3Sigma, 0) = Real.sqrt 3 + 1 := by
      rw [errata3Ell_def, sqrtStageCost_eq, Fin.sum_univ_two]
      simp only [errata3Sigma_zero, errata3Sigma_one, Pi.zero_apply, sub_zero, one_pow,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero,
        Real.sqrt_one]
      norm_num
    rw [zero_dotProduct, add_zero, hvalσ, hval0]
    linarith [(Real.sqrt_lt' (by norm_num : (0 : ℝ) < 174 / 100)).mpr (by norm_num : (3 : ℝ) < _)]
  have hinf_lower : ((24 / 5 : ℝ) : EReal) ≤
      ⨅ yPlus : Fin 2 → ℝ,
        (rotatedCost intervalTemplate errata3Sigma (fun _ : Fin 1 ↦ 1) errata3Bbar C0
            (box1D (-1) 1) (box1D (-100) 100) {0} errata3Ell 0 0 0 errata3Sigma yPlus +
          terminalCost intervalTemplate errata3Sigma (fun _ : Fin 1 ↦ 1) errata3Bbar C0
            (box1D (-1) 1) (box1D (-100) 100) {0} errata3Ell 0 0 0 (1 / 2) 2 yPlus) := by
    refine le_iInf fun yPlus ↦ ?_
    have hR0 := rotatedCost_nonneg hreg errata3Sigma yPlus
    have hM0 := terminalCost_nonneg hreg (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (0 : ℝ) ≤ 2) yPlus
    by_cases hRtop : rotatedCost intervalTemplate errata3Sigma (fun _ : Fin 1 ↦ 1) errata3Bbar C0
        (box1D (-1) 1) (box1D (-100) 100) {0} errata3Ell 0 0 0 errata3Sigma yPlus = ⊤
    · rw [hRtop, EReal.top_add_of_ne_bot (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) hM0))]
      exact le_top
    · by_cases hMtop : terminalCost intervalTemplate errata3Sigma (fun _ : Fin 1 ↦ 1) errata3Bbar
          C0 (box1D (-1) 1) (box1D (-100) 100) {0} errata3Ell 0 0 0 (1 / 2) 2 yPlus = ⊤
      · rw [hMtop, EReal.add_top_of_ne_bot (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) hR0))]
        exact le_top
      · have hcont : Continuous errata3Ell := continuous_of_strictConvexOn_univ hstrict
        have hne1 := (rotatedCost_lt_top_iff_nonempty (ℓ := errata3Ell) (ys := 0) (us := 0)
          (lam := 0)).mp (lt_top_iff_ne_top.mpr hRtop)
        obtain ⟨u₁, hu₁, hReq⟩ := rotatedCost_attained (convex_box1D (-1) 1)
          (isClosed_box1D (-1) 1) (convex_box1D (-100) 100) (isClosed_box1D (-100) 100)
          hcont hstrict hreg hne1
        obtain ⟨α, hα, u₂, hu₂, hMeq, _⟩ := terminalCost_attained (convex_box1D (-1) 1)
          (isClosed_box1D (-1) 1) (convex_box1D (-100) 100) (isClosed_box1D (-100) 100) hcont
          hstrict hreg (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 2)
          (lt_top_iff_ne_top.mpr hMtop)
        rw [hReq, hMeq, ← EReal.coe_add, EReal.coe_le_coe_iff]
        have hval0 : errata3Ell (0, 0) = 2 := sqrtStageCost_self intervalTemplate errata3Sigma 0 0
        have halg : errata3Ell (errata3Sigma, u₁) + (0 : Fin 2 → ℝ) ⬝ᵥ (errata3Sigma - yPlus) -
            errata3Ell (0, 0) +
            (errata3Ell (yPlus, u₂) +
              (0 : Fin 2 → ℝ) ⬝ᵥ (yPlus - (0 + α • (errata3Sigma - 0))) -
              errata3Ell (0, 0) + 2 * α / (1 - 1 / 2)) =
            (errata3Ell (errata3Sigma, u₁) - 2) + (errata3Ell (yPlus, u₂) - 2 + 4 * α) := by
          rw [zero_dotProduct, zero_dotProduct, hval0]; ring
        rw [halg]; exact errata3_step_lower_bound yPlus hu₁ hα hu₂
  exact ⟨hcontr, fun i ↦ by fin_cases i <;> simp, fun i ↦ by fin_cases i <;> simp, hstrict, hlip,
    hreg, huσBad, huniq, hγ, hρ, lt_of_lt_of_le hM_upper hinf_lower⟩

end Errata3LyapunovDescent

end Papers.arxiv_2208_12554
