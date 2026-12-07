module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luo Luo, Haishan Ye, "Decentralized
   Stochastic Variance Reduced Extragradient Method", arXiv:2202.00509v2,
   https://arxiv.org/abs/2202.00509v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.ChebyshevGossip
public import PaperLib.LinearAlgebra.Matrix.StochasticConsensus

/-!
# Consensus Embedding, Chebyshev-Accelerated Gossip (`FastMix`), and Hilbert Norm Helpers

Decentralized consensus operators, Assumption 2.6 (`asm:W`), Algorithm 1 (`FastMix`, `alg:fm`),
Lemma 2.1 (`lem:FM`) together with a counterexample to its literal constant-free statement,
consensus-centering norm inequalities (`lem:norm`, `lem:avg-norm`), and Hilbert-space algebraic
identities for Luo and Ye, "Decentralized Stochastic Variance Reduced Extragradient Method"
(`arXiv:2202.00509`).

## Main declarations

* **Consensus embedding and agent-mean identities (`lem:norm`, `lem:avg-norm`)**:
  `replicateLp`, `replicateLp_def`, `replicateLp_apply`, `norm_replicateLp`, `norm_replicateLp_sq`,
  `agentMean_replicateLp`, `agentMean_eq_finiteMean`,
  `inner_replicateLp_sub_agentMean`,
  `norm_sq_eq_norm_sq_sub_add_norm_sq_replicateLp`, `norm_sub_replicateLp_sq_eq`,
  `agentMean_mem_of_mem`, `lem_norm`, `norm_agentMean_sq_le_norm_sq`, `lem_avg_norm`,
  `lem_avg_norm_sq`, `norm_convexCombo_sub_replicateLp_agentMean_le`.
* **Graph gossip matrices and `FastMix` (`alg:fm`, `asm:W`, `lem:FM`)**:
  `IsGraphGossipMatrix`, `isGraphGossipMatrix_iff`, `IsGraphGossipMatrix.isGossipMixing`,
  `gossipLambda2`, `gossipGap`, `gossipChi`, `fastMix`, `fastMixRate`, `fastMixBound`,
  `agentMean_fastMix`, `lem_fm`, `norm_fastMix_sub_replicateLp_le`, `fastMixBound_le_of_ceil`,
  `erratum_lem_fm_counterexample`.
* **Hilbert and norm algebraic helpers**:
  `two_inner_eq_norm_sq`, `two_inner_sub_eq_norm_sq`, `two_inner_le_young`,
  `convex_combo_norm_sq_split`, `norm_add_two_sq_le`, `norm_add_three_sq_le`,
  `norm_sq_le_weighted_add_sub`, `sub_sq_split_weighted`.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2202_00509

/-! ### 1. Consensus Embedding and Agent-Mean Centering (`lem:norm`, `lem:avg-norm`) -/

section ReplicateAndMean

variable {ι E : Type*}

/-- Consensus embedding `v ↦ (v, …, v)` into `PiLp 2 fun _ : ι ↦ E`. -/
def replicateLp (v : E) : PiLp 2 fun _ : ι ↦ E :=
  WithLp.toLp 2 fun _ ↦ v

theorem replicateLp_def (v : E) :
    replicateLp (ι := ι) v = WithLp.toLp 2 fun _ ↦ v := by rfl

@[simp, grind =]
theorem replicateLp_apply (v : E) (i : ι) :
    replicateLp (ι := ι) v i = v := by rfl

@[simp]
theorem replicateLp_zero [AddCommGroup E] :
    replicateLp (ι := ι) (0 : E) = 0 := by
  rw [replicateLp_def]; rfl

theorem replicateLp_add [AddCommGroup E] (u v : E) :
    replicateLp (ι := ι) (u + v) = replicateLp (ι := ι) u + replicateLp (ι := ι) v := by
  rw [replicateLp_def, replicateLp_def, replicateLp_def]; rfl

theorem replicateLp_sub [AddCommGroup E] (u v : E) :
    replicateLp (ι := ι) (u - v) = replicateLp (ι := ι) u - replicateLp (ι := ι) v := by
  rw [replicateLp_def, replicateLp_def, replicateLp_def]; rfl

theorem replicateLp_neg [AddCommGroup E] (v : E) :
    replicateLp (ι := ι) (-v) = -replicateLp (ι := ι) v := by
  rw [replicateLp_def, replicateLp_def]; rfl

theorem replicateLp_smul [AddCommGroup E] [Module ℝ E] (c : ℝ) (v : E) :
    replicateLp (ι := ι) (c • v) = c • replicateLp (ι := ι) v := by
  rw [replicateLp_def, replicateLp_def]; rfl

theorem norm_replicateLp [Fintype ι] [SeminormedAddCommGroup E] (v : E) :
    ‖replicateLp (ι := ι) v‖ = Real.sqrt (Fintype.card ι) * ‖v‖ := by
  refine le_antisymm ?_ ?_
  · refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v))
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    simp [Finset.sum_const, nsmul_eq_mul]
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    simp [Finset.sum_const, nsmul_eq_mul]

theorem norm_replicateLp_sq [Fintype ι] [SeminormedAddCommGroup E] (v : E) :
    ‖replicateLp (ι := ι) v‖ ^ 2 = (Fintype.card ι : ℝ) * ‖v‖ ^ 2 := by
  rw [norm_replicateLp, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

section MeanInner

variable [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem agentMean_replicateLp [Nonempty ι] (v : E) :
    Matrix.agentMean (replicateLp (ι := ι) v) = v := by
  rw [replicateLp_def]
  exact Matrix.agentMean_replicate v

theorem agentMean_eq_finiteMean (x : PiLp 2 fun _ : ι ↦ E) :
    Matrix.agentMean x = TauCeti.finiteMean ℝ x := by
  rw [Matrix.agentMean_def, TauCeti.finiteMean_eq_inv_smul_sum]

private lemma agentMean_zero :
    Matrix.agentMean (0 : PiLp 2 fun _ : ι ↦ E) = 0 := by
  rw [Matrix.agentMean_def]; simp

theorem agentMean_add (x y : PiLp 2 fun _ : ι ↦ E) :
    Matrix.agentMean (x + y) = Matrix.agentMean x + Matrix.agentMean y := by
  rw [Matrix.agentMean_def, Matrix.agentMean_def, Matrix.agentMean_def]
  simp only [PiLp.add_apply, Finset.sum_add_distrib, smul_add]

theorem agentMean_sub (x y : PiLp 2 fun _ : ι ↦ E) :
    Matrix.agentMean (x - y) = Matrix.agentMean x - Matrix.agentMean y := by
  rw [Matrix.agentMean_def, Matrix.agentMean_def, Matrix.agentMean_def]
  simp only [PiLp.sub_apply, Finset.sum_sub_distrib, smul_sub]

theorem agentMean_smul (c : ℝ) (x : PiLp 2 fun _ : ι ↦ E) :
    Matrix.agentMean (c • x) = c • Matrix.agentMean x := by
  rw [Matrix.agentMean_def, Matrix.agentMean_def]
  simp only [PiLp.smul_apply, ← Finset.smul_sum]
  exact smul_comm _ _ _

/-- Orthogonality between consensus vectors and centered residuals. -/
theorem inner_replicateLp_sub_agentMean (v : E) (x : PiLp 2 fun _ : ι ↦ E) :
    ⟪replicateLp (ι := ι) v, x - replicateLp (Matrix.agentMean x)⟫_ℝ = 0 := by
  cases isEmpty_or_nonempty ι with
  | inl _ => simp [PiLp.inner_apply]
  | inr _ =>
    rw [PiLp.inner_apply]
    simp only [replicateLp_apply, PiLp.sub_apply]
    rw [← inner_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ, Matrix.agentMean_def, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul, sub_self,
      inner_zero_right]

/-- Pythagorean decomposition of `‖x‖ ^ 2` into consensus residual and replicated mean. -/
theorem norm_sq_eq_norm_sq_sub_add_norm_sq_replicateLp (x : PiLp 2 fun _ : ι ↦ E) :
    ‖x‖ ^ 2 =
      ‖x - replicateLp (Matrix.agentMean x)‖ ^ 2 +
        ‖replicateLp (ι := ι) (Matrix.agentMean x)‖ ^ 2 := by
  have hsplit : x = (x - replicateLp (Matrix.agentMean x)) + replicateLp (Matrix.agentMean x) := by
    abel
  conv_lhs => rw [hsplit]
  rw [norm_add_sq_real, real_inner_comm,
    inner_replicateLp_sub_agentMean (Matrix.agentMean x) x, mul_zero, add_zero]

/-- Pythagorean decomposition around an arbitrary reference vector `zStar : E`:
`‖x - replicateLp zStar‖ ^ 2 = ‖x - replicateLp (agentMean x)‖ ^ 2 +
card ι * ‖agentMean x - zStar‖ ^ 2`. -/
theorem norm_sub_replicateLp_sq_eq (x : PiLp 2 fun _ : ι ↦ E) (zStar : E) :
    ‖x - replicateLp (ι := ι) zStar‖ ^ 2 =
      ‖x - replicateLp (Matrix.agentMean x)‖ ^ 2 +
        (Fintype.card ι : ℝ) * ‖Matrix.agentMean x - zStar‖ ^ 2 := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    have hcard : Fintype.card ι = 0 := Fintype.card_eq_zero
    rw [hcard, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp
  | inr _ =>
    have hmean : Matrix.agentMean (x - replicateLp (ι := ι) zStar) =
        Matrix.agentMean x - zStar := by
      rw [agentMean_sub, agentMean_replicateLp]
    have hcent : (x - replicateLp (ι := ι) zStar) -
        replicateLp (Matrix.agentMean (x - replicateLp zStar)) =
        x - replicateLp (Matrix.agentMean x) := by
      rw [hmean, replicateLp_sub]
      abel
    rw [norm_sq_eq_norm_sq_sub_add_norm_sq_replicateLp (x - replicateLp zStar), hcent, hmean,
      norm_replicateLp_sq]

end MeanInner

theorem finset_avg_mem_of_convex {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hC : Convex ℝ C) {s : Finset ι} (hs : s.Nonempty) {x : ι → E}
    (hx : ∀ i ∈ s, x i ∈ C) :
    (s.card : ℝ)⁻¹ • ∑ i ∈ s, x i ∈ C := by
  have hpos : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  have hmem := hC.sum_mem (t := s) (w := fun _ ↦ (s.card : ℝ)⁻¹) (z := x)
    (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _))
    (by simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos]) hx
  simpa [Finset.smul_sum] using hmem

theorem agentMean_mem_of_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (hm : 0 < m) {C : Set E} (hC : Convex ℝ C) {x : PiLp 2 fun _ : Fin m ↦ E}
    (hx : ∀ i : Fin m, x i ∈ C) :
    Matrix.agentMean x ∈ C := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  rw [Matrix.agentMean_def, Fintype.card_fin]
  simpa using finset_avg_mem_of_convex hC hne fun i _ ↦ hx i

/-- Jensen average-norm inequality (`lem:norm`): `‖m⁻¹ • ∑ i, a i‖ ^ 2 ≤ m⁻¹ * ∑ i, ‖a i‖ ^ 2`. -/
theorem lem_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (a : Fin m → E) :
    ‖(m : ℝ)⁻¹ • ∑ i : Fin m, a i‖ ^ 2 ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, ‖a i‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have htri : ‖(m : ℝ)⁻¹ • ∑ i : Fin m, a i‖ ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, ‖a i‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hm_pos.le)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖a i‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    calc ‖(m : ℝ)⁻¹ • ∑ i : Fin m, a i‖ ^ 2
        ≤ ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖a i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ = (m : ℝ)⁻¹ ^ 2 * (∑ i : Fin m, ‖a i‖) ^ 2 := mul_pow _ _ 2
      _ ≤ (m : ℝ)⁻¹ ^ 2 * ((m : ℝ) * ∑ i : Fin m, ‖a i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (m : ℝ)⁻¹ * ∑ i : Fin m, ‖a i‖ ^ 2 := by field_simp [hm_pos.ne']

/-- Squared agent-mean bound in `PiLp 2`: `‖Matrix.agentMean vz‖ ^ 2 ≤ m⁻¹ * ‖vz‖ ^ 2`. -/
theorem norm_agentMean_sq_le_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (vz : PiLp 2 fun _ : Fin m ↦ E) :
    ‖Matrix.agentMean vz‖ ^ 2 ≤ (m : ℝ)⁻¹ * ‖vz‖ ^ 2 := by
  rw [Matrix.agentMean_def, PiLp.norm_sq_eq_of_L2, Fintype.card_fin]
  exact lem_norm fun i ↦ vz i

/-- Consensus-centering norm inequality (`lem:avg-norm`):
`‖vz - replicateLp (Matrix.agentMean vz)‖ ≤ ‖vz‖`. -/
theorem lem_avg_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (vz : PiLp 2 fun _ : Fin m ↦ E) :
    ‖vz - replicateLp (Matrix.agentMean vz)‖ ≤ ‖vz‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have h := norm_sq_eq_norm_sq_sub_add_norm_sq_replicateLp vz
  linarith [sq_nonneg ‖replicateLp (ι := Fin m) (Matrix.agentMean vz)‖]

theorem lem_avg_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (vz : PiLp 2 fun _ : Fin m ↦ E) :
    ‖vz - replicateLp (Matrix.agentMean vz)‖ ^ 2 ≤ ‖vz‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (lem_avg_norm vz) 2

/-- Consensus error of a convex combination `α • u + (1 - α) • v` for `α ∈ [0, 1]`. -/
theorem norm_convexCombo_sub_replicateLp_agentMean_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (u v : PiLp 2 fun _ : Fin m ↦ E) :
    ‖(α • u + (1 - α) • v) - replicateLp (Matrix.agentMean (α • u + (1 - α) • v))‖ ≤
      α * ‖u - replicateLp (Matrix.agentMean u)‖ +
        (1 - α) * ‖v - replicateLp (Matrix.agentMean v)‖ := by
  have hsplit : (α • u + (1 - α) • v) - replicateLp (Matrix.agentMean (α • u + (1 - α) • v)) =
      α • (u - replicateLp (Matrix.agentMean u)) +
        (1 - α) • (v - replicateLp (Matrix.agentMean v)) := by
    simp only [agentMean_add, agentMean_smul, replicateLp_add, replicateLp_smul]
    module
  rw [hsplit]
  calc ‖α • (u - replicateLp (Matrix.agentMean u)) +
          (1 - α) • (v - replicateLp (Matrix.agentMean v))‖
      ≤ ‖α • (u - replicateLp (Matrix.agentMean u))‖ +
          ‖(1 - α) • (v - replicateLp (Matrix.agentMean v))‖ := norm_add_le _ _
    _ = α * ‖u - replicateLp (Matrix.agentMean u)‖ +
          (1 - α) * ‖v - replicateLp (Matrix.agentMean v)‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hα0, Real.norm_of_nonneg (sub_nonneg.mpr hα1)]

end ReplicateAndMean

/-! ### 2. Graph Gossip Matrices and Chebyshev `FastMix` (`alg:fm`, `asm:W`, `lem:FM`) -/

section GossipAndFastMix

variable {ι : Type*} [Fintype ι]

/-- Graph-supported gossip matrix assumption (`asm:W`): `G` is a connected undirected graph,
`W` is symmetric positive semidefinite with `W *ᵥ 1 = 1` and nonnegative entries, positive on
every edge of `G`, and supported on the diagonal and edges of `G`. -/
structure IsGraphGossipMatrix (G : SimpleGraph ι) (W : Matrix ι ι ℝ) : Prop where
  connected : G.Connected
  isSymm : W.IsSymm
  posSemidef : W.PosSemidef
  mulVec_one : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1
  entry_nonneg : ∀ i j, 0 ≤ W i j
  edge_pos : ∀ i j, G.Adj i j → 0 < W i j
  offDiag_zero : ∀ i j, i ≠ j → ¬ G.Adj i j → W i j = 0

theorem isGraphGossipMatrix_iff {G : SimpleGraph ι} {W : Matrix ι ι ℝ} :
    IsGraphGossipMatrix G W ↔
      G.Connected ∧ W.IsSymm ∧ W.PosSemidef ∧ W *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1) ∧
        (∀ i j, 0 ≤ W i j) ∧ (∀ i j, G.Adj i j → 0 < W i j) ∧
        (∀ i j, i ≠ j → ¬ G.Adj i j → W i j = 0) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

variable [DecidableEq ι]

/-- Every `IsGraphGossipMatrix G W` satisfies `Matrix.IsGossipMixing W` (`asm:W` ⇒ spectral gap). -/
theorem IsGraphGossipMatrix.isGossipMixing {G : SimpleGraph ι} {W : Matrix ι ι ℝ}
    (h : IsGraphGossipMatrix G W) : Matrix.IsGossipMixing W := by
  let _ : Nonempty ι := h.connected.nonempty
  exact Matrix.IsGossipMixing.of_connected h.connected h.isSymm h.posSemidef
    h.entry_nonneg h.mulVec_one h.edge_pos

/-- Totalized second-largest eigenvalue `λ₂(W)` (`0` if `W` is not Hermitian). -/
noncomputable def gossipLambda2 (W : Matrix ι ι ℝ) : ℝ :=
  if hW : W.IsHermitian then Matrix.secondLargestEigenvalue hW else 0

theorem gossipLambda2_def (W : Matrix ι ι ℝ) :
    gossipLambda2 W = if hW : W.IsHermitian then Matrix.secondLargestEigenvalue hW else 0 := by
  rfl

theorem gossipLambda2_eq_secondLargestEigenvalue {W : Matrix ι ι ℝ} (hW : W.IsHermitian) :
    gossipLambda2 W = Matrix.secondLargestEigenvalue hW := by
  rw [gossipLambda2_def]
  split_ifs
  rfl

/-- Spectral gap `1 - λ₂(W)` of a gossip matrix `W`. -/
noncomputable def gossipGap (W : Matrix ι ι ℝ) : ℝ :=
  1 - gossipLambda2 W

theorem gossipGap_def (W : Matrix ι ι ℝ) :
    gossipGap W = 1 - gossipLambda2 W := by rfl

/-- Graph gossip condition number `χ(W) = (1 - λ₂(W))⁻¹` (`main.tex:207`). -/
noncomputable def gossipChi (W : Matrix ι ι ℝ) : ℝ :=
  (gossipGap W)⁻¹

theorem gossipChi_def (W : Matrix ι ι ℝ) :
    gossipChi W = (gossipGap W)⁻¹ := by rfl

theorem gossipLambda2_nonneg (W : Matrix ι ι ℝ) [Matrix.IsGossipMixing W] :
    0 ≤ gossipLambda2 W := by
  rw [gossipLambda2_eq_secondLargestEigenvalue (Matrix.IsGossipMixing.isHermitian W)]
  exact Matrix.secondLargestEigenvalue_nonneg _

theorem gossipLambda2_lt_one (W : Matrix ι ι ℝ) [Matrix.IsGossipMixing W] :
    gossipLambda2 W < 1 := by
  rw [gossipLambda2_eq_secondLargestEigenvalue (Matrix.IsGossipMixing.isHermitian W)]
  exact Matrix.secondLargestEigenvalue_lt_one _

theorem gossipGap_pos (W : Matrix ι ι ℝ) [Matrix.IsGossipMixing W] :
    0 < gossipGap W := by
  rw [gossipGap_def]
  exact sub_pos.mpr (gossipLambda2_lt_one W)

theorem gossipGap_le_one (W : Matrix ι ι ℝ) [Matrix.IsGossipMixing W] :
    gossipGap W ≤ 1 := by
  rw [gossipGap_def]
  exact sub_le_self 1 (gossipLambda2_nonneg W)

theorem one_le_gossipChi (W : Matrix ι ι ℝ) [Matrix.IsGossipMixing W] :
    1 ≤ gossipChi W := by
  rw [gossipChi_def]
  exact (one_le_inv₀ (gossipGap_pos W)).mpr (gossipGap_le_one W)

theorem gossipChi_pos (W : Matrix ι ι ℝ) [Matrix.IsGossipMixing W] :
    0 < gossipChi W :=
  lt_of_lt_of_le zero_lt_one (one_le_gossipChi W)

/-- Algorithm 1 (`FastMix`, `main.tex:151-159`): `K` rounds of Chebyshev-accelerated decentralized
gossip with momentum `η_u = chebyshevGossipParam (gossipLambda2 W)`. -/
noncomputable def fastMix {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : Matrix ι ι ℝ) (K : ℕ) (Y : PiLp 2 fun _ : ι ↦ E) : PiLp 2 fun _ : ι ↦ E :=
  (Matrix.accGossipState W (Matrix.chebyshevGossipParam (gossipLambda2 W)) Y K).2

theorem fastMix_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : Matrix ι ι ℝ) (K : ℕ) (Y : PiLp 2 fun _ : ι ↦ E) :
    fastMix W K Y =
      (Matrix.accGossipState W (Matrix.chebyshevGossipParam (gossipLambda2 W)) Y K).2 := by rfl

@[simp]
theorem fastMix_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : Matrix ι ι ℝ) (Y : PiLp 2 fun _ : ι ↦ E) :
    fastMix W 0 Y = Y := by rfl

theorem fastMix_eq_accGossip {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : Matrix ι ι ℝ} (hW : W.IsHermitian) (K : ℕ) (Y : PiLp 2 fun _ : ι ↦ E) :
    fastMix W K Y = Matrix.accGossip W hW Y K := by
  rw [fastMix_def, gossipLambda2_eq_secondLargestEigenvalue hW, Matrix.accGossip_def]

/-- Geometric per-round rate `1 - (1 - 1 / √2) * √(1 - λ)` of Chebyshev-accelerated gossip. -/
noncomputable def fastMixRate (lam : ℝ) : ℝ :=
  1 - (1 - 1 / Real.sqrt 2) * Real.sqrt (1 - lam)

theorem fastMixRate_def (lam : ℝ) :
    fastMixRate lam = 1 - (1 - 1 / Real.sqrt 2) * Real.sqrt (1 - lam) := by rfl

/-- Contraction bound `√14 * fastMixRate (gossipLambda2 W) ^ K` after `K` `FastMix` rounds. -/
noncomputable def fastMixBound (W : Matrix ι ι ℝ) (K : ℕ) : ℝ :=
  Real.sqrt 14 * fastMixRate (gossipLambda2 W) ^ K

theorem fastMixBound_def (W : Matrix ι ι ℝ) (K : ℕ) :
    fastMixBound W K = Real.sqrt 14 * fastMixRate (gossipLambda2 W) ^ K := by rfl

theorem fastMixRate_nonneg (W : Matrix ι ι ℝ) [Matrix.IsGossipMixing W] :
    0 ≤ fastMixRate (gossipLambda2 W) := by
  rw [fastMixRate_def]
  have hgap : Real.sqrt (1 - gossipLambda2 W) ≤ 1 := by
    rw [← gossipGap_def]
    exact (Real.sqrt_le_sqrt (gossipGap_le_one W)).trans_eq Real.sqrt_one
  have hc1 : 1 - 1 / Real.sqrt 2 ≤ 1 := sub_le_self 1 (by positivity)
  have hc0 : 0 ≤ 1 - 1 / Real.sqrt 2 := by
    have hs2 : 1 ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hdiv : 1 / Real.sqrt 2 ≤ 1 := div_le_one_of_le₀ hs2 (Real.sqrt_nonneg _)
    linarith
  nlinarith [Real.sqrt_nonneg (1 - gossipLambda2 W)]

theorem fastMixBound_nonneg (W : Matrix ι ι ℝ) [Matrix.IsGossipMixing W] (K : ℕ) :
    0 ≤ fastMixBound W K := by
  rw [fastMixBound_def]
  exact mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (fastMixRate_nonneg W) K)

/-- `FastMix` preserves `Matrix.agentMean` for every `K : ℕ` (`lem:FM`, mean invariance). -/
theorem agentMean_fastMix {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : Matrix ι ι ℝ) [Matrix.IsGossipMixing W] (K : ℕ) (Y : PiLp 2 fun _ : ι ↦ E) :
    Matrix.agentMean (fastMix W K Y) = Matrix.agentMean Y := by
  rw [fastMix_eq_accGossip (Matrix.IsGossipMixing.isHermitian W), agentMean_eq_finiteMean,
    agentMean_eq_finiteMean]
  exact Matrix.finiteMean_accGossip (Matrix.IsGossipMixing.isHermitian W) Y K

/-- Repaired Lemma 2.1 (`lem:FM`): `FastMix` preserves the agent mean and contracts the consensus
residual by `fastMixBound W K = √14 * (1 - (1 - 1 / √2) * √(1 - λ₂(W))) ^ K`. -/
theorem lem_fm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nonempty ι]
    (W : Matrix ι ι ℝ) [Matrix.IsGossipMixing W] (K : ℕ) (Y : PiLp 2 fun _ : ι ↦ E) :
    Matrix.agentMean (fastMix W K Y) = Matrix.agentMean Y ∧
      ‖fastMix W K Y - replicateLp (Matrix.agentMean Y)‖ ≤
        fastMixBound W K * ‖Y - replicateLp (Matrix.agentMean Y)‖ := by
  refine ⟨agentMean_fastMix W K Y, ?_⟩
  let hW := Matrix.IsGossipMixing.isHermitian W
  have hrep : replicateLp (ι := ι) (Matrix.agentMean Y) =
      WithLp.toLp 2 fun _ ↦ TauCeti.finiteMean ℝ Y := by
    rw [agentMean_eq_finiteMean, replicateLp_def]
  rw [fastMix_eq_accGossip hW, hrep, fastMixBound_def, fastMixRate_def,
    gossipLambda2_eq_secondLargestEigenvalue hW, ← Matrix.hermitianSpectralGap_def]
  exact Matrix.norm_accGossip_sub_mean_le hW Y K

/-- Any `ρ ≥ fastMixBound W K` bounds the `FastMix` consensus residual on `Fin m` (valid for all
`m : ℕ`, including `m = 0`). -/
theorem norm_fastMix_sub_replicateLp_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) [Matrix.IsGossipMixing W] (K : ℕ)
    {ρ : ℝ} (hρ : fastMixBound W K ≤ ρ) (Y : PiLp 2 fun _ : Fin m ↦ E) :
    ‖fastMix W K Y - replicateLp (Matrix.agentMean Y)‖ ≤
      ρ * ‖Y - replicateLp (Matrix.agentMean Y)‖ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hz1 : ‖fastMix W K Y - replicateLp (Matrix.agentMean Y)‖ = 0 := by
      rw [← sq_eq_zero_iff, PiLp.norm_sq_eq_of_L2]; simp
    have hz2 : ‖Y - replicateLp (Matrix.agentMean Y)‖ = 0 := by
      rw [← sq_eq_zero_iff, PiLp.norm_sq_eq_of_L2]; simp
    rw [hz1, hz2, mul_zero]
  · let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact ((lem_fm W K Y).2).trans (mul_le_mul_of_nonneg_right hρ (norm_nonneg _))

/-- Explicit logarithmic round bound: `K ≥ ⌈4 √χ log(√14 / ρ)⌉` guarantees `fastMixBound W K ≤ ρ`
for every `ρ > 0`. -/
theorem fastMixBound_le_of_ceil (W : Matrix ι ι ℝ) [Matrix.IsGossipMixing W]
    {ρ : ℝ} (hρ : 0 < ρ) {K : ℕ}
    (hK : Nat.ceil (4 * Real.sqrt (gossipChi W) * Real.log (Real.sqrt 14 / ρ)) ≤ K) :
    fastMixBound W K ≤ ρ := by
  have hs14_pos : (0 : ℝ) < Real.sqrt 14 := Real.sqrt_pos.mpr (by norm_num)
  by_cases hbig : Real.sqrt 14 ≤ ρ
  · rw [fastMixBound_def]
    have hr1 : fastMixRate (gossipLambda2 W) ≤ 1 := by
      rw [fastMixRate_def]
      have hs2 : 1 ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      have hc0 : 0 ≤ 1 - 1 / Real.sqrt 2 := by
        linarith [div_le_one_of_le₀ hs2 (Real.sqrt_nonneg _)]
      exact sub_le_self 1 (mul_nonneg hc0 (Real.sqrt_nonneg _))
    calc Real.sqrt 14 * fastMixRate (gossipLambda2 W) ^ K
        ≤ Real.sqrt 14 * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (fastMixRate_nonneg W) hr1) hs14_pos.le
      _ = Real.sqrt 14 := mul_one _
      _ ≤ ρ := hbig
  · push Not at hbig
    have hgap_pos : 0 < gossipGap W := gossipGap_pos W
    have hsgap_pos : 0 < Real.sqrt (gossipGap W) := Real.sqrt_pos.mpr hgap_pos
    have hquarter : (1 / 4 : ℝ) ≤ 1 - 1 / Real.sqrt 2 := by
      have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hdiv : 1 / Real.sqrt 2 ≤ 3 / 4 := by
        rw [div_le_div_iff₀ hs2_pos (by norm_num)]
        have hs2 : 2 ≤ (3 / 2 : ℝ) ^ 2 := by norm_num
        have hle2 : Real.sqrt 2 ≤ 3 / 2 := by
          refine le_of_sq_le_sq ?_ (by norm_num)
          rwa [Real.sq_sqrt (by norm_num)]
        have hs2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        nlinarith [Real.sqrt_nonneg 2]
      linarith
    have hrate_le : fastMixRate (gossipLambda2 W) ≤ Real.exp (-Real.sqrt (gossipGap W) / 4) := by
      have h1 : fastMixRate (gossipLambda2 W) ≤ 1 - Real.sqrt (gossipGap W) / 4 := by
        rw [fastMixRate_def, ← gossipGap_def]
        linarith [mul_le_mul_of_nonneg_right hquarter hsgap_pos.le]
      have h2 : 1 - Real.sqrt (gossipGap W) / 4 ≤ Real.exp (-Real.sqrt (gossipGap W) / 4) := by
        linarith [Real.add_one_le_exp (-Real.sqrt (gossipGap W) / 4)]
      exact h1.trans h2
    have hK_real : 4 * Real.sqrt (gossipChi W) * Real.log (Real.sqrt 14 / ρ) ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hK)
    have hschi : Real.sqrt (gossipChi W) = (Real.sqrt (gossipGap W))⁻¹ := by
      rw [gossipChi_def, Real.sqrt_inv]
    have hlog_le : Real.log (Real.sqrt 14 / ρ) ≤ (K : ℝ) * Real.sqrt (gossipGap W) / 4 := by
      rw [hschi] at hK_real
      have hm := mul_le_mul_of_nonneg_right hK_real hsgap_pos.le
      have hcancel :
          4 * (Real.sqrt (gossipGap W))⁻¹ * Real.log (Real.sqrt 14 / ρ) *
            Real.sqrt (gossipGap W) =
          4 * Real.log (Real.sqrt 14 / ρ) := by
        field_simp [hsgap_pos.ne']
      linarith
    rw [fastMixBound_def]
    calc Real.sqrt 14 * fastMixRate (gossipLambda2 W) ^ K
        ≤ Real.sqrt 14 * (Real.exp (-Real.sqrt (gossipGap W) / 4)) ^ K :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (fastMixRate_nonneg W) hrate_le K) hs14_pos.le
      _ = Real.sqrt 14 * Real.exp (-(K : ℝ) * Real.sqrt (gossipGap W) / 4) := by
          rw [← Real.exp_nat_mul]; congr 2; ring
      _ ≤ Real.sqrt 14 * Real.exp (-Real.log (Real.sqrt 14 / ρ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hs14_pos.le
      _ = ρ := by
          rw [Real.exp_neg, Real.exp_log (div_pos hs14_pos hρ)]
          field_simp [hs14_pos.ne', hρ.ne']

/-- Counterexample to the literal `FastMix` contraction bound `(1 - √(1 - λ₂(W))) ^ K` in
Lemma 2.1 (`lem:FM`, `main.tex:225-232`): on the connected two-agent gossip matrix
`W = [[4/5, 1/5], [1/5, 4/5]]`, `IsGraphGossipMatrix ⊤ W` and `IsGossipMixing W` hold with
`λ₂(W) = 3/5`, yet at `K = 1` on `z₀ = (1, -1)` the consensus residual `(5/9) * √2` strictly
exceeds `(1 - √(1 - λ₂(W))) * √2`. -/
theorem erratum_lem_fm_counterexample :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 4 / 5 else 1 / 5
    let z₀ : PiLp 2 fun _ : Fin 2 ↦ ℝ :=
      WithLp.toLp 2 fun i ↦ if i = 0 then (1 : ℝ) else -1
    IsGraphGossipMatrix (⊤ : SimpleGraph (Fin 2)) W ∧
      Matrix.IsGossipMixing W ∧
      ¬ (‖fastMix W 1 z₀ - replicateLp (Matrix.agentMean z₀)‖ ≤
        (1 - Real.sqrt (1 - gossipLambda2 W)) ^ 1 *
          ‖z₀ - replicateLp (Matrix.agentMean z₀)‖) := by
  intro W z₀
  have hwit := Matrix.isGossipMixing_finTwo_witness
  dsimp only at hwit
  let _ : Matrix.IsGossipMixing W := hwit.1
  have hW : W.IsHermitian := Matrix.IsGossipMixing.isHermitian W
  have hgraph : IsGraphGossipMatrix (⊤ : SimpleGraph (Fin 2)) W := by
    refine ⟨SimpleGraph.connected_top, Matrix.IsGossipMixing.isSymm W, hwit.1.posSemidef,
      hwit.1.mulVec_const_one,
      fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [W],
      fun i j _ ↦ by fin_cases i <;> fin_cases j <;> norm_num [W],
      fun i j hij hadj ↦ ?_⟩
    simp only [SimpleGraph.top_adj, not_not] at hadj
    exact absurd hadj hij
  refine ⟨hgraph, hwit.1, fun hle ↦ ?_⟩
  obtain ⟨hsle, _, hparam⟩ := hwit.2 hW
  have hmean : Matrix.agentMean z₀ = 0 := by
    rw [Matrix.agentMean_def, Fin.sum_univ_two, Fintype.card_fin]
    simp only [z₀]; norm_num
  have hlam : gossipLambda2 W = 3 / 5 := by
    rw [gossipLambda2_eq_secondLargestEigenvalue hW, hsle]
  have hfm0 : fastMix W 1 z₀ 0 = 5 / 9 := by
    rw [fastMix_def, gossipLambda2_eq_secondLargestEigenvalue hW, hparam,
      Matrix.accGossipState_succ, Matrix.accGossipState_zero]
    simp only [PiLp.sub_apply, PiLp.smul_apply, Matrix.kronIdMap_apply, Fin.sum_univ_two, W, z₀]
    norm_num
  have hfm1 : fastMix W 1 z₀ 1 = -5 / 9 := by
    rw [fastMix_def, gossipLambda2_eq_secondLargestEigenvalue hW, hparam,
      Matrix.accGossipState_succ, Matrix.accGossipState_zero]
    simp only [PiLp.sub_apply, PiLp.smul_apply, Matrix.kronIdMap_apply, Fin.sum_univ_two, W, z₀]
    norm_num
  have hlhs_sq : ‖fastMix W 1 z₀ - replicateLp (Matrix.agentMean z₀)‖ ^ 2 = 50 / 81 := by
    rw [hmean, replicateLp_zero, sub_zero, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, hfm0, hfm1]
    norm_num
  have hz0_sq : ‖z₀ - replicateLp (Matrix.agentMean z₀)‖ ^ 2 = 2 := by
    rw [hmean, replicateLp_zero, sub_zero, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, z₀]
    norm_num
  have hsq_le := pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [hlhs_sq, hlam, pow_one, mul_pow, hz0_sq] at hsq_le
  have hs_gt : (884 / 405 : ℝ) < 4 * Real.sqrt (2 / 5) := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hexp : (1 - Real.sqrt (1 - (3 / 5 : ℝ))) ^ 2 * 2 =
      14 / 5 - 4 * Real.sqrt (2 / 5) := by
    rw [show (1 - (3 / 5 : ℝ)) = 2 / 5 by norm_num]
    have hsq25 : Real.sqrt (2 / 5) ^ 2 = 2 / 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  linarith

end GossipAndFastMix

/-! ### 3. Hilbert and Algebraic Helper Inequalities -/

section HelperInequalities

section InnerHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem two_inner_eq_norm_sq (a b : E) :
    2 * ⟪a, b⟫_ℝ = ‖a + b‖ ^ 2 - ‖a‖ ^ 2 - ‖b‖ ^ 2 := by
  rw [norm_add_sq_real]; ring

theorem two_inner_sub_eq_norm_sq (a b c : E) :
    2 * ⟪a - b, c - a⟫_ℝ = ‖b - c‖ ^ 2 - ‖a - c‖ ^ 2 - ‖a - b‖ ^ 2 := by
  have hid := two_inner_eq_norm_sq (a - b) (c - a)
  have hsum : (a - b) + (c - a) = -(b - c) := by abel
  have hca : c - a = -(a - c) := by abel
  rw [hsum, hca, norm_neg, norm_neg] at hid
  rw [← hca] at hid
  rw [hid]; ring

theorem two_inner_le_young {t : ℝ} (ht : 0 < t) (a b : E) :
    2 * ⟪a, b⟫_ℝ ≤ t * ‖a‖ ^ 2 + t⁻¹ * ‖b‖ ^ 2 := by
  set s : ℝ := Real.sqrt t
  have hs0 : 0 < s := Real.sqrt_pos.mpr ht
  have hs2 : s ^ 2 = t := Real.sq_sqrt ht.le
  have hsi2 : (s⁻¹) ^ 2 = t⁻¹ := by rw [inv_pow, hs2]
  have hsmul : s * s⁻¹ = 1 := mul_inv_cancel₀ hs0.ne'
  have hsq : 0 ≤ ‖s • a - s⁻¹ • b‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hs0.le,
    Real.norm_of_nonneg (inv_nonneg.mpr hs0.le), mul_pow, mul_pow, hs2, hsi2,
    real_inner_smul_left, real_inner_smul_right, ← mul_assoc s s⁻¹ ⟪a, b⟫_ℝ, hsmul,
    one_mul] at hsq
  linarith

theorem convex_combo_norm_sq_split (α : ℝ) (z w z_next z_star : E) :
    2 * ⟪z_next - (α • z + (1 - α) • w), z_star - z_next⟫_ℝ =
      α * ‖z - z_star‖ ^ 2 + (1 - α) * ‖w - z_star‖ ^ 2 - ‖z_next - z_star‖ ^ 2 -
        α * ‖z_next - z‖ ^ 2 - (1 - α) * ‖z_next - w‖ ^ 2 := by
  have hdiff : z_next - (α • z + (1 - α) • w) = α • (z_next - z) + (1 - α) • (z_next - w) := by
    module
  rw [hdiff, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have h1 := two_inner_sub_eq_norm_sq z_next z z_star
  have h2 := two_inner_sub_eq_norm_sq z_next w z_star
  linear_combination α * h1 + (1 - α) * h2

end InnerHelpers

section NormHelpers

variable {E : Type*} [SeminormedAddCommGroup E]

theorem norm_add_two_sq_le (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

theorem norm_add_three_sq_le (a b c : E) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have htri : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_add_le _ _).trans (by gcongr; exact norm_add_le a b)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]

theorem norm_sq_le_weighted_add_sub {t : ℝ} (ht : 0 < t) (a b : E) :
    ‖b‖ ^ 2 ≤ (1 + t) * ‖a‖ ^ 2 + (1 + t⁻¹) * ‖a - b‖ ^ 2 := by
  set s : ℝ := Real.sqrt t
  have hs0 : 0 < s := Real.sqrt_pos.mpr ht
  have hs2 : s ^ 2 = t := Real.sq_sqrt ht.le
  have htri : ‖b‖ ≤ ‖a‖ + ‖a - b‖ := by simpa [sub_sub_cancel] using norm_sub_le a (a - b)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hyoung : 0 ≤ (s * ‖a‖ - s⁻¹ * ‖a - b‖) ^ 2 := sq_nonneg _
  have hy2 : 2 * (‖a‖ * ‖a - b‖) ≤ t * ‖a‖ ^ 2 + t⁻¹ * ‖a - b‖ ^ 2 := by
    have hmul : s * s⁻¹ = 1 := mul_inv_cancel₀ hs0.ne'
    have hinv : (s⁻¹) ^ 2 = t⁻¹ := by rw [inv_pow, hs2]
    nlinarith [hs2, hinv, hmul]
  linarith

theorem sub_sq_split_weighted {t c : ℝ} (ht : 0 < t) (hc : 0 ≤ c) (a b : E) :
    -c * ‖a‖ ^ 2 ≤ -(c / (1 + t)) * ‖b‖ ^ 2 + (c / t) * ‖a - b‖ ^ 2 := by
  have h1t : 0 < 1 + t := by linarith
  have hcoef : 0 ≤ c / (1 + t) := div_nonneg hc h1t.le
  have hle := mul_le_mul_of_nonneg_left (norm_sq_le_weighted_add_sub ht a b) hcoef
  have hid1 : c / (1 + t) * (1 + t) = c := div_mul_cancel₀ c h1t.ne'
  have hid2 : c / (1 + t) * (1 + t⁻¹) = c / t := by field_simp [ht.ne', h1t.ne']; ring
  rw [mul_add, ← mul_assoc, ← mul_assoc, hid1, hid2] at hle
  linarith

end NormHelpers

end HelperInequalities

end Papers.arxiv_2202_00509
