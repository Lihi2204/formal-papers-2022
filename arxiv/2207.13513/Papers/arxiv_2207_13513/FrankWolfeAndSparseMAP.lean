module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Dalle, Léo Baty, Louis Bouvier,
   Axel Parmentier, "Learning with Combinatorial Optimization Layers: a Probabilistic Approach",
   arXiv:2207.13513 (v1), https://arxiv.org/abs/2207.13513. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ConditionalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FrankWolfe.LineSearch
public import Papers.arxiv_2207_13513.Defs
public import Papers.arxiv_2207_13513.SimplexAndRegularization
public import Papers.arxiv_2207_13513.SparseMAPProjection

/-!
# Frank–Wolfe Regularization, Sparsity, and Active-Face Differentiation

Formalization of the Frank–Wolfe components of Section 3.3.3 of
`arXiv:2207.13513v1` under standard Lean axioms, building on `SparseMAPProjection`:

- **Oracle bridge & Frank–Wolfe iterates**: equivalence between `IsMaxOracle` and
  `Optimization.IsLinearMinOracle` on $\mathrm{conv}(\mathcal{V})$, oracle-driven iterates
  `frankWolfeIterate` and sparse weights `frankWolfeWeights` / `frankWolfeProb`, sparsity bound
  $\le k + 1$ active vertices, exact line-search monotonicity (`Optimization.IsExactLineSearchFW`),
  and Jaggi $O(1/k)$ primal suboptimality via `TauCeti.sub_le_of_isFrankWolfeSeqOn`.
- **Sparse Jacobian differentiation** (, eq. `(821)`): active-support
  Jacobian reduction `hasFDerivAt_probLayerExpectation_of_support` and parameterized
  `frankWolfeWeightsParam` differentiability.

## Main declarations

- `Papers.arxiv_2207_13513.IsMaxOracle.isLinearMinOracle_convexHull`,
  `Papers.arxiv_2207_13513.isMaxOracle_of_isLinearMinOracle_convexHull`.
- `Papers.arxiv_2207_13513.frankWolfeWeights`,
  `Papers.arxiv_2207_13513.frankWolfeSupport`,
  `Papers.arxiv_2207_13513.frankWolfeIterate`,
  `Papers.arxiv_2207_13513.frankWolfeProb`,
  `Papers.arxiv_2207_13513.probLayerExpectation_frankWolfeProb_eq_iterate`,
  `Papers.arxiv_2207_13513.card_support_frankWolfeProb_le`.
- `Papers.arxiv_2207_13513.isFrankWolfeSeq_frankWolfeIterate`,
  `Papers.arxiv_2207_13513.isFrankWolfeSeqOn_frankWolfeIterate`,
  `Papers.arxiv_2207_13513.frankWolfeIterate_suboptimality_le_of_hasLipschitzGrad`,
  `Papers.arxiv_2207_13513.antitone_exactLineSearchFW_regularized`.
- `Papers.arxiv_2207_13513.hasFDerivAt_probLayerExpectation_of_support`,
  `Papers.arxiv_2207_13513.hasFDerivAt_probLayerExpectation_of_locally_zero`,
  `Papers.arxiv_2207_13513.frankWolfeWeightsParam`,
  `Papers.arxiv_2207_13513.hasFDerivAt_probLayerExpectation_frankWolfeWeightsParam`,
  `Papers.arxiv_2207_13513.frankWolfe_sparseMAP_joint_witness`.

## Source correspondence

Anchored to `inferopt_paper_v2.tex` (`arXiv:2207.13513v1`,
lines 799–830):  and eq. `(821)`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2207_13513

open Set WithLp
open scoped BigOperators InnerProductSpace NNReal ENNReal Topology

local notation "Euc(" d ")" => EuclideanSpace ℝ (Fin d)

/-! ### Frank-Wolfe algorithm, sparse weights, and Jaggi suboptimality bounds -/

/-- Exact maximization oracle equivalence with `Optimization.IsLinearMinOracle` on
$\mathrm{conv}(\mathcal{V})$: calling `f (θ - g₀)` minimizes $\langle g₀ - \theta, z \rangle$
over $\mathrm{conv}(\mathcal{V})$. -/
theorem IsMaxOracle.isLinearMinOracle_convexHull {d : ℕ} {V : Finset Euc(d)}
    {f : Euc(d) → Euc(d)} (hf : IsMaxOracle V f) (g₀ θ : Euc(d)) :
    Optimization.IsLinearMinOracle (convexHull ℝ (V : Set Euc(d))) (g₀ - θ) (f (θ - g₀)) := by
  have hfor := (isMaxOracle_iff V f).mp hf (θ - g₀)
  refine ⟨subset_convexHull ℝ _ (Finset.mem_coe.mpr hfor.1), fun z hz ↦ ?_⟩
  rw [convexHull_eq_setOf_expectation] at hz
  rcases hz with ⟨q, hq, rfl⟩
  rcases (Finset.isSimplexWeightOn_iff).mp hq with ⟨hq₀, hq₁⟩
  calc
    ⟪g₀ - θ, f (θ - g₀)⟫_ℝ = -⟪θ - g₀, f (θ - g₀)⟫_ℝ := by
      rw [← inner_neg_left, neg_sub]
    _ = -(∑ v ∈ V, q v * ⟪θ - g₀, f (θ - g₀)⟫_ℝ) := by
      rw [← Finset.sum_mul, hq₁, one_mul]
    _ ≤ -(∑ v ∈ V, q v * ⟪θ - g₀, v⟫_ℝ) := by
      refine neg_le_neg (Finset.sum_le_sum fun v hv ↦ ?_)
      exact mul_le_mul_of_nonneg_left (hfor.2 v hv) (hq₀ v hv)
    _ = ⟪g₀ - θ, ∑ v ∈ V, q v • v⟫_ℝ := by
      rw [inner_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [inner_smul_right, ← mul_neg, ← inner_neg_left, neg_sub]

/-- Conversely, an oracle returning vertices in $\mathcal{V}$ that minimize negated directions
over $\mathrm{conv}(\mathcal{V})$ is an exact maximization oracle on $\mathcal{V}$. -/
theorem isMaxOracle_of_isLinearMinOracle_convexHull {d : ℕ} {V : Finset Euc(d)}
    {f : Euc(d) → Euc(d)} (hfV : ∀ u, f u ∈ V)
    (hmin : ∀ u, Optimization.IsLinearMinOracle (convexHull ℝ (V : Set Euc(d))) (-u) (f u)) :
    IsMaxOracle V f := by
  refine (isMaxOracle_iff V f).mpr fun θ ↦ ⟨hfV θ, fun v hv ↦ ?_⟩
  have hle := (hmin θ).2 v (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))
  simpa [inner_neg_left] using hle

/-- Vertex weight sequence generated by $k$ iterations of the Frank-Wolfe algorithm initialized at
$v_0 \in \mathcal{V}$ with selected vertex sequence `atoms` and step sizes $\gamma$. -/
noncomputable def frankWolfeWeights {d : ℕ} (v₀ : Euc(d)) (atoms : ℕ → Euc(d)) (γ : ℕ → ℝ) :
    ℕ → Euc(d) → ℝ
  | 0, v => by classical exact if v = v₀ then 1 else 0
  | k + 1, v => by
      classical
      exact (1 - γ k) * frankWolfeWeights v₀ atoms γ k v + (if v = atoms k then γ k else 0)

/-- Initial Frank-Wolfe weights place unit Dirac mass at $v_0$. -/
@[simp]
theorem frankWolfeWeights_zero {d : ℕ} (v₀ : Euc(d)) (atoms : ℕ → Euc(d)) (γ : ℕ → ℝ)
    (v : Euc(d)) :
    frankWolfeWeights v₀ atoms γ 0 v = by classical exact if v = v₀ then 1 else 0 := by rfl

/-- One-step convex-combination update of `frankWolfeWeights`. -/
@[simp]
theorem frankWolfeWeights_succ {d : ℕ} (v₀ : Euc(d)) (atoms : ℕ → Euc(d)) (γ : ℕ → ℝ)
    (k : ℕ) (v : Euc(d)) :
    frankWolfeWeights v₀ atoms γ (k + 1) v = by
      classical
      exact (1 - γ k) * frankWolfeWeights v₀ atoms γ k v + (if v = atoms k then γ k else 0) := by
  rfl

/-- Explicit upper-bound active support finset of cardinality $\le k + 1$ containing every vertex
with nonzero `frankWolfeWeights`. -/
noncomputable def frankWolfeSupport {d : ℕ} (v₀ : Euc(d)) (atoms : ℕ → Euc(d)) : ℕ → Finset Euc(d)
  | 0 => {v₀}
  | k + 1 => by classical exact insert (atoms k) (frankWolfeSupport v₀ atoms k)

/-- Cardinality of `frankWolfeSupport v₀ atoms k` is at most $k + 1$. -/
theorem card_frankWolfeSupport_le {d : ℕ} (v₀ : Euc(d)) (atoms : ℕ → Euc(d)) (k : ℕ) :
    (frankWolfeSupport v₀ atoms k).card ≤ k + 1 := by
  classical
  induction k with
  | zero => simp [frankWolfeSupport]
  | succ k ih =>
    simpa [frankWolfeSupport] using (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ih 1)

/-- Any vertex outside `frankWolfeSupport v₀ atoms k` carries zero weight in
`frankWolfeWeights v₀ atoms γ k`. -/
theorem frankWolfeWeights_eq_zero_of_notMem_support {d : ℕ} (v₀ : Euc(d))
    (atoms : ℕ → Euc(d)) (γ : ℕ → ℝ) (k : ℕ) {v : Euc(d)}
    (hv : v ∉ frankWolfeSupport v₀ atoms k) :
    frankWolfeWeights v₀ atoms γ k v = 0 := by
  classical
  induction k with
  | zero =>
    have hne : v ≠ v₀ := fun h ↦ hv (by simp [frankWolfeSupport, h])
    simp [hne]
  | succ k ih =>
    have hva : v ≠ atoms k := fun h ↦ hv (by simp [frankWolfeSupport, h])
    have hvk : v ∉ frankWolfeSupport v₀ atoms k := fun h ↦ hv (by simp [frankWolfeSupport, h])
    simp [frankWolfeWeights_succ, hva, ih hvk]

/-- Whenever $v_0 \in \mathcal{V}$, all selected atoms belong to $\mathcal{V}$, and step sizes lie
in $[0, 1]$, `frankWolfeWeights` defines a valid simplex weight on $\mathcal{V}$. -/
theorem isSimplexWeightOn_frankWolfeWeights {d : ℕ} {V : Finset Euc(d)} {v₀ : Euc(d)}
    {atoms : ℕ → Euc(d)} {γ : ℕ → ℝ} {k : ℕ} (hv₀ : v₀ ∈ V)
    (hatoms : ∀ t < k, atoms t ∈ V) (hγ : ∀ t < k, 0 ≤ γ t ∧ γ t ≤ 1) :
    V.IsSimplexWeightOn (frankWolfeWeights v₀ atoms γ k) := by
  classical
  induction k with
  | zero =>
    rw [Finset.isSimplexWeightOn_iff]
    refine ⟨fun v _ ↦ by simp only [frankWolfeWeights_zero]; split_ifs <;> norm_num, ?_⟩
    simp [Finset.sum_ite_eq', hv₀]
  | succ k ih =>
    have hatom_k : atoms k ∈ V := hatoms k (Nat.lt_succ_self k)
    have hγ_k : 0 ≤ γ k ∧ γ k ≤ 1 := hγ k (Nat.lt_succ_self k)
    rcases (Finset.isSimplexWeightOn_iff).mp
      (ih (fun t ht ↦ hatoms t (Nat.lt_succ_of_lt ht))
        (fun t ht ↦ hγ t (Nat.lt_succ_of_lt ht))) with ⟨hq₀, hq₁⟩
    rw [Finset.isSimplexWeightOn_iff]
    refine ⟨fun v hv ↦ ?_, ?_⟩
    · simp only [frankWolfeWeights_succ]
      refine add_nonneg (mul_nonneg (by linarith [hγ_k.2]) (hq₀ v hv)) ?_
      split_ifs <;> linarith [hγ_k.1]
    · calc
        ∑ v ∈ V, frankWolfeWeights v₀ atoms γ (k + 1) v =
            (1 - γ k) * ∑ v ∈ V, frankWolfeWeights v₀ atoms γ k v +
              ∑ v ∈ V, (if v = atoms k then γ k else 0) := by
          simp [frankWolfeWeights_succ, Finset.sum_add_distrib, Finset.mul_sum]
        _ = (1 - γ k) * 1 + γ k := by simp [hq₁, Finset.sum_ite_eq', hatom_k]
        _ = 1 := by ring

/-- Expectation step recurrence for `frankWolfeWeights`. -/
theorem probLayerExpectation_frankWolfeWeights_succ {d : ℕ} {V : Finset Euc(d)}
    (v₀ : Euc(d)) (atoms : ℕ → Euc(d)) (γ : ℕ → ℝ) (k : ℕ) (hatom : atoms k ∈ V)
    (θ : Euc(d)) :
    probLayerExpectation V (fun v _ ↦ frankWolfeWeights v₀ atoms γ (k + 1) v) θ =
      (1 - γ k) • probLayerExpectation V (fun v _ ↦ frankWolfeWeights v₀ atoms γ k v) θ +
        γ k • atoms k := by
  classical
  simp only [probLayerExpectation_def, frankWolfeWeights_succ, add_smul, mul_smul,
    Finset.sum_add_distrib, ← Finset.smul_sum]
  congr 1
  have hite : ∀ v : Euc(d),
      (if v = atoms k then γ k else 0) • v = if v = atoms k then γ k • atoms k else 0 := by
    intro v; split_ifs with hv <;> simp [hv]
  simp [hite, Finset.sum_ite_eq', hatom]

/-- Sparsity of `frankWolfeWeights`: at step $k$, at most $k + 1$ vertices carry nonzero weight. -/
theorem card_support_frankWolfeWeights_le {d : ℕ} (V : Finset Euc(d)) (v₀ : Euc(d))
    (atoms : ℕ → Euc(d)) (γ : ℕ → ℝ) (k : ℕ) :
    by classical exact (V.filter (fun v ↦ frankWolfeWeights v₀ atoms γ k v ≠ 0)).card ≤ k + 1 := by
  classical
  refine (Finset.card_le_card fun v hv ↦ ?_).trans (card_frankWolfeSupport_le v₀ atoms k)
  by_contra hnot
  exact (Finset.mem_filter.mp hv).2 (frankWolfeWeights_eq_zero_of_notMem_support v₀ atoms γ k hnot)

/-- Frank-Wolfe iterate trajectory minimizing $\Omega(\mu) - \langle \theta, \mu \rangle$ over
$\mathrm{conv}(\mathcal{V})$ via exact oracle calls `f (θ - gradOmega μ_t)`. -/
noncomputable def frankWolfeIterate {d : ℕ} (f gradOmega : Euc(d) → Euc(d))
    (stepRule : ℕ → Euc(d) → Euc(d) → ℝ) (v₀ θ : Euc(d)) : ℕ → Euc(d)
  | 0 => v₀
  | k + 1 =>
    let μ := frankWolfeIterate f gradOmega stepRule v₀ θ k
    let v := f (θ - gradOmega μ)
    let γ := stepRule k μ v
    (1 - γ) • μ + γ • v

@[simp]
theorem frankWolfeIterate_zero {d : ℕ} (f gradOmega : Euc(d) → Euc(d))
    (stepRule : ℕ → Euc(d) → Euc(d) → ℝ) (v₀ θ : Euc(d)) :
    frankWolfeIterate f gradOmega stepRule v₀ θ 0 = v₀ := by rfl

/-- Selected oracle atom at Frank-Wolfe iteration `k`. -/
noncomputable def frankWolfeAtom {d : ℕ} (f gradOmega : Euc(d) → Euc(d))
    (stepRule : ℕ → Euc(d) → Euc(d) → ℝ) (v₀ θ : Euc(d)) (k : ℕ) : Euc(d) :=
  f (θ - gradOmega (frankWolfeIterate f gradOmega stepRule v₀ θ k))

/-- Selected step size at Frank-Wolfe iteration `k`. -/
noncomputable def frankWolfeStep {d : ℕ} (f gradOmega : Euc(d) → Euc(d))
    (stepRule : ℕ → Euc(d) → Euc(d) → ℝ) (v₀ θ : Euc(d)) (k : ℕ) : ℝ :=
  stepRule k (frankWolfeIterate f gradOmega stepRule v₀ θ k)
    (frankWolfeAtom f gradOmega stepRule v₀ θ k)

@[simp]
theorem frankWolfeIterate_succ {d : ℕ} (f gradOmega : Euc(d) → Euc(d))
    (stepRule : ℕ → Euc(d) → Euc(d) → ℝ) (v₀ θ : Euc(d)) (k : ℕ) :
    frankWolfeIterate f gradOmega stepRule v₀ θ (k + 1) =
      (1 - frankWolfeStep f gradOmega stepRule v₀ θ k) •
          frankWolfeIterate f gradOmega stepRule v₀ θ k +
        frankWolfeStep f gradOmega stepRule v₀ θ k •
          frankWolfeAtom f gradOmega stepRule v₀ θ k := by rfl

/-- Sparse Frank-Wolfe vertex distribution $\widehat{p}_\Omega^{\mathrm{FW}}(v \mid \theta)$
generated after $k$ iterations from $v_0 \in \mathcal{V}$. -/
noncomputable def frankWolfeProb {d : ℕ} (f gradOmega : Euc(d) → Euc(d))
    (stepRule : ℕ → Euc(d) → Euc(d) → ℝ) (v₀ : Euc(d)) (k : ℕ) (v θ : Euc(d)) : ℝ :=
  frankWolfeWeights v₀ (frankWolfeAtom f gradOmega stepRule v₀ θ)
    (frankWolfeStep f gradOmega stepRule v₀ θ) k v

theorem frankWolfeProb_def {d : ℕ} (f gradOmega : Euc(d) → Euc(d))
    (stepRule : ℕ → Euc(d) → Euc(d) → ℝ) (v₀ : Euc(d)) (k : ℕ) (v θ : Euc(d)) :
    frankWolfeProb f gradOmega stepRule v₀ k v θ =
      frankWolfeWeights v₀ (frankWolfeAtom f gradOmega stepRule v₀ θ)
        (frankWolfeStep f gradOmega stepRule v₀ θ) k v := by rfl

/-- Validity of `frankWolfeProb` as a simplex weight distribution on $\mathcal{V}$. -/
theorem isSimplexWeightOn_frankWolfeProb {d : ℕ} {V : Finset Euc(d)}
    {f : Euc(d) → Euc(d)} (gradOmega : Euc(d) → Euc(d))
    {stepRule : ℕ → Euc(d) → Euc(d) → ℝ} {v₀ : Euc(d)} (hv₀ : v₀ ∈ V)
    (hfV : ∀ u, f u ∈ V) (hstep : ∀ k μ v, stepRule k μ v ∈ Set.Icc (0 : ℝ) 1)
    (k : ℕ) (θ : Euc(d)) :
    V.IsSimplexWeightOn (fun v ↦ frankWolfeProb f gradOmega stepRule v₀ k v θ) :=
  isSimplexWeightOn_frankWolfeWeights hv₀ (fun _ _ ↦ hfV _) (fun _ _ ↦ hstep _ _ _)

/-- Exact equality between the expectation of `frankWolfeProb` and the $k$-th Frank-Wolfe
iterate optimizing $\Omega(\mu) - \langle \theta, \mu \rangle$. -/
theorem probLayerExpectation_frankWolfeProb_eq_iterate {d : ℕ} {V : Finset Euc(d)}
    {f gradOmega : Euc(d) → Euc(d)} {stepRule : ℕ → Euc(d) → Euc(d) → ℝ}
    {v₀ : Euc(d)} (hv₀ : v₀ ∈ V) (hfV : ∀ u, f u ∈ V) (k : ℕ) (θ : Euc(d)) :
    probLayerExpectation V (frankWolfeProb f gradOmega stepRule v₀ k) θ =
      frankWolfeIterate f gradOmega stepRule v₀ θ k := by
  classical
  induction k with
  | zero =>
    simp [probLayerExpectation_def, frankWolfeProb_def, Finset.sum_ite_eq', hv₀]
  | succ k ih =>
    simp only [probLayerExpectation_def, frankWolfeProb_def] at ih ⊢
    have hsucc := probLayerExpectation_frankWolfeWeights_succ v₀
      (frankWolfeAtom f gradOmega stepRule v₀ θ)
      (frankWolfeStep f gradOmega stepRule v₀ θ) k (hfV _) θ
    simp only [probLayerExpectation_def] at hsucc
    rw [hsucc, ih]
    exact (frankWolfeIterate_succ f gradOmega stepRule v₀ θ k).symm

/-- Sparsity of `frankWolfeProb`: at most $k + 1$ vertices have nonzero probability. -/
theorem card_support_frankWolfeProb_le {d : ℕ} (V : Finset Euc(d))
    (f gradOmega : Euc(d) → Euc(d)) (stepRule : ℕ → Euc(d) → Euc(d) → ℝ)
    (v₀ : Euc(d)) (k : ℕ) (θ : Euc(d)) :
    by classical exact (V.filter (fun v ↦ frankWolfeProb f gradOmega stepRule v₀ k v θ ≠ 0)).card ≤
      k + 1 :=
  card_support_frankWolfeWeights_le V v₀ _ _ k

/-- Oracle-driven Frank-Wolfe trajectory certificate for `Optimization.IsFrankWolfeSeq` on
$\mathrm{conv}(\mathcal{V})$ with gradient field $\mu \mapsto \nabla\Omega(\mu) - \theta$. -/
theorem isFrankWolfeSeq_frankWolfeIterate {d : ℕ} {V : Finset Euc(d)}
    {f : Euc(d) → Euc(d)} (hf : IsMaxOracle V f) (gradOmega : Euc(d) → Euc(d))
    {stepRule : ℕ → Euc(d) → Euc(d) → ℝ} {v₀ : Euc(d)} (hv₀ : v₀ ∈ V)
    (hstep : ∀ k μ v, stepRule k μ v ∈ Set.Icc (0 : ℝ) 1) (θ : Euc(d)) :
    Optimization.IsFrankWolfeSeq (convexHull ℝ (V : Set Euc(d))) (fun μ ↦ gradOmega μ - θ)
      (frankWolfeIterate f gradOmega stepRule v₀ θ)
      (frankWolfeAtom f gradOmega stepRule v₀ θ)
      (frankWolfeStep f gradOmega stepRule v₀ θ) := by
  refine ⟨subset_convexHull ℝ _ (Finset.mem_coe.mpr hv₀), fun t ↦ ?_⟩
  refine ⟨hf.isLinearMinOracle_convexHull _ θ, hstep _ _ _, rfl⟩

/-- With standard Jaggi step sizes $\gamma_k = 2 / (k + 2)$ (`TauCeti.frankWolfeStepSize`), the
oracle-driven iterate sequence forms an exact `TauCeti.IsFrankWolfeSeqOn` trajectory on
$\mathrm{conv}(\mathcal{V})$. -/
theorem isFrankWolfeSeqOn_frankWolfeIterate {d : ℕ} {V : Finset Euc(d)}
    {f : Euc(d) → Euc(d)} (hf : IsMaxOracle V f) (gradOmega : Euc(d) → Euc(d))
    {v₀ : Euc(d)} (hv₀ : v₀ ∈ V) (Ccurv : ℝ) (θ : Euc(d)) :
    TauCeti.IsFrankWolfeSeqOn (convexHull ℝ (V : Set Euc(d))) Ccurv 0
      (fun μ ↦ (innerSL ℝ (gradOmega μ - θ)).toLinearMap)
      (frankWolfeIterate f gradOmega (fun k _ _ ↦ TauCeti.frankWolfeStepSize k) v₀ θ) := by
  have hfw := isFrankWolfeSeq_frankWolfeIterate hf gradOmega hv₀
    (fun k _ _ ↦ TauCeti.frankWolfeStepSize_mem_Icc k) θ
  rw [TauCeti.isFrankWolfeSeqOn_iff]
  refine ⟨fun k ↦ hfw.mem (convex_convexHull ℝ _) k, fun k ↦ ?_⟩
  have hlin := hfw.oracle k
  refine ⟨_, hlin.1, rfl, fun z hz ↦ ?_⟩
  have hle := hlin.2 z hz
  simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_sub_right, zero_mul,
    mul_zero, add_zero] at hle ⊢
  linarith

/-- Jaggi $O(1/k)$ suboptimality bound for Frank–Wolfe on regularized CO layers: whenever
$\Omega_0$ is convex with $L$-Lipschitz gradient $\nabla\Omega_0$, the $k$-th expectation of
`frankWolfeProb` is within $O(1/k)$ of the maximum of $\langle \theta, \mu \rangle - \Omega_0(\mu)$
over $\mathrm{conv}(\mathcal{V})$. -/
theorem frankWolfeIterate_suboptimality_le_of_hasLipschitzGrad {d : ℕ} {V : Finset Euc(d)}
    {f : Euc(d) → Euc(d)} (hf : IsMaxOracle V f) {Ω₀ : Euc(d) → ℝ} {gradOmega : Euc(d) → Euc(d)}
    {L : ℝ} (hL : 0 ≤ L) (hconv : ConvexOn ℝ Set.univ Ω₀)
    (hsmooth : TauCeti.HasLipschitzGrad L Ω₀ gradOmega)
    {v₀ : Euc(d)} (hv₀ : v₀ ∈ V) (θ : Euc(d)) :
    ∃ Ccurv : ℝ, 0 ≤ Ccurv ∧ ∀ z ∈ convexHull ℝ (V : Set Euc(d)), ∀ {k : ℕ}, 1 ≤ k →
      (⟪θ, z⟫_ℝ - Ω₀ z) -
        (⟪θ, probLayerExpectation V (frankWolfeProb f gradOmega
            (fun t _ _ ↦ TauCeti.frankWolfeStepSize t) v₀ k) θ⟫_ℝ -
          Ω₀ (probLayerExpectation V (frankWolfeProb f gradOmega
            (fun t _ _ ↦ TauCeti.frankWolfeStepSize t) v₀ k) θ)) ≤
        2 * Ccurv / ((k : ℝ) + 2) := by
  let K : Set Euc(d) := convexHull ℝ (V : Set Euc(d))
  let φ : Euc(d) → ℝ := fun μ ↦ Ω₀ μ - ⟪θ, μ⟫_ℝ
  let dφ : Euc(d) → Euc(d) →ₗ[ℝ] ℝ := fun μ ↦ (innerSL ℝ (gradOmega μ - θ)).toLinearMap
  have hgrad_φ : ∀ μ, HasFDerivAt φ (innerSL ℝ (gradOmega μ - θ)) μ := fun μ ↦ by
    have hdiff : HasFDerivAt Ω₀ (innerSL ℝ (gradOmega μ)) μ :=
      TauCeti.HasLipschitzGrad.hasFDerivAt hsmooth μ
    exact (hdiff.sub (innerSL ℝ θ).hasFDerivAt).congr_fderiv (by ext v; simp)
  have hconv_φ : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h := hconv.2 (mem_univ x) (mem_univ y) ha hb hab
    simp only [φ, smul_eq_mul, inner_add_right, inner_smul_right] at h ⊢; linarith
  have hquad : ∀ x ∈ K, ∀ y ∈ K, φ y ≤ φ x + dφ x (y - x) + L / 2 * ‖y - x‖ ^ 2 := by
    intro x _ y _
    have hq := TauCeti.HasLipschitzGrad.apply_le_add_inner_add_div_norm_sq hsmooth x y
    simp only [φ, dφ, ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_sub_left,
      inner_sub_right] at hq ⊢
    linarith [real_inner_comm θ x, real_inner_comm θ y]
  have hsupp : ∀ y ∈ K, ∀ w ∈ K, φ y + dφ y (w - y) ≤ φ w := fun y _ w _ ↦ by
    simpa [dφ, inner_sub_left] using hconv_φ.add_inner_le_of_hasFDerivAt
      (g := fun μ ↦ gradOmega μ - θ) (hgrad_φ y) w
  have hKbdd : Bornology.IsBounded K := (V.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isBounded
  have hcurv := TauCeti.hasJaggiCurvatureOn_of_isBounded_quad_upper_bound
    (convex_convexHull ℝ _) hKbdd hL hquad
  refine ⟨L * Metric.diam K ^ 2, hcurv.nonneg, fun z hz {k} hk ↦ ?_⟩
  have hseq := isFrankWolfeSeqOn_frankWolfeIterate hf gradOmega hv₀ (L * Metric.diam K ^ 2) θ
  have hsub := TauCeti.sub_le_of_isFrankWolfeSeqOn (le_refl 0) hcurv hsupp hseq hz hk
  rw [probLayerExpectation_frankWolfeProb_eq_iterate hv₀
    (fun u ↦ ((isMaxOracle_iff V f).mp hf u).1) k θ]
  dsimp only [K]; dsimp only [φ] at hsub
  rw [add_zero, mul_one] at hsub
  linarith

/-- Exact line-search Frank–Wolfe steps decrease $\Omega_0(\mu_t) - \langle \theta, \mu_t \rangle$
monotonically along exact-oracle trajectories. -/
theorem antitone_exactLineSearchFW_regularized {d : ℕ} {V : Finset Euc(d)}
    {f : Euc(d) → Euc(d)} (hf : IsMaxOracle V f) {Ω₀ : Euc(d) → ℝ} (gradOmega : Euc(d) → Euc(d))
    {v₀ : Euc(d)} (hv₀ : v₀ ∈ V) {stepRule : ℕ → Euc(d) → Euc(d) → ℝ}
    (hstep : ∀ t μ v, stepRule t μ v ∈ Set.Icc (0 : ℝ) 1) (θ : Euc(d))
    (hmin : ∀ t : ℕ, IsMinOn
      (fun η : ℝ ↦
        (Ω₀ ((1 - η) • frankWolfeIterate f gradOmega stepRule v₀ θ t +
            η • frankWolfeAtom f gradOmega stepRule v₀ θ t) -
          ⟪θ, (1 - η) • frankWolfeIterate f gradOmega stepRule v₀ θ t +
            η • frankWolfeAtom f gradOmega stepRule v₀ θ t⟫_ℝ))
      (Set.Icc (0 : ℝ) 1) (frankWolfeStep f gradOmega stepRule v₀ θ t)) :
    Antitone (fun t ↦ Ω₀ (probLayerExpectation V (frankWolfeProb f gradOmega stepRule v₀ t) θ) -
      ⟪θ, probLayerExpectation V (frankWolfeProb f gradOmega stepRule v₀ t) θ⟫_ℝ) := by
  have hex : Optimization.IsExactLineSearchFW (convexHull ℝ (V : Set Euc(d)))
      (fun μ ↦ Ω₀ μ - ⟪θ, μ⟫_ℝ) (fun μ ↦ gradOmega μ - θ)
      (frankWolfeIterate f gradOmega stepRule v₀ θ) :=
    ⟨frankWolfeAtom f gradOmega stepRule v₀ θ, frankWolfeStep f gradOmega stepRule v₀ θ,
      isFrankWolfeSeq_frankWolfeIterate hf gradOmega hv₀ hstep θ, hmin⟩
  have hfun : (fun t ↦
      Ω₀ (probLayerExpectation V (frankWolfeProb f gradOmega stepRule v₀ t) θ) -
        ⟪θ, probLayerExpectation V (frankWolfeProb f gradOmega stepRule v₀ t) θ⟫_ℝ) =
      (fun μ ↦ Ω₀ μ - ⟪θ, μ⟫_ℝ) ∘ frankWolfeIterate f gradOmega stepRule v₀ θ :=
    funext fun t ↦ by
      rw [probLayerExpectation_frankWolfeProb_eq_iterate hv₀
        (fun u ↦ ((isMaxOracle_iff V f).mp hf u).1) t θ]; rfl
  rw [hfun]
  exact hex.antitone

/-! ### Sparse Jacobian differentiation (eq. `(821)`) and joint witness -/

/-- Sparse Jacobian reduction (eq. `(821)`): when vertex probability gradients vanish outside
an active vertex finset `S ⊆ V`, the probabilistic CO layer Jacobian sums solely over `S`. -/
theorem hasFDerivAt_probLayerExpectation_of_support {d : ℕ} {V S : Finset Euc(d)}
    (hSV : S ⊆ V) (p : Euc(d) → Euc(d) → ℝ) (gp : Euc(d) → Euc(d)) (θ : Euc(d))
    (hp : ∀ v ∈ V, HasGradientAt (p v) (gp v) θ)
    (hzero : ∀ v ∈ V, v ∉ S → gp v = 0) :
    HasFDerivAt (probLayerExpectation V p) (∑ v ∈ S, Optimization.rankOneCLM v (gp v)) θ := by
  refine (hasFDerivAt_probLayerExpectation V p gp θ hp).congr_fderiv ?_
  refine (Finset.sum_subset hSV fun v hv hvn ↦ ?_).symm
  rw [hzero v hv hvn]; ext x i; simp

/-- Sparse Jacobian reduction (eq. `(821)`) under local active-support vanishing: if $p(v, \cdot)$
vanishes in a neighborhood of $\theta$ outside `S ⊆ V`, the Jacobian sums only over `S`. -/
theorem hasFDerivAt_probLayerExpectation_of_locally_zero {d : ℕ} {V S : Finset Euc(d)}
    (hSV : S ⊆ V) (p : Euc(d) → Euc(d) → ℝ) (gp : Euc(d) → Euc(d)) (θ : Euc(d))
    (hp : ∀ v ∈ S, HasGradientAt (p v) (gp v) θ)
    (hzero : ∀ v ∈ V, v ∉ S → p v =ᶠ[𝓝 θ] 0) :
    HasFDerivAt (probLayerExpectation V p) (∑ v ∈ S, Optimization.rankOneCLM v (gp v)) θ := by
  classical
  refine (hasFDerivAt_probLayerExpectation_of_support hSV p
    (fun v ↦ if v ∈ S then gp v else 0) θ (fun v hv ↦ ?_)
    (fun v _ hvn ↦ by simp [hvn])).congr_fderiv
      (Finset.sum_congr rfl fun v hv ↦ by simp [hv])
  by_cases hvs : v ∈ S
  · simp [hvs, hp v hvs]
  · simp only [hvs, ↓reduceIte]
    exact (hasGradientAt_const θ (0 : ℝ)).congr_of_eventuallyEq (hzero v hv hvs)

/-- Frank–Wolfe vertex weights with $\theta$-dependent differentiable step sizes $\gamma_t(\theta)$
along a fixed active atom sequence `atoms` (active-face differentiation of eq. `(821)`). -/
noncomputable def frankWolfeWeightsParam {d : ℕ} (v₀ : Euc(d)) (atoms : ℕ → Euc(d))
    (γ : ℕ → Euc(d) → ℝ) (k : ℕ) (v θ : Euc(d)) : ℝ :=
  frankWolfeWeights v₀ atoms (fun t ↦ γ t θ) k v

/-- Recursive exact $\theta$-gradient of `frankWolfeWeightsParam`. -/
noncomputable def frankWolfeWeightsGrad {d : ℕ} (v₀ : Euc(d)) (atoms : ℕ → Euc(d))
    (γ : ℕ → Euc(d) → ℝ) (gγ : ℕ → Euc(d) → Euc(d)) : ℕ → Euc(d) → Euc(d) → Euc(d)
  | 0, _, _ => 0
  | k + 1, v, θ =>
      (1 - γ k θ) • frankWolfeWeightsGrad v₀ atoms γ gγ k v θ +
        ((by classical exact if v = atoms k then (1 : ℝ) else 0) -
          frankWolfeWeightsParam v₀ atoms γ k v θ) • gγ k θ

/-- Outside `frankWolfeSupport v₀ atoms k`, the gradient `frankWolfeWeightsGrad` vanishes. -/
theorem frankWolfeWeightsGrad_eq_zero_of_notMem_support {d : ℕ} (v₀ : Euc(d))
    (atoms : ℕ → Euc(d)) (γ : ℕ → Euc(d) → ℝ) (gγ : ℕ → Euc(d) → Euc(d)) (k : ℕ)
    {v : Euc(d)} (hv : v ∉ frankWolfeSupport v₀ atoms k) (θ : Euc(d)) :
    frankWolfeWeightsGrad v₀ atoms γ gγ k v θ = 0 := by
  classical
  induction k with
  | zero => rfl
  | succ k ih =>
    have hva : v ≠ atoms k := fun h ↦ hv (by simp [frankWolfeSupport, h])
    have hvk : v ∉ frankWolfeSupport v₀ atoms k := fun h ↦ hv (by simp [frankWolfeSupport, h])
    simp [frankWolfeWeightsGrad, ih hvk, hva, frankWolfeWeightsParam,
      frankWolfeWeights_eq_zero_of_notMem_support v₀ atoms (fun t ↦ γ t θ) k hvk]

/-- Product-rule gradient identity for `frankWolfeWeightsParam` when step sizes $\gamma_t$ are
differentiable wrt $\theta$. -/
theorem hasGradientAt_frankWolfeWeightsParam {d : ℕ} (v₀ : Euc(d)) (atoms : ℕ → Euc(d))
    {γ : ℕ → Euc(d) → ℝ} {gγ : ℕ → Euc(d) → Euc(d)} {k : ℕ} {θ : Euc(d)}
    (hγ : ∀ t < k, HasGradientAt (γ t) (gγ t θ) θ) (v : Euc(d)) :
    HasGradientAt (frankWolfeWeightsParam v₀ atoms γ k v)
      (frankWolfeWeightsGrad v₀ atoms γ gγ k v θ) θ := by
  classical
  induction k with
  | zero =>
    rw [show frankWolfeWeightsParam v₀ atoms γ 0 v = fun _ ↦ (if v = v₀ then (1 : ℝ) else 0) from
      funext fun _ ↦ by simp [frankWolfeWeightsParam]]
    simpa [frankWolfeWeightsGrad] using hasGradientAt_const θ (if v = v₀ then (1 : ℝ) else 0)
  | succ k ih =>
    have hγ_k := hγ k (Nat.lt_succ_self k)
    have hih := ih (fun t ht ↦ hγ t (Nat.lt_succ_of_lt ht))
    have hfun : frankWolfeWeightsParam v₀ atoms γ (k + 1) v = fun θ' ↦
        (1 - γ k θ') * frankWolfeWeightsParam v₀ atoms γ k v θ' +
          (if v = atoms k then (1 : ℝ) else 0) * γ k θ' := funext fun θ' ↦ by
      simp only [frankWolfeWeightsParam, frankWolfeWeights_succ]
      split_ifs <;> ring
    rw [hfun, hasGradientAt_iff_hasFDerivAt]
    have h1 := ((hasGradientAt_const θ (1 : ℝ)).hasFDerivAt.sub hγ_k.hasFDerivAt).mul
      hih.hasFDerivAt
    have h2 := hγ_k.hasFDerivAt.const_mul (if v = atoms k then (1 : ℝ) else 0)
    refine (h1.add h2).congr_fderiv ?_
    ext x
    simp only [add_apply, smul_apply, sub_apply, Pi.sub_apply, InnerProductSpace.toDual_apply_apply,
      inner_zero_left, zero_sub, smul_eq_mul, frankWolfeWeightsGrad, inner_add_left,
      inner_smul_left, RCLike.conj_to_real]
    ring

/-- Sparse Jacobian formula (eq. `(821)`) for `frankWolfeWeightsParam` and any locally agreeing
`p`: the Jacobian sums solely over active vertices `V ∩ frankWolfeSupport v₀ atoms k` of size
$\le k + 1$. -/
theorem hasFDerivAt_probLayerExpectation_frankWolfeWeightsParam {d : ℕ} (V : Finset Euc(d))
    (v₀ : Euc(d)) (atoms : ℕ → Euc(d)) {γ : ℕ → Euc(d) → ℝ} {gγ : ℕ → Euc(d) → Euc(d)}
    {k : ℕ} {θ : Euc(d)} (hγ : ∀ t < k, HasGradientAt (γ t) (gγ t θ) θ) :
    HasFDerivAt (probLayerExpectation V (frankWolfeWeightsParam v₀ atoms γ k))
      (∑ v ∈ V ∩ frankWolfeSupport v₀ atoms k,
        Optimization.rankOneCLM v (frankWolfeWeightsGrad v₀ atoms γ gγ k v θ)) θ ∧
      (V ∩ frankWolfeSupport v₀ atoms k).card ≤ k + 1 := by
  refine ⟨hasFDerivAt_probLayerExpectation_of_support Finset.inter_subset_left
    (frankWolfeWeightsParam v₀ atoms γ k) (fun v ↦ frankWolfeWeightsGrad v₀ atoms γ gγ k v θ)
    θ (fun v _ ↦ hasGradientAt_frankWolfeWeightsParam v₀ atoms hγ v) (fun v hv hvn ↦ ?_),
    (Finset.card_le_card Finset.inter_subset_right).trans
      (card_frankWolfeSupport_le v₀ atoms k)⟩
  exact frankWolfeWeightsGrad_eq_zero_of_notMem_support v₀ atoms γ gγ k
    (fun hmem ↦ hvn (Finset.mem_inter.mpr ⟨hv, hmem⟩)) θ

/-- Local active-face specialization of eq. `(821)` for an arbitrary `p` agreeing near $\theta$
with `frankWolfeWeightsParam`. -/
theorem hasFDerivAt_probLayerExpectation_of_eventuallyEq_frankWolfe {d : ℕ}
    {V : Finset Euc(d)} {p : Euc(d) → Euc(d) → ℝ} (v₀ : Euc(d)) (atoms : ℕ → Euc(d))
    {γ : ℕ → Euc(d) → ℝ} {gγ : ℕ → Euc(d) → Euc(d)} {k : ℕ} {θ : Euc(d)}
    (hγ : ∀ t < k, HasGradientAt (γ t) (gγ t θ) θ)
    (heq : ∀ v ∈ V, p v =ᶠ[𝓝 θ] frankWolfeWeightsParam v₀ atoms γ k v) :
    HasFDerivAt (probLayerExpectation V p)
      (∑ v ∈ V ∩ frankWolfeSupport v₀ atoms k,
        Optimization.rankOneCLM v (frankWolfeWeightsGrad v₀ atoms γ gγ k v θ)) θ := by
  have hmain := (hasFDerivAt_probLayerExpectation_frankWolfeWeightsParam V v₀ atoms hγ).1
  refine hmain.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ θ' in 𝓝 θ, ∀ v ∈ V, p v θ' = frankWolfeWeightsParam v₀ atoms γ k v θ' :=
    (Filter.eventually_all_finset V).mpr heq
  exact hev.mono fun θ' hθ' ↦ by
    simp only [probLayerExpectation_def]
    exact Finset.sum_congr rfl fun v hv ↦ by rw [hθ' v hv]

/-- Joint non-vacuity witness on $\Delta^2 = \mathrm{conv}(\{\mathrm{e}_0, \mathrm{e}_1\})$
verifying SparseMAP equivalence with `Optimization.projSimplex`, strong semismoothness,
`TauCeti.IsFrankWolfeSeqOn` with Jaggi $O(1/k)$ convergence, sparsity $\le k + 1$, and Blondel
App. C projected-gradient fixed-point optimality. -/
theorem frankWolfe_sparseMAP_joint_witness :
    let V := basisVertices 2
    let f := canonicalMaxOracle V (basisVertices_nonempty (by decide))
    let θ : Euc(2) := toLp 2 ![2, 0]
    let pStar : EuclideanSpace ℝ V := toLp 2 (fun _ : V ↦ (1 / 2 : ℝ))
    let μFW := frankWolfeIterate f id (fun k _ _ ↦ TauCeti.frankWolfeStepSize k)
      (basisVec 0) θ
    IsUniqueRegularizedMaximizer (halfSqNormOmega V) θ (Optimization.projSimplex θ) ∧
      Optimization.IsStronglySemismoothWrtAt (Optimization.projSimplex (d := Fin 2))
        Optimization.hsJacobianSimplex θ ∧
      TauCeti.IsFrankWolfeSeqOn (convexHull ℝ (V : Set Euc(2))) 4 0
        (fun μ ↦ (innerSL ℝ (id μ - θ)).toLinearMap) μFW ∧
      probLayerExpectation V (frankWolfeProb f id
        (fun k _ _ ↦ TauCeti.frankWolfeStepSize k) (basisVec 0) 2) θ = μFW 2 ∧
      (by classical exact (V.filter (fun v ↦ frankWolfeProb f id
        (fun k _ _ ↦ TauCeti.frankWolfeStepSize k) (basisVec 0) 2 v θ ≠ 0)).card ≤ 3) ∧
      pStar ∈ Optimization.stdSimplex V ∧
      (simplexExpectationMap V pStar = toLp 2 ![1 / 2, 1 / 2]) ∧
      IsRegularizedMaximizer (halfSqNormOmega V) (toLp 2 ![1, 1]) (simplexExpectationMap V pStar) ∧
      pStar = Optimization.projSimplex
        (pStar - (1 : ℝ) • simplexPullbackGrad V id (toLp 2 ![1, 1]) pStar) := by
  intro V f θ pStar μFW
  have hV : V.Nonempty := basisVertices_nonempty (by decide)
  have hf := isMaxOracle_canonicalMaxOracle V hV
  have hss := isStronglySemismooth_projSimplex_sparseMAP (d := 2) (by decide) θ
  have hp_mem : pStar ∈ Optimization.stdSimplex V := by
    rw [Optimization.mem_stdSimplex_iff]
    refine ⟨fun _ ↦ by norm_num, ?_⟩
    change ∑ v ∈ V.attach, (1 / 2 : ℝ) = 1
    rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
    have hcard : V.card = 2 := by
      dsimp [V]
      rw [basisVertices_eq_image, Finset.card_image_of_injective _ (basisVec_injective 2),
        Finset.card_fin]
    rw [hcard]; norm_num
  have hSexp : simplexExpectationMap V pStar = toLp 2 ![1 / 2, 1 / 2] := by
    rw [simplexExpectationMap_apply, Finset.univ_eq_attach]
    have heq : ∑ v ∈ V.attach, pStar v • v.1 = ∑ v ∈ V, (1 / 2 : ℝ) • v := by
      rw [← Finset.sum_attach (s := V) (f := fun v ↦ (1 / 2 : ℝ) • v)]
    rw [heq, sum_basisVertices]
    ext i; fin_cases i <;> simp [Fin.sum_univ_two, basisVec_apply]
  have hmax_p : IsRegularizedMaximizer (halfSqNormOmega V) (toLp 2 ![1, 1])
      (simplexExpectationMap V pStar) := by
    have heq_p : simplexExpectationMap V pStar = Optimization.projSimplex (toLp 2 ![1, 1]) := by
      have : Nonempty (Fin 2) := ⟨0⟩
      rw [hSexp]
      refine Optimization.eq_projSimplex_of_eq_max (lam := (1 / 2 : ℝ)) (fun i ↦ ?_) ?_
      · fin_cases i <;> norm_num
      · norm_num [Fin.sum_univ_two]
    rw [heq_p]
    exact ((isRegularizedMaximizer_halfSqNormOmega_basisVertices_iff (d := 2) (by decide)
      (toLp 2 ![1, 1]) _).mpr rfl)
  refine ⟨isUniqueRegularizedMaximizer_halfSqNormOmega_basisVertices (by decide) θ, hss.2.2.1,
    isFrankWolfeSeqOn_frankWolfeIterate hf id (basisVec_mem_basisVertices 0) 4 θ,
    probLayerExpectation_frankWolfeProb_eq_iterate (basisVec_mem_basisVertices 0)
      (fun u ↦ ((isMaxOracle_iff V f).mp hf u).1) 2 θ,
    card_support_frankWolfeProb_le V f id (fun k _ _ ↦ TauCeti.frankWolfeStepSize k)
      (basisVec 0) 2 θ,
    hp_mem, hSexp, hmax_p,
    (isRegularizedMaximizer_halfSqNormOmega_iff_eq_projSimplex hV one_pos _ hp_mem).mp hmax_p⟩

end Papers.arxiv_2207_13513

