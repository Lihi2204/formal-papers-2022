module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Yu, Purnanand Elango, Behçet Açıkmeşe,
   Ufuk Topcu, "Extrapolated Proportional-Integral Projected Gradient Method for Conic
   Optimization", arXiv:2203.04188, https://arxiv.org/abs/2203.04188. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_04188.InfeasibilityDetection

/-!
# Section IV Optimal Control Formulation, Termination Criteria, and Non-Vacuity Witnesses

Formalizes the mathematical definitions and propositions of Section IV (`numerical/numerical.tex`,
"Numerical examples") of Yue Yu, Purnanand Elango, Behçet Açıkmeşe, and Ufuk Topcu, *"Extrapolated
Proportional-Integral Projected Gradient Method for Conic Optimization"* (`arXiv:2203.04188`),
together with concrete 2-dimensional (`n = m = 2`) non-vacuity witnesses for Theorem 1, Lemma 2,
Remark 1, primal-dual optimality (15), primal infeasibility (2), and dual infeasibility (3):

1. **Box constraint set `D = [z_a, z_b]` and normal cone characterization**
   (`numerical/numerical.tex:44, 58-65`):
   - `Papers.arxiv_2203_04188.boxSet`, `Papers.arxiv_2203_04188.nonempty_boxSet`,
     `Papers.arxiv_2203_04188.isClosed_boxSet`, `Papers.arxiv_2203_04188.convex_boxSet`,
     `Papers.arxiv_2203_04188.mem_normalCone_boxSet_iff`.
2. **Feasible termination criterion Eq. (18) implies optimality conditions Eq. (15)**
   (`numerical/numerical.tex:59-65`, `eqn: feasible termination`):
   - `Papers.arxiv_2203_04188.elemMul`, `Papers.arxiv_2203_04188.elemMaxZero`,
     `Papers.arxiv_2203_04188.elemMinZero`, `Papers.arxiv_2203_04188.linfNorm`.
   - `Papers.arxiv_2203_04188.FeasibleTerminationCondition`,
     `Papers.arxiv_2203_04188.isPrimalDualOptimal_of_feasibleTerminationCondition_zero`.
3. **Infeasible termination criterion Eq. (19) and closed-form box infimum**
   (`numerical/numerical.tex:66-70`, `eqn: infeasible termination`):
   - `Papers.arxiv_2203_04188.InfeasibleTerminationCondition`,
     `Papers.arxiv_2203_04188.isPrimalInfeasibilityProof_of_infeasibleTerminationCondition_zero`.
   - `Papers.arxiv_2203_04188.boxMinimizer`, `Papers.arxiv_2203_04188.boxInfValue`,
     `Papers.arxiv_2203_04188.csInf_boxSet_inner_eq_boxInfValue`.
4. **Oscillating masses optimal control conic program setup** (`numerical/numerical.tex:4-48`,
   Eqs. (16)–(17), `opt: opt control`, `eqn: param`):
   - `Papers.arxiv_2203_04188.tridiagLaplacian`,
     `Papers.arxiv_2203_04188.isSymm_tridiagLaplacian`,
     `Papers.arxiv_2203_04188.oscillatingMassesGenerator`,
     `Papers.arxiv_2203_04188.oscillatingMassesP`,
     `Papers.arxiv_2203_04188.oscillatingMassesK`,
     `Papers.arxiv_2203_04188.basicAssumption_oscillatingMasses`.
5. **Non-vacuity witnesses (`n = m = 2`)**:
   - `Papers.arxiv_2203_04188.exists_2d_xpipg_witness`,
   - `Papers.arxiv_2203_04188.exists_2d_primalDualOptimal_witness`,
   - `Papers.arxiv_2203_04188.exists_2d_primalInfeasible_witness`,
   - `Papers.arxiv_2203_04188.exists_2d_dualInfeasible_witness`.
-/

public section

open Filter Topology
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2203_04188

/-! ### Section IV: Box constraints, normal cones, and elementwise operations -/

section BoxAndTermination

variable {n m : ℕ}

/-- Coordinatewise box constraint set `D = {z ∈ ℝ^n | z_a ≤ z ≤ z_b}`
(`numerical/numerical.tex:44, 58-69`). -/
def boxSet (z_a z_b : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∀ i : Fin n, z_a.ofLp i ≤ z.ofLp i ∧ z.ofLp i ≤ z_b.ofLp i}

theorem boxSet_def (z_a z_b : EuclideanSpace ℝ (Fin n)) :
    boxSet z_a z_b =
      {z | ∀ i : Fin n, z_a.ofLp i ≤ z.ofLp i ∧ z.ofLp i ≤ z_b.ofLp i} := by rfl

@[simp] theorem mem_boxSet_iff {z_a z_b z : EuclideanSpace ℝ (Fin n)} :
    z ∈ boxSet z_a z_b ↔ ∀ i : Fin n, z_a.ofLp i ≤ z.ofLp i ∧ z.ofLp i ≤ z_b.ofLp i := by rfl

theorem nonempty_boxSet {z_a z_b : EuclideanSpace ℝ (Fin n)}
    (hle : ∀ i : Fin n, z_a.ofLp i ≤ z_b.ofLp i) :
    (boxSet z_a z_b).Nonempty :=
  ⟨z_a, fun i ↦ ⟨le_rfl, hle i⟩⟩

theorem isClosed_boxSet (z_a z_b : EuclideanSpace ℝ (Fin n)) :
    IsClosed (boxSet z_a z_b) := by
  have h1 : boxSet z_a z_b =
      ⋂ i : Fin n, {z : EuclideanSpace ℝ (Fin n) | z_a.ofLp i ≤ z.ofLp i} ∩
        {z : EuclideanSpace ℝ (Fin n) | z.ofLp i ≤ z_b.ofLp i} := by
    ext z; simp [boxSet_def]
  rw [h1]
  refine isClosed_iInter fun i ↦ IsClosed.inter ?_ ?_
  · exact isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)
  · exact isClosed_le (PiLp.continuous_apply 2 _ i) continuous_const

theorem convex_boxSet (z_a z_b : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (boxSet z_a z_b) := by
  intro x hx y hy a b ha hb hab i
  rcases hx i with ⟨hxa, hxb⟩
  rcases hy i with ⟨hya, hyb⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor
  · calc z_a.ofLp i = (a + b) * z_a.ofLp i := by rw [hab, one_mul]
      _ = a * z_a.ofLp i + b * z_a.ofLp i := by ring
      _ ≤ a * x.ofLp i + b * y.ofLp i :=
          add_le_add (mul_le_mul_of_nonneg_left hxa ha) (mul_le_mul_of_nonneg_left hya hb)
  · calc a * x.ofLp i + b * y.ofLp i
        ≤ a * z_b.ofLp i + b * z_b.ofLp i :=
          add_le_add (mul_le_mul_of_nonneg_left hxb ha) (mul_le_mul_of_nonneg_left hyb hb)
      _ = (a + b) * z_b.ofLp i := by ring
      _ = z_b.ofLp i := by rw [hab, one_mul]

/-- Coordinatewise characterization of the normal cone `N_D(z)` of a box `D = boxSet z_a z_b`
at `z ∈ D`: a vector `u ∈ ℝ^n` belongs to `N_D(z)` if and only if for every coordinate `i`,
`u_i > 0 → z_i = (z_b)_i` and `u_i < 0 → z_i = (z_a)_i`. -/
theorem mem_normalCone_boxSet_iff {z_a z_b z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ boxSet z_a z_b) (u : EuclideanSpace ℝ (Fin n)) :
    u ∈ normalCone (boxSet z_a z_b) z ↔
      ∀ i : Fin n,
        (0 < u.ofLp i → z.ofLp i = z_b.ofLp i) ∧
        (u.ofLp i < 0 → z.ofLp i = z_a.ofLp i) := by
  rw [mem_normalCone_iff]
  refine ⟨fun hu i ↦ ?_, fun h y hy ↦ ?_⟩
  · constructor
    · intro hui_pos
      let y : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 (Function.update z.ofLp i (z_b.ofLp i))
      have hy : y ∈ boxSet z_a z_b := by
        intro j
        by_cases hji : j = i
        · subst hji
          simp only [y, Function.update_self]
          exact ⟨(hz j).1.trans (hz j).2, le_rfl⟩
        · simp only [y, Function.update_of_ne hji]
          exact hz j
      have hinner : ⟪u, y - z⟫_ℝ = u.ofLp i * (z_b.ofLp i - z.ofLp i) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
        rw [Finset.sum_eq_single i]
        · simp [y, mul_comm]
        · intro j _ hji
          simp [y, Function.update_of_ne hji]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      have hle := hu y hy
      rw [hinner] at hle
      have hzb : z.ofLp i ≤ z_b.ofLp i := (hz i).2
      nlinarith
    · intro hui_neg
      let y : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 (Function.update z.ofLp i (z_a.ofLp i))
      have hy : y ∈ boxSet z_a z_b := by
        intro j
        by_cases hji : j = i
        · subst hji
          simp only [y, Function.update_self]
          exact ⟨le_rfl, (hz j).1.trans (hz j).2⟩
        · simp only [y, Function.update_of_ne hji]
          exact hz j
      have hinner : ⟪u, y - z⟫_ℝ = u.ofLp i * (z_a.ofLp i - z.ofLp i) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
        rw [Finset.sum_eq_single i]
        · simp [y, mul_comm]
        · intro j _ hji
          simp [y, Function.update_of_ne hji]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      have hle := hu y hy
      rw [hinner] at hle
      have hza : z_a.ofLp i ≤ z.ofLp i := (hz i).1
      nlinarith
  · rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    simp only [PiLp.sub_apply]
    rcases lt_trichotomy (u.ofLp i) 0 with hlt | heq | hgt
    · have hza : z.ofLp i = z_a.ofLp i := (h i).2 hlt
      have hya : z_a.ofLp i ≤ y.ofLp i := (hy i).1
      nlinarith
    · simp [heq]
    · have hzb : z.ofLp i = z_b.ofLp i := (h i).1 hgt
      have hyb : y.ofLp i ≤ z_b.ofLp i := (hy i).2
      nlinarith

/-- Elementwise product `x ⊙ y` on `EuclideanSpace ℝ (Fin n)` (`numerical/numerical.tex:61-65`). -/
def elemMul (x y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ x.ofLp i * y.ofLp i)

@[simp] theorem ofLp_elemMul (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (elemMul x y).ofLp i = x.ofLp i * y.ofLp i := by rfl

/-- Elementwise positive part `max{0_n, x}` on `EuclideanSpace ℝ (Fin n)`
(`numerical/numerical.tex:61-65`). -/
def elemMaxZero (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ max 0 (x.ofLp i))

@[simp] theorem ofLp_elemMaxZero (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (elemMaxZero x).ofLp i = max 0 (x.ofLp i) := by rfl

/-- Elementwise negative part `min{0_n, x}` on `EuclideanSpace ℝ (Fin n)`
(`numerical/numerical.tex:62-65`). -/
def elemMinZero (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ min 0 (x.ofLp i))

@[simp] theorem ofLp_elemMinZero (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (elemMinZero x).ofLp i = min 0 (x.ofLp i) := by rfl

/-- The `ℓ_∞` norm `‖x‖_∞ = sup_i |x_i|` on `EuclideanSpace ℝ p`, defined via the canonical `Pi`
sup-norm on `x.ofLp : p → ℝ` (`numerical/numerical.tex:31, 60-65`). -/
def linfNorm {p : Type*} [Fintype p] (x : EuclideanSpace ℝ p) : ℝ := ‖x.ofLp‖

theorem linfNorm_def {p : Type*} [Fintype p] (x : EuclideanSpace ℝ p) :
    linfNorm x = ‖x.ofLp‖ := by rfl

theorem linfNorm_nonneg {p : Type*} [Fintype p] (x : EuclideanSpace ℝ p) :
    0 ≤ linfNorm x := norm_nonneg x.ofLp

theorem linfNorm_le_iff {p : Type*} [Fintype p] (x : EuclideanSpace ℝ p) {ε : ℝ} (hε : 0 ≤ ε) :
    linfNorm x ≤ ε ↔ ∀ i : p, |x.ofLp i| ≤ ε := by
  rw [linfNorm_def, pi_norm_le_iff_of_nonneg hε]
  rfl

@[simp] theorem linfNorm_eq_zero_iff {p : Type*} [Fintype p] (x : EuclideanSpace ℝ p) :
    linfNorm x = 0 ↔ x = 0 := by
  rw [linfNorm_def, norm_eq_zero]
  exact ⟨fun h ↦ by ext i; exact congrFun h i, fun h ↦ by subst h; rfl⟩

/-- Feasible termination criterion (18) (`numerical/numerical.tex:59-64`,
`eqn: feasible termination`):
- `‖H z - g‖_∞ ≤ ε_fea`,
- `‖(z_b - z) ⊙ max{0_n, -P z - q - Hᵀ w}‖_∞ ≤ ε_fea`,
- `‖(z_a - z) ⊙ min{0_n, -P z - q - Hᵀ w}‖_∞ ≤ ε_fea`. -/
def FeasibleTerminationCondition (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin m))
    (z_a z_b : EuclideanSpace ℝ (Fin n)) (ε_fea : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin m)) : Prop :=
  linfNorm (matVec H z - g) ≤ ε_fea ∧
    linfNorm (elemMul (z_b - z) (elemMaxZero (-matVec P z - q - matVec Hᵀ w))) ≤ ε_fea ∧
    linfNorm (elemMul (z_a - z) (elemMinZero (-matVec P z - q - matVec Hᵀ w))) ≤ ε_fea

theorem feasibleTerminationCondition_def (P : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin m)) (z_a z_b : EuclideanSpace ℝ (Fin n)) (ε_fea : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin m)) :
    FeasibleTerminationCondition P H q g z_a z_b ε_fea z w =
      (linfNorm (matVec H z - g) ≤ ε_fea ∧
        linfNorm (elemMul (z_b - z) (elemMaxZero (-matVec P z - q - matVec Hᵀ w))) ≤ ε_fea ∧
        linfNorm (elemMul (z_a - z) (elemMinZero (-matVec P z - q - matVec Hᵀ w))) ≤ ε_fea) := by
  rfl

/-- Polar cone of `{0}` is `Set.univ`. -/
@[simp] theorem polarCone_singleton_zero {p : Type*} [Fintype p] :
    polarCone ({0} : Set (EuclideanSpace ℝ p)) = Set.univ := by
  ext w
  simp [mem_polarCone_iff]

/-- Normal cone of `Set.univ` at any `w` contains `0` (and equals `{0}`). -/
theorem zero_mem_normalCone_univ {p : Type*} [Fintype p] (w : EuclideanSpace ℝ p) :
    (0 : EuclideanSpace ℝ p) ∈ normalCone Set.univ w := by
  rw [mem_normalCone_iff]
  exact fun y _ ↦ by simp

/-- **Section IV proposition on feasible termination** (`numerical/numerical.tex:64-65`):
when `ε_fea = 0`, `D = boxSet z_a z_b`, `K = {0}`, and `z ∈ D`, the feasible termination
conditions (18) (`FeasibleTerminationCondition P H q g z_a z_b 0 z w`) imply the primal-dual
optimality conditions (15) (`IsPrimalDualOptimal P H q g (boxSet z_a z_b) {0} z w`). -/
theorem isPrimalDualOptimal_of_feasibleTerminationCondition_zero
    {P : Matrix (Fin n) (Fin n) ℝ} {H : Matrix (Fin m) (Fin n) ℝ}
    {q : EuclideanSpace ℝ (Fin n)} {g : EuclideanSpace ℝ (Fin m)}
    {z_a z_b z : EuclideanSpace ℝ (Fin n)} {w : EuclideanSpace ℝ (Fin m)}
    (hz : z ∈ boxSet z_a z_b)
    (hterm : FeasibleTerminationCondition P H q g z_a z_b 0 z w) :
    IsPrimalDualOptimal P H q g (boxSet z_a z_b) {0} z w := by
  rw [isPrimalDualOptimal_def]
  rcases hterm with ⟨h1, h2, h3⟩
  have hHz : matVec H z - g = 0 :=
    (linfNorm_eq_zero_iff _).mp (le_antisymm h1 (linfNorm_nonneg _))
  have hmax : ∀ i : Fin n,
      (z_b.ofLp i - z.ofLp i) * max 0 ((-matVec P z - q - matVec Hᵀ w).ofLp i) = 0 := by
    intro i
    have hle := (linfNorm_le_iff _ le_rfl).mp h2 i
    exact abs_nonpos_iff.mp hle
  have hmin : ∀ i : Fin n,
      (z_a.ofLp i - z.ofLp i) * min 0 ((-matVec P z - q - matVec Hᵀ w).ofLp i) = 0 := by
    intro i
    have hle := (linfNorm_le_iff _ le_rfl).mp h3 i
    exact abs_nonpos_iff.mp hle
  refine ⟨hz, by simp, ?_, ?_⟩
  · rw [hHz, polarCone_singleton_zero]
    exact zero_mem_normalCone_univ w
  · rw [mem_normalCone_boxSet_iff hz]
    intro i
    set ui := (-matVec P z - q - matVec Hᵀ w).ofLp i
    constructor
    · intro hui_pos
      have hm := hmax i
      change (z_b.ofLp i - z.ofLp i) * max 0 ui = 0 at hm
      rw [max_eq_right hui_pos.le] at hm
      have h0 : z_b.ofLp i - z.ofLp i = 0 := (mul_eq_zero.mp hm).resolve_right hui_pos.ne'
      linarith
    · intro hui_neg
      have hm := hmin i
      change (z_a.ofLp i - z.ofLp i) * min 0 ui = 0 at hm
      rw [min_eq_right hui_neg.le] at hm
      have h0 : z_a.ofLp i - z.ofLp i = 0 := (mul_eq_zero.mp hm).resolve_right hui_neg.ne
      linarith

/-- Infeasible termination criterion (19) (`numerical/numerical.tex:66-68`,
`eqn: infeasible termination`):
`inf_{z ∈ D} ⟪H z - g, w^{j+1} - w^j⟫ + ε_inf > 0`. -/
def InfeasibleTerminationCondition (H : Matrix (Fin m) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin m)) (D : Set (EuclideanSpace ℝ (Fin n)))
    (ε_inf : ℝ) (Δw : EuclideanSpace ℝ (Fin m)) : Prop :=
  BddBelow ((fun z ↦ ⟪matVec H z - g, Δw⟫_ℝ) '' D) ∧
    0 < sInf ((fun z ↦ ⟪matVec H z - g, Δw⟫_ℝ) '' D) + ε_inf

theorem infeasibleTerminationCondition_def (H : Matrix (Fin m) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin m)) (D : Set (EuclideanSpace ℝ (Fin n)))
    (ε_inf : ℝ) (Δw : EuclideanSpace ℝ (Fin m)) :
    InfeasibleTerminationCondition H g D ε_inf Δw =
      (BddBelow ((fun z ↦ ⟪matVec H z - g, Δw⟫_ℝ) '' D) ∧
        0 < sInf ((fun z ↦ ⟪matVec H z - g, Δw⟫_ℝ) '' D) + ε_inf) := by rfl

/-- Closed-form minimizer of `z ↦ ⟪H z - g, Δw⟫` over the box `D = boxSet z_a z_b`
(`numerical/numerical.tex:69-70`). -/
noncomputable def boxMinimizer (H : Matrix (Fin m) (Fin n) ℝ)
    (z_a z_b : EuclideanSpace ℝ (Fin n)) (Δw : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦
    if 0 ≤ (matVec Hᵀ Δw).ofLp i then z_a.ofLp i else z_b.ofLp i)

/-- Closed-form minimum value of `inf_{z ∈ boxSet z_a z_b} ⟪H z - g, Δw⟫`
(`numerical/numerical.tex:69-70`). -/
noncomputable def boxInfValue (H : Matrix (Fin m) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin m)) (z_a z_b : EuclideanSpace ℝ (Fin n))
    (Δw : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (∑ i : Fin n,
    min (z_a.ofLp i * (matVec Hᵀ Δw).ofLp i) (z_b.ofLp i * (matVec Hᵀ Δw).ofLp i)) -
    ⟪g, Δw⟫_ℝ

theorem boxInfValue_def (H : Matrix (Fin m) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin m)) (z_a z_b : EuclideanSpace ℝ (Fin n))
    (Δw : EuclideanSpace ℝ (Fin m)) :
    boxInfValue H g z_a z_b Δw =
      (∑ i : Fin n,
        min (z_a.ofLp i * (matVec Hᵀ Δw).ofLp i) (z_b.ofLp i * (matVec Hᵀ Δw).ofLp i)) -
        ⟪g, Δw⟫_ℝ := by rfl

theorem boxMinimizer_mem_boxSet (H : Matrix (Fin m) (Fin n) ℝ)
    {z_a z_b : EuclideanSpace ℝ (Fin n)} (hle : ∀ i : Fin n, z_a.ofLp i ≤ z_b.ofLp i)
    (Δw : EuclideanSpace ℝ (Fin m)) :
    boxMinimizer H z_a z_b Δw ∈ boxSet z_a z_b := by
  intro i
  dsimp [boxMinimizer]
  split_ifs
  · exact ⟨le_rfl, hle i⟩
  · exact ⟨hle i, le_rfl⟩

theorem inner_boxMinimizer_eq_boxInfValue (H : Matrix (Fin m) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin m)) {z_a z_b : EuclideanSpace ℝ (Fin n)}
    (hle : ∀ i : Fin n, z_a.ofLp i ≤ z_b.ofLp i) (Δw : EuclideanSpace ℝ (Fin m)) :
    ⟪matVec H (boxMinimizer H z_a z_b Δw) - g, Δw⟫_ℝ = boxInfValue H g z_a z_b Δw := by
  rw [inner_sub_left, ← inner_matVec_transpose, boxInfValue_def]
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp [boxMinimizer]
  set c := (matVec Hᵀ Δw).ofLp i
  have h1 := hle i
  split_ifs with hc
  · rw [mul_comm, min_eq_left (mul_le_mul_of_nonneg_right h1 hc)]
  · push Not at hc
    rw [mul_comm, min_eq_right (mul_le_mul_of_nonpos_right h1 hc.le)]

theorem boxInfValue_le_inner_of_mem_boxSet (H : Matrix (Fin m) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin m)) {z_a z_b z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ boxSet z_a z_b) (Δw : EuclideanSpace ℝ (Fin m)) :
    boxInfValue H g z_a z_b Δw ≤ ⟪matVec H z - g, Δw⟫_ℝ := by
  rw [inner_sub_left, ← inner_matVec_transpose, boxInfValue_def]
  refine sub_le_sub_right ?_ _
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases hz i with ⟨hza, hzb⟩
  set c := (matVec Hᵀ Δw).ofLp i
  rw [mul_comm c (z.ofLp i)]
  rcases le_total 0 c with hc | hc
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hza hc)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hzb hc)

theorem bddBelow_boxSet_inner (H : Matrix (Fin m) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin m)) (z_a z_b : EuclideanSpace ℝ (Fin n))
    (Δw : EuclideanSpace ℝ (Fin m)) :
    BddBelow ((fun z ↦ ⟪matVec H z - g, Δw⟫_ℝ) '' boxSet z_a z_b) := by
  refine ⟨boxInfValue H g z_a z_b Δw, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact boxInfValue_le_inner_of_mem_boxSet H g hz Δw

/-- **Closed-form solution for the infimum in Eq. (19) on a box**
(`numerical/numerical.tex:69-70`):
`inf_{z ∈ boxSet z_a z_b} ⟪H z - g, Δw⟫ = boxInfValue H g z_a z_b Δw`. -/
theorem csInf_boxSet_inner_eq_boxInfValue (H : Matrix (Fin m) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin m)) {z_a z_b : EuclideanSpace ℝ (Fin n)}
    (hle : ∀ i : Fin n, z_a.ofLp i ≤ z_b.ofLp i) (Δw : EuclideanSpace ℝ (Fin m)) :
    sInf ((fun z ↦ ⟪matVec H z - g, Δw⟫_ℝ) '' boxSet z_a z_b) =
      boxInfValue H g z_a z_b Δw := by
  refine le_antisymm ?_ ?_
  · rw [← inner_boxMinimizer_eq_boxInfValue H g hle Δw]
    exact csInf_le (bddBelow_boxSet_inner H g z_a z_b Δw)
      ⟨boxMinimizer H z_a z_b Δw, boxMinimizer_mem_boxSet H hle Δw, rfl⟩
  · refine le_csInf ((nonempty_boxSet hle).image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact boxInfValue_le_inner_of_mem_boxSet H g hz Δw

/-- **Section IV proposition on infeasible termination** (`numerical/numerical.tex:68-70`):
when `K = {0}` and `ε_inf = 0`, the infeasible termination condition (19)
(`InfeasibleTerminationCondition H g D 0 Δw`) implies that `Δw` is a proof of primal
infeasibility (2) (`IsPrimalInfeasibilityProof H g D {0} Δw`), and hence the problem is primal
infeasible (`IsPrimalInfeasible H g D {0}`). -/
theorem isPrimalInfeasibilityProof_of_infeasibleTerminationCondition_zero
    {H : Matrix (Fin m) (Fin n) ℝ} {g : EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {Δw : EuclideanSpace ℝ (Fin m)}
    (hterm : InfeasibleTerminationCondition H g D 0 Δw) :
    IsPrimalInfeasibilityProof H g D {0} Δw := by
  rcases hterm with ⟨hbddD, hpos⟩
  rw [add_zero] at hpos
  rw [isPrimalInfeasibilityProof_iff]
  have himg : ((fun y : EuclideanSpace ℝ (Fin m) ↦ ⟪y, Δw⟫_ℝ) '' ({0} : Set _)) = {0} := by
    simp
  refine ⟨hbddD, ?_, ?_⟩
  · rw [himg]; exact bddAbove_singleton
  · rw [himg, csSup_singleton]; exact hpos

end BoxAndTermination

/-! ### Section IV: Oscillating masses optimal control conic program setup (Eqs. (16)–(17)) -/

section OscillatingMassesSetup

/-- Tridiagonal stiffness matrix `L ∈ ℝ^{l × l}` of the `l`-mass spring system
(`numerical/numerical.tex:34`): `2` on the main diagonal and `-1` on the subdiagonal and
superdiagonal. -/
def tridiagLaplacian (l : ℕ) : Matrix (Fin l) (Fin l) ℝ :=
  fun i j ↦
    if (i : ℕ) = (j : ℕ) then 2
    else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then -1
    else 0

theorem tridiagLaplacian_apply (l : ℕ) (i j : Fin l) :
    tridiagLaplacian l i j =
      if (i : ℕ) = (j : ℕ) then 2
      else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then -1
      else 0 := by rfl

theorem isSymm_tridiagLaplacian (l : ℕ) : (tridiagLaplacian l).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, tridiagLaplacian_apply]
  by_cases h : (i : ℕ) = (j : ℕ)
  · simp [h]
  · have h' : (j : ℕ) ≠ (i : ℕ) := fun heq ↦ h heq.symm
    simp [h, h', or_comm]

/-- Continuous-time state-space generator `[[0, I_l], [-L, 0]] ∈ ℝ^{2l × 2l}` of the `l`
oscillating masses system (`numerical/numerical.tex:20-27`). -/
def oscillatingMassesGenerator (l : ℕ) : Matrix (Fin l ⊕ Fin l) (Fin l ⊕ Fin l) ℝ :=
  Matrix.fromBlocks 0 1 (-tridiagLaplacian l) 0

/-- Quadratic cost matrix `P = I_n` of the oscillating masses conic program (17)
(`numerical/numerical.tex:36`, `eqn: param`). -/
def oscillatingMassesP (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := 1

theorem posDef_oscillatingMassesP (n : ℕ) : (oscillatingMassesP n).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isSymm_one fun x hx ↦ ?_
  rw [oscillatingMassesP, Matrix.one_mulVec, star_trivial, dotProduct]
  have hne : ∃ i : Fin n, x i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (funext hall)
  rcases hne with ⟨i₀, hi₀⟩
  exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
    ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩

theorem posSemidef_oscillatingMassesP (n : ℕ) : (oscillatingMassesP n).PosSemidef :=
  (posDef_oscillatingMassesP n).posSemidef

/-- Equality-constraint cone `K = {0_m}` of the oscillating masses conic program (17)
(`numerical/numerical.tex:44`, `eqn: param`). -/
def oscillatingMassesK (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) := {0}

theorem isConvexCone_oscillatingMassesK (m : ℕ) : IsConvexCone (oscillatingMassesK m) := by
  rw [isConvexCone_def, oscillatingMassesK]
  exact ⟨convex_singleton 0, fun x hx c _ ↦ by rw [Set.mem_singleton_iff.mp hx, smul_zero]; rfl⟩

/-- Any instance of the oscillating masses conic optimization problem (17) (`eqn: param`) with box
domain `D = boxSet z_a z_b` (`z_a ≤ z_b`) and `K = {0}` satisfies Assumption 1
(`BasicAssumption`). -/
theorem basicAssumption_oscillatingMasses {n m : ℕ}
    {z_a z_b : EuclideanSpace ℝ (Fin n)} (hle : ∀ i : Fin n, z_a.ofLp i ≤ z_b.ofLp i) :
    BasicAssumption (oscillatingMassesP n) (boxSet z_a z_b) (oscillatingMassesK m) where
  posSemidef_P := posSemidef_oscillatingMassesP n
  nonempty_D := nonempty_boxSet hle
  isClosed_D := isClosed_boxSet z_a z_b
  convex_D := convex_boxSet z_a z_b
  nonempty_K := ⟨0, rfl⟩
  isClosed_K := isClosed_singleton
  isConvexCone_K := isConvexCone_oscillatingMassesK m

end OscillatingMassesSetup

/-! ### Concrete 2D (`n = m = 2`) Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete 2D vector constructor `[x, y]ᵀ ∈ EuclideanSpace ℝ (Fin 2)`. -/
def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

@[simp] theorem ofLp_vec2_zero (x y : ℝ) : (vec2 x y).ofLp 0 = x := by rfl
@[simp] theorem ofLp_vec2_one (x y : ℝ) : (vec2 x y).ofLp 1 = y := by rfl

/-- Non-vacuity witness 1: a concrete 2-dimensional conic optimization problem (`n = m = 2`) with
positive definite `P = I_2`, box constraint `D = [-1, 1]^2`, cone `K = {0}`, and step sizes
`α = 1/4`, `β = 1/4`, `ρ = 3/2` jointly satisfying Assumption 1 (`BasicAssumption`), the
step-size condition (`StepSizeCondition`), Lemma 2 (`IsWeightedAveraged`), and Theorem 1
(`xpipg_infeasibility_detection`). -/
theorem exists_2d_xpipg_witness :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (H : Matrix (Fin 2) (Fin 2) ℝ)
      (q g : EuclideanSpace ℝ (Fin 2))
      (D K : Set (EuclideanSpace ℝ (Fin 2))) (α β ρ : ℝ),
      P.PosDef ∧
      BasicAssumption P D K ∧
      StepSizeCondition P H α β ρ ∧
      (blockMetricMatrix P H α β).PosDef ∧
      IsWeightedAveraged (blockMetricMatrix P H α β) (ρ / 2)
        (xpipgOperator P H q g D K α β ρ) ∧
      ∃ zBar ∈ recessionCone D, ∃ wBar ∈ polarCone K,
        Tendsto (fun j : ℕ ↦ xpipgZ P H q g D K α β ρ 0 0 (j + 1) -
          xpipgZ P H q g D K α β ρ 0 0 j) atTop (𝓝 zBar) ∧
        Tendsto (fun j : ℕ ↦ xpipgW P H q g D K α β ρ 0 0 (j + 1) -
          xpipgW P H q g D K α β ρ 0 0 j) atTop (𝓝 wBar) := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := oscillatingMassesP 2
  let H : Matrix (Fin 2) (Fin 2) ℝ := 0
  let q : EuclideanSpace ℝ (Fin 2) := vec2 1 (-1)
  let g : EuclideanSpace ℝ (Fin 2) := vec2 0 0
  let z_a : EuclideanSpace ℝ (Fin 2) := vec2 (-1) (-1)
  let z_b : EuclideanSpace ℝ (Fin 2) := vec2 1 1
  let D : Set (EuclideanSpace ℝ (Fin 2)) := boxSet z_a z_b
  let K : Set (EuclideanSpace ℝ (Fin 2)) := oscillatingMassesK 2
  have hle : ∀ i : Fin 2, z_a.ofLp i ≤ z_b.ofLp i := by
    intro i; fin_cases i <;> simp [z_a, z_b]
  have hasp : BasicAssumption P D K := basicAssumption_oscillatingMasses hle
  have hstep : StepSizeCondition P H (1 / 4) (1 / 4) (3 / 2) := by
    refine ⟨by norm_num, by norm_num, ?_, by norm_num, by norm_num⟩
    have hH0 : ‖H‖ = 0 := norm_zero
    rw [hH0]
    have hP1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := norm_one
    change (1 / 4 : ℝ) * (‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ + (1 / 4) * 0 ^ 2) < 1
    rw [hP1]
    norm_num
  obtain ⟨zBar, hzBar, wBar, hwBar, hz_diff, hw_diff, _⟩ :=
    xpipg_infeasibility_detection hasp H q g hstep 0 0
  exact ⟨P, H, q, g, D, K, 1 / 4, 1 / 4, 3 / 2, posDef_oscillatingMassesP 2, hasp, hstep,
    posDef_blockMetricMatrix hasp.posSemidef_P H hstep.α_pos hstep.β_pos hstep.step_lt_one,
    xpipg_isWeightedAveraged hasp H q g hstep,
    zBar, hzBar, wBar, hwBar, hz_diff, hw_diff⟩

/-- Non-vacuity witness 2: a concrete 2-dimensional conic program (`n = m = 2`) where a non-zero
primal-dual pair `(z⋆, w⋆) = ([1, -1]ᵀ, [1, 1]ᵀ)` satisfies the feasible termination condition (18)
with `ε_fea = 0` and hence the primal-dual optimality conditions (15). -/
theorem exists_2d_primalDualOptimal_witness :
    ∃ (P H : Matrix (Fin 2) (Fin 2) ℝ) (q g z_a z_b z w : EuclideanSpace ℝ (Fin 2)),
      z ≠ 0 ∧ w ≠ 0 ∧
      BasicAssumption P (boxSet z_a z_b) ({0} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      FeasibleTerminationCondition P H q g z_a z_b 0 z w ∧
      IsPrimalDualOptimal P H q g (boxSet z_a z_b) {0} z w := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := 1
  let H : Matrix (Fin 2) (Fin 2) ℝ := 1
  let q : EuclideanSpace ℝ (Fin 2) := vec2 (-3) 1
  let g : EuclideanSpace ℝ (Fin 2) := vec2 1 (-1)
  let z_a : EuclideanSpace ℝ (Fin 2) := vec2 (-1) (-1)
  let z_b : EuclideanSpace ℝ (Fin 2) := vec2 1 1
  let z : EuclideanSpace ℝ (Fin 2) := vec2 1 (-1)
  let w : EuclideanSpace ℝ (Fin 2) := vec2 1 1
  have hle : ∀ i : Fin 2, z_a.ofLp i ≤ z_b.ofLp i := by
    intro i; fin_cases i <;> simp [z_a, z_b]
  have hz_mem : z ∈ boxSet z_a z_b := by
    intro i; fin_cases i <;> simp [z, z_a, z_b]
  have hz_ne : z ≠ 0 := by
    intro h
    have h0 : z.ofLp 0 = 0 := congrFun (congrArg WithLp.ofLp h) 0
    norm_num [z] at h0
  have hw_ne : w ≠ 0 := by
    intro h
    have h0 : w.ofLp 0 = 0 := congrFun (congrArg WithLp.ofLp h) 0
    norm_num [w] at h0
  have hterm : FeasibleTerminationCondition P H q g z_a z_b 0 z w := by
    rw [feasibleTerminationCondition_def]
    refine ⟨?_, ?_, ?_⟩
    · rw [linfNorm_le_iff _ le_rfl]
      intro i; fin_cases i <;> simp [H, g, z]
    · rw [linfNorm_le_iff _ le_rfl]
      intro i; fin_cases i <;> simp [P, H, q, z_b, z, w]
    · rw [linfNorm_le_iff _ le_rfl]
      intro i; fin_cases i <;> simp [P, H, q, z_a, z, w]; norm_num
  exact ⟨P, H, q, g, z_a, z_b, z, w, hz_ne, hw_ne,
    basicAssumption_oscillatingMasses hle, hterm,
    isPrimalDualOptimal_of_feasibleTerminationCondition_zero hz_mem hterm⟩

/-- Non-vacuity witness 3: a concrete 2-dimensional conic program (`n = m = 2`) with box
`D = [-1, 1]^2`, `H = I_2`, `g = [2, 2]ᵀ`, and `K = {0}` satisfying the infeasible termination
criterion (19) with `ε_inf = 0`, providing an explicit primal infeasibility certificate `Δw` (2) and
proving that the feasible set is empty. -/
theorem exists_2d_primalInfeasible_witness :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (g z_a z_b Δw : EuclideanSpace ℝ (Fin 2)),
      Δw ≠ 0 ∧
      InfeasibleTerminationCondition H g (boxSet z_a z_b) 0 Δw ∧
      IsPrimalInfeasibilityProof H g (boxSet z_a z_b) {0} Δw ∧
      conicFeasibleSet H g (boxSet z_a z_b) {0} = ∅ := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := 1
  let g : EuclideanSpace ℝ (Fin 2) := vec2 2 2
  let z_a : EuclideanSpace ℝ (Fin 2) := vec2 (-1) (-1)
  let z_b : EuclideanSpace ℝ (Fin 2) := vec2 1 1
  let Δw : EuclideanSpace ℝ (Fin 2) := vec2 (-1) (-1)
  have hle : ∀ i : Fin 2, z_a.ofLp i ≤ z_b.ofLp i := by
    intro i; fin_cases i <;> simp [z_a, z_b]
  have hΔw_ne : Δw ≠ 0 := by
    intro h
    have h0 : Δw.ofLp 0 = 0 := congrFun (congrArg WithLp.ofLp h) 0
    norm_num [Δw] at h0
  have hinf_val : boxInfValue H g z_a z_b Δw = 2 := by
    rw [boxInfValue_def, Fin.sum_univ_two,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
    simp [H, g, z_a, z_b, Δw]
    norm_num
  have hterm : InfeasibleTerminationCondition H g (boxSet z_a z_b) 0 Δw := by
    rw [infeasibleTerminationCondition_def]
    refine ⟨bddBelow_boxSet_inner H g z_a z_b Δw, ?_⟩
    rw [csInf_boxSet_inner_eq_boxInfValue H g hle Δw, hinf_val]
    norm_num
  have hproof : IsPrimalInfeasibilityProof H g (boxSet z_a z_b) {0} Δw :=
    isPrimalInfeasibilityProof_of_infeasibleTerminationCondition_zero hterm
  exact ⟨H, g, z_a, z_b, Δw, hΔw_ne, hterm, hproof,
    conicFeasibleSet_eq_empty_of_isPrimalInfeasibilityProof hproof⟩

/-- Non-vacuity witness 4: a concrete 2-dimensional conic program (`n = m = 2`) with
`P = 0`, `q = [-1, -1]ᵀ`, `H = 0`, `D = ℝ^2`, `K = {0}`, and recession direction
`zBar = [1, 1]ᵀ` satisfying the dual infeasibility certificate conditions (3)
(`IsDualInfeasibilityProof`) and driving the objective along `z + α zBar` to `-∞`. -/
theorem exists_2d_dualInfeasible_witness :
    ∃ (P H : Matrix (Fin 2) (Fin 2) ℝ) (q zBar : EuclideanSpace ℝ (Fin 2))
      (D K : Set (EuclideanSpace ℝ (Fin 2))),
      zBar ≠ 0 ∧
      BasicAssumption P D K ∧
      IsDualInfeasibilityProof P q H D K zBar ∧
      IsDualInfeasible P q H D K := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := 0
  let H : Matrix (Fin 2) (Fin 2) ℝ := 0
  let q : EuclideanSpace ℝ (Fin 2) := vec2 (-1) (-1)
  let zBar : EuclideanSpace ℝ (Fin 2) := vec2 1 1
  let D : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
  let K : Set (EuclideanSpace ℝ (Fin 2)) := {0}
  have hzBar_ne : zBar ≠ 0 := by
    intro h
    have h0 : zBar.ofLp 0 = 0 := congrFun (congrArg WithLp.ofLp h) 0
    norm_num [zBar] at h0
  have hasp : BasicAssumption P D K := {
    posSemidef_P := Matrix.PosSemidef.zero
    nonempty_D := Set.univ_nonempty
    isClosed_D := isClosed_univ
    convex_D := convex_univ
    nonempty_K := ⟨0, rfl⟩
    isClosed_K := isClosed_singleton
    isConvexCone_K := isConvexCone_oscillatingMassesK 2
  }
  have hproof : IsDualInfeasibilityProof P q H D K zBar := by
    rw [isDualInfeasibilityProof_iff]
    refine ⟨by simp [P], ?_, by simp [H, K], fun z _ ↦ Set.mem_univ _⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
    simp [q, zBar]
  have hdual : IsDualInfeasible P q H D K := by
    rw [isDualInfeasible_def]
    exact ⟨zBar, hproof⟩
  exact ⟨P, H, q, zBar, D, K, hzBar_ne, hasp, hproof, hdual⟩

end NonVacuityWitnesses

end Papers.arxiv_2203_04188
