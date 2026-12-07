module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Kousoulidis and Fulvio Forni,
   "Polyhedral Estimation of L_1 and L_infty Incremental Gains of Nonlinear Systems",
   arXiv:2207.04334 (v1), https://arxiv.org/abs/2207.04334v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2207_04334.PolyhedralGainConditions

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Computing Gain Bounds and Control Synthesis

Formalizes Section 4 ("Computing Gain Bounds", lines 997–1365) of Kousoulidis and Forni
(`paper.tex`, `arXiv:2207.04334v1`) inside
`Papers.arxiv_2207_04334`:
1. Decoupled fixed-`V` LP subproblems (`sInf_loneGainFeasible_fixedV_eq_div`), unconditional input
   LP feasibility (`exists_isLoneGainInputFeasible_of_zero_mem_interior`), and state LP feasibility
   from a decaying polyhedral Lyapunov function
   (`exists_isLoneGainStateFeasible_of_decaying_polyhedral`).
2. Polyhedral modification LP Eqs. (29a)–(29f) (`loneModOutputSignDeriv`, `loneModObjective`,
   `IsLoneModLPFeasible`), zero-perturbation feasibility (`isLoneModLPFeasible_zero`), first-order
   expansions, and subgradient lower bound (`loneOutputVertexNorms_add_subgrad_le`).
3. Iterative `ℒ₁` and `ℒ_∞` gain computation algorithms (`LoneAlgState`, `loneAlgStep`,
   `loneAlgRun`, `linftyAlgRun`) and soundness invariants (`loneAlgRun_sound`,
   `linftyAlgRun_sound`).
4. Static output-feedback synthesis Eqs. (30)–(31) (`closedLoopField`, `closedLoopVertex`,
   `hasDiffPolyhedralRelaxation_closedLoop`, `IsLoneSynthesisFeasible`,
   `IsLinftySynthesisFeasible`, `SatisfiesLinIneqConstraints`, `SatisfiesSparsityConstraints`,
   `loneIncrGainRel_closedLoop_le`, `linftyIncrGainRel_closedLoop_le`, `IsLoneSynModLPFeasible`).
5. Forward Euler discretization bridge (`isLinftyGainStateFeasible_of_euler_invariance`,
   `linftyIncrGainRel_le_of_euler_invariance`).

## Main declarations

`sInf_loneGainFeasible_fixedV_eq_div`, `exists_isLoneGainInputFeasible_of_zero_mem_interior`,
`exists_isLoneGainInputFeasible_pos_of_ne_zero`,
`exists_isLoneGainStateFeasible_of_decaying_polyhedral`, `loneModOutputSignDeriv`,
`loneModObjective`, `IsLoneModLPFeasible`, `isLoneModLPFeasible_zero`,
`mul_add_eq_of_isLoneModLPFeasible`, `sub_mul_eq_of_isLoneModLPFeasible`,
`loneOutputVertexNorms_add_subgrad_le`, `LoneAlgState`, `loneAlgStep`, `loneAlgRun`,
`loneAlgRun_sound`, `linftyAlgRun`, `linftyAlgRun_sound`, `closedLoopField`, `closedLoopVertex`,
`hasDiffPolyhedralRelaxation_closedLoop`, `IsLoneSynthesisFeasible`, `IsLinftySynthesisFeasible`,
`isLoneSynthesisFeasible_iff_isLinftySynthesisFeasible_adjoint`,
`SatisfiesLinIneqConstraints`, `SatisfiesSparsityConstraints`, `loneIncrGainRel_closedLoop_le`,
`linftyIncrGainRel_closedLoop_le`, `IsLoneSynModLPFeasible`, `isLoneSynModLPFeasible_zero`,
`closedLoop_mul_add_eq_of_isLoneSynModLPFeasible`, `isLinftyGainStateFeasible_of_euler_invariance`,
`linftyIncrGainRel_le_of_euler_invariance`.

## Source correspondence

`paper.tex` (`arXiv:2207.04334v1`), lines 997–1365:
Section 4.1 (lines 1033–1149, Eqs. (29a)–(29f));
Algorithms 1–2 (lines 1173–1218);
Section 4.2 (lines 1220–1285, Eq. (30));
Section 4.3 (lines 1324–1333).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2207_04334
open Filter Matrix MeasureTheory Set
open scoped ENNReal Matrix NNReal Pointwise Topology

/-! ### 1. Gain Estimation Step (Section 4.1) -/

section GainEstimation
variable {n n_w n_z m k : Type*}

/-- Decoupled fixed-`V` LP subproblem equivalence: minimizing `η_w / η_z` over joint `ℒ₁`
feasibility equals `(inf η_w) / (sup η_z)` over the decoupled input and state LPs. -/
theorem sInf_loneGainFeasible_fixedV_eq_div [Fintype n] [Finite n_w] [Fintype n_z] [Fintype m]
    [Nonempty n_w] (A : k → Matrix n n ℝ) (B : Matrix n n_w ℝ) (C : Matrix n_z n ℝ)
    (V : Matrix n m ℝ)
    (hne_in : {η_w : ℝ | ∃ P, IsLoneGainInputFeasible B V η_w P}.Nonempty)
    (hne_st : {η_z : ℝ | ∃ M, IsLoneGainStateFeasible A C V η_z M}.Nonempty)
    (hbdd_st : BddAbove {η_z : ℝ | ∃ M, IsLoneGainStateFeasible A C V η_z M}) :
    sInf {γ : ℝ | ∃ η_w η_z P M, IsLoneGainFeasible A B C V η_w η_z P M ∧ γ = η_w / η_z} =
      sInf {η_w : ℝ | ∃ P, IsLoneGainInputFeasible B V η_w P} /
        sSup {η_z : ℝ | ∃ M, IsLoneGainStateFeasible A C V η_z M} := by
  let _ := Fintype.ofFinite n_w
  set S_in : Set ℝ := {η_w : ℝ | ∃ P, IsLoneGainInputFeasible B V η_w P}
  set S_st : Set ℝ := {η_z : ℝ | ∃ M, IsLoneGainStateFeasible A C V η_z M}
  set S : Set ℝ := {γ : ℝ | ∃ η_w η_z P M, IsLoneGainFeasible A B C V η_w η_z P M ∧ γ = η_w / η_z}
  have hbdd_in : BddBelow S_in := ⟨0, fun _ ⟨_, hP⟩ ↦ hP.eta_nonneg⟩
  have hw_nonneg : 0 ≤ sInf S_in := Real.sInf_nonneg fun _ ⟨_, hP⟩ ↦ hP.eta_nonneg
  obtain ⟨η_z0, M0, hSt0⟩ := hne_st
  have hz_pos : 0 < sSup S_st := lt_of_lt_of_le hSt0.eta_pos (le_csSup hbdd_st ⟨M0, hSt0⟩)
  obtain ⟨η_w0, P0, hIn0⟩ := hne_in
  have hne_S : S.Nonempty :=
    ⟨η_w0 / η_z0, η_w0, η_z0, P0, M0, ⟨hIn0, hSt0⟩, (rfl : η_w0 / η_z0 = η_w0 / η_z0)⟩
  have hbdd_S : BddBelow S := ⟨0, fun _ ⟨_, _, _, _, hFeas, heq⟩ ↦ heq ▸ hFeas.div_nonneg⟩
  refine le_antisymm ?_ (le_csInf hne_S ?_)
  · by_contra hlt; push Not at hlt
    set g : ℝ := sInf S
    have hg_pos : 0 < g := lt_of_le_of_lt (div_nonneg hw_nonneg hz_pos.le) hlt
    have hw_lt : sInf S_in < g * sSup S_st := (div_lt_iff₀ hz_pos).mp hlt
    set δ : ℝ := (g * sSup S_st - sInf S_in) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr hw_lt)
    obtain ⟨η_w, ⟨P, hIn⟩, hη_w⟩ := exists_lt_of_csInf_lt
      (⟨η_w0, ⟨P0, hIn0⟩⟩ : S_in.Nonempty) (by linarith : sInf S_in < sInf S_in + δ)
    obtain ⟨η_z, ⟨M, hSt⟩, hη_z⟩ := exists_lt_of_lt_csSup
      (⟨η_z0, ⟨M0, hSt0⟩⟩ : S_st.Nonempty)
      (by have : 0 < δ / g := div_pos hδ hg_pos; linarith : sSup S_st - δ / g < sSup S_st)
    have hmul_lt : η_w < g * η_z := by
      have : g * (sSup S_st - δ / g) < g * η_z := mul_lt_mul_of_pos_left hη_z hg_pos
      have heq : g * (sSup S_st - δ / g) = g * sSup S_st - δ := by field_simp [hg_pos.ne']
      dsimp only [δ] at hη_w heq; linarith
    exact not_lt_of_ge (csInf_le hbdd_S ⟨η_w, η_z, P, M, ⟨hIn, hSt⟩, rfl⟩)
      ((div_lt_iff₀ hSt.eta_pos).mpr hmul_lt)
  · rintro _ ⟨η_w, η_z, P, M, ⟨hIn, hSt⟩, rfl⟩
    exact (div_le_div_of_nonneg_left hw_nonneg hSt.eta_pos (le_csSup hbdd_st ⟨M, hSt⟩)).trans
      (div_le_div_of_nonneg_right (csInf_le hbdd_in ⟨P, hIn⟩) hSt.eta_pos.le)

/-- Unconditional feasibility of the `ℒ₁` input LP whenever `0 ∈ interior (vRepSet V)`. -/
theorem exists_isLoneGainInputFeasible_of_zero_mem_interior [Finite n] [Finite n_w] [Fintype m]
    (B : Matrix n n_w ℝ) {V : Matrix n m ℝ} (hV : (0 : n → ℝ) ∈ interior (vRepSet V)) :
    ∃ (η_w : ℝ) (P : Matrix m (n_w ⊕ n_w) ℝ), 0 ≤ η_w ∧ IsLoneGainInputFeasible B V η_w P := by
  classical
  let _ := Fintype.ofFinite n; let _ := Fintype.ofFinite n_w
  obtain ⟨q, hq_pos, hVq, hq1⟩ := exists_pos_vRep_zero hV
  choose p₀ hp₀_nn hp₀_eq using fun c : n_w ⊕ n_w ↦ exists_nonneg_mulVec_eq hV ((hStack B (-B))ᵀ c)
  let s : n_w ⊕ n_w → ℝ := fun c ↦ (1 : m → ℝ) ⬝ᵥ p₀ c
  have hs_nn : ∀ c, 0 ≤ s c := fun c ↦ by
    dsimp only [s]; rw [one_dotProduct]; exact Finset.sum_nonneg fun r _ ↦ hp₀_nn c r
  let η_w : ℝ := ∑ c : n_w ⊕ n_w, s c
  let P : Matrix m (n_w ⊕ n_w) ℝ := Matrix.of fun r c ↦ p₀ c r + (η_w - s c) * q r
  refine ⟨η_w, P, Finset.sum_nonneg fun c _ ↦ hs_nn c, fun r c ↦ ?_, ?_, ?_⟩
  · have hsc_le : s c ≤ η_w := Finset.single_le_sum (fun d _ ↦ hs_nn d) (Finset.mem_univ c)
    exact add_nonneg (hp₀_nn c r) (mul_nonneg (sub_nonneg.mpr hsc_le) (hq_pos r).le)
  · ext i c; simp only [P, Matrix.mul_apply, Matrix.of_apply, mul_add, Finset.sum_add_distrib]
    have h1 : hStack B (-B) i c = ∑ x, V i x * p₀ c x := (congrFun (hp₀_eq c) i).symm
    have h2 : ∑ r : m, V i r * ((η_w - s c) * q r) = (η_w - s c) * (V *ᵥ q) i := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, h2, hVq, Pi.zero_apply, mul_zero, add_zero]
  · ext c
    simp only [P, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Matrix.of_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : ∑ r : m, p₀ c r = s c := by simp [s, one_dotProduct]
    have h2 : ∑ r : m, q r = 1 := by simpa [one_dotProduct] using hq1
    rw [h1, h2, mul_one, add_sub_cancel]

/-- Strict positivity of `η_w` for a feasible input LP when `B ≠ 0` and
`0 ∈ interior (vRepSet V)`. -/
theorem exists_isLoneGainInputFeasible_pos_of_ne_zero [Finite n] [Finite n_w] [Fintype m]
    {B : Matrix n n_w ℝ} (hB : B ≠ 0) {V : Matrix n m ℝ}
    (hV : (0 : n → ℝ) ∈ interior (vRepSet V)) :
    ∃ (η_w : ℝ) (P : Matrix m (n_w ⊕ n_w) ℝ), 0 < η_w ∧ IsLoneGainInputFeasible B V η_w P := by
  obtain ⟨η_w, P, hη_nn, hIn⟩ := exists_isLoneGainInputFeasible_of_zero_mem_interior B hV
  refine ⟨η_w, P, lt_of_le_of_ne hη_nn ?_, hIn⟩
  intro h0; subst h0; apply hB; ext i j
  have hcol0 : ∀ r : m, P r (.inl j) = 0 := by
    have hsum := congrFun hIn.smul_one_eq (.inl j)
    simp only [zero_smul, Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Pi.one_apply, mul_one] at hsum
    exact fun r ↦ (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hIn.nonneg a (.inl j)).mp
      hsum.symm r (Finset.mem_univ r)
  have hBij : hStack B (-B) i (.inl j) = (V * P) i (.inl j) := congrFun (congrFun hIn.hStack_eq i) _
  simpa [Matrix.mul_apply, hcol0] using hBij

/-- State LP feasibility from a decaying polyhedral Lyapunov function on `vRepSet V`. -/
theorem exists_isLoneGainStateFeasible_of_decaying_polyhedral [Fintype n] [Fintype n_z]
    [Fintype m] [Finite k] [Nonempty k] [Nonempty m]
    {A : k → Matrix n n ℝ} (C : Matrix n_z n ℝ) {V : Matrix n m ℝ}
    (hV : (0 : n → ℝ) ∈ interior (vRepSet V))
    (hdecay : ∃ M : k → Matrix m m ℝ,
      ∀ i : k, IsOffDiagNonneg (M i) ∧ A i * V = V * M i ∧ ∀ j : m, ((M i)ᵀ *ᵥ 1) j < 0) :
    ∃ (η_z : ℝ) (M' : k → Matrix m m ℝ), IsLoneGainStateFeasible A C V η_z M' := by
  let _ := Fintype.ofFinite k
  obtain ⟨q, hq_pos, hVq, hq1⟩ := exists_pos_vRep_zero hV
  obtain ⟨M, hM⟩ := hdecay
  let zhat : m → ℝ := loneOutputVertexNorms C V
  let d : k × m → ℝ := fun p ↦ -((M p.1)ᵀ *ᵥ 1) p.2
  set d_min : ℝ := Finset.univ.inf' Finset.univ_nonempty d
  have hd_min_pos : 0 < d_min := (Finset.lt_inf'_iff _).mpr fun p _ ↦ neg_pos.mpr ((hM p.1).2.2 p.2)
  set z_max : ℝ := Finset.univ.sup' Finset.univ_nonempty zhat
  have hz_max_nn : 0 ≤ z_max :=
    (loneOutputVertexNorms_nonneg C V (Classical.arbitrary m)).trans
      (Finset.le_sup' zhat (Finset.mem_univ _))
  set η_z : ℝ := d_min / (z_max + 1)
  have hη_pos : 0 < η_z := div_pos hd_min_pos (by positivity)
  let s : k → m → ℝ := fun i j ↦ d (i, j) - η_z * zhat j
  have hs_nn : ∀ i j, 0 ≤ s i j := fun i j ↦ by
    have hmul : η_z * zhat j ≤ d_min :=
      (mul_le_mul_of_nonneg_left ((Finset.le_sup' zhat (Finset.mem_univ j)).trans (by linarith))
        hη_pos.le).trans_eq (div_mul_cancel₀ _ (by positivity))
    have hd_le : d_min ≤ d (i, j) := Finset.inf'_le d (Finset.mem_univ (i, j))
    dsimp only [s]; linarith
  let M' : k → Matrix m m ℝ := fun i ↦ Matrix.of fun r j ↦ M i r j + q r * s i j
  refine ⟨η_z, M', hη_pos, fun i ↦ ⟨fun r j hrj ↦ ?_, ?_, ?_⟩⟩
  · exact add_nonneg ((hM i).1 r j hrj) (mul_nonneg (hq_pos r).le (hs_nn i j))
  · rw [(hM i).2.1]; ext a j
    simp only [M', Matrix.mul_apply, Matrix.of_apply, mul_add, Finset.sum_add_distrib]
    have h0 : ∑ r : m, V a r * (q r * s i j) = (V *ᵥ q) a * s i j := by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h0, hVq, Pi.zero_apply, zero_mul, add_zero]
  · ext j
    simp only [M', zhat, d, s, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Matrix.of_apply, Pi.one_apply, mul_one,
      Finset.sum_add_distrib, ← Finset.sum_mul]
    have hq_sum : ∑ r : m, q r = 1 := by simpa [one_dotProduct] using hq1
    rw [hq_sum, one_mul]; ring

end GainEstimation

/-! ### 2. Polyhedral Modification LP Eqs. (29a)–(29f) (Section 4.1) -/

section PolyhedralModificationLP
variable {n n_w n_z m k : Type*}

/-- Directional subgradient variation `δ\hat{z}_V(j) = sgn(C V_j)^T C δV_j` in Eq. (29e). -/
noncomputable def loneModOutputSignDeriv [Fintype n] [Fintype n_z]
    (C : Matrix n_z n ℝ) (V δV : Matrix n m ℝ) : m → ℝ :=
  fun j ↦ vecSgn (C *ᵥ Vᵀ j) ⬝ᵥ (C *ᵥ δVᵀ j)
@[simp, grind =] theorem loneModOutputSignDeriv_apply [Fintype n] [Fintype n_z]
    (C : Matrix n_z n ℝ) (V δV : Matrix n m ℝ) (j : m) :
    loneModOutputSignDeriv C V δV j = vecSgn (C *ᵥ Vᵀ j) ⬝ᵥ (C *ᵥ δVᵀ j) := by rfl

/-- Linearized log-gain objective `δη_w / η_w - δη_z / η_z` of Eq. (29a). -/
noncomputable def loneModObjective (η_w η_z δη_w δη_z : ℝ) : ℝ := δη_w / η_w - δη_z / η_z
@[simp, grind =] theorem loneModObjective_apply (η_w η_z δη_w δη_z : ℝ) :
    loneModObjective η_w η_z δη_w δη_z = δη_w / η_w - δη_z / η_z := by rfl

/-- Feasibility predicate for the polyhedral modification LP Eqs. (29b)–(29f). -/
@[expose] def IsLoneModLPFeasible [Fintype n] [Fintype n_z] [Fintype m]
    (A : k → Matrix n n ℝ) (C : Matrix n_z n ℝ) (V : Matrix n m ℝ)
    (η_z : ℝ) (P : Matrix m (n_w ⊕ n_w) ℝ) (M : k → Matrix m m ℝ) (ε : ℝ)
    (δη_w δη_z : ℝ) (δV : Matrix n m ℝ) (δP : Matrix m (n_w ⊕ n_w) ℝ)
    (δM : k → Matrix m m ℝ) : Prop :=
  IsEntrywiseNonneg (P + δP) ∧
    (0 : Matrix n (n_w ⊕ n_w) ℝ) = δV * P + V * δP ∧
    δη_w • (1 : n_w ⊕ n_w → ℝ) = (δP)ᵀ *ᵥ 1 ∧ 0 < η_z + δη_z ∧
    (∀ i : k, IsOffDiagNonneg (M i + δM i) ∧ A i * δV = δV * M i + V * δM i ∧
      -(δη_z • loneOutputVertexNorms C V + η_z • loneModOutputSignDeriv C V δV) =
        (δM i)ᵀ *ᵥ 1) ∧
    (∀ r j, |δV r j| ≤ ε)

@[grind =] theorem isLoneModLPFeasible_iff [Fintype n] [Fintype n_z] [Fintype m]
    {A : k → Matrix n n ℝ} {C : Matrix n_z n ℝ} {V : Matrix n m ℝ} {η_z : ℝ}
    {P : Matrix m (n_w ⊕ n_w) ℝ} {M : k → Matrix m m ℝ} {ε δη_w δη_z : ℝ}
    {δV : Matrix n m ℝ} {δP : Matrix m (n_w ⊕ n_w) ℝ} {δM : k → Matrix m m ℝ} :
    IsLoneModLPFeasible A C V η_z P M ε δη_w δη_z δV δP δM ↔
      IsEntrywiseNonneg (P + δP) ∧
        (0 : Matrix n (n_w ⊕ n_w) ℝ) = δV * P + V * δP ∧
        δη_w • (1 : n_w ⊕ n_w → ℝ) = (δP)ᵀ *ᵥ 1 ∧ 0 < η_z + δη_z ∧
        (∀ i : k, IsOffDiagNonneg (M i + δM i) ∧ A i * δV = δV * M i + V * δM i ∧
          -(δη_z • loneOutputVertexNorms C V + η_z • loneModOutputSignDeriv C V δV) =
            (δM i)ᵀ *ᵥ 1) ∧
        (∀ r j, |δV r j| ≤ ε) := by exact Iff.rfl

/-- Zero perturbation is always feasible for the polyhedral modification LP when `0 ≤ ε`. -/
theorem isLoneModLPFeasible_zero [Fintype n] [Fintype n_z] [Fintype m]
    {A : k → Matrix n n ℝ} {B : Matrix n n_w ℝ} {C : Matrix n_z n ℝ}
    {V : Matrix n m ℝ} {η_w η_z : ℝ} {P : Matrix m (n_w ⊕ n_w) ℝ} {M : k → Matrix m m ℝ}
    (hFeas : IsLoneGainFeasible A B C V η_w η_z P M) {ε : ℝ} (hε : 0 ≤ ε) :
    IsLoneModLPFeasible A C V η_z P M ε 0 0 0 0 0 := by
  have h0 : loneModOutputSignDeriv C V 0 = 0 := by
    ext j; simp [loneModOutputSignDeriv, show (0 : Matrix n m ℝ)ᵀ j = 0 from rfl]
  refine ⟨by simpa using hFeas.input.nonneg, by simp, by simp, by simpa using hFeas.eta_z_pos,
    fun i ↦ ⟨by simpa using hFeas.state.offDiagNonneg i, by simp, by simp [h0]⟩,
    fun _ _ ↦ by simpa using hε⟩

/-- First-order expansion of the perturbed input relation `(V + δV) * (P + δP)`. -/
theorem mul_add_eq_of_isLoneModLPFeasible [Fintype n] [Fintype n_z] [Fintype m]
    {A : k → Matrix n n ℝ} {B : Matrix n n_w ℝ} {C : Matrix n_z n ℝ} {V : Matrix n m ℝ}
    {η_w η_z : ℝ} {P : Matrix m (n_w ⊕ n_w) ℝ} {M : k → Matrix m m ℝ} {ε δη_w δη_z : ℝ}
    {δV : Matrix n m ℝ} {δP : Matrix m (n_w ⊕ n_w) ℝ} {δM : k → Matrix m m ℝ}
    (hIn : IsLoneGainInputFeasible B V η_w P)
    (hMod : IsLoneModLPFeasible A C V η_z P M ε δη_w δη_z δV δP δM) :
    (V + δV) * (P + δP) = hStack B (-B) + δV * δP ∧
      (η_w + δη_w) • (1 : n_w ⊕ n_w → ℝ) = (P + δP)ᵀ *ᵥ 1 := by
  rcases hMod with ⟨_, hVP0, hP1, _, _, _⟩
  refine ⟨?_, ?_⟩
  · have hexp : (V + δV) * (P + δP) = V * P + (δV * P + V * δP) + δV * δP := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
    rw [hexp, ← hIn.hStack_eq, ← hVP0, add_zero]
  · rw [add_smul, hIn.smul_one_eq, hP1, Matrix.transpose_add, Matrix.add_mulVec]

/-- First-order expansion of the perturbed state-output relation `A i * (V + δV)`. -/
theorem sub_mul_eq_of_isLoneModLPFeasible [Fintype n] [Fintype n_z] [Fintype m]
    {A : k → Matrix n n ℝ} {C : Matrix n_z n ℝ} {V : Matrix n m ℝ} {η_z : ℝ}
    {P : Matrix m (n_w ⊕ n_w) ℝ} {M : k → Matrix m m ℝ} {ε δη_w δη_z : ℝ}
    {δV : Matrix n m ℝ} {δP : Matrix m (n_w ⊕ n_w) ℝ} {δM : k → Matrix m m ℝ}
    (hSt : IsLoneGainStateFeasible A C V η_z M)
    (hMod : IsLoneModLPFeasible A C V η_z P M ε δη_w δη_z δV δP δM) (i : k) :
    A i * (V + δV) - (V + δV) * (M i + δM i) = -(δV * δM i) ∧
      -((η_z + δη_z) • loneOutputVertexNorms C V + η_z • loneModOutputSignDeriv C V δV) =
        (M i + δM i)ᵀ *ᵥ 1 := by
  rcases hMod with ⟨_, _, _, _, hStMod, _⟩
  rcases hStMod i with ⟨_, hAV, hM1⟩
  refine ⟨?_, ?_⟩
  · have hexp : A i * (V + δV) - (V + δV) * (M i + δM i) =
        (A i * V - V * M i) + (A i * δV - (δV * M i + V * δM i)) - δV * δM i := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
    rw [hexp, hSt.mul_eq i, sub_self, hAV, sub_self, add_zero, zero_sub]
  · calc -((η_z + δη_z) • loneOutputVertexNorms C V + η_z • loneModOutputSignDeriv C V δV)
      _ = -η_z • loneOutputVertexNorms C V +
            -(δη_z • loneOutputVertexNorms C V + η_z • loneModOutputSignDeriv C V δV) := by
            rw [add_smul, neg_smul]; abel
      _ = (M i)ᵀ *ᵥ 1 + (δM i)ᵀ *ᵥ 1 := by rw [hSt.neg_smul_eq i, hM1]
      _ = (M i + δM i)ᵀ *ᵥ 1 := by rw [Matrix.transpose_add, Matrix.add_mulVec]

/-- Subgradient lower bound `|C V_j|_1 + sgn(C V_j)^T C δV_j ≤ |C (V_j + δV_j)|_1`. -/
theorem loneOutputVertexNorms_add_subgrad_le [Fintype n] [Fintype n_z]
    (C : Matrix n_z n ℝ) (V δV : Matrix n m ℝ) (j : m) :
    loneOutputVertexNorms C V j + loneModOutputSignDeriv C V δV j ≤
      loneOutputVertexNorms C (V + δV) j := by
  simp only [loneOutputVertexNorms_apply, loneModOutputSignDeriv_apply, vecL1Norm_def, dotProduct,
    vecSgn_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  have hcol : (C *ᵥ (V + δV)ᵀ j) r = (C *ᵥ Vᵀ j) r + (C *ᵥ δVᵀ j) r := by
    have hvec : (V + δV)ᵀ j = Vᵀ j + δVᵀ j := by rfl
    rw [hvec, Matrix.mulVec_add, Pi.add_apply]
  rw [hcol, ← triSign_mul_self_eq_abs, ← mul_add]
  calc triSign ((C *ᵥ Vᵀ j) r) * ((C *ᵥ Vᵀ j) r + (C *ᵥ δVᵀ j) r)
    _ ≤ |triSign ((C *ᵥ Vᵀ j) r) * ((C *ᵥ Vᵀ j) r + (C *ᵥ δVᵀ j) r)| := le_abs_self _
    _ = |triSign ((C *ᵥ Vᵀ j) r)| * |(C *ᵥ Vᵀ j) r + (C *ᵥ δVᵀ j) r| := abs_mul _ _
    _ ≤ 1 * |(C *ᵥ Vᵀ j) r + (C *ᵥ δVᵀ j) r| :=
          mul_le_mul_of_nonneg_right (abs_triSign_le_one _) (abs_nonneg _)
    _ = |(C *ᵥ Vᵀ j) r + (C *ᵥ δVᵀ j) r| := one_mul _

end PolyhedralModificationLP

/-! ### 3. Gain Computation Algorithms 1 & 2 (Section 4.1) -/

section Algorithms
variable {n n_w n_z m k : Type*}

/-- State maintained across iterations of Algorithm 1. -/
structure LoneAlgState (n n_w m k : Type*) where
  /-- Current V-representation generator matrix `V`. -/
  V : Matrix n m ℝ
  /-- Current input-feasibility multiplier matrix `P`. -/
  P : Matrix m (n_w ⊕ n_w) ℝ
  /-- Current Metzler vertex-transition matrices `M_i`. -/
  M : k → Matrix m m ℝ
  /-- Current disturbance-channel rate parameter `η_w`. -/
  etaW : ℝ
  /-- Current output-dissipation rate parameter `η_z`. -/
  etaZ : ℝ
  /-- Current polyhedral-modification step bound `ε`. -/
  ε : ℝ
  /-- Number of accepted iterations `N` completed so far. -/
  stepCount : ℕ

/-- Certified gain bound `γ = η_w / η_z` of a `LoneAlgState`. -/
@[expose] noncomputable def LoneAlgState.gamma (st : LoneAlgState n n_w m k) : ℝ :=
  st.etaW / st.etaZ
@[simp, grind =] theorem LoneAlgState.gamma_apply (st : LoneAlgState n n_w m k) :
    st.gamma = st.etaW / st.etaZ := by rfl

/-- One iteration of Algorithm 1: accept a perturbation `δV` with candidate
solution iff it is feasible, contains `0` in its interior, does not increase `γ = η_w / η_z`, and
has no redundant vertices; otherwise backtrack and halve `ε`. -/
noncomputable def loneAlgStep [Fintype n] [Fintype n_z] [Fintype m]
    (A : k → Matrix n n ℝ) (B : Matrix n n_w ℝ) (C : Matrix n_z n ℝ)
    (ε₀ : ℝ) (st : LoneAlgState n n_w m k) (δV : Matrix n m ℝ)
    (cand : Option (ℝ × ℝ × Matrix m (n_w ⊕ n_w) ℝ × (k → Matrix m m ℝ))) :
    LoneAlgState n n_w m k := by
  classical
  exact match cand with
  | some (η_w', η_z', P', M') =>
      if IsLoneGainFeasible A B C (st.V + δV) η_w' η_z' P' M' ∧
          (0 : n → ℝ) ∈ interior (vRepSet (st.V + δV)) ∧
          η_w' / η_z' ≤ st.gamma ∧
          (∀ j : m, ¬ IsRedundantVertex (st.V + δV) j) then
        { V := st.V + δV, P := P', M := M', etaW := η_w', etaZ := η_z',
          ε := ε₀ / (st.stepCount : ℝ), stepCount := st.stepCount + 1 }
      else { st with ε := st.ε / 2 }
  | none => { st with ε := st.ε / 2 }

/-- Multi-step execution of Algorithm 1 over a sequence of modification/estimation proposals. -/
noncomputable def loneAlgRun [Fintype n] [Fintype n_z] [Fintype m]
    (A : k → Matrix n n ℝ) (B : Matrix n n_w ℝ) (C : Matrix n_z n ℝ)
    (ε₀ : ℝ) (st₀ : LoneAlgState n n_w m k)
    (proposals : List (Matrix n m ℝ ×
      Option (ℝ × ℝ × Matrix m (n_w ⊕ n_w) ℝ × (k → Matrix m m ℝ)))) :
    LoneAlgState n n_w m k :=
  proposals.foldl (fun st pr ↦ loneAlgStep A B C ε₀ st pr.1 pr.2) st₀

private lemma loneAlgStep_invariant [Fintype n] [Fintype n_z] [Fintype m]
    {A : k → Matrix n n ℝ} {B : Matrix n n_w ℝ} {C : Matrix n_z n ℝ}
    (ε₀ : ℝ) (st : LoneAlgState n n_w m k) (δV : Matrix n m ℝ)
    (cand : Option (ℝ × ℝ × Matrix m (n_w ⊕ n_w) ℝ × (k → Matrix m m ℝ)))
    (hinv : IsLoneGainFeasible A B C st.V st.etaW st.etaZ st.P st.M ∧
      (0 : n → ℝ) ∈ interior (vRepSet st.V) ∧ ∀ j : m, ¬ IsRedundantVertex st.V j) :
    (IsLoneGainFeasible A B C (loneAlgStep A B C ε₀ st δV cand).V
        (loneAlgStep A B C ε₀ st δV cand).etaW (loneAlgStep A B C ε₀ st δV cand).etaZ
        (loneAlgStep A B C ε₀ st δV cand).P (loneAlgStep A B C ε₀ st δV cand).M ∧
      (0 : n → ℝ) ∈ interior (vRepSet (loneAlgStep A B C ε₀ st δV cand).V) ∧
      ∀ j : m, ¬ IsRedundantVertex (loneAlgStep A B C ε₀ st δV cand).V j) ∧
      (loneAlgStep A B C ε₀ st δV cand).gamma ≤ st.gamma := by
  classical
  cases cand with
  | none => exact ⟨hinv, le_refl st.gamma⟩
  | some val =>
      rcases val with ⟨η_w', η_z', P', M'⟩
      dsimp only [loneAlgStep]
      split_ifs with h
      · exact ⟨⟨h.1, h.2.1, h.2.2.2⟩, h.2.2.1⟩
      · exact ⟨hinv, le_refl st.gamma⟩

private lemma loneAlgRun_invariant [Fintype n] [Fintype n_z] [Fintype m]
    {A : k → Matrix n n ℝ} {B : Matrix n n_w ℝ} {C : Matrix n_z n ℝ}
    (ε₀ : ℝ) (st₀ : LoneAlgState n n_w m k)
    (hinv : IsLoneGainFeasible A B C st₀.V st₀.etaW st₀.etaZ st₀.P st₀.M ∧
      (0 : n → ℝ) ∈ interior (vRepSet st₀.V) ∧ ∀ j : m, ¬ IsRedundantVertex st₀.V j)
    (proposals : List (Matrix n m ℝ ×
      Option (ℝ × ℝ × Matrix m (n_w ⊕ n_w) ℝ × (k → Matrix m m ℝ)))) :
    let st := loneAlgRun A B C ε₀ st₀ proposals
    IsLoneGainFeasible A B C st.V st.etaW st.etaZ st.P st.M ∧
      (0 : n → ℝ) ∈ interior (vRepSet st.V) ∧
      (∀ j : m, ¬ IsRedundantVertex st.V j) ∧
      st.gamma ≤ st₀.gamma := by
  induction proposals generalizing st₀ with
  | nil => exact ⟨hinv.1, hinv.2.1, hinv.2.2, le_refl st₀.gamma⟩
  | cons hd tl ih =>
      obtain ⟨hstep, hle1⟩ := loneAlgStep_invariant ε₀ st₀ hd.1 hd.2 hinv
      obtain ⟨hF, hV, hR, hle2⟩ := ih (loneAlgStep A B C ε₀ st₀ hd.1 hd.2) hstep
      exact ⟨hF, hV, hR, hle2.trans hle1⟩

/-- **Soundness of Algorithm 1**: starting from a feasible, non-redundant
initial `V₀` with `0 ∈ interior (vRepSet V₀)`, every run of `loneAlgRun` preserves feasibility,
interiority, and non-redundancy, yields monotonically non-increasing gain bounds, and bounds
`loneIncrGainRel (openStateSpaceRel f B C)` above by `ENNReal.ofReal st.gamma`. -/
theorem loneAlgRun_sound [Fintype n] [Fintype n_w] [Fintype n_z] [Fintype m] [Fintype k]
    {f : (n → ℝ) → (n → ℝ)} {A : k → Matrix n n ℝ}
    {B : Matrix n n_w ℝ} {C : Matrix n_z n ℝ} (hf : HasDiffPolyhedralRelaxation f A)
    (ε₀ : ℝ) (st₀ : LoneAlgState n n_w m k)
    (hV₀ : (0 : n → ℝ) ∈ interior (vRepSet st₀.V))
    (hFeas₀ : IsLoneGainFeasible A B C st₀.V st₀.etaW st₀.etaZ st₀.P st₀.M)
    (hRed₀ : ∀ j : m, ¬ IsRedundantVertex st₀.V j)
    (proposals : List (Matrix n m ℝ ×
      Option (ℝ × ℝ × Matrix m (n_w ⊕ n_w) ℝ × (k → Matrix m m ℝ)))) :
    let st := loneAlgRun A B C ε₀ st₀ proposals
    IsLoneGainFeasible A B C st.V st.etaW st.etaZ st.P st.M ∧
      (0 : n → ℝ) ∈ interior (vRepSet st.V) ∧
      (∀ j : m, ¬ IsRedundantVertex st.V j) ∧
      st.gamma ≤ st₀.gamma ∧
      loneIncrGainRel (openStateSpaceRel f B C) ≤ ENNReal.ofReal st.gamma := by
  obtain ⟨hF, hV, hR, hle⟩ := loneAlgRun_invariant ε₀ st₀ ⟨hFeas₀, hV₀, hRed₀⟩ proposals
  exact ⟨hF, hV, hR, hle, loneIncrGainRel_le_of_isLoneGainFeasible hf hV hF⟩

/-- Algorithm 2: executes `loneAlgRun` on the adjoint system
`((A_i)^T, C^T, B^T)` starting from `H₀^T` and transposes the resulting matrix back to `H`. -/
noncomputable def linftyAlgRun [Fintype n] [Fintype n_w] [Fintype m]
    (A : k → Matrix n n ℝ) (B : Matrix n n_w ℝ) (C : Matrix n_z n ℝ)
    (ε₀ : ℝ) (H₀ : Matrix m n ℝ) (P₀ : Matrix (n_z ⊕ n_z) m ℝ) (M₀ : k → Matrix m m ℝ)
    (η_z0 η_w0 : ℝ) (proposals : List (Matrix n m ℝ ×
      Option (ℝ × ℝ × Matrix m (n_z ⊕ n_z) ℝ × (k → Matrix m m ℝ)))) :
    ℝ × Matrix m n ℝ :=
  let st := loneAlgRun (fun i ↦ (A i)ᵀ) Cᵀ Bᵀ ε₀
    { V := H₀ᵀ, P := P₀ᵀ, M := fun i ↦ (M₀ i)ᵀ,
      etaW := η_z0, etaZ := η_w0, ε := ε₀, stepCount := 1 }
    proposals
  (st.gamma, st.Vᵀ)

/-- **Soundness of Algorithm 2**: running Algorithm 1 on the adjoint system
`((A_i)^T, C^T, B^T)` certifies `linftyIncrGainRel (openStateSpaceRel f B C) ≤ ENNReal.ofReal γ_∞`.
-/
theorem linftyAlgRun_sound [Fintype n] [Fintype n_w] [Fintype n_z] [Fintype m] [Fintype k]
    {f : (n → ℝ) → (n → ℝ)} {A : k → Matrix n n ℝ}
    {B : Matrix n n_w ℝ} {C : Matrix n_z n ℝ} (hf : HasDiffPolyhedralRelaxation f A)
    (ε₀ : ℝ) (H₀ : Matrix m n ℝ) (P₀ : Matrix (n_z ⊕ n_z) m ℝ) (M₀ : k → Matrix m m ℝ)
    (η_z0 η_w0 : ℝ) (hH₀ : (0 : n → ℝ) ∈ interior (vRepSet H₀ᵀ))
    (hFeas₀ : IsLinftyGainFeasible A B C H₀ η_z0 η_w0 P₀ M₀)
    (hRed₀ : ∀ j : m, ¬ IsRedundantVertex H₀ᵀ j)
    (proposals : List (Matrix n m ℝ ×
      Option (ℝ × ℝ × Matrix m (n_z ⊕ n_z) ℝ × (k → Matrix m m ℝ)))) :
    let res := linftyAlgRun A B C ε₀ H₀ P₀ M₀ η_z0 η_w0 proposals
    res.1 ≤ η_z0 / η_w0 ∧
      linftyIncrGainRel (openStateSpaceRel f B C) ≤ ENNReal.ofReal res.1 := by
  have hAdj₀ : IsLoneGainFeasible (fun i ↦ (A i)ᵀ) Cᵀ Bᵀ H₀ᵀ η_z0 η_w0 P₀ᵀ (fun i ↦ (M₀ i)ᵀ) :=
    (isLoneGainFeasible_iff_isLinftyGainFeasible_adjoint _ _ _ _ _ _ _ _).mpr hFeas₀
  set st := loneAlgRun (fun i ↦ (A i)ᵀ) Cᵀ Bᵀ ε₀
    { V := H₀ᵀ, P := P₀ᵀ, M := fun i ↦ (M₀ i)ᵀ,
      etaW := η_z0, etaZ := η_w0, ε := ε₀, stepCount := 1 }
    proposals
  obtain ⟨hF, _, _, hle⟩ := loneAlgRun_invariant ε₀
    { V := H₀ᵀ, P := P₀ᵀ, M := fun i ↦ (M₀ i)ᵀ,
      etaW := η_z0, etaZ := η_w0, ε := ε₀, stepCount := 1 }
    ⟨hAdj₀, hH₀, hRed₀⟩ proposals
  have hFeasInf : IsLinftyGainFeasible A B C st.Vᵀ st.etaW st.etaZ st.Pᵀ (fun i ↦ (st.M i)ᵀ) := by
    simpa [Matrix.transpose_transpose] using
      (isLoneGainFeasible_iff_isLinftyGainFeasible_adjoint _ _ _ _ _ _ _ _).mp hF
  exact ⟨hle, linftyIncrGainRel_le_of_isLinftyGainFeasible hf hFeasInf⟩

end Algorithms

/-! ### 4. Static Output-Feedback Control Synthesis (Section 4.2) -/

section ControlSynthesis
variable {n n_w n_z n_u n_y m k : Type*}

/-- Closed-loop vector field `x ↦ f x + B_u *ᵥ (K *ᵥ (C_y *ᵥ x))` under static output feedback
`u = K y`. -/
@[expose] def closedLoopField [Fintype n] [Fintype n_u] [Fintype n_y]
    (f : (n → ℝ) → (n → ℝ)) (B_u : Matrix n n_u ℝ)
    (K : Matrix n_u n_y ℝ) (C_y : Matrix n_y n ℝ) (x : n → ℝ) : n → ℝ :=
  f x + B_u *ᵥ (K *ᵥ (C_y *ᵥ x))
@[simp, grind =] theorem closedLoopField_apply [Fintype n] [Fintype n_u] [Fintype n_y]
    (f : (n → ℝ) → (n → ℝ)) (B_u : Matrix n n_u ℝ)
    (K : Matrix n_u n_y ℝ) (C_y : Matrix n_y n ℝ) (x : n → ℝ) :
    closedLoopField f B_u K C_y x = f x + B_u *ᵥ (K *ᵥ (C_y *ᵥ x)) := by rfl

/-- Closed-loop differential vertex matrix `A + B_u * K * C_y` of Eq. (30). -/
@[expose] def closedLoopVertex [Fintype n_u] [Fintype n_y] (A : Matrix n n ℝ) (B_u : Matrix n n_u ℝ)
    (K : Matrix n_u n_y ℝ) (C_y : Matrix n_y n ℝ) : Matrix n n ℝ :=
  A + B_u * K * C_y
@[simp, grind =] theorem closedLoopVertex_apply [Fintype n_u] [Fintype n_y]
    (A : Matrix n n ℝ) (B_u : Matrix n n_u ℝ)
    (K : Matrix n_u n_y ℝ) (C_y : Matrix n_y n ℝ) :
    closedLoopVertex A B_u K C_y = A + B_u * K * C_y := by rfl

/-- Differential polyhedral relaxation of `closedLoopField f B_u K C_y` by
`fun i ↦ closedLoopVertex (A i) B_u K C_y`. -/
theorem hasDiffPolyhedralRelaxation_closedLoop [Fintype n] [Fintype n_u] [Fintype n_y] [Fintype k]
    {f : (n → ℝ) → (n → ℝ)} {A : k → Matrix n n ℝ} (hf : HasDiffPolyhedralRelaxation f A)
    (B_u : Matrix n n_u ℝ) (K : Matrix n_u n_y ℝ) (C_y : Matrix n_y n ℝ) :
    HasDiffPolyhedralRelaxation (closedLoopField f B_u K C_y)
      (fun i ↦ closedLoopVertex (A i) B_u K C_y) := by
  let L : (n → ℝ) →L[ℝ] (n → ℝ) := (Matrix.mulVecLin (B_u * K * C_y)).toContinuousLinearMap
  have hfun : closedLoopField f B_u K C_y = fun x ↦ f x + L x := by
    ext x; simp [closedLoopField, L, Matrix.mulVec_mulVec]
  refine ⟨hfun ▸ ContDiff.add hf.contDiff L.contDiff, fun x ↦ ?_⟩
  obtain ⟨lam, hlam0, hsum, hfd⟩ := hf.2 x
  refine ⟨lam, hlam0, hsum, fun v ↦ ?_⟩
  have hderiv : fderiv ℝ (fun y ↦ f y + L y) x = fderiv ℝ f x + L :=
    ((hf.differentiable x).hasFDerivAt.add L.hasFDerivAt).fderiv
  rw [hfun, hderiv, add_apply, hfd v]
  have hL_eq : L v = ∑ i : k, lam i • ((B_u * K * C_y) *ᵥ v) := by
    rw [← Finset.sum_smul, hsum, one_smul]; rfl
  rw [hL_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only; rw [closedLoopVertex_apply, Matrix.add_mulVec, smul_add]

/-- Polyhedral incremental `ℒ₁` synthesis feasibility predicate (Eq. (30)). -/
@[expose]
def IsLoneSynthesisFeasible [Fintype n] [Fintype n_z] [Fintype n_u] [Fintype n_y] [Fintype m]
    (A : k → Matrix n n ℝ) (B : Matrix n n_w ℝ) (C : Matrix n_z n ℝ)
    (B_u : Matrix n n_u ℝ) (C_y : Matrix n_y n ℝ) (V : Matrix n m ℝ) (K : Matrix n_u n_y ℝ)
    (η_w η_z : ℝ) (P : Matrix m (n_w ⊕ n_w) ℝ) (M : k → Matrix m m ℝ) : Prop :=
  IsLoneGainFeasible (fun i ↦ closedLoopVertex (A i) B_u K C_y) B C V η_w η_z P M
@[simp, grind =] theorem isLoneSynthesisFeasible_iff [Fintype n] [Fintype n_z] [Fintype n_u]
    [Fintype n_y] [Fintype m] {A : k → Matrix n n ℝ}
    {B : Matrix n n_w ℝ} {C : Matrix n_z n ℝ} {B_u : Matrix n n_u ℝ} {C_y : Matrix n_y n ℝ}
    {V : Matrix n m ℝ} {K : Matrix n_u n_y ℝ} {η_w η_z : ℝ} {P : Matrix m (n_w ⊕ n_w) ℝ}
    {M : k → Matrix m m ℝ} :
    IsLoneSynthesisFeasible A B C B_u C_y V K η_w η_z P M ↔
      IsLoneGainFeasible (fun i ↦ closedLoopVertex (A i) B_u K C_y) B C V η_w η_z P M := by
  exact Iff.rfl

/-- Polyhedral incremental `ℒ_∞` synthesis feasibility predicate. -/
@[expose]
def IsLinftySynthesisFeasible [Fintype n] [Fintype n_w] [Fintype n_u] [Fintype n_y] [Fintype m]
    (A : k → Matrix n n ℝ) (B : Matrix n n_w ℝ) (C : Matrix n_z n ℝ)
    (B_u : Matrix n n_u ℝ) (C_y : Matrix n_y n ℝ) (H : Matrix m n ℝ) (K : Matrix n_u n_y ℝ)
    (η_z η_w : ℝ) (P : Matrix (n_z ⊕ n_z) m ℝ) (M : k → Matrix m m ℝ) : Prop :=
  IsLinftyGainFeasible (fun i ↦ closedLoopVertex (A i) B_u K C_y) B C H η_z η_w P M
@[simp, grind =] theorem isLinftySynthesisFeasible_iff [Fintype n] [Fintype n_w] [Fintype n_u]
    [Fintype n_y] [Fintype m] {A : k → Matrix n n ℝ}
    {B : Matrix n n_w ℝ} {C : Matrix n_z n ℝ} {B_u : Matrix n n_u ℝ} {C_y : Matrix n_y n ℝ}
    {H : Matrix m n ℝ} {K : Matrix n_u n_y ℝ} {η_z η_w : ℝ} {P : Matrix (n_z ⊕ n_z) m ℝ}
    {M : k → Matrix m m ℝ} :
    IsLinftySynthesisFeasible A B C B_u C_y H K η_z η_w P M ↔
      IsLinftyGainFeasible (fun i ↦ closedLoopVertex (A i) B_u K C_y) B C H η_z η_w P M := by
  exact Iff.rfl

/-- Adjoint duality for static output-feedback synthesis. -/
theorem isLoneSynthesisFeasible_iff_isLinftySynthesisFeasible_adjoint
    [Fintype n] [Fintype n_z] [Fintype n_u] [Fintype n_y] [Fintype m]
    (A : k → Matrix n n ℝ) (B : Matrix n n_w ℝ) (C : Matrix n_z n ℝ) (B_u : Matrix n n_u ℝ)
    (C_y : Matrix n_y n ℝ) (V : Matrix n m ℝ) (K : Matrix n_u n_y ℝ) (η_w η_z : ℝ)
    (P : Matrix m (n_w ⊕ n_w) ℝ) (M : k → Matrix m m ℝ) :
    IsLoneSynthesisFeasible A B C B_u C_y V K η_w η_z P M ↔
      IsLinftySynthesisFeasible (fun i ↦ (A i)ᵀ) Cᵀ Bᵀ C_yᵀ B_uᵀ Vᵀ Kᵀ η_w η_z Pᵀ
        (fun i ↦ (M i)ᵀ) := by
  rw [isLoneSynthesisFeasible_iff, isLinftySynthesisFeasible_iff,
    isLoneGainFeasible_iff_isLinftyGainFeasible_adjoint]
  have hcl : (fun i ↦ (closedLoopVertex (A i) B_u K C_y)ᵀ) =
      (fun i ↦ closedLoopVertex (A i)ᵀ C_yᵀ Kᵀ B_uᵀ) := by
    ext i r c
    rw [closedLoopVertex_apply, closedLoopVertex_apply, Matrix.transpose_add,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hcl]

/-- Closed-loop incremental `ℒ₁` gain bound certified by `IsLoneSynthesisFeasible`. -/
theorem loneIncrGainRel_closedLoop_le [Fintype n] [Fintype n_w] [Fintype n_z] [Fintype n_u]
    [Fintype n_y] [Fintype m] [Fintype k] {f : (n → ℝ) → (n → ℝ)}
    {A : k → Matrix n n ℝ} {B : Matrix n n_w ℝ} {C : Matrix n_z n ℝ} {B_u : Matrix n n_u ℝ}
    {C_y : Matrix n_y n ℝ} {V : Matrix n m ℝ} {K : Matrix n_u n_y ℝ} {η_w η_z : ℝ}
    {P : Matrix m (n_w ⊕ n_w) ℝ} {M : k → Matrix m m ℝ}
    (hf : HasDiffPolyhedralRelaxation f A) (hV : (0 : n → ℝ) ∈ interior (vRepSet V))
    (hSyn : IsLoneSynthesisFeasible A B C B_u C_y V K η_w η_z P M) :
    loneIncrGainRel (openStateSpaceRel (closedLoopField f B_u K C_y) B C) ≤
      ENNReal.ofReal (η_w / η_z) :=
  loneIncrGainRel_le_of_isLoneGainFeasible (hasDiffPolyhedralRelaxation_closedLoop hf B_u K C_y)
    hV hSyn

/-- Closed-loop incremental `ℒ_∞` gain bound certified by `IsLinftySynthesisFeasible`. -/
theorem linftyIncrGainRel_closedLoop_le [Fintype n] [Fintype n_w] [Fintype n_z] [Fintype n_u]
    [Fintype n_y] [Fintype m] [Fintype k] {f : (n → ℝ) → (n → ℝ)}
    {A : k → Matrix n n ℝ} {B : Matrix n n_w ℝ} {C : Matrix n_z n ℝ} {B_u : Matrix n n_u ℝ}
    {C_y : Matrix n_y n ℝ} {H : Matrix m n ℝ} {K : Matrix n_u n_y ℝ} {η_z η_w : ℝ}
    {P : Matrix (n_z ⊕ n_z) m ℝ} {M : k → Matrix m m ℝ}
    (hf : HasDiffPolyhedralRelaxation f A)
    (hSyn : IsLinftySynthesisFeasible A B C B_u C_y H K η_z η_w P M) :
    linftyIncrGainRel (openStateSpaceRel (closedLoopField f B_u K C_y) B C) ≤
      ENNReal.ofReal (η_z / η_w) :=
  linftyIncrGainRel_le_of_isLinftyGainFeasible
    (hasDiffPolyhedralRelaxation_closedLoop hf B_u K C_y) hSyn

/-- Linear entrywise gain-range constraints `Γ_l^T * K * Γ_r ≤ g` on controller `K`. -/
@[expose] def SatisfiesLinIneqConstraints {ι p q : Type*} [Fintype n_u] [Fintype n_y]
    (Γ_l : ι → Matrix n_u p ℝ) (Γ_r : ι → Matrix n_y q ℝ)
    (g : ι → Matrix p q ℝ) (K : Matrix n_u n_y ℝ) : Prop :=
  ∀ (c : ι) (r : p) (j : q), ((Γ_l c)ᵀ * K * Γ_r c) r j ≤ g c r j
@[grind =] theorem satisfiesLinIneqConstraints_iff {ι p q : Type*} [Fintype n_u]
    [Fintype n_y] {Γ_l : ι → Matrix n_u p ℝ} {Γ_r : ι → Matrix n_y q ℝ} {g : ι → Matrix p q ℝ}
    {K : Matrix n_u n_y ℝ} :
    SatisfiesLinIneqConstraints Γ_l Γ_r g K ↔
      ∀ (c : ι) (r : p) (j : q), ((Γ_l c)ᵀ * K * Γ_r c) r j ≤ g c r j := by exact Iff.rfl

/-- Linear sparsity constraints `Γ_l^T * K * Γ_r = 0` on controller `K`. -/
@[expose] def SatisfiesSparsityConstraints {ι p q : Type*} [Fintype n_u] [Fintype n_y]
    (Γ_l : ι → Matrix n_u p ℝ) (Γ_r : ι → Matrix n_y q ℝ) (K : Matrix n_u n_y ℝ) : Prop :=
  ∀ c : ι, (Γ_l c)ᵀ * K * Γ_r c = 0
@[grind =] theorem satisfiesSparsityConstraints_iff {ι p q : Type*} [Fintype n_u]
    [Fintype n_y] {Γ_l : ι → Matrix n_u p ℝ} {Γ_r : ι → Matrix n_y q ℝ} {K : Matrix n_u n_y ℝ} :
    SatisfiesSparsityConstraints Γ_l Γ_r K ↔ ∀ c : ι, (Γ_l c)ᵀ * K * Γ_r c = 0 := by exact Iff.rfl

/-- Feasibility predicate for the synthesis polyhedral modification LP Eq. (31). -/
@[expose] def IsLoneSynModLPFeasible {ι₁ p₁ q₁ ι₂ p₂ q₂ : Type*}
    [Fintype n] [Fintype n_z] [Fintype n_u] [Fintype n_y] [Fintype m]
    (A : k → Matrix n n ℝ) (C : Matrix n_z n ℝ) (B_u : Matrix n n_u ℝ) (C_y : Matrix n_y n ℝ)
    (V : Matrix n m ℝ) (K : Matrix n_u n_y ℝ) (η_z : ℝ)
    (P : Matrix m (n_w ⊕ n_w) ℝ) (M : k → Matrix m m ℝ)
    (Γ_ineq_l : ι₁ → Matrix n_u p₁ ℝ) (Γ_ineq_r : ι₁ → Matrix n_y q₁ ℝ)
    (g : ι₁ → Matrix p₁ q₁ ℝ) (Γ_eq_l : ι₂ → Matrix n_u p₂ ℝ) (Γ_eq_r : ι₂ → Matrix n_y q₂ ℝ)
    (ε δη_w δη_z : ℝ) (δV : Matrix n m ℝ) (δK : Matrix n_u n_y ℝ)
    (δP : Matrix m (n_w ⊕ n_w) ℝ) (δM : k → Matrix m m ℝ) : Prop :=
  IsEntrywiseNonneg (P + δP) ∧
    (0 : Matrix n (n_w ⊕ n_w) ℝ) = δV * P + V * δP ∧
    δη_w • (1 : n_w ⊕ n_w → ℝ) = (δP)ᵀ *ᵥ 1 ∧ 0 < η_z + δη_z ∧
    (∀ i : k, IsOffDiagNonneg (M i + δM i) ∧
      closedLoopVertex (A i) B_u K C_y * δV + B_u * δK * C_y * V = δV * M i + V * δM i ∧
      -(δη_z • loneOutputVertexNorms C V + η_z • loneModOutputSignDeriv C V δV) =
        (δM i)ᵀ *ᵥ 1) ∧
    (∀ r j, |δV r j| ≤ ε) ∧ (∀ r j, |δK r j| ≤ ε) ∧
    SatisfiesLinIneqConstraints Γ_ineq_l Γ_ineq_r g (K + δK) ∧
    SatisfiesSparsityConstraints Γ_eq_l Γ_eq_r (K + δK)

@[grind =] theorem isLoneSynModLPFeasible_iff {ι₁ p₁ q₁ ι₂ p₂ q₂ : Type*}
    [Fintype n] [Fintype n_z] [Fintype n_u] [Fintype n_y] [Fintype m]
    {A : k → Matrix n n ℝ} {C : Matrix n_z n ℝ} {B_u : Matrix n n_u ℝ} {C_y : Matrix n_y n ℝ}
    {V : Matrix n m ℝ} {K : Matrix n_u n_y ℝ} {η_z : ℝ}
    {P : Matrix m (n_w ⊕ n_w) ℝ} {M : k → Matrix m m ℝ}
    {Γ_ineq_l : ι₁ → Matrix n_u p₁ ℝ} {Γ_ineq_r : ι₁ → Matrix n_y q₁ ℝ}
    {g : ι₁ → Matrix p₁ q₁ ℝ} {Γ_eq_l : ι₂ → Matrix n_u p₂ ℝ} {Γ_eq_r : ι₂ → Matrix n_y q₂ ℝ}
    {ε δη_w δη_z : ℝ} {δV : Matrix n m ℝ} {δK : Matrix n_u n_y ℝ}
    {δP : Matrix m (n_w ⊕ n_w) ℝ} {δM : k → Matrix m m ℝ} :
    IsLoneSynModLPFeasible A C B_u C_y V K η_z P M Γ_ineq_l Γ_ineq_r g Γ_eq_l Γ_eq_r
      ε δη_w δη_z δV δK δP δM ↔
      IsEntrywiseNonneg (P + δP) ∧
        (0 : Matrix n (n_w ⊕ n_w) ℝ) = δV * P + V * δP ∧
        δη_w • (1 : n_w ⊕ n_w → ℝ) = (δP)ᵀ *ᵥ 1 ∧ 0 < η_z + δη_z ∧
        (∀ i : k, IsOffDiagNonneg (M i + δM i) ∧
          closedLoopVertex (A i) B_u K C_y * δV + B_u * δK * C_y * V = δV * M i + V * δM i ∧
          -(δη_z • loneOutputVertexNorms C V + η_z • loneModOutputSignDeriv C V δV) =
            (δM i)ᵀ *ᵥ 1) ∧
        (∀ r j, |δV r j| ≤ ε) ∧ (∀ r j, |δK r j| ≤ ε) ∧
        SatisfiesLinIneqConstraints Γ_ineq_l Γ_ineq_r g (K + δK) ∧
        SatisfiesSparsityConstraints Γ_eq_l Γ_eq_r (K + δK) := by exact Iff.rfl

/-- Zero perturbation is feasible for the synthesis modification LP Eq. (31) when `0 ≤ ε`. -/
theorem isLoneSynModLPFeasible_zero {ι₁ p₁ q₁ ι₂ p₂ q₂ : Type*}
    [Fintype n] [Fintype n_z] [Fintype n_u] [Fintype n_y] [Fintype m]
    {A : k → Matrix n n ℝ} {B : Matrix n n_w ℝ} {C : Matrix n_z n ℝ} {B_u : Matrix n n_u ℝ}
    {C_y : Matrix n_y n ℝ} {V : Matrix n m ℝ} {K : Matrix n_u n_y ℝ} {η_w η_z : ℝ}
    {P : Matrix m (n_w ⊕ n_w) ℝ} {M : k → Matrix m m ℝ}
    {Γ_ineq_l : ι₁ → Matrix n_u p₁ ℝ} {Γ_ineq_r : ι₁ → Matrix n_y q₁ ℝ}
    {g : ι₁ → Matrix p₁ q₁ ℝ} {Γ_eq_l : ι₂ → Matrix n_u p₂ ℝ} {Γ_eq_r : ι₂ → Matrix n_y q₂ ℝ}
    (hSyn : IsLoneSynthesisFeasible A B C B_u C_y V K η_w η_z P M)
    (hIneq : SatisfiesLinIneqConstraints Γ_ineq_l Γ_ineq_r g K)
    (hEq : SatisfiesSparsityConstraints Γ_eq_l Γ_eq_r K) {ε : ℝ} (hε : 0 ≤ ε) :
    IsLoneSynModLPFeasible A C B_u C_y V K η_z P M Γ_ineq_l Γ_ineq_r g Γ_eq_l Γ_eq_r
      ε 0 0 0 0 0 0 := by
  have h0 : loneModOutputSignDeriv C V 0 = 0 := by
    ext j; simp [loneModOutputSignDeriv, show (0 : Matrix n m ℝ)ᵀ j = 0 from rfl]
  refine ⟨by simpa using hSyn.input.nonneg, by simp, by simp, by simpa using hSyn.eta_z_pos,
    fun i ↦ ⟨by simpa using hSyn.state.offDiagNonneg i, by simp, by simp [h0]⟩,
    fun _ _ ↦ by simpa using hε, fun _ _ ↦ by simpa using hε,
    by simpa using hIneq, by simpa using hEq⟩

/-- First-order expansion of the closed-loop synthesis equality in Eq. (31). -/
theorem closedLoop_mul_add_eq_of_isLoneSynModLPFeasible {ι₁ p₁ q₁ ι₂ p₂ q₂ : Type*}
    [Fintype n] [Fintype n_z] [Fintype n_u] [Fintype n_y] [Fintype m]
    {A : k → Matrix n n ℝ} {B : Matrix n n_w ℝ} {C : Matrix n_z n ℝ} {B_u : Matrix n n_u ℝ}
    {C_y : Matrix n_y n ℝ} {V : Matrix n m ℝ} {K : Matrix n_u n_y ℝ} {η_w η_z : ℝ}
    {P : Matrix m (n_w ⊕ n_w) ℝ} {M : k → Matrix m m ℝ}
    {Γ_ineq_l : ι₁ → Matrix n_u p₁ ℝ} {Γ_ineq_r : ι₁ → Matrix n_y q₁ ℝ}
    {g : ι₁ → Matrix p₁ q₁ ℝ} {Γ_eq_l : ι₂ → Matrix n_u p₂ ℝ} {Γ_eq_r : ι₂ → Matrix n_y q₂ ℝ}
    {ε δη_w δη_z : ℝ} {δV : Matrix n m ℝ} {δK : Matrix n_u n_y ℝ}
    {δP : Matrix m (n_w ⊕ n_w) ℝ} {δM : k → Matrix m m ℝ}
    (hSyn : IsLoneSynthesisFeasible A B C B_u C_y V K η_w η_z P M)
    (hMod : IsLoneSynModLPFeasible A C B_u C_y V K η_z P M Γ_ineq_l Γ_ineq_r g Γ_eq_l Γ_eq_r
      ε δη_w δη_z δV δK δP δM) (i : k) :
    closedLoopVertex (A i) B_u (K + δK) C_y * (V + δV) - (V + δV) * (M i + δM i) =
      B_u * δK * C_y * δV - δV * δM i := by
  rcases hMod with ⟨_, _, _, _, hStMod, _⟩
  rcases hStMod i with ⟨_, hAV, _⟩
  have hcl : closedLoopVertex (A i) B_u (K + δK) C_y =
      closedLoopVertex (A i) B_u K C_y + B_u * δK * C_y := by
    simp only [closedLoopVertex_apply, Matrix.mul_add, Matrix.add_mul]; abel
  have hexp : (closedLoopVertex (A i) B_u K C_y + B_u * δK * C_y) * (V + δV) -
      (V + δV) * (M i + δM i) =
      (closedLoopVertex (A i) B_u K C_y * V - V * M i) +
        (closedLoopVertex (A i) B_u K C_y * δV + B_u * δK * C_y * V -
          (δV * M i + V * δM i)) + B_u * δK * C_y * δV - δV * δM i := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add]; abel
  rw [hcl, hexp, hSyn.state.mul_eq i, sub_self, hAV, sub_self, add_zero, zero_add]

end ControlSynthesis

/-! ### 5. Forward Euler Discretization Bridge (Section 4.3) -/

section EulerDiscretization
variable {n n_w n_z m k : Type*} [Fintype n] [Fintype n_w] [Fintype n_z] [Fintype m]
  [DecidableEq n]

/-- Forward Euler discretization bridge (Section 4.3): discrete-time polyhedral invariance under
`I + τ A_i` with `τ > 0` implies continuous-time `IsLinftyGainStateFeasible` with
`M_i = τ⁻¹ (M_{d,i} - I)`. -/
theorem isLinftyGainStateFeasible_of_euler_invariance [DecidableEq m] (A : k → Matrix n n ℝ)
    (B : Matrix n n_w ℝ) (H : Matrix m n ℝ) {τ η_w : ℝ} (hτ : 0 < τ) (hη_w : 0 < η_w)
    (M_d : k → Matrix m m ℝ)
    (hNonneg : ∀ i : k, IsEntrywiseNonneg (M_d i))
    (hInv : ∀ i : k, H * (1 + τ • A i) = M_d i * H)
    (hRow : ∀ i : k, M_d i *ᵥ 1 + (τ * η_w) • linftyInputFacetNorms B H = 1) :
    IsLinftyGainStateFeasible A B H η_w (fun i ↦ τ⁻¹ • (M_d i - 1)) := by
  refine ⟨hη_w, fun i ↦ ⟨fun r j hrj ↦ ?_, ?_, ?_⟩⟩
  · simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_ne hrj, sub_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hτ.le) (hNonneg i r j)
  · have h1 : H + τ • (H * A i) = M_d i * H := by
      simpa [Matrix.mul_add, Matrix.mul_smul] using hInv i
    have h2 : τ • (H * A i) = (M_d i - 1) * H := by
      rw [Matrix.sub_mul, Matrix.one_mul]; exact eq_sub_of_add_eq' h1
    rw [Matrix.smul_mul, ← h2, smul_smul, inv_mul_cancel₀ hτ.ne', one_smul]
  · ext j
    have hj := congrFun (hRow i) j
    simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.smul_apply,
      Pi.sub_apply, Pi.one_apply, smul_eq_mul, Pi.add_apply] at hj ⊢
    have hsub : (M_d i *ᵥ 1) j - 1 = -(τ * η_w * linftyInputFacetNorms B H j) := by linarith
    rw [hsub]; field_simp [hτ.ne']

/-- Continuous-time incremental `ℒ_∞` gain bound from forward Euler discrete-time invariance. -/
theorem linftyIncrGainRel_le_of_euler_invariance [Fintype k] {f : (n → ℝ) → (n → ℝ)}
    {A : k → Matrix n n ℝ} {B : Matrix n n_w ℝ} {C : Matrix n_z n ℝ} {H : Matrix m n ℝ}
    {τ η_z η_w : ℝ} {P : Matrix (n_z ⊕ n_z) m ℝ} (hτ : 0 < τ) (hη_w : 0 < η_w)
    (hf : HasDiffPolyhedralRelaxation f A)
    (M_d : k → Matrix m m ℝ)
    (hNonneg : ∀ i : k, IsEntrywiseNonneg (M_d i))
    (hInv : ∀ i : k, H * (1 + τ • A i) = M_d i * H)
    (hRow : ∀ i : k,
      let _ := Classical.decEq m
      M_d i *ᵥ 1 + (τ * η_w) • linftyInputFacetNorms B H = 1)
    (hOut : IsLinftyGainOutputFeasible C H η_z P) :
    linftyIncrGainRel (openStateSpaceRel f B C) ≤ ENNReal.ofReal (η_z / η_w) := by
  classical
  exact linftyIncrGainRel_le_of_isLinftyGainFeasible hf
    ⟨isLinftyGainStateFeasible_of_euler_invariance A B H hτ hη_w M_d hNonneg hInv hRow, hOut⟩

end EulerDiscretization

end Papers.arxiv_2207_04334
