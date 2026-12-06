module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Almaraz, Piotr Kalita, José A. Langa,
   Fernando Soler-Toscano, "Structural stability of invasion graphs for Lotka--Volterra
   systems", arXiv:2209.09802, https://arxiv.org/abs/2209.09802. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09802.MorseSmaleAndSymmetric
public import Papers.arxiv_2209_09802.StructuralStability

import Mathlib.Analysis.Matrix.PosDef

/-!
# Stability Synthesis, Cyclic Examples, and Formalization Notes

Formalizes under standard Lean axioms (`arXiv:2209.09802v6`, `ecology_v03_03_24_submit_PK.tex`,
`README.md#formalization-notes`):

1. **Joint structural stability instantiation (`morseExample_structural_stability_nonvacuous`)**:
   instantiates `structural_stability_thm` and `maximalStabilityConvexCone` on the 3-species
   ecological system `(morseExampleA, morseExampleB)` (`Fin 3`, 6 admissible communities, strictly
   positive GASS, and heteroclinic connection `{2} → {0, 2}`).
2. **Cyclic Volterra–Lyapunov stable example and symmetric gradient corollary**:
   `(cyclicCounterexampleA, cyclicCounterexampleB)` on `Fin 3` is Volterra–Lyapunov stable and has
   five spectrally hyperbolic admissible communities, exhibiting a directed 3-cycle
   `{0} → {1} → {2} → {0}` in both `invasionDigraph` and `attractorConnectionDigraph` (cf.
   Example 26 in `v6`); paired with the unconditional symmetric corollary
   `lvGlobalAttractor_structure_of_isSymm`.
3. **Boundary face complement distinction and singleton-intersection identity**:
   `coneComplement_counterexample_fin_two` and `zeroOnFace_eq_inter_sdiff_singleton`.
4. **Constant equilibrium trajectory example for Hofbauer's lemma (Lemma 16)**:
   `hofbauer_constant_trajectory_counterexample` on `Fin 1` clarifying the distinctness/nonconstancy
   convention.
5. **Sign sensitivity verification for the nonhyperbolic hyperplane equations (Section 5.2)**:
   `nonhyperbolic_plus_sign_counterexample` on `Fin 2` confirming the `-` sign in `v6`.
6. **Exact Jacobian entry evaluation in Example 34 (`morseExample_jacobian_entry_discrepancy`)**:
   rational verification of `(lvJacobianMatrix morseExampleA morseExampleB u₂) 2 0`.
-/

public section

namespace Papers.arxiv_2209_09802

open Filter Function Matrix Metric Set Topology

private lemma posDef_diagonal_real {ι : Type*} [Finite ι] [DecidableEq ι] {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) : (Matrix.diagonal d).PosDef := by
  cases nonempty_fintype ι
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_pos' (fun i _ ↦ by nlinarith [hd i, sq_nonneg (x i)])
      ⟨i₀, Finset.mem_univ i₀, by nlinarith [hd i₀, sq_pos_of_ne_zero hi₀]⟩

private lemma eq_equilibrium_of_det_ne_zero_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {b : ι → ℝ} {I : Finset ι} {u : ι → ℝ}
    (hdet : (principalSubmatrix A I).det ≠ 0) (hu_nn : u ∈ nonnegCone ι)
    (hu_eq : lvField A b u = 0) (hsupp : supportFinset u = I) :
    I ∈ admissibleCommunities A b ∧ equilibriumOfCommunity A b I = u := by
  have hu_ext : u = extendByZero I (subvector u I) := by
    ext i
    by_cases hi : i ∈ I
    · simp [hi]
    · rw [extendByZero_apply_of_notMem _ hi]
      rw [← hsupp, mem_supportFinset_iff] at hi
      exact le_antisymm (not_lt.mp hi) (hu_nn i)
  have hsys : -subvector b I = principalSubmatrix A I *ᵥ subvector u I := by
    ext ⟨i, hi⟩
    have h0 := (mul_eq_zero.mp (congrFun hu_eq i)).resolve_left
      (mem_supportFinset_iff.mp (hsupp.symm ▸ hi)).ne'
    have hmv : (principalSubmatrix A I *ᵥ subvector u I) ⟨i, hi⟩ = (A *ᵥ u) i := by
      conv_rhs => rw [hu_ext]
      rw [mulVec_extendByZero_of_mem A I _ hi]
    rw [hmv, Pi.neg_apply, subvector_apply]
    linarith
  refine ⟨mem_admissibleCommunities_iff.mpr (isAdmissibleCommunity_iff.mpr
    ⟨u, hu_nn, hu_eq, hsupp⟩), (hu_ext.trans ?_).symm⟩
  rw [equilibriumOfCommunity_def, ← Matrix.mulVec_neg, hsys, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]

/-! ### 1. Joint Structural Stability Synthesis on `(morseExampleA, morseExampleB)` -/

/-- Joint instantiation of `structural_stability_thm` and `maximalStabilityConvexCone` on the
three-species Lotka–Volterra system `(morseExampleA, morseExampleB)`, witnessing Volterra–Lyapunov
stability, six spectrally hyperbolic admissible communities, a strictly positive GASS, a
nontrivial heteroclinic edge `{2} → {0, 2}`, membership in an open convex stability cone outside
`nonhyperbolicSet morseExampleA`, and an explicit Frobenius–Euclidean perturbation ball preserving
all six communities, `invasionDigraph`, and `attractorConnectionDigraph`. -/
theorem morseExample_structural_stability_nonvacuous :
    morseExampleA.IsVolterraLyapunovStable ∧
    morseExampleB ∉ nonhyperbolicSet morseExampleA ∧
    gassOf morseExampleA morseExampleB isVolterraLyapunovStable_morseExampleA ∈
      posCone (Fin 3) ∧
    (attractorConnectionDigraph morseExampleA morseExampleB).Adj {2} {0, 2} ∧
    (∃ hhyp : AllAdmissibleEquilibriaHyperbolic morseExampleA morseExampleB,
      morseExampleB ∈
        maximalStabilityConvexCone isVolterraLyapunovStable_morseExampleA hhyp ∧
      IsOpen
        (maximalStabilityConvexCone isVolterraLyapunovStable_morseExampleA hhyp :
          Set (Fin 3 → ℝ))) ∧
    ∃ ε > 0, ∀ (A : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ),
      frobDist A morseExampleA < ε → euclidDist b morseExampleB < ε →
      A.IsVolterraLyapunovStable ∧
      admissibleCommunities A b = {∅, {0}, {2}, {0, 1}, {0, 2}, {0, 1, 2}} ∧
      (admissibleCommunities A b).card = 6 ∧
      AllAdmissibleEquilibriaHyperbolic A b ∧
      invasionDigraph A b = invasionDigraph morseExampleA morseExampleB ∧
      attractorConnectionDigraph A b =
        attractorConnectionDigraph morseExampleA morseExampleB ∧
      (attractorConnectionDigraph A b).Adj {2} {0, 2} := by
  have hA := isVolterraLyapunovStable_morseExampleA
  have hadm := admissibleCommunities_and_equilibria_morseExample
  have hadj := not_isGradientMorseSmaleODE_morseExample.1
  have hhyp : AllAdmissibleEquilibriaHyperbolic morseExampleA morseExampleB := by
    rw [allAdmissibleEquilibriaHyperbolic_def]
    exact fun _ hI ↦ isSpectrallyHyperbolic_morseExample hI
  have hstab_max :=
    (isStabilityNeighborhood_def _ _ _).mp (isStabilityNeighborhood_maximalStabilityRegion hA hhyp)
  obtain ⟨ε, hε, hball⟩ := structural_stability_thm hA hhyp
  refine ⟨hA, ?_, ?_, hadj, ⟨hhyp, ?_, ?_⟩, ε, hε, fun A b hf he ↦ ?_⟩
  · rw [mem_nonhyperbolicSet_iff]
    exact not_not.mpr hhyp
  · rw [hadm.2.2.2.2.2.1, mem_posCone_iff]
    intro i
    fin_cases i <;> norm_num
  · rw [← SetLike.mem_coe, coe_maximalStabilityConvexCone]
    exact hstab_max.2.1
  · rw [coe_maximalStabilityConvexCone]
    exact hstab_max.1
  · obtain ⟨hAp, hEp, hhypp, _, hIGp, hACp⟩ := hball A b hf he
    exact ⟨hAp, hEp.trans hadm.1, hEp ▸ hadm.2.1, hhypp, hIGp, hACp, hACp.symm ▸ hadj⟩

/-! ### 2. Cyclic Volterra–Lyapunov Stable Counterexample and Symmetric Gradient Corollary -/

/-- Three-species Volterra–Lyapunov stable interaction matrix with antisymmetric off-diagonal
competition/facilitation generating a Rock–Paper–Scissors heteroclinic 3-cycle. -/
noncomputable def cyclicCounterexampleA : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-1, -2, 2; 2, -1, -2; -2, 2, -1]

theorem cyclicCounterexampleA_def :
    cyclicCounterexampleA = !![-1, -2, 2; 2, -1, -2; -2, 2, -1] := by
  rfl

/-- Intrinsic growth vector `![1, 1, 1]` paired with `cyclicCounterexampleA`. -/
noncomputable def cyclicCounterexampleB : Fin 3 → ℝ :=
  ![1, 1, 1]

theorem cyclicCounterexampleB_def :
    cyclicCounterexampleB = ![1, 1, 1] := by
  rfl

/-- `cyclicCounterexampleA` is Volterra–Lyapunov stable, witnessed by unit weights `h = (1, 1, 1)`
for which `-(H A + Aᵀ H) = 2 I₃` is diagonal positive definite. -/
theorem isVolterraLyapunovStable_cyclicCounterexampleA :
    cyclicCounterexampleA.IsVolterraLyapunovStable := by
  rw [Matrix.isVolterraLyapunovStable_iff]
  refine ⟨fun _ ↦ 1, fun _ ↦ one_pos, ?_⟩
  have hdiag :
      -(Matrix.diagonal (fun _ : Fin 3 ↦ (1 : ℝ)) * cyclicCounterexampleA +
          cyclicCounterexampleAᵀ * Matrix.diagonal (fun _ : Fin 3 ↦ (1 : ℝ))) =
        Matrix.diagonal (fun _ : Fin 3 ↦ (2 : ℝ)) := by
    rw [Matrix.diagonal_one, one_mul, mul_one]
    ext i j
    rw [cyclicCounterexampleA_def]
    simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  rw [hdiag]
  exact posDef_diagonal_real fun _ ↦ two_pos

private lemma cyclic_eq_aux {I : Finset (Fin 3)} {u : Fin 3 → ℝ}
    (h : ∀ i : Fin 3, 0 ≤ u i ∧ (0 < u i ↔ i ∈ I) ∧
      u i * (cyclicCounterexampleB i + ∑ j : Fin 3, cyclicCounterexampleA i j * u j) = 0) :
    I ∈ admissibleCommunities cyclicCounterexampleA cyclicCounterexampleB ∧
      equilibriumOfCommunity cyclicCounterexampleA cyclicCounterexampleB I = u :=
  eq_equilibrium_of_det_ne_zero_aux
    (appendixC_vlStable_principalSubmatrix
      isVolterraLyapunovStable_cyclicCounterexampleA I).det_ne_zero
    (fun i ↦ (h i).1)
    (by ext i; simpa [lvField_apply, Matrix.mulVec, dotProduct] using (h i).2.2)
    (by ext i; rw [mem_supportFinset_iff]; exact (h i).2.1)

private lemma equilibria_cyclicCounterexample :
    let c := admissibleCommunities cyclicCounterexampleA cyclicCounterexampleB
    let eq := equilibriumOfCommunity cyclicCounterexampleA cyclicCounterexampleB
    (∅ ∈ c ∧ eq ∅ = ![0, 0, 0]) ∧
    ({0} ∈ c ∧ eq {0} = ![1, 0, 0]) ∧
    ({1} ∈ c ∧ eq {1} = ![0, 1, 0]) ∧
    ({2} ∈ c ∧ eq {2} = ![0, 0, 1]) ∧
    (({0, 1, 2} : Finset (Fin 3)) ∈ c ∧ eq {0, 1, 2} = ![1, 1, 1]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    exact cyclic_eq_aux fun i ↦ by
      rw [cyclicCounterexampleA_def, cyclicCounterexampleB_def]
      fin_cases i <;> norm_num [Fin.sum_univ_three]

private lemma admissibleCommunities_cyclicCounterexample_eq :
    admissibleCommunities cyclicCounterexampleA cyclicCounterexampleB =
      {∅, {0}, {1}, {2}, {0, 1, 2}} := by
  have he := equilibria_cyclicCounterexample
  have hnot_pair :
      ∀ I ∈ admissibleCommunities cyclicCounterexampleA cyclicCounterexampleB,
        I ≠ {0, 1} ∧ I ≠ {0, 2} ∧ I ≠ {1, 2} := by
    intro I hI
    obtain ⟨u, hu_nn, hu_eq, rfl⟩ :=
      isAdmissibleCommunity_iff.mp (mem_admissibleCommunities_iff.mp hI)
    have hf0 := congrFun hu_eq 0
    have hf1 := congrFun hu_eq 1
    have hf2 := congrFun hu_eq 2
    rw [lvField_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      cyclicCounterexampleA_def, cyclicCounterexampleB_def] at hf0 hf1 hf2
    norm_num at hf0 hf1 hf2
    refine ⟨fun h01 ↦ ?_, fun h02 ↦ ?_, fun h12 ↦ ?_⟩
    · have hu0 : 0 < u 0 := mem_supportFinset_iff.mp (h01 ▸ by decide)
      have hu1 : 0 < u 1 := mem_supportFinset_iff.mp (h01 ▸ by decide)
      have hu2 : u 2 = 0 := le_antisymm
        (not_lt.mp fun hp ↦ absurd (h01 ▸ mem_supportFinset_iff.mpr hp) (by decide)) (hu_nn 2)
      rw [hu2] at hf0 hf1
      linarith [hf0.resolve_left hu0.ne', hf1.resolve_left hu1.ne']
    · have hu0 : 0 < u 0 := mem_supportFinset_iff.mp (h02 ▸ by decide)
      have hu2 : 0 < u 2 := mem_supportFinset_iff.mp (h02 ▸ by decide)
      have hu1 : u 1 = 0 := le_antisymm
        (not_lt.mp fun hp ↦ absurd (h02 ▸ mem_supportFinset_iff.mpr hp) (by decide)) (hu_nn 1)
      rw [hu1] at hf0 hf2
      linarith [hf0.resolve_left hu0.ne', hf2.resolve_left hu2.ne']
    · have hu1 : 0 < u 1 := mem_supportFinset_iff.mp (h12 ▸ by decide)
      have hu2 : 0 < u 2 := mem_supportFinset_iff.mp (h12 ▸ by decide)
      have hu0 : u 0 = 0 := le_antisymm
        (not_lt.mp fun hp ↦ absurd (h12 ▸ mem_supportFinset_iff.mpr hp) (by decide)) (hu_nn 0)
      rw [hu0] at hf1 hf2
      linarith [hf1.resolve_left hu1.ne', hf2.resolve_left hu2.ne']
  have hall : ∀ J : Finset (Fin 3), J = ∅ ∨ J = {0} ∨ J = {1} ∨ J = {2} ∨
      J = {0, 1} ∨ J = {0, 2} ∨ J = {1, 2} ∨ J = {0, 1, 2} := by decide
  ext I
  rcases hall I with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [iff_of_true he.1.1 (by decide), iff_of_true he.2.1.1 (by decide),
    iff_of_true he.2.2.1.1 (by decide), iff_of_true he.2.2.2.1.1 (by decide),
    iff_of_false (fun h ↦ (hnot_pair {0, 1} h).1 rfl) (by decide),
    iff_of_false (fun h ↦ (hnot_pair {0, 2} h).2.1 rfl) (by decide),
    iff_of_false (fun h ↦ (hnot_pair {1, 2} h).2.2 rfl) (by decide),
    iff_of_true he.2.2.2.2.1 (by decide)]

/-- The system `(cyclicCounterexampleA, cyclicCounterexampleB)` has exactly five admissible
communities `∅, {0}, {1}, {2}, {0, 1, 2}`, and every admissible equilibrium is spectrally
hyperbolic. -/
theorem allAdmissibleEquilibriaHyperbolic_cyclicCounterexample :
    admissibleCommunities cyclicCounterexampleA cyclicCounterexampleB =
      {∅, {0}, {1}, {2}, {0, 1, 2}} ∧
    AllAdmissibleEquilibriaHyperbolic cyclicCounterexampleA cyclicCounterexampleB := by
  have he := equilibria_cyclicCounterexample
  refine ⟨admissibleCommunities_cyclicCounterexample_eq,
    (allAdmissibleEquilibriaHyperbolic_iff_invasionRate_ne_zero
      isVolterraLyapunovStable_cyclicCounterexampleA cyclicCounterexampleB).mpr ?_⟩
  intro I hI j hj
  rw [admissibleCommunities_cyclicCounterexample_eq] at hI
  simp only [Finset.mem_insert, Finset.mem_singleton] at hI
  rcases hI with rfl | rfl | rfl | rfl | rfl <;>
    rw [invasionRate_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    simp only [he.1.2, he.2.1.2, he.2.2.1.2, he.2.2.2.1.2, he.2.2.2.2.2] <;>
    rw [cyclicCounterexampleA_def, cyclicCounterexampleB_def]
  all_goals
    fin_cases j <;>
      first | (exfalso; revert hj; decide) | norm_num

/-- `invasionDigraph cyclicCounterexampleA cyclicCounterexampleB` contains the directed 3-cycle
`{0} → {1} → {2} → {0}`, hence `Relation.TransGen Adj {0} {0}`. -/
theorem invasionDigraph_three_cycle_cyclicCounterexample :
    (invasionDigraph cyclicCounterexampleA cyclicCounterexampleB).Adj {0} {1} ∧
    (invasionDigraph cyclicCounterexampleA cyclicCounterexampleB).Adj {1} {2} ∧
    (invasionDigraph cyclicCounterexampleA cyclicCounterexampleB).Adj {2} {0} ∧
    Relation.TransGen
      (invasionDigraph cyclicCounterexampleA cyclicCounterexampleB).Adj {0} {0} := by
  have he := equilibria_cyclicCounterexample
  have hr01 : invasionRate cyclicCounterexampleA cyclicCounterexampleB {0} 1 = 3 := by
    rw [invasionRate_def, he.2.1.2, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      cyclicCounterexampleA_def, cyclicCounterexampleB_def]
    norm_num
  have hr02 : invasionRate cyclicCounterexampleA cyclicCounterexampleB {0} 2 = -1 := by
    rw [invasionRate_def, he.2.1.2, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      cyclicCounterexampleA_def, cyclicCounterexampleB_def]
    norm_num
  have hr10 : invasionRate cyclicCounterexampleA cyclicCounterexampleB {1} 0 = -1 := by
    rw [invasionRate_def, he.2.2.1.2, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      cyclicCounterexampleA_def, cyclicCounterexampleB_def]
    norm_num
  have hr12 : invasionRate cyclicCounterexampleA cyclicCounterexampleB {1} 2 = 3 := by
    rw [invasionRate_def, he.2.2.1.2, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      cyclicCounterexampleA_def, cyclicCounterexampleB_def]
    norm_num
  have hr20 : invasionRate cyclicCounterexampleA cyclicCounterexampleB {2} 0 = 3 := by
    rw [invasionRate_def, he.2.2.2.1.2, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      cyclicCounterexampleA_def, cyclicCounterexampleB_def]
    norm_num
  have hr21 : invasionRate cyclicCounterexampleA cyclicCounterexampleB {2} 1 = -1 := by
    rw [invasionRate_def, he.2.2.2.1.2, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      cyclicCounterexampleA_def, cyclicCounterexampleB_def]
    norm_num
  have h01 : (invasionDigraph cyclicCounterexampleA cyclicCounterexampleB).Adj {0} {1} :=
    invasionDigraph_adj_iff.mpr ⟨he.2.1.1, he.2.2.1.1, by decide,
      fun i hi ↦ by obtain rfl : i = 1 := (by revert i hi; decide); rw [hr01]; norm_num,
      fun i hi ↦ by obtain rfl : i = 0 := (by revert i hi; decide); rw [hr10]; norm_num⟩
  have h12 : (invasionDigraph cyclicCounterexampleA cyclicCounterexampleB).Adj {1} {2} :=
    invasionDigraph_adj_iff.mpr ⟨he.2.2.1.1, he.2.2.2.1.1, by decide,
      fun i hi ↦ by obtain rfl : i = 2 := (by revert i hi; decide); rw [hr12]; norm_num,
      fun i hi ↦ by obtain rfl : i = 1 := (by revert i hi; decide); rw [hr21]; norm_num⟩
  have h20 : (invasionDigraph cyclicCounterexampleA cyclicCounterexampleB).Adj {2} {0} :=
    invasionDigraph_adj_iff.mpr ⟨he.2.2.2.1.1, he.2.1.1, by decide,
      fun i hi ↦ by obtain rfl : i = 0 := (by revert i hi; decide); rw [hr20]; norm_num,
      fun i hi ↦ by obtain rfl : i = 2 := (by revert i hi; decide); rw [hr02]; norm_num⟩
  exact ⟨h01, h12, h20, ((Relation.TransGen.single h01).tail h12).tail h20⟩

/-- `attractorConnectionDigraph` coincides with `invasionDigraph` on
`(cyclicCounterexampleA, cyclicCounterexampleB)` and therefore realizes a 3-cycle of nonconstant
heteroclinic trajectories `{0} → {1} → {2} → {0}` inside the compact global attractor. -/
theorem attractorConnectionDigraph_three_cycle_cyclicCounterexample :
    invasionDigraph cyclicCounterexampleA cyclicCounterexampleB =
      attractorConnectionDigraph cyclicCounterexampleA cyclicCounterexampleB ∧
    (attractorConnectionDigraph cyclicCounterexampleA cyclicCounterexampleB).Adj {0} {1} ∧
    (attractorConnectionDigraph cyclicCounterexampleA cyclicCounterexampleB).Adj {1} {2} ∧
    (attractorConnectionDigraph cyclicCounterexampleA cyclicCounterexampleB).Adj {2} {0} ∧
    Relation.TransGen
      (attractorConnectionDigraph cyclicCounterexampleA cyclicCounterexampleB).Adj {0} {0} := by
  have hA := isVolterraLyapunovStable_cyclicCounterexampleA
  have hne := (allAdmissibleEquilibriaHyperbolic_iff_invasionRate_ne_zero hA
    cyclicCounterexampleB).mp allAdmissibleEquilibriaHyperbolic_cyclicCounterexample.2
  have heq := invasionDigraph_eq_attractorConnectionDigraph hA hne
  have hcyc := invasionDigraph_three_cycle_cyclicCounterexample
  exact ⟨heq, heq ▸ hcyc.1, heq ▸ hcyc.2.1, heq ▸ hcyc.2.2.1, heq ▸ hcyc.2.2.2⟩

/-- Neither `invasionDigraph` nor `attractorConnectionDigraph` is acyclic on
`(cyclicCounterexampleA, cyclicCounterexampleB)`, and `lvSemiflow` is not a gradient system. -/
theorem not_acyclic_and_not_isGradientSystem_cyclicCounterexample :
    ¬ (invasionDigraph cyclicCounterexampleA cyclicCounterexampleB).IsAcyclic ∧
    ¬ (attractorConnectionDigraph cyclicCounterexampleA cyclicCounterexampleB).IsAcyclic ∧
    ¬ Dynamics.Semigroup.IsGradientSystem
      (lvSemiflow cyclicCounterexampleA cyclicCounterexampleB
        isVolterraLyapunovStable_cyclicCounterexampleA) := by
  refine ⟨fun h ↦ h.not_transGen_self {0} invasionDigraph_three_cycle_cyclicCounterexample.2.2.2,
    fun h ↦ h.not_transGen_self {0}
      attractorConnectionDigraph_three_cycle_cyclicCounterexample.2.2.2.2,
    fun hG ↦ (lvGlobalAttractor_structure_of_isGradientSystem
      isVolterraLyapunovStable_cyclicCounterexampleA hG).2.2.1 {0}
      invasionDigraph_three_cycle_cyclicCounterexample.2.2.2⟩

/-- Unconditional global-attractor heteroclinic decomposition, acyclicity, and strict topological
ordering for any symmetric Volterra–Lyapunov stable matrix `A`. -/
theorem lvGlobalAttractor_structure_of_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsVolterraLyapunovStable) (hsym : A.IsSymm) (b : ι → ℝ) :
    (∀ x ∈ lvGlobalAttractor A b hA,
      (∃ I ∈ admissibleCommunities A b, (x : ι → ℝ) = equilibriumOfCommunity A b I) ∨
      ∃ I₁ ∈ admissibleCommunities A b, ∃ I₂ ∈ admissibleCommunities A b, I₁ ≠ I₂ ∧
        ∃ γ : ℝ → ι → ℝ, IsLVCompleteTrajectory A b γ ∧ Bornology.IsBounded (Set.range γ) ∧
          γ 0 = x.1 ∧ (∃ t₁ t₂ : ℝ, γ t₁ ≠ γ t₂) ∧
          Tendsto γ atBot (𝓝 (equilibriumOfCommunity A b I₁)) ∧
          Tendsto γ atTop (𝓝 (equilibriumOfCommunity A b I₂))) ∧
    (∀ I : Finset ι, ¬ Relation.TransGen (attractorConnectionDigraph A b).Adj I I) ∧
    (∀ I : Finset ι, ¬ Relation.TransGen (invasionDigraph A b).Adj I I) ∧
    (∃ L : List (Finset ι), L.Nodup ∧ (∀ I : Finset ι, I ∈ L ↔ I ∈ admissibleCommunities A b) ∧
      ∀ {I₁ I₂ : Finset ι}, (attractorConnectionDigraph A b).Adj I₁ I₂ →
        ∃ (i j : Fin L.length), i < j ∧ L[i] = I₁ ∧ L[j] = I₂) :=
  lvGlobalAttractor_structure_of_isGradientSystem hA
    (isGradientSystem_lvSemiflow_of_isSymm hA hsym b)

/-! ### 3. Boundary Face Complement Counterexample and Singleton-Intersection Identity -/

/-- On `Fin 2` with `J = {0, 1}`, the boundary point `![1, 0]` belongs to
`nonnegCone (Fin 2) \ posConeOn J` while failing `∀ i ∈ J, x i = 0`, showing the two sets differ
whenever `|J| ≥ 2`. -/
theorem coneComplement_counterexample_fin_two :
    let J : Set (Fin 2) := {0, 1}
    (![(1 : ℝ), 0] ∈ nonnegCone (Fin 2) \ posConeOn J) ∧
    (![(1 : ℝ), 0] ∉ {x ∈ nonnegCone (Fin 2) | ∀ i ∈ J, x i = 0}) ∧
    {x ∈ nonnegCone (Fin 2) | ∀ i ∈ J, x i = 0} ≠ nonnegCone (Fin 2) \ posConeOn J := by
  intro J
  have hmem : ![(1 : ℝ), 0] ∈ nonnegCone (Fin 2) \ posConeOn J := by
    refine ⟨?_, fun hpos ↦ ?_⟩
    · rw [mem_nonnegCone_iff]
      intro i
      fin_cases i <;> norm_num
    · have h1 := (mem_posConeOn_iff.mp hpos).2 1 (by simp [J])
      norm_num at h1
  have hnot : ![(1 : ℝ), 0] ∉ {x ∈ nonnegCone (Fin 2) | ∀ i ∈ J, x i = 0} := by
    intro h0
    have h00 := h0.2 0 (by simp [J])
    norm_num at h00
  exact ⟨hmem, hnot, fun heq ↦ hnot (heq ▸ hmem)⟩

/-- Repaired boundary face identity: for every index subset `J : Set ι`, the coordinate-vanishing
face `{x ∈ nonnegCone ι | ∀ i ∈ J, x i = 0}` equals the intersection over singleton complements
`nonnegCone ι ∩ ⋂ i ∈ J, (nonnegCone ι \ posConeOn {i})` (and `⋂ i ∈ J, ...` when `J.Nonempty`). -/
theorem zeroOnFace_eq_inter_sdiff_singleton {ι : Type*} (J : Set ι) :
    {x ∈ nonnegCone ι | ∀ i ∈ J, x i = 0} =
      nonnegCone ι ∩ ⋂ i ∈ J, (nonnegCone ι \ posConeOn {i}) ∧
    (J.Nonempty → {x ∈ nonnegCone ι | ∀ i ∈ J, x i = 0} =
      ⋂ i ∈ J, (nonnegCone ι \ posConeOn {i})) := by
  have hmain :
      {x ∈ nonnegCone ι | ∀ i ∈ J, x i = 0} =
        nonnegCone ι ∩ ⋂ i ∈ J, (nonnegCone ι \ posConeOn {i}) := by
    ext x
    simp only [Set.mem_sep_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_sdiff,
      mem_posConeOn_iff, Set.mem_singleton_iff, forall_eq]
    refine ⟨fun ⟨hx, h0⟩ ↦ ⟨hx, fun i hi ↦ ⟨hx, fun ⟨_, hp⟩ ↦ (h0 i hi ▸ hp).false⟩⟩,
      fun ⟨hx, hs⟩ ↦ ⟨hx, fun i hi ↦ le_antisymm (not_lt.mp fun hp ↦ (hs i hi).2 ⟨hx, hp⟩)
        (mem_nonnegCone_iff.mp hx i)⟩⟩
  refine ⟨hmain, fun ⟨i₀, hi₀⟩ ↦ hmain.trans ?_⟩
  exact Set.inter_eq_right.mpr fun x hx ↦ ((Set.mem_iInter₂.mp hx) i₀ hi₀).1

/-! ### 4. Constant Trajectory Counterexample for Hofbauer's Heteroclinic Lemma -/

/-- One-species symmetric Volterra–Lyapunov stable gradient system `A = !![-1]`, `b = ![1]` on
`Fin 1`: all principal minors of `A` are nonzero, all admissible equilibria are spectrally
hyperbolic, and the constant equilibrium trajectory `γ(t) = ![1]` converges to `u*({0})` as
`t → ±∞`, yet `({0}, {0})` is not a directed edge of `invasionDigraph A b`. -/
theorem hofbauer_constant_trajectory_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := !![(-1 : ℝ)]
    let b : Fin 1 → ℝ := ![(1 : ℝ)]
    let γ : ℝ → Fin 1 → ℝ := fun _ ↦ ![(1 : ℝ)]
    ∃ hA : A.IsVolterraLyapunovStable,
      A.IsSymm ∧
      Dynamics.Semigroup.IsGradientSystem (lvSemiflow A b hA) ∧
      (∀ J : Finset (Fin 1), (principalSubmatrix A J).det ≠ 0) ∧
      ({0} ∈ admissibleCommunities A b ∧ AllAdmissibleEquilibriaHyperbolic A b) ∧
      IsLVCompleteTrajectory A b γ ∧
      (Tendsto γ atBot (𝓝 (equilibriumOfCommunity A b {0})) ∧
        Tendsto γ atTop (𝓝 (equilibriumOfCommunity A b {0}))) ∧
      ¬ (invasionDigraph A b).Adj {0} {0} := by
  intro A b γ
  have hsym : A.IsSymm :=
    Matrix.IsSymm.ext fun i j ↦ by rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  have hA : A.IsVolterraLyapunovStable := by
    refine Matrix.isVolterraLyapunovStable_of_isSymm_of_neg_posDef hsym ?_
    have hneg : -A = Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℝ)) := by
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      norm_num [A, Matrix.diagonal]
    rw [hneg]
    exact posDef_diagonal_real fun _ ↦ one_pos
  have heq0 : {0} ∈ admissibleCommunities A b ∧ equilibriumOfCommunity A b {0} = ![(1 : ℝ)] :=
    eq_equilibrium_of_det_ne_zero_aux
      (appendixC_vlStable_principalSubmatrix hA {0}).det_ne_zero
      (by rw [mem_nonnegCone_iff]; intro i; rw [Subsingleton.elim i 0]; norm_num)
      (by ext i; rw [Subsingleton.elim i 0, lvField_apply, Matrix.mulVec, dotProduct,
            Fin.sum_univ_one]; norm_num [A, b])
      (by ext i; rw [Subsingleton.elim i 0, mem_supportFinset_iff]; norm_num)
  have hhyp : AllAdmissibleEquilibriaHyperbolic A b := by
    rw [allAdmissibleEquilibriaHyperbolic_iff_invasionRate_ne_zero hA b]
    have hall : ∀ K : Finset (Fin 1), K = ∅ ∨ K = {0} := by decide
    intro J _ i hi
    rcases hall J with rfl | rfl
    · rw [Subsingleton.elim i 0, invasionRate_eq_sum, Finset.sum_empty]
      norm_num [b]
    · exact absurd (Subsingleton.elim i 0 ▸ Finset.mem_singleton_self (0 : Fin 1)) hi
  have hγ : IsLVCompleteTrajectory A b γ := by
    rw [isLVCompleteTrajectory_def]
    refine ⟨fun _ ↦ by
        rw [mem_nonnegCone_iff]; intro i; rw [Subsingleton.elim i 0]; dsimp [γ]; norm_num,
      fun t ↦ ?_⟩
    have hf0 : lvField A b (γ t) = 0 := by
      ext i
      rw [Subsingleton.elim i 0, lvField_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
      dsimp [γ]
      norm_num [A, b]
    rw [hf0]
    exact hasDerivAt_const t ![(1 : ℝ)]
  exact ⟨hA, hsym, isGradientSystem_lvSemiflow_of_isSymm hA hsym b,
    fun J ↦ (appendixC_vlStable_principalSubmatrix hA J).det_ne_zero,
    ⟨heq0.1, hhyp⟩, hγ,
    ⟨heq0.2.symm ▸ tendsto_const_nhds, heq0.2.symm ▸ tendsto_const_nhds⟩,
    Digraph.isLoopless_iff.mp (isLoopless_invasionDigraph A b) {0}⟩

/-! ### 5. Sign Sensitivity in the Nonhyperbolic Hyperplane Equations -/

private lemma double_sum_eq_sub_invasionRate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (I : Finset ι) (i : ι) :
    b i + ∑ k : I, ∑ j : I, A i j.1 * (principalSubmatrix A I)⁻¹ j k * b k.1 =
      2 * b i - invasionRate A b I i := by
  have h1 : ∑ j : I, A i j.1 * equilibriumOfCommunity A b I j.1 =
      -∑ j : I, ∑ k : I, A i j.1 * (principalSubmatrix A I)⁻¹ j k * b k.1 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [equilibriumOfCommunity_apply_of_mem A b j.2, mul_neg, neg_inj]
    change A i j.1 * ∑ k : I, (principalSubmatrix A I)⁻¹ j k * b k.1 = _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [invasionRate_eq_sum, ← Finset.sum_coe_sort I, h1, Finset.sum_comm]
  ring

/-- Two-species Volterra–Lyapunov stable counterexample `A = !![-2, 0; 1, -1]`, `b = ![2, -1]` on
`Fin 2`: `b ∈ nonhyperbolicSet A` (since `{0}` is admissible with `invasionRate A b {0} 1 = 0`),
yet for every `I ⊆ {0, 1}` and every `i ∉ I` the `+`-sign expression
`b i + ∑_{k ∈ I} ∑_{j ∈ I} A_{ij} (A(I)⁻¹)_{jk} b_k` is nonzero. -/
theorem nonhyperbolic_plus_sign_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![(-2 : ℝ), 0; 1, -1]
    let b : Fin 2 → ℝ := ![(2 : ℝ), -1]
    A.IsVolterraLyapunovStable ∧
    {0} ∈ admissibleCommunities A b ∧
    invasionRate A b {0} 1 = 0 ∧
    b ∈ nonhyperbolicSet A ∧
    ∀ (I : Finset (Fin 2)) (i : Fin 2), i ∉ I →
      b i + ∑ k : I, ∑ j : I, A i j.1 * (principalSubmatrix A I)⁻¹ j k * b k.1 ≠ 0 := by
  intro A b
  have hA : A.IsVolterraLyapunovStable := by
    rw [Matrix.isVolterraLyapunovStable_iff]
    refine ⟨fun _ ↦ 1, fun _ ↦ one_pos, ?_⟩
    rw [Matrix.diagonal_one, one_mul, mul_one]
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_neg, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
    · intro x hx
      have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra! h0
        exact hx (funext fun i ↦ by fin_cases i; exacts [h0.1, h0.2])
      have hquad : star x ⬝ᵥ (-(A + Aᵀ) *ᵥ x) =
          (2 * x 0 - (1 / 2 : ℝ) * x 1) ^ 2 + (7 / 4 : ℝ) * x 1 ^ 2 := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.neg_apply,
          Matrix.add_apply, Matrix.transpose_apply]
        norm_num [A]
        ring
      rw [hquad]
      rcases hne with h0 | h1
      · by_cases h1' : x 1 = 0
        · rw [h1']
          have hsq : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
          linarith
        · positivity
      · positivity
  have heq0 : {0} ∈ admissibleCommunities A b ∧ equilibriumOfCommunity A b {0} = ![(1 : ℝ), 0] :=
    eq_equilibrium_of_det_ne_zero_aux
      (appendixC_vlStable_principalSubmatrix hA {0}).det_ne_zero
      (by rw [mem_nonnegCone_iff]; intro i; fin_cases i <;> norm_num)
      (by ext i; rw [lvField_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          fin_cases i <;> norm_num [A, b])
      (by ext i; rw [mem_supportFinset_iff]; fin_cases i <;> norm_num)
  have hr01 : invasionRate A b {0} 1 = 0 := by
    rw [invasionRate_def, heq0.2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num [A, b]
  have hb_nonhyp : b ∈ nonhyperbolicSet A :=
    (mem_nonhyperbolicSet_iff_exists_invasionRate_eq_zero hA b).mpr
      ⟨{0}, 1, by decide, heq0.1, hr01⟩
  have hall : ∀ K : Finset (Fin 2), K = ∅ ∨ K = {0} ∨ K = {1} ∨ K = {0, 1} := by decide
  refine ⟨hA, heq0.1, hr01, hb_nonhyp, fun I i hi ↦ ?_⟩
  rw [double_sum_eq_sub_invasionRate]
  rcases hall I with rfl | rfl | rfl | rfl
  · rw [invasionRate_eq_sum, Finset.sum_empty]
    fin_cases i <;> norm_num [b]
  · obtain rfl : i = 1 := by revert i hi; decide
    rw [hr01]
    norm_num [b]
  · obtain rfl : i = 0 := by revert i hi; decide
    have hu1_0 : equilibriumOfCommunity A b {1} 0 = 0 :=
      equilibriumOfCommunity_eq_zero_of_notMem A b (by decide)
    have hr_1 : invasionRate A b {1} 0 = 2 := by
      rw [invasionRate_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hu1_0]
      norm_num [A, b]
    rw [hr_1]
    norm_num [b]
  · exact absurd (by revert i; decide : i ∈ ({0, 1} : Finset (Fin 2))) hi

/-! ### 6. Numerical Entry `(3, 1)` of `DF(u₂*)` in the Three-Species Example -/

/-- At `u₂ = equilibriumOfCommunity morseExampleA morseExampleB {0, 2}`, the `(2, 0)` (0-indexed)
entry of `lvJacobianMatrix morseExampleA morseExampleB u₂` equals
`morseExampleA 2 0 * u₂ 2 = 9114 / 39475`, differing by more than `98 / 1000` from
`132286 / 1000000` (which approximates `morseExampleA 2 0 * u₂ 0 = 5222 / 39475` to `< 10⁻⁶`). -/
theorem morseExample_jacobian_entry_discrepancy :
    let u₂ := equilibriumOfCommunity morseExampleA morseExampleB {0, 2}
    (lvJacobianMatrix morseExampleA morseExampleB u₂) 2 0 = 9114 / 39475 ∧
    (lvJacobianMatrix morseExampleA morseExampleB u₂) 2 0 = morseExampleA 2 0 * u₂ 2 ∧
    |(lvJacobianMatrix morseExampleA morseExampleB u₂) 2 0 - 132286 / 1000000| > 98 / 1000 ∧
    |morseExampleA 2 0 * u₂ 0 - 132286 / 1000000| < 1 / 1000000 := by
  intro u₂
  have hJ₂ := lvJacobianMatrices_morseExample_two_and_zero_two.2.2.1
  have hu₂ := admissibleCommunities_and_equilibria_morseExample.2.2.2.1
  have hentry : (lvJacobianMatrix morseExampleA morseExampleB u₂) 2 0 = 9114 / 39475 := by
    rw [hJ₂]
    norm_num
  refine ⟨hentry, ?_, by rw [hentry]; norm_num, ?_⟩
  · rw [hentry, morseExampleA_def]
    dsimp only [u₂]
    rw [hu₂]
    norm_num
  · rw [morseExampleA_def]
    dsimp only [u₂]
    rw [hu₂]
    norm_num

end Papers.arxiv_2209_09802

end
