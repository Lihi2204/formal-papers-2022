module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cassius Manuel, "An Upper Bound of the
   Information Flow From Children to Parent Node on Trees", arXiv:2204.10618 (v1),
   https://arxiv.org/abs/2204.10618. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10618.UnsolvabilityPatternwise
public import Papers.arxiv_2204_10618.UnsolvabilityExpectation

/-!
# Counterexample and Concrete Non-Vacuity Witnesses for Unsolvability

Formalizes the strict-inequality counterexample for Proposition 9.1 and concrete asymmetric
non-vacuity witnesses for Sections 6–9 of Cassius Manuel's *"An Upper Bound of the Information Flow
From Children to Parent Node on Trees"* (`arXiv:2204.10618v1`):

## Main declarations

* `not_expectedMemDist_node_strict_at_uninformative`: explicit counterexample on `Fin 2` (`deg = 2`,
  channels `(9/10) • Π + (1/10) • I`, and depth-1 stationary-projection child subtrees) showing
  that strict `<` in Proposition 9.1 fails without an informative child pattern (`0 < 0` is false
  under both `2 * ε / (1 + ε)` and `4 * ε / (1 + 2 * ε)`).
* `witnessDist`, `witnessChannel`: asymmetric binary stationary distribution `π = (1/3, 2/3)` and
  reversible noisy channel `P = (19/20) • Π + (1/20) • I` on `Fin 2`.
* `witnessChannel_satisfies_all_bounds`: joint non-vacuity witness instantiating the
  singular-value, reversible second-eigenvalue, expected-norm, and total-variation unsolvability
  criteria, inhabited depth-`g` unsolvable tree sequences built from `completeDaryTree`, and strict
  Proposition 9.1 root-children contraction at `deg = 2`, `ε = 1 / 4`.
* `nonStationaryPrior`, `witnessChannel_satisfies_section6_and_prior_bounds`: explicit
  non-stationary strictly positive binary prior `μ = (1/4, 3/4)` and joint witness instantiating
  strict Section 6 root-by-children contraction (`weightedL2Norm_rootByChildren_lt` and
  `dependenceFactor_mul_weightedL2Norm_rootByChildren_lt`) at `d = 2`, `ε = 1 / 4` as well as
  unsolvability in expectation (`IsUnsolvableInExpectation 3`) under `nonStationaryPrior ≠ π`
  (witnessing Proposition 7.5).
-/

public section

namespace Papers.arxiv_2204_10618

open scoped BigOperators Matrix Topology
open Filter Finset ProbabilityTheory

/-! ### 1. Strict-Inequality Counterexample for Proposition 9.1 -/

/-- Counterexample on `Fin 2` (`deg = 2`, primitive reversible channels `(9/10) • Π + (1/10) • I`,
and depth-1 stationary projection child subtrees whose leaf patterns are all uninformative) showing
that strict `<` in the expected-norm root-children inequality fails without an informative child
pattern, as both sides equal `0`. -/
theorem not_expectedMemDist_node_strict_at_uninformative :
    ∃ (π : Fin 2 → ℝ) (ch : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (child : Fin 2 → ChannelTree (Fin 2)) (C : Fin 2 → ℝ),
      let ε : ℝ := 1 / 4
      IsProbDist π ∧ (∀ i, 0 < π i) ∧
        (∀ c, IsStochasticMatrix (ch c) ∧ (ch c).IsIrreducible ∧ (ch c).IsAperiodic ∧
          IsReversibleMeasure (ch c) π ∧ IsStationaryMeasure (ch c) π) ∧
        (∀ c, (child c).AllStochastic ∧
          (child c).AllChannels (fun M ↦ M.IsIrreducible ∧ M.IsAperiodic ∧
            IsReversibleMeasure M π ∧ IsStationaryMeasure M π)) ∧
        (∀ c, 0 < C c) ∧
        (∀ c (v : Fin 2 → ℝ), IsNormalizedLikelihood π v →
          weightedL2Norm π (ch c *ᵥ v - 1) ≤ C c * weightedL2Norm π (v - 1)) ∧
        (∑ c : Fin 2, C c ≤
          (univ.inf' univ_nonempty π / √(1 - univ.inf' univ_nonempty π)) *
            (2 * ε / (1 + ε))) ∧
        (∑ c : Fin 2, C c ≤
          (univ.inf' univ_nonempty π / √(1 - univ.inf' univ_nonempty π)) *
            (4 * ε / (1 + 2 * ε))) ∧
        ¬ (expectedMemDist π π (weightedL2Norm π) (.node 2 ch child) <
          (1 + ε) * ∑ c : Fin 2,
            C c * expectedMemDist π π (weightedL2Norm π) (child c)) := by
  let π : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let Q : Matrix (Fin 2) (Fin 2) ℝ :=
    (9 / 10 : ℝ) • stationaryProj π + (1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hπ_pos : ∀ i : Fin 2, 0 < π i := fun _ ↦ by norm_num [π]
  have hπ : IsProbDist π := ⟨fun i ↦ (hπ_pos i).le, by rw [Fin.sum_univ_two]; norm_num [π]⟩
  have hQ_pos : ∀ i j : Fin 2, 0 < Q i j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [Q, π, stationaryProj_apply] <;> norm_num
  have hQ_st : IsStochasticMatrix Q :=
    ⟨fun i j ↦ (hQ_pos i j).le, fun i ↦ by
      fin_cases i <;> rw [Fin.sum_univ_two] <;> simp [Q, π, stationaryProj_apply] <;> norm_num⟩
  have hQ_prim : Q.IsPrimitive :=
    ⟨fun i j ↦ (hQ_pos i j).le, 1, Nat.one_pos, fun i j ↦ by simpa using hQ_pos i j⟩
  obtain ⟨hQ_irr, hQ_ap⟩ := (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic Q).mp hQ_prim
  have hQ_rev : IsReversibleMeasure Q π := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [Q, π, stationaryProj_apply]
  have hQ_stat : IsStationaryMeasure Q π := hQ_rev.isStationaryMeasure hQ_st
  have hQ_con : ∀ v : Fin 2 → ℝ, IsNormalizedLikelihood π v →
      weightedL2Norm π (Q *ᵥ v - 1) ≤ (1 / 10 : ℝ) * weightedL2Norm π (v - 1) := by
    intro v hv
    have hv_sum : v 0 * (1 / 2 : ℝ) + v 1 * (1 / 2 : ℝ) = 1 := by
      simpa [dotProduct, Fin.sum_univ_two, π] using hv.2
    have hmul : Q *ᵥ v - 1 = (1 / 10 : ℝ) • (v - 1) := by
      ext i; fin_cases i <;>
      · simp only [Q, π, stationaryProj_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply, Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue]
        norm_num; linarith
    rw [hmul, weightedL2Norm_smul, abs_of_pos (by norm_num)]
  have hStatProj_pos : ∀ i j : Fin 2, 0 < stationaryProj π i j := by
    intro i j; simp [stationaryProj_apply, π]
  have hStatProj_st : IsStochasticMatrix (stationaryProj π) :=
    ⟨fun i j ↦ (hStatProj_pos i j).le,
     fun i ↦ by rw [Fin.sum_univ_two]; simp only [stationaryProj_apply, π]; norm_num⟩
  have hStatProj_prim : (stationaryProj π).IsPrimitive :=
    ⟨fun i j ↦ (hStatProj_pos i j).le, 1, Nat.one_pos, fun i j ↦ by simpa using hStatProj_pos i j⟩
  obtain ⟨hSP_irr, hSP_ap⟩ :=
    (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic (stationaryProj π)).mp hStatProj_prim
  have hSP_rev : IsReversibleMeasure (stationaryProj π) π := fun i j ↦ by
    simp [stationaryProj_apply, π]
  have hSP_stat : IsStationaryMeasure (stationaryProj π) π :=
    hSP_rev.isStationaryMeasure hStatProj_st
  let ch0 : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ stationaryProj π
  let child0 : Fin 1 → ChannelTree (Fin 2) := fun _ ↦ .leaf
  let T₀ : ChannelTree (Fin 2) := .node 1 ch0 child0
  have hT₀_st : T₀.AllStochastic := ⟨fun _ ↦ hStatProj_st, fun _ ↦ trivial⟩
  have hT₀_ch :
      T₀.AllChannels (fun M ↦ M.IsIrreducible ∧ M.IsAperiodic ∧
        IsReversibleMeasure M π ∧ IsStationaryMeasure M π) :=
    ⟨fun _ ↦ ⟨hSP_irr, hSP_ap, hSP_rev, hSP_stat⟩, fun _ ↦ trivial⟩
  have hT₀_norm : ∀ p : Pattern (Fin 2) T₀,
      0 < likelihood T₀ p ⬝ᵥ π → normLikelihood π (likelihood T₀ p) = 1 := by
    intro p _
    let e := patternNodeEquiv 1 ch0 child0
    have hp_eq : p = .node (e p) := (e.left_inv p).symm.trans (patternNodeEquiv_symm_apply _ _ _ _)
    obtain ⟨s, hs⟩ : ∃ s : Fin 2, e p 0 = .leaf s :=
      ⟨patternLeafEquiv (Fin 2) (e p 0),
        ((patternLeafEquiv (Fin 2)).left_inv (e p 0)).symm.trans (patternLeafEquiv_symm_apply _)⟩
    have hlik : likelihood T₀ p = fun _ ↦ π s := by
      rw [hp_eq]; ext i
      simp only [T₀, likelihood_node, Matrix.mulVec, dotProduct, Fin.prod_univ_one,
        Fin.sum_univ_two, hs]
      have hleaf0 : likelihood (child0 0) (.leaf s) = fun j ↦ if j = s then (1 : ℝ) else 0 :=
        funext fun j ↦ likelihood_leaf s j
      simp only [hleaf0, ch0, stationaryProj_apply]; fin_cases s <;> norm_num [π]
    ext i; rw [normLikelihood_apply, hlik]
    have hdot : (fun _ : Fin 2 ↦ π s) ⬝ᵥ π = π s := by simp [dotProduct, π]
    rw [hdot, inv_mul_cancel₀ (hπ_pos s).ne', Pi.one_apply]
  have hT₀_E : expectedMemDist π π (weightedL2Norm π) T₀ = 0 := by
    rw [expectedMemDist_def]
    refine sum_eq_zero fun p _ ↦ ?_
    split_ifs with hp
    · rw [hT₀_norm p hp, sub_self, weightedL2Norm_zero, mul_zero]
    · rfl
  let ch : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Q
  let child : Fin 2 → ChannelTree (Fin 2) := fun _ ↦ T₀
  let C : Fin 2 → ℝ := fun _ ↦ 1 / 10
  have hinf : univ.inf' univ_nonempty π = 1 / 2 :=
    le_antisymm ((inf'_le π (mem_univ (0 : Fin 2))).trans_eq rfl)
      (le_inf' univ_nonempty π fun _ _ ↦ le_rfl)
  have hsqrt2 : √(1 / 2 : ℝ) ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hratio : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) / √(1 / 2 : ℝ) :=
    le_div_self (by norm_num) (Real.sqrt_pos.mpr (by norm_num)) hsqrt2
  have hnode_st : (ChannelTree.node 2 ch child).AllStochastic := ⟨fun _ ↦ hQ_st, fun _ ↦ hT₀_st⟩
  refine ⟨π, ch, child, C, hπ, hπ_pos,
    fun _ ↦ ⟨hQ_st, hQ_irr, hQ_ap, hQ_rev, hQ_stat⟩,
    fun _ ↦ ⟨hT₀_st, hT₀_ch⟩, fun _ ↦ by norm_num [C], fun _ ↦ hQ_con, ?_, ?_, ?_⟩
  · rw [hinf, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]; simp only [C, Fin.sum_univ_two]
    have h1 : (2 : ℝ) * (1 / 4) / (1 + 1 / 4) = 2 / 5 := by norm_num
    rw [h1]; nlinarith
  · rw [hinf, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]; simp only [C, Fin.sum_univ_two]
    have h1 : (4 : ℝ) * (1 / 4) / (1 + 2 * (1 / 4)) = 2 / 3 := by norm_num
    rw [h1]; nlinarith
  · simp only [child, hT₀_E, mul_zero, sum_const_zero, not_lt]
    exact expectedMemDist_nonneg (N := weightedL2Seminorm hπ.nonneg) hπ.nonneg hnode_st

/-! ### 2. Concrete Asymmetric Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Asymmetric binary stationary distribution `π = (1/3, 2/3)` on `Fin 2`. -/
@[expose] noncomputable def witnessDist : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then (1 / 3 : ℝ) else (2 / 3 : ℝ)

lemma witnessDist_def :
    witnessDist = fun i : Fin 2 ↦ if i = 0 then (1 / 3 : ℝ) else (2 / 3 : ℝ) := rfl

@[simp, grind =] lemma witnessDist_zero : witnessDist 0 = 1 / 3 := rfl
@[simp, grind =] lemma witnessDist_one : witnessDist 1 = 2 / 3 := rfl

/-- Asymmetric reversible noisy channel `P = (19 / 20) • Π + (1 / 20) • I` on `Fin 2`. -/
@[expose] noncomputable def witnessChannel : Matrix (Fin 2) (Fin 2) ℝ :=
  (19 / 20 : ℝ) • stationaryProj witnessDist + (1 / 20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

lemma witnessChannel_def :
    witnessChannel = (19 / 20 : ℝ) • stationaryProj witnessDist +
      (1 / 20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

lemma isProbDist_witnessDist : IsProbDist witnessDist :=
  ⟨fun i ↦ by fin_cases i <;> norm_num, by rw [Fin.sum_univ_two]; norm_num⟩

lemma witnessDist_pos (i : Fin 2) : 0 < witnessDist i := by fin_cases i <;> norm_num

lemma witnessDist_inf' : univ.inf' univ_nonempty witnessDist = 1 / 3 :=
  le_antisymm ((inf'_le witnessDist (mem_univ (0 : Fin 2))).trans_eq witnessDist_zero)
    (le_inf' univ_nonempty witnessDist fun i _ ↦ by fin_cases i <;> norm_num)

lemma witnessDist_sup' : univ.sup' univ_nonempty witnessDist = 2 / 3 :=
  le_antisymm (sup'_le univ_nonempty witnessDist fun i _ ↦ by fin_cases i <;> norm_num)
    (witnessDist_one.symm.trans_le (le_sup' witnessDist (mem_univ (1 : Fin 2))))

lemma witnessChannel_pos (i j : Fin 2) : 0 < witnessChannel i j := by
  fin_cases i <;> fin_cases j <;> simp [witnessChannel_def, stationaryProj_apply] <;> norm_num

lemma isStochasticMatrix_witnessChannel : IsStochasticMatrix witnessChannel :=
  ⟨fun i j ↦ (witnessChannel_pos i j).le, fun i ↦ by
    fin_cases i <;> rw [Fin.sum_univ_two] <;>
      simp [witnessChannel_def, stationaryProj_apply] <;> norm_num⟩

lemma isPrimitive_witnessChannel : witnessChannel.IsPrimitive :=
  ⟨fun i j ↦ (witnessChannel_pos i j).le, 1, Nat.one_pos, fun i j ↦ by
    simpa using witnessChannel_pos i j⟩

lemma isIrreducible_witnessChannel : witnessChannel.IsIrreducible :=
  isPrimitive_witnessChannel.isIrreducible

lemma isAperiodic_witnessChannel : witnessChannel.IsAperiodic :=
  ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic witnessChannel).mp
    isPrimitive_witnessChannel).2

lemma isReversibleMeasure_witnessChannel : IsReversibleMeasure witnessChannel witnessDist :=
  fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [witnessChannel_def, stationaryProj_apply] <;> norm_num

lemma witnessChannel_sub_stationaryProj :
    witnessChannel - stationaryProj witnessDist =
      (1 / 20 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) - stationaryProj witnessDist) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [witnessChannel_def,
    stationaryProj_apply] <;> norm_num

lemma witnessChannel_secondEigenvalueAbs_le :
    witnessChannel.secondEigenvalueAbs ≤ 1 / 20 := by
  have hchar : witnessChannel.charpoly =
      (Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X - Polynomial.C (1 / 20 : ℝ)) := by
    rw [Matrix.charpoly_fin_two]
    have htr : witnessChannel.trace = 21 / 20 := by
      rw [Matrix.trace_fin_two]; simp [witnessChannel_def, stationaryProj_apply]; norm_num
    have hdet : witnessChannel.det = 1 / 20 := by
      rw [Matrix.det_fin_two]; simp [witnessChannel_def, stationaryProj_apply]; norm_num
    rw [htr, hdet, mul_sub, sub_mul, sub_mul, ← map_mul, ← sq]
    have h1 : Polynomial.C (21 / 20 : ℝ) = Polynomial.C (1 : ℝ) + Polynomial.C (1 / 20 : ℝ) := by
      rw [← map_add]; norm_num
    have h2 : (1 : ℝ) * (1 / 20 : ℝ) = 1 / 20 := one_mul _
    rw [h1, h2]; ring
  rw [Matrix.secondEigenvalueAbs_le_iff (by norm_num)]
  intro μ hcond
  have hcharC : (witnessChannel.map Complex.ofReal).charpoly =
      (Polynomial.X - Polynomial.C (1 : ℂ)) * (Polynomial.X - Polynomial.C ((1 / 20 : ℝ) : ℂ)) := by
    rw [show (witnessChannel.map Complex.ofReal).charpoly =
        witnessChannel.charpoly.map Complex.ofRealHom from
      Matrix.charpoly_map witnessChannel Complex.ofRealHom, hchar]
    simp [Polynomial.map_mul, Polynomial.map_sub]
  rcases hcond with ⟨hne, hr⟩ | ⟨rfl, hm⟩
  · rw [hcharC, Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hr
    rw [hr.resolve_left hne, Complex.norm_real, Real.norm_eq_abs]; norm_num
  · exfalso
    have hrm : (witnessChannel.map Complex.ofReal).charpoly.rootMultiplicity (1 : ℂ) = 1 := by
      rw [hcharC, Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)), Polynomial.rootMultiplicity_X_sub_C,
        Polynomial.rootMultiplicity_X_sub_C]
      have hne1 : (1 : ℂ) ≠ ((1 / 20 : ℝ) : ℂ) := by norm_num
      simp only [↓reduceIte, hne1]
    omega

lemma witnessChannel_singularValue_sub_stationaryProj_le :
    (witnessChannel - stationaryProj witnessDist).singularValue 0 ≤ 11 / 200 := by
  rw [Matrix.singularValue_zero_eq_spectralNorm, witnessChannel_sub_stationaryProj,
    Matrix.spectralNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 20)]
  have hnorm_le : Matrix.spectralNorm ((1 : Matrix (Fin 2) (Fin 2) ℝ) -
      stationaryProj witnessDist) ≤ 11 / 10 := by
    refine (Matrix.spectralNorm_le_iff (by norm_num)).mpr fun x ↦ ?_
    refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (norm_nonneg x))
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    have h0 : (((1 : Matrix (Fin 2) (Fin 2) ℝ) - stationaryProj witnessDist).toEuclideanLin x).ofLp
        0 = (2 / 3 : ℝ) * x.ofLp 0 - (2 / 3 : ℝ) * x.ofLp 1 := by
      change (((1 : Matrix (Fin 2) (Fin 2) ℝ) - stationaryProj witnessDist) *ᵥ x.ofLp) 0 = _
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        stationaryProj_apply, witnessDist_zero, witnessDist_one, Fin.isValue, ↓reduceIte,
        zero_ne_one]; ring
    have h1 : (((1 : Matrix (Fin 2) (Fin 2) ℝ) - stationaryProj witnessDist).toEuclideanLin x).ofLp
        1 = -(1 / 3 : ℝ) * x.ofLp 0 + (1 / 3 : ℝ) * x.ofLp 1 := by
      change (((1 : Matrix (Fin 2) (Fin 2) ℝ) - stationaryProj witnessDist) *ᵥ x.ofLp) 1 = _
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        stationaryProj_apply, witnessDist_zero, witnessDist_one, Fin.isValue, ↓reduceIte,
        one_ne_zero]; ring
    simp only [Real.norm_eq_abs, sq_abs, h0, h1]
    nlinarith [sq_nonneg (x.ofLp 0 + x.ofLp 1), sq_nonneg (x.ofLp 0 - x.ofLp 1)]
  linarith

/-- Concrete non-vacuity witness on the asymmetric binary channel `witnessChannel` with
`witnessDist = (1/3, 2/3)`: simultaneously instantiates the general, singular-value, and reversible
patternwise unsolvability criteria at `d = 2`, the expectation and TV unsolvability criteria at
`d = 3`, concrete inhabited depth-`g` unsolvable tree sequences built from `completeDaryTree`, and
strict expected-norm root-children contraction at `deg = 2`, `ε = 1 / 4`. -/
theorem witnessChannel_satisfies_all_bounds :
    IsStochasticMatrix witnessChannel ∧
      witnessChannel.IsIrreducible ∧
      witnessChannel.IsAperiodic ∧
      IsReversibleMeasure witnessChannel witnessDist ∧
      IsUnsolvable 2 witnessChannel witnessDist ∧
      IsUnsolvableInExpectation 3 witnessChannel witnessDist witnessDist ∧
      IsTVUnsolvable 3 witnessChannel witnessDist ∧
      (∃ T₂ : (g : ℕ) →
          {t : ChannelTree (Fin 2) //
            t.IsDaryDepth 2 g ∧ t.AllStochastic ∧ t.AllStationary witnessDist},
        (∀ g, (T₂ g).1.AllEqual witnessChannel) ∧
          IsUnsolvableSeq 2 witnessDist T₂) ∧
      (∃ T₃ : (g : ℕ) →
          {t : ChannelTree (Fin 2) //
            t.IsDaryDepth 3 g ∧ t.AllStochastic ∧ t.AllStationary witnessDist},
        (∀ g, (T₃ g).1.AllEqual witnessChannel) ∧
          IsUnsolvableInExpectationSeq 3 witnessDist witnessDist T₃ ∧
          IsTVUnsolvableSeq 3 witnessDist T₃) ∧
      expectedMemDist witnessDist witnessDist (weightedL2Norm witnessDist)
        (.node 2 (fun _ ↦ witnessChannel) (fun _ ↦ .leaf)) <
        (1 + (1 / 4 : ℝ)) *
          ∑ _c : Fin 2,
            (1 / 20 : ℝ) *
              expectedMemDist witnessDist witnessDist (weightedL2Norm witnessDist) .leaf := by
  have hP := isStochasticMatrix_witnessChannel; have hIrr := isIrreducible_witnessChannel
  have hAp := isAperiodic_witnessChannel; have hrev := isReversibleMeasure_witnessChannel
  have hπ := isProbDist_witnessDist; have hstat := hrev.isStationaryMeasure hP
  have hinf := witnessDist_inf'; have hsup := witnessDist_sup'
  have hpi_ratio : (1 / 3 : ℝ) <
      univ.inf' univ_nonempty witnessDist / √(1 - univ.inf' univ_nonempty witnessDist) := by
    rw [hinf, lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hlt : √(1 - (1 / 3 : ℝ)) < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  have hmin_eq : min (1 / 3 : ℝ)
      (univ.inf' univ_nonempty witnessDist / √(1 - univ.inf' univ_nonempty witnessDist)) = 1 / 3 :=
    min_eq_left hpi_ratio.le
  have hcor82 : (witnessChannel - stationaryProj witnessDist).singularValue 0 * (2 : ℕ) <
      (√(univ.inf' univ_nonempty witnessDist) / √(univ.sup' univ_nonempty witnessDist)) *
        min (1 / 3 : ℝ) (univ.inf' univ_nonempty witnessDist /
          √(1 - univ.inf' univ_nonempty witnessDist)) := by
    rw [hmin_eq, hinf, hsup]
    have hsv := witnessChannel_singularValue_sub_stationaryProj_le
    have hratio_gt : (1 / 2 : ℝ) < √(1 / 3 : ℝ) / √(2 / 3 : ℝ) := by
      rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) (by
        rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num)
    have hlhs : (witnessChannel - stationaryProj witnessDist).singularValue 0 * ((2 : ℕ) : ℝ) ≤
        11 / 100 := by push_cast; linarith
    have hrhs : (1 / 6 : ℝ) < (√(1 / 3 : ℝ) / √(2 / 3 : ℝ)) * (1 / 3 : ℝ) := by linarith
    linarith
  have hcor83 : witnessChannel.secondEigenvalueAbs * (2 : ℕ) <
      min (1 / 3 : ℝ) (univ.inf' univ_nonempty witnessDist /
        √(1 - univ.inf' univ_nonempty witnessDist)) := by
    rw [hmin_eq]; have hθ := witnessChannel_secondEigenvalueAbs_le; push_cast; linarith
  have hprop92 : witnessChannel.secondEigenvalueAbs * (3 : ℕ) <
      min (1 / 3 : ℝ) ((8 / 5 : ℝ) * (univ.inf' univ_nonempty witnessDist /
        √(1 - univ.inf' univ_nonempty witnessDist))) := by
    rw [min_eq_left (by linarith)]; have hθ :=
      witnessChannel_secondEigenvalueAbs_le; push_cast; linarith
  have hC_sec : ∀ (_c : Fin 2) (v : Fin 2 → ℝ), IsNormalizedLikelihood witnessDist v →
      weightedL2Norm witnessDist (witnessChannel *ᵥ v - 1) ≤
        witnessChannel.secondEigenvalueAbs * weightedL2Norm witnessDist (v - 1) := fun _ _ hv ↦
    weightedL2Norm_mulVec_sub_one_le_secondEigenvalueAbs hP hrev hπ witnessDist_pos hv.2
  have hUnsol₂ :=
    isUnsolvable_of_singularValue_sub_stationaryProj (by decide : 1 ≤ 2) hP hIrr hπ hstat hcor82
  have hUnsol₂_rev :=
    isUnsolvable_of_secondEigenvalueAbs (by decide : 1 ≤ 2) hP hIrr hrev hπ hcor83
  have hUnsolExp₃ := isUnsolvableInExpectation_of_contraction (by decide : 1 ≤ 3) hP hIrr hπ
    witnessDist_pos hπ hstat (Matrix.secondEigenvalueAbs_nonneg _) (hC_sec 0) hprop92
  have hTV₃ := isTVUnsolvable_of_contraction (by decide : 1 ≤ 3) hP hIrr hπ hstat
    (Matrix.secondEigenvalueAbs_nonneg _) (hC_sec 0) hprop92
  let mkSeq (d : ℕ) (hd : 1 ≤ d) : (g : ℕ) →
      {t : ChannelTree (Fin 2) //
        t.IsDaryDepth d g ∧ t.AllStochastic ∧ t.AllStationary witnessDist} :=
    fun g ↦ ⟨completeDaryTree d witnessChannel g, isDaryDepth_completeDaryTree hd witnessChannel g,
      allStochastic_completeDaryTree d hP g, allStationary_completeDaryTree d hstat g⟩
  have hC_le : ∀ (_c : Fin 2) (v : Fin 2 → ℝ), IsNormalizedLikelihood witnessDist v →
      weightedL2Norm witnessDist (witnessChannel *ᵥ v - 1) ≤
        (1 / 20 : ℝ) * weightedL2Norm witnessDist (v - 1) := fun c v hv ↦
    (hC_sec c v hv).trans
      (mul_le_mul_of_nonneg_right witnessChannel_secondEigenvalueAbs_le (weightedL2Norm_nonneg _ _))
  have hsumC_lt : ∑ _c : Fin 2, (1 / 20 : ℝ) ≤
      (univ.inf' univ_nonempty witnessDist / √(1 - univ.inf' univ_nonempty witnessDist)) *
        (4 * (1 / 4 : ℝ) / (1 + 2 * (1 / 4 : ℝ))) := by
    rw [Fin.sum_univ_two, show (4 * (1 / 4 : ℝ) / (1 + 2 * (1 / 4 : ℝ))) = 2 / 3 by norm_num]
    nlinarith
  have hinf_leaf : ∃ (c : Fin 2) (pat_c : Pattern (Fin 2) (.leaf : ChannelTree (Fin 2))),
      0 < likelihood (.leaf : ChannelTree (Fin 2)) pat_c ⬝ᵥ witnessDist ∧
        normLikelihood witnessDist (likelihood (.leaf : ChannelTree (Fin 2)) pat_c) ≠ 1 :=
    ⟨0, .leaf 0, by simp [dotProduct, likelihood_leaf], fun h1 ↦ by
      have h0 := congrFun h1 0; simp [normLikelihood_apply, dotProduct, likelihood_leaf] at h0⟩
  refine ⟨hP, hIrr, hAp, hrev, hUnsol₂, hUnsolExp₃, hTV₃,
    ⟨mkSeq 2 (by decide), fun g ↦ allEqual_completeDaryTree 2 witnessChannel g,
      hUnsol₂_rev (mkSeq 2 (by decide)) (fun g ↦ allEqual_completeDaryTree 2 witnessChannel g)⟩,
    ⟨mkSeq 3 (by decide), fun g ↦ allEqual_completeDaryTree 3 witnessChannel g,
      hUnsolExp₃ (mkSeq 3 (by decide)) (fun g ↦ allEqual_completeDaryTree 3 witnessChannel g),
      hTV₃ (mkSeq 3 (by decide)) (fun g ↦ allEqual_completeDaryTree 3 witnessChannel g)⟩,
    expectedMemDist_node_lt hπ witnessDist_pos (fun _ ↦ hP)
      (child := fun _ : Fin 2 ↦ (.leaf : ChannelTree (Fin 2)))
      (fun _ ↦ trivial) (fun _ ↦ by norm_num) hC_le (by norm_num : (0 : ℝ) < 1 / 4)
      hsumC_lt hinf_leaf⟩

/-- Explicit non-stationary strictly positive binary prior `μ = (1/4, 3/4)` on `Fin 2`. -/
@[expose] noncomputable def nonStationaryPrior : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then (1 / 4 : ℝ) else (3 / 4 : ℝ)

lemma nonStationaryPrior_def :
    nonStationaryPrior = fun i : Fin 2 ↦ if i = 0 then (1 / 4 : ℝ) else (3 / 4 : ℝ) := rfl

@[simp, grind =] lemma nonStationaryPrior_zero : nonStationaryPrior 0 = 1 / 4 := rfl
@[simp, grind =] lemma nonStationaryPrior_one : nonStationaryPrior 1 = 3 / 4 := rfl

/-- Joint non-vacuity witness on `witnessChannel` and `witnessDist` establishing strict
root-by-children contraction (`weightedL2Norm_rootByChildren_lt` and
`dependenceFactor_mul_weightedL2Norm_rootByChildren_lt`) at `d = 2`, `C = fun _ ↦ 1 / 20`,
`ε = 1 / 4`, `α = fun _ ↦ likelihood .leaf (.leaf 0)`, together with unsolvability in
expectation at `d = 3` under the explicit non-stationary strictly positive prior
`nonStationaryPrior = (1/4, 3/4) ≠ witnessDist` (witnessing prior-invariance equivalence). -/
theorem witnessChannel_satisfies_section6_and_prior_bounds :
    weightedL2Norm witnessDist
        (normLikelihood witnessDist
          (fun i ↦ ∏ _c : Fin 2, (witnessChannel *ᵥ likelihood .leaf (.leaf 0)) i) - 1) <
      ((1 + (1 / 4 : ℝ)) / (1 - 2 * (1 / 4 : ℝ) ^ 2 / (1 + (1 / 4 : ℝ)))) *
        ∑ _c : Fin 2, (1 / 20 : ℝ) *
          weightedL2Norm witnessDist
            (normLikelihood witnessDist (likelihood .leaf (.leaf 0)) - 1) ∧
    dependenceFactor witnessDist (fun _ : Fin 2 ↦ witnessChannel)
        (fun _ : Fin 2 ↦ likelihood .leaf (.leaf 0)) *
      weightedL2Norm witnessDist
        (normLikelihood witnessDist
          (fun i ↦ ∏ _c : Fin 2, (witnessChannel *ᵥ likelihood .leaf (.leaf 0)) i) - 1) <
      (1 + (1 / 4 : ℝ)) *
        ∑ _c : Fin 2, (1 / 20 : ℝ) *
          weightedL2Norm witnessDist
            (normLikelihood witnessDist (likelihood .leaf (.leaf 0)) - 1) ∧
    IsProbDist nonStationaryPrior ∧
    (∀ i : Fin 2, 0 < nonStationaryPrior i) ∧
    nonStationaryPrior ≠ witnessDist ∧
    ¬ IsStationaryMeasure witnessChannel nonStationaryPrior ∧
    IsUnsolvableInExpectation 3 witnessChannel nonStationaryPrior witnessDist := by
  have hP := isStochasticMatrix_witnessChannel
  have hπ := isProbDist_witnessDist
  have hstat := isReversibleMeasure_witnessChannel.isStationaryMeasure hP
  have hpi_ratio : (1 / 3 : ℝ) <
      univ.inf' univ_nonempty witnessDist / √(1 - univ.inf' univ_nonempty witnessDist) := by
    rw [witnessDist_inf', lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hlt : √(1 - (1 / 3 : ℝ)) < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  have hC_sum : ∑ _c : Fin 2, (1 / 20 : ℝ) ≤
      (univ.inf' univ_nonempty witnessDist /
        Real.sqrt (1 - univ.inf' univ_nonempty witnessDist)) *
        (2 * (1 / 4 : ℝ) / (1 + (1 / 4 : ℝ))) := by
    rw [Fin.sum_univ_two, show (2 * (1 / 4 : ℝ) / (1 + (1 / 4 : ℝ))) = 2 / 5 by norm_num]
    nlinarith
  have hC_contract : ∀ (_c : Fin 2) (v : Fin 2 → ℝ), IsNormalizedLikelihood witnessDist v →
      weightedL2Norm witnessDist (witnessChannel *ᵥ v - 1) ≤
        (1 / 20 : ℝ) * weightedL2Norm witnessDist (v - 1) := fun _ v hv ↦
    (weightedL2Norm_mulVec_sub_one_le_secondEigenvalueAbs hP isReversibleMeasure_witnessChannel
      hπ witnessDist_pos hv.2).trans
      (mul_le_mul_of_nonneg_right witnessChannel_secondEigenvalueAbs_le
        (weightedL2Norm_nonneg _ _))
  have hα_nn : ∀ (_c : Fin 2) (i : Fin 2),
      0 ≤ (fun _ : Fin 2 ↦ likelihood (.leaf : ChannelTree (Fin 2)) (.leaf 0)) _c i :=
    fun _ i ↦ likelihood_nonneg (by simp) (.leaf 0) i
  have hα_pos : ∀ c : Fin 2,
      0 < (fun _ : Fin 2 ↦ likelihood (.leaf : ChannelTree (Fin 2)) (.leaf 0)) c ⬝ᵥ
        witnessDist := fun _ ↦ by
    simp [dotProduct, likelihood_leaf]
  have hne : ∃ c : Fin 2,
      normLikelihood witnessDist
        ((fun _ : Fin 2 ↦ likelihood (.leaf : ChannelTree (Fin 2)) (.leaf 0)) c) ≠ 1 :=
    ⟨0, fun h1 ↦ by
      have h0 := congrFun h1 0
      simp [normLikelihood_apply, dotProduct, likelihood_leaf] at h0⟩
  have hμ_pos : ∀ i : Fin 2, 0 < nonStationaryPrior i := fun i ↦ by fin_cases i <;> norm_num
  have hμ_prob : IsProbDist nonStationaryPrior :=
    ⟨fun i ↦ (hμ_pos i).le, by rw [Fin.sum_univ_two]; norm_num⟩
  have hμ_ne : nonStationaryPrior ≠ witnessDist := fun h ↦ by
    have h0 := congrFun h 0
    norm_num at h0
  have hμ_nonstat : ¬ IsStationaryMeasure witnessChannel nonStationaryPrior := fun h ↦ by
    have h0 := congrFun h 0
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, witnessChannel_def, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, stationaryProj_apply, witnessDist_zero,
      nonStationaryPrior_zero, nonStationaryPrior_one, smul_eq_mul, Fin.isValue, ↓reduceIte,
      one_ne_zero] at h0
    norm_num at h0
  rcases witnessChannel_satisfies_all_bounds with ⟨_, _, _, _, _, hUnsolExp₃, _⟩
  refine ⟨?_, ?_, hμ_prob, hμ_pos, hμ_ne, hμ_nonstat, ?_⟩
  · exact weightedL2Norm_rootByChildren_lt hπ witnessDist_pos
      (fun _ ↦ hP) (fun _ ↦ hstat) hα_nn hα_pos (fun _ ↦ by norm_num)
      hC_contract (by norm_num) (by norm_num) hC_sum hne
  · exact dependenceFactor_mul_weightedL2Norm_rootByChildren_lt hπ witnessDist_pos
      (fun _ ↦ hP) hα_nn hα_pos (fun _ ↦ by norm_num)
      hC_contract (by norm_num) hC_sum hne
  · exact (isUnsolvableInExpectation_iff_stationary hμ_prob hμ_pos hπ witnessDist_pos).mpr
      hUnsolExp₃

end ConcreteWitnesses

end Papers.arxiv_2204_10618
