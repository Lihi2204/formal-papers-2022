module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramis Movassagh, Mario Szegedy, Guanyang
   Wang, "Repeated averages on graphs", arXiv:2205.04535, https://arxiv.org/abs/2205.04535, DOI:
   https://doi.org/10.1214/24-aap2050. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04535.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Order.Lattice.Nat

/-!
# Repeated Averages on Graphs: Spectral `L²`, `L¹`, and `L² → L¹` Bounds

Formalization of Sections 3.1, 3.2 (Theorem 3.3), 3.3, 6.2, 6.3, and 6.4 of
Movassagh–Szegedy–Wang (`arXiv:2205.04535`):

- `card_sub_one_mul_algebraicConnectivity_le_two_mul_card_edges`, `one_le_two_mul_gammaParam`,
  `one_le_gammaParam_of_three_le_card`: universal spectral parameter bounds `(n - 1) λ₂ ≤ 2 |E|`,
  `2 γ(G) ≥ 1` (`n ≥ 2`), and `γ(G) ≥ 1` (`n ≥ 3`).
- `singleStep_l2NormSq_expect` and `expect_l2NormSq_succ` (`Prop:L2_monot`, `eq:Prop_L2_key`).
- `l2_convergence_upper`, `l2_convergence_lower_witness`, `l2_convergence_lower` (`Thm:L2_convg`).
- `mixingTimeL2_bounds` (`Cor:L2mixing`, with the sharp integer ceiling `⌈·⌉₊` upper bound).
- `mixingTimeL1_bounds` (`thm: t_1`, with the sharp integer ceiling `⌈·⌉₊` upper bound).
- `mixingTimeL1_le_mixingTimeL21` (`prop: comparison t_1 and t_12`).
- `l21_convergence_upper`, `l21_convergence_lower_witness`, `l21_convergence_lower`
  (`prop: L21 convergence speed`).
- `mixingTimeL21_bounds`, `mixingTimeL21_bounds_of_three_le_card` (`cor: t_12`).
- `mixingTimeL21_bounds_delocalized`, `mixingTimeL21_bounds_delocalized_of_three_le_card`
  (`thm: t_12,delocalize`).
-/

namespace Papers.arxiv_2205_04535

open scoped BigOperators Matrix

public section

variable {V : Type*}

/-! ### Elementary norm, Jensen, and spectral parameter inequalities -/

/-- Orthogonal decomposition `‖v - v̄‖₂² + ‖v̄‖₂² = ‖v‖₂²`. -/
theorem l2NormSq_sub_vecMean_add_vecMean [Fintype V] [Nonempty V] (v : V → ℝ) :
    l2NormSq (v - vecMean v) + l2NormSq (vecMean v) = l2NormSq v := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [l2NormSq_def, Pi.sub_apply, vecMean_apply]
  set a : ℝ := (Fintype.card V : ℝ)⁻¹ * ∑ i : V, v i
  have hsum : ∑ i : V, v i = (Fintype.card V : ℝ) * a := by
    simp only [a]; field_simp [hn]
  have hexp : ∀ i : V, (v i - a) ^ 2 + a ^ 2 = v i ^ 2 - 2 * a * v i + 2 * a ^ 2 := fun i ↦ by
    ring
  rw [← Finset.sum_add_distrib]
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum]
  ring

theorem l2NormSq_sub_vecMean_le [Fintype V] [Nonempty V] (v : V → ℝ) :
    l2NormSq (v - vecMean v) ≤ l2NormSq v := by
  have h := l2NormSq_sub_vecMean_add_vecMean v
  have hnn : 0 ≤ l2NormSq (vecMean v) := l2NormSq_nonneg _
  linarith

theorem l2Norm_sub_vecMean_le [Fintype V] [Nonempty V] (v : V → ℝ) :
    l2Norm (v - vecMean v) ≤ l2Norm v := by
  rw [l2Norm_def, l2Norm_def]
  exact Real.sqrt_le_sqrt (l2NormSq_sub_vecMean_le v)

/-- `‖v‖₂ ≤ ‖v‖₁` on finite-dimensional `ℝ^V`. -/
theorem l2Norm_le_l1Norm [Fintype V] (v : V → ℝ) : l2Norm v ≤ l1Norm v := by
  rw [l2Norm_def]
  refine Real.sqrt_le_iff.mpr ⟨l1Norm_nonneg v, ?_⟩
  rw [l2NormSq_def, l1Norm_def]
  have hsq : ∑ i : V, v i ^ 2 = ∑ i : V, |v i| ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ (sq_abs (v i)).symm
  rw [hsq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (v i)

/-- Cauchy–Schwarz inequality `‖v‖₁ ≤ √n ‖v‖₂`. -/
theorem l1Norm_le_sqrt_card_mul_l2Norm [Fintype V] (v : V → ℝ) :
    l1Norm v ≤ Real.sqrt (Fintype.card V : ℝ) * l2Norm v := by
  have hcs : (∑ i : V, |v i|) ^ 2 ≤ (Fintype.card V : ℝ) * ∑ i : V, |v i| ^ 2 := by
    simpa [Finset.card_univ] using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun i : V ↦ |v i|)
  have hsq : ∑ i : V, |v i| ^ 2 = l2NormSq v := by
    rw [l2NormSq_def]; exact Finset.sum_congr rfl fun i _ ↦ sq_abs (v i)
  rw [hsq, ← l1Norm_def] at hcs
  have hrhs : (Real.sqrt (Fintype.card V : ℝ) * l2Norm v) ^ 2 =
      (Fintype.card V : ℝ) * l2NormSq v := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), l2Norm_sq]
  rw [← hrhs] at hcs
  exact le_of_sq_le_sq hcs (mul_nonneg (Real.sqrt_nonneg _) (l2Norm_nonneg v))

/-- Jensen inequality for `L¹` norm: `‖𝔼[v(t)]‖₁ ≤ 𝔼[‖v(t)‖₁]`. -/
theorem l1Norm_expect_le_expect_l1Norm [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (v₀ : V → ℝ) (t : ℕ) :
    l1Norm (fun i : V ↦ avgExpect G hE (fun ω ↦ avgWalk G v₀ t ω i)) ≤
      avgExpect G hE (fun ω ↦ l1Norm (avgWalk G v₀ t ω)) := by
  rw [l1Norm_def, avgExpect_state_eq_finset_avg]
  have hcoord : ∀ i : V,
      |avgExpect G hE (fun ω ↦ avgWalk G v₀ t ω i)| ≤
        ((G.edgeFinset.card : ℝ)⁻¹ ^ t) * ∑ σ : Fin t → G.edgeFinset, |avgWalkFin G v₀ σ i| := by
    intro i
    rw [avgExpect_state_eq_finset_avg G hE v₀ t (fun w ↦ w i), abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (G.edgeFinset.card : ℝ)⁻¹ ^ t)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  calc ∑ i : V, |avgExpect G hE (fun ω ↦ avgWalk G v₀ t ω i)|
      ≤ ∑ i : V, ((G.edgeFinset.card : ℝ)⁻¹ ^ t) *
          ∑ σ : Fin t → G.edgeFinset, |avgWalkFin G v₀ σ i| :=
        Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = ((G.edgeFinset.card : ℝ)⁻¹ ^ t) *
          ∑ σ : Fin t → G.edgeFinset, l1Norm (avgWalkFin G v₀ σ) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun σ _ ↦ (l1Norm_def _).symm

/-- Jensen inequality for squared `L²` norm: `‖𝔼[v(t)]‖₂² ≤ 𝔼[‖v(t)‖₂²]`. -/
theorem l2NormSq_expect_le_expect_l2NormSq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (v₀ : V → ℝ) (t : ℕ) :
    l2NormSq (fun i : V ↦ avgExpect G hE (fun ω ↦ avgWalk G v₀ t ω i)) ≤
      avgExpect G hE (fun ω ↦ l2NormSq (avgWalk G v₀ t ω)) := by
  have hEpos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hE)
  rw [l2NormSq_def, avgExpect_state_eq_finset_avg]
  have hcard : (Fintype.card (Fin t → G.edgeFinset) : ℝ) = (G.edgeFinset.card : ℝ) ^ t := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Nat.cast_pow]
  have hcoord : ∀ i : V,
      avgExpect G hE (fun ω ↦ avgWalk G v₀ t ω i) ^ 2 ≤
        ((G.edgeFinset.card : ℝ)⁻¹ ^ t) * ∑ σ : Fin t → G.edgeFinset, avgWalkFin G v₀ σ i ^ 2 := by
    intro i
    rw [avgExpect_state_eq_finset_avg G hE v₀ t (fun w ↦ w i), mul_pow]
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin t → G.edgeFinset)))
      (f := fun σ ↦ avgWalkFin G v₀ σ i)
    rw [Finset.card_univ, hcard] at hcs
    have hpow : (0 : ℝ) < (G.edgeFinset.card : ℝ) ^ t := pow_pos hEpos t
    calc ((G.edgeFinset.card : ℝ)⁻¹ ^ t) ^ 2 * (∑ σ, avgWalkFin G v₀ σ i) ^ 2
        ≤ ((G.edgeFinset.card : ℝ)⁻¹ ^ t) ^ 2 *
            ((G.edgeFinset.card : ℝ) ^ t * ∑ σ, avgWalkFin G v₀ σ i ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = ((G.edgeFinset.card : ℝ)⁻¹ ^ t) * ∑ σ, avgWalkFin G v₀ σ i ^ 2 := by
          rw [inv_pow]
          field_simp [hpow.ne']
  calc ∑ i : V, avgExpect G hE (fun ω ↦ avgWalk G v₀ t ω i) ^ 2
      ≤ ∑ i : V, ((G.edgeFinset.card : ℝ)⁻¹ ^ t) *
          ∑ σ : Fin t → G.edgeFinset, avgWalkFin G v₀ σ i ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = ((G.edgeFinset.card : ℝ)⁻¹ ^ t) *
          ∑ σ : Fin t → G.edgeFinset, l2NormSq (avgWalkFin G v₀ σ) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun σ _ ↦ (l2NormSq_def _).symm

/-- Jensen inequality for `√·`: `𝔼[‖v(t) - v̄‖₂] ≤ √(𝔼[‖v(t) - v̄‖₂²])`. -/
theorem avgExpect_l2Norm_le_sqrt_avgExpect_l2NormSq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (v₀ : V → ℝ) (t : ℕ) :
    avgExpect G hE (fun ω ↦ l2Norm (avgWalk G v₀ t ω - vecMean v₀)) ≤
      Real.sqrt (avgExpect G hE (fun ω ↦ l2NormSq (avgWalk G v₀ t ω - vecMean v₀))) := by
  have hEpos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hE)
  have hpow : (0 : ℝ) < (G.edgeFinset.card : ℝ) ^ t := pow_pos hEpos t
  have hcard : (Fintype.card (Fin t → G.edgeFinset) : ℝ) = (G.edgeFinset.card : ℝ) ^ t := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Nat.cast_pow]
  refine Real.le_sqrt_of_sq_le ?_
  rw [avgExpect_state_eq_finset_avg G hE v₀ t (fun w ↦ l2Norm (w - vecMean v₀)),
    avgExpect_state_eq_finset_avg G hE v₀ t (fun w ↦ l2NormSq (w - vecMean v₀)), mul_pow]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin t → G.edgeFinset)))
    (f := fun σ ↦ l2Norm (avgWalkFin G v₀ σ - vecMean v₀))
  rw [Finset.card_univ, hcard] at hcs
  have hsq : ∀ σ : Fin t → G.edgeFinset,
      l2Norm (avgWalkFin G v₀ σ - vecMean v₀) ^ 2 = l2NormSq (avgWalkFin G v₀ σ - vecMean v₀) :=
    fun σ ↦ l2Norm_sq _
  simp_rw [hsq] at hcs
  calc ((G.edgeFinset.card : ℝ)⁻¹ ^ t) ^ 2 *
          (∑ σ, l2Norm (avgWalkFin G v₀ σ - vecMean v₀)) ^ 2
      ≤ ((G.edgeFinset.card : ℝ)⁻¹ ^ t) ^ 2 *
          ((G.edgeFinset.card : ℝ) ^ t * ∑ σ, l2NormSq (avgWalkFin G v₀ σ - vecMean v₀)) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = ((G.edgeFinset.card : ℝ)⁻¹ ^ t) * ∑ σ, l2NormSq (avgWalkFin G v₀ σ - vecMean v₀) := by
        rw [inv_pow]
        field_simp [hpow.ne']

/-- Universal trace-Rayleigh bound `(n - 1) λ₂(G) ≤ 2 |E(G)|` for every nonempty finite graph. -/
theorem card_sub_one_mul_algebraicConnectivity_le_two_mul_card_edges [Fintype V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((Fintype.card V : ℝ) - 1) * G.algebraicConnectivity ≤ 2 * (G.edgeFinset.card : ℝ) := by
  classical
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let w : V → V → ℝ := fun v ↦ stdBasis v - vecMean (stdBasis v)
  have hray : ∀ v : V,
      G.algebraicConnectivity * l2NormSq (w v) ≤ w v ⬝ᵥ (G.lapMatrix ℝ *ᵥ w v) := by
    intro v
    rw [l2NormSq_def]
    exact SimpleGraph.algebraicConnectivity_mul_sum_sq_le_lapMatrix G (sum_sub_vecMean (stdBasis v))
  have hnorm : ∀ v : V, l2NormSq (w v) = 1 - (Fintype.card V : ℝ)⁻¹ := by
    intro v
    have hpyth := l2NormSq_sub_vecMean_add_vecMean (stdBasis v)
    have h1 : l2NormSq (stdBasis v) = 1 := by
      have := l2Norm_sq (stdBasis v)
      rw [l2Norm_stdBasis] at this
      linarith
    have hmean : l2NormSq (vecMean (stdBasis v)) = (Fintype.card V : ℝ)⁻¹ := by
      rw [l2NormSq_def]
      simp only [vecMean_stdBasis, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hn]
    dsimp only [w]
    linarith
  have hquad : ∀ v : V, w v ⬝ᵥ (G.lapMatrix ℝ *ᵥ w v) = (G.degree v : ℝ) := by
    intro v
    have hform := SimpleGraph.lapMatrix_toLinearMap₂' ℝ G (w v)
    rw [Matrix.toLinearMap₂'_apply'] at hform
    rw [hform]
    have hdiff : ∀ i j : V,
        (if G.Adj i j then (w v i - w v j) ^ 2 else 0) =
          (if i = v ∧ G.Adj v j then (1 : ℝ) else 0) +
          (if j = v ∧ G.Adj i v then (1 : ℝ) else 0) := by
      intro i j
      by_cases hadj : G.Adj i j
      · have hne : i ≠ j := G.ne_of_adj hadj
        have hsub : w v i - w v j = stdBasis v i - stdBasis v j := by
          simp [w, vecMean_stdBasis]
        simp only [hadj, ↓reduceIte, hsub]
        by_cases hiv : i = v
        · subst hiv
          have hjv : j ≠ i := Ne.symm hne
          simp [stdBasis_apply, hadj, hjv]
        · by_cases hjv : j = v
          · subst hjv
            simp [stdBasis_apply, hadj, hiv]
          · simp [stdBasis_apply, hiv, hjv]
      · have h1 : ¬ (i = v ∧ G.Adj v j) := fun ⟨hi, h⟩ ↦ hadj (hi ▸ h)
        have h2 : ¬ (j = v ∧ G.Adj i v) := fun ⟨hj, h⟩ ↦ hadj (hj ▸ h)
        simp [hadj, h1, h2]
    simp_rw [hdiff, Finset.sum_add_distrib]
    have hdeg1 : (∑ i : V, ∑ j : V, if i = v ∧ G.Adj v j then (1 : ℝ) else 0) =
        (G.degree v : ℝ) := by
      have hr : ∀ i : V,
          (∑ j : V, if i = v ∧ G.Adj v j then (1 : ℝ) else 0) =
            if i = v then (G.degree v : ℝ) else 0 := by
        intro i
        by_cases hi : i = v
        · subst hi
          simp only [true_and, ↓reduceIte]
          rw [← Finset.sum_filter]
          have hfil : Finset.univ.filter (fun j : V ↦ G.Adj i j) = G.neighborFinset i := by
            ext j; simp [SimpleGraph.mem_neighborFinset]
          rw [hfil, Finset.sum_const, nsmul_eq_mul, mul_one,
            SimpleGraph.card_neighborFinset_eq_degree]
        · simp [hi]
      simp_rw [hr]; simp
    have hdeg2 : (∑ i : V, ∑ j : V, if j = v ∧ G.Adj i v then (1 : ℝ) else 0) =
        (G.degree v : ℝ) := by
      rw [Finset.sum_comm]
      have hr : ∀ j : V,
          (∑ i : V, if j = v ∧ G.Adj i v then (1 : ℝ) else 0) =
            if j = v then (G.degree v : ℝ) else 0 := by
        intro j
        by_cases hj : j = v
        · subst hj
          simp only [true_and, ↓reduceIte]
          rw [← Finset.sum_filter]
          have hfil : Finset.univ.filter (fun i : V ↦ G.Adj i j) = G.neighborFinset j := by
            ext i; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
          rw [hfil, Finset.sum_const, nsmul_eq_mul, mul_one,
            SimpleGraph.card_neighborFinset_eq_degree]
        · simp [hj]
      simp_rw [hr]; simp
    rw [hdeg1, hdeg2]
    ring
  have hsum_le := Finset.sum_le_sum (s := (Finset.univ : Finset V)) fun v _ ↦ hray v
  simp_rw [hnorm, hquad, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    at hsum_le
  have hdeg_sum : (∑ v : V, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    have h2 := two_mul_sum_edgeFinset_sym2Lift G (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl)
    have hones : ∀ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun _ _ ↦ (1 : ℝ), fun _ _ ↦ rfl⟩ e = 1 := by
      intro e _
      induction e using Sym2.ind with
      | _ a b => rfl
    rw [Finset.sum_congr rfl hones, Finset.sum_const, nsmul_eq_mul, mul_one] at h2
    have hrow : ∀ i : V, (∑ j : V, if G.Adj i j then (1 : ℝ) else 0) = (G.degree i : ℝ) := by
      intro i
      rw [← Finset.sum_filter]
      have hfil : Finset.univ.filter (fun j : V ↦ G.Adj i j) = G.neighborFinset i := by
        ext j; simp [SimpleGraph.mem_neighborFinset]
      rw [hfil, Finset.sum_const, nsmul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree]
    simp_rw [hrow] at h2
    exact h2.symm
  have hlhs : G.algebraicConnectivity * ((Fintype.card V : ℝ) * (1 - (Fintype.card V : ℝ)⁻¹)) =
      ((Fintype.card V : ℝ) - 1) * G.algebraicConnectivity := by
    field_simp [hn]
  rw [hlhs, hdeg_sum] at hsum_le
  exact hsum_le

/-- For every connected graph on `n ≥ 2` vertices, `2 γ(G) ≥ 1`. -/
theorem one_le_two_mul_gammaParam [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    1 ≤ 2 * gammaParam G := by
  classical
  have hlam : 0 < G.algebraicConnectivity :=
    (SimpleGraph.algebraicConnectivity_pos_iff_connected G).mpr hconn
  have hcard : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.one_lt_card
  have hbound := card_sub_one_mul_algebraicConnectivity_le_two_mul_card_edges G
  have h1 : G.algebraicConnectivity ≤ 2 * (G.edgeFinset.card : ℝ) := by
    calc G.algebraicConnectivity = 1 * G.algebraicConnectivity := (one_mul _).symm
      _ ≤ ((Fintype.card V : ℝ) - 1) * G.algebraicConnectivity := by
          gcongr; linarith
      _ ≤ 2 * (G.edgeFinset.card : ℝ) := hbound
  rw [gammaParam_def]
  have hdiv : 1 ≤ 2 * ((G.edgeFinset.card : ℝ) / G.algebraicConnectivity) := by
    rw [← mul_div_assoc, le_div_iff₀ hlam]
    linarith
  exact hdiv

/-- For every connected graph on `n ≥ 3` vertices, `γ(G) ≥ 1`. -/
theorem one_le_gammaParam_of_three_le_card [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h3 : 3 ≤ Fintype.card V) (hconn : G.Connected) :
    1 ≤ gammaParam G := by
  classical
  have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hlam : 0 < G.algebraicConnectivity :=
    (SimpleGraph.algebraicConnectivity_pos_iff_connected G).mpr hconn
  have hcard : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h3
  have hbound := card_sub_one_mul_algebraicConnectivity_le_two_mul_card_edges G
  have h2 : 2 * G.algebraicConnectivity ≤ 2 * (G.edgeFinset.card : ℝ) := by
    calc 2 * G.algebraicConnectivity
        ≤ ((Fintype.card V : ℝ) - 1) * G.algebraicConnectivity := by
          gcongr; linarith
      _ ≤ 2 * (G.edgeFinset.card : ℝ) := hbound
  rw [gammaParam_def, le_div_iff₀ hlam]
  linarith

/-- Any Laplacian eigenvector of a connected graph for `λ₂` has zero coordinate sum. -/
theorem sum_eq_zero_of_lapMatrix_eigenvector [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {u : V → ℝ}
    (heig : G.lapMatrix ℝ *ᵥ u = G.algebraicConnectivity • u) :
    ∑ i : V, u i = 0 := by
  have hlam : 0 < G.algebraicConnectivity :=
    (SimpleGraph.algebraicConnectivity_pos_iff_connected G).mpr hconn
  have hones : G.lapMatrix ℝ *ᵥ (fun _ : V ↦ (1 : ℝ)) = 0 := by
    funext i
    rw [SimpleGraph.lapMatrix_mulVec_apply]
    simp [SimpleGraph.card_neighborFinset_eq_degree]
  have hdot : (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) = 0 := by
    rw [Matrix.dotProduct_mulVec,
      show (fun _ : V ↦ (1 : ℝ)) ᵥ* G.lapMatrix ℝ = G.lapMatrix ℝ *ᵥ (fun _ : V ↦ (1 : ℝ)) by
        rw [← Matrix.mulVec_transpose, (G.isSymm_lapMatrix (R := ℝ)).eq],
      hones, zero_dotProduct]
  rw [heig, dotProduct_smul, smul_eq_mul] at hdot
  have h1dot : (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ u = ∑ i : V, u i := by
    simp [dotProduct]
  rw [h1dot] at hdot
  exact (mul_eq_zero.mp hdot).resolve_left hlam.ne'

/-- If `L u = λ₂ u`, then `M^t u = (1 - 1 / (2 γ(G)))^t u`. -/
theorem avgMatrix_pow_mulVec_of_eigenvector [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {u : V → ℝ}
    (heig : G.lapMatrix ℝ *ᵥ u = G.algebraicConnectivity • u) (t : ℕ) :
    (avgMatrix G ^ t) *ᵥ u = (1 - (2 * gammaParam G)⁻¹) ^ t • u := by
  have hlam : 0 < G.algebraicConnectivity :=
    (SimpleGraph.algebraicConnectivity_pos_iff_connected G).mpr hconn
  have hE : G.edgeFinset.Nonempty := edgeFinset_nonempty_of_connected hconn
  have hEpos : (G.edgeFinset.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hE).ne'
  have h1 : avgMatrix G *ᵥ u = (1 - (2 * gammaParam G)⁻¹) • u := by
    rw [avgMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, heig,
      smul_smul, gammaParam_def]
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hEpos, hlam.ne']
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h1, smul_smul,
      mul_comm, pow_succ']

/-! ### Section 3.1 / 6.2: `L²` convergence (`Prop:L2_monot`, `Thm:L2_convg`, `Cor:L2mixing`) -/

/-- Proposition `Prop:L2_monot` (`eq:Prop_L2_key`), single-step form:
`𝔼[‖v(t)‖₂² | v(t-1) = v] = ‖v‖₂² - (1 / (2 |E|)) vᵀ L v = vᵀ M v`. -/
theorem singleStep_l2NormSq_expect [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (v : V → ℝ) :
    (G.edgeFinset.card : ℝ)⁻¹ * ∑ e : G.edgeFinset, l2NormSq (avgStep e.1 v) =
      v ⬝ᵥ (avgMatrix G *ᵥ v) := by
  have hEpos : (G.edgeFinset.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hE).ne'
  let F : V → V → ℝ := fun a b ↦ (v a - v b) ^ 2
  have hsymm : ∀ a b, F a b = F b a := fun a b ↦ by dsimp only [F]; ring
  have hstep : ∀ e ∈ G.edgeFinset,
      l2NormSq (avgStep e v) = l2NormSq v - Sym2.lift ⟨F, hsymm⟩ e / 2 := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ i j =>
      rw [SimpleGraph.mem_edgeSet] at he
      rw [l2NormSq_def, l2NormSq_def, sum_sq_avgStep (G.ne_of_adj he)]
      rfl
  have hsum : ∑ e : G.edgeFinset, l2NormSq (avgStep e.1 v) =
      (G.edgeFinset.card : ℝ) * l2NormSq v - (v ⬝ᵥ (G.lapMatrix ℝ *ᵥ v)) / 2 := by
    rw [Finset.sum_coe_sort G.edgeFinset (fun e ↦ l2NormSq (avgStep e v)),
      Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.sum_div]
    have hquad : ∑ e ∈ G.edgeFinset, Sym2.lift ⟨F, hsymm⟩ e = v ⬝ᵥ (G.lapMatrix ℝ *ᵥ v) := by
      have h2 := two_mul_sum_edgeFinset_sym2Lift G F hsymm
      have hlap := SimpleGraph.lapMatrix_toLinearMap₂' ℝ G v
      rw [Matrix.toLinearMap₂'_apply'] at hlap
      dsimp only [F] at h2
      linarith
    rw [hquad]
  rw [hsum, avgMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hdot : v ⬝ᵥ v = l2NormSq v := by
    rw [dotProduct, l2NormSq_def]
    exact Finset.sum_congr rfl fun i _ ↦ (sq (v i)).symm
  rw [hdot]
  field_simp [hEpos]

/-- Proposition `Prop:L2_monot` in unconditional tower form:
`𝔼[‖v(t+1)‖₂²] = 𝔼[v(t)ᵀ M v(t)]`. -/
theorem expect_l2NormSq_succ [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) (v₀ : V → ℝ) (t : ℕ) :
    avgExpect G hE (fun ω ↦ l2NormSq (avgWalk G v₀ (t + 1) ω)) =
      avgExpect G hE (fun ω ↦ avgWalk G v₀ t ω ⬝ᵥ (avgMatrix G *ᵥ avgWalk G v₀ t ω)) := by
  rw [avgExpect_state_succ_last G hE v₀ t l2NormSq]
  refine congrArg (avgExpect G hE) ?_
  funext ω
  exact singleStep_l2NormSq_expect G hE (avgWalk G v₀ t ω)

/-- Squared `L²` contraction bound `𝔼[‖v(t) - v̄‖₂²] ≤ (1 - 1/(2 γ(G)))^t ‖v(0) - v̄‖₂²`. -/
theorem expect_l2NormSq_sub_vecMean_le [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hE : G.edgeFinset.Nonempty) (v₀ : V → ℝ) (t : ℕ) :
    avgExpect G hE (fun ω ↦ l2NormSq (avgWalk G v₀ t ω - vecMean v₀)) ≤
      (1 - (2 * gammaParam G)⁻¹) ^ t * l2NormSq (v₀ - vecMean v₀) := by
  have hlam : 0 < G.algebraicConnectivity :=
    (SimpleGraph.algebraicConnectivity_pos_iff_connected G).mpr hconn
  have hEpos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hE)
  have hrate : 0 ≤ 1 - (2 * gammaParam G)⁻¹ := by
    have h1 := one_le_two_mul_gammaParam hconn
    have hinv : (2 * gammaParam G)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    linarith
  let w₀ : V → ℝ := v₀ - vecMean v₀
  have hshift : ∀ s ω, avgWalk G v₀ s ω - vecMean v₀ = avgWalk G w₀ s ω := by
    intro s ω
    have hmean : avgWalk G (vecMean v₀) s ω = vecMean v₀ := by
      rw [vecMean_def]
      exact avgWalk_const G ((Fintype.card V : ℝ)⁻¹ * ∑ i : V, v₀ i) s ω
    dsimp only [w₀]
    rw [avgWalk_sub, hmean]
  simp_rw [hshift]
  have hw₀_sum : ∑ i : V, w₀ i = 0 := sum_sub_vecMean v₀
  induction t with
  | zero =>
    rw [pow_zero, one_mul, avgExpect_state_zero]
  | succ t ih =>
    rw [expect_l2NormSq_succ]
    have hstep : ∀ ω : ℕ → G.edgeFinset,
        avgWalk G w₀ t ω ⬝ᵥ (avgMatrix G *ᵥ avgWalk G w₀ t ω) ≤
          (1 - (2 * gammaParam G)⁻¹) * l2NormSq (avgWalk G w₀ t ω) := by
      intro ω
      set u : V → ℝ := avgWalk G w₀ t ω
      have hu_sum : ∑ i : V, u i = 0 := by rw [sum_avgWalk, hw₀_sum]
      have hray := SimpleGraph.algebraicConnectivity_mul_sum_sq_le_lapMatrix G hu_sum
      rw [← l2NormSq_def] at hray
      rw [avgMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have hdot : u ⬝ᵥ u = l2NormSq u := by
        rw [dotProduct, l2NormSq_def]
        exact Finset.sum_congr rfl fun i _ ↦ (sq (u i)).symm
      rw [hdot, gammaParam_def]
      have hcoef : (2 * ((G.edgeFinset.card : ℝ) / G.algebraicConnectivity))⁻¹ =
          (2 * (G.edgeFinset.card : ℝ))⁻¹ * G.algebraicConnectivity := by
        field_simp [hEpos.ne', hlam.ne']
      rw [hcoef]
      have hmul := mul_le_mul_of_nonneg_left hray
        (by positivity : (0 : ℝ) ≤ (2 * (G.edgeFinset.card : ℝ))⁻¹)
      linarith
    let g₁ : (Fin t → G.edgeFinset) → ℝ :=
      fun σ ↦ avgWalkFin G w₀ σ ⬝ᵥ (avgMatrix G *ᵥ avgWalkFin G w₀ σ)
    let g₂ : (Fin t → G.edgeFinset) → ℝ :=
      fun σ ↦ (1 - (2 * gammaParam G)⁻¹) * l2NormSq (avgWalkFin G w₀ σ)
    have hpre : avgExpect G hE (fun ω ↦ avgWalk G w₀ t ω ⬝ᵥ (avgMatrix G *ᵥ avgWalk G w₀ t ω)) ≤
        avgExpect G hE (fun ω ↦ (1 - (2 * gammaParam G)⁻¹) * l2NormSq (avgWalk G w₀ t ω)) := by
      have h1 : (fun ω : ℕ → G.edgeFinset ↦
            avgWalk G w₀ t ω ⬝ᵥ (avgMatrix G *ᵥ avgWalk G w₀ t ω)) =
          fun ω ↦ g₁ (fun i : Fin t ↦ ω i.val) := by
        funext ω; simp [g₁, avgWalk_eq_avgWalkFin]
      have h2 : (fun ω : ℕ → G.edgeFinset ↦
            (1 - (2 * gammaParam G)⁻¹) * l2NormSq (avgWalk G w₀ t ω)) =
          fun ω ↦ g₂ (fun i : Fin t ↦ ω i.val) := by
        funext ω; simp [g₂, avgWalk_eq_avgWalkFin]
      rw [h1, h2]
      refine avgExpect_prefix_mono G hE t fun σ ↦ ?_
      let ω : ℕ → G.edgeFinset :=
        fun k ↦ if hk : k < t then σ ⟨k, hk⟩ else ⟨hE.choose, hE.choose_spec⟩
      have hσ : avgWalkFin G w₀ σ = avgWalk G w₀ t ω := by
        rw [avgWalk_eq_avgWalkFin]; congr 1; funext j; simp [ω, j.isLt]
      dsimp only [g₁, g₂]
      rw [hσ]
      exact hstep ω
    calc avgExpect G hE (fun ω ↦ avgWalk G w₀ t ω ⬝ᵥ (avgMatrix G *ᵥ avgWalk G w₀ t ω))
        ≤ avgExpect G hE (fun ω ↦ (1 - (2 * gammaParam G)⁻¹) * l2NormSq (avgWalk G w₀ t ω)) := hpre
      _ = (1 - (2 * gammaParam G)⁻¹) * avgExpect G hE (fun ω ↦ l2NormSq (avgWalk G w₀ t ω)) :=
          avgExpect_state_smul G hE w₀ t _ _
      _ ≤ (1 - (2 * gammaParam G)⁻¹) * ((1 - (2 * gammaParam G)⁻¹) ^ t * l2NormSq w₀) :=
          mul_le_mul_of_nonneg_left ih hrate
      _ = (1 - (2 * gammaParam G)⁻¹) ^ (t + 1) * l2NormSq w₀ := by ring

/-- Theorem `Thm:L2_convg`, upper bound (`eq:thmL2_Upp`):
`√(𝔼[‖v(t) - v̄‖₂²]) ≤ (1 - 1 / (2 γ(G)))^{t/2} ‖v̄ - v(0)‖₂`. -/
theorem l2_convergence_upper [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hE : G.edgeFinset.Nonempty) (v₀ : V → ℝ) (t : ℕ) :
    Real.sqrt (avgExpect G hE (fun ω ↦ l2NormSq (avgWalk G v₀ t ω - vecMean v₀))) ≤
      (1 - (2 * gammaParam G)⁻¹) ^ ((t : ℝ) / 2) * l2Norm (vecMean v₀ - v₀) := by
  have hrate : 0 ≤ 1 - (2 * gammaParam G)⁻¹ := by
    have h1 := one_le_two_mul_gammaParam hconn
    have hinv : (2 * gammaParam G)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    linarith
  have hsym : l2NormSq (v₀ - vecMean v₀) = l2NormSq (vecMean v₀ - v₀) := by
    simp only [l2NormSq_def, Pi.sub_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsq := expect_l2NormSq_sub_vecMean_le hconn hE v₀ t
  rw [hsym] at hsq
  calc Real.sqrt (avgExpect G hE (fun ω ↦ l2NormSq (avgWalk G v₀ t ω - vecMean v₀)))
      ≤ Real.sqrt ((1 - (2 * gammaParam G)⁻¹) ^ t * l2NormSq (vecMean v₀ - v₀)) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt ((1 - (2 * gammaParam G)⁻¹) ^ t) * Real.sqrt (l2NormSq (vecMean v₀ - v₀)) :=
        Real.sqrt_mul (pow_nonneg hrate t) _
    _ = (1 - (2 * gammaParam G)⁻¹) ^ ((t : ℝ) / 2) * l2Norm (vecMean v₀ - v₀) := by
        rw [l2Norm_def, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hrate]
        congr 2; ring

/-- Theorem `Thm:L2_convg`, lower bound witness (`eq:thmL2_Low`): taking `v(0) = u₂` (a unit
Fiedler eigenvector of `L(G)`), `√(𝔼[‖v(t) - v̄‖₂²]) ≥ (1 - 1 / (2 γ(G)))^t`. -/
theorem l2_convergence_lower_witness [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hE : G.edgeFinset.Nonempty) (t : ℕ) :
    ∃ v₀ : V → ℝ, l2Norm v₀ = 1 ∧
      (1 - (2 * gammaParam G)⁻¹) ^ t ≤
        Real.sqrt (avgExpect G hE (fun ω ↦ l2NormSq (avgWalk G v₀ t ω - vecMean v₀))) := by
  have hrate : 0 ≤ 1 - (2 * gammaParam G)⁻¹ := by
    have h1 := one_le_two_mul_gammaParam hconn
    have hinv : (2 * gammaParam G)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    linarith
  obtain ⟨u, hunorm, husum, hueig⟩ := SimpleGraph.exists_unit_eigenvector_algebraicConnectivity G
  refine ⟨u, ?_, ?_⟩
  · rw [l2Norm_def, l2NormSq_def, hunorm, Real.sqrt_one]
  · have hmean : vecMean u = 0 := by
      funext k; simp [vecMean_apply, husum]
    rw [hmean]
    simp only [sub_zero]
    refine Real.le_sqrt_of_sq_le ?_
    have hjensen := l2NormSq_expect_le_expect_l2NormSq G hE u t
    have hexp : (fun i : V ↦ avgExpect G hE (fun ω ↦ avgWalk G u t ω i)) =
        (1 - (2 * gammaParam G)⁻¹) ^ t • u := by
      funext i
      rw [expect_avgWalk_eq_pow_mulVec, avgMatrix_pow_mulVec_of_eigenvector hconn hueig t]
    rw [hexp] at hjensen
    have hlhs : l2NormSq ((1 - (2 * gammaParam G)⁻¹) ^ t • u) =
        ((1 - (2 * gammaParam G)⁻¹) ^ t) ^ 2 := by
      rw [l2NormSq_def]
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hunorm, mul_one]
    linarith

/-- Theorem `Thm:L2_convg`, lower bound supremum form (`eq:thmL2_Low`). -/
theorem l2_convergence_lower [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hE : G.edgeFinset.Nonempty) (t : ℕ) :
    (1 - (2 * gammaParam G)⁻¹) ^ t ≤
      sSup {r : ℝ | ∃ v₀ : V → ℝ, l2Norm v₀ = 1 ∧
        r = Real.sqrt (avgExpect G hE (fun ω ↦ l2NormSq (avgWalk G v₀ t ω - vecMean v₀)))} := by
  obtain ⟨u, hu, hle⟩ := l2_convergence_lower_witness hconn hE t
  have hbdd : BddAbove {r : ℝ | ∃ v₀ : V → ℝ, l2Norm v₀ = 1 ∧
      r = Real.sqrt (avgExpect G hE (fun ω ↦ l2NormSq (avgWalk G v₀ t ω - vecMean v₀)))} := by
    refine ⟨1, ?_⟩
    rintro r ⟨v₀, hv₀, rfl⟩
    have h1 := l2_convergence_upper hconn hE v₀ t
    have hrate1 : 1 - (2 * gammaParam G)⁻¹ ≤ 1 := by
      have hg : 0 < gammaParam G := gammaParam_pos hconn
      have : 0 < (2 * gammaParam G)⁻¹ := by positivity
      linarith
    have hrate0 : 0 ≤ 1 - (2 * gammaParam G)⁻¹ := by
      have := one_le_two_mul_gammaParam hconn
      have : (2 * gammaParam G)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
      linarith
    have hpow_le : (1 - (2 * gammaParam G)⁻¹) ^ ((t : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one hrate0 hrate1 (by positivity)
    have hsym : l2Norm (vecMean v₀ - v₀) = l2Norm (v₀ - vecMean v₀) := by
      simp only [l2Norm_def, l2NormSq_def, Pi.sub_apply]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hv_le : l2Norm (vecMean v₀ - v₀) ≤ 1 := by
      rw [hsym, ← hv₀]; exact l2Norm_sub_vecMean_le v₀
    calc Real.sqrt (avgExpect G hE (fun ω ↦ l2NormSq (avgWalk G v₀ t ω - vecMean v₀)))
        ≤ (1 - (2 * gammaParam G)⁻¹) ^ ((t : ℝ) / 2) * l2Norm (vecMean v₀ - v₀) := h1
      _ ≤ 1 * 1 := mul_le_mul hpow_le hv_le (l2Norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  exact hle.trans (le_csSup hbdd ⟨u, hu, rfl⟩)

/-! ### Elementary logarithmic helpers for mixing-time inversion -/

private lemma one_sub_inv_rpow_half_le_exp {g : ℝ} (hg : 0 < g) (hg1 : 1 ≤ 2 * g) (t : ℕ) :
    (1 - (2 * g)⁻¹) ^ ((t : ℝ) / 2) ≤ Real.exp (-(t : ℝ) / (4 * g)) := by
  have hrate0 : 0 ≤ 1 - (2 * g)⁻¹ := by
    have : (2 * g)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hg1
    linarith
  have h1 : 1 - (2 * g)⁻¹ ≤ Real.exp (-(2 * g)⁻¹) := by
    have := Real.add_one_le_exp (-(2 * g)⁻¹)
    linarith
  calc (1 - (2 * g)⁻¹) ^ ((t : ℝ) / 2)
      ≤ (Real.exp (-(2 * g)⁻¹)) ^ ((t : ℝ) / 2) := Real.rpow_le_rpow hrate0 h1 (by positivity)
    _ = Real.exp (-(2 * g)⁻¹ * ((t : ℝ) / 2)) := (Real.exp_mul _ _).symm
    _ = Real.exp (-(t : ℝ) / (4 * g)) := by congr 1; field_simp [hg.ne']; ring

private lemma mixing_lower_bound_of_pow_le {g c ε : ℝ} (hg : 0 < g) (hg1 : 1 ≤ 2 * g)
    (hc : 0 < c) (hε : 0 < ε) (t : ℕ) (hpow : c * (1 - (2 * g)⁻¹) ^ t ≤ ε) :
    (2 * g - 1) * Real.log (c * ε⁻¹) ≤ (t : ℝ) := by
  by_cases hlog : Real.log (c * ε⁻¹) ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) hlog).trans (Nat.cast_nonneg t)
  · push Not at hlog
    by_cases h2g : 2 * g = 1
    · rw [h2g, sub_self, zero_mul]
      exact Nat.cast_nonneg t
    · have h2g_gt : 1 < 2 * g := lt_of_le_of_ne hg1 (Ne.symm h2g)
      set x : ℝ := (2 * g)⁻¹
      have hx0 : 0 < x := by positivity
      have hx1 : x < 1 := inv_lt_one_of_one_lt₀ h2g_gt
      have h1mx : 0 < 1 - x := sub_pos.mpr hx1
      have hlog_lb : -(x / (1 - x)) ≤ Real.log (1 - x) := by
        have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mx)
        rw [Real.log_inv] at hinv
        have hsub : (1 - x)⁻¹ - 1 = x / (1 - x) := by
          field_simp [h1mx.ne']; ring
        rw [hsub] at hinv
        linarith
      have hpow_pos : 0 < c * (1 - x) ^ t := mul_pos hc (pow_pos h1mx t)
      have hlog_le : Real.log (c * (1 - x) ^ t) ≤ Real.log ε :=
        Real.log_le_log hpow_pos hpow
      rw [Real.log_mul hc.ne' (pow_pos h1mx t).ne', Real.log_pow] at hlog_le
      have hlog_ce : Real.log (c * ε⁻¹) = Real.log c - Real.log ε := by
        rw [Real.log_mul hc.ne' (inv_ne_zero hε.ne'), Real.log_inv]; ring
      have hineq : Real.log (c * ε⁻¹) ≤ (t : ℝ) * (x / (1 - x)) := by
        have h1 : Real.log c - Real.log ε ≤ -(t : ℝ) * Real.log (1 - x) := by linarith
        have h2 : -(t : ℝ) * Real.log (1 - x) ≤ (t : ℝ) * (x / (1 - x)) := by
          have := mul_le_mul_of_nonneg_left (show -Real.log (1 - x) ≤ x / (1 - x) by linarith)
            (Nat.cast_nonneg t)
          linarith
        linarith
      have hratio : (1 - x) / x = 2 * g - 1 := by
        dsimp only [x]
        field_simp [hg.ne']
      have hmul := mul_le_mul_of_nonneg_left hineq (div_nonneg h1mx.le hx0.le)
      calc (2 * g - 1) * Real.log (c * ε⁻¹)
          = ((1 - x) / x) * Real.log (c * ε⁻¹) := by rw [hratio]
        _ ≤ ((1 - x) / x) * ((t : ℝ) * (x / (1 - x))) := hmul
        _ = (t : ℝ) := by field_simp [hx0.ne', h1mx.ne']

/-- Corollary `Cor:L2mixing` (`eq:L2_Mixing`, with the sharp integer ceiling `⌈·⌉₊` upper bound):
for every connected graph on `n ≥ 2` vertices and `ε > 0`,
`(2 γ(G) - 1) log(ε⁻¹) ≤ t_{ε, 2}(G) ≤ ⌈4 γ(G) log(ε⁻¹)⌉₊`. -/
theorem mixingTimeL2_bounds [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hE : G.edgeFinset.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    (2 * gammaParam G - 1) * Real.log ε⁻¹ ≤ (mixingTimeL2 G hE ε : ℝ) ∧
      mixingTimeL2 G hE ε ≤ ⌈4 * gammaParam G * Real.log ε⁻¹⌉₊ := by
  have hg : 0 < gammaParam G := gammaParam_pos hconn
  have hg1 : 1 ≤ 2 * gammaParam G := one_le_two_mul_gammaParam hconn
  let S : Set ℕ := {t : ℕ | ∀ v₀ : V → ℝ, l2Norm v₀ = 1 →
    Real.sqrt (avgExpect G hE (fun ω ↦ l2NormSq (avgWalk G v₀ t ω - vecMean v₀))) ≤ ε}
  let T : ℕ := ⌈4 * gammaParam G * Real.log ε⁻¹⌉₊
  have hT_mem : T ∈ S := by
    intro v₀ hv₀
    have hsym : l2Norm (vecMean v₀ - v₀) = l2Norm (v₀ - vecMean v₀) := by
      simp only [l2Norm_def, l2NormSq_def, Pi.sub_apply]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hv_le : l2Norm (vecMean v₀ - v₀) ≤ 1 := by
      rw [hsym, ← hv₀]; exact l2Norm_sub_vecMean_le v₀
    have hT_ge : 4 * gammaParam G * Real.log ε⁻¹ ≤ (T : ℝ) := Nat.le_ceil _
    have hexp_le : Real.exp (-(T : ℝ) / (4 * gammaParam G)) ≤ ε := by
      have harg : -(T : ℝ) / (4 * gammaParam G) ≤ Real.log ε := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * gammaParam G)]
        have hlinv : Real.log ε⁻¹ = -Real.log ε := Real.log_inv ε
        nlinarith
      calc Real.exp (-(T : ℝ) / (4 * gammaParam G))
          ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr harg
        _ = ε := Real.exp_log hε
    calc Real.sqrt (avgExpect G hE (fun ω ↦ l2NormSq (avgWalk G v₀ T ω - vecMean v₀)))
        ≤ (1 - (2 * gammaParam G)⁻¹) ^ ((T : ℝ) / 2) * l2Norm (vecMean v₀ - v₀) :=
          l2_convergence_upper hconn hE v₀ T
      _ ≤ Real.exp (-(T : ℝ) / (4 * gammaParam G)) * 1 :=
          mul_le_mul (one_sub_inv_rpow_half_le_exp hg hg1 T) hv_le (l2Norm_nonneg _)
            (Real.exp_nonneg _)
      _ ≤ ε := by linarith
  have hupper : mixingTimeL2 G hE ε ≤ T := by
    rw [mixingTimeL2_def]
    exact Nat.sInf_le hT_mem
  have hmem : mixingTimeL2 G hE ε ∈ S := by
    rw [mixingTimeL2_def]
    exact Nat.sInf_mem ⟨T, hT_mem⟩
  obtain ⟨u, hu, hlb⟩ := l2_convergence_lower_witness hconn hE (mixingTimeL2 G hE ε)
  have hpow_le : 1 * (1 - (2 * gammaParam G)⁻¹) ^ (mixingTimeL2 G hE ε) ≤ ε := by
    rw [one_mul]; exact hlb.trans (hmem u hu)
  have hlower := mixing_lower_bound_of_pow_le hg hg1 zero_lt_one hε (mixingTimeL2 G hE ε) hpow_le
  rw [one_mul] at hlower
  exact ⟨hlower, hupper⟩

/-! ### Section 3.3 / 6.4 & Section 3.2 / 6.3: `L² → L¹` and `L¹` spectral bounds -/

/-- Proposition `prop: L21 convergence speed`, upper bound (`eqn: L1 convergence speed, upper`):
`𝔼[‖v(t) - v̄‖₁] ≤ (1 - 1 / (2 γ(G)))^{t/2} √n ‖v(0) - v̄‖₂`. -/
theorem l21_convergence_upper [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hE : G.edgeFinset.Nonempty) (v₀ : V → ℝ) (t : ℕ) :
    avgExpect G hE (fun ω ↦ l1Norm (avgWalk G v₀ t ω - vecMean v₀)) ≤
      (1 - (2 * gammaParam G)⁻¹) ^ ((t : ℝ) / 2) * Real.sqrt (Fintype.card V : ℝ) *
        l2Norm (v₀ - vecMean v₀) := by
  have hsym : l2Norm (vecMean v₀ - v₀) = l2Norm (v₀ - vecMean v₀) := by
    simp only [l2Norm_def, l2NormSq_def, Pi.sub_apply]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  calc avgExpect G hE (fun ω ↦ l1Norm (avgWalk G v₀ t ω - vecMean v₀))
      ≤ avgExpect G hE (fun ω ↦
          Real.sqrt (Fintype.card V : ℝ) * l2Norm (avgWalk G v₀ t ω - vecMean v₀)) :=
        avgExpect_state_mono G hE v₀ t fun w ↦ l1Norm_le_sqrt_card_mul_l2Norm (w - vecMean v₀)
    _ = Real.sqrt (Fintype.card V : ℝ) *
          avgExpect G hE (fun ω ↦ l2Norm (avgWalk G v₀ t ω - vecMean v₀)) :=
        avgExpect_state_smul G hE v₀ t (Real.sqrt (Fintype.card V : ℝ))
          (fun w ↦ l2Norm (w - vecMean v₀))
    _ ≤ Real.sqrt (Fintype.card V : ℝ) *
          Real.sqrt (avgExpect G hE (fun ω ↦ l2NormSq (avgWalk G v₀ t ω - vecMean v₀))) :=
        mul_le_mul_of_nonneg_left (avgExpect_l2Norm_le_sqrt_avgExpect_l2NormSq G hE v₀ t)
          (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (Fintype.card V : ℝ) *
          ((1 - (2 * gammaParam G)⁻¹) ^ ((t : ℝ) / 2) * l2Norm (vecMean v₀ - v₀)) :=
        mul_le_mul_of_nonneg_left (l2_convergence_upper hconn hE v₀ t) (Real.sqrt_nonneg _)
    _ = (1 - (2 * gammaParam G)⁻¹) ^ ((t : ℝ) / 2) * Real.sqrt (Fintype.card V : ℝ) *
          l2Norm (v₀ - vecMean v₀) := by rw [hsym]; ring

/-- Lower bound for any Fiedler eigenvector `u`:
`𝔼[‖u(t) - ū‖₁] ≥ (1 - 1 / (2 γ(G)))^t ‖u‖₁`. -/
theorem expect_l1Norm_ge_of_eigenvector [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hE : G.edgeFinset.Nonempty) {u : V → ℝ}
    (heig : G.lapMatrix ℝ *ᵥ u = G.algebraicConnectivity • u) (t : ℕ) :
    (1 - (2 * gammaParam G)⁻¹) ^ t * l1Norm u ≤
      avgExpect G hE (fun ω ↦ l1Norm (avgWalk G u t ω - vecMean u)) := by
  have hrate : 0 ≤ 1 - (2 * gammaParam G)⁻¹ := by
    have := one_le_two_mul_gammaParam hconn
    have : (2 * gammaParam G)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
    linarith
  have husum : ∑ i : V, u i = 0 := sum_eq_zero_of_lapMatrix_eigenvector hconn heig
  have hmean : vecMean u = 0 := by funext k; simp [vecMean_apply, husum]
  rw [hmean]
  simp only [sub_zero]
  have hjensen := l1Norm_expect_le_expect_l1Norm G hE u t
  have hexp : (fun i : V ↦ avgExpect G hE (fun ω ↦ avgWalk G u t ω i)) =
      (1 - (2 * gammaParam G)⁻¹) ^ t • u := by
    funext i
    rw [expect_avgWalk_eq_pow_mulVec, avgMatrix_pow_mulVec_of_eigenvector hconn heig t]
  rw [hexp, l1Norm_smul, abs_of_nonneg (pow_nonneg hrate t)] at hjensen
  exact hjensen

/-- Proposition `prop: L21 convergence speed`, lower bound witness. -/
theorem l21_convergence_lower_witness [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hE : G.edgeFinset.Nonempty) (t : ℕ) :
    ∃ v₀ : V → ℝ, l2Norm v₀ = 1 ∧
      (1 - (2 * gammaParam G)⁻¹) ^ t ≤
        avgExpect G hE (fun ω ↦ l1Norm (avgWalk G v₀ t ω - vecMean v₀)) := by
  have hrate : 0 ≤ 1 - (2 * gammaParam G)⁻¹ := by
    have := one_le_two_mul_gammaParam hconn
    have : (2 * gammaParam G)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
    linarith
  obtain ⟨u, hunorm, _, hueig⟩ := SimpleGraph.exists_unit_eigenvector_algebraicConnectivity G
  have hu2 : l2Norm u = 1 := by rw [l2Norm_def, l2NormSq_def, hunorm, Real.sqrt_one]
  refine ⟨u, hu2, ?_⟩
  have hu1 : 1 ≤ l1Norm u := by rw [← hu2]; exact l2Norm_le_l1Norm u
  calc (1 - (2 * gammaParam G)⁻¹) ^ t
      = (1 - (2 * gammaParam G)⁻¹) ^ t * 1 := (mul_one _).symm
    _ ≤ (1 - (2 * gammaParam G)⁻¹) ^ t * l1Norm u :=
        mul_le_mul_of_nonneg_left hu1 (pow_nonneg hrate t)
    _ ≤ avgExpect G hE (fun ω ↦ l1Norm (avgWalk G u t ω - vecMean u)) :=
        expect_l1Norm_ge_of_eigenvector hconn hE hueig t

/-- Proposition `prop: L21 convergence speed`, lower bound supremum form. -/
theorem l21_convergence_lower [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hE : G.edgeFinset.Nonempty) (t : ℕ) :
    (1 - (2 * gammaParam G)⁻¹) ^ t ≤
      sSup {r : ℝ | ∃ v₀ : V → ℝ, l2Norm v₀ = 1 ∧
        r = avgExpect G hE (fun ω ↦ l1Norm (avgWalk G v₀ t ω - vecMean v₀))} := by
  obtain ⟨u, hu, hle⟩ := l21_convergence_lower_witness hconn hE t
  have hbdd : BddAbove {r : ℝ | ∃ v₀ : V → ℝ, l2Norm v₀ = 1 ∧
      r = avgExpect G hE (fun ω ↦ l1Norm (avgWalk G v₀ t ω - vecMean v₀))} := by
    refine ⟨Real.sqrt (Fintype.card V : ℝ), ?_⟩
    rintro r ⟨v₀, hv₀, rfl⟩
    have h1 := l21_convergence_upper hconn hE v₀ t
    have hrate1 : 1 - (2 * gammaParam G)⁻¹ ≤ 1 := by
      have hg : 0 < gammaParam G := gammaParam_pos hconn
      have : 0 < (2 * gammaParam G)⁻¹ := by positivity
      linarith
    have hrate0 : 0 ≤ 1 - (2 * gammaParam G)⁻¹ := by
      have := one_le_two_mul_gammaParam hconn
      have : (2 * gammaParam G)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
      linarith
    have hpow_le : (1 - (2 * gammaParam G)⁻¹) ^ ((t : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one hrate0 hrate1 (by positivity)
    have hv_le : l2Norm (v₀ - vecMean v₀) ≤ 1 := by
      rw [← hv₀]; exact l2Norm_sub_vecMean_le v₀
    have hv_nn : 0 ≤ l2Norm (v₀ - vecMean v₀) := l2Norm_nonneg _
    calc avgExpect G hE (fun ω ↦ l1Norm (avgWalk G v₀ t ω - vecMean v₀))
        ≤ (1 - (2 * gammaParam G)⁻¹) ^ ((t : ℝ) / 2) * Real.sqrt (Fintype.card V : ℝ) *
            l2Norm (v₀ - vecMean v₀) := h1
      _ ≤ 1 * Real.sqrt (Fintype.card V : ℝ) * 1 := by gcongr
      _ = Real.sqrt (Fintype.card V : ℝ) := by ring
  exact hle.trans (le_csSup hbdd ⟨u, hu, rfl⟩)

private lemma l21_ceil_bound [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hE : G.edgeFinset.Nonempty) {ε : ℝ} (hε : 0 < ε) {v₀ : V → ℝ} (hv₀ : l2Norm v₀ ≤ 1) :
    let T : ℕ := ⌈4 * gammaParam G * Real.log (Real.sqrt (Fintype.card V : ℝ) * ε⁻¹)⌉₊
    avgExpect G hE (fun ω ↦ l1Norm (avgWalk G v₀ T ω - vecMean v₀)) ≤ ε := by
  intro T
  have hg : 0 < gammaParam G := gammaParam_pos hconn
  have hg1 : 1 ≤ 2 * gammaParam G := one_le_two_mul_gammaParam hconn
  have hv_le : l2Norm (v₀ - vecMean v₀) ≤ 1 := (l2Norm_sub_vecMean_le v₀).trans hv₀
  have hv_nn : 0 ≤ l2Norm (v₀ - vecMean v₀) := l2Norm_nonneg _
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card V : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hT_ge : 4 * gammaParam G * Real.log (Real.sqrt (Fintype.card V : ℝ) * ε⁻¹) ≤ (T : ℝ) :=
    Nat.le_ceil _
  have hexp_le : Real.exp (-(T : ℝ) / (4 * gammaParam G)) * Real.sqrt (Fintype.card V : ℝ) ≤
      ε := by
    have harg : -(T : ℝ) / (4 * gammaParam G) ≤
        Real.log (ε / Real.sqrt (Fintype.card V : ℝ)) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * gammaParam G)]
      have hlog_inv : Real.log (Real.sqrt (Fintype.card V : ℝ) * ε⁻¹) =
          -Real.log (ε / Real.sqrt (Fintype.card V : ℝ)) := by
        rw [← Real.log_inv]
        congr 1; field_simp [hε.ne', hsqrt_pos.ne']
      nlinarith
    calc Real.exp (-(T : ℝ) / (4 * gammaParam G)) * Real.sqrt (Fintype.card V : ℝ)
        ≤ Real.exp (Real.log (ε / Real.sqrt (Fintype.card V : ℝ))) *
            Real.sqrt (Fintype.card V : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr harg) hsqrt_pos.le
      _ = ε := by
          rw [Real.exp_log (div_pos hε hsqrt_pos)]
          field_simp [hsqrt_pos.ne']
  have hpow := one_sub_inv_rpow_half_le_exp hg hg1 T
  calc avgExpect G hE (fun ω ↦ l1Norm (avgWalk G v₀ T ω - vecMean v₀))
      ≤ (1 - (2 * gammaParam G)⁻¹) ^ ((T : ℝ) / 2) * Real.sqrt (Fintype.card V : ℝ) *
          l2Norm (v₀ - vecMean v₀) := l21_convergence_upper hconn hE v₀ T
    _ ≤ (Real.exp (-(T : ℝ) / (4 * gammaParam G)) * Real.sqrt (Fintype.card V : ℝ)) *
          l2Norm (v₀ - vecMean v₀) := by gcongr
    _ ≤ (Real.exp (-(T : ℝ) / (4 * gammaParam G)) * Real.sqrt (Fintype.card V : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hv_le (mul_nonneg (Real.exp_nonneg _) hsqrt_pos.le)
    _ ≤ ε := by linarith

/-- Proposition `prop: comparison t_1 and t_12`: for every connected graph `G` and `ε > 0`,
`t_{ε, 1}(G) ≤ t_{ε, 2 → 1}(G)`. -/
theorem mixingTimeL1_le_mixingTimeL21 [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hE : G.edgeFinset.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    mixingTimeL1 G hE ε ≤ mixingTimeL21 G hE ε := by
  let S21 : Set ℕ := {t : ℕ | ∀ v₀ : V → ℝ, l2Norm v₀ = 1 →
    avgExpect G hE (fun ω ↦ l1Norm (avgWalk G v₀ t ω - vecMean v₀)) ≤ ε}
  let T : ℕ := ⌈4 * gammaParam G * Real.log (Real.sqrt (Fintype.card V : ℝ) * ε⁻¹)⌉₊
  have hT_mem : T ∈ S21 := fun v₀ hv₀ ↦ l21_ceil_bound hconn hE hε (le_of_eq hv₀)
  have hmem21 : mixingTimeL21 G hE ε ∈ S21 := by
    rw [mixingTimeL21_def]
    exact Nat.sInf_mem ⟨T, hT_mem⟩
  rw [mixingTimeL1_def]
  refine Nat.sInf_le ?_
  intro v₀ hv₀
  have h2le1 : l2Norm v₀ ≤ 1 := by rw [← hv₀]; exact l2Norm_le_l1Norm v₀
  have h2pos : 0 < l2Norm v₀ := by
    by_contra hle
    push Not at hle
    have h0 : l2Norm v₀ = 0 := le_antisymm hle (l2Norm_nonneg v₀)
    have hsq0 : l2NormSq v₀ = 0 := by rw [← l2Norm_sq, h0]; norm_num
    have hall : ∀ i : V, v₀ i = 0 := by
      intro i
      have hnonneg : ∀ j ∈ (Finset.univ : Finset V), 0 ≤ v₀ j ^ 2 := fun j _ ↦ sq_nonneg _
      have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp (by rwa [← l2NormSq_def]) i
        (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hi
    have hl10 : l1Norm v₀ = 0 := by simp [l1Norm_def, hall]
    linarith
  let w₀ : V → ℝ := (l2Norm v₀)⁻¹ • v₀
  have hw₀ : l2Norm w₀ = 1 := by
    rw [l2Norm_def, l2NormSq_def]
    simp only [w₀, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, ← l2NormSq_def,
      ← l2Norm_sq]
    rw [show ((l2Norm v₀)⁻¹) ^ 2 * l2Norm v₀ ^ 2 = 1 by field_simp [h2pos.ne'], Real.sqrt_one]
  have hscale :
      avgExpect G hE (fun ω ↦ l1Norm (avgWalk G v₀ (mixingTimeL21 G hE ε) ω - vecMean v₀)) =
      l2Norm v₀ *
        avgExpect G hE (fun ω ↦ l1Norm (avgWalk G w₀ (mixingTimeL21 G hE ε) ω - vecMean w₀)) := by
    have hv_eq : v₀ = l2Norm v₀ • w₀ := by
      funext i; simp only [w₀, Pi.smul_apply, smul_eq_mul]; field_simp [h2pos.ne']
    have hpt : ∀ ω, l1Norm (avgWalk G v₀ (mixingTimeL21 G hE ε) ω - vecMean v₀) =
        l2Norm v₀ * l1Norm (avgWalk G w₀ (mixingTimeL21 G hE ε) ω - vecMean w₀) := by
      intro ω
      conv_lhs => rw [hv_eq]
      rw [avgWalk_smul, vecMean_smul, ← smul_sub, l1Norm_smul, abs_of_pos h2pos]
    simp_rw [hpt]
    exact avgExpect_state_smul G hE w₀ (mixingTimeL21 G hE ε) (l2Norm v₀)
      (fun u ↦ l1Norm (u - vecMean w₀))
  rw [hscale]
  have hnn : 0 ≤ avgExpect G hE
      (fun ω ↦ l1Norm (avgWalk G w₀ (mixingTimeL21 G hE ε) ω - vecMean w₀)) :=
    avgExpect_state_nonneg G hE w₀ (mixingTimeL21 G hE ε)
      (φ := fun u ↦ l1Norm (u - vecMean w₀)) (fun u ↦ l1Norm_nonneg _)
  calc l2Norm v₀ *
        avgExpect G hE (fun ω ↦ l1Norm (avgWalk G w₀ (mixingTimeL21 G hE ε) ω - vecMean w₀))
      ≤ 1 * ε := mul_le_mul h2le1 (hmem21 w₀ hw₀) hnn zero_le_one
    _ = ε := one_mul ε

/-- Corollary `cor: t_12` (`eqn: t_12, first formula`, with exact integer ceiling `⌈·⌉₊` upper
bound):
`(2 γ(G) - 1) log(ε⁻¹) ≤ t_{ε, 2 → 1}(G) ≤ ⌈4 γ(G) log(√n ε⁻¹)⌉₊`. -/
theorem mixingTimeL21_bounds [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hE : G.edgeFinset.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    (2 * gammaParam G - 1) * Real.log ε⁻¹ ≤ (mixingTimeL21 G hE ε : ℝ) ∧
      mixingTimeL21 G hE ε ≤
        ⌈4 * gammaParam G * Real.log (Real.sqrt (Fintype.card V : ℝ) * ε⁻¹)⌉₊ := by
  have hg : 0 < gammaParam G := gammaParam_pos hconn
  have hg1 : 1 ≤ 2 * gammaParam G := one_le_two_mul_gammaParam hconn
  let S : Set ℕ := {t : ℕ | ∀ v₀ : V → ℝ, l2Norm v₀ = 1 →
    avgExpect G hE (fun ω ↦ l1Norm (avgWalk G v₀ t ω - vecMean v₀)) ≤ ε}
  let T : ℕ := ⌈4 * gammaParam G * Real.log (Real.sqrt (Fintype.card V : ℝ) * ε⁻¹)⌉₊
  have hT_mem : T ∈ S := fun v₀ hv₀ ↦ l21_ceil_bound hconn hE hε (le_of_eq hv₀)
  have hupper : mixingTimeL21 G hE ε ≤ T := by
    rw [mixingTimeL21_def]; exact Nat.sInf_le hT_mem
  have hmem : mixingTimeL21 G hE ε ∈ S := by
    rw [mixingTimeL21_def]; exact Nat.sInf_mem ⟨T, hT_mem⟩
  obtain ⟨u, hu, hlb⟩ := l21_convergence_lower_witness hconn hE (mixingTimeL21 G hE ε)
  have hpow_le : 1 * (1 - (2 * gammaParam G)⁻¹) ^ (mixingTimeL21 G hE ε) ≤ ε := by
    rw [one_mul]; exact hlb.trans (hmem u hu)
  have hlower := mixing_lower_bound_of_pow_le hg hg1 zero_lt_one hε (mixingTimeL21 G hE ε) hpow_le
  rw [one_mul] at hlower
  exact ⟨hlower, hupper⟩

/-- Corollary `cor: t_12`, `n ≥ 3` form (`eqn: t_12, second formula`). -/
theorem mixingTimeL21_bounds_of_three_le_card [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h3 : 3 ≤ Fintype.card V) (hconn : G.Connected)
    (hE : G.edgeFinset.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    gammaParam G * Real.log ε⁻¹ ≤ (mixingTimeL21 G hE ε : ℝ) ∧
      mixingTimeL21 G hE ε ≤
        ⌈4 * gammaParam G * Real.log (Real.sqrt (Fintype.card V : ℝ) * ε⁻¹)⌉₊ := by
  have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨hl, hu⟩ := mixingTimeL21_bounds hconn hE hε
  refine ⟨?_, hu⟩
  by_cases hlog : Real.log ε⁻¹ ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (gammaParam_pos hconn).le hlog).trans (Nat.cast_nonneg _)
  · push Not at hlog
    have h1 := one_le_gammaParam_of_three_le_card h3 hconn
    calc gammaParam G * Real.log ε⁻¹
        ≤ (2 * gammaParam G - 1) * Real.log ε⁻¹ := by gcongr; linarith
      _ ≤ (mixingTimeL21 G hE ε : ℝ) := hl

/-- Theorem `thm: t_1` (`eqn: t_1, first formula`, with exact integer ceiling `⌈·⌉₊` upper bound):
`(2 γ(G) - 1) log(ε⁻¹) ≤ t_{ε, 1}(G) ≤ ⌈4 γ(G) (log √n + log(ε⁻¹))⌉₊`. -/
theorem mixingTimeL1_bounds [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hE : G.edgeFinset.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    (2 * gammaParam G - 1) * Real.log ε⁻¹ ≤ (mixingTimeL1 G hE ε : ℝ) ∧
      mixingTimeL1 G hE ε ≤
        ⌈4 * gammaParam G * (Real.log (Real.sqrt (Fintype.card V : ℝ)) + Real.log ε⁻¹)⌉₊ := by
  have hg : 0 < gammaParam G := gammaParam_pos hconn
  have hg1 : 1 ≤ 2 * gammaParam G := one_le_two_mul_gammaParam hconn
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card V : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hlog_eq : Real.log (Real.sqrt (Fintype.card V : ℝ) * ε⁻¹) =
      Real.log (Real.sqrt (Fintype.card V : ℝ)) + Real.log ε⁻¹ :=
    Real.log_mul hsqrt_pos.ne' (inv_ne_zero hε.ne')
  have hupper : mixingTimeL1 G hE ε ≤
      ⌈4 * gammaParam G * (Real.log (Real.sqrt (Fintype.card V : ℝ)) + Real.log ε⁻¹)⌉₊ := by
    rw [← hlog_eq]
    exact (mixingTimeL1_le_mixingTimeL21 hconn hE hε).trans (mixingTimeL21_bounds hconn hE hε).2
  let S : Set ℕ := {t : ℕ | ∀ v₀ : V → ℝ, l1Norm v₀ = 1 →
    avgExpect G hE (fun ω ↦ l1Norm (avgWalk G v₀ t ω - vecMean v₀)) ≤ ε}
  let T : ℕ := ⌈4 * gammaParam G * Real.log (Real.sqrt (Fintype.card V : ℝ) * ε⁻¹)⌉₊
  have hT_mem : T ∈ S := fun v₀ hv₀ ↦
    l21_ceil_bound hconn hE hε (by rw [← hv₀]; exact l2Norm_le_l1Norm v₀)
  have hmem : mixingTimeL1 G hE ε ∈ S := by
    rw [mixingTimeL1_def]
    exact Nat.sInf_mem ⟨T, hT_mem⟩
  obtain ⟨u, hunorm, _, hueig⟩ := SimpleGraph.exists_unit_eigenvector_algebraicConnectivity G
  have hu2 : l2Norm u = 1 := by rw [l2Norm_def, l2NormSq_def, hunorm, Real.sqrt_one]
  have hu1_pos : 0 < l1Norm u := by
    have := l2Norm_le_l1Norm u; linarith
  let v₀ : V → ℝ := (l1Norm u)⁻¹ • u
  have hv₀_l1 : l1Norm v₀ = 1 := by
    rw [l1Norm_smul, abs_of_pos (inv_pos.mpr hu1_pos), inv_mul_cancel₀ hu1_pos.ne']
  have hv₀_eig : G.lapMatrix ℝ *ᵥ v₀ = G.algebraicConnectivity • v₀ := by
    dsimp only [v₀]
    rw [Matrix.mulVec_smul, hueig, smul_comm]
  have hlb := expect_l1Norm_ge_of_eigenvector hconn hE hv₀_eig (mixingTimeL1 G hE ε)
  rw [hv₀_l1, mul_one] at hlb
  have hpow_le : 1 * (1 - (2 * gammaParam G)⁻¹) ^ (mixingTimeL1 G hE ε) ≤ ε := by
    rw [one_mul]; exact hlb.trans (hmem v₀ hv₀_l1)
  have hlower := mixing_lower_bound_of_pow_le hg hg1 zero_lt_one hε (mixingTimeL1 G hE ε) hpow_le
  rw [one_mul] at hlower
  exact ⟨hlower, hupper⟩

/-- Theorem `thm: t_12,delocalize` (`eqn: t_12, delocalize`, with exact integer ceiling `⌈·⌉₊`
upper bound): if a unit Fiedler eigenvector `u₂` of `L(G)` is `δ`-delocalized (`δ > 0`), then
`(2 γ(G) - 1) log(δ √n ε⁻¹) ≤ t_{ε, 2 → 1}(G) ≤ ⌈4 γ(G) log(√n ε⁻¹)⌉₊`. -/
theorem mixingTimeL21_bounds_delocalized [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hE : G.edgeFinset.Nonempty) {u₂ : V → ℝ} (hu₂_unit : l2Norm u₂ = 1)
    (hu₂_eig : G.lapMatrix ℝ *ᵥ u₂ = G.algebraicConnectivity • u₂)
    {δ ε : ℝ} (hδ : 0 < δ) (hdeloc : IsDelocalized u₂ δ) (hε : 0 < ε) :
    (2 * gammaParam G - 1) * Real.log (δ * Real.sqrt (Fintype.card V : ℝ) * ε⁻¹) ≤
        (mixingTimeL21 G hE ε : ℝ) ∧
      mixingTimeL21 G hE ε ≤
        ⌈4 * gammaParam G * Real.log (Real.sqrt (Fintype.card V : ℝ) * ε⁻¹)⌉₊ := by
  have hg : 0 < gammaParam G := gammaParam_pos hconn
  have hg1 : 1 ≤ 2 * gammaParam G := one_le_two_mul_gammaParam hconn
  have hrate : 0 ≤ 1 - (2 * gammaParam G)⁻¹ := by
    have : (2 * gammaParam G)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hg1
    linarith
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card V : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hupper := (mixingTimeL21_bounds hconn hE hε).2
  let S : Set ℕ := {t : ℕ | ∀ v₀ : V → ℝ, l2Norm v₀ = 1 →
    avgExpect G hE (fun ω ↦ l1Norm (avgWalk G v₀ t ω - vecMean v₀)) ≤ ε}
  let T : ℕ := ⌈4 * gammaParam G * Real.log (Real.sqrt (Fintype.card V : ℝ) * ε⁻¹)⌉₊
  have hT_mem : T ∈ S := fun v₀ hv₀ ↦ l21_ceil_bound hconn hE hε (le_of_eq hv₀)
  have hmem : mixingTimeL21 G hE ε ∈ S := by
    rw [mixingTimeL21_def]
    exact Nat.sInf_mem ⟨T, hT_mem⟩
  have hdeloc' : δ * Real.sqrt (Fintype.card V : ℝ) ≤ l1Norm u₂ := by
    rw [isDelocalized_def, hu₂_unit, mul_one] at hdeloc
    exact hdeloc
  have hlb := expect_l1Norm_ge_of_eigenvector hconn hE hu₂_eig (mixingTimeL21 G hE ε)
  have hpow_le :
      (δ * Real.sqrt (Fintype.card V : ℝ)) *
          (1 - (2 * gammaParam G)⁻¹) ^ (mixingTimeL21 G hE ε) ≤ ε := by
    calc (δ * Real.sqrt (Fintype.card V : ℝ)) *
            (1 - (2 * gammaParam G)⁻¹) ^ (mixingTimeL21 G hE ε)
        ≤ l1Norm u₂ * (1 - (2 * gammaParam G)⁻¹) ^ (mixingTimeL21 G hE ε) :=
          mul_le_mul_of_nonneg_right hdeloc' (pow_nonneg hrate _)
      _ = (1 - (2 * gammaParam G)⁻¹) ^ (mixingTimeL21 G hE ε) * l1Norm u₂ := mul_comm _ _
      _ ≤ avgExpect G hE (fun ω ↦ l1Norm (avgWalk G u₂ (mixingTimeL21 G hE ε) ω - vecMean u₂)) :=
          hlb
      _ ≤ ε := hmem u₂ hu₂_unit
  have hlower := mixing_lower_bound_of_pow_le hg hg1 (mul_pos hδ hsqrt_pos) hε
    (mixingTimeL21 G hE ε) hpow_le
  exact ⟨hlower, hupper⟩

/-- Theorem `thm: t_12,delocalize`, `n ≥ 3` form (`eqn: t_12, delocalize, second formula`). -/
theorem mixingTimeL21_bounds_delocalized_of_three_le_card [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h3 : 3 ≤ Fintype.card V) (hconn : G.Connected)
    (hE : G.edgeFinset.Nonempty) {u₂ : V → ℝ} (hu₂_unit : l2Norm u₂ = 1)
    (hu₂_eig : G.lapMatrix ℝ *ᵥ u₂ = G.algebraicConnectivity • u₂)
    {δ ε : ℝ} (hδ : 0 < δ) (hdeloc : IsDelocalized u₂ δ) (hε : 0 < ε) :
    gammaParam G * Real.log (δ * Real.sqrt (Fintype.card V : ℝ) * ε⁻¹) ≤
        (mixingTimeL21 G hE ε : ℝ) ∧
      mixingTimeL21 G hE ε ≤
        ⌈4 * gammaParam G * Real.log (Real.sqrt (Fintype.card V : ℝ) * ε⁻¹)⌉₊ := by
  have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨hl, hu⟩ := mixingTimeL21_bounds_delocalized hconn hE hu₂_unit hu₂_eig hδ hdeloc hε
  refine ⟨?_, hu⟩
  by_cases hlog : Real.log (δ * Real.sqrt (Fintype.card V : ℝ) * ε⁻¹) ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (gammaParam_pos hconn).le hlog).trans (Nat.cast_nonneg _)
  · push Not at hlog
    have h1 := one_le_gammaParam_of_three_le_card h3 hconn
    calc gammaParam G * Real.log (δ * Real.sqrt (Fintype.card V : ℝ) * ε⁻¹)
        ≤ (2 * gammaParam G - 1) * Real.log (δ * Real.sqrt (Fintype.card V : ℝ) * ε⁻¹) := by
          gcongr; linarith
      _ ≤ (mixingTimeL21 G hE ε : ℝ) := hl

end

end Papers.arxiv_2205_04535
