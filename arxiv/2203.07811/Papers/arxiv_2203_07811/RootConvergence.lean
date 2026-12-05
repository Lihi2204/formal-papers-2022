module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre Ran, Michal Wojtylak, "Global
   properties of eigenvalues of parametric rank one perturbations for unstructured and
   structured matrices II", arXiv:2203.07811, https://arxiv.org/abs/2203.07811. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07811.Preliminaries
public import Papers.arxiv_2203_07811.PuiseuxInftyBranch
public import Papers.arxiv_2203_07811.PuiseuxInfty
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Order.Filter.Tendsto
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic

/-!
# Convergence of Finite Eigenvalues to Roots of the Perturbation Polynomial

This module formalizes the global root splitting of `minpoly ℂ A - C τ * perturbPoly A u v` and
`(perturbMatrix A u v τ).charpoly` as `‖τ‖ → ∞` when `κ < (minpoly ℂ A).natDegree` is the
minimal index with `v* A^κ u ≠ 0`: `deg(m_A) - κ - 1` eigenvalues converge to the roots of
`perturbPoly A u v` (preserving algebraic multiplicities) while the remaining `κ + 1` eigenvalues
diverge to `∞`.

## Main declarations

- `Papers.arxiv_2203_07811.tendsto_eigenvalues_roots_perturbPoly`:
  complete root decomposition of `minpoly ℂ A - C τ * perturbPoly A u v` and
  `(perturbMatrix A u v τ).charpoly` into convergent branches `μ i τ → α i` and diverging
  Puiseux branches `lam j τ → ∞`.
- `Papers.arxiv_2203_07811.eventually_countP_roots_minpoly_sub_ball`,
  `Papers.arxiv_2203_07811.eventually_countP_roots_perturbMatrix_ball`:
  multiplicity preservation for eigenvalues converging to each isolated root `ζ` of
  `perturbPoly A u v` outside `spectrum ℂ A`.

## Source correspondence

Corresponds to Theorem 1(ii) in Section 2 of
`Erratum_2021_12_13_arXiv_version.tex` (arXiv:2203.07811).

## Formalization Notes

None.
-/

@[expose] public section

open Complex Polynomial Filter Metric Topology
open scoped Matrix NNReal Real

namespace Papers.arxiv_2203_07811

section RootConvergence

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma list_ofFn_add {α : Type*} {m k : ℕ} (f : Fin (m + k) → α) :
    List.ofFn f =
      List.ofFn (fun i : Fin m ↦ f (Fin.castAdd k i)) ++
        List.ofFn (fun j : Fin k ↦ f (Fin.natAdd m j)) := by
  refine List.ext_getElem (by simp) fun idx h1 h2 ↦ ?_
  simp only [List.length_ofFn] at h1
  by_cases hlt : idx < m
  · rw [List.getElem_append_left (by simp [hlt])]
    simp [Fin.castAdd]
  · have hge : m ≤ idx := Nat.le_of_not_lt hlt
    rw [List.getElem_append_right (by simp [hge])]
    simp only [List.getElem_ofFn, List.length_ofFn, Fin.natAdd]
    congr 1
    ext
    simp [Nat.add_sub_cancel' hge]

private lemma multiset_coe_list_ofFn_equiv {α : Type*} {k : ℕ} (e : Fin k ≃ Fin k)
    (f : Fin k → α) :
    (List.ofFn (fun j ↦ f (e j)) : Multiset α) = (List.ofFn f : Multiset α) := by
  have he : Finset.univ.val.map e = Finset.univ.val :=
    congrArg Finset.val (Finset.map_univ_equiv e)
  calc (List.ofFn (fun j ↦ f (e j)) : Multiset α)
      = Finset.univ.val.map (fun j ↦ f (e j)) := (Fin.univ_val_map _).symm
    _ = (Finset.univ.val.map e).map f := (Multiset.map_map f e Finset.univ.val).symm
    _ = Finset.univ.val.map f := by rw [he]
    _ = (List.ofFn f : Multiset α) := Fin.univ_val_map f

private lemma sum_poly_coeff {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]

private lemma rev_poly_eval {d : ℕ} {F : ℂ[X]} (hF : F.natDegree ≤ d) {w : ℂ} (hw : w ≠ 0) :
    (∑ j ∈ Finset.range (d + 1), Polynomial.C (F.coeff (d - j)) * X ^ j).eval w =
      w ^ d * F.eval w⁻¹ := by
  rw [Polynomial.eval_finsetSum]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hF), Finset.mul_sum]
  refine Finset.sum_bij (fun j _ ↦ d - j)
    (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
    (fun j₁ hj₁ j₂ hj₂ heq ↦ by
      have h1 := Finset.mem_range.mp hj₁
      have h2 := Finset.mem_range.mp hj₂
      omega)
    (fun i hi ↦ ⟨d - i, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega), by
      have := Finset.mem_range.mp hi; omega⟩)
    (fun j hj ↦ ?_)
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [inv_pow, mul_left_comm, ← pow_sub₀ w hw (Nat.sub_le d j), Nat.sub_sub_self hjd]

private lemma exists_roots_matching_perturbPoly_of_pos
    (A : Matrix n n ℂ) (u v : n → ℂ) (κ : ℕ)
    (hκ : κ < (minpoly ℂ A).natDegree)
    (hzero : ∀ j : ℕ, j < κ → dotProduct (star v) ((A ^ j) *ᵥ u) = 0)
    (hne : dotProduct (star v) ((A ^ κ) *ᵥ u) ≠ 0)
    (lam : Fin (κ + 1) → ℂ → ℂ) (R₁ : ℝ)
    (hlam_div : ∀ j : Fin (κ + 1),
      Filter.Tendsto (fun τ ↦ ‖lam j τ‖) (Bornology.cobounded ℂ) atTop)
    (hlam_spec : ∀ τ : ℂ, R₁ < ‖τ‖ →
      (∀ j, lam j τ ∈ spectrum ℂ (perturbMatrix A u v τ) \ spectrum ℂ A) ∧
      Pairwise (fun j₁ j₂ ↦ lam j₁ τ ≠ lam j₂ τ))
    (α : Fin ((minpoly ℂ A).natDegree - κ - 1) → ℂ)
    (hα_eq : perturbPoly A u v =
      Polynomial.C (perturbPoly A u v).leadingCoeff * ∏ i, (X - Polynomial.C (α i)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R > (0 : ℝ), ∀ τ : ℂ, R < ‖τ‖ →
      ∃ μ : Fin ((minpoly ℂ A).natDegree - κ - 1) → ℂ,
        (∀ i, ‖μ i - α i‖ < ε) ∧
        (minpoly ℂ A - Polynomial.C τ * perturbPoly A u v).roots =
          (List.ofFn μ : Multiset ℂ) + (List.ofFn (fun j ↦ lam j τ) : Multiset ℂ) := by
  classical
  let p := perturbPoly A u v
  let m := minpoly ℂ A
  let d := m.natDegree
  let k := κ + 1
  let m₀ := d - κ - 1
  obtain ⟨hp_ne, hp_deg, _⟩ := natDegree_perturbPoly_eq A u v κ hκ hzero hne
  have hm₀_add : m₀ + k = d := by dsimp [m₀, k, d, m]; omega
  have hm_monic : m.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral A)
  -- Pick shift center `c : ℂ` outside the roots of `p`
  have hnot_sub : ¬ ((Set.univ : Set ℂ) ⊆ (p.roots.toFinset : Set ℂ)) :=
    fun hsub ↦ Set.infinite_univ (p.roots.toFinset.finite_toSet.subset hsub)
  obtain ⟨c, _, hc_not⟩ := Set.not_subset.mp hnot_sub
  have hc_p : p.eval c ≠ 0 := by
    intro hp0
    exact hc_not (Multiset.mem_toFinset.mpr ((mem_roots hp_ne).mpr hp0))
  have hα_ne_c : ∀ i : Fin m₀, α i - c ≠ 0 := by
    intro i h0
    have hαc : α i = c := sub_eq_zero.mp h0
    have hpc : p.eval c = 0 := by
      change (perturbPoly A u v).eval c = 0
      rw [hα_eq, eval_mul, eval_C, eval_prod]
      exact mul_eq_zero_of_right _
        (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hαc]))
    exact hc_p hpc
  -- Shifted polynomials `P₀(w) = p(w + c)` and `M₀(w) = m(w + c)`
  let P₀ : ℂ[X] := p.comp (X + Polynomial.C c)
  let M₀ : ℂ[X] := m.comp (X + Polynomial.C c)
  have hP₀_deg : P₀.natDegree = m₀ := by
    change (p.comp (X + Polynomial.C c)).natDegree = m₀
    rw [natDegree_comp, natDegree_X_add_C, mul_one, hp_deg]
  have hM₀_deg : M₀.natDegree = d := by
    change (m.comp (X + Polynomial.C c)).natDegree = d
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  have hM₀_monic : M₀.Monic := hm_monic.comp_X_add_C c
  have hP₀_eval0 : P₀.eval 0 = p.eval c := by simp [P₀]
  have hP₀_coeff0 : P₀.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hP₀_eval0]
    exact hc_p
  -- Reversed family `R s = rev_d (P₀ - C s * M₀)` of constant degree `d` near `s = 0`
  let Rpoly : ℂ → ℂ[X] := fun s ↦
    ∑ j ∈ Finset.range (d + 1), Polynomial.C (P₀.coeff (d - j) - s * M₀.coeff (d - j)) * X ^ j
  have hR_coeff : ∀ (s : ℂ) (j : ℕ), j ≤ d →
      (Rpoly s).coeff j = P₀.coeff (d - j) - s * M₀.coeff (d - j) := by
    intro s j hj
    dsimp only [Rpoly]
    rw [sum_poly_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (Finset.range (d + 1)) j _]
    simp [Nat.lt_succ_of_le hj]
  have hR_natDeg_le : ∀ s : ℂ, (Rpoly s).natDegree ≤ d := by
    intro s
    refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
    dsimp only [Rpoly]
    rw [sum_poly_coeff]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [coeff_C_mul_X_pow, ite_eq_right_iff]
    intro hij
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    omega
  have hR_coeff_d : ∀ s : ℂ, (Rpoly s).coeff d = P₀.coeff 0 - s * M₀.coeff 0 := by
    intro s
    rw [hR_coeff s d le_rfl, Nat.sub_self]
  have hR_deg : ∀ᶠ s in 𝓝 (0 : ℂ), (Rpoly s).degree = d := by
    have hcont : ContinuousAt (fun s : ℂ ↦ P₀.coeff 0 - s * M₀.coeff 0) 0 := by fun_prop
    have hne0 : (fun s : ℂ ↦ P₀.coeff 0 - s * M₀.coeff 0) 0 ≠ 0 := by
      simpa using hP₀_coeff0
    filter_upwards [hcont.eventually_ne hne0] with s hs
    have hcd : (Rpoly s).coeff d ≠ 0 := by simpa [hR_coeff_d s] using hs
    have hnd : (Rpoly s).natDegree = d := natDegree_eq_of_le_of_coeff_ne_zero (hR_natDeg_le s) hcd
    have hne_s : Rpoly s ≠ 0 := fun h0 ↦ hcd (by simp [h0])
    rw [degree_eq_natDegree hne_s, hnd]
  have hR_cont : ∀ i ≤ d, ContinuousAt (fun s : ℂ ↦ (Rpoly s).coeff i) 0 := by
    intro i hi
    have heq : (fun s : ℂ ↦ (Rpoly s).coeff i) =
        fun s : ℂ ↦ P₀.coeff (d - i) - s * M₀.coeff (d - i) :=
      funext fun s ↦ hR_coeff s i hi
    rw [heq]
    fun_prop
  -- Exact factorization of `Rpoly 0`
  let α₀ : Fin d → ℂ := fun q ↦
    if hq : (q : ℕ) < m₀ then (α ⟨q, hq⟩ - c)⁻¹ else 0
  have hR0_eq : Rpoly 0 = Polynomial.C (P₀.eval 0) * ∏ q : Fin d, (X - Polynomial.C (α₀ q)) := by
    let Q₀ : ℂ[X] := Polynomial.C (P₀.eval 0) * ∏ q : Fin d, (X - Polynomial.C (α₀ q))
    have hinf : Set.Infinite {w : ℂ | (Rpoly 0).eval w = Q₀.eval w} := by
      refine (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).mono fun w hw ↦ ?_
      have hne0 : w ≠ 0 := hw.2
      have hR0_sum : Rpoly 0 =
          ∑ j ∈ Finset.range (d + 1), Polynomial.C (P₀.coeff (d - j)) * X ^ j := by
        dsimp only [Rpoly]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp
      have hP₀_le : P₀.natDegree ≤ d := by dsimp [m₀, d, m] at *; omega
      rw [Set.mem_ofPred_eq, hR0_sum, rev_poly_eval hP₀_le hne0]
      have hP₀_w : P₀.eval w⁻¹ = p.leadingCoeff * ∏ i : Fin m₀, (w⁻¹ - (α i - c)) := by
        change (p.comp (X + Polynomial.C c)).eval w⁻¹ = _
        rw [eval_comp, eval_add, eval_X, eval_C]
        change (perturbPoly A u v).eval (w⁻¹ + c) = _
        rw [hα_eq, eval_mul, eval_C, eval_prod]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp only [eval_sub, eval_X, eval_C]
        ring
      have hP₀_0 : P₀.eval 0 = p.leadingCoeff * ∏ i : Fin m₀, (-(α i - c)) := by
        rw [hP₀_eval0]
        change (perturbPoly A u v).eval c = _
        rw [hα_eq, eval_mul, eval_C, eval_prod]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp only [eval_sub, eval_X, eval_C]
        ring
      have hprod_split : (∏ q : Fin d, (w - α₀ q)) =
          w ^ k * ∏ i : Fin m₀, (w - (α i - c)⁻¹) := by
        have hcast : (∏ q : Fin d, (w - α₀ q)) =
            ∏ q : Fin (m₀ + k), (w - α₀ (Fin.cast hm₀_add q)) :=
          (Fintype.prod_equiv (Fin.castOrderIso hm₀_add).toEquiv _ _ fun _ ↦ rfl).symm
        rw [hcast, Fin.prod_univ_add]
        have hleft : (∏ i : Fin m₀, (w - α₀ (Fin.cast hm₀_add (Fin.castAdd k i)))) =
            ∏ i : Fin m₀, (w - (α i - c)⁻¹) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp [α₀, i.isLt]
        have hright : (∏ j : Fin k, (w - α₀ (Fin.cast hm₀_add (Fin.natAdd m₀ j)))) = w ^ k := by
          have hterm : ∀ j : Fin k, w - α₀ (Fin.cast hm₀_add (Fin.natAdd m₀ j)) = w := by
            intro j
            have hnot : ¬ (m₀ + (j : ℕ) < m₀) := by omega
            simp [α₀, hnot]
          simp [Finset.prod_congr rfl fun j _ ↦ hterm j]
        rw [hleft, hright, mul_comm]
      simp only [Q₀, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
      rw [hprod_split, hP₀_w, hP₀_0]
      have hwd : w ^ d = w ^ k * w ^ m₀ := by rw [← pow_add, add_comm k m₀, hm₀_add]
      have hprod_m₀ : w ^ m₀ * (∏ i : Fin m₀, (w⁻¹ - (α i - c))) =
          (∏ i : Fin m₀, (-(α i - c))) * ∏ i : Fin m₀, (w - (α i - c)⁻¹) := by
        have hwm₀ : w ^ m₀ = ∏ _ : Fin m₀, w := by simp
        rw [hwm₀, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hαi := hα_ne_c i
        field_simp
        ring
      calc w ^ d * (p.leadingCoeff * ∏ i : Fin m₀, (w⁻¹ - (α i - c)))
          = w ^ k * p.leadingCoeff * (w ^ m₀ * ∏ i : Fin m₀, (w⁻¹ - (α i - c))) := by
              rw [hwd]; ring
        _ = w ^ k * p.leadingCoeff *
              ((∏ i : Fin m₀, (-(α i - c))) * ∏ i : Fin m₀, (w - (α i - c)⁻¹)) := by
              rw [hprod_m₀]
        _ = p.leadingCoeff * (∏ i : Fin m₀, (-(α i - c))) *
              (w ^ k * ∏ i : Fin m₀, (w - (α i - c)⁻¹)) := by ring
    exact eq_of_infinite_eval_eq (Rpoly 0) Q₀ hinf
  -- Choose `η > 0` controlling both `c + w⁻¹ ≈ α i` and divergence `‖c + w⁻¹‖ > B_α`
  let B_α : ℝ := (∑ i : Fin m₀, ‖α i‖) + ε + ‖c‖ + 1
  have hB_pos : 0 < B_α := by positivity
  have hcont_inv : ∀ i : Fin m₀, ∃ δ > (0 : ℝ), ∀ w : ℂ,
      ‖w - (α i - c)⁻¹‖ < δ → ‖(c + w⁻¹) - α i‖ < ε := by
    intro i
    have hwi : (α i - c)⁻¹ ≠ 0 := inv_ne_zero (hα_ne_c i)
    have hca : ContinuousAt (fun w : ℂ ↦ c + w⁻¹) (α i - c)⁻¹ :=
      continuousAt_const.add (continuousAt_inv₀ hwi)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hca ε hε
    refine ⟨δ, hδ, fun w hw ↦ ?_⟩
    have hval : c + ((α i - c)⁻¹)⁻¹ = α i := by
      rw [inv_inv]
      ring
    simpa [dist_eq_norm, hval] using hball (by simpa [dist_eq_norm] using hw)
  choose δ_fn hδ_pos hδ_bd using hcont_inv
  let S_η : Finset ℝ := insert (B_α⁻¹ / 2)
    (Finset.univ.image fun i : Fin m₀ ↦ min (‖(α i - c)⁻¹‖ / 2) (δ_fn i))
  have hS_ne : S_η.Nonempty := Finset.insert_nonempty _ _
  let η : ℝ := S_η.min' hS_ne
  have hη_pos : 0 < η := by
    dsimp only [η]
    rw [Finset.lt_min'_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx_img
    · positivity
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx_img
      exact lt_min (half_pos (norm_pos_iff.mpr (inv_ne_zero (hα_ne_c i)))) (hδ_pos i)
  have hη_B : η ≤ B_α⁻¹ / 2 := Finset.min'_le S_η _ (Finset.mem_insert_self _ _)
  have hη_i : ∀ i : Fin m₀, η ≤ min (‖(α i - c)⁻¹‖ / 2) (δ_fn i) := fun i ↦
    Finset.min'_le S_η _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  -- Apply continuity of roots to `Rpoly` at `0`
  have hev_R := Polynomial.eventually_exists_C_mul_prod_X_sub_C_norm_sub_lt hR_cont hR_deg hη_pos
  have hev_inv : ∀ᶠ τ : ℂ in Bornology.cobounded ℂ,
      ∃ a b : Fin d → ℂ,
        Rpoly 0 = Polynomial.C (Rpoly 0).leadingCoeff * ∏ q, (X - Polynomial.C (a q)) ∧
        Rpoly τ⁻¹ = Polynomial.C (Rpoly τ⁻¹).leadingCoeff * ∏ q, (X - Polynomial.C (b q)) ∧
        ∀ q, ‖a q - b q‖ < η :=
    tendsto_inv₀_cobounded.eventually hev_R
  have hev_lam_large : ∀ᶠ τ : ℂ in Bornology.cobounded ℂ,
      ∀ j : Fin k, B_α < ‖lam j τ‖ :=
    eventually_all.mpr fun j ↦ (hlam_div j).eventually_gt_atTop B_α
  have hev_comb := (hev_inv.and hev_lam_large).and
    (eventually_cobounded_le_norm (max 1 (max R₁ (‖m.eval c‖ / ‖p.eval c‖)) + 1))
  obtain ⟨R, _, hR_ball⟩ := (atTop_basis_Ioi.cobounded_of_norm (E := ℂ)).eventually_iff.mp hev_comb
  refine ⟨max R 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun τ hτ_gt ↦ ?_⟩
  have hτ_gt_R : R < ‖τ‖ := lt_of_le_of_lt (le_max_left _ _) hτ_gt
  have hτ_prop := hR_ball hτ_gt_R
  obtain ⟨⟨⟨a, b, ha_eq, hb_eq, hab⟩, hlam_B⟩, hτ_ge⟩ := hτ_prop
  have hτ_ne : τ ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hτ_gt.le))
  have hτ_R₁ : R₁ < ‖τ‖ := by
    have h1 : R₁ ≤ max 1 (max R₁ (‖m.eval c‖ / ‖p.eval c‖)) :=
      le_max_of_le_right (le_max_left R₁ (‖m.eval c‖ / ‖p.eval c‖))
    linarith
  have hFc_ne : (m - Polynomial.C τ * p).eval c ≠ 0 := by
    have h1 : ‖m.eval c‖ / ‖p.eval c‖ ≤ max 1 (max R₁ (‖m.eval c‖ / ‖p.eval c‖)) :=
      le_max_of_le_right (le_max_right R₁ (‖m.eval c‖ / ‖p.eval c‖))
    have hτ_div : ‖m.eval c‖ / ‖p.eval c‖ < ‖τ‖ := by linarith
    have hmul_lt : ‖m.eval c‖ < ‖τ‖ * ‖p.eval c‖ :=
      (div_lt_iff₀ (norm_pos_iff.mpr hc_p)).mp hτ_div
    have hmul_lt' : ‖m.eval c‖ < ‖τ * p.eval c‖ := by rwa [norm_mul]
    intro h0
    simp only [eval_sub, eval_mul, eval_C, sub_eq_zero] at h0
    rw [h0] at hmul_lt'
    exact lt_irrefl _ hmul_lt'
  -- Relate `a` to `α₀` via `Sym.ofFn_eq_ofFn_iff`
  have hR0_ne : Rpoly 0 ≠ 0 := by
    intro h0
    have hcd := hR_coeff_d 0
    rw [h0] at hcd
    simp at hcd
    exact hP₀_coeff0 hcd.symm
  have ha_roots : (List.ofFn a : Multiset ℂ) = (List.ofFn α₀ : Multiset ℂ) := by
    have ha_r := roots_eq_map_of_eq_C_mul_prod_X_sub_C hR0_ne ha_eq
    have hP₀_eval0_ne : P₀.eval 0 ≠ 0 := by rwa [hP₀_eval0]
    have hα₀_r : (Rpoly 0).roots = Finset.univ.val.map α₀ := by
      rw [hR0_eq]
      exact roots_C_mul_prod_X_sub_C Finset.univ α₀ hP₀_eval0_ne
    have h1 : (List.ofFn a : Multiset ℂ) = Finset.univ.val.map a :=
      (Fin.univ_val_map a).symm
    have h2 : (List.ofFn α₀ : Multiset ℂ) = Finset.univ.val.map α₀ :=
      (Fin.univ_val_map α₀).symm
    rw [h1, h2]
    exact ha_r.symm.trans hα₀_r
  obtain ⟨σ, hσ⟩ :=
    Sym.ofFn_eq_ofFn_iff.mp (Sym.coe_injective (by simpa [Sym.coe_ofFn] using ha_roots))
  have hσ_app : ∀ q : Fin d, a (σ q) = α₀ q := fun q ↦ congrFun hσ q
  -- Factor `F_τ = m - C τ * p` using `b`
  let F_τ : ℂ[X] := m - Polynomial.C τ * p
  have hFτ_natDeg : F_τ.natDegree = d := by
    refine natDegree_sub_eq_left_of_natDegree_lt ?_
    calc (Polynomial.C τ * p).natDegree ≤ p.natDegree := natDegree_C_mul_le τ p
      _ = m₀ := hp_deg
      _ < d := by dsimp [m₀, d, m]; omega
  have hFτ_lead : F_τ.leadingCoeff = 1 := by
    have hm_deg_nat : m.degree = (d : WithBot ℕ) :=
      Polynomial.degree_eq_natDegree hm_monic.ne_zero
    rw [← hm_monic.leadingCoeff]
    refine leadingCoeff_sub_of_degree_lt ?_
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
    rw [hm_deg_nat]
    refine Nat.cast_lt.mpr ?_
    calc (Polynomial.C τ * p).natDegree ≤ p.natDegree := natDegree_C_mul_le τ p
      _ = m₀ := hp_deg
      _ < d := by dsimp [m₀, d, m]; omega
  have hRτ_eval0 : (Rpoly τ⁻¹).eval 0 = -τ⁻¹ := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    dsimp only [Rpoly]
    rw [sum_poly_coeff]
    have h0_mem : 0 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.succ_pos d)
    rw [Finset.sum_eq_single 0]
    · simp only [Nat.sub_zero, pow_zero, mul_one, coeff_C_zero]
      have hP₀_d : P₀.coeff d = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have hM₀_d : M₀.coeff d = 1 := by
        rw [← hM₀_deg, ← leadingCoeff, hM₀_monic.leadingCoeff]
      rw [hP₀_d, hM₀_d]
      ring
    · intro j _ hj0
      rw [coeff_C_mul_X_pow, ite_eq_right_iff]
      intro h
      exact (hj0 h.symm).elim
    · intro hnot
      exact (hnot h0_mem).elim
  have hb_ne : ∀ q : Fin d, b q ≠ 0 := by
    intro q hbq0
    have h0 : (Rpoly τ⁻¹).eval 0 = 0 := by
      rw [hb_eq, eval_mul, eval_C, eval_prod]
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hbq0]))
    rw [hRτ_eval0] at h0
    exact (neg_ne_zero.mpr (inv_ne_zero hτ_ne)) h0
  have hFτ_eq : F_τ = ∏ q : Fin d, (X - Polynomial.C (c + (b (σ q))⁻¹)) := by
    let G_τ : ℂ[X] := ∏ q : Fin d, (X - Polynomial.C (c + (b (σ q))⁻¹))
    have hinf : Set.Infinite {z : ℂ | F_τ.eval z = G_τ.eval z} := by
      refine (Set.infinite_univ.sdiff (Set.finite_singleton c)).mono fun z hz ↦ ?_
      have hzc : z - c ≠ 0 := sub_ne_zero.mpr hz.2
      have hw_ne : (z - c)⁻¹ ≠ 0 := inv_ne_zero hzc
      let F_s : ℂ[X] := P₀ - Polynomial.C τ⁻¹ * M₀
      have hFs_deg : F_s.natDegree ≤ d := by
        refine le_trans (natDegree_sub_le _ _) (max_le (by omega) ?_)
        exact le_trans (natDegree_C_mul_le _ _) (by rw [hM₀_deg])
      have hRτ_sum : Rpoly τ⁻¹ =
          ∑ j ∈ Finset.range (d + 1), Polynomial.C (F_s.coeff (d - j)) * X ^ j := by
        dsimp only [Rpoly, F_s]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [coeff_sub, coeff_C_mul]
      have hRτ_val : (Rpoly τ⁻¹).eval (z - c)⁻¹ =
          (z - c)⁻¹ ^ d * (-τ⁻¹ * F_τ.eval z) := by
        rw [hRτ_sum, rev_poly_eval hFs_deg hw_ne, inv_inv]
        congr 1
        simp only [F_s, F_τ, eval_sub, eval_mul, eval_C, P₀, M₀, eval_comp, eval_add, eval_X]
        have hzc_add : z - c + c = z := sub_add_cancel z c
        rw [hzc_add]
        field_simp [hτ_ne]
        ring
      have hRτ_prod : (Rpoly τ⁻¹).eval (z - c)⁻¹ =
          (Rpoly τ⁻¹).leadingCoeff * ∏ q : Fin d, ((z - c)⁻¹ - b (σ q)) := by
        nth_rw 1 [hb_eq]
        rw [eval_mul, eval_C, eval_prod]
        simp only [eval_sub, eval_X, eval_C]
        congr 1
        exact (Fintype.prod_equiv σ _ _ fun _ ↦ rfl).symm
      have hlead_prod : -τ * (Rpoly τ⁻¹).leadingCoeff * (∏ q : Fin d, (-b (σ q))) = 1 := by
        have h0 : (Rpoly τ⁻¹).eval 0 =
            (Rpoly τ⁻¹).leadingCoeff * ∏ q : Fin d, (-b (σ q)) := by
          nth_rw 1 [hb_eq]
          rw [eval_mul, eval_C, eval_prod]
          simp only [eval_sub, eval_X, eval_C, zero_sub]
          congr 1
          exact (Fintype.prod_equiv σ _ _ fun _ ↦ rfl).symm
        rw [mul_assoc (-τ), ← h0, hRτ_eval0]
        field_simp [hτ_ne]
      have hFτ_val : F_τ.eval z =
          -τ * (z - c) ^ d * ((Rpoly τ⁻¹).leadingCoeff * ∏ q : Fin d, ((z - c)⁻¹ - b (σ q))) := by
        rw [← hRτ_prod, hRτ_val, inv_pow]
        field_simp [hτ_ne, hzc]
      have hprod_z : (z - c) ^ d * (∏ q : Fin d, ((z - c)⁻¹ - b (σ q))) =
          (∏ q : Fin d, (-b (σ q))) * ∏ q : Fin d, (z - (c + (b (σ q))⁻¹)) := by
        have hzd : (z - c) ^ d = ∏ _ : Fin d, (z - c) := by simp
        rw [hzd, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun q _ ↦ ?_
        have hbq := hb_ne (σ q)
        field_simp [hzc, hbq]
        ring
      rw [Set.mem_ofPred_eq]
      simp only [G_τ, eval_prod, eval_sub, eval_X, eval_C]
      calc F_τ.eval z
          = -τ * (Rpoly τ⁻¹).leadingCoeff *
              ((z - c) ^ d * ∏ q : Fin d, ((z - c)⁻¹ - b (σ q))) := by
                rw [hFτ_val]; ring
        _ = (-τ * (Rpoly τ⁻¹).leadingCoeff * ∏ q : Fin d, (-b (σ q))) *
              ∏ q : Fin d, (z - (c + (b (σ q))⁻¹)) := by
                rw [hprod_z]; ring
        _ = ∏ q : Fin d, (z - (c + (b (σ q))⁻¹)) := by rw [hlead_prod, one_mul]
    exact eq_of_infinite_eval_eq F_τ G_τ hinf
  have hFτ_ne : F_τ ≠ 0 := by
    intro h0
    apply hFc_ne
    change F_τ.eval c = 0
    rw [h0, eval_zero]
  have hFτ_roots : F_τ.roots = (List.ofFn (fun q : Fin d ↦ c + (b (σ q))⁻¹) : Multiset ℂ) := by
    have h1 := roots_eq_map_of_eq_C_mul_prod_X_sub_C hFτ_ne
      (by rw [hFτ_lead, C_1, one_mul, hFτ_eq])
    have h2 : (List.ofFn (fun q : Fin d ↦ c + (b (σ q))⁻¹) : Multiset ℂ) =
        Finset.univ.val.map (fun q : Fin d ↦ c + (b (σ q))⁻¹) :=
      (Fin.univ_val_map _).symm
    rw [h2]
    exact h1
  -- Split `Fin d` into convergent roots `μ` (`Fin m₀`) and diverging roots `lam'` (`Fin k`)
  let μ : Fin m₀ → ℂ := fun i ↦ c + (b (σ ⟨i.1, by omega⟩))⁻¹
  let lam' : Fin k → ℂ := fun j ↦ c + (b (σ ⟨m₀ + j.1, by omega⟩))⁻¹
  have hμ_bd : ∀ i : Fin m₀, ‖μ i - α i‖ < ε := by
    intro i
    let q : Fin d := ⟨i.1, by omega⟩
    have hlt := hab (σ q)
    rw [hσ_app q] at hlt
    have hq_lt : (q : ℕ) < m₀ := i.isLt
    have haq : α₀ q = (α i - c)⁻¹ := by simp [α₀, q, hq_lt]
    rw [haq] at hlt
    have hlt' : ‖b (σ q) - (α i - c)⁻¹‖ < δ_fn i :=
      lt_of_lt_of_le (by simpa [norm_sub_rev] using hlt)
        (le_trans (hη_i i) (min_le_right _ _))
    exact hδ_bd i (b (σ q)) hlt'
  have hsplit_roots : F_τ.roots = (List.ofFn μ : Multiset ℂ) + (List.ofFn lam' : Multiset ℂ) := by
    have hcast : (List.ofFn (fun q : Fin d ↦ c + (b (σ q))⁻¹) : Multiset ℂ) =
        (List.ofFn (fun q : Fin (m₀ + k) ↦
          c + (b (σ (Fin.cast hm₀_add q)))⁻¹) : Multiset ℂ) := by
      have h1 : (List.ofFn (fun q : Fin d ↦ c + (b (σ q))⁻¹) : Multiset ℂ) =
          Finset.univ.val.map (fun q : Fin d ↦ c + (b (σ q))⁻¹) :=
        (Fin.univ_val_map _).symm
      have h2 : (List.ofFn (fun q : Fin (m₀ + k) ↦
          c + (b (σ (Fin.cast hm₀_add q)))⁻¹) : Multiset ℂ) =
          Finset.univ.val.map (fun q : Fin (m₀ + k) ↦
            c + (b (σ (Fin.cast hm₀_add q)))⁻¹) :=
        (Fin.univ_val_map _).symm
      rw [h1, h2]
      have he : Finset.univ.val.map (Fin.cast hm₀_add) = (Finset.univ : Finset (Fin d)).val :=
        congrArg Finset.val (Finset.map_univ_equiv (Fin.castOrderIso hm₀_add).toEquiv)
      rw [← he, Multiset.map_map]
      rfl
    rw [hFτ_roots, hcast, list_ofFn_add, Multiset.coe_add]
    congr 1
  -- Match `lam'` with `lam · τ`
  have hlam_mem : ∀ j : Fin k, lam j τ ∈ F_τ.roots := by
    intro j
    obtain ⟨hspecj, hnotAj⟩ := (hlam_spec τ hτ_R₁).1 j
    rw [mem_roots hFτ_ne, IsRoot.def]
    have hchar : (perturbMatrix A u v τ).charpoly.eval (lam j τ) = 0 :=
      (mem_spectrum_iff_isRoot_charpoly _ _).mp hspecj
    rw [charpoly_perturbMatrix, eval_mul] at hchar
    have hcof_ne : (charpolyCofactor A).eval (lam j τ) ≠ 0 := by
      intro hcof0
      have hA0 : A.charpoly.eval (lam j τ) = 0 := by
        rw [charpoly_eq_charpolyCofactor_mul_minpoly, eval_mul, hcof0, zero_mul]
      exact hnotAj ((mem_spectrum_iff_isRoot_charpoly A (lam j τ)).mpr hA0)
    exact (mul_eq_zero.mp hchar).resolve_left hcof_ne
  have hlam_in_lam' : ∀ j : Fin k, ∃ r : Fin k, lam' r = lam j τ := by
    intro j
    have hmem := hlam_mem j
    rw [hsplit_roots, Multiset.mem_add, Multiset.mem_coe, Multiset.mem_coe,
      List.mem_ofFn, List.mem_ofFn] at hmem
    rcases hmem with hmem_μ | hmem_lam'
    · obtain ⟨i, hi⟩ := hmem_μ
      have hsum_ge : ‖α i‖ ≤ ∑ i' : Fin m₀, ‖α i'‖ :=
        Finset.single_le_sum (f := fun i' : Fin m₀ ↦ ‖α i'‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
      have hμi_lt : ‖μ i‖ < B_α := by
        calc ‖μ i‖ = ‖(μ i - α i) + α i‖ := by ring_nf
          _ ≤ ‖μ i - α i‖ + ‖α i‖ := norm_add_le _ _
          _ < ε + ‖α i‖ := add_lt_add_left (hμ_bd i) _
          _ ≤ ε + ∑ i' : Fin m₀, ‖α i'‖ := by linarith
          _ < B_α := by linarith [norm_nonneg c]
      have hlam_B_lt := hlam_B j
      rw [← hi] at hlam_B_lt
      exact (lt_asymm hμi_lt hlam_B_lt).elim
    · exact hmem_lam'
  choose φ_fn hφ_eq using hlam_in_lam'
  have hφ_inj : Function.Injective φ_fn := by
    intro j₁ j₂ h12
    by_contra hj_ne
    have hlam_ne := (hlam_spec τ hτ_R₁).2 hj_ne
    exact hlam_ne (by rw [← hφ_eq j₁, ← hφ_eq j₂, h12])
  have hφ_bij : Function.Bijective φ_fn :=
    (Fintype.bijective_iff_injective_and_card φ_fn).mpr ⟨hφ_inj, rfl⟩
  let e_φ : Fin k ≃ Fin k := Equiv.ofBijective φ_fn hφ_bij
  have hlam'_eq : (List.ofFn lam' : Multiset ℂ) = (List.ofFn (fun j ↦ lam j τ) : Multiset ℂ) := by
    have h1 := multiset_coe_list_ofFn_equiv e_φ lam'
    have h2 : (fun j ↦ lam' (e_φ j)) = fun j ↦ lam j τ := funext fun j ↦ hφ_eq j
    rw [← h1, h2]
  exact ⟨μ, hμ_bd, by rw [hsplit_roots, hlam'_eq]⟩

/-- For `κ < (minpoly ℂ A).natDegree` with `v* A^j u = 0` (`j < κ`) and `v* A^κ u ≠ 0`,
let `m₀ = (minpoly ℂ A).natDegree - κ - 1`. Then there exist an enumeration `α : Fin m₀ → ℂ`
of `(perturbPoly A u v).roots`, convergent eigenvalue branches `μ : Fin m₀ → ℂ → ℂ` with
`Filter.Tendsto (μ i) (Bornology.cobounded ℂ) (nhds (α i))` for every `i`, and diverging
eigenvalue branches `lam : Fin (κ + 1) → ℂ → ℂ` (satisfying the Puiseux expansion of
`exists_eigenvalues_puiseux_at_infty`) such that for all sufficiently large `‖τ‖`,
`(minpoly ℂ A - Polynomial.C τ * perturbPoly A u v).roots =
  (List.ofFn (fun i ↦ μ i τ) : Multiset ℂ) + (List.ofFn (fun j ↦ lam j τ) : Multiset ℂ)`
and
`(perturbMatrix A u v τ).charpoly.roots =
  (charpolyCofactor A).roots + (List.ofFn (fun i ↦ μ i τ) : Multiset ℂ) +
    (List.ofFn (fun j ↦ lam j τ) : Multiset ℂ)`. -/
theorem tendsto_eigenvalues_roots_perturbPoly (A : Matrix n n ℂ) (u v : n → ℂ) (κ : ℕ)
    (hκ : κ < (minpoly ℂ A).natDegree)
    (hzero : ∀ j : ℕ, j < κ → dotProduct (star v) ((A ^ j) *ᵥ u) = 0)
    (hne : dotProduct (star v) ((A ^ κ) *ᵥ u) ≠ 0) :
    ∃ (α : Fin ((minpoly ℂ A).natDegree - κ - 1) → ℂ)
      (μ : Fin ((minpoly ℂ A).natDegree - κ - 1) → ℂ → ℂ)
      (lam : Fin (κ + 1) → ℂ → ℂ)
      (R : ℝ) (C₁ : ℝ),
      0 < R ∧ 0 ≤ C₁ ∧
      (List.ofFn α : Multiset ℂ) = (perturbPoly A u v).roots ∧
      (∀ i, Filter.Tendsto (fun τ ↦ μ i τ) (Bornology.cobounded ℂ) (nhds (α i))) ∧
      (∀ j, Filter.Tendsto (fun τ ↦ ‖lam j τ‖) (Bornology.cobounded ℂ) atTop) ∧
      (∀ τ : ℂ, R < ‖τ‖ →
        (minpoly ℂ A - Polynomial.C τ * perturbPoly A u v).roots =
          (List.ofFn (fun i ↦ μ i τ) : Multiset ℂ) +
            (List.ofFn (fun j ↦ lam j τ) : Multiset ℂ) ∧
        (perturbMatrix A u v τ).charpoly.roots =
          (charpolyCofactor A).roots +
            (List.ofFn (fun i ↦ μ i τ) : Multiset ℂ) +
            (List.ofFn (fun j ↦ lam j τ) : Multiset ℂ) ∧
        (∀ j, lam j τ ∈ spectrum ℂ (perturbMatrix A u v τ) \ spectrum ℂ A) ∧
        Pairwise (fun j₁ j₂ ↦ lam j₁ τ ≠ lam j₂ τ) ∧
        (∀ j : Fin (κ + 1),
          (let w := τ ^ (-(1 : ℂ) / (κ + 1 : ℂ)) *
              Complex.exp (-2 * π * I * (j : ℂ) / (κ + 1 : ℂ))
          τ * w ^ (κ + 1) = 1 ∧
          ‖lam j τ -
            (puiseuxInftyCoeffNegOne A u v κ * w⁻¹ +
              puiseuxInftyCoeffZero A u v κ +
              puiseuxInftyCoeffOne A u v κ * w)‖ ≤
            C₁ * ‖τ‖ ^ (-(2 : ℝ) / (κ + 1 : ℝ))))) := by
  classical
  let p := perturbPoly A u v
  let m := minpoly ℂ A
  let d := m.natDegree
  let k := κ + 1
  let m₀ := d - κ - 1
  obtain ⟨hp_ne, hp_deg, _⟩ := natDegree_perturbPoly_eq A u v κ hκ hzero hne
  have hp_splits : p.Splits := IsAlgClosed.splits p
  have hcard : p.roots.toList.length = m₀ :=
    (Multiset.length_toList p.roots).trans (hp_splits.natDegree_eq_card_roots.symm.trans hp_deg)
  let α : Fin m₀ → ℂ := fun i ↦ p.roots.toList[i.1]'(by rw [hcard]; exact i.isLt)
  have hα_roots : (List.ofFn α : Multiset ℂ) = p.roots := by
    have hL : List.ofFn α = p.roots.toList := by
      refine List.ext_get (by simp [hcard]) fun i hi1 hi2 ↦ ?_
      simp [α]
    rw [← Multiset.coe_toList p.roots, ← hL]
  have hα_eq : p = Polynomial.C p.leadingCoeff * ∏ i : Fin m₀, (X - Polynomial.C (α i)) := by
    have hs := hp_splits.eq_prod_roots
    have h1 : (List.ofFn α : Multiset ℂ) = Finset.univ.val.map α :=
      (Fin.univ_val_map α).symm
    rw [← hα_roots, h1, Multiset.map_map] at hs
    simpa [Function.comp_def, Finset.prod_eq_multiset_prod] using hs
  obtain ⟨R₁, hR₁_pos, C₁, hC₁_nonneg, lam, hlam_div, hlam_main⟩ :=
    exists_eigenvalues_puiseux_at_infty A u v κ hzero hne
  have hstep : ∀ n : ℕ, ∃ R' > (0 : ℝ), ∀ τ : ℂ, R' < ‖τ‖ →
      ∃ μ' : Fin m₀ → ℂ, (∀ i, ‖μ' i - α i‖ < (1 : ℝ) / (n + 1)) ∧
        (m - Polynomial.C τ * p).roots =
          (List.ofFn μ' : Multiset ℂ) + (List.ofFn (fun j ↦ lam j τ) : Multiset ℂ) :=
    fun n ↦ exists_roots_matching_perturbPoly_of_pos A u v κ hκ hzero hne lam R₁ hlam_div
      (fun τ hτ ↦ ⟨(hlam_main τ hτ).1, (hlam_main τ hτ).2.1⟩) α hα_eq (by positivity)
  choose R_raw hR_raw_pos hμ_raw using hstep
  let R_seq : ℕ → ℝ := Nat.rec (max (R₁ + 1) (R_raw 0 + 1))
    fun n prev ↦ max (prev + 1) (R_raw (n + 1) + 1)
  have hR_seq_gt : ∀ n : ℕ, R_raw n < R_seq n := by
    intro n
    induction n with
    | zero => exact lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    | succ n _ => exact lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hR_seq_mono : Monotone R_seq := monotone_nat_of_le_succ fun n ↦
    le_trans (le_add_of_nonneg_right zero_le_one) (le_max_left _ _)
  have hR₁_lt : R₁ < R_seq 0 :=
    lt_of_lt_of_le (lt_add_one R₁) (le_max_left _ _)
  have hR0_pos : 0 < R_seq 0 := lt_trans hR₁_pos hR₁_lt
  let filterSet : ℂ → Finset ℕ := fun τ ↦
    @Finset.filter ℕ (fun n ↦ R_seq n < ‖τ‖) (Classical.decPred _)
      (Finset.range (Nat.floor ‖τ‖ + 1))
  have hmem_filterSet : ∀ {τ : ℂ} {n : ℕ},
      n ∈ filterSet τ ↔ n < Nat.floor ‖τ‖ + 1 ∧ R_seq n < ‖τ‖ := by
    intro τ n
    simp [filterSet]
  let n_of : ℂ → ℕ := fun τ ↦
    @dite ℕ (R_seq 0 < ‖τ‖) (Classical.propDecidable _)
      (fun h ↦ (filterSet τ).max'
        ⟨0, (hmem_filterSet).mpr ⟨Nat.succ_pos _, h⟩⟩)
      (fun _ ↦ 0)
  have hn_of_eq : ∀ {τ : ℂ} (hτ : R_seq 0 < ‖τ‖), n_of τ =
      (filterSet τ).max'
        ⟨0, (hmem_filterSet).mpr ⟨Nat.succ_pos _, hτ⟩⟩ := by
    intro τ hτ
    dsimp only [n_of]
    split_ifs
    rfl
  have hn_of_spec : ∀ {τ : ℂ}, R_seq 0 < ‖τ‖ → R_raw (n_of τ) < ‖τ‖ := by
    intro τ hτ
    have hmem : n_of τ ∈ filterSet τ := by
      rw [hn_of_eq hτ]
      exact Finset.max'_mem _ _
    exact lt_trans (hR_seq_gt (n_of τ)) ((hmem_filterSet).mp hmem).2
  let μ : Fin m₀ → ℂ → ℂ := fun i τ ↦
    @dite ℂ (R_seq 0 < ‖τ‖) (Classical.propDecidable _)
      (fun h ↦ (hμ_raw (n_of τ) τ (hn_of_spec h)).choose i)
      (fun _ ↦ α i)
  have hμ_apply_eq : ∀ (i : Fin m₀) {τ : ℂ} (hτ : R_seq 0 < ‖τ‖),
      μ i τ = (hμ_raw (n_of τ) τ (hn_of_spec hτ)).choose i := by
    intro i τ hτ
    dsimp only [μ]
    split_ifs
    rfl
  refine ⟨α, μ, lam, R_seq 0, C₁, hR0_pos, hC₁_nonneg, hα_roots, ?_, hlam_div, ?_⟩
  · intro i
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_cobounded_le_norm (max (R_seq N) (N : ℝ) + 1)] with τ hτ_ge
    have hτ_N : (N : ℝ) < ‖τ‖ := by linarith [le_max_right (R_seq N) (N : ℝ)]
    have hτ_RN : R_seq N < ‖τ‖ := by linarith [le_max_left (R_seq N) (N : ℝ)]
    have hτ_0 : R_seq 0 < ‖τ‖ := lt_of_le_of_lt (hR_seq_mono (Nat.zero_le N)) hτ_RN
    have hN_mem : N ∈ filterSet τ :=
      hmem_filterSet.mpr ⟨Nat.lt_succ_of_le (Nat.le_floor hτ_N.le), hτ_RN⟩
    have hN_le : N ≤ n_of τ := by
      rw [hn_of_eq hτ_0]
      exact Finset.le_max' _ N hN_mem
    have hspec := (hμ_raw (n_of τ) τ (hn_of_spec hτ_0)).choose_spec.1 i
    have hdiv_le : (1 : ℝ) / ((n_of τ : ℕ) + 1) ≤ (1 : ℝ) / ((N : ℕ) + 1) := by
      gcongr
    rw [dist_eq_norm, hμ_apply_eq i hτ_0]
    exact lt_trans (lt_of_lt_of_le hspec hdiv_le) hN
  · intro τ hτ_0
    have hτ_R₁ : R₁ < ‖τ‖ := lt_trans hR₁_lt hτ_0
    obtain ⟨hspec, hpair, _, hbd⟩ := hlam_main τ hτ_R₁
    have hμ_eq : (fun i ↦ μ i τ) = (hμ_raw (n_of τ) τ (hn_of_spec hτ_0)).choose :=
      funext fun i ↦ hμ_apply_eq i hτ_0
    have hroots_sub : (m - Polynomial.C τ * p).roots =
        (List.ofFn (fun i ↦ μ i τ) : Multiset ℂ) +
          (List.ofFn (fun j ↦ lam j τ) : Multiset ℂ) := by
      rw [hμ_eq]
      exact (hμ_raw (n_of τ) τ (hn_of_spec hτ_0)).choose_spec.2
    have hchar_roots : (perturbMatrix A u v τ).charpoly.roots =
        (charpolyCofactor A).roots +
          (List.ofFn (fun i ↦ μ i τ) : Multiset ℂ) +
          (List.ofFn (fun j ↦ lam j τ) : Multiset ℂ) := by
      have hchar_ne : (perturbMatrix A u v τ).charpoly ≠ 0 :=
        (Matrix.charpoly_monic _).ne_zero
      rw [charpoly_perturbMatrix, roots_mul (by rwa [← charpoly_perturbMatrix]), hroots_sub,
        add_assoc]
    exact ⟨hroots_sub, hchar_roots, hspec, hpair, hbd⟩

/-- For every `ζ ∈ ℂ` and every `ε > 0` such that every root `z ≠ ζ` of `perturbPoly A u v`
satisfies `ε < ‖z - ζ‖`, the number of roots (counted with multiplicity) of
`minpoly ℂ A - Polynomial.C τ * perturbPoly A u v` in `Metric.ball ζ ε` eventually equals
`(perturbPoly A u v).rootMultiplicity ζ` as `‖τ‖ → ∞`. -/
theorem eventually_countP_roots_minpoly_sub_ball (A : Matrix n n ℂ) (u v : n → ℂ) (κ : ℕ)
    (hκ : κ < (minpoly ℂ A).natDegree)
    (hzero : ∀ j : ℕ, j < κ → dotProduct (star v) ((A ^ j) *ᵥ u) = 0)
    (hne : dotProduct (star v) ((A ^ κ) *ᵥ u) ≠ 0)
    {ζ : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ z ∈ (perturbPoly A u v).roots, z ≠ ζ → ε < ‖z - ζ‖) :
    ∀ᶠ τ in Bornology.cobounded ℂ,
      (minpoly ℂ A - Polynomial.C τ * perturbPoly A u v).roots.countP
        (fun z ↦ ‖z - ζ‖ < ε) = (perturbPoly A u v).rootMultiplicity ζ := by
  classical
  obtain ⟨α, μ, lam, R, _, _, _, hα_roots, hμ_tend, hlam_div, hmain⟩ :=
    tendsto_eigenvalues_roots_perturbPoly A u v κ hκ hzero hne
  set p := perturbPoly A u v
  set S_other : Finset ℂ := p.roots.toFinset.erase ζ
  set δ : ℝ := if h : S_other.Nonempty then S_other.inf' h (fun z ↦ ‖z - ζ‖ - ε) else ε
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with h
    · rw [Finset.lt_inf'_iff]
      intro z hz
      obtain ⟨hz_ne, hz_mem⟩ := Finset.mem_erase.mp hz
      exact sub_pos.mpr (hsep z (Multiset.mem_toFinset.mp hz_mem) hz_ne)
    · exact hε
  set ε' : ℝ := min ε (δ / 2)
  have hε'_pos : 0 < ε' := lt_min hε (half_pos hδ_pos)
  have hev_μ : ∀ᶠ τ : ℂ in Bornology.cobounded ℂ, ∀ i, ‖μ i τ - α i‖ < ε' :=
    eventually_all.mpr fun i ↦ by
      simpa [Metric.tendsto_nhds, dist_eq_norm] using
        (Metric.tendsto_nhds.mp (hμ_tend i)) ε' hε'_pos
  have hev_lam : ∀ᶠ τ : ℂ in Bornology.cobounded ℂ,
      ∀ j, ‖ζ‖ + ε < ‖lam j τ‖ :=
    eventually_all.mpr fun j ↦ (hlam_div j).eventually_gt_atTop (‖ζ‖ + ε)
  filter_upwards [eventually_cobounded_le_norm (R + 1), hev_μ, hev_lam] with
    τ hτ_ge hμ_bd hlam_bd
  have hτ_gt : R < ‖τ‖ := by linarith
  rw [(hmain τ hτ_gt).1, Multiset.countP_add]
  have hlam_zero : (List.ofFn (fun j ↦ lam j τ) : Multiset ℂ).countP
      (fun z ↦ ‖z - ζ‖ < ε) = 0 := by
    rw [Multiset.countP_eq_zero]
    intro z hz
    rw [Multiset.mem_coe, List.mem_ofFn] at hz
    obtain ⟨j, rfl⟩ := hz
    rw [not_lt]
    have htri : ‖lam j τ‖ - ‖ζ‖ ≤ ‖lam j τ - ζ‖ := norm_sub_norm_le _ _
    linarith [hlam_bd j]
  have hμ_iff : ∀ i, (‖μ i τ - ζ‖ < ε) ↔ (α i = ζ) := by
    intro i
    constructor
    · intro hlt
      by_contra hne_ζ
      have hα_mem : α i ∈ S_other := Finset.mem_erase.mpr ⟨hne_ζ,
        Multiset.mem_toFinset.mpr
          (hα_roots ▸ Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩))⟩
      have hne_S : S_other.Nonempty := ⟨α i, hα_mem⟩
      have hδ_le : δ ≤ ‖α i - ζ‖ - ε := by
        dsimp only [δ]
        split_ifs
        exact Finset.inf'_le (fun z ↦ ‖z - ζ‖ - ε) hα_mem
      have htri : ‖α i - ζ‖ - ‖α i - μ i τ‖ ≤ ‖(α i - ζ) - (α i - μ i τ)‖ :=
        norm_sub_norm_le _ _
      rw [norm_sub_rev (α i) (μ i τ), show (α i - ζ) - (α i - μ i τ) = μ i τ - ζ by ring] at htri
      have h1 : ‖μ i τ - α i‖ < δ / 2 := lt_of_lt_of_le (hμ_bd i) (min_le_right _ _)
      linarith
    · rintro rfl
      exact lt_of_lt_of_le (hμ_bd i) (min_le_left _ _)
  have hμ_eq : (List.ofFn (fun i ↦ μ i τ) : Multiset ℂ).countP (fun z ↦ ‖z - ζ‖ < ε) =
      (List.ofFn α : Multiset ℂ).countP (· = ζ) := by
    have h1 : (List.ofFn (fun i ↦ μ i τ) : Multiset ℂ) = Finset.univ.val.map (fun i ↦ μ i τ) :=
      (Fin.univ_val_map _).symm
    have h2 : (List.ofFn α : Multiset ℂ) = Finset.univ.val.map α :=
      (Fin.univ_val_map _).symm
    rw [h1, h2, Multiset.countP_map, Multiset.countP_map]
    exact congrArg Multiset.card
      (Multiset.filter_congr fun i _ ↦ by simpa [Function.comp_def] using hμ_iff i)
  rw [hlam_zero, add_zero, hμ_eq, hα_roots, ← count_roots]
  congr 1
  ext z
  simp [eq_comm]

/-- Under the hypotheses of `eventually_countP_roots_minpoly_sub_ball`, if in addition
`Metric.ball ζ ε ⊆ {z | z ∉ spectrum ℂ A}`, then the number of eigenvalues of
`perturbMatrix A u v τ` (counted with algebraic multiplicity) in `Metric.ball ζ ε` eventually
equals `(perturbPoly A u v).rootMultiplicity ζ` as `‖τ‖ → ∞`. -/
theorem eventually_countP_roots_perturbMatrix_ball (A : Matrix n n ℂ) (u v : n → ℂ) (κ : ℕ)
    (hκ : κ < (minpoly ℂ A).natDegree)
    (hzero : ∀ j : ℕ, j < κ → dotProduct (star v) ((A ^ j) *ᵥ u) = 0)
    (hne : dotProduct (star v) ((A ^ κ) *ᵥ u) ≠ 0)
    {ζ : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ z ∈ (perturbPoly A u v).roots, z ≠ ζ → ε < ‖z - ζ‖)
    (hnotA : Metric.ball ζ ε ⊆ {z | z ∉ spectrum ℂ A}) :
    ∀ᶠ τ in Bornology.cobounded ℂ,
      (perturbMatrix A u v τ).charpoly.roots.countP (fun z ↦ ‖z - ζ‖ < ε) =
        (perturbPoly A u v).rootMultiplicity ζ := by
  classical
  have hcof_zero : (charpolyCofactor A).roots.countP (fun z ↦ ‖z - ζ‖ < ε) = 0 := by
    rw [Multiset.countP_eq_zero]
    intro z hz hlt
    have hmem : z ∈ Metric.ball ζ ε := by rwa [Metric.mem_ball, dist_eq_norm]
    have hchar_ne : A.charpoly ≠ 0 := (Matrix.charpoly_monic A).ne_zero
    have hcof_ne : charpolyCofactor A ≠ 0 := by
      intro hc0
      have hfac := charpoly_eq_charpolyCofactor_mul_minpoly A
      rw [hc0, zero_mul] at hfac
      exact hchar_ne hfac
    have hz_cof : (charpolyCofactor A).eval z = 0 := (mem_roots hcof_ne).mp hz
    have hz_A : A.charpoly.eval z = 0 := by
      rw [charpoly_eq_charpolyCofactor_mul_minpoly, eval_mul, hz_cof, zero_mul]
    exact hnotA hmem ((mem_spectrum_iff_isRoot_charpoly A z).mpr hz_A)
  filter_upwards [eventually_countP_roots_minpoly_sub_ball A u v κ hκ hzero hne hε hsep] with
    τ hτ
  have hchar_ne : (perturbMatrix A u v τ).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  rw [charpoly_perturbMatrix, roots_mul (by rwa [← charpoly_perturbMatrix]),
    Multiset.countP_add, hcof_zero, zero_add, hτ]

end RootConvergence

end Papers.arxiv_2203_07811
