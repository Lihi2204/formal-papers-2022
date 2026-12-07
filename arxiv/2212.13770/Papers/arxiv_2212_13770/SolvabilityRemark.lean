module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentina Grazian, Carmine Monetta,
   Marialaura Noce, "On the structure of finite groups determined by the arithmetic and
   geometric means of element orders", arXiv:2212.13770v2, https://arxiv.org/abs/2212.13770v2,
   published in Comm. Algebra 52 (2024), no. 7, 2715-2723, DOI:
   https://doi.org/10.1080/00927872.2024.2305283. Original paper copyright (c) 2022-2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.OrderOfElement.ElementOrderMean.Basic
import PaperLib.GroupTheory.OrderOfElement.ElementOrderMean.SimpleCyclicIndex

/-!
# Solvability Criteria Above $A_5$

Formalization of the solvability criteria above $A_5$ cited in Section 1 of Valentina Grazian,
Carmine Monetta, and Marialaura Noce, *On the structure of finite groups determined by the
arithmetic and geometric means of element orders*, *Comm. Algebra* **52** (2024), no. 7, 2715–2723
(`arXiv:2212.13770v2`), together with a nonabelian solvable witness.

## Axiom footprint

* `Papers.arxiv_2212_13770.theorem_1_1_e_sum` and
  `Papers.arxiv_2212_13770.theorem_1_1_e_prod` depend transitively on the allowlisted
  Classification of Finite Simple Groups (CFSG) megatheorem
  `PaperLib.GroupTheory.FiniteSimpleGroup.finite_isSimpleGroup_and_natCard_eq_iff` via
  `PaperLib.GroupTheory.OrderOfElement.ElementOrderMean.SimpleCyclicIndex`.
* `Papers.arxiv_2212_13770.nonvacuity_solvability_remark` uses only standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`), proving solvability of $A_4$ directly from its
  normal Klein-four subgroup and quotient rather than through any CFSG-dependent result.

## Main declarations

* `Papers.arxiv_2212_13770.theorem_1_1_e_sum`: if $\psi''(A_5) < \psi''(G)$ then $G$ is
  solvable.
* `Papers.arxiv_2212_13770.theorem_1_1_e_prod`: if $l(A_5) < l(G)$ then $G$ is solvable.
* `Papers.arxiv_2212_13770.nonvacuity_solvability_remark`: joint non-vacuity witness showing
  that $A_4$ is a nonabelian solvable finite group satisfying both $\psi''(A_5) < \psi''(A_4)$ and
  $l(A_5) < l(A_4)$.

## Source correspondence

Citing `main.tex` (`arXiv:2212.13770v2`):

* Theorem 1.1(e) (Section 1, lines 225–234):
  `Papers.arxiv_2212_13770.theorem_1_1_e_sum` and
  `Papers.arxiv_2212_13770.theorem_1_1_e_prod`, accompanied by the joint non-vacuity witness
  `Papers.arxiv_2212_13770.nonvacuity_solvability_remark`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2212_13770

public section

open PaperLib.GroupTheory.OrderOfElement

universe u

/-- Every finite group $G$ satisfying $\psi''(A_5) < \psi''(G)$ is solvable. -/
theorem theorem_1_1_e_sum {G : Type u} [Group G] [Finite G]
    (h : elementOrderSumRatio (alternatingGroup (Fin 5)) <
      elementOrderSumRatio G) :
    Group.IsSolvable G :=
  isSolvable_of_elementOrderSumRatio_gt_alternatingGroup_fin_five h

/-- Every finite group $G$ satisfying $l(A_5) < l(G)$ is solvable. -/
theorem theorem_1_1_e_prod {G : Type u} [Group G] [Finite G]
    (h : elementOrderProdRatio (alternatingGroup (Fin 5)) <
      elementOrderProdRatio G) :
    Group.IsSolvable G :=
  isSolvable_of_elementOrderProdRatio_gt_alternatingGroup_fin_five h

/-- Joint non-vacuity witness: the nonabelian solvable finite group $A_4$ satisfies both
$\psi''(A_5) < \psi''(A_4)$ and $l(A_5) < l(A_4)$. -/
theorem nonvacuity_solvability_remark :
    elementOrderSumRatio (alternatingGroup (Fin 5)) <
        elementOrderSumRatio (alternatingGroup (Fin 4)) ∧
      elementOrderProdRatio (alternatingGroup (Fin 5)) <
        elementOrderProdRatio (alternatingGroup (Fin 4)) ∧
      ¬ IsMulCommutative (alternatingGroup (Fin 4)) ∧
      Group.IsSolvable (alternatingGroup (Fin 4)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [elementOrderSumRatio_alternatingGroup_fin_five,
      elementOrderSumRatio_alternatingGroup_fin_four]
    norm_num
  · rw [elementOrderProdRatio_alternatingGroup_fin_five,
      elementOrderProdRatio_alternatingGroup_fin_four]
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(7 / 4 : ℝ)) := by positivity
    have h3 : (3 : ℝ) ^ (-(2 / 3 : ℝ)) < (3 : ℝ) ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    have h5 : (5 : ℝ) ^ (-(3 / 5 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    have h23_pos : (0 : ℝ) < (2 : ℝ) ^ (-(7 / 4 : ℝ)) * (3 : ℝ) ^ (-(2 / 3 : ℝ)) := by
      positivity
    calc (2 : ℝ) ^ (-(7 / 4 : ℝ)) * (3 : ℝ) ^ (-(2 / 3 : ℝ)) * (5 : ℝ) ^ (-(3 / 5 : ℝ))
        < (2 : ℝ) ^ (-(7 / 4 : ℝ)) * (3 : ℝ) ^ (-(2 / 3 : ℝ)) * 1 :=
          mul_lt_mul_of_pos_left h5 h23_pos
      _ = (2 : ℝ) ^ (-(7 / 4 : ℝ)) * (3 : ℝ) ^ (-(2 / 3 : ℝ)) := mul_one _
      _ < (2 : ℝ) ^ (-(7 / 4 : ℝ)) * (3 : ℝ) ^ (-(1 / 3 : ℝ)) :=
          mul_lt_mul_of_pos_left h3 h2
  · intro hcomm
    let g₁ : alternatingGroup (Fin 4) :=
      ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
    let g₂ : alternatingGroup (Fin 4) :=
      ⟨Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
    have heval : ((g₁ * g₂ : alternatingGroup (Fin 4)) : Equiv.Perm (Fin 4)) 1 =
        ((g₂ * g₁ : alternatingGroup (Fin 4)) : Equiv.Perm (Fin 4)) 1 :=
      congrArg (fun g : alternatingGroup (Fin 4) ↦ (g : Equiv.Perm (Fin 4)) 1)
        (hcomm.is_comm.comm g₁ g₂)
    exact absurd heval (by decide)
  · let partner : Fin 3 → Fin 4 → Fin 4
      | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 3 | 0, 3 => 2
      | 1, 0 => 2 | 1, 1 => 3 | 1, 2 => 0 | 1, 3 => 1
      | 2, 0 => 3 | 2, 1 => 2 | 2, 2 => 1 | 2, 3 => 0
    let pairCode : Fin 4 → Fin 4 → Fin 3
      | 0, 1 | 1, 0 | 2, 3 | 3, 2 => 0
      | 0, 2 | 2, 0 | 1, 3 | 3, 1 => 1
      | _, _ => 2
    let eval4 (a b c d : Fin 4) : Fin 4 → Fin 4
      | 0 => a | 1 => b | 2 => c | 3 => d
    have h_code : ∀ (j : Fin 3) (x : Fin 4), pairCode x (partner j x) = j := by decide
    have h_id : ∀ i : Fin 3, pairCode 0 (partner i 0) = i := by decide
    have h_tuple : ∀ a b c d : Fin 4,
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → ∀ (i : Fin 3) (x : Fin 4),
          partner (pairCode a (eval4 a b c d (partner i 0))) (eval4 a b c d x) =
            eval4 a b c d (partner i x) := by decide
    let act (σ : Equiv.Perm (Fin 4)) (i : Fin 3) : Fin 3 :=
      pairCode (σ 0) (σ (partner i 0))
    have h_eval (σ : Equiv.Perm (Fin 4)) (x : Fin 4) :
        eval4 (σ 0) (σ 1) (σ 2) (σ 3) x = σ x := by
      fin_cases x <;> rfl
    have h_act (σ : Equiv.Perm (Fin 4)) (i : Fin 3) (x : Fin 4) :
        partner (act σ i) (σ x) = σ (partner i x) := by
      have ht := h_tuple (σ 0) (σ 1) (σ 2) (σ 3)
        (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
        (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
        (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) i x
      simpa [act, h_eval] using ht
    have h_act_one (i : Fin 3) : act 1 i = i := h_id i
    have h_act_mul (σ τ : Equiv.Perm (Fin 4)) (i : Fin 3) :
        act (σ * τ) i = act σ (act τ i) := by
      calc act (σ * τ) i
          = pairCode (σ (τ 0)) (σ (τ (partner i 0))) := rfl
        _ = pairCode (σ (τ 0)) (σ (partner (act τ i) (τ 0))) := by rw [h_act τ i 0]
        _ = pairCode (σ (τ 0)) (partner (act σ (act τ i)) (σ (τ 0))) := by
              rw [h_act σ (act τ i) (τ 0)]
        _ = act σ (act τ i) := h_code (act σ (act τ i)) (σ (τ 0))
    let φ : alternatingGroup (Fin 4) →* Equiv.Perm (Fin 3) :=
      { toFun := fun σ ↦
          { toFun := act σ.1
            invFun := act σ.1⁻¹
            left_inv := fun i ↦ by rw [← h_act_mul, inv_mul_cancel]; exact h_act_one i
            right_inv := fun i ↦ by rw [← h_act_mul, mul_inv_cancel]; exact h_act_one i }
        map_one' := Equiv.Perm.ext fun i ↦ h_act_one i
        map_mul' := fun σ τ ↦ Equiv.Perm.ext fun i ↦ h_act_mul σ.1 τ.1 i }
    let vFun : Fin 4 → Fin 4 → Fin 4
      | 0, x => x
      | 1, x => partner 0 x
      | 2, x => partner 1 x
      | 3, x => partner 2 x
    have hv_zero : ∀ a : Fin 4, vFun a 0 = a := by decide
    have hv_partner : ∀ (a : Fin 4) (i : Fin 3), vFun a (partner i 0) = partner i a := by
      decide
    have hv_comm : ∀ a b x : Fin 4, vFun a (vFun b x) = vFun b (vFun a x) := by decide
    have h_ker_eq : ∀ {σ : alternatingGroup (Fin 4)}, σ ∈ φ.ker →
        ∀ x : Fin 4, σ.1 x = vFun (σ.1 0) x := fun {σ} hσ x ↦ by
      have hfix : ∀ i : Fin 3, act σ.1 i = i := fun i ↦
        congrArg (fun p : Equiv.Perm (Fin 3) ↦ p i) hσ
      fin_cases x
      · exact (hv_zero (σ.1 0)).symm
      · calc σ.1 1 = σ.1 (partner 0 0) := rfl
          _ = partner (act σ.1 0) (σ.1 0) := (h_act σ.1 0 0).symm
          _ = partner 0 (σ.1 0) := by rw [hfix 0]
          _ = vFun (σ.1 0) 1 := (hv_partner (σ.1 0) 0).symm
      · calc σ.1 2 = σ.1 (partner 1 0) := rfl
          _ = partner (act σ.1 1) (σ.1 0) := (h_act σ.1 1 0).symm
          _ = partner 1 (σ.1 0) := by rw [hfix 1]
          _ = vFun (σ.1 0) 2 := (hv_partner (σ.1 0) 1).symm
      · calc σ.1 3 = σ.1 (partner 2 0) := rfl
          _ = partner (act σ.1 2) (σ.1 0) := (h_act σ.1 2 0).symm
          _ = partner 2 (σ.1 0) := by rw [hfix 2]
          _ = vFun (σ.1 0) 3 := (hv_partner (σ.1 0) 2).symm
    have h_ker_solv : Group.IsSolvable φ.ker :=
      Group.isSolvable_of_comm fun σ τ ↦ Subtype.ext <| Subtype.ext <| Equiv.Perm.ext fun x ↦ by
        calc ((σ * τ : φ.ker).1.1 x) = σ.1.1 (τ.1.1 x) := rfl
          _ = vFun (σ.1.1 0) (vFun (τ.1.1 0) x) := by rw [h_ker_eq σ.2, h_ker_eq τ.2]
          _ = vFun (τ.1.1 0) (vFun (σ.1.1 0) x) := hv_comm _ _ x
          _ = τ.1.1 (σ.1.1 x) := by rw [← h_ker_eq τ.2, ← h_ker_eq σ.2]
          _ = ((τ * σ : φ.ker).1.1 x) := rfl
    have h_A3_solv : Group.IsSolvable (alternatingGroup (Fin 3)) :=
      Group.isSolvable_of_comm (by decide)
    have h_S3_quot : Group.IsSolvable (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) :=
      Group.isSolvable_of_comm fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun a b ↦
        QuotientGroup.eq.mpr <| by
          rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, map_mul, map_mul,
            mul_comm (Equiv.Perm.sign b) (Equiv.Perm.sign a), ← map_mul, inv_mul_cancel]
    have h_S3_solv : Group.IsSolvable (Equiv.Perm (Fin 3)) :=
      Group.isSolvable_of_subgroup_quotient (alternatingGroup (Fin 3))
    have h_Q_solv : Group.IsSolvable (alternatingGroup (Fin 4) ⧸ φ.ker) :=
      Group.isSolvable_of_isSolvable_injective (QuotientGroup.kerLift_injective φ)
    exact Group.isSolvable_of_subgroup_quotient φ.ker

end

end Papers.arxiv_2212_13770
