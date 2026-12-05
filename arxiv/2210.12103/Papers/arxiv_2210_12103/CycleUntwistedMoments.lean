module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michelle Delcourt, Reaz Huq, Pawel Pralat,
   "Almost All 9-Regular Graphs Have a Modulo-5 Orientation", arXiv:2210.12103,
   https://arxiv.org/abs/2210.12103, DOI: https://doi.org/10.37236/12513. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12103.CycleMoments

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Untwisted Joint Cycle Factorial Moments

This module establishes condition `(a)` of the small subgraph conditioning method for
`9`-regular pairings $\mathcal{P}_{2m, 9}$ (Section 2 of Delcourt–Huq–Prałat,
`arXiv:2210.12103`):
$$\mathbb{E}_{\mathcal{P}_{2m, 9}}\!\left[\prod_{r=0}^{K-1} [X_{r+1}(2m)]_{j_r}\right]
  \xrightarrow[m \to \infty]{} \prod_{r=0}^{K-1} \lambda_{r+1}^{j_r},
  \qquad \lambda_{r+1} = \frac{8^{r+1}}{2(r+1)}.$$

## Main declarations

* `Papers.arxiv_2210_12103.tendsto_integral_prod_descFactorial_cycleCount`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.12103`, Section 2,
Equation `(667)`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory Topology
open scoped BigOperators Nat

namespace Papers.arxiv_2210_12103

private lemma tendsto_finset_prod_one {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 1)) :
    Tendsto (fun m : ℕ ↦ ∏ i ∈ s, f i m) atTop (𝓝 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    have ha' := hf a (Finset.mem_insert_self a s)
    have hs' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa using ha'.mul hs'

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ ↦ ∑ i ∈ s, f i m) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have ha' := hf a (Finset.mem_insert_self a s)
    have hs' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa using ha'.add hs'

/-- Exact number of pairings in `SimpleGraph.pairingFinset (NineHalfEdge (2 * m))` containing a
given consistent cycle tuple `C` with `e = #(tupleEdgePairs C)` edge pairs (`e ≤ 9 * m`). -/
theorem card_pairing_extending_cycleTuple {m K : ℕ} {j : Fin K → ℕ}
    {C : CycleTuple (2 * m) K j} [DecidablePred fun σ ↦ IsDistinctCycleTuple σ C]
    (hC : IsConsistentCycleTuple C) (he : #(tupleEdgePairs C) ≤ 9 * m) :
    #((SimpleGraph.pairingFinset (NineHalfEdge (2 * m))).filter fun σ ↦ IsDistinctCycleTuple σ C) =
      (2 * (9 * m - #(tupleEdgePairs C)) - 1)‼ := by
  classical
  rcases hC with ⟨σ₀, hσ₀P, hσ₀C⟩
  have hσ₀ := SimpleGraph.mem_pairingFinset.mp hσ₀P
  obtain ⟨H, hH_eq⟩ : ∃ H : Finset (NineHalfEdge (2 * m)), H = tupleHalfEdges C := ⟨_, rfl⟩
  have hH_card : #H = 2 * #(tupleEdgePairs C) := by
    rw [hH_eq]
    exact card_tupleHalfEdges_eq_two_mul ⟨σ₀, hσ₀P, hσ₀C⟩
  have hH_inv : ∀ x ∈ H, σ₀ x ∈ H := by
    intro x hx
    rw [hH_eq, mem_tupleHalfEdges_iff] at hx ⊢
    rcases hx with ⟨s, t, rfl | rfl⟩
    · let t' := t - 1
      have ht' : t' + 1 = t := sub_add_cancel t 1
      have hp := congrArg σ₀ ((hσ₀C.1 s).2.2 t')
      rw [hσ₀.1, ht'] at hp
      exact ⟨s, t', Or.inr hp.symm⟩
    · rw [(hσ₀C.1 s).2.2 t]
      exact ⟨s, t + 1, Or.inl rfl⟩
  let r_rem := 9 * m - #(tupleEdgePairs C)
  have hcompl_card : Fintype.card {x : NineHalfEdge (2 * m) // x ∉ H} = 2 * r_rem := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hH_card]
    have htot : Fintype.card (NineHalfEdge (2 * m)) = 18 * m := by
      rw [card_nineHalfEdge]
      ring
    omega
  obtain ⟨e_rem⟩ : Nonempty ({x : NineHalfEdge (2 * m) // x ∉ H} ≃ Fin (2 * r_rem)) :=
    ⟨Fintype.equivFinOfCardEq hcompl_card⟩
  have hag : ∀ (σ : NinePairing (2 * m)), SimpleGraph.IsPairing σ → IsDistinctCycleTuple σ C →
      ∀ x ∈ H, σ x = σ₀ x := by
    intro σ hσ hσC x hx
    rw [hH_eq, mem_tupleHalfEdges_iff] at hx
    rcases hx with ⟨s, t, rfl | rfl⟩
    · let t' := t - 1
      have ht' : t' + 1 = t := sub_add_cancel t 1
      have hp := congrArg σ ((hσC.1 s).2.2 t')
      have hp0 := congrArg σ₀ ((hσ₀C.1 s).2.2 t')
      rw [hσ.1, ht'] at hp
      rw [hσ₀.1, ht'] at hp0
      exact hp.symm.trans hp0
    · exact ((hσC.1 s).2.2 t).trans ((hσ₀C.1 s).2.2 t).symm
  have hnotH : ∀ (σ : NinePairing (2 * m)), SimpleGraph.IsPairing σ → IsDistinctCycleTuple σ C →
      ∀ x ∉ H, σ x ∉ H := by
    intro σ hσ hσC x hx hmem
    have h1 := hag σ hσ hσC (σ x) hmem
    rw [hσ.1] at h1
    have h2 := hH_inv (σ x) hmem
    rw [← h1] at h2
    exact hx h2
  let f_to (σ : NinePairing (2 * m)) (hσ : SimpleGraph.IsPairing σ)
      (hσC : IsDistinctCycleTuple σ C) : Equiv.Perm (Fin (2 * r_rem)) :=
    e_rem.symm.trans
      (({ toFun := fun y ↦ ⟨σ y.1, hnotH σ hσ hσC y.1 y.2⟩
          invFun := fun y ↦ ⟨σ y.1, hnotH σ hσ hσC y.1 y.2⟩
          left_inv := fun y ↦ Subtype.ext (hσ.1 y.1)
          right_inv := fun y ↦ Subtype.ext (hσ.1 y.1) } :
        Equiv.Perm {x : NineHalfEdge (2 * m) // x ∉ H}).trans e_rem)
  have hf_to_P : ∀ σ hσ hσC, SimpleGraph.IsPairing (f_to σ hσ hσC) := by
    intro σ hσ hσC
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · dsimp only [f_to, Equiv.trans_apply, Equiv.coe_fn_mk]
      rw [e_rem.symm_apply_apply]
      have hsub : (⟨σ (σ (e_rem.symm i).1),
          hnotH σ hσ hσC _ (hnotH σ hσ hσC _ (e_rem.symm i).2)⟩ :
          {x : NineHalfEdge (2 * m) // x ∉ H}) = e_rem.symm i :=
        Subtype.ext (hσ.1 (e_rem.symm i).1)
      rw [hsub, e_rem.apply_symm_apply]
    · intro hi
      have hsub := congrArg e_rem.symm hi
      dsimp only [f_to, Equiv.trans_apply, Equiv.coe_fn_mk] at hsub
      rw [e_rem.symm_apply_apply] at hsub
      exact hσ.2 (e_rem.symm i).1 (congrArg Subtype.val hsub)
  let g_inv (τ : Equiv.Perm (Fin (2 * r_rem))) (x : NineHalfEdge (2 * m)) :
      NineHalfEdge (2 * m) :=
    if hx : x ∈ H then σ₀ x else (e_rem.symm (τ (e_rem ⟨x, hx⟩))).1
  have hg_invol : ∀ τ, SimpleGraph.IsPairing τ → ∀ x, g_inv τ (g_inv τ x) = x := by
    intro τ hτ x
    by_cases hx : x ∈ H
    · have hx' : σ₀ x ∈ H := hH_inv x hx
      dsimp only [g_inv]
      simp only [hx, hx', ↓reduceDIte, hσ₀.1]
    · set y := e_rem.symm (τ (e_rem ⟨x, hx⟩))
      have hy : y.1 ∉ H := y.2
      have hy_sub : (⟨y.1, hy⟩ : {z : NineHalfEdge (2 * m) // z ∉ H}) = y := Subtype.ext rfl
      dsimp only [g_inv]
      rw [dite_eq_right_of_eq_false (eq_false hx),
        dite_eq_right_of_eq_false (eq_false hy)]
      change (e_rem.symm (τ (e_rem ⟨y.1, hy⟩))).1 = x
      rw [hy_sub]
      dsimp only [y]
      rw [e_rem.apply_symm_apply, hτ.1, e_rem.symm_apply_apply]
  have hg_ne : ∀ τ, SimpleGraph.IsPairing τ → ∀ x, g_inv τ x ≠ x := by
    intro τ hτ x
    by_cases hx : x ∈ H
    · dsimp only [g_inv]
      simp only [hx, ↓reduceDIte]
      exact hσ₀.2 x
    · dsimp only [g_inv]
      simp only [hx, ↓reduceDIte]
      intro h
      have hsub := congrArg e_rem
        (Subtype.ext h : e_rem.symm (τ (e_rem ⟨x, hx⟩)) = ⟨x, hx⟩)
      rw [e_rem.apply_symm_apply] at hsub
      exact hτ.2 (e_rem ⟨x, hx⟩) hsub
  let f_inv (τ : Equiv.Perm (Fin (2 * r_rem))) (hτ : SimpleGraph.IsPairing τ) :
      NinePairing (2 * m) :=
    { toFun := g_inv τ, invFun := g_inv τ, left_inv := hg_invol τ hτ, right_inv := hg_invol τ hτ }
  have hf_inv_P : ∀ τ hτ, SimpleGraph.IsPairing (f_inv τ hτ) :=
    fun τ hτ ↦ ⟨hg_invol τ hτ, hg_ne τ hτ⟩
  have hf_inv_C : ∀ τ hτ, IsDistinctCycleTuple (f_inv τ hτ) C := by
    intro τ _
    refine ⟨fun s ↦ ⟨(hσ₀C.1 s).1, (hσ₀C.1 s).2.1, fun t ↦ ?_⟩, hσ₀C.2⟩
    have hm : (⟨(C s).1 t, (C s).2.2 t⟩ : NineHalfEdge (2 * m)) ∈ H := by
      rw [hH_eq]
      exact mem_tupleHalfEdges_iff.mpr ⟨s, t, Or.inr rfl⟩
    change g_inv τ ⟨(C s).1 t, (C s).2.2 t⟩ = ⟨(C s).1 (t + 1), (C s).2.1 (t + 1)⟩
    dsimp only [g_inv]
    simp only [hm, ↓reduceDIte]
    exact (hσ₀C.1 s).2.2 t
  have hleft : ∀ σ hσ hσC, f_inv (f_to σ hσ hσC) (hf_to_P σ hσ hσC) = σ := by
    intro σ hσ hσC
    refine Equiv.ext fun x ↦ ?_
    change g_inv (f_to σ hσ hσC) x = σ x
    dsimp only [g_inv]
    by_cases hx : x ∈ H
    · simp only [hx, ↓reduceDIte]
      exact (hag σ hσ hσC x hx).symm
    · simp only [hx, ↓reduceDIte]
      dsimp only [f_to, Equiv.trans_apply, Equiv.coe_fn_mk]
      rw [e_rem.symm_apply_apply, e_rem.symm_apply_apply]
  have hright : ∀ τ hτ, f_to (f_inv τ hτ) (hf_inv_P τ hτ) (hf_inv_C τ hτ) = τ := by
    intro τ _
    refine Equiv.ext fun i ↦ ?_
    dsimp only [f_to, f_inv, Equiv.trans_apply, Equiv.coe_fn_mk, g_inv]
    refine (congrArg e_rem (Subtype.ext ?_)).trans (e_rem.apply_symm_apply (τ i))
    have hy : (e_rem.symm i).1 ∉ H := (e_rem.symm i).2
    have hy_sub : (⟨(e_rem.symm i).1, hy⟩ :
        {z : NineHalfEdge (2 * m) // z ∉ H}) = e_rem.symm i :=
      Subtype.ext rfl
    change (if hx : (e_rem.symm i).1 ∈ H then σ₀ (e_rem.symm i).1 else
        (e_rem.symm (τ (e_rem ⟨(e_rem.symm i).1, hx⟩))).1) = (e_rem.symm (τ i)).1
    rw [dite_eq_right_of_eq_false (eq_false hy), hy_sub, e_rem.apply_symm_apply]
  have hbij :
      Fintype.card {σ : NinePairing (2 * m) //
        σ ∈ SimpleGraph.pairingFinset (NineHalfEdge (2 * m)) ∧ IsDistinctCycleTuple σ C} =
      Fintype.card (SimpleGraph.pairingFinset (Fin (2 * r_rem))) := by
    refine Fintype.card_congr
      { toFun := fun x ↦
          ⟨f_to x.1 (SimpleGraph.mem_pairingFinset.mp x.2.1) x.2.2,
           SimpleGraph.mem_pairingFinset.mpr
             (hf_to_P x.1 (SimpleGraph.mem_pairingFinset.mp x.2.1) x.2.2)⟩
        invFun := fun y ↦
          ⟨f_inv y.1 (SimpleGraph.mem_pairingFinset.mp y.2),
           SimpleGraph.mem_pairingFinset.mpr
             (hf_inv_P y.1 (SimpleGraph.mem_pairingFinset.mp y.2)),
           hf_inv_C y.1 (SimpleGraph.mem_pairingFinset.mp y.2)⟩
        left_inv := fun x ↦
          Subtype.ext (hleft x.1 (SimpleGraph.mem_pairingFinset.mp x.2.1) x.2.2)
        right_inv := fun y ↦
          Subtype.ext (hright y.1 (SimpleGraph.mem_pairingFinset.mp y.2)) }
  rw [← Fintype.card_coe, Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_filter),
    hbij, Fintype.card_coe, SimpleGraph.card_pairingFinset (Fintype.card_fin (2 * r_rem))]

private theorem integral_prod_descFactorial_cycleCount_eq (m K : ℕ) (j : Fin K → ℕ)
    (hmV : totalCycleLen K j ≤ 9 * m)
    [Fintype {C : CycleTuple (2 * m) K j //
      IsConsistentCycleTuple C ∧ IsDisjointCycleTuple C}]
    [∀ v, Fintype {C : CycleTuple (2 * m) K j //
      IsConsistentCycleTuple C ∧ ¬ IsDisjointCycleTuple C ∧ #(tupleVertexSet C) = v}] :
    (∫ σ, (∏ r : Fin K, ((cycleCount (2 * m) (r.val + 1) σ).descFactorial (j r) : ℝ))
      ∂(nineConfigMeasure (2 * m))) =
    (((Fintype.card {C : CycleTuple (2 * m) K j //
        IsConsistentCycleTuple C ∧ IsDisjointCycleTuple C} : ℝ) *
        ((2 * (9 * m - totalCycleLen K j) - 1)‼ : ℝ)) +
      ∑ v ∈ Finset.range (totalCycleLen K j),
        (∑ C : {C : CycleTuple (2 * m) K j //
          IsConsistentCycleTuple C ∧ ¬ IsDisjointCycleTuple C ∧ #(tupleVertexSet C) = v},
          ((2 * (9 * m - #(tupleEdgePairs C.1)) - 1)‼ : ℝ))) /
      ((∏ r : Fin K, ((2 * (r.val + 1) : ℕ) : ℝ) ^ (j r)) * ((18 * m - 1)‼ : ℝ)) := by
  classical
  let scaleFac : ℝ := ∏ r : Fin K, ((2 * (r.val + 1) : ℕ) : ℝ) ^ (j r)
  have hscale_pos : 0 < scaleFac := Finset.prod_pos fun r _ ↦ by positivity
  have hprob : IsProbabilityMeasure (nineConfigMeasure (2 * m)) :=
    isProbabilityMeasure_nineConfigMeasure (even_two_mul m)
  rw [integral_fintype]
  swap
  · exact Integrable.of_finite
  have hsmul : ∀ σ : NinePairing (2 * m),
      (nineConfigMeasure (2 * m)).real {σ} •
        (∏ r : Fin K, ((cycleCount (2 * m) (r.val + 1) σ).descFactorial (j r) : ℝ)) =
      if SimpleGraph.IsPairing σ then
        (#(SimpleGraph.pairingFinset (NineHalfEdge (2 * m))) : ℝ)⁻¹ *
          (∏ r : Fin K, ((cycleCount (2 * m) (r.val + 1) σ).descFactorial (j r) : ℝ))
      else 0 := by
    intro σ
    rw [Measure.real_def, nineConfigMeasure_def,
      SimpleGraph.configPairingMeasure_eq_uniformPairingMeasure,
      SimpleGraph.uniformPairingMeasure_singleton, smul_eq_mul]
    split_ifs <;> simp
  simp_rw [hsmul, ← Finset.sum_filter]
  have hfilt : (Finset.univ.filter fun σ : NinePairing (2 * m) ↦ SimpleGraph.IsPairing σ) =
      SimpleGraph.pairingFinset (NineHalfEdge (2 * m)) := by
    ext σ; simp [SimpleGraph.mem_pairingFinset]
  have hcardP : #(SimpleGraph.pairingFinset (NineHalfEdge (2 * m))) = (18 * m - 1)‼ := by
    have hcard : Fintype.card (NineHalfEdge (2 * m)) = 2 * (9 * m) := by
      rw [card_nineHalfEdge]; ring
    rw [SimpleGraph.card_pairingFinset hcard]
    congr 2; omega
  rw [hfilt, ← Finset.mul_sum, hcardP]
  have hP_pos : ((18 * m - 1)‼ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
  have hscale_ne : scaleFac ≠ 0 := hscale_pos.ne'
  have hswap :
      (∑ σ ∈ SimpleGraph.pairingFinset (NineHalfEdge (2 * m)),
        ∏ r : Fin K, ((2 * (r.val + 1) : ℕ) : ℝ) ^ (j r) *
          ((cycleCount (2 * m) (r.val + 1) σ).descFactorial (j r) : ℝ)) =
      ((Fintype.card {C : CycleTuple (2 * m) K j //
          IsConsistentCycleTuple C ∧ IsDisjointCycleTuple C} : ℝ) *
          ((2 * (9 * m - totalCycleLen K j) - 1)‼ : ℝ)) +
        ∑ v ∈ Finset.range (totalCycleLen K j),
          (∑ C : {C : CycleTuple (2 * m) K j //
            IsConsistentCycleTuple C ∧ ¬ IsDisjointCycleTuple C ∧ #(tupleVertexSet C) = v},
            ((2 * (9 * m - #(tupleEdgePairs C.1)) - 1)‼ : ℝ)) := by
    suffices hnat :
        (∑ σ ∈ SimpleGraph.pairingFinset (NineHalfEdge (2 * m)),
          ∏ r : Fin K, (2 * (r.val + 1)) ^ (j r) *
            (cycleCount (2 * m) (r.val + 1) σ).descFactorial (j r)) =
        Fintype.card {C : CycleTuple (2 * m) K j //
          IsConsistentCycleTuple C ∧ IsDisjointCycleTuple C} *
          (2 * (9 * m - totalCycleLen K j) - 1)‼ +
        ∑ v ∈ Finset.range (totalCycleLen K j),
          ∑ C : {C : CycleTuple (2 * m) K j //
            IsConsistentCycleTuple C ∧ ¬ IsDisjointCycleTuple C ∧ #(tupleVertexSet C) = v},
            (2 * (9 * m - #(tupleEdgePairs C.1)) - 1)‼ by
      exact_mod_cast hnat
    obtain ⟨P, hP_eq⟩ : ∃ P, P = SimpleGraph.pairingFinset (NineHalfEdge (2 * m)) := ⟨_, rfl⟩
    rw [← hP_eq]
    let Con := {C : CycleTuple (2 * m) K j // IsConsistentCycleTuple C}
    have h1 : ∀ σ ∈ P,
        (∏ r : Fin K, (2 * (r.val + 1)) ^ (j r) *
          (cycleCount (2 * m) (r.val + 1) σ).descFactorial (j r)) =
        #(Finset.univ.filter fun C : Con ↦ IsDistinctCycleTuple σ C.1) := by
      intro σ hσP
      have hσP' : σ ∈ SimpleGraph.pairingFinset (NineHalfEdge (2 * m)) := hP_eq ▸ hσP
      rw [← card_distinctCycleTuple_eq j (SimpleGraph.mem_pairingFinset.mp hσP'),
        ← Fintype.card_subtype]
      refine Fintype.card_congr
        { toFun := fun ⟨C, hC⟩ ↦ ⟨⟨C, ⟨σ, hσP', hC⟩⟩, hC⟩
          invFun := fun ⟨⟨C, _⟩, hC⟩ ↦ ⟨C, hC⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    have hfib : ∀ C : Con,
        #(P.filter fun σ ↦ IsDistinctCycleTuple σ C.1) =
        (2 * (9 * m - #(tupleEdgePairs C.1)) - 1)‼ := fun C ↦ by
      rw [hP_eq]
      exact card_pairing_extending_cycleTuple C.2 ((card_tupleEdgePairs_le C.1).trans hmV)
    have hdouble :
        (∑ σ ∈ P, ∏ r : Fin K, (2 * (r.val + 1)) ^ (j r) *
          (cycleCount (2 * m) (r.val + 1) σ).descFactorial (j r)) =
        ∑ C : Con, (2 * (9 * m - #(tupleEdgePairs C.1)) - 1)‼ := by
      rw [Finset.sum_congr rfl h1]
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      rw [← Finset.card_filter, hfib C]
    rw [hdouble]
    have hsplit_con :
        (∑ C : Con, (2 * (9 * m - #(tupleEdgePairs C.1)) - 1)‼) =
        (∑ C ∈ Finset.univ.filter (fun C : Con ↦ IsDisjointCycleTuple C.1),
          (2 * (9 * m - #(tupleEdgePairs C.1)) - 1)‼) +
        (∑ C ∈ Finset.univ.filter (fun C : Con ↦ ¬ IsDisjointCycleTuple C.1),
          (2 * (9 * m - #(tupleEdgePairs C.1)) - 1)‼) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun C : Con ↦ IsDisjointCycleTuple C.1)
        (fun C : Con ↦ (2 * (9 * m - #(tupleEdgePairs C.1)) - 1)‼)).symm
    rw [hsplit_con]
    congr 1
    · have hconst : ∀ C ∈ Finset.univ.filter (fun C : Con ↦ IsDisjointCycleTuple C.1),
          (2 * (9 * m - #(tupleEdgePairs C.1)) - 1)‼ =
            (2 * (9 * m - totalCycleLen K j) - 1)‼ := by
        intro C hC
        have hdisj : #(tupleVertexSet C.1) = totalCycleLen K j := (Finset.mem_filter.mp hC).2
        have hve : #(tupleVertexSet C.1) ≤ #(tupleEdgePairs C.1) := by
          rcases C.2 with ⟨_, _, hσ₀C⟩
          have hfib_v : (tupleHalfEdges C.1).biUnion (fun x ↦ {x.1}) = tupleVertexSet C.1 := by
            ext v
            simp only [Finset.mem_biUnion, Finset.mem_singleton, mem_tupleHalfEdges_iff,
              mem_tupleVertexSet_iff]
            constructor
            · rintro ⟨x, ⟨s, t, rfl | rfl⟩, rfl⟩ <;> exact ⟨s, t, rfl⟩
            · rintro ⟨s, t, rfl⟩
              exact ⟨⟨(C.1 s).1 t, (C.1 s).2.1 t⟩, ⟨s, t, Or.inl rfl⟩, rfl⟩
          have hge2 : ∀ v ∈ tupleVertexSet C.1,
              2 ≤ #((tupleHalfEdges C.1).filter fun x : NineHalfEdge (2 * m) ↦ x.1 = v) := by
            intro v hv
            rcases mem_tupleVertexSet_iff.mp hv with ⟨s, t, rfl⟩
            let x₁ : NineHalfEdge (2 * m) := ⟨(C.1 s).1 t, (C.1 s).2.1 t⟩
            let x₂ : NineHalfEdge (2 * m) := ⟨(C.1 s).1 t, (C.1 s).2.2 t⟩
            have hne : x₁ ≠ x₂ := fun h ↦
              (hσ₀C.1 s).2.1 t (heq_iff_eq.mp (Sigma.mk.inj h).2)
            have hsub : ({x₁, x₂} : Finset (NineHalfEdge (2 * m))) ⊆
                (tupleHalfEdges C.1).filter fun x ↦ x.1 = (C.1 s).1 t := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rw [Finset.mem_filter]
              rcases hz with rfl | rfl
              · exact ⟨mem_tupleHalfEdges_iff.mpr ⟨s, t, Or.inl rfl⟩, rfl⟩
              · exact ⟨mem_tupleHalfEdges_iff.mpr ⟨s, t, Or.inr rfl⟩, rfl⟩
            calc 2 = #({x₁, x₂} : Finset (NineHalfEdge (2 * m))) := (Finset.card_pair hne).symm
              _ ≤ #((tupleHalfEdges C.1).filter fun x ↦ x.1 = (C.1 s).1 t) :=
                  Finset.card_le_card hsub
          have hpart := Finset.card_eq_sum_card_fiberwise
            (s := tupleHalfEdges C.1) (t := tupleVertexSet C.1)
            (f := fun x : NineHalfEdge (2 * m) ↦ x.1)
            (fun x hx ↦ by
              rw [← hfib_v]
              exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_singleton.mpr rfl⟩)
          have hsum2 : 2 * #(tupleVertexSet C.1) ≤ #(tupleHalfEdges C.1) := by
            calc 2 * #(tupleVertexSet C.1)
                = ∑ _ ∈ tupleVertexSet C.1, 2 := by
                  rw [Finset.sum_const, smul_eq_mul, mul_comm]
              _ ≤ ∑ v ∈ tupleVertexSet C.1,
                    #((tupleHalfEdges C.1).filter fun x : NineHalfEdge (2 * m) ↦ x.1 = v) :=
                  Finset.sum_le_sum hge2
              _ = #(tupleHalfEdges C.1) := hpart.symm
          rw [card_tupleHalfEdges_eq_two_mul C.2] at hsum2
          omega
        have he_le : #(tupleEdgePairs C.1) ≤ totalCycleLen K j := card_tupleEdgePairs_le C.1
        have he_eq : #(tupleEdgePairs C.1) = totalCycleLen K j := by omega
        rw [he_eq]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
      congr 1
      rw [← Fintype.card_subtype]
      refine Fintype.card_congr
        { toFun := fun ⟨⟨C, h1⟩, h2⟩ ↦ ⟨C, h1, h2⟩
          invFun := fun ⟨C, h1, h2⟩ ↦ ⟨⟨C, h1⟩, h2⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    · let S_over := Finset.univ.filter (fun C : Con ↦ ¬ IsDisjointCycleTuple C.1)
      have hmaps : ∀ C ∈ S_over, #(tupleVertexSet C.1) ∈ Finset.range (totalCycleLen K j) := by
        intro C hC
        rw [Finset.mem_range]
        have hle := card_tupleVertexSet_le C.1
        have hne : #(tupleVertexSet C.1) ≠ totalCycleLen K j := (Finset.mem_filter.mp hC).2
        omega
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      refine Finset.sum_bij
        (fun C hC ↦ (⟨C.1, C.2, (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).2,
          (Finset.mem_filter.mp hC).2⟩ :
          {C : CycleTuple (2 * m) K j //
            IsConsistentCycleTuple C ∧ ¬ IsDisjointCycleTuple C ∧ #(tupleVertexSet C) = v}))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun C₁ _ C₂ _ h ↦ Subtype.ext (Subtype.mk.inj h))
        (fun C _ ↦ ⟨⟨C.1, C.2.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.2.2.1⟩, C.2.2.2⟩,
          Subtype.ext rfl⟩)
        (fun _ _ ↦ rfl)
  rw [← hswap]
  have hterm : ∀ σ ∈ SimpleGraph.pairingFinset (NineHalfEdge (2 * m)),
      (((18 * m - 1)‼ : ℝ))⁻¹ *
        (∏ r : Fin K, ((cycleCount (2 * m) (r.val + 1) σ).descFactorial (j r) : ℝ)) =
      ((∏ r : Fin K, ((2 * (r.val + 1) : ℕ) : ℝ) ^ (j r) *
        ((cycleCount (2 * m) (r.val + 1) σ).descFactorial (j r) : ℝ))) /
      (scaleFac * ((18 * m - 1)‼ : ℝ)) := by
    intro σ _
    rw [Finset.prod_mul_distrib]
    dsimp only [scaleFac]
    field_simp [hscale_ne, hP_pos]
  rw [Finset.mul_sum, Finset.sum_congr rfl hterm, ← Finset.sum_div]

/-- **Condition (a) of Small Subgraph Conditioning**: joint falling-factorial moments of cycle
counts `(X_1(2m), …, X_K(2m))` converge to `∏_{r < K} λ_{r+1}^{j_r}`. -/
theorem tendsto_integral_prod_descFactorial_cycleCount (K : ℕ) (j : Fin K → ℕ) :
    Tendsto
      (fun m : ℕ ↦
        ∫ σ, (∏ r : Fin K, ((cycleCount (2 * m) (r.val + 1) σ).descFactorial (j r) : ℝ))
          ∂(nineConfigMeasure (2 * m)))
      atTop (𝓝 (∏ r : Fin K, (lambdaCycle r.val) ^ (j r))) := by
  classical
  let V_tot := totalCycleLen K j
  let scaleFac : ℝ := ∏ r : Fin K, ((2 * (r.val + 1) : ℕ) : ℝ) ^ (j r)
  have hscale_pos : 0 < scaleFac := Finset.prod_pos fun r _ ↦ by positivity
  have hexp_eq : ∀ m : ℕ, 9 * m ≥ V_tot →
      (∫ σ, (∏ r : Fin K, ((cycleCount (2 * m) (r.val + 1) σ).descFactorial (j r) : ℝ))
        ∂(nineConfigMeasure (2 * m))) =
      (((Fintype.card {C : CycleTuple (2 * m) K j //
          IsConsistentCycleTuple C ∧ IsDisjointCycleTuple C} : ℝ) *
          ((2 * (9 * m - V_tot) - 1)‼ : ℝ)) +
        ∑ v ∈ Finset.range V_tot,
          (∑ C : {C : CycleTuple (2 * m) K j //
            IsConsistentCycleTuple C ∧ ¬ IsDisjointCycleTuple C ∧ #(tupleVertexSet C) = v},
            ((2 * (9 * m - #(tupleEdgePairs C.1)) - 1)‼ : ℝ))) /
        (scaleFac * ((18 * m - 1)‼ : ℝ)) := fun m hmV ↦
    integral_prod_descFactorial_cycleCount_eq m K j hmV
  have hmain_lim : Tendsto
      (fun m : ℕ ↦
        ((Fintype.card {C : CycleTuple (2 * m) K j //
          IsConsistentCycleTuple C ∧ IsDisjointCycleTuple C} : ℝ) *
          ((2 * (9 * m - V_tot) - 1)‼ : ℝ)) /
        (scaleFac * ((18 * m - 1)‼ : ℝ)))
      atTop (𝓝 (∏ r : Fin K, (lambdaCycle r.val) ^ (j r))) := by
    have hlam_prod : (∏ r : Fin K, (lambdaCycle r.val) ^ (j r)) =
        ((8 : ℝ) ^ V_tot) / scaleFac := by
      simp_rw [lambdaCycle_def, div_pow]
      dsimp only [scaleFac, V_tot]
      rw [totalCycleLen_eq, Finset.prod_div_distrib, ← Finset.prod_pow_eq_pow_sum]
      push_cast
      congr 1
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [← pow_mul, mul_comm]
    rw [hlam_prod]
    have hdf_lim : Tendsto
        (fun m : ℕ ↦ ((2 * m).descFactorial V_tot : ℝ) / ((2 * m : ℕ) : ℝ) ^ V_tot)
        atTop (𝓝 1) := by
      have hprod_df : ∀ m : ℕ, ((2 * m).descFactorial V_tot : ℝ) =
          ∏ t ∈ Finset.range V_tot, (((2 * m : ℕ) : ℝ) - (t : ℝ)) := by
        intro m
        induction V_tot with
        | zero => simp
        | succ d ih =>
          rw [Nat.descFactorial_succ, Finset.prod_range_succ, mul_comm, Nat.cast_mul, ih]
          by_cases hd : d ≤ 2 * m
          · rw [Nat.cast_sub hd]
          · have hlt : 2 * m < d := by omega
            rw [Nat.descFactorial_of_lt hlt, Nat.cast_zero] at ih
            rw [← ih, zero_mul, zero_mul]
      have hterm_lim : ∀ t ∈ Finset.range V_tot,
          Tendsto (fun m : ℕ ↦ (((2 * m : ℕ) : ℝ) - (t : ℝ)) / ((2 * m : ℕ) : ℝ))
            atTop (𝓝 1) := by
        intro t _
        have hden_atTop : Tendsto (fun m : ℕ ↦ ((2 * m : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp
            (tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b, fun m hm ↦ by nlinarith⟩)
        have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) - (t : ℝ) / ((2 * m : ℕ) : ℝ)) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
            ((tendsto_const_nhds (x := (t : ℝ))).div_atTop hden_atTop)
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with m hm
        have hm_ne : ((2 * m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hm_ne]
      have hp := tendsto_finset_prod_one (Finset.range V_tot) hterm_lim
      refine hp.congr fun m ↦ ?_
      rw [hprod_df, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
    have hmatch_lim : Tendsto
        (fun m : ℕ ↦
          ((18 * m : ℕ) : ℝ) ^ V_tot * ((2 * (9 * m - V_tot) - 1)‼ : ℝ) /
            ((18 * m - 1)‼ : ℝ))
        atTop (𝓝 1) := by
      have hratio_eq : ∀ m : ℕ, V_tot ≤ 9 * m →
          ((18 * m - 1)‼ : ℝ) =
            ((2 * (9 * m - V_tot) - 1)‼ : ℝ) *
              ∏ t ∈ Finset.range V_tot, (((18 * m : ℕ) : ℝ) - (2 * t + 1 : ℝ)) := by
        induction V_tot with
        | zero =>
          intro m _
          simp
          congr 2
          omega
        | succ d ih =>
          intro m hmV
          have hdV : d ≤ 9 * m := by omega
          rw [ih m hdV, Finset.prod_range_succ, ← mul_assoc, mul_right_comm]
          congr 1
          rcases Nat.eq_or_lt_of_le hmV with h_eq | h_lt
          · have h1 : 9 * m - d = 1 := by omega
            have h2 : 9 * m - (d + 1) = 0 := by omega
            have hdR : (d : ℝ) + 1 = 9 * (m : ℝ) := by exact_mod_cast h_eq
            rw [h1, h2]
            norm_num
            linarith
          · have hsub : 2 * (9 * m - d) - 1 = (2 * (9 * m - (d + 1)) - 1) + 2 := by omega
            rw [hsub, Nat.doubleFactorial_add_two, Nat.cast_mul, mul_comm]
            congr 1
            have hge : 2 * d + 1 ≤ 18 * m := by omega
            have hcast : ((18 * m - (2 * d + 1) : ℕ) : ℝ) =
                ((18 * m : ℕ) : ℝ) - (2 * (d : ℝ) + 1) := by
              rw [Nat.cast_sub hge]
              push_cast
              ring
            rw [← hcast]
            congr 1
            omega
      have hterm_lim : ∀ t ∈ Finset.range V_tot,
          Tendsto (fun m : ℕ ↦
            ((18 * m : ℕ) : ℝ) / (((18 * m : ℕ) : ℝ) - (2 * (t : ℝ) + 1)))
            atTop (𝓝 1) := by
        intro t _
        have hden_atTop : Tendsto (fun m : ℕ ↦ ((18 * m : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp
            (tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b, fun m hm ↦ by nlinarith⟩)
        have hden : Tendsto (fun m : ℕ ↦
            (1 : ℝ) - (2 * (t : ℝ) + 1) / ((18 * m : ℕ) : ℝ)) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
            ((tendsto_const_nhds (x := 2 * (t : ℝ) + 1)).div_atTop hden_atTop)
        have hinv := hden.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
        rw [inv_one] at hinv
        refine hinv.congr' ?_
        filter_upwards [eventually_ge_atTop (t + 1)] with m hm
        have hm_ne : ((18 * m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hsub_ne : ((18 * m : ℕ) : ℝ) - (2 * (t : ℝ) + 1) ≠ 0 := by
          have : (t : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
          push_cast; linarith
        field_simp [hm_ne, hsub_ne]
      have hp := tendsto_finset_prod_one (Finset.range V_tot) hterm_lim
      refine hp.congr' ?_
      filter_upwards [eventually_ge_atTop (V_tot + 1)] with m hm
      have hmV : V_tot ≤ 9 * m := by omega
      rw [hratio_eq m hmV, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
      have hdf_ne : ((2 * (9 * m - V_tot) - 1)‼ : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
      field_simp [hdf_ne]
    have hprod_lim := (hdf_lim.mul hmatch_lim).mul_const (((8 : ℝ) ^ V_tot) / scaleFac)
    rw [one_mul, one_mul] at hprod_lim
    refine hprod_lim.congr' ?_
    filter_upwards [eventually_ge_atTop (V_tot + 1)] with m hm
    have hm2 : V_tot ≤ 2 * m := by omega
    rw [card_disjoint_cycleTuple_eq j hm2]
    push_cast
    have hm_ne : ((2 * m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdf_ne : ((18 * m - 1)‼ : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
    have hm_pow_ne : ((2 * m : ℕ) : ℝ) ^ V_tot ≠ 0 := pow_ne_zero _ hm_ne
    have h72 : (72 : ℝ) ^ V_tot * ((2 * m : ℕ) : ℝ) ^ V_tot =
        (8 : ℝ) ^ V_tot * ((18 * m : ℕ) : ℝ) ^ V_tot := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      push_cast
      ring
    dsimp only [V_tot] at h72 hm_pow_ne ⊢
    push_cast at hm_pow_ne h72
    simp only [div_mul_div_comm]
    rw [div_eq_div_iff
      (mul_ne_zero (mul_ne_zero hm_pow_ne hdf_ne) hscale_pos.ne')
      (mul_ne_zero hscale_pos.ne' hdf_ne)]
    calc ((2 * m).descFactorial (totalCycleLen K j) : ℝ) *
          ((18 * (m : ℝ)) ^ totalCycleLen K j *
            ((2 * (9 * m - totalCycleLen K j) - 1)‼ : ℝ)) *
          (8 : ℝ) ^ totalCycleLen K j *
          (scaleFac * ((18 * m - 1)‼ : ℝ))
        = ((2 * m).descFactorial (totalCycleLen K j) : ℝ) *
            ((2 * (9 * m - totalCycleLen K j) - 1)‼ : ℝ) *
            ((8 : ℝ) ^ totalCycleLen K j * (18 * (m : ℝ)) ^ totalCycleLen K j) *
            scaleFac * ((18 * m - 1)‼ : ℝ) := by ring
      _ = ((2 * m).descFactorial (totalCycleLen K j) : ℝ) *
            ((2 * (9 * m - totalCycleLen K j) - 1)‼ : ℝ) *
            ((72 : ℝ) ^ totalCycleLen K j * (2 * (m : ℝ)) ^ totalCycleLen K j) *
            scaleFac * ((18 * m - 1)‼ : ℝ) := by rw [← h72]
      _ = _ := by ring
  have herr_lim : Tendsto
      (fun m : ℕ ↦
        (∑ v ∈ Finset.range V_tot,
          ∑ C : {C : CycleTuple (2 * m) K j //
            IsConsistentCycleTuple C ∧ ¬ IsDisjointCycleTuple C ∧ #(tupleVertexSet C) = v},
            ((2 * (9 * m - #(tupleEdgePairs C.1)) - 1)‼ : ℝ)) /
        (scaleFac * ((18 * m - 1)‼ : ℝ)))
      atTop (𝓝 0) := by
    simp_rw [Finset.sum_div]
    refine tendsto_finset_sum_zero (Finset.range V_tot) fun v hv ↦ ?_
    have hv_lt : v < V_tot := Finset.mem_range.mp hv
    let C_v := (V_tot + 1 : ℝ) ^ V_tot * (81 : ℝ) ^ V_tot * (2 : ℝ) ^ v / scaleFac
    have h0_lim : Tendsto (fun m : ℕ ↦ C_v / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0_lim ?_ ?_
    · filter_upwards with m
      positivity
    · filter_upwards [eventually_ge_atTop (V_tot + 1)] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hterm_le : ∀ C : {C : CycleTuple (2 * m) K j //
          IsConsistentCycleTuple C ∧ ¬ IsDisjointCycleTuple C ∧ #(tupleVertexSet C) = v},
          ((2 * (9 * m - #(tupleEdgePairs C.1)) - 1)‼ : ℝ) / ((18 * m - 1)‼ : ℝ) ≤
          1 / ((m : ℝ) ^ (v + 1)) := by
        intro C
        have he_ge : v + 1 ≤ #(tupleEdgePairs C.1) := by
          have := card_vertexSet_lt_card_edgePairs_of_overlapping C.2.1 C.2.2.1
          omega
        have he_le : #(tupleEdgePairs C.1) ≤ V_tot := card_tupleEdgePairs_le C.1
        have hdf_ratio : ∀ e : ℕ, e ≤ V_tot →
            ((2 * (9 * m - e) - 1)‼ : ℝ) * ((m : ℝ) ^ e) ≤ ((18 * m - 1)‼ : ℝ) := by
          intro e heV
          induction e with
          | zero =>
            simp only [Nat.sub_zero, pow_zero, mul_one, Nat.cast_le]
            have heq : 2 * (9 * m) - 1 = 18 * m - 1 := by omega
            rw [heq]
          | succ d ih =>
            have hdV : d ≤ V_tot := by omega
            have hstep : (2 * (9 * m - d) - 1)‼ =
                (2 * (9 * m - (d + 1)) - 1)‼ * (2 * (9 * m - d) - 1) := by
              have hsub : 2 * (9 * m - d) - 1 = (2 * (9 * m - (d + 1)) - 1) + 2 := by omega
              rw [hsub, Nat.doubleFactorial_add_two, mul_comm]
            have hm_le_fac : (m : ℝ) ≤ ((2 * (9 * m - d) - 1 : ℕ) : ℝ) := by
              have : m ≤ 2 * (9 * m - d) - 1 := by omega
              exact_mod_cast this
            calc ((2 * (9 * m - (d + 1)) - 1)‼ : ℝ) * ((m : ℝ) ^ (d + 1))
                = (((2 * (9 * m - (d + 1)) - 1)‼ : ℝ) * (m : ℝ)) * ((m : ℝ) ^ d) := by
                  rw [pow_succ', ← mul_assoc]
              _ ≤ (((2 * (9 * m - (d + 1)) - 1)‼ : ℝ) *
                    ((2 * (9 * m - d) - 1 : ℕ) : ℝ)) * ((m : ℝ) ^ d) := by
                  gcongr
              _ = ((2 * (9 * m - d) - 1)‼ : ℝ) * ((m : ℝ) ^ d) := by
                  rw [hstep, Nat.cast_mul]
              _ ≤ ((18 * m - 1)‼ : ℝ) := ih hdV
        have h1 := hdf_ratio #(tupleEdgePairs C.1) he_le
        have hpow_le : (m : ℝ) ^ (v + 1) ≤ (m : ℝ) ^ #(tupleEdgePairs C.1) :=
          pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ m)) he_ge
        have h2 : ((2 * (9 * m - #(tupleEdgePairs C.1)) - 1)‼ : ℝ) * ((m : ℝ) ^ (v + 1)) ≤
            ((18 * m - 1)‼ : ℝ) := by
          nlinarith [show (0 : ℝ) ≤ ((2 * (9 * m - #(tupleEdgePairs C.1)) - 1)‼ : ℝ) by positivity]
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)) (by positivity)]
        linarith
      have hcard_bd :
          (Fintype.card {C : CycleTuple (2 * m) K j //
            IsConsistentCycleTuple C ∧ ¬ IsDisjointCycleTuple C ∧ #(tupleVertexSet C) = v} : ℝ) ≤
          (V_tot + 1 : ℝ) ^ V_tot * (81 : ℝ) ^ V_tot * (2 : ℝ) ^ v * (m : ℝ) ^ v := by
        have hnat := card_overlapping_cycleTuple_le (m := m) j v (by omega)
        have hcast :
            (Fintype.card {C : CycleTuple (2 * m) K j //
              IsConsistentCycleTuple C ∧ ¬ IsDisjointCycleTuple C ∧ #(tupleVertexSet C) = v} : ℝ) ≤
            ((v + 1 : ℕ) : ℝ) ^ V_tot * (81 : ℝ) ^ V_tot * ((2 * m : ℕ) : ℝ) ^ v := by
          exact_mod_cast hnat
        have hv1 : ((v + 1 : ℕ) : ℝ) ^ V_tot ≤ (V_tot + 1 : ℝ) ^ V_tot := by
          gcongr
          exact_mod_cast (by omega : v + 1 ≤ V_tot + 1)
        have h2m : ((2 * m : ℕ) : ℝ) ^ v = (2 : ℝ) ^ v * (m : ℝ) ^ v := by
          push_cast; rw [mul_pow]
        rw [h2m] at hcast
        nlinarith [show (0 : ℝ) ≤ (81 : ℝ) ^ V_tot * ((2 : ℝ) ^ v * (m : ℝ) ^ v) by positivity]
      calc ∑ C : {C : CycleTuple (2 * m) K j //
              IsConsistentCycleTuple C ∧ ¬ IsDisjointCycleTuple C ∧ #(tupleVertexSet C) = v},
            ((2 * (9 * m - #(tupleEdgePairs C.1)) - 1)‼ : ℝ) /
              (scaleFac * ((18 * m - 1)‼ : ℝ))
          = (∑ C : {C : CycleTuple (2 * m) K j //
              IsConsistentCycleTuple C ∧ ¬ IsDisjointCycleTuple C ∧ #(tupleVertexSet C) = v},
              (((2 * (9 * m - #(tupleEdgePairs C.1)) - 1)‼ : ℝ) / ((18 * m - 1)‼ : ℝ))) /
            scaleFac := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun C _ ↦ ?_
              rw [mul_comm scaleFac, ← div_div]
        _ ≤ ((Fintype.card {C : CycleTuple (2 * m) K j //
              IsConsistentCycleTuple C ∧ ¬ IsDisjointCycleTuple C ∧ #(tupleVertexSet C) = v} : ℝ) *
              (1 / ((m : ℝ) ^ (v + 1)))) / scaleFac := by
              refine div_le_div_of_nonneg_right ?_ hscale_pos.le
              calc ∑ C : {C : CycleTuple (2 * m) K j //
                    IsConsistentCycleTuple C ∧ ¬ IsDisjointCycleTuple C ∧ #(tupleVertexSet C) = v},
                    (((2 * (9 * m - #(tupleEdgePairs C.1)) - 1)‼ : ℝ) / ((18 * m - 1)‼ : ℝ))
                  ≤ ∑ _ : {C : CycleTuple (2 * m) K j //
                    IsConsistentCycleTuple C ∧ ¬ IsDisjointCycleTuple C ∧ #(tupleVertexSet C) = v},
                    (1 / ((m : ℝ) ^ (v + 1))) :=
                    Finset.sum_le_sum fun C _ ↦ hterm_le C
                _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (((V_tot + 1 : ℝ) ^ V_tot * (81 : ℝ) ^ V_tot * (2 : ℝ) ^ v * (m : ℝ) ^ v) *
              (1 / ((m : ℝ) ^ (v + 1)))) / scaleFac := by
              gcongr
        _ = C_v / (m : ℝ) := by
              dsimp only [C_v]
              rw [pow_succ']
              field_simp [hscale_pos.ne', hm_pos.ne']
  have htot_lim := hmain_lim.add herr_lim
  rw [add_zero] at htot_lim
  refine htot_lim.congr' ?_
  filter_upwards [eventually_ge_atTop (V_tot + 1)] with m hm
  rw [hexp_eq m (by omega), add_div]

end Papers.arxiv_2210_12103
