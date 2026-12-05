module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Part, "Lower Bounds for Subset Sum in
   Resolution with Modular Counting", arXiv:2202.08214, https://arxiv.org/abs/2202.08214.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_08214.ProverDelayer
public import Papers.arxiv_2202_08214.HardInstances

import Papers.arxiv_2202_08214.AdditiveComb
import Papers.arxiv_2202_08214.SemanticEntailment
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential Lower Bounds for `LinTrees^(p)` and Tree-Like `Res(lin_{𝔽_p})`

This module formalizes Section 5.1.2 (`gacr.tex:745-913`) of Fedor Part, *Lower Bounds for Subset
Sum in Resolution with Modular Counting* (`arXiv:2202.08214`):

1. **Claim `\ref{shortDimClaim}` (`gacr.tex:831-834`)**:
   * `shortDimClaim_literal_counterexample`: compiling counterexample refuting the literal bound
     `ω(P) > d_R * τ_0` (`d_R = 1, τ_0 = 1, n = 2, P = ⟨x_0 + x_1⟩, R = ⟨x_0⟩`).
   * `finrank_shortSubspace_le`: sharp repaired theorem under `(d_R + 1) * τ_0 < d_P`.
2. **Claim `\ref{assignClaim}` (`gacr.tex:785-816`)**: `exists_partialAssign_minWeight_ge`,
   constructing a short partial sub-assignment `ρ ⊆ x₀` killing all narrow equations in `P ⊔ R`.
3. **Theorem `\ref{secondMain}` (`gacr.tex:747-899`)**: `exists_linTree_delayer_omega_d_pow_fifth`,
   constructing for every prime `p ≥ 5` an explicit constant `c > 0` and for every
   `(A, b) ∈ ECC_{n, k, d}` a `LinTrees^(p)` Delayer strategy guaranteeing `⌊c * d^(1/5)⌋₊`
   branching points.
4. **Corollaries `\ref{linTreesLB}` and `\ref{tlResLB}` (`gacr.tex:901-912`)**:
   * `linTree_size_lower_bound` and `linTree_size_lower_bound_eccZero` (`2 ^ Ω(d^(1/5))` and
     `2 ^ Ω((n / log_2 n)^(1/5))` for `LinTrees^(p)`).
   * `treeResLin_size_lower_bound` and `treeResLin_size_lower_bound_eccZero` (`2 ^ Ω(d^(1/5))` and
     `2 ^ Ω((n / log_2 n)^(1/5))` for tree-like `Res(lin_{𝔽_p})`).
-/

public section

namespace Papers.arxiv_2202_08214

open Finset Matrix

/-! ### Claim `\ref{shortDimClaim}`: counterexample to literal statement and sharp repair -/

/-- Counterexample to the literal Claim `\ref{shortDimClaim}` (`gacr.tex:831-834`): for any prime
`p`, taking `n = 2`, `τ₀ = 1`, `P = ⟨x₀ + x₁ = 0⟩` (`ω(P) = 2 > 1 = d_R * τ₀`) and
`R = ⟨x₀ = 0⟩` (`d_R = 1`), the subspace `[P + R]_{ω ≤ 1}` contains both `x₀ = 0` and `x₁ = 0`, so
its dimension is `2 > 1 = d_R`. -/
theorem shortDimClaim_literal_counterexample {p : ℕ} [Fact p.Prime] :
    ∃ (P R : Submodule (ZMod p) (LinEq p 2)),
      HasMinWeight P 2 ∧
      Module.finrank (ZMod p) R = 1 ∧
      Module.finrank (ZMod p) R * 1 < 2 ∧
      Module.finrank (ZMod p) R < Module.finrank (ZMod p) (shortSubspace (P ⊔ R) 1) := by
  let e_sum : LinEq p 2 := ⟨fun _ ↦ 1, 0⟩
  let e0 : LinEq p 2 := LinEq.varEq (p := p) 0 0
  let e1 : LinEq p 2 := LinEq.varEq (p := p) 1 0
  let P : Submodule (ZMod p) (LinEq p 2) := Submodule.span (ZMod p) {e_sum}
  let R : Submodule (ZMod p) (LinEq p 2) := Submodule.span (ZMod p) {e0}
  have he0_ne : e0 ≠ 0 := by
    intro h0
    have := congrFun (congrArg LinEq.coeff h0) 0
    simp [e0, LinEq.varEq_coeff] at this
  have hdimR : Module.finrank (ZMod p) R = 1 := finrank_span_singleton he0_ne
  have hminP : HasMinWeight P 2 := by
    rw [hasMinWeight_iff]
    intro e he hne
    rw [Submodule.mem_span_singleton] at he
    obtain ⟨c, rfl⟩ := he
    have hc : c ≠ 0 := fun h0 ↦ hne (by simp [h0])
    rw [LinEq.weight_eq_hammingNorm]
    have hcard : hammingNorm (c • e_sum).coeff = 2 := by
      simp only [hammingNorm, LinEq.smul_coeff, Pi.smul_apply, smul_eq_mul, e_sum, mul_one]
      have hfilt : (Finset.univ.filter fun _ : Fin 2 ↦ c ≠ 0) = Finset.univ := by
        ext i; simp [hc]
      rw [hfilt]; decide
    omega
  have he0_mem : e0 ∈ shortSubspace (P ⊔ R) 1 := by
    refine mem_shortSubspace_of_weight_le (Submodule.mem_sup_right (Submodule.subset_span rfl)) ?_
    rw [LinEq.weight_eq_hammingNorm]
    have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ e0.coeff j ≠ 0) = {0} := by
      ext j; fin_cases j <;> simp [e0, LinEq.varEq_coeff]
    simp [hammingNorm, hfilt]
  have he1_mem : e1 ∈ shortSubspace (P ⊔ R) 1 := by
    have he1_eq : e1 = e_sum - e0 := by
      ext j
      · fin_cases j <;> simp [e1, e_sum, e0, LinEq.varEq_coeff]
      · simp [e1, e_sum, e0]
    refine mem_shortSubspace_of_weight_le ?_ ?_
    · rw [he1_eq]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.subset_span rfl))
        (Submodule.mem_sup_right (Submodule.subset_span rfl))
    · rw [LinEq.weight_eq_hammingNorm]
      have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ e1.coeff j ≠ 0) = {1} := by
        ext j; fin_cases j <;> simp [e1, LinEq.varEq_coeff]
      simp [hammingNorm, hfilt]
  have hli : LinearIndependent (ZMod p) (fun i : Fin 2 ↦ if i = 0 then e0 else e1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hcoeff := congrArg LinEq.coeff hc
    fin_cases i
    · have := congrFun hcoeff 0
      simpa [Fin.sum_univ_two, e0, e1, LinEq.varEq_coeff] using this
    · have := congrFun hcoeff 1
      simpa [Fin.sum_univ_two, e0, e1, LinEq.varEq_coeff] using this
  have hdim_short : 2 ≤ Module.finrank (ZMod p) (shortSubspace (P ⊔ R) 1) := by
    have hspan_le : Submodule.span (ZMod p) (Set.range fun i : Fin 2 ↦ if i = 0 then e0 else e1) ≤
        shortSubspace (P ⊔ R) 1 := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · simpa using he0_mem
      · simpa using he1_mem
    have hfin := Submodule.finrank_mono hspan_le
    rw [finrank_span_eq_card hli, Fintype.card_fin] at hfin
    exact hfin
  exact ⟨P, R, hminP, hdimR, by omega, by omega⟩

/-- **Repaired Claim `\ref{shortDimClaim}` (`gacr.tex:831-834`)**: if `HasMinWeight P d_P` and
`(dim R + 1) * τ₀ < d_P`, then `dim ([P + R]_{ω ≤ τ₀}) ≤ dim R`. -/
theorem finrank_shortSubspace_le {p n d_P τ₀ : ℕ} [Fact p.Prime]
    {P R : Submodule (ZMod p) (LinEq p n)}
    (hP : HasMinWeight P d_P)
    (hgt : (Module.finrank (ZMod p) R + 1) * τ₀ < d_P) :
    Module.finrank (ZMod p) (shortSubspace (P ⊔ R) τ₀) ≤ Module.finrank (ZMod p) R := by
  classical
  set d_R := Module.finrank (ZMod p) R
  by_contra hnot
  push Not at hnot
  let S : Set (LinEq p n) := {e ∈ P ⊔ R | e.weight ≤ τ₀}
  obtain ⟨I, hIsub, hspI, hliI⟩ := exists_linearIndependent (ZMod p) S
  have hsp_eq : Submodule.span (ZMod p) I = shortSubspace (P ⊔ R) τ₀ := by
    rw [shortSubspace_eq_span]; exact hspI
  have hIcard : Fintype.card I = Module.finrank (ZMod p) (shortSubspace (P ⊔ R) τ₀) := by
    have h := finrank_span_eq_card hliI
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hsp_eq] at h
    exact h.symm
  have hcard_ge : d_R + 1 ≤ Fintype.card I := by omega
  -- Pick `d_R + 1` distinct elements from `I`.
  let eI : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let v : Fin (d_R + 1) → LinEq p n := fun j ↦ (eI ⟨j.1, by omega⟩).1
  have hv_li : LinearIndependent (ZMod p) v := by
    refine hliI.comp (fun j : Fin (d_R + 1) ↦ eI ⟨j.1, by omega⟩) ?_
    intro j₁ j₂ h
    have h' := eI.injective h
    exact Fin.ext (Fin.mk.inj h')
  let Q : Submodule (ZMod p) (LinEq p n) := Submodule.span (ZMod p) (Set.range v)
  have hQ_le : Q ≤ P ⊔ R := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact (hIsub (eI ⟨j.1, by omega⟩).2).1
  have hQ_dim : Module.finrank (ZMod p) Q = d_R + 1 := by
    rw [finrank_span_eq_card hv_li, Fintype.card_fin]
  have hQ_wt : ∀ u ∈ Q, u.weight ≤ (d_R + 1) * τ₀ := by
    intro u hu
    rw [Submodule.mem_span_range_iff_exists_fun] at hu
    obtain ⟨c, rfl⟩ := hu
    have hsub_supp : ∀ (T : Finset (Fin (d_R + 1))),
        (∑ j ∈ T, c j • v j).weight ≤ ∑ j ∈ T, (v j).weight := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp [LinEq.weight_eq_hammingNorm]
      | @insert j T' hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj]
        have h1 := LinEq.weight_add_le (c j • v j) (∑ k ∈ T', c k • v k)
        have h2 := LinEq.weight_smul_le (c j) (v j)
        omega
    have hsum_le : ∑ j : Fin (d_R + 1), (v j).weight ≤ (d_R + 1) * τ₀ := by
      calc ∑ j : Fin (d_R + 1), (v j).weight
          ≤ ∑ _j : Fin (d_R + 1), τ₀ :=
            Finset.sum_le_sum fun j _ ↦ (hIsub (eI ⟨j.1, by omega⟩).2).2
        _ = (d_R + 1) * τ₀ := by simp
    exact (hsub_supp Finset.univ).trans hsum_le
  have hdisj : P ⊓ Q = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u ⟨huP, huQ⟩
    by_contra hu0
    have h1 := hP.le_weight huP hu0
    have h2 := hQ_wt u huQ
    omega
  have hdim_sup : Module.finrank (ZMod p) (P ⊔ Q : Submodule (ZMod p) _) =
      Module.finrank (ZMod p) P + Module.finrank (ZMod p) Q := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq P Q
    rw [hdisj, finrank_bot, add_zero] at h
    exact h
  have hle_sup : P ⊔ Q ≤ P ⊔ R := sup_le le_sup_left hQ_le
  have hdim_le : Module.finrank (ZMod p) (P ⊔ Q : Submodule (ZMod p) _) ≤
      Module.finrank (ZMod p) (P ⊔ R : Submodule (ZMod p) _) :=
    Submodule.finrank_mono hle_sup
  have hPR_le : Module.finrank (ZMod p) (P ⊔ R : Submodule (ZMod p) _) ≤
      Module.finrank (ZMod p) P + d_R := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq P R
    omega
  omega

/-! ### Claim `\ref{assignClaim}` (`gacr.tex:785-816`) -/

/-- Support of the coefficient vector of a linear equation `e`. -/
private def coeffSupp {p n : ℕ} (e : LinEq p n) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ e.coeff i ≠ 0

private theorem card_coeffSupp {p n : ℕ} (e : LinEq p n) : (coeffSupp e).card = e.weight := by
  rw [LinEq.weight_eq_hammingNorm]; rfl

/-- **Claim `\ref{assignClaim}` (`gacr.tex:785-816`)**: given subspaces `P, R ≤ LinEq p n` with
`HasMinWeight P d_P`, `d_R := dim R`, `τ₀ ≥ 1`, `(d_R + 1) * τ₀ < d_P`, and a 0-1 satisfying
assignment `x₀` for `[P + R]_{ω ≤ (d_R + 1) * τ₀}` (in particular for `[P + R]_{ω ≤ 2 * d_R * τ₀}`
when `d_R ≥ 1`), there exists a partial sub-assignment `ρ` agreeing with `x₀` such that
`|supp(ρ)| ≤ d_R * τ₀` and `HasMinWeight ((P ⊔ R).map (restrictLin ρ)) τ₀`. -/
theorem exists_partialAssign_minWeight_ge {p n d_P τ₀ : ℕ} [Fact p.Prime]
    {P R : Submodule (ZMod p) (LinEq p n)}
    (hP : HasMinWeight P d_P)
    (hgt : (Module.finrank (ZMod p) R + 1) * τ₀ < d_P)
    {x₀ : Fin n → Bool}
    (hx₀ : ∀ e ∈ shortSubspace (P ⊔ R) ((Module.finrank (ZMod p) R + 1) * τ₀), e.BoolSat x₀) :
    ∃ ρ : PartialAssign n, ρ.Agrees x₀ ∧ ρ.supp.card ≤ Module.finrank (ZMod p) R * τ₀ ∧
      HasMinWeight ((P ⊔ R).map (LinEq.restrictLin ρ)) τ₀ := by
  classical
  set d_R := Module.finrank (ZMod p) R
  -- Consider all subsets `S ⊆ Fin n` obtained as the union of supports of a linearly independent
  -- sequence `e_0, ..., e_{s-1} ∈ P ⊔ R` where each `e_j` has `(e_j|_{ρ_j}).weight < τ₀` and `> 0`.
  -- Induct on `k` (`0 ≤ k ≤ d_R`), stopping early as soon as no narrow equation exists.
  have hstep : ∀ k ≤ d_R,
      (∃ ρ : PartialAssign n, ρ.Agrees x₀ ∧ ρ.supp.card ≤ k * τ₀ ∧
        HasMinWeight ((P ⊔ R).map (LinEq.restrictLin ρ)) τ₀) ∨
      (∃ (S : Finset (Fin n)) (vs : Fin k → LinEq p n),
        S.card ≤ k * τ₀ ∧
        (∀ j, vs j ∈ P ⊔ R) ∧
        (∀ j, coeffSupp (vs j) ⊆ S) ∧
        LinearIndependent (ZMod p) vs) := by
    intro k
    induction k with
    | zero =>
      intro _
      right
      exact ⟨∅, Fin.elim0, by simp, fun j ↦ j.elim0, fun j ↦ j.elim0,
        linearIndependent_empty_type⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨ρ, hag, hcard, hmin⟩ | ⟨S, vs, hScard, hvs_mem, hvs_supp, hvs_li⟩
      · exact Or.inl ⟨ρ, hag, hcard.trans (Nat.mul_le_mul_right τ₀ (Nat.le_succ k)), hmin⟩
      · let ρ : PartialAssign n := PartialAssign.ofFunOn S x₀
        have hρ_ag : ρ.Agrees x₀ := PartialAssign.agrees_ofFunOn S x₀
        have hρ_supp : ρ.supp = S := PartialAssign.supp_ofFunOn S x₀
        by_cases hgood : HasMinWeight ((P ⊔ R).map (LinEq.restrictLin ρ)) τ₀
        · exact Or.inl ⟨ρ, hρ_ag,
            (by rw [hρ_supp]; exact hScard.trans (Nat.mul_le_mul_right τ₀ (Nat.le_succ k))), hgood⟩
        · rw [hasMinWeight_iff] at hgood
          push Not at hgood
          obtain ⟨u, hu_mem, hu_ne, hu_lt⟩ := hgood
          obtain ⟨e, hePR, rfl⟩ := Submodule.mem_map.mp hu_mem
          -- Show `e.weight < (d_R + 1) * τ₀`, so `x₀` satisfies `e`, hence `(e|_ρ).coeff ≠ 0`!
          have he_wt : e.weight ≤ (d_R + 1) * τ₀ := by
            have h1 := LinEq.weight_le_weight_restrictLin_add_card_supp ρ e
            rw [hρ_supp] at h1
            have : k * τ₀ + τ₀ = (k + 1) * τ₀ := by ring
            have : (k + 1) * τ₀ ≤ (d_R + 1) * τ₀ := Nat.mul_le_mul_right τ₀ (by omega)
            omega
          have he_sat : e.BoolSat x₀ :=
            hx₀ e (mem_shortSubspace_of_weight_le hePR he_wt)
          have hu_sat : (LinEq.restrictLin ρ e).BoolSat x₀ := by
            have hext : ρ.extend x₀ = x₀ := PartialAssign.extend_eq_self_of_agrees hρ_ag
            rw [LinEq.boolSat_restrictLin_extend_iff, hext]
            exact he_sat
          have hu_coeff_ne : (LinEq.restrictLin ρ e).coeff ≠ 0 := by
            intro h0
            apply hu_ne
            have hrhs : (LinEq.restrictLin ρ e).rhs = 0 := by
              have h := (LinEq.boolSat_iff _ _).mp hu_sat
              rw [LinEq.evalForm_eq_sum, h0] at h
              simpa using h.symm
            exact LinEq.ext h0 hrhs
          -- Therefore `∃ i ∉ S, e.coeff i ≠ 0`!
          have hi_ex : ∃ i : Fin n, i ∉ S ∧ e.coeff i ≠ 0 := by
            by_contra hall; push Not at hall
            apply hu_coeff_ne
            funext i
            rw [LinEq.restrictLin_coeff]
            by_cases hi : i ∈ S
            · have his : (ρ i).isSome = true := (PartialAssign.mem_supp_iff ρ i).mp (hρ_supp ▸ hi)
              simp [his]
            · have his : (ρ i).isSome = false := by
                cases h : (ρ i).isSome
                · rfl
                · exact absurd ((PartialAssign.mem_supp_iff ρ i).mpr h) (hρ_supp ▸ hi)
              simp [his, hall i hi]
          obtain ⟨i₀, hi₀_notS, hi₀_ne⟩ := hi_ex
          -- Hence `e ∉ Submodule.span (ZMod p) (Set.range vs)`!
          have he_notSpan : e ∉ Submodule.span (ZMod p) (Set.range vs) := by
            intro hmem
            rw [Submodule.mem_span_range_iff_exists_fun] at hmem
            obtain ⟨c, hc⟩ := hmem
            have h0 : e.coeff i₀ = 0 := by
              rw [← hc, LinEq.sum_coeff, Finset.sum_apply]
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              have hj0 : (vs j).coeff i₀ = 0 := by
                by_contra hne
                exact hi₀_notS (hvs_supp j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
              simp [hj0]
            exact hi₀_ne h0
          -- Extend `S` by `coeffSupp (LinEq.restrictLin ρ e)` and `vs` by `e`!
          let S' : Finset (Fin n) := S ∪ coeffSupp (LinEq.restrictLin ρ e)
          let vs' : Fin (k + 1) → LinEq p n := Fin.snoc vs e
          have hS'_card : S'.card ≤ (k + 1) * τ₀ := by
            have h1 : S'.card ≤ S.card + (coeffSupp (LinEq.restrictLin ρ e)).card :=
              Finset.card_union_le _ _
            rw [card_coeffSupp] at h1
            have : (k + 1) * τ₀ = k * τ₀ + τ₀ := by ring
            omega
          have hvs'_supp : ∀ j : Fin (k + 1), coeffSupp (vs' j) ⊆ S' := by
            intro j
            refine Fin.lastCases ?_ (fun j' ↦ ?_) j
            · simp only [vs', Fin.snoc_last]
              intro i hi
              by_cases hiS : i ∈ S
              · exact Finset.mem_union_left _ hiS
              · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
                have hnot : (ρ i).isSome = false := by
                  cases h : (ρ i).isSome
                  · rfl
                  · exact absurd ((PartialAssign.mem_supp_iff ρ i).mpr h) (hρ_supp ▸ hiS)
                simpa [LinEq.restrictLin_coeff, hnot] using (Finset.mem_filter.mp hi).2
            · simp only [vs', Fin.snoc_castSucc]
              exact (hvs_supp j').trans Finset.subset_union_left
          have hvs'_li : LinearIndependent (ZMod p) vs' := by
            rw [Fintype.linearIndependent_iff]
            intro c hc
            rw [Fin.sum_univ_castSucc] at hc
            simp only [vs', Fin.snoc_castSucc, Fin.snoc_last] at hc
            have hlast0 : c (Fin.last k) = 0 := by
              by_contra hne
              apply he_notSpan
              have he_eq : e = ∑ j : Fin k, (-(c (Fin.last k))⁻¹ * c j.castSucc) • vs j := by
                have h1 : c (Fin.last k) • e = -(∑ j : Fin k, c j.castSucc • vs j) :=
                  eq_neg_of_add_eq_zero_right hc
                have h2 := congrArg ((c (Fin.last k))⁻¹ • ·) h1
                rw [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_neg, Finset.smul_sum] at h2
                rw [h2, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [smul_smul, neg_mul, neg_smul]
              rw [he_eq]
              exact Submodule.sum_mem _ fun j _ ↦
                Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
            rw [hlast0, zero_smul, add_zero] at hc
            have hprev0 := Fintype.linearIndependent_iff.mp hvs_li (fun j ↦ c j.castSucc) hc
            intro j
            exact Fin.lastCases hlast0 hprev0 j
          refine Or.inr ⟨S', vs', hS'_card, fun j ↦
            Fin.lastCases (by simpa [vs'] using hePR) (fun j' ↦ by simpa [vs'] using hvs_mem j') j,
            hvs'_supp, hvs'_li⟩
  -- Apply `hstep d_R le_rfl`: the right branch gives `d_R + 1` linearly independent vectors in
  -- `P ⊔ R` supported inside `≤ (d_R + 1) * τ₀ < d_P`, contradiction.
  rcases hstep d_R le_rfl with ⟨ρ, hag, hcard, hmin⟩ | ⟨S, vs, hScard, hvs_mem, hvs_supp, hvs_li⟩
  · exact ⟨ρ, hag, hcard, hmin⟩
  · let ρ : PartialAssign n := PartialAssign.ofFunOn S x₀
    have hρ_ag : ρ.Agrees x₀ := PartialAssign.agrees_ofFunOn S x₀
    have hρ_supp : ρ.supp = S := PartialAssign.supp_ofFunOn S x₀
    refine ⟨ρ, hρ_ag, by rw [hρ_supp]; exact hScard, ?_⟩
    by_contra hnot
    rw [hasMinWeight_iff] at hnot
    push Not at hnot
    obtain ⟨u, hu_mem, hu_ne, hu_lt⟩ := hnot
    obtain ⟨e, hePR, rfl⟩ := Submodule.mem_map.mp hu_mem
    have he_wt : e.weight ≤ (d_R + 1) * τ₀ := by
      have h1 := LinEq.weight_le_weight_restrictLin_add_card_supp ρ e
      rw [hρ_supp] at h1
      have : d_R * τ₀ + τ₀ = (d_R + 1) * τ₀ := by ring
      omega
    have he_sat : e.BoolSat x₀ := hx₀ e (mem_shortSubspace_of_weight_le hePR he_wt)
    have hu_sat : (LinEq.restrictLin ρ e).BoolSat x₀ := by
      have hext : ρ.extend x₀ = x₀ := PartialAssign.extend_eq_self_of_agrees hρ_ag
      rw [LinEq.boolSat_restrictLin_extend_iff, hext]
      exact he_sat
    have hu_coeff_ne : (LinEq.restrictLin ρ e).coeff ≠ 0 := by
      intro h0
      apply hu_ne
      have hrhs : (LinEq.restrictLin ρ e).rhs = 0 := by
        have h := (LinEq.boolSat_iff _ _).mp hu_sat
        rw [LinEq.evalForm_eq_sum, h0] at h
        simpa using h.symm
      exact LinEq.ext h0 hrhs
    have hi_ex : ∃ i : Fin n, i ∉ S ∧ e.coeff i ≠ 0 := by
      by_contra hall; push Not at hall
      apply hu_coeff_ne
      funext i
      rw [LinEq.restrictLin_coeff]
      by_cases hi : i ∈ S
      · have his : (ρ i).isSome = true := (PartialAssign.mem_supp_iff ρ i).mp (hρ_supp ▸ hi)
        simp [his]
      · have his : (ρ i).isSome = false := by
          cases h : (ρ i).isSome
          · rfl
          · exact absurd ((PartialAssign.mem_supp_iff ρ i).mpr h) (hρ_supp ▸ hi)
        simp [his, hall i hi]
    obtain ⟨i₀, hi₀_notS, hi₀_ne⟩ := hi_ex
    have he_notSpan : e ∉ Submodule.span (ZMod p) (Set.range vs) := by
      intro hmem
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨c, hc⟩ := hmem
      have h0 : e.coeff i₀ = 0 := by
        rw [← hc, LinEq.sum_coeff, Finset.sum_apply]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hj0 : (vs j).coeff i₀ = 0 := by
          by_contra hne
          exact hi₀_notS (hvs_supp j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
        simp [hj0]
      exact hi₀_ne h0
    let S' : Finset (Fin n) := S ∪ coeffSupp (LinEq.restrictLin ρ e)
    let vs' : Fin (d_R + 1) → LinEq p n := Fin.snoc vs e
    have hS'_card : S'.card ≤ (d_R + 1) * τ₀ := by
      have h1 : S'.card ≤ S.card + (coeffSupp (LinEq.restrictLin ρ e)).card :=
        Finset.card_union_le _ _
      rw [card_coeffSupp] at h1
      have : (d_R + 1) * τ₀ = d_R * τ₀ + τ₀ := by ring
      omega
    have hvs'_supp : ∀ j : Fin (d_R + 1), coeffSupp (vs' j) ⊆ S' := by
      intro j
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp only [vs', Fin.snoc_last]
        intro i hi
        by_cases hiS : i ∈ S
        · exact Finset.mem_union_left _ hiS
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          have hnot : (ρ i).isSome = false := by
            cases h : (ρ i).isSome
            · rfl
            · exact absurd ((PartialAssign.mem_supp_iff ρ i).mpr h) (hρ_supp ▸ hiS)
          simpa [LinEq.restrictLin_coeff, hnot] using (Finset.mem_filter.mp hi).2
      · simp only [vs', Fin.snoc_castSucc]
        exact (hvs_supp j').trans Finset.subset_union_left
    have hvs'_li : LinearIndependent (ZMod p) vs' := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_castSucc] at hc
      simp only [vs', Fin.snoc_castSucc, Fin.snoc_last] at hc
      have hlast0 : c (Fin.last d_R) = 0 := by
        by_contra hne
        apply he_notSpan
        have he_eq : e = ∑ j : Fin d_R, (-(c (Fin.last d_R))⁻¹ * c j.castSucc) • vs j := by
          have h1 : c (Fin.last d_R) • e = -(∑ j : Fin d_R, c j.castSucc • vs j) :=
            eq_neg_of_add_eq_zero_right hc
          have h2 := congrArg ((c (Fin.last d_R))⁻¹ • ·) h1
          rw [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_neg, Finset.smul_sum] at h2
          rw [h2, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_smul, neg_mul, neg_smul]
        rw [he_eq]
        exact Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      rw [hlast0, zero_smul, add_zero] at hc
      have hprev0 := Fintype.linearIndependent_iff.mp hvs_li (fun j ↦ c j.castSucc) hc
      intro j
      exact Fin.lastCases hlast0 hprev0 j
    let Q : Submodule (ZMod p) (LinEq p n) := Submodule.span (ZMod p) (Set.range vs')
    have hQ_le : Q ≤ P ⊔ R := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact Fin.lastCases (by simpa [vs'] using hePR) (fun j' ↦ by simpa [vs'] using hvs_mem j') j
    have hQ_dim : Module.finrank (ZMod p) Q = d_R + 1 := by
      rw [finrank_span_eq_card hvs'_li, Fintype.card_fin]
    have hdisj : P ⊓ Q = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro w ⟨hwP, hwQ⟩
      by_contra hw0
      change w ∈ Submodule.span (ZMod p) (Set.range vs') at hwQ
      rw [Submodule.mem_span_range_iff_exists_fun] at hwQ
      obtain ⟨c, rfl⟩ := hwQ
      have hsupp_w : coeffSupp (∑ j : Fin (d_R + 1), c j • vs' j) ⊆ S' := by
        intro i hi
        by_contra hi'
        have hzero : (∑ j : Fin (d_R + 1), c j • vs' j).coeff i = 0 := by
          rw [LinEq.sum_coeff, Finset.sum_apply]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hj0 : (vs' j).coeff i = 0 := by
            by_contra hne
            exact hi' (hvs'_supp j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
          simp [hj0]
        exact (Finset.mem_filter.mp hi).2 hzero
      have hwt_w : (∑ j : Fin (d_R + 1), c j • vs' j).weight ≤ (d_R + 1) * τ₀ := by
        rw [← card_coeffSupp]
        exact (Finset.card_le_card hsupp_w).trans hS'_card
      have hge := hP.le_weight hwP hw0
      omega
    have hdim_sup : Module.finrank (ZMod p) (P ⊔ Q : Submodule (ZMod p) _) =
        Module.finrank (ZMod p) P + Module.finrank (ZMod p) Q := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq P Q
      rw [hdisj, finrank_bot, add_zero] at h
      exact h
    have hle_sup := Submodule.finrank_mono (sup_le le_sup_left hQ_le)
    have hPR_le : Module.finrank (ZMod p) (P ⊔ R : Submodule (ZMod p) _) ≤
        Module.finrank (ZMod p) P + d_R := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq P R
      omega
    omega

/-! ### Submodule form of Theorem `\ref{eccSat}` and field-lift helper -/

/-- Submodule form of Theorem `\ref{eccSat}`: every subspace `Q ≤ LinEq p n` with
`HasMinWeight Q τ` and `C_E p * (dim Q)^3 ≤ τ` is 0-1 satisfiable. -/
private theorem boolSatSet_of_hasMinWeight_submodule {p n τ : ℕ} [Fact p.Prime]
    {Q : Submodule (ZMod p) (LinEq p n)} (hQ : HasMinWeight Q τ)
    (hτ : C_E p * (Module.finrank (ZMod p) Q : ℝ) ^ 3 ≤ (τ : ℝ)) :
    BoolSatSet (Q : Set (LinEq p n)) := by
  classical
  set m := Module.finrank (ZMod p) Q
  let B : Module.Basis (Fin m) (ZMod p) Q := Module.finBasisOfFinrankEq (ZMod p) Q rfl
  let M : Matrix (Fin m) (Fin n) (ZMod p) := Matrix.of fun i j ↦ (B i).1.coeff j
  let a : Fin m → ZMod p := fun i ↦ (B i).1.rhs
  have hM : HasMatrixMinDist M τ := by
    rw [hasMatrixMinDist_iff]
    intro y hy
    let u : LinEq p n := ∑ i : Fin m, y i • (B i).1
    have huQ : u ∈ Q := Submodule.sum_mem _ fun i _ ↦ Q.smul_mem _ (B i).2
    have hu_ne : u ≠ 0 := by
      intro h0
      have hB0 : ∑ i : Fin m, y i • B i = 0 := Subtype.ext (by simpa [u] using h0)
      exact hy (funext (Fintype.linearIndependent_iff.mp B.linearIndependent y hB0))
    have hcoeff : u.coeff = y ᵥ* M := by
      funext j; simp [u, M, Matrix.vecMul, dotProduct, Finset.sum_apply]
    rw [← hcoeff, ← LinEq.weight_eq_hammingNorm]
    exact hQ.le_weight huQ hu_ne
  obtain ⟨x, hx⟩ := eccSat hM hτ a
  rw [boolSatSet_iff]
  refine ⟨x, fun u hu ↦ ?_⟩
  let y : Fin m → ZMod p := fun i ↦ B.repr ⟨u, hu⟩ i
  have hcomb : (⟨u, hu⟩ : Q) = ∑ i : Fin m, y i • B i := (B.sum_repr ⟨u, hu⟩).symm
  have hu_eq : u = ∑ i : Fin m, y i • (B i).1 := by
    simpa using congrArg (Subtype.val (p := (· ∈ Q))) hcomb
  have hrow_sat : ∀ i : Fin m, (B i).1.BoolSat x := fun i ↦ by
    rw [LinEq.boolSat_iff, LinEq.evalForm_eq_sum]
    simpa [M, a, Matrix.mulVec, dotProduct] using congrFun hx i
  rw [hu_eq]
  exact LinEq.boolSat_mem_span (S := Set.range fun i : Fin m ↦ (B i).1)
    (by rintro _ ⟨i, rfl⟩; exact hrow_sat i)
    (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

/-- Lifting a field solution of `e|_ρ` back to a field solution of `e`. -/
private theorem eval_restrictLin_extendField_iff {p n : ℕ} (ρ : PartialAssign n)
    (z : Fin n → ZMod p) (e : LinEq p n) :
    (LinEq.restrictLin ρ e).Eval z ↔
      e.Eval (fun i ↦ match ρ i with | some b => boolToZMod p b | none => z i) := by
  rw [LinEq.eval_iff, LinEq.eval_iff, LinEq.evalForm_eq_sum, LinEq.evalForm_eq_sum,
    LinEq.restrictLin_rhs]
  have hsum :
      (∑ i : Fin n, e.coeff i *
          (match ρ i with | some b => boolToZMod p b | none => z i)) =
      (∑ i : Fin n, (LinEq.restrictLin ρ e).coeff i * z i) +
      (∑ i : Fin n, evalAssignTerm p (e.coeff i) (ρ i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases h : ρ i with
    | none => simp [LinEq.restrictLin_coeff, h]
    | some b => simp [LinEq.restrictLin_coeff, h]
  rw [hsum]
  constructor <;> intro h <;> linear_combination h

/-! ### Theorem `\ref{secondMain}` (`gacr.tex:747-899`) -/

/-- Explicit positive constant `c_p = (1 / 16) * C_I(p)^(-1/3)` for Theorem `\ref{secondMain}`. -/
noncomputable def secondMainConst (p : ℕ) : ℝ :=
  (1 / 16 : ℝ) * (C_I p) ^ (-(1 / 3 : ℝ))

theorem secondMainConst_pos {p : ℕ} (hp2 : 2 ≤ p) : 0 < secondMainConst p := by
  rw [secondMainConst]
  have hCI : 0 < C_I p := C_I_pos hp2
  positivity

/-- Bundled asymptotic parameter inequalities for Theorem `\ref{secondMain}`. -/
private structure SecondMainParams (p d h : ℕ) where
  τ : ℕ
  τ₁ : ℕ
  τ₂ : ℕ
  hτ_lt_d : τ < d
  hτ₁_pos : 1 ≤ τ₁
  hτ₂_pos : 1 ≤ τ₂
  h2p_lt_τ : 2 * (p - 1) < τ
  h_shortDim_bound : ∀ s ≤ h, (s + 1) * τ < d
  h_assign1_bound : ∀ s ≤ h, (s + 1) * τ₁ ≤ τ ∧ (s + 1) * τ₁ < d
  h_assign2_bound : ∀ s ≤ h, (s + 1) * τ₂ ≤ τ / 2 ∧ (s + 1) * τ₂ < d
  h_CI_le_τ₁ : ∀ m ≤ h, C_I p * (m : ℝ) ^ 3 ≤ (τ₁ : ℝ)
  h_CE_le_τ₂ : ∀ m ≤ h, C_E p * (m : ℝ) ^ 3 ≤ (τ₂ : ℝ)

private theorem exists_secondMainParams {p d : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hh_pos : 1 ≤ ⌊secondMainConst p * (d : ℝ) ^ (1 / 5 : ℝ)⌋₊) :
    Nonempty (SecondMainParams p d ⌊secondMainConst p * (d : ℝ) ^ (1 / 5 : ℝ)⌋₊) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set h : ℕ := ⌊secondMainConst p * (d : ℝ) ^ (1 / 5 : ℝ)⌋₊
  have hCI_pos : 0 < C_I p := C_I_pos hp2
  have hCE_ge : (3 / 2 : ℝ) * (p : ℝ) < C_E p := by
    have h1 := p_mul_log_le_C_E hp2
    have hlog5 : (3 / 2 : ℝ) < Real.log (p : ℝ) := by
      have hp5R : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
      have h5 : Real.exp (3 / 2 : ℝ) < 5 := by
        have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
        have he1_nn : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
        have hsq : Real.exp (3 / 2 : ℝ) ^ 2 = Real.exp 1 ^ 3 := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
        have h3 : Real.exp 1 ^ 3 < 25 := by
          calc Real.exp 1 ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 := pow_le_pow_left₀ he1_nn he1.le 3
            _ < 25 := by norm_num
        nlinarith only [hsq, h3, Real.exp_pos (3 / 2 : ℝ)]
      exact (Real.lt_log_iff_exp_lt (by linarith)).mpr (h5.trans_le hp5R)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    nlinarith only [h1, hlog5, hp_pos]
  have hCI_ge : 9 * (p : ℝ) < C_I p := by rw [C_I_eq]; linarith only [hCE_ge]
  have hCI_gt_45 : (45 : ℝ) < C_I p := by
    have hp5R : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    linarith only [hCI_ge, hp5R]
  set X : ℝ := (d : ℝ) ^ (1 / 5 : ℝ)
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    have hh_eq0 : h = 0 := by
      dsimp [h]
      rw [hd0, Nat.cast_zero, Real.zero_rpow (by norm_num), mul_zero, Nat.floor_zero]
    omega
  have hd_real_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hX_pos : 0 < X := Real.rpow_pos_of_pos hd_real_pos _
  have hX5 : X ^ 5 = (d : ℝ) := by
    rw [show X ^ 5 = ((d : ℝ) ^ (1 / 5 : ℝ)) ^ (5 : ℝ) from (Real.rpow_natCast X 5).symm,
      ← Real.rpow_mul hd_real_pos.le]
    norm_num
  have hC_cube : ((C_I p) ^ (1 / 3 : ℝ)) ^ 3 = C_I p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hCI_pos.le]; norm_num
  have hC_inv_eq : (C_I p) ^ (-(1 / 3 : ℝ)) = ((C_I p) ^ (1 / 3 : ℝ))⁻¹ :=
    Real.rpow_neg hCI_pos.le (1 / 3 : ℝ)
  have hC13_pos : 0 < (C_I p) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hCI_pos _
  have hC13_gt3 : (3 : ℝ) < (C_I p) ^ (1 / 3 : ℝ) := by
    by_contra hle; push Not at hle
    have : ((C_I p) ^ (1 / 3 : ℝ)) ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ hC13_pos.le hle 3
    rw [hC_cube] at this; linarith only [this, hCI_gt_45]
  have hh_le_real : (h : ℝ) ≤ secondMainConst p * X :=
    Nat.floor_le (mul_nonneg (secondMainConst_pos hp2).le hX_pos.le)
  have hX_ge : 16 * (C_I p) ^ (1 / 3 : ℝ) ≤ X := by
    have h1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh_pos
    have h2 : (1 : ℝ) ≤ (1 / 16 : ℝ) * ((C_I p) ^ (1 / 3 : ℝ))⁻¹ * X := by
      have h' := h1.trans hh_le_real
      rw [secondMainConst, hC_inv_eq] at h'
      exact h'
    have h3 := mul_le_mul_of_nonneg_left h2
      (show (0 : ℝ) ≤ 16 * (C_I p) ^ (1 / 3 : ℝ) by positivity)
    have hid : 16 * (C_I p) ^ (1 / 3 : ℝ) * ((1 / 16 : ℝ) * ((C_I p) ^ (1 / 3 : ℝ))⁻¹ * X) = X := by
      field_simp [hC13_pos.ne']
    linarith only [h3, hid]
  have hX_gt48 : (48 : ℝ) < X := by linarith only [hX_ge, hC13_gt3]
  have hX3_ge : 4096 * C_I p ≤ X ^ 3 := by
    have h1 : (16 * (C_I p) ^ (1 / 3 : ℝ)) ^ 3 ≤ X ^ 3 :=
      pow_le_pow_left₀ (by positivity) hX_ge 3
    have h2 : (16 * (C_I p) ^ (1 / 3 : ℝ)) ^ 3 = 4096 * C_I p := by
      rw [mul_pow, hC_cube]; norm_num
    linarith only [h1, h2]
  have hh_mul_C : 16 * (h : ℝ) * (C_I p) ^ (1 / 3 : ℝ) ≤ X := by
    have h1 := mul_le_mul_of_nonneg_right hh_le_real
      (show (0 : ℝ) ≤ 16 * (C_I p) ^ (1 / 3 : ℝ) by positivity)
    have hid : secondMainConst p * X * (16 * (C_I p) ^ (1 / 3 : ℝ)) = X := by
      rw [secondMainConst, hC_inv_eq]; field_simp [hC13_pos.ne']
    have hcomm : (h : ℝ) * (16 * (C_I p) ^ (1 / 3 : ℝ)) = 16 * (h : ℝ) * (C_I p) ^ (1 / 3 : ℝ) := by
      ring
    linarith only [h1, hid, hcomm]
  have hh3_CI : 4096 * C_I p * (h : ℝ) ^ 3 ≤ X ^ 3 := by
    have h1 : (16 * (h : ℝ) * (C_I p) ^ (1 / 3 : ℝ)) ^ 3 ≤ X ^ 3 :=
      pow_le_pow_left₀ (by positivity) hh_mul_C 3
    have h2 : (16 * (h : ℝ) * (C_I p) ^ (1 / 3 : ℝ)) ^ 3 = 4096 * C_I p * (h : ℝ) ^ 3 := by
      rw [mul_pow, mul_pow, hC_cube]; ring
    linarith only [h1, h2]
  have h2h_le : 2 * (h : ℝ) ≤ X / 24 := by
    have h1 : 48 * (h : ℝ) ≤ X := by
      have : (0 : ℝ) ≤ (h : ℝ) := by positivity
      nlinarith only [hh_mul_C, hC13_gt3, this]
    linarith only [h1]
  let τ : ℕ := ⌊X ^ 4⌋₊
  let τ₁ : ℕ := ⌊X ^ 3⌋₊
  let τ₂ : ℕ := ⌊X ^ 3 / 2⌋₊
  have hτ_le : (τ : ℝ) ≤ X ^ 4 := Nat.floor_le (by positivity)
  have hτ_gt : X ^ 4 - 1 < (τ : ℝ) := by linarith only [Nat.lt_floor_add_one (X ^ 4)]
  have hτ₁_le : (τ₁ : ℝ) ≤ X ^ 3 := Nat.floor_le (by positivity)
  have hτ₁_gt : X ^ 3 - 1 < (τ₁ : ℝ) := by linarith only [Nat.lt_floor_add_one (X ^ 3)]
  have hτ₂_le : (τ₂ : ℝ) ≤ X ^ 3 / 2 := Nat.floor_le (by positivity)
  have hτ₂_gt : X ^ 3 / 2 - 1 < (τ₂ : ℝ) := by linarith only [Nat.lt_floor_add_one (X ^ 3 / 2)]
  have hX3_gt : (100000 : ℝ) < X ^ 3 := by linarith only [hX3_ge, hCI_gt_45]
  have hX4_eq : X ^ 4 = X ^ 3 * X := by ring
  have hX5_eq : X ^ 5 = X * X ^ 4 := by ring
  have hX4_gt : (4800000 : ℝ) < X ^ 4 := by nlinarith only [hX4_eq, hX3_gt, hX_gt48]
  have hτ_lt_d : τ < d := by
    have hlt : (τ : ℝ) < (d : ℝ) := by
      rw [← hX5]
      nlinarith only [hX5_eq, hτ_le, hX_gt48, hX4_gt]
    exact_mod_cast hlt
  have hτ₁_pos : 1 ≤ τ₁ := by
    have : (1 : ℝ) < (τ₁ : ℝ) := by linarith only [hX3_gt, hτ₁_gt]
    exact_mod_cast this.le
  have hτ₂_pos : 1 ≤ τ₂ := by
    have : (1 : ℝ) < (τ₂ : ℝ) := by linarith only [hX3_gt, hτ₂_gt]
    exact_mod_cast this.le
  have h2p_lt_τ : 2 * (p - 1) < τ := by
    have h1 : 2 * (p : ℝ) < X ^ 4 - 1 := by
      have hp_le : 9 * (p : ℝ) < X ^ 3 / 4096 := by linarith only [hCI_ge, hX3_ge]
      nlinarith only [hp_le, hX4_eq, hX_gt48, hX3_gt]
    have h2 : ((2 * (p - 1) : ℕ) : ℝ) ≤ 2 * (p : ℝ) := by
      have : 2 * (p - 1) ≤ 2 * p := by omega
      exact_mod_cast this
    exact_mod_cast h2.trans_lt (h1.trans hτ_gt)
  refine ⟨{
    τ := τ, τ₁ := τ₁, τ₂ := τ₂
    hτ_lt_d := hτ_lt_d, hτ₁_pos := hτ₁_pos, hτ₂_pos := hτ₂_pos, h2p_lt_τ := h2p_lt_τ
    h_shortDim_bound := fun s hs ↦ by
      have hs1 : ((s + 1 : ℕ) : ℝ) ≤ X / 24 := by
        have : s + 1 ≤ 2 * h := by omega
        have : ((s + 1 : ℕ) : ℝ) ≤ 2 * (h : ℝ) := by exact_mod_cast this
        linarith only [this, h2h_le]
      have hmul : ((s + 1 : ℕ) : ℝ) * (τ : ℝ) ≤ (X / 24) * X ^ 4 :=
        mul_le_mul hs1 hτ_le (by positivity) (by positivity)
      have hprod : ((s + 1 : ℕ) : ℝ) * (τ : ℝ) < (d : ℝ) := by
        rw [← hX5]
        have : X * X ^ 4 > 0 := by positivity
        linarith only [hmul, hX5_eq, this]
      exact_mod_cast hprod
    h_assign1_bound := fun s hs ↦ by
      have hs1 : ((s + 1 : ℕ) : ℝ) ≤ X / 24 := by
        have : s + 1 ≤ 2 * h := by omega
        have : ((s + 1 : ℕ) : ℝ) ≤ 2 * (h : ℝ) := by exact_mod_cast this
        linarith only [this, h2h_le]
      have hmul : ((s + 1 : ℕ) : ℝ) * (τ₁ : ℝ) ≤ (X / 24) * X ^ 3 :=
        mul_le_mul hs1 hτ₁_le (by positivity) (by positivity)
      have hle_τ : ((s + 1 : ℕ) : ℝ) * (τ₁ : ℝ) ≤ (τ : ℝ) := by
        have hX4_eq' : (X / 24) * X ^ 3 = X ^ 4 / 24 := by ring
        linarith only [hmul, hX4_eq', hX4_gt, hτ_gt]
      have hle_nat : (s + 1) * τ₁ ≤ τ := by exact_mod_cast hle_τ
      exact ⟨hle_nat, hle_nat.trans_lt hτ_lt_d⟩
    h_assign2_bound := fun s hs ↦ by
      have hs1 : ((s + 1 : ℕ) : ℝ) ≤ X / 24 := by
        have : s + 1 ≤ 2 * h := by omega
        have : ((s + 1 : ℕ) : ℝ) ≤ 2 * (h : ℝ) := by exact_mod_cast this
        linarith only [this, h2h_le]
      have hmul : ((s + 1 : ℕ) : ℝ) * (τ₂ : ℝ) ≤ (X / 24) * (X ^ 3 / 2) :=
        mul_le_mul hs1 hτ₂_le (by positivity) (by positivity)
      have hle_half : ((s + 1 : ℕ) : ℝ) * (τ₂ : ℝ) ≤ (τ : ℝ) / 2 - 1 := by
        have hX4_eq' : (X / 24) * (X ^ 3 / 2) = X ^ 4 / 48 := by ring
        linarith only [hmul, hX4_eq', hX4_gt, hτ_gt]
      have h2 : 2 * ((s + 1) * τ₂) ≤ τ := by
        have h2R : (2 : ℝ) * (((s + 1) * τ₂ : ℕ) : ℝ) ≤ (τ : ℝ) := by
          push_cast at hle_half ⊢; linarith only [hle_half]
        exact_mod_cast h2R
      exact ⟨by omega, by omega⟩
    h_CI_le_τ₁ := fun m hm ↦ by
      have hmR : (m : ℝ) ≤ (h : ℝ) := by exact_mod_cast hm
      have hpow : (m : ℝ) ^ 3 ≤ (h : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hmR 3
      have h1 : C_I p * (m : ℝ) ^ 3 ≤ C_I p * (h : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left hpow hCI_pos.le
      linarith only [h1, hh3_CI, hX3_gt, hτ₁_gt]
    h_CE_le_τ₂ := fun m hm ↦ by
      have hmR : (m : ℝ) ≤ (h : ℝ) := by exact_mod_cast hm
      have hpow : (m : ℝ) ^ 3 ≤ (h : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hmR 3
      have hCE_le_CI : C_E p ≤ C_I p := by rw [C_I_eq]; linarith only [C_E_pos hp2]
      have h1 : C_E p * (m : ℝ) ^ 3 ≤ C_I p * (h : ℝ) ^ 3 :=
        mul_le_mul hCE_le_CI hpow (by positivity) hCI_pos.le
      linarith only [h1, hh3_CI, hX3_gt, hτ₂_gt]
  }⟩

/-- Delayer invariant for Theorem `\ref{secondMain}` maintaining the bounded set of added equations
`G ⊆ H`, semantic representability modulo `F ⊔ ⟨G⟩`, and Boolean satisfiability of short
consequences `[F ⊔ ⟨G⟩]_{ω ≤ τ}`. -/
private def secondMainInv {p n : ℕ} (F : Submodule (ZMod p) (LinEq p n)) (τ : ℕ)
    (G : Finset (LinEq p n)) (H : Set (LinEq p n)) (k : ℕ) : Prop :=
  G.card ≤ k ∧
  (G : Set (LinEq p n)) ⊆ H ∧
  (∀ e ∈ H, ∃ e' : LinEq p n,
    e - e' ∈ F ⊔ Submodule.span (ZMod p) (G : Set (LinEq p n)) ∧
    BoolEntails (shortSubspace (F ⊔ Submodule.span (ZMod p) (G : Set (LinEq p n))) τ :
      Set (LinEq p n)) e') ∧
  BoolSatSet (shortSubspace (F ⊔ Submodule.span (ZMod p) (G : Set (LinEq p n))) τ :
    Set (LinEq p n))

private theorem secondMain_init_inv {p n d τ : ℕ} {F : Submodule (ZMod p) (LinEq p n)}
    (hF_minW : HasMinWeight F d) (hτ_lt_d : τ < d) :
    secondMainInv F τ ∅ (F : Set (LinEq p n)) 0 := by
  refine ⟨by simp, by simp, fun e he ↦ ⟨0, by simpa using (he : e ∈ F), ?_⟩, ?_⟩
  · rw [boolEntails_iff]; intro x _; simp [LinEq.boolSat_iff]
  · rw [boolSatSet_iff]
    refine ⟨fun _ ↦ false, fun u hu ↦ ?_⟩
    have hbot : shortSubspace (F ⊔ Submodule.span (ZMod p)
        ((∅ : Finset (LinEq p n)) : Set (LinEq p n))) τ = ⊥ := by
      rw [Finset.coe_empty, Submodule.span_empty, sup_bot_eq, shortSubspace_eq_span,
        Submodule.span_eq_bot]
      intro e ⟨heF, hewt⟩
      by_contra he0
      have hge := hF_minW.le_weight heF he0
      omega
    have hu' : u ∈ shortSubspace (F ⊔ Submodule.span (ZMod p)
        ((∅ : Finset (LinEq p n)) : Set (LinEq p n))) τ := SetLike.mem_coe.mp hu
    rw [hbot, Submodule.mem_bot] at hu'
    subst hu'
    simp [LinEq.boolSat_iff]

private theorem secondMain_not_endgame {p n d h : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {F : Submodule (ZMod p) (LinEq p n)} (hF_minW : HasMinWeight F d)
    (P : SecondMainParams p d h)
    {G : Finset (LinEq p n)} {H : Set (LinEq p n)} {k : ℕ}
    (hinv : secondMainInv F P.τ G H k) (hk : k ≤ h) :
    FieldSat H := by
  classical
  obtain ⟨hGcard, _, hinv1, hinv2⟩ := hinv
  let R := Submodule.span (ZMod p) (G : Set (LinEq p n))
  have hdR_le : Module.finrank (ZMod p) R ≤ h := by
    have h1 : Module.finrank (ZMod p) R ≤ G.card := by
      simpa [R] using finrank_span_le_card (R := ZMod p) (s := (G : Set (LinEq p n)))
    omega
  obtain ⟨x₀, hx₀⟩ := (boolSatSet_iff _).mp hinv2
  have hb1 := P.h_assign1_bound (Module.finrank (ZMod p) R) hdR_le
  have hx₀' : ∀ e ∈ shortSubspace (F ⊔ R) ((Module.finrank (ZMod p) R + 1) * P.τ₁),
      e.BoolSat x₀ :=
    fun e he ↦ hx₀ e (shortSubspace_mono le_rfl hb1.1 he)
  obtain ⟨ρ, _, _, hmin_FR⟩ := exists_partialAssign_minWeight_ge hF_minW hb1.2 hx₀'
  let Q := (shortSubspace (F ⊔ R) P.τ).map (LinEq.restrictLin ρ)
  have hQ_le : Q ≤ (F ⊔ R).map (LinEq.restrictLin ρ) :=
    Submodule.map_mono (shortSubspace_le _ _)
  have hQ_minW : HasMinWeight Q P.τ₁ := hmin_FR.mono hQ_le le_rfl
  have hQ_dim : Module.finrank (ZMod p) Q ≤ h := by
    have h1 : Module.finrank (ZMod p) Q ≤ Module.finrank (ZMod p) (shortSubspace (F ⊔ R) P.τ) :=
      Submodule.finrank_map_le _ _
    have h2 := finrank_shortSubspace_le hF_minW (P.h_shortDim_bound _ hdR_le)
    omega
  have hH_sub : ∀ e ∈ H, LinEq.restrictLin ρ e ∈ (F ⊔ R).map (LinEq.restrictLin ρ) := by
    intro e he
    obtain ⟨e', hsub', hent'⟩ := hinv1 e he
    have hentQ : BoolEntails (Q : Set (LinEq p n)) (LinEq.restrictLin ρ e') := by
      rw [boolEntails_iff]
      intro y hy
      have hsat_short : ∀ u ∈ (shortSubspace (F ⊔ R) P.τ : Set (LinEq p n)),
          u.BoolSat (ρ.extend y) := fun u hu ↦
        (LinEq.boolSat_restrictLin_extend_iff ρ y u).mp
          (hy _ (Submodule.mem_map_of_mem hu))
      exact (LinEq.boolSat_restrictLin_extend_iff ρ y e').mpr
        ((boolEntails_iff _ _).mp hent' (ρ.extend y) hsat_short)
    have he'_memQ : LinEq.restrictLin ρ e' ∈ Q :=
      implClaim_submodule hp5 hQ_minW (P.h_CI_le_τ₁ _ hQ_dim) hentQ
    have hdiff_mem : LinEq.restrictLin ρ (e - e') ∈ (F ⊔ R).map (LinEq.restrictLin ρ) :=
      Submodule.mem_map_of_mem hsub'
    have hsum : LinEq.restrictLin ρ e =
        LinEq.restrictLin ρ (e - e') + LinEq.restrictLin ρ e' := by
      rw [map_sub]; abel
    rw [hsum]
    exact Submodule.add_mem _ hdiff_mem (hQ_le he'_memQ)
  obtain ⟨z, hz⟩ := (fieldSat_iff _).mp (hmin_FR.fieldSat P.hτ₁_pos)
  rw [fieldSat_iff]
  refine ⟨fun i ↦ match ρ i with | some b => boolToZMod p b | none => z i, fun e he ↦ ?_⟩
  exact (eval_restrictLin_extendField_iff ρ z e).mp (hz _ (hH_sub e he))

private theorem secondMain_step {p n d h : ℕ} [Fact p.Prime]
    {F : Submodule (ZMod p) (LinEq p n)} (hF_minW : HasMinWeight F d)
    (P : SecondMainParams p d h)
    {G : Finset (LinEq p n)} {H : Set (LinEq p n)} {k : ℕ}
    (hinv : secondMainInv F P.τ G H k) (hk : k < h) (l : Fin n → ZMod p) :
    (∃ a ∈ boolImage p l, ∃ G', secondMainInv F P.τ G' (insert (LinEq.mk l a) H) k) ∨
    (∃ a₁ ∈ boolImage p l, ∃ a₂ ∈ boolImage p l, a₁ ≠ a₂ ∧
      (∃ G₁, secondMainInv F P.τ G₁ (insert (LinEq.mk l a₁) H) (k + 1)) ∧
      (∃ G₂, secondMainInv F P.τ G₂ (insert (LinEq.mk l a₂) H) (k + 1))) := by
  classical
  obtain ⟨hGcard, hGH, hinv1, hinv2⟩ := hinv
  let R := Submodule.span (ZMod p) (G : Set (LinEq p n))
  have hdR_le : Module.finrank (ZMod p) R ≤ k := by
    have h1 : Module.finrank (ZMod p) R ≤ G.card := by
      simpa [R] using finrank_span_le_card (R := ZMod p) (s := (G : Set (LinEq p n)))
    omega
  -- Pick a minimal-weight coset representative `e_min` of `LinEq.mk l 0` modulo `F ⊔ R`.
  let coset : Finset (LinEq p n) := Finset.univ.filter fun u ↦ u - LinEq.mk l 0 ∈ F ⊔ R
  have hcoset_ne : coset.Nonempty :=
    ⟨LinEq.mk l 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  obtain ⟨e_min, he_min_mem, he_min_le⟩ := Finset.exists_min_image coset LinEq.weight hcoset_ne
  let l' : Fin n → ZMod p := e_min.coeff
  let f : LinEq p n := e_min - LinEq.mk l 0
  have hf_mem : f ∈ F ⊔ R := (Finset.mem_filter.mp he_min_mem).2
  have hrel : ∀ c : ZMod p, LinEq.mk l (c - f.rhs) - LinEq.mk l' c = -f := by
    intro c
    ext j
    · simp [f, l']
    · simp [f]
  -- Helper: if `x` satisfies `shortSubspace (F ⊔ R) P.τ` and `l' = c`, then
  -- `c - f.rhs ∈ boolImage p l`.
  have hmem_img : ∀ (c : ZMod p) (x : Fin n → Bool),
      (∀ u ∈ (shortSubspace (F ⊔ R) P.τ : Set (LinEq p n)), u.BoolSat x) →
      (LinEq.mk l' c).BoolSat x → c - f.rhs ∈ boolImage p l := by
    intro c x hx hl'x
    by_cases hwt_l : p - 1 ≤ hammingNorm l
    · obtain ⟨y, hy⟩ := exists_boolVec_eval_eq_of_weight_ge hwt_l (c - f.rhs)
      exact (mem_boolImage_iff l _).mpr ⟨y, hy⟩
    · push Not at hwt_l
      have he_min_wt : e_min.weight ≤ hammingNorm l := by
        have h := he_min_le (LinEq.mk l 0)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
        simpa [LinEq.weight_eq_hammingNorm] using h
      have hf_wt : f.weight ≤ P.τ := by
        have h1 := LinEq.weight_sub_le e_min (LinEq.mk l 0)
        have h2 : (LinEq.mk l 0).weight = hammingNorm l := LinEq.weight_eq_hammingNorm _
        have h2p := P.h2p_lt_τ
        dsimp only [f]
        omega
      have hf_sat : f.BoolSat x := hx f (mem_shortSubspace_of_weight_le hf_mem hf_wt)
      rw [LinEq.boolSat_iff, LinEq.evalForm_eq_sum] at hf_sat hl'x
      rw [mem_boolImage_iff]
      refine ⟨x, ?_⟩
      have hsub_sum :
          (∑ i : Fin n, l i * boolVec p x i) =
          (∑ i : Fin n, l' i * boolVec p x i) - ∑ i : Fin n, f.coeff i * boolVec p x i := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [f, l', LinEq.sub_coeff, Pi.sub_apply]
        ring
      rw [hsub_sum, hl'x, hf_sat]
  -- Case split on whether `shortSubspace (F ⊔ R) P.τ` semantically entails `l' = c` for some `c`.
  by_cases hent_ex : ∃ c : ZMod p,
      BoolEntails (shortSubspace (F ⊔ R) P.τ : Set (LinEq p n)) (LinEq.mk l' c)
  · obtain ⟨c, hc⟩ := hent_ex
    obtain ⟨x₀, hx₀⟩ := (boolSatSet_iff _).mp hinv2
    have hsat_c : (LinEq.mk l' c).BoolSat x₀ := (boolEntails_iff _ _).mp hc x₀ hx₀
    have ha_mem : c - f.rhs ∈ boolImage p l := hmem_img c x₀ hx₀ hsat_c
    refine Or.inl ⟨c - f.rhs, ha_mem, G, hGcard, hGH.trans (Set.subset_insert _ _), ?_, hinv2⟩
    intro e he
    rcases Set.mem_insert_iff.mp he with rfl | he'
    · refine ⟨LinEq.mk l' c, ?_, hc⟩
      rw [hrel c]
      exact Submodule.neg_mem _ hf_mem
    · exact hinv1 e he'
  · -- Branching case: find `c₁ ≠ c₂` both satisfiable together with `shortSubspace (F ⊔ R) P.τ`.
    obtain ⟨x₁, hx₁⟩ := (boolSatSet_iff _).mp hinv2
    let c₁ : ZMod p := (LinEq.mk l' 0).evalForm (boolVec p x₁)
    have hx₁_l' : (LinEq.mk l' c₁).BoolSat x₁ := by
      rw [LinEq.boolSat_iff, LinEq.evalForm_eq_sum]
      simp [c₁, LinEq.evalForm_eq_sum]
    have hnot_ent₁ : ¬ BoolEntails (shortSubspace (F ⊔ R) P.τ : Set (LinEq p n))
        (LinEq.mk l' c₁) := fun h' ↦ hent_ex ⟨c₁, h'⟩
    rw [boolEntails_iff] at hnot_ent₁
    push Not at hnot_ent₁
    obtain ⟨x₂, hx₂, hx₂_ne⟩ := hnot_ent₁
    let c₂ : ZMod p := (LinEq.mk l' 0).evalForm (boolVec p x₂)
    have hx₂_l' : (LinEq.mk l' c₂).BoolSat x₂ := by
      rw [LinEq.boolSat_iff, LinEq.evalForm_eq_sum]
      simp [c₂, LinEq.evalForm_eq_sum]
    have hc_ne : c₁ ≠ c₂ := fun heq ↦ hx₂_ne (by rw [heq]; exact hx₂_l')
    have ha_ne : c₁ - f.rhs ≠ c₂ - f.rhs := fun heq ↦ hc_ne (by linear_combination heq)
    -- Key branch-preservation helper for either `(c_i, x_i)`.
    have hbranch : ∀ (c : ZMod p) (x : Fin n → Bool),
        (∀ u ∈ (shortSubspace (F ⊔ R) P.τ : Set (LinEq p n)), u.BoolSat x) →
        (LinEq.mk l' c).BoolSat x →
        ∃ G' : Finset (LinEq p n), secondMainInv F P.τ G' (insert (LinEq.mk l (c - f.rhs)) H)
          (k + 1) := by
      intro c x hx hl'x
      let G' : Finset (LinEq p n) := insert (LinEq.mk l (c - f.rhs)) G
      let R' := Submodule.span (ZMod p) (G' : Set (LinEq p n))
      have hFR_le : F ⊔ R ≤ F ⊔ R' :=
        sup_le_sup_left
          (Submodule.span_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))) F
      have hG'_card : G'.card ≤ k + 1 := (Finset.card_insert_le _ _).trans (by omega)
      have hdR'_le : Module.finrank (ZMod p) R' ≤ h := by
        have h1 : Module.finrank (ZMod p) R' ≤ G'.card := by
          simpa [R'] using finrank_span_le_card (R := ZMod p) (s := (G' : Set (LinEq p n)))
        omega
      -- Show `F ⊔ R' = F ⊔ R ⊔ span {LinEq.mk l' c}`!
      have hsup_eq : F ⊔ R' = F ⊔ R ⊔ Submodule.span (ZMod p) {LinEq.mk l' c} := by
        apply le_antisymm
        · refine sup_le (le_sup_left.trans le_sup_left) ?_
          rw [Submodule.span_le]
          intro u hu
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu) with rfl | huG
          · have heq : LinEq.mk l (c - f.rhs) = (-f) + LinEq.mk l' c := by
              rw [← hrel c]; abel
            rw [heq]
            exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.neg_mem _ hf_mem))
              (Submodule.mem_sup_right (Submodule.subset_span rfl))
          · exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span huG))
        · refine sup_le (sup_le le_sup_left (le_sup_right.trans'
            (Submodule.span_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))))) ?_
          rw [Submodule.span_singleton_le_iff_mem]
          have heq : LinEq.mk l' c = LinEq.mk l (c - f.rhs) + f := by
            ext j
            · simp only [LinEq.add_coeff, Pi.add_apply, f, l', LinEq.sub_coeff, Pi.sub_apply]
              ring
            · simp only [LinEq.add_rhs]
              ring
          rw [heq]
          exact Submodule.add_mem _
            (Submodule.mem_sup_right (Submodule.subset_span
              (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))))
            (hFR_le hf_mem)
      -- Show `x` satisfies `shortSubspace (F ⊔ R') (P.τ / 2)`!
      have hx_half : ∀ w ∈ shortSubspace (F ⊔ R') (P.τ / 2), w.BoolSat x := by
        intro w hw
        rw [shortSubspace_eq_span] at hw
        refine LinEq.boolSat_mem_span (S := {u ∈ F ⊔ R' | u.weight ≤ P.τ / 2}) ?_ hw
        rintro u ⟨huFR', hu_wt⟩
        rw [hsup_eq, Submodule.mem_sup] at huFR'
        obtain ⟨v, hvFR, z, hz_sp, rfl⟩ := huFR'
        rw [Submodule.mem_span_singleton] at hz_sp
        obtain ⟨β, rfl⟩ := hz_sp
        by_cases hβ : β = 0
        · subst hβ
          simp only [zero_smul, add_zero] at hu_wt ⊢
          exact hx v (mem_shortSubspace_of_weight_le hvFR (hu_wt.trans (Nat.div_le_self P.τ 2)))
        · -- By minimality of `e_min`, `e_min.weight ≤ (v + β • LinEq.mk l' c).weight ≤ P.τ / 2`!
          have he_min_le_u : e_min.weight ≤ (v + β • LinEq.mk l' c).weight := by
            let cand : LinEq p n := e_min + β⁻¹ • v
            have hcand_mem : cand ∈ coset := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have heq : cand - LinEq.mk l 0 = f + β⁻¹ • v := by simp [cand, f]; abel
              rw [heq]
              exact Submodule.add_mem _ hf_mem (Submodule.smul_mem _ _ hvFR)
            have hmin_cand := he_min_le cand hcand_mem
            have hcoeff_cand : (v + β • LinEq.mk l' c).coeff = β • cand.coeff := by
              funext j
              simp only [cand, l', LinEq.add_coeff, LinEq.smul_coeff, Pi.add_apply,
                Pi.smul_apply, smul_eq_mul, mul_add]
              rw [← mul_assoc, mul_inv_cancel₀ hβ, one_mul, add_comm]
            have hwt_cand : (v + β • LinEq.mk l' c).weight = cand.weight := by
              rw [LinEq.weight_eq_hammingNorm, LinEq.weight_eq_hammingNorm, hcoeff_cand]
              exact hammingNorm_smul (fun _ _ _ h' ↦ mul_left_cancel₀ hβ h') cand.coeff
            omega
          have hv_wt : v.weight ≤ P.τ := by
            have h1 : v = (v + β • LinEq.mk l' c) - β • LinEq.mk l' c := by abel
            have h2 : v.weight ≤
                (v + β • LinEq.mk l' c).weight + (β • LinEq.mk l' c).weight := by
              conv_lhs => rw [h1]
              exact LinEq.weight_sub_le _ _
            have h3 : (β • LinEq.mk l' c).weight ≤ e_min.weight := by
              have := LinEq.weight_smul_le β (LinEq.mk l' c)
              simpa [LinEq.weight_eq_hammingNorm, l'] using this
            omega
          have hv_sat : v.BoolSat x := hx v (mem_shortSubspace_of_weight_le hvFR hv_wt)
          rw [LinEq.boolSat_iff] at hv_sat hl'x ⊢
          simp [hv_sat, hl'x]
      -- Apply Claim `\ref{assignClaim}` (`P = F, R = R', τ₀ = P.τ₂, x₀ = x`),
      -- then Theorem `\ref{eccSat}`.
      have hb2 := P.h_assign2_bound (Module.finrank (ZMod p) R') hdR'_le
      have hx_assign : ∀ w ∈ shortSubspace (F ⊔ R') ((Module.finrank (ZMod p) R' + 1) * P.τ₂),
          w.BoolSat x := fun w hw ↦ hx_half w (shortSubspace_mono le_rfl hb2.1 hw)
      obtain ⟨ρ', _, _, hmin_FR'⟩ := exists_partialAssign_minWeight_ge hF_minW hb2.2 hx_assign
      let Q' := (shortSubspace (F ⊔ R') P.τ).map (LinEq.restrictLin ρ')
      have hQ'_minW : HasMinWeight Q' P.τ₂ :=
        hmin_FR'.mono (Submodule.map_mono (shortSubspace_le _ _)) le_rfl
      have hQ'_dim : Module.finrank (ZMod p) Q' ≤ h := by
        have h1 : Module.finrank (ZMod p) Q' ≤
            Module.finrank (ZMod p) (shortSubspace (F ⊔ R') P.τ) := Submodule.finrank_map_le _ _
        have h2 := finrank_shortSubspace_le hF_minW (P.h_shortDim_bound _ hdR'_le)
        omega
      obtain ⟨y, hy⟩ := (boolSatSet_iff _).mp
        (boolSatSet_of_hasMinWeight_submodule hQ'_minW (P.h_CE_le_τ₂ _ hQ'_dim))
      have hsat' : BoolSatSet (shortSubspace (F ⊔ R') P.τ : Set (LinEq p n)) := by
        rw [boolSatSet_iff]
        exact ⟨ρ'.extend y, fun u hu ↦
          (LinEq.boolSat_restrictLin_extend_iff ρ' y u).mp
            (hy _ (Submodule.mem_map_of_mem hu))⟩
      refine ⟨G', hG'_card,
        by rw [Finset.coe_insert]; exact Set.insert_subset_insert hGH,
        fun e he ↦ ?_, hsat'⟩
      rcases Set.mem_insert_iff.mp he with rfl | he'
      · refine ⟨0, ?_, ?_⟩
        · rw [sub_zero]
          exact Submodule.mem_sup_right (Submodule.subset_span
            (Finset.mem_coe.mpr (Finset.mem_insert_self (LinEq.mk l (c - f.rhs)) G)))
        · rw [boolEntails_iff]; intro z _; simp [LinEq.boolSat_iff]
      · obtain ⟨e', hsub', hent'⟩ := hinv1 e he'
        refine ⟨e', hFR_le hsub', ?_⟩
        rw [boolEntails_iff] at hent' ⊢
        exact fun z hz ↦ hent' z fun u hu ↦ hz u (shortSubspace_mono hFR_le le_rfl hu)
    exact Or.inr ⟨c₁ - f.rhs, hmem_img c₁ x₁ hx₁ hx₁_l', c₂ - f.rhs, hmem_img c₂ x₂ hx₂ hx₂_l',
      ha_ne, hbranch c₁ x₁ hx₁ hx₁_l', hbranch c₂ x₂ hx₂ hx₂_l'⟩

/-- **Theorem `\ref{secondMain}` (`gacr.tex:747-899`)**: for every prime `p ≥ 5` and every
`(A, b) ∈ ECC_{n, k, d}`, there exists a `LinTrees^(p)` Delayer strategy on `A x = b` guaranteeing
at least `⌊secondMainConst p * d^(1/5)⌋₊` branching points (`Ω(d^0.2)`). -/
theorem exists_linTree_delayer_omega_d_pow_fifth {p n k d : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (inst : ECCInstance p n k d) :
    Nonempty (LinTreeDelayer p n (systemSpace inst.mat inst.rhs : Set (LinEq p n))
      ⌊secondMainConst p * (d : ℝ) ^ (1 / 5 : ℝ)⌋₊) := by
  let F : Submodule (ZMod p) (LinEq p n) := systemSpace inst.mat inst.rhs
  have hF_minW : HasMinWeight F d := inst.minDist.hasMinWeight_systemSpace inst.rhs
  let h : ℕ := ⌊secondMainConst p * (d : ℝ) ^ (1 / 5 : ℝ)⌋₊
  by_cases hh0 : h = 0
  · refine ⟨{
      State := Unit
      inv := fun _ _ _ ↦ True
      initState := ()
      init_inv := trivial
      not_endgame := fun _ _ _ _ hk ↦ by omega
      step := fun _ _ _ _ hk _ ↦ by omega
    }⟩
  have hh_pos : 1 ≤ h := Nat.pos_of_ne_zero hh0
  obtain ⟨P⟩ := exists_secondMainParams (p := p) (d := d) hp5 hh_pos
  exact ⟨{
    State := Finset (LinEq p n)
    inv := secondMainInv F P.τ
    initState := ∅
    init_inv := secondMain_init_inv hF_minW P.hτ_lt_d
    not_endgame := fun _ _ _ hinv hk ↦ secondMain_not_endgame hp5 hF_minW P hinv hk.le
    step := fun _ _ _ hinv hk l ↦ secondMain_step hF_minW P hinv hk l
  }⟩

/-! ### Corollaries `\ref{linTreesLB}` and `\ref{tlResLB}` (`gacr.tex:901-912`) -/

/-- **Corollary `\ref{linTreesLB}` (`gacr.tex:901-904`, general ECC form)**: every `LinTrees^(p)`
refutation of an instance `(A, b) ∈ ECC_{n, k, d}` over prime `p ≥ 5` has size at least
`2 ^ ⌊secondMainConst p * d^(1/5)⌋₊` (`2 ^ Ω(d^0.2)`). -/
theorem linTree_size_lower_bound {p n k d : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (inst : ECCInstance p n k d)
    {T : LinTree p n} (hT : T.IsRefutation (systemSpace inst.mat inst.rhs : Set (LinEq p n))) :
    2 ^ ⌊secondMainConst p * (d : ℝ) ^ (1 / 5 : ℝ)⌋₊ ≤ T.size := by
  obtain ⟨D⟩ := exists_linTree_delayer_omega_d_pow_fifth hp5 inst
  exact two_pow_le_linTree_size_of_delayer D hT

/-- **Corollary `\ref{linTreesLB}` (`gacr.tex:901-904`, `ECC^0_n` specialization)**: for every prime
`p ≥ 5`, there exist `c > 0` and `N₀` such that for all `n ≥ N₀`, there is an instance in `ECC^0_n`
whose every `LinTrees^(p)` refutation has size at least `2 ^ ⌊c * (n / log_2 n)^(1/5)⌋₊`. -/
theorem linTree_size_lower_bound_eccZero (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ d : ℕ, ∃ inst : ECCInstance p n (eccZeroDim p n) d,
        ∀ T : LinTree p n,
          T.IsRefutation (systemSpace inst.mat inst.rhs : Set (LinEq p n)) →
          2 ^ ⌊c * ((n : ℝ) / Real.logb 2 (n : ℝ)) ^ (1 / 5 : ℝ)⌋₊ ≤ T.size := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨δ, hδ_pos, N₀, hfam⟩ := exists_eccZero_family p hp5
  refine ⟨secondMainConst p * δ ^ (1 / 5 : ℝ),
    mul_pos (secondMainConst_pos hp2) (Real.rpow_pos_of_pos hδ_pos _),
    max N₀ 2, fun n hn ↦ ?_⟩
  obtain ⟨d, _, hd_log, ⟨inst⟩⟩ := hfam n ((le_max_left N₀ 2).trans hn)
  refine ⟨d, inst, fun T hT ↦ ?_⟩
  have h1 := linTree_size_lower_bound hp5 inst hT
  have hlog_pos : 0 < Real.logb 2 (n : ℝ) := by
    rw [Real.logb]
    exact div_pos (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
      (Real.log_pos (by norm_num))
  have hbase_nn : 0 ≤ (n : ℝ) / Real.logb 2 (n : ℝ) := by positivity
  have hpow_le : δ ^ (1 / 5 : ℝ) * ((n : ℝ) / Real.logb 2 (n : ℝ)) ^ (1 / 5 : ℝ) ≤
      (d : ℝ) ^ (1 / 5 : ℝ) := by
    rw [← Real.mul_rpow hδ_pos.le hbase_nn]
    exact Real.rpow_le_rpow (by positivity) (hd_log ((le_max_right N₀ 2).trans hn)) (by norm_num)
  have hfloor_le : ⌊secondMainConst p * δ ^ (1 / 5 : ℝ) *
      ((n : ℝ) / Real.logb 2 (n : ℝ)) ^ (1 / 5 : ℝ)⌋₊ ≤
      ⌊secondMainConst p * (d : ℝ) ^ (1 / 5 : ℝ)⌋₊ := by
    refine Nat.floor_mono ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hpow_le (secondMainConst_pos hp2).le
  exact (Nat.pow_le_pow_right (by decide) hfloor_le).trans h1

/-- **Corollary `\ref{tlResLB}` (`gacr.tex:906-912`, general ECC form)**: every tree-like
`Res(lin_{𝔽_p})` refutation of an instance `(A, b) ∈ ECC_{n, k, d}` over prime `p ≥ 5` has size
at least `2 ^ ⌊secondMainConst p * d^(1/5)⌋₊` (`2 ^ Ω(d^0.2)`). -/
theorem treeResLin_size_lower_bound {p n k d : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (inst : ECCInstance p n k d)
    (π : TreeResLinRefutation (eqSetToResLinClauses
      (systemSpace inst.mat inst.rhs : Set (LinEq p n)))) :
    2 ^ ⌊secondMainConst p * (d : ℝ) ^ (1 / 5 : ℝ)⌋₊ ≤ π.size := by
  obtain ⟨D⟩ := exists_linTree_delayer_omega_d_pow_fifth hp5 inst
  exact two_pow_le_treeResLin_size_of_delayer (treeResLinDelayer_of_linTreeDelayer D) π

/-- **Corollary `\ref{tlResLB}` (`gacr.tex:906-912`, `ECC^0_n` specialization)**: for every prime
`p ≥ 5`, there exist `c > 0` and `N₀` such that for all `n ≥ N₀`, there is an instance in `ECC^0_n`
whose every tree-like `Res(lin_{𝔽_p})` refutation has size at least
`2 ^ ⌊c * (n / log_2 n)^(1/5)⌋₊`. -/
theorem treeResLin_size_lower_bound_eccZero (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ d : ℕ, ∃ inst : ECCInstance p n (eccZeroDim p n) d,
        ∀ π : TreeResLinRefutation (eqSetToResLinClauses
            (systemSpace inst.mat inst.rhs : Set (LinEq p n))),
          2 ^ ⌊c * ((n : ℝ) / Real.logb 2 (n : ℝ)) ^ (1 / 5 : ℝ)⌋₊ ≤ π.size := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨δ, hδ_pos, N₀, hfam⟩ := exists_eccZero_family p hp5
  refine ⟨secondMainConst p * δ ^ (1 / 5 : ℝ),
    mul_pos (secondMainConst_pos hp2) (Real.rpow_pos_of_pos hδ_pos _),
    max N₀ 2, fun n hn ↦ ?_⟩
  obtain ⟨d, _, hd_log, ⟨inst⟩⟩ := hfam n ((le_max_left N₀ 2).trans hn)
  refine ⟨d, inst, fun π ↦ ?_⟩
  have h1 := treeResLin_size_lower_bound hp5 inst π
  have hlog_pos : 0 < Real.logb 2 (n : ℝ) := by
    rw [Real.logb]
    exact div_pos (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
      (Real.log_pos (by norm_num))
  have hbase_nn : 0 ≤ (n : ℝ) / Real.logb 2 (n : ℝ) := by positivity
  have hpow_le : δ ^ (1 / 5 : ℝ) * ((n : ℝ) / Real.logb 2 (n : ℝ)) ^ (1 / 5 : ℝ) ≤
      (d : ℝ) ^ (1 / 5 : ℝ) := by
    rw [← Real.mul_rpow hδ_pos.le hbase_nn]
    exact Real.rpow_le_rpow (by positivity) (hd_log ((le_max_right N₀ 2).trans hn)) (by norm_num)
  have hfloor_le : ⌊secondMainConst p * δ ^ (1 / 5 : ℝ) *
      ((n : ℝ) / Real.logb 2 (n : ℝ)) ^ (1 / 5 : ℝ)⌋₊ ≤
      ⌊secondMainConst p * (d : ℝ) ^ (1 / 5 : ℝ)⌋₊ := by
    refine Nat.floor_mono ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hpow_le (secondMainConst_pos hp2).le
  exact (Nat.pow_le_pow_right (by decide) hfloor_le).trans h1

end Papers.arxiv_2202_08214
