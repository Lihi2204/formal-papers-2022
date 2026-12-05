module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dieter van Melkebeek and Andrew Morgan,
   "Polynomial Identity Testing via Evaluation of Rational Functions", lipics-itcs-2022-119, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2022.119. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2022_119.Defs
public import Papers.lipics_itcs_2022_119.ZoomLemma
public import Papers.lipics_itcs_2022_119.MembershipTest
public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Formula
import Papers.lipics_itcs_2022_119.Appendix
import Papers.lipics_itcs_2022_119.Corollaries
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Section 3 Applications: Recursive Hitting Framework (Claim 20) and Read-Once Formulas

This module formalizes the two applications of Theorem 3 / Lemma 14 in Section 3 of the paper:

* **Claim 20 (`claim20_recursive_hitting`)**: the recursive hitting framework for rescaling-closed
  families of multilinear polynomials simplifying under zero substitutions (`evalZeroOn {i}`) and
  partial derivatives (`MvPolynomial.pderiv i`).
* **Read-once arithmetic formulas (`readOnceFormula_hit_rfe`, `readOnceFormula_hit_sv`)**: every
  nonzero polynomial computed by a read-once formula over `Cslib.Circuits.arithSignature F` is hit
  by `RFE_1^0` and by `SV^1`, proved via `prop15`, `lemma14`, and primality of `Van[RFE_1^0]`.
-/

public section

namespace Papers.lipics_itcs_2022_119

open scoped Polynomial

section Claim20

variable {F : Type*} [Field F] {n : ℕ}

/-- Zero-substitution stability of `Van[RFE_l^k]`: if `p ∈ Van[RFE_l^{k+1}]`, then setting `x_{i₀}`
to zero and rescaling each remaining coordinate `x_j` by `a j - a i₀` produces a polynomial in
`Van[RFE_l^k]`. -/
theorem rfeVanishingIdeal_evalZeroOn_single {a : Fin n → F} {k l : ℕ}
    {p : MvPolynomial (Fin n) F} (hp : p ∈ rfeVanishingIdeal a (k + 1) l) (i₀ : Fin n) :
    rescaleHom (fun j => if j = i₀ then 1 else a j - a i₀) (evalZeroOn {i₀} p) ∈
      rfeVanishingIdeal a k l := by
  intro K _ _ g' h' hseed'
  let lin : K[X] := Polynomial.X - Polynomial.C (algebraMap F K (a i₀))
  let g : K[X] := lin * g'
  have hseed : IsRFESeed a (k + 1) l g h' := by
    refine ⟨?_, hseed'.2.1, hseed'.2.2⟩
    have hlin_deg : lin.natDegree ≤ 1 := by
      calc lin.natDegree
          ≤ max Polynomial.X.natDegree (Polynomial.C (algebraMap F K (a i₀))).natDegree :=
            Polynomial.natDegree_sub_le _ _
        _ ≤ 1 := by rw [Polynomial.natDegree_X, Polynomial.natDegree_C]; omega
    calc g.natDegree ≤ lin.natDegree + g'.natDegree := Polynomial.natDegree_mul_le
      _ ≤ 1 + k := Nat.add_le_add hlin_deg hseed'.1
      _ = k + 1 := Nat.add_comm 1 k
  have hvan := hp K g h' hseed
  rw [aeval_rescaleHom]
  have hcomp : MvPolynomial.aeval
      (fun j => algebraMap F K (if j = i₀ then 1 else a j - a i₀) * rfePoint a g' h' j)
      (evalZeroOn {i₀} p) = MvPolynomial.aeval (rfePoint a g h') p := by
    have halg :
        (MvPolynomial.aeval (fun j => algebraMap F K (if j = i₀ then 1 else a j - a i₀) *
            rfePoint a g' h' j)).comp
          (MvPolynomial.aeval fun j =>
            if j ∈ ({i₀} : Finset (Fin n)) then (0 : MvPolynomial (Fin n) F)
            else MvPolynomial.X j) =
        MvPolynomial.aeval (rfePoint a g h') := by
      ext j
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, rfePoint_apply, g, lin,
        Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      by_cases hj : j = i₀
      · subst hj
        simp only [Finset.mem_singleton, ↓reduceIte, map_zero, sub_self, zero_mul, zero_div]
      · simp only [Finset.mem_singleton, hj, ↓reduceIte, MvPolynomial.aeval_X, map_sub]
        rw [mul_div_assoc]
    exact AlgHom.congr_fun halg p
  rw [hcomp]
  exact hvan

/-- Partial-derivative stability of `Van[RFE_l^k]` for multilinear polynomials: if
`p ∈ Van[RFE_{l+1}^k]` is multilinear, then differentiating with respect to `x_{i₀}` and rescaling
each remaining coordinate `x_j` by `(a j - a i₀)⁻¹` produces a polynomial in `Van[RFE_l^k]`. -/
theorem rfeVanishingIdeal_pderiv_single {a : Fin n → F} (ha : Function.Injective a) {k l : ℕ}
    {p : MvPolynomial (Fin n) F} (hp_ml : IsMultilinear p)
    (hp : p ∈ rfeVanishingIdeal a k (l + 1)) (i₀ : Fin n) :
    rescaleHom (fun j => if j = i₀ then 1 else (a j - a i₀)⁻¹) (MvPolynomial.pderiv i₀ p) ∈
      rfeVanishingIdeal a k l := by
  cases n with
  | zero => exact Fin.elim0 i₀
  | succ m =>
    have hmax : ∀ d ∈ p.support, d i₀ ≤ 1 := fun d hd =>
      (MvPolynomial.degreeOf_le_iff.mp (hp_ml i₀)) d hd
    have hslice := rfe_pole_slice_mem ha hp i₀ hmax
    have hrename :
        MvPolynomial.rename i₀.succAbove
            (rescaleHom (fun j : Fin m => (a (i₀.succAbove j) - a i₀)⁻¹) (varSlice i₀ 1 p)) =
          rescaleHom (fun j : Fin (m + 1) => if j = i₀ then 1 else (a j - a i₀)⁻¹)
            (MvPolynomial.pderiv i₀ p) := by
      have hcomm :
          MvPolynomial.rename i₀.succAbove
              (rescaleHom (fun j : Fin m => (a (i₀.succAbove j) - a i₀)⁻¹) (varSlice i₀ 1 p)) =
            rescaleHom (fun j : Fin (m + 1) => if j = i₀ then 1 else (a j - a i₀)⁻¹)
              (MvPolynomial.rename i₀.succAbove (varSlice i₀ 1 p)) := by
        have hcomp :
            (MvPolynomial.rename i₀.succAbove).comp
                (rescaleHom (fun j : Fin m => (a (i₀.succAbove j) - a i₀)⁻¹)) =
              (rescaleHom (fun j : Fin (m + 1) => if j = i₀ then 1 else (a j - a i₀)⁻¹)).comp
                (MvPolynomial.rename i₀.succAbove) := by
          ext j
          simp only [AlgHom.comp_apply, rescaleHom_apply, MvPolynomial.aeval_X, map_mul,
            MvPolynomial.rename_C, MvPolynomial.rename_X, Fin.succAbove_ne i₀ j, ↓reduceIte]
        exact AlgHom.congr_fun hcomp (varSlice i₀ 1 p)
      rw [hcomm]
      congr 1
      ext d
      rw [coeff_pderiv_of_isMultilinear hp_ml, varSlice_eq_sum, map_sum, MvPolynomial.coeff_sum]
      by_cases hdi₀ : d i₀ = 0
      · rw [ite_eq_left hdi₀]
        have hmem_iff : ∀ e ∈ p.support.filter (fun e => e i₀ = 1),
            (MvPolynomial.rename i₀.succAbove
              (MvPolynomial.monomial
                (e.comapDomain i₀.succAbove i₀.succAbove_right_injective.injOn)
                (p.coeff e))).coeff d =
            if e = d + Finsupp.single i₀ 1 then p.coeff e else 0 := fun e he => by
          rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial]
          have he1 : e i₀ = 1 := (Finset.mem_filter.mp he).2
          have heq_iff :
              Finsupp.mapDomain i₀.succAbove
                  (e.comapDomain i₀.succAbove i₀.succAbove_right_injective.injOn) = d ↔
                e = d + Finsupp.single i₀ 1 := by
            constructor
            · intro h
              ext i
              by_cases hi : i = i₀
              · subst hi
                rw [he1, Finsupp.add_apply, hdi₀, Finsupp.single_eq_same, zero_add]
              · rcases Fin.exists_succAbove_eq hi with ⟨j, rfl⟩
                have hj := congrArg (fun f : Fin (m + 1) →₀ ℕ => f (i₀.succAbove j)) h
                rw [Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective,
                  Finsupp.comapDomain_apply] at hj
                rw [hj, Finsupp.add_apply,
                  Finsupp.single_eq_of_ne (Fin.succAbove_ne i₀ j), add_zero]
            · intro h
              ext i
              by_cases hi : i = i₀
              · subst hi
                rw [hdi₀]
                exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨j, hj⟩ => Fin.succAbove_ne i j hj
              · rcases Fin.exists_succAbove_eq hi with ⟨j, rfl⟩
                rw [Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective,
                  Finsupp.comapDomain_apply, h, Finsupp.add_apply,
                  Finsupp.single_eq_of_ne (Fin.succAbove_ne i₀ j), add_zero]
          by_cases hcond : e = d + Finsupp.single i₀ 1
          · rw [ite_eq_left (heq_iff.mpr hcond), ite_eq_left hcond]
          · rw [ite_eq_right (fun h => hcond (heq_iff.mp h)), ite_eq_right hcond]
        rw [Finset.sum_congr rfl hmem_iff]
        by_cases hsupp : d + Finsupp.single i₀ 1 ∈ p.support
        · have hfilt : d + Finsupp.single i₀ 1 ∈ p.support.filter (fun e => e i₀ = 1) := by
            refine Finset.mem_filter.mpr ⟨hsupp, ?_⟩
            rw [Finsupp.add_apply, hdi₀, Finsupp.single_eq_same, zero_add]
          rw [Finset.sum_eq_single (d + Finsupp.single i₀ 1)]
          · rw [ite_eq_left rfl]
          · intro e _ hne; rw [ite_eq_right hne]
          · intro hnot; exact absurd hfilt hnot
        · rw [MvPolynomial.notMem_support_iff.mp hsupp]
          exact Finset.sum_eq_zero fun e he =>
            ite_eq_right fun (h : e = d + Finsupp.single i₀ 1) =>
              hsupp (h ▸ (Finset.mem_filter.mp he).1)
      · rw [ite_eq_right hdi₀]
        refine Finset.sum_eq_zero fun e _ => ?_
        rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial, ite_eq_right]
        intro heq
        have h0 := congrArg (fun f : Fin (m + 1) →₀ ℕ => f i₀) heq
        rw [Finsupp.mapDomain_of_notMem_range _ _ fun ⟨j, hj⟩ => Fin.succAbove_ne i₀ j hj] at h0
        exact hdi₀ h0.symm
    rw [← hrename]
    intro K _ _ g h hseed
    rw [MvPolynomial.aeval_rename]
    have hseed' : IsRFESeed (a ∘ i₀.succAbove) k l g h :=
      ⟨hseed.1, hseed.2.1, fun j => hseed.2.2 (i₀.succAbove j)⟩
    exact hslice K g h hseed'

/-- **Claim 20 (Recursive Hitting Framework)**: Let `C : ℕ → ℕ → Set (MvPolynomial (Fin n) F)` be a
graded family of multilinear polynomials closed under nonzero coordinate rescalings such that every
nonzero `p ∈ C k l` either:
- has `k = 0, l = 0` and is hit by `RFE_0^0`,
- has `0 < k` and admits a variable `i` with `evalZeroOn {i} p ≠ 0` and
  `evalZeroOn {i} p ∈ C (k - 1) l`, or
- has `0 < l` and admits a variable `i` with `MvPolynomial.pderiv i p ≠ 0` and
  `MvPolynomial.pderiv i p ∈ C k (l - 1)`.

Then `RFE_l^k` hits every nonzero polynomial in `C k l`, unconditionally over every field `F`. -/
theorem claim20_recursive_hitting {a : Fin n → F} (ha : Function.Injective a)
    (C : ℕ → ℕ → Set (MvPolynomial (Fin n) F))
    (hml : ∀ k l, ∀ p ∈ C k l, IsMultilinear p)
    (hrescale : ∀ k l (c : Fin n → F), (∀ i, c i ≠ 0) →
      ∀ p ∈ C k l, rescaleHom c p ∈ C k l)
    (hstep : ∀ k l, ∀ p ∈ C k l, p ≠ 0 →
      (k = 0 ∧ l = 0 ∧ rfeHits a 0 0 p) ∨
      (0 < k ∧ ∃ i : Fin n, evalZeroOn {i} p ≠ 0 ∧ evalZeroOn {i} p ∈ C (k - 1) l) ∨
      (0 < l ∧ ∃ i : Fin n, MvPolynomial.pderiv i p ≠ 0 ∧ MvPolynomial.pderiv i p ∈ C k (l - 1))) :
    ∀ k l, ∀ p ∈ C k l, p ≠ 0 → rfeHits a k l p := by
  have haux : ∀ s k l, k + l = s → ∀ p ∈ C k l, p ≠ 0 → rfeHits a k l p := by
    intro s
    induction s with
    | zero =>
      intro k l hkl p hp hp_ne
      have hk0 : k = 0 := by omega
      have hl0 : l = 0 := by omega
      subst hk0; subst hl0
      rcases hstep 0 0 p hp hp_ne with ⟨_, _, hhit⟩ | ⟨hk, _⟩ | ⟨hl, _⟩
      · exact hhit
      · omega
      · omega
    | succ s ih =>
      intro k l hkl p hp hp_ne
      rcases hstep k l p hp hp_ne with ⟨hk0, hl0, _⟩ | ⟨hk, i, hq_ne, hq_mem⟩ |
          ⟨hl, i, hq_ne, hq_mem⟩
      · omega
      · intro hp_van
        let c : Fin n → F := fun j => if j = i then 1 else a j - a i
        have hc_ne : ∀ j, c j ≠ 0 := fun j => by
          by_cases hj : j = i
          · simp only [c, hj, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
          · simp only [c, hj, ↓reduceIte]
            exact sub_ne_zero.mpr fun h => hj (ha h)
        have hp'_mem : rescaleHom c (evalZeroOn {i} p) ∈ C (k - 1) l :=
          hrescale (k - 1) l c hc_ne _ hq_mem
        have hp'_ne : rescaleHom c (evalZeroOn {i} p) ≠ 0 := by
          intro h0
          have hinv : (rescaleHom fun j => (c j)⁻¹).comp (rescaleHom c) =
              AlgHom.id F (MvPolynomial (Fin n) F) := by
            ext j
            simp only [AlgHom.comp_apply, AlgHom.id_apply, rescaleHom_apply, MvPolynomial.aeval_X,
              map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
            rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (hc_ne j), map_one, one_mul]
          have hq0 : evalZeroOn {i} p = 0 := by
            have := AlgHom.congr_fun hinv (evalZeroOn {i} p)
            rw [AlgHom.comp_apply, h0, map_zero, AlgHom.id_apply] at this
            exact this.symm
          exact hq_ne hq0
        have hp'_van : rescaleHom c (evalZeroOn {i} p) ∈ rfeVanishingIdeal a (k - 1) l := by
          have hk' : k = (k - 1) + 1 := by omega
          rw [hk'] at hp_van
          exact rfeVanishingIdeal_evalZeroOn_single hp_van i
        exact ih (k - 1) l (by omega) _ hp'_mem hp'_ne hp'_van
      · intro hp_van
        let c : Fin n → F := fun j => if j = i then 1 else (a j - a i)⁻¹
        have hc_ne : ∀ j, c j ≠ 0 := fun j => by
          by_cases hj : j = i
          · simp only [c, hj, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
          · simp only [c, hj, ↓reduceIte]
            exact inv_ne_zero (sub_ne_zero.mpr fun h => hj (ha h))
        have hp'_mem : rescaleHom c (MvPolynomial.pderiv i p) ∈ C k (l - 1) :=
          hrescale k (l - 1) c hc_ne _ hq_mem
        have hp'_ne : rescaleHom c (MvPolynomial.pderiv i p) ≠ 0 := by
          intro h0
          have hinv : (rescaleHom fun j => (c j)⁻¹).comp (rescaleHom c) =
              AlgHom.id F (MvPolynomial (Fin n) F) := by
            ext j
            simp only [AlgHom.comp_apply, AlgHom.id_apply, rescaleHom_apply, MvPolynomial.aeval_X,
              map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
            rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (hc_ne j), map_one, one_mul]
          have hq0 : MvPolynomial.pderiv i p = 0 := by
            have := AlgHom.congr_fun hinv (MvPolynomial.pderiv i p)
            rw [AlgHom.comp_apply, h0, map_zero, AlgHom.id_apply] at this
            exact this.symm
          exact hq_ne hq0
        have hp'_van : rescaleHom c (MvPolynomial.pderiv i p) ∈ rfeVanishingIdeal a k (l - 1) := by
          have hp_ml := hml k l p hp
          have hl' : l = (l - 1) + 1 := by omega
          rw [hl'] at hp_van
          exact rfeVanishingIdeal_pderiv_single ha hp_ml hp_van i
        exact ih k (l - 1) (by omega) _ hp'_mem hp'_ne hp'_van
  intro k l p hp hp_ne
  exact haux (k + l) k l rfl p hp hp_ne

end Claim20

/-! ### Read-Once Arithmetic Formulas (Section 3, Application to Read-Once Formulas) -/

section ReadOnceFormulas

open Cslib.Circuits

variable {F : Type*} [Field F] {n : ℕ}

/-- The formal multivariate polynomial computed by an arithmetic formula over
`Cslib.Circuits.arithSignature F`. -/
noncomputable def formulaPoly (φ : Formula (arithSignature F) n) : MvPolynomial (Fin n) F :=
  φ.eval (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X

/-- A formula is read-once when each input variable appears at most once as a leaf. -/
def IsReadOnce (φ : Formula (arithSignature F) n) : Prop :=
  ∀ i : Fin n, φ.leafSizeIn {i} ≤ 1

/-- If input `i` does not occur as a leaf in `φ`, then `formulaPoly φ` has degree `0` in `X i`. -/
theorem degreeOf_formulaPoly_eq_zero_of_leafSizeIn_eq_zero {φ : Formula (arithSignature F) n}
    {i : Fin n} (h0 : φ.leafSizeIn {i} = 0) :
    (formulaPoly φ).degreeOf i = 0 := by
  induction φ with
  | input j =>
    simp only [Formula.leafSizeIn_input, Finset.mem_singleton] at h0
    have hji : j ≠ i := fun h => by subst h; simp at h0
    simp only [formulaPoly, Formula.eval_input]
    exact MvPolynomial.degreeOf_X_of_ne hji.symm
  | gate op args ih =>
    simp only [Formula.leafSizeIn_gate, Finset.sum_eq_zero_iff] at h0
    cases op with
    | add =>
      have h00 := ih 0 (h0 0 (Finset.mem_univ 0))
      have h01 := ih 1 (h0 1 (Finset.mem_univ 1))
      have hpoly : formulaPoly (Formula.gate .add args) =
          formulaPoly (args 0) + formulaPoly (args 1) := rfl
      rw [hpoly]
      exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_add_le i _ _).trans (by omega))
    | mul =>
      have h00 := ih 0 (h0 0 (Finset.mem_univ 0))
      have h01 := ih 1 (h0 1 (Finset.mem_univ 1))
      have hpoly : formulaPoly (Formula.gate .mul args) =
          formulaPoly (args 0) * formulaPoly (args 1) := rfl
      rw [hpoly]
      exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le i _ _).trans (by omega))
    | const c =>
      have hpoly : formulaPoly (Formula.gate (.const c) args) = MvPolynomial.C c := rfl
      rw [hpoly]
      exact MvPolynomial.degreeOf_C c i

private theorem isMultilinear_X (j : Fin n) :
    IsMultilinear (MvPolynomial.X j : MvPolynomial (Fin n) F) := by
  intro i
  rw [MvPolynomial.degreeOf_le_iff]
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hm
  split_ifs at hm with h
  · rw [← h]
    by_cases hij : i = j
    · subst hij; rw [Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne hij]; exact Nat.zero_le 1
  · exact absurd rfl hm

/-- Every read-once arithmetic formula computes a multilinear polynomial. -/
theorem isMultilinear_formulaPoly_of_isReadOnce {φ : Formula (arithSignature F) n}
    (hro : IsReadOnce φ) : IsMultilinear (formulaPoly φ) := by
  induction φ with
  | input j =>
    simpa only [formulaPoly, Formula.eval_input] using isMultilinear_X (F := F) j
  | gate op args ih =>
    have hargs_ro : ∀ k, IsReadOnce (args k) := fun k i => by
      have hle := hro i
      rw [Formula.leafSizeIn_gate] at hle
      exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans hle
    cases op with
    | add =>
      intro i
      have hpoly : formulaPoly (Formula.gate .add args) =
          formulaPoly (args 0) + formulaPoly (args 1) := rfl
      rw [hpoly]
      exact (MvPolynomial.degreeOf_add_le i _ _).trans
        (max_le (ih 0 (hargs_ro 0) i) (ih 1 (hargs_ro 1) i))
    | mul =>
      intro i
      have hpoly : formulaPoly (Formula.gate .mul args) =
          formulaPoly (args 0) * formulaPoly (args 1) := rfl
      rw [hpoly]
      have hsum : (args 0).leafSizeIn {i} + (args 1).leafSizeIn {i} ≤ 1 := by
        have hle := hro i
        simpa only [Formula.leafSizeIn_gate, Fin.sum_univ_two] using hle
      rcases Nat.eq_zero_or_pos ((args 0).leafSizeIn {i}) with h0 | hpos
      · have hd0 := degreeOf_formulaPoly_eq_zero_of_leafSizeIn_eq_zero h0
        have hd1 := ih 1 (hargs_ro 1) i
        exact (MvPolynomial.degreeOf_mul_le i _ _).trans (by omega)
      · have h1 : (args 1).leafSizeIn {i} = 0 := by omega
        have hd0 := ih 0 (hargs_ro 0) i
        have hd1 := degreeOf_formulaPoly_eq_zero_of_leafSizeIn_eq_zero h1
        exact (MvPolynomial.degreeOf_mul_le i _ _).trans (by omega)
    | const c =>
      intro i
      have hpoly : formulaPoly (Formula.gate (.const c) args) = MvPolynomial.C c := rfl
      rw [hpoly, MvPolynomial.degreeOf_C]
      exact Nat.zero_le 1

/-- Rescale every input leaf `i` of a formula by a scalar `c i`. -/
def rescaleFormula (c : Fin n → F) :
    Formula (arithSignature F) n → Formula (arithSignature F) n
  | .input i => .gate₂ .mul rfl (.gate (.const (c i)) Fin.elim0) (.input i)
  | .gate op args => .gate op fun j => rescaleFormula c (args j)

omit [Field F] in
private theorem leafSizeIn_rescaleFormula (c : Fin n → F) (Y : Finset (Fin n))
    (φ : Formula (arithSignature F) n) : (rescaleFormula c φ).leafSizeIn Y = φ.leafSizeIn Y := by
  induction φ with
  | input i =>
    simp only [rescaleFormula, Formula.gate₂, Formula.leafSizeIn_gate, Formula.leafSizeIn_input,
      Fin.sum_univ_two, Fin.cast_refl, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.sum_univ_zero, zero_add]
  | gate op args ih =>
    simp only [rescaleFormula, Formula.leafSizeIn_gate]
    exact Finset.sum_congr rfl fun j _ => ih j

omit [Field F] in
private theorem isReadOnce_rescaleFormula (c : Fin n → F) {φ : Formula (arithSignature F) n}
    (hro : IsReadOnce φ) : IsReadOnce (rescaleFormula c φ) := fun i => by
  rw [leafSizeIn_rescaleFormula]
  exact hro i

private theorem formulaPoly_rescaleFormula (c : Fin n → F)
    (φ : Formula (arithSignature F) n) :
    formulaPoly (rescaleFormula c φ) = rescaleHom c (formulaPoly φ) := by
  induction φ with
  | input i =>
    simp only [rescaleFormula, formulaPoly, Formula.eval_gate₂, Formula.eval_gate,
      Formula.eval_input, Fin.cast_refl, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      arithInterpretationWith_mul, arithInterpretationWith_const, rescaleHom_apply,
      MvPolynomial.aeval_X]
  | gate op args ih =>
    cases op with
    | add =>
      change formulaPoly (rescaleFormula c (args 0)) + formulaPoly (rescaleFormula c (args 1)) =
        rescaleHom c (formulaPoly (args 0) + formulaPoly (args 1))
      rw [map_add, ih 0, ih 1]
    | mul =>
      change formulaPoly (rescaleFormula c (args 0)) * formulaPoly (rescaleFormula c (args 1)) =
        rescaleHom c (formulaPoly (args 0) * formulaPoly (args 1))
      rw [map_mul, ih 0, ih 1]
    | const r =>
      change MvPolynomial.C r = rescaleHom c (MvPolynomial.C r)
      simp only [rescaleHom_apply, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]

/-- A polynomial `p` is constant if it equals `MvPolynomial.C (p.coeff 0)`. -/
private theorem eq_C_iff_forall_pos_homogeneousComponent_eq_zero (p : MvPolynomial (Fin n) F) :
    (∃ c : F, p = MvPolynomial.C c) ↔
      ∀ d : ℕ, 1 ≤ d → MvPolynomial.homogeneousComponent d p = 0 := by
  constructor
  · rintro ⟨c, rfl⟩ d hd
    ext m
    rw [MvPolynomial.coeff_homogeneousComponent,
      show (0 : MvPolynomial (Fin n) F).coeff m = 0 from rfl]
    split_ifs with hm
    · rw [MvPolynomial.coeff_C, ite_eq_right]
      intro hm0
      subst hm0
      have h0 : (0 : Fin n →₀ ℕ).degree = 0 := by simp [Finsupp.degree]
      omega
    · rfl
  · intro hall
    refine ⟨p.coeff 0, ?_⟩
    ext m
    by_cases hm0 : m = 0
    · subst hm0; rw [MvPolynomial.coeff_C, ite_eq_left rfl]
    · rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hm0)]
      have hpos : 1 ≤ m.degree := by
        have hne : m.support.Nonempty := Finsupp.support_nonempty_iff.mpr hm0
        rcases hne with ⟨i, hi⟩
        have h1 : 1 ≤ m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        exact le_trans h1 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi)
      have hcomp := hall m.degree hpos
      have hc := congrArg (fun q : MvPolynomial (Fin n) F => q.coeff m) hcomp
      rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left rfl] at hc
      exact hc

private theorem homogeneousComponent_mul_eq (d : ℕ) (p₁ p₂ : MvPolynomial (Fin n) F) :
    MvPolynomial.homogeneousComponent d (p₁ * p₂) =
      ∑ x ∈ Finset.antidiagonal d,
        MvPolynomial.homogeneousComponent x.1 p₁ * MvPolynomial.homogeneousComponent x.2 p₂ := by
  have hdeg_eq : ∀ a : Fin n →₀ ℕ, a.degree = ∑ i : Fin n, a i := fun a =>
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi
  have hdeg_add : ∀ a b : Fin n →₀ ℕ, (a + b).degree = a.degree + b.degree := fun a b => by
    rw [hdeg_eq, hdeg_eq, hdeg_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finsupp.add_apply a b i
  ext m
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum]
  split_ifs with hm
  · rw [MvPolynomial.coeff_mul]
    simp_rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_homogeneousComponent]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hy_deg : y.1.degree + y.2.degree = d := by
      have hy_eq : y.1 + y.2 = m := Finset.mem_antidiagonal.mp hy
      rw [← hm, ← hy_eq, hdeg_add]
    rw [Finset.sum_eq_single (y.1.degree, y.2.degree)]
    · simp only [↓reduceIte]
    · intro x _ hne
      by_cases h1 : y.1.degree = x.1
      · have h2 : y.2.degree ≠ x.2 := fun h2 => hne (Prod.ext h1.symm h2.symm)
        simp only [h1, ↓reduceIte, h2, mul_zero]
      · simp only [h1, ↓reduceIte, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr hy_deg) hnot
  · symm
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun y hy => ?_
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    split_ifs with h1 h2
    · exfalso
      apply hm
      have hy_eq : y.1 + y.2 = m := Finset.mem_antidiagonal.mp hy
      rw [← hy_eq, hdeg_add, h1, h2]
      exact Finset.mem_antidiagonal.mp hx
    · exact mul_zero _
    · exact zero_mul _
    · exact zero_mul _

/-- Helper for the multiplication gate: if `p₁` has a homogeneous component of degree `≥ 1` outside
`I` and `p₂` has some homogeneous component outside `I` (with `I` prime), then `p₁ * p₂` has a
homogeneous component of degree `≥ 1` outside `I`. -/
private theorem exists_pos_homogeneousComponent_notMem_mul
    {I : Ideal (MvPolynomial (Fin n) F)} (hI : I.IsPrime)
    {p₁ p₂ : MvPolynomial (Fin n) F}
    (h1 : ∃ d ≥ 1, MvPolynomial.homogeneousComponent d p₁ ∉ I)
    (h2 : ∃ d, MvPolynomial.homogeneousComponent d p₂ ∉ I) :
    ∃ d ≥ 1, MvPolynomial.homogeneousComponent d (p₁ * p₂) ∉ I := by
  have hcomp_gt : ∀ (q : MvPolynomial (Fin n) F) (d : ℕ), q.totalDegree < d →
      MvPolynomial.homogeneousComponent d q = 0 := fun q d hlt => by
    ext m
    rw [MvPolynomial.coeff_homogeneousComponent,
      show (0 : MvPolynomial (Fin n) F).coeff m = 0 from rfl]
    split_ifs with hm
    · by_contra hne
      have hle : m.degree ≤ q.totalDegree :=
        Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ c => c)
          (MvPolynomial.mem_support_iff.mpr hne)
      omega
    · rfl
  have hex_max : ∀ (q : MvPolynomial (Fin n) F),
      (∃ d, MvPolynomial.homogeneousComponent d q ∉ I) →
      ∃ d, MvPolynomial.homogeneousComponent d q ∉ I ∧
        ∀ i, d < i → MvPolynomial.homogeneousComponent i q ∈ I := by
    intro q hq
    classical
    let S : Finset ℕ := (Finset.range (q.totalDegree + 1)).filter fun d =>
      MvPolynomial.homogeneousComponent d q ∉ I
    have hmemS : ∀ d, MvPolynomial.homogeneousComponent d q ∉ I → d ∈ S := fun d hd => by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hd⟩
      by_contra hge
      exact hd (by rw [hcomp_gt q d (by omega)]; exact I.zero_mem)
    have hSne : S.Nonempty := by
      rcases hq with ⟨d, hd⟩
      exact ⟨d, hmemS d hd⟩
    refine ⟨S.max' hSne, (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2, fun i hi => ?_⟩
    by_contra hnot
    exact not_le_of_gt hi (Finset.le_max' S i (hmemS i hnot))
  rcases h1 with ⟨d₀, hd₀_pos, hd₀_not⟩
  rcases hex_max p₁ ⟨d₀, hd₀_not⟩ with ⟨d₁, hd₁_notMem, hgt₁⟩
  rcases hex_max p₂ h2 with ⟨d₂, hd₂_notMem, hgt₂⟩
  have hd₁_pos : 1 ≤ d₁ := by
    by_contra hlt
    have : d₁ < d₀ := by omega
    exact hd₀_not (hgt₁ d₀ this)
  refine ⟨d₁ + d₂, by omega, fun hmem => ?_⟩
  rw [homogeneousComponent_mul_eq] at hmem
  have hpair_mem : (d₁, d₂) ∈ Finset.antidiagonal (d₁ + d₂) := Finset.mem_antidiagonal.mpr rfl
  have hrest_mem :
      ∑ x ∈ (Finset.antidiagonal (d₁ + d₂)).erase (d₁, d₂),
        MvPolynomial.homogeneousComponent x.1 p₁ *
          MvPolynomial.homogeneousComponent x.2 p₂ ∈ I := by
    refine I.sum_mem fun x hx => ?_
    have hx_ne : x ≠ (d₁, d₂) := (Finset.mem_erase.mp hx).1
    have hx_sum : x.1 + x.2 = d₁ + d₂ := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
    rcases lt_trichotomy x.1 d₁ with hlt | heq | hgt
    · exact I.mul_mem_left _ (hgt₂ x.2 (by omega))
    · have : x.2 = d₂ := by omega
      exact absurd (Prod.ext heq this) hx_ne
    · exact I.mul_mem_right _ (hgt₁ x.1 hgt)
  have hsplit :
      MvPolynomial.homogeneousComponent d₁ p₁ * MvPolynomial.homogeneousComponent d₂ p₂ +
        ∑ x ∈ (Finset.antidiagonal (d₁ + d₂)).erase (d₁, d₂),
          MvPolynomial.homogeneousComponent x.1 p₁ * MvPolynomial.homogeneousComponent x.2 p₂ =
      ∑ x ∈ Finset.antidiagonal (d₁ + d₂),
        MvPolynomial.homogeneousComponent x.1 p₁ * MvPolynomial.homogeneousComponent x.2 p₂ :=
    Finset.add_sum_erase _ _ hpair_mem
  have hprod_mem :
      MvPolynomial.homogeneousComponent d₁ p₁ * MvPolynomial.homogeneousComponent d₂ p₂ ∈ I := by
    have hsub := I.sub_mem hmem hrest_mem
    rw [← hsplit, add_sub_cancel_right] at hsub
    exact hsub
  exact (hI.mem_or_mem hprod_mem).elim hd₁_notMem hd₂_notMem

/-- Helper for the addition gate: if `p₁` and `p₂` are multilinear and variable-disjoint, and `p₁`
has a homogeneous component of degree `d ≥ 1` outside `Van[RFE_1^0]`, then `p₁ + p₂` also has its
degree-`d` homogeneous component outside `Van[RFE_1^0]` (following Section 3 via Lemma 14). -/
private theorem add_homogeneousComponent_notMem_of_disjoint_vars {a : Fin n → F}
    (ha : Function.Injective a) {p₁ p₂ : MvPolynomial (Fin n) F}
    (hml₁ : IsMultilinear p₁) (hml₂ : IsMultilinear p₂)
    (hdisj_vars : ∀ i : Fin n, p₁.degreeOf i = 0 ∨ p₂.degreeOf i = 0)
    {d : ℕ} (hd1 : 1 ≤ d)
    (h1_not : MvPolynomial.homogeneousComponent d p₁ ∉ rfeVanishingIdeal a 0 1) :
    MvPolynomial.homogeneousComponent d (p₁ + p₂) ∉ rfeVanishingIdeal a 0 1 := by
  have h1_ne : MvPolynomial.homogeneousComponent d p₁ ≠ 0 := fun h0 =>
    h1_not (by rw [h0]; exact Ideal.zero_mem _)
  have hcomp_add : MvPolynomial.homogeneousComponent d (p₁ + p₂) =
      MvPolynomial.homogeneousComponent d p₁ + MvPolynomial.homogeneousComponent d p₂ :=
    map_add (MvPolynomial.homogeneousComponent d) p₁ p₂
  have hsupp_disj : ∀ m, m ∈ (MvPolynomial.homogeneousComponent d p₁).support →
      m ∉ (MvPolynomial.homogeneousComponent d p₂).support := by
    intro m hm1 hm2
    have hm1_p : m ∈ p₁.support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hm1
      split_ifs at hm1 with h
      · exact MvPolynomial.mem_support_iff.mpr hm1
      · exact absurd rfl hm1
    have hm2_p : m ∈ p₂.support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hm2
      split_ifs at hm2 with h
      · exact MvPolynomial.mem_support_iff.mpr hm2
      · exact absurd rfl hm2
    have hdeg_m : m.degree = d := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hm1
      split_ifs at hm1 with hw
      · exact hw
      · exact absurd rfl hm1
    have hm_ne : m ≠ 0 := by
      intro h0
      subst h0
      have h0deg : (0 : Fin n →₀ ℕ).degree = 0 := by simp [Finsupp.degree]
      omega
    rcases Finsupp.support_nonempty_iff.mpr hm_ne with ⟨i, hi⟩
    have hpos : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    rcases hdisj_vars i with h01 | h02
    · have := (MvPolynomial.degreeOf_le_iff.mp (le_of_eq h01)) m hm1_p; omega
    · have := (MvPolynomial.degreeOf_le_iff.mp (le_of_eq h02)) m hm2_p; omega
  have hsum_ne : MvPolynomial.homogeneousComponent d (p₁ + p₂) ≠ 0 := by
    rcases MvPolynomial.support_nonempty.mpr h1_ne with ⟨m, hm⟩
    intro h0
    have hc := congrArg (fun q : MvPolynomial (Fin n) F => q.coeff m) h0
    rw [hcomp_add] at hc
    have hadd : (MvPolynomial.homogeneousComponent d p₁ +
        MvPolynomial.homogeneousComponent d p₂).coeff m =
        (MvPolynomial.homogeneousComponent d p₁).coeff m +
        (MvPolynomial.homogeneousComponent d p₂).coeff m := Finsupp.add_apply _ _ _
    rw [hadd, MvPolynomial.notMem_support_iff.mp (hsupp_disj m hm), add_zero] at hc
    exact MvPolynomial.mem_support_iff.mp hm hc
  have hml_sum : IsMultilinear (p₁ + p₂) := fun i =>
    (MvPolynomial.degreeOf_add_le i p₁ p₂).trans (max_le (hml₁ i) (hml₂ i))
  intro hvan
  have hcond := (lemma14_homogeneous_multilinear_mem_iff ha hsum_ne
    (MvPolynomial.homogeneousComponent_isHomogeneous d (p₁ + p₂))
    (isMultilinear_homogeneousComponent hml_sum d)).mp hvan
  have h1_mem : MvPolynomial.homogeneousComponent d p₁ ∈ rfeVanishingIdeal a 0 1 := by
    rw [lemma14_homogeneous_multilinear_mem_iff ha h1_ne
      (MvPolynomial.homogeneousComponent_isHomogeneous d p₁)
      (isMultilinear_homogeneousComponent hml₁ d)]
    refine ⟨hcond.1, fun K L hdisj hK hL => ?_⟩
    have hK0 : K = ∅ := Finset.card_eq_zero.mp hK
    subst hK0
    rcases Finset.card_eq_one.mp hL with ⟨i, rfl⟩
    have hpd2 : pderivFinset {i} (MvPolynomial.homogeneousComponent d p₂) = 0 ∨
        pderivFinset {i} (MvPolynomial.homogeneousComponent d p₁) = 0 := by
      have hdeg_le : ∀ (q : MvPolynomial (Fin n) F),
          q.degreeOf i = 0 → pderivFinset {i} (MvPolynomial.homogeneousComponent d q) = 0 := by
        intro q hqi
        have hcomp_i : (MvPolynomial.homogeneousComponent d q).degreeOf i = 0 := by
          refine Nat.eq_zero_of_le_zero (MvPolynomial.degreeOf_le_iff.mpr fun m hm => ?_)
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hm
          split_ifs at hm with hw
          · exact (MvPolynomial.degreeOf_le_iff.mp (le_of_eq hqi)) m
              (MvPolynomial.mem_support_iff.mpr hm)
          · exact absurd rfl hm
        rw [pderivFinset_eq_fold, Finset.toList_singleton, List.foldr_cons, List.foldr_nil]
        ext m
        rw [MvPolynomial.coeff_pderiv, show (0 : MvPolynomial (Fin n) F).coeff m = 0 from rfl]
        have hq0 : (MvPolynomial.homogeneousComponent d q).coeff (m + Finsupp.single i 1) = 0 := by
          by_contra hne
          have hle := (MvPolynomial.degreeOf_le_iff.mp (le_of_eq hcomp_i))
            (m + Finsupp.single i 1) (MvPolynomial.mem_support_iff.mpr hne)
          rw [Finsupp.add_apply, Finsupp.single_eq_same] at hle
          omega
        rw [hq0, zero_mul]
      rcases hdisj_vars i with h01 | h02
      · exact Or.inr (hdeg_le p₁ h01)
      · exact Or.inl (hdeg_le p₂ h02)
    rcases hpd2 with h2zero | h1zero
    · have hev := hcond.2 ∅ {i} hdisj rfl rfl
      have hpd_add : pderivFinset {i} (MvPolynomial.homogeneousComponent d (p₁ + p₂)) =
          pderivFinset {i} (MvPolynomial.homogeneousComponent d p₁) +
            pderivFinset {i} (MvPolynomial.homogeneousComponent d p₂) := by
        simp only [hcomp_add, pderivFinset_eq_fold, Finset.toList_singleton, List.foldr_cons,
          List.foldr_nil, map_add]
      rw [hpd_add, h2zero, add_zero] at hev
      exact hev
    · rw [h1zero, evalZeroOn_apply, map_zero, map_zero]
  exact h1_not h1_mem

/-- **Read-Once Formula Nonconstant Hitting (Section 3)**: for every read-once arithmetic formula
`φ` computing a nonconstant polynomial `formulaPoly φ`, there exists a homogeneous component of
degree `d ≥ 1` outside `Van[RFE_1^0]`. Consequently, `RFE_1^0` hits `formulaPoly φ + C c` for
every constant `c : F`. -/
theorem readOnceFormula_nonconstant_hit_rfe {a : Fin n → F} (ha : Function.Injective a)
    {φ : Formula (arithSignature F) n} (hro : IsReadOnce φ)
    (hnc : ∀ c : F, formulaPoly φ ≠ MvPolynomial.C c) :
    ∀ c : F, rfeHits a 0 1 (formulaPoly φ + MvPolynomial.C c) := by
  have hex : ∀ ψ : Formula (arithSignature F) n, IsReadOnce ψ →
      (∀ c : F, formulaPoly ψ ≠ MvPolynomial.C c) →
      ∃ d ≥ 1, MvPolynomial.homogeneousComponent d (formulaPoly ψ) ∉
        rfeVanishingIdeal a 0 1 := by
    intro ψ
    induction ψ with
    | input i =>
      intro _ _
      refine ⟨1, le_rfl, fun hmem => ?_⟩
      have hX : MvPolynomial.homogeneousComponent 1 (MvPolynomial.X i : MvPolynomial (Fin n) F) =
          MvPolynomial.X i := by
        ext m
        rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_X]
        by_cases h1 : m.degree = 1
        · rw [ite_eq_left h1]
        · rw [ite_eq_right h1, ite_eq_right]
          intro h2
          apply h1
          rw [← h2]
          change ∑ j ∈ (Finsupp.single i 1).support, (Finsupp.single i 1) j = 1
          simp
      change MvPolynomial.homogeneousComponent 1 (MvPolynomial.X i) ∈ _ at hmem
      rw [hX] at hmem
      have hcond := (lemma14_homogeneous_multilinear_mem_iff ha (MvPolynomial.X_ne_zero i)
        (MvPolynomial.isHomogeneous_X F i) (isMultilinear_X i)).mp hmem
      omega
    | gate op args ih =>
      intro hro_g hnc_g
      have hargs_ro : ∀ k, IsReadOnce (args k) := fun k i => by
        have hle := hro_g i
        rw [Formula.leafSizeIn_gate] at hle
        exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans hle
      cases op with
      | const c =>
        exact absurd rfl (hnc_g c)
      | add =>
        have hpoly : formulaPoly (Formula.gate .add args) =
            formulaPoly (args 0) + formulaPoly (args 1) := rfl
        have hdisj : ∀ i : Fin n,
            (formulaPoly (args 0)).degreeOf i = 0 ∨ (formulaPoly (args 1)).degreeOf i = 0 := by
          intro i
          have hsum : (args 0).leafSizeIn {i} + (args 1).leafSizeIn {i} ≤ 1 := by
            have hle := hro_g i
            simpa only [Formula.leafSizeIn_gate, Fin.sum_univ_two] using hle
          rcases Nat.eq_zero_or_pos ((args 0).leafSizeIn {i}) with h0 | hpos
          · exact Or.inl (degreeOf_formulaPoly_eq_zero_of_leafSizeIn_eq_zero h0)
          · exact Or.inr (degreeOf_formulaPoly_eq_zero_of_leafSizeIn_eq_zero (by omega))
        by_cases hnc0 : ∀ c : F, formulaPoly (args 0) ≠ MvPolynomial.C c
        · rcases ih 0 (hargs_ro 0) hnc0 with ⟨d, hd1, hd_not⟩
          rw [hpoly]
          exact ⟨d, hd1, add_homogeneousComponent_notMem_of_disjoint_vars ha
            (isMultilinear_formulaPoly_of_isReadOnce (hargs_ro 0))
            (isMultilinear_formulaPoly_of_isReadOnce (hargs_ro 1)) hdisj hd1 hd_not⟩
        · push Not at hnc0
          rcases hnc0 with ⟨c₀, hc₀⟩
          have hnc1 : ∀ c : F, formulaPoly (args 1) ≠ MvPolynomial.C c := fun c hc1 =>
            hnc_g (c₀ + c) (by rw [hpoly, hc₀, hc1, map_add])
          rcases ih 1 (hargs_ro 1) hnc1 with ⟨d, hd1, hd_not⟩
          rw [hpoly, add_comm]
          exact ⟨d, hd1, add_homogeneousComponent_notMem_of_disjoint_vars ha
            (isMultilinear_formulaPoly_of_isReadOnce (hargs_ro 1))
            (isMultilinear_formulaPoly_of_isReadOnce (hargs_ro 0))
            (fun i => (hdisj i).symm) hd1 hd_not⟩
      | mul =>
        have hpoly : formulaPoly (Formula.gate .mul args) =
            formulaPoly (args 0) * formulaPoly (args 1) := rfl
        have hne0 : formulaPoly (args 0) ≠ 0 := fun h0 =>
          hnc_g 0 (by rw [hpoly, h0, zero_mul, map_zero])
        have hne1 : formulaPoly (args 1) ≠ 0 := fun h0 =>
          hnc_g 0 (by rw [hpoly, h0, mul_zero, map_zero])
        have hnonvan : ∀ k : Fin 2, formulaPoly (args k) ≠ 0 →
            ∃ d, MvPolynomial.homogeneousComponent d (formulaPoly (args k)) ∉
              rfeVanishingIdeal a 0 1 := fun k hnek => by
          by_cases hnck : ∀ c : F, formulaPoly (args k) ≠ MvPolynomial.C c
          · rcases ih k (hargs_ro k) hnck with ⟨d, _, hd⟩
            exact ⟨d, hd⟩
          · push Not at hnck
            rcases hnck with ⟨c, hc⟩
            have hc_ne : c ≠ 0 := fun h0 => hnek (by rw [hc, h0, map_zero])
            refine ⟨0, fun hmem => ?_⟩
            have h0 : MvPolynomial.homogeneousComponent 0 (formulaPoly (args k)) =
                MvPolynomial.C c := by
              rw [hc]
              ext m
              rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_C]
              by_cases h1 : m.degree = 0
              · rw [ite_eq_left h1]
              · rw [ite_eq_right h1, ite_eq_right]
                intro h2
                apply h1
                rw [← h2]
                simp [Finsupp.degree]
            rw [h0] at hmem
            have hseed : IsRFESeed a 0 1 (1 : F[X]) (1 : F[X]) :=
              ⟨by rw [Polynomial.natDegree_one],
               by rw [Polynomial.natDegree_one]; exact Nat.zero_le 1,
               fun _ => by rw [Polynomial.eval_one]; exact one_ne_zero⟩
            have hv := hmem F 1 1 hseed
            simp only [MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at hv
            exact hc_ne hv
        by_cases hnc0 : ∀ c : F, formulaPoly (args 0) ≠ MvPolynomial.C c
        · rw [hpoly]
          exact exists_pos_homogeneousComponent_notMem_mul (rfeVanishingIdeal_isPrime a 0 1)
            (ih 0 (hargs_ro 0) hnc0) (hnonvan 1 hne1)
        · push Not at hnc0
          rcases hnc0 with ⟨c₀, hc₀⟩
          have hnc1 : ∀ c : F, formulaPoly (args 1) ≠ MvPolynomial.C c := fun c hc1 =>
            hnc_g (c₀ * c) (by rw [hpoly, hc₀, hc1, map_mul])
          rw [hpoly, mul_comm]
          exact exists_pos_homogeneousComponent_notMem_mul (rfeVanishingIdeal_isPrime a 0 1)
            (ih 1 (hargs_ro 1) hnc1) (hnonvan 0 hne0)
  rcases hex φ hro hnc with ⟨d, hd1, hd_not⟩
  intro c hvan
  have hall := (prop15_mem_rfeVanishingIdeal_iff_homogeneousComponent a 0 1 _).mp hvan d
  have hC0 : MvPolynomial.homogeneousComponent d (MvPolynomial.C c : MvPolynomial (Fin n) F) = 0 :=
    (eq_C_iff_forall_pos_homogeneousComponent_eq_zero _).mp ⟨c, rfl⟩ d hd1
  rw [map_add, hC0, add_zero] at hall
  exact hd_not hall

/-- Every nonzero polynomial computed by a read-once arithmetic formula is hit by `RFE_1^0`. -/
theorem readOnceFormula_hit_rfe {a : Fin n → F} (ha : Function.Injective a)
    {φ : Formula (arithSignature F) n} (hro : IsReadOnce φ) (hne : formulaPoly φ ≠ 0) :
    rfeHits a 0 1 (formulaPoly φ) := by
  by_cases hnc : ∀ c : F, formulaPoly φ ≠ MvPolynomial.C c
  · have h := readOnceFormula_nonconstant_hit_rfe ha hro hnc 0
    simpa only [map_zero, add_zero] using h
  · push Not at hnc
    rcases hnc with ⟨c, hc⟩
    have hc_ne : c ≠ 0 := fun h0 => hne (by rw [hc, h0, map_zero])
    intro hvan
    rw [hc] at hvan
    have hseed : IsRFESeed a 0 1 (1 : F[X]) (1 : F[X]) :=
      ⟨by rw [Polynomial.natDegree_one],
       by rw [Polynomial.natDegree_one]; exact Nat.zero_le 1,
       fun _ => by rw [Polynomial.eval_one]; exact one_ne_zero⟩
    have hv := hvan F 1 1 hseed
    simp only [MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at hv
    exact hc_ne hv

/-- Every nonzero polynomial computed by a read-once arithmetic formula is hit by `SV^1`. -/
theorem readOnceFormula_hit_sv {a : Fin n → F} (ha : Function.Injective a)
    {φ : Formula (arithSignature F) n} (hro : IsReadOnce φ) (hne : formulaPoly φ ≠ 0) :
    svHits a 1 (formulaPoly φ) := by
  intro hvan
  rw [lemma23_sv_iff_rfe ha le_rfl (formulaPoly φ)] at hvan
  have hsc_ne : ∀ i : Fin n, svRescaleCoeff a i ≠ 0 := fun i => by
    rw [svRescaleCoeff_apply]
    exact inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hj).1 (ha h).symm)
  have hr_ne : rescaleHom (svRescaleCoeff a) (formulaPoly φ) ≠ 0 := by
    intro h0
    have hinv : (rescaleHom fun i => (svRescaleCoeff a i)⁻¹).comp
        (rescaleHom (svRescaleCoeff a)) = AlgHom.id F (MvPolynomial (Fin n) F) := by
      ext i
      simp only [AlgHom.comp_apply, AlgHom.id_apply, rescaleHom_apply, MvPolynomial.aeval_X,
        map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (hsc_ne i), map_one, one_mul]
    have hφ0 : formulaPoly φ = 0 := by
      have := AlgHom.congr_fun hinv (formulaPoly φ)
      rw [AlgHom.comp_apply, h0, map_zero, AlgHom.id_apply] at this
      exact this.symm
    exact hne hφ0
  rw [← formulaPoly_rescaleFormula] at hvan hr_ne
  exact readOnceFormula_hit_rfe ha (isReadOnce_rescaleFormula (svRescaleCoeff a) hro) hr_ne hvan

end ReadOnceFormulas

end Papers.lipics_itcs_2022_119
