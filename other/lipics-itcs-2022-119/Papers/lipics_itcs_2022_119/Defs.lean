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

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Supported
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Ideal.Span

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finsupp.Basic

/-!
# Core definitions for Rational Function Evaluation and Shpilka-Volkovich generators

This module defines the Rational Function Evaluation (RFE) generator, the Shpilka-Volkovich (SV)
generator, their vanishing ideals, the Elementary Vandermonde Circulation (`EVC`) polynomials,
cored polynomials, monomial projections, and `(K, L)`-unminored monomials.
-/

public section

open scoped Polynomial

namespace Papers.lipics_itcs_2022_119

universe u

variable {F : Type u} [Field F] {n : ℕ}

section RFE

/-- The evaluation point `(g(a_i) / h(a_i))_{i ∈ Fin n}` produced by the RFE generator over a
field extension `K` of `F` from a numerator polynomial `g` and denominator polynomial `h`. -/
@[expose] noncomputable def rfePoint {K : Type*} [Field K] [Algebra F K]
    (a : Fin n → F) (g h : K[X]) : Fin n → K :=
  fun i => g.eval (algebraMap F K (a i)) / h.eval (algebraMap F K (a i))

/-- Entrywise formula for `rfePoint`. -/
theorem rfePoint_apply {K : Type*} [Field K] [Algebra F K]
    (a : Fin n → F) (g h : K[X]) (i : Fin n) :
    rfePoint a g h i = g.eval (algebraMap F K (a i)) / h.eval (algebraMap F K (a i)) :=
  rfl

/-- A pair `(g, h)` of univariate polynomials over a field extension `K` of `F` is a valid seed
for `RFE_l^k` with abscissas `a` when `deg g ≤ k`, `deg h ≤ l`, and `h(a_i) ≠ 0` for all `i`. -/
@[expose] def IsRFESeed {K : Type*} [Field K] [Algebra F K]
    (a : Fin n → F) (k l : ℕ) (g h : K[X]) : Prop :=
  g.natDegree ≤ k ∧ h.natDegree ≤ l ∧ ∀ i : Fin n, h.eval (algebraMap F K (a i)) ≠ 0

/-- The vanishing ideal `Van[RFE_l^k]` of the Rational Function Evaluation generator `RFE_l^k`
with abscissas `a : Fin n → F`. A polynomial `p` lies in `Van[RFE_l^k]` iff it vanishes at
`rfePoint a g h` for every valid seed `(g, h)` over every field extension `K` of `F` in the same
universe. -/
@[expose] def rfeVanishingIdeal (a : Fin n → F) (k l : ℕ) : Ideal (MvPolynomial (Fin n) F) where
  carrier := {p | ∀ (K : Type u) [Field K] [Algebra F K] (g h : K[X]),
    IsRFESeed a k l g h → MvPolynomial.aeval (rfePoint a g h) p = 0}
  add_mem' hp hq K _ _ g h hseed := by
    rw [map_add, hp K g h hseed, hq K g h hseed, add_zero]
  zero_mem' K _ _ g h _ := map_zero _
  smul_mem' c p hp K _ _ g h hseed := by
    rw [smul_eq_mul, map_mul, hp K g h hseed, mul_zero]

/-- Membership characterization for `rfeVanishingIdeal`. -/
theorem mem_rfeVanishingIdeal {a : Fin n → F} {k l : ℕ} {p : MvPolynomial (Fin n) F} :
    p ∈ rfeVanishingIdeal a k l ↔
      ∀ (K : Type u) [Field K] [Algebra F K] (g h : K[X]),
        IsRFESeed a k l g h → MvPolynomial.aeval (rfePoint a g h) p = 0 :=
  Iff.rfl

/-- `RFE_l^k` hits a polynomial `p` when `p` does not belong to `Van[RFE_l^k]`. -/
@[expose] def rfeHits (a : Fin n → F) (k l : ℕ) (p : MvPolynomial (Fin n) F) : Prop :=
  p ∉ rfeVanishingIdeal a k l

/-- Increasing either degree bound `k` or `l` shrinks the vanishing ideal `Van[RFE_l^k]`. -/
theorem rfeVanishingIdeal_antitone {a : Fin n → F} {k₁ k₂ l₁ l₂ : ℕ}
    (hk : k₁ ≤ k₂) (hl : l₁ ≤ l₂) :
    rfeVanishingIdeal a k₂ l₂ ≤ rfeVanishingIdeal a k₁ l₁ := by
  intro p hp K _ _ g h ⟨hg, hh, hne⟩
  exact hp K g h ⟨hg.trans hk, hh.trans hl, hne⟩

/-- If `RFE_{l₁}^{k₁}` hits `p` and `k₁ ≤ k₂`, `l₁ ≤ l₂`, then `RFE_{l₂}^{k₂}` hits `p`. -/
theorem rfeHits_mono {a : Fin n → F} {k₁ k₂ l₁ l₂ : ℕ} {p : MvPolynomial (Fin n) F}
    (hk : k₁ ≤ k₂) (hl : l₁ ≤ l₂) (h : rfeHits a k₁ l₁ p) : rfeHits a k₂ l₂ p :=
  fun hp => h (rfeVanishingIdeal_antitone hk hl hp)

end RFE

section SV

/-- The `i`-th Lagrange basis polynomial evaluated at `y` over a field extension `K` of `F`:
`L_i(y) = ∏_{i' ≠ i} (y - a_{i'}) / (a_i - a_{i'})`. -/
@[expose] noncomputable def svLagrange {K : Type*} [Field K] [Algebra F K]
    (a : Fin n → F) (i : Fin n) (y : K) : K :=
  ∏ i' ∈ Finset.univ.erase i,
    (y - algebraMap F K (a i')) / (algebraMap F K (a i) - algebraMap F K (a i'))

/-- Product formula for `svLagrange`. -/
theorem svLagrange_eq_prod {K : Type*} [Field K] [Algebra F K]
    (a : Fin n → F) (i : Fin n) (y : K) :
    svLagrange a i y = ∏ i' ∈ Finset.univ.erase i,
      (y - algebraMap F K (a i')) / (algebraMap F K (a i) - algebraMap F K (a i')) :=
  rfl

/-- The point generated by the Shpilka-Volkovich generator `SV^l` on seed `(y, z)`. -/
@[expose] noncomputable def svPoint {K : Type*} [Field K] [Algebra F K]
    (a : Fin n → F) {l : ℕ} (y z : Fin l → K) : Fin n → K :=
  fun i => ∑ j : Fin l, z j * svLagrange a i (y j)

/-- Coordinate formula for `svPoint`. -/
theorem svPoint_apply {K : Type*} [Field K] [Algebra F K]
    (a : Fin n → F) {l : ℕ} (y z : Fin l → K) (i : Fin n) :
    svPoint a y z i = ∑ j : Fin l, z j * svLagrange a i (y j) :=
  rfl

/-- The vanishing ideal `Van[SV^l]` of the Shpilka-Volkovich generator `SV^l` with abscissas
`a : Fin n → F`. -/
@[expose] def svVanishingIdeal (a : Fin n → F) (l : ℕ) : Ideal (MvPolynomial (Fin n) F) where
  carrier := {p | ∀ (K : Type u) [Field K] [Algebra F K] (y z : Fin l → K),
    MvPolynomial.aeval (svPoint a y z) p = 0}
  add_mem' hp hq K _ _ y z := by
    rw [map_add, hp K y z, hq K y z, add_zero]
  zero_mem' K _ _ y z := map_zero _
  smul_mem' c p hp K _ _ y z := by
    rw [smul_eq_mul, map_mul, hp K y z, mul_zero]

/-- Membership characterization for `svVanishingIdeal`. -/
theorem mem_svVanishingIdeal {a : Fin n → F} {l : ℕ} {p : MvPolynomial (Fin n) F} :
    p ∈ svVanishingIdeal a l ↔
      ∀ (K : Type u) [Field K] [Algebra F K] (y z : Fin l → K),
        MvPolynomial.aeval (svPoint a y z) p = 0 :=
  Iff.rfl

/-- `SV^l` hits a polynomial `p` when `p` does not belong to `Van[SV^l]`. -/
@[expose] def svHits (a : Fin n → F) (l : ℕ) (p : MvPolynomial (Fin n) F) : Prop :=
  p ∉ svVanishingIdeal a l

/-- The diagonal algebra endomorphism rescaling each variable `X i ↦ C (c i) * X i`. -/
@[expose] noncomputable def rescaleHom (c : Fin n → F) :
    MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin n) F :=
  MvPolynomial.aeval (fun i => MvPolynomial.C (c i) * MvPolynomial.X i)

/-- Action of `rescaleHom c` as an `MvPolynomial.aeval`. -/
theorem rescaleHom_apply (c : Fin n → F) (p : MvPolynomial (Fin n) F) :
    rescaleHom c p = MvPolynomial.aeval (fun i => MvPolynomial.C (c i) * MvPolynomial.X i) p :=
  rfl

/-- Action of `rescaleHom c` on a variable `X i`. -/
theorem rescaleHom_X (c : Fin n → F) (i : Fin n) :
    rescaleHom c (MvPolynomial.X i) = MvPolynomial.C (c i) * MvPolynomial.X i :=
  MvPolynomial.aeval_X _ i

/-- The diagonal rescaling coefficients `1 / ∏_{i' ≠ i} (a_i - a_{i'})` relating `SV^l` and
`RFE_l^{l-1}` (Lemma 23). -/
@[expose] noncomputable def svRescaleCoeff (a : Fin n → F) (i : Fin n) : F :=
  (∏ i' ∈ Finset.univ.erase i, (a i - a i'))⁻¹

/-- Formula for `svRescaleCoeff`. -/
theorem svRescaleCoeff_apply (a : Fin n → F) (i : Fin n) :
    svRescaleCoeff a i = (∏ i' ∈ Finset.univ.erase i, (a i - a i'))⁻¹ :=
  rfl

/-- Evaluating `rescaleHom c p` at `v` equals evaluating `p` at
`fun i => algebraMap F K (c i) * v i`. -/
theorem aeval_rescaleHom {K : Type*} [CommSemiring K] [Algebra F K]
    (c : Fin n → F) (v : Fin n → K) (p : MvPolynomial (Fin n) F) :
    MvPolynomial.aeval v (rescaleHom c p) =
      MvPolynomial.aeval (fun i => algebraMap F K (c i) * v i) p := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp only [rescaleHom, MvPolynomial.aeval_C, AlgHom.commutes]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul]
    simp only [rescaleHom, MvPolynomial.aeval_X, map_mul, MvPolynomial.aeval_C]

/-- When every `c i` is nonzero, `rescaleHom (fun i => (c i)⁻¹)` is a two-sided inverse to
`rescaleHom c`. -/
theorem rescaleHom_comp_inv {c : Fin n → F} (hc : ∀ i, c i ≠ 0) (p : MvPolynomial (Fin n) F) :
    rescaleHom (fun i => (c i)⁻¹) (rescaleHom c p) = p := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp only [rescaleHom, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp]
    have hX : rescaleHom (fun j => (c j)⁻¹) (rescaleHom c (MvPolynomial.X i)) =
        MvPolynomial.X i := by
      simp only [rescaleHom, MvPolynomial.aeval_X, map_mul, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq]
      rw [← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ (hc i), MvPolynomial.C_1, one_mul]
    rw [hX]

/-- The diagonal rescaling coefficients `svRescaleCoeff a i` are nonzero whenever `a` is
injective. -/
theorem svRescaleCoeff_ne_zero {a : Fin n → F} (ha : Function.Injective a) (i : Fin n) :
    svRescaleCoeff a i ≠ 0 := by
  rw [svRescaleCoeff]
  refine inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun i' hi' => ?_)
  rw [Finset.mem_erase] at hi'
  exact sub_ne_zero.mpr (fun h => hi'.1 (ha h).symm)

end SV

section EVC

/-- The `(k + l + 2) × (k + l + 2)` matrix whose determinant defines `EVC_l^k[idx]` (Equation 4).
Its first `l + 1` columns are `a_{idx j}^{l - c} * X_{idx j}` (`0 ≤ c ≤ l`) and its remaining
`k + 1` columns are `a_{idx j}^{k + l + 1 - c}` (`l + 1 ≤ c ≤ k + l + 1`). -/
@[expose] noncomputable def evcMatrix (a : Fin n → F) (k l : ℕ)
    (idx : Fin (k + l + 2) → Fin n) :
    Matrix (Fin (k + l + 2)) (Fin (k + l + 2)) (MvPolynomial (Fin n) F) :=
  fun row col =>
    if (col : ℕ) ≤ l then
      MvPolynomial.C (a (idx row) ^ (l - (col : ℕ))) * MvPolynomial.X (idx row)
    else
      MvPolynomial.C (a (idx row) ^ (k + l + 1 - (col : ℕ)))

/-- Entrywise formula for `evcMatrix`. -/
theorem evcMatrix_apply (a : Fin n → F) (k l : ℕ) (idx : Fin (k + l + 2) → Fin n)
    (row col : Fin (k + l + 2)) :
    evcMatrix a k l idx row col =
      if (col : ℕ) ≤ l then
        MvPolynomial.C (a (idx row) ^ (l - (col : ℕ))) * MvPolynomial.X (idx row)
      else
        MvPolynomial.C (a (idx row) ^ (k + l + 1 - (col : ℕ))) :=
  rfl

/-- The Elementary Vandermonde Circulation polynomial `EVC_l^k[i_1, ..., i_{k+l+2}]` (Theorem 2,
Equation 4). -/
@[expose] noncomputable def evc (a : Fin n → F) (k l : ℕ)
    (idx : Fin (k + l + 2) → Fin n) : MvPolynomial (Fin n) F :=
  (evcMatrix a k l idx).det

/-- Determinant expression for `evc`. -/
theorem evc_eq_det (a : Fin n → F) (k l : ℕ) (idx : Fin (k + l + 2) → Fin n) :
    evc a k l idx = (evcMatrix a k l idx).det :=
  rfl

/-- The ideal generated by all instantiations of `EVC_l^k` over `Fin n`. -/
@[expose] noncomputable def evcIdeal (a : Fin n → F) (k l : ℕ) : Ideal (MvPolynomial (Fin n) F) :=
  Ideal.span (Set.range (evc a k l))

/-- Span expression for `evcIdeal`. -/
theorem evcIdeal_eq_span (a : Fin n → F) (k l : ℕ) :
    evcIdeal a k l = Ideal.span (Set.range (evc a k l)) :=
  rfl

/-- The core-restricted generating set of Theorem 2: all `EVC_l^k[idx]` with strictly increasing
`idx : Fin (k + l + 2) → Fin n` whose image contains the core `C`. -/
@[expose] def evcCoreSet (a : Fin n → F) (k l : ℕ) (C : Finset (Fin n)) :
    Set (MvPolynomial (Fin n) F) :=
  {p | ∃ idx : Fin (k + l + 2) → Fin n,
    StrictMono idx ∧ C ⊆ Finset.image idx Finset.univ ∧ p = evc a k l idx}

/-- The ideal generated by the core-restricted set `evcCoreSet a k l C`. -/
@[expose] noncomputable def evcCoreIdeal (a : Fin n → F) (k l : ℕ) (C : Finset (Fin n)) :
    Ideal (MvPolynomial (Fin n) F) :=
  Ideal.span (evcCoreSet a k l C)

/-- `evcCoreIdeal` is contained in `evcIdeal`. -/
theorem evcCoreIdeal_le_evcIdeal (a : Fin n → F) (k l : ℕ) (C : Finset (Fin n)) :
    evcCoreIdeal a k l C ≤ evcIdeal a k l := by
  refine Ideal.span_mono ?_
  rintro p ⟨idx, _, _, rfl⟩
  exact ⟨idx, rfl⟩

end EVC

section CoredAndProjection

/-- A polynomial `p` is `(c, t)`-cored with respect to a core `C : Finset (Fin n)` if `C.card ≤ c`
and every monomial in `p.support` depends on at most `t` variables outside `C` (Definition 7). -/
@[expose] def IsCoredWith (c t : ℕ) (C : Finset (Fin n)) (p : MvPolynomial (Fin n) F) : Prop :=
  C.card ≤ c ∧ ∀ d ∈ p.support, (d.support \ C).card ≤ t

/-- A polynomial `p` is `(c, t)`-cored if there exists a core `C` witnessing `IsCoredWith c t C p`
(Definition 7). -/
@[expose] def IsCored (c t : ℕ) (p : MvPolynomial (Fin n) F) : Prop :=
  ∃ C : Finset (Fin n), IsCoredWith c t C p

/-- The `S`-projection `⟨m | p⟩_S` of a polynomial `p` onto a monomial `m` (Definition 11).
When `m` is supported on `S`, this is the coefficient of `m` when expanding `p` in `{X_i : i ∈ S}`
with coefficients in `F[X_i : i ∉ S]`. -/
@[expose] noncomputable def proj (S : Finset (Fin n)) (m : Fin n →₀ ℕ)
    (p : MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
  ∑ d ∈ p.support.filter (fun d => ∀ i ∈ S, d i = m i),
    MvPolynomial.monomial (d.filter (· ∉ S)) (p.coeff d)

/-- Sum expansion of `proj S m p`. -/
theorem proj_eq_sum (S : Finset (Fin n)) (m : Fin n →₀ ℕ) (p : MvPolynomial (Fin n) F) :
    proj S m p =
      ∑ d ∈ p.support.filter (fun d => ∀ i ∈ S, d i = m i),
        MvPolynomial.monomial (d.filter (· ∉ S)) (p.coeff d) :=
  rfl

/-- Coefficient formula for `proj S m p`: it vanishes on monomials using any variable in `S`, and
on monomials `m'` supported outside `S` it equals `p.coeff (m.filter (· ∈ S) + m')`. -/
theorem coeff_proj (S : Finset (Fin n)) (m m' : Fin n →₀ ℕ) (p : MvPolynomial (Fin n) F) :
    (proj S m p).coeff m' =
      if ∀ i ∈ S, m' i = 0 then p.coeff (m.filter (· ∈ S) + m') else 0 := by
  classical
  rw [proj, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  split_ifs with hm'
  · let d₀ : Fin n →₀ ℕ := m.filter (· ∈ S) + m'
    have hd₀_S : ∀ i ∈ S, d₀ i = m i := by
      intro i hi
      simp only [d₀, Finsupp.add_apply, Finsupp.filter_apply_pos (fun x => x ∈ S) m hi,
        hm' i hi, add_zero]
    have hd₀_compl : d₀.filter (· ∉ S) = m' := by
      ext i
      by_cases hi : i ∈ S
      · rw [Finsupp.filter_apply_neg (fun x => x ∉ S) d₀ (not_not.mpr hi), hm' i hi]
      · rw [Finsupp.filter_apply_pos (fun x => x ∉ S) d₀ hi]
        simp only [d₀, Finsupp.add_apply, Finsupp.filter_apply_neg (fun x => x ∈ S) m hi, zero_add]
    by_cases hmem : d₀ ∈ p.support
    · rw [Finset.sum_eq_single d₀]
      · simp only [hd₀_compl, ↓reduceIte]
        rfl
      · intro d hd hne
        have hneq : d.filter (· ∉ S) ≠ m' := by
          intro heq
          apply hne
          ext i
          by_cases hi : i ∈ S
          · rw [(Finset.mem_filter.mp hd).2 i hi, hd₀_S i hi]
          · have h1 := Finsupp.ext_iff.mp heq i
            rw [Finsupp.filter_apply_pos (fun x => x ∉ S) d hi] at h1
            have h2 := Finsupp.ext_iff.mp hd₀_compl i
            rw [Finsupp.filter_apply_pos (fun x => x ∉ S) d₀ hi] at h2
            exact h1.trans h2.symm
        simp only [hneq, ↓reduceIte]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_filter.mpr ⟨hmem, hd₀_S⟩)
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun d hd => ?_
      have hneq : d.filter (· ∉ S) ≠ m' := by
        intro heq
        have hdeq : d = d₀ := by
          ext i
          by_cases hi : i ∈ S
          · rw [(Finset.mem_filter.mp hd).2 i hi, hd₀_S i hi]
          · have h1 := Finsupp.ext_iff.mp heq i
            rw [Finsupp.filter_apply_pos (fun x => x ∉ S) d hi] at h1
            have h2 := Finsupp.ext_iff.mp hd₀_compl i
            rw [Finsupp.filter_apply_pos (fun x => x ∉ S) d₀ hi] at h2
            exact h1.trans h2.symm
        exact hmem (hdeq ▸ (Finset.mem_filter.mp hd).1)
      simp only [hneq, ↓reduceIte]
  · push Not at hm'
    rcases hm' with ⟨i, hiS, hmi⟩
    refine Finset.sum_eq_zero fun d _ => ?_
    have hneq : d.filter (· ∉ S) ≠ m' := by
      intro heq
      have h1 := Finsupp.ext_iff.mp heq i
      rw [Finsupp.filter_apply_neg (fun x => x ∉ S) d (not_not.mpr hiS)] at h1
      exact hmi h1.symm
    simp only [hneq, ↓reduceIte]

/-- Simplified coefficient formula for `proj S m p` when `m` is supported on `S`. -/
theorem coeff_proj_of_supported {S : Finset (Fin n)} {m : Fin n →₀ ℕ}
    (hm : ∀ i ∉ S, m i = 0) (m' : Fin n →₀ ℕ) (p : MvPolynomial (Fin n) F) :
    (proj S m p).coeff m' = if ∀ i ∈ S, m' i = 0 then p.coeff (m + m') else 0 := by
  rw [coeff_proj]
  have hfilt : m.filter (· ∈ S) = m := by
    ext i
    by_cases hi : i ∈ S
    · exact Finsupp.filter_apply_pos (fun x => x ∈ S) m hi
    · rw [Finsupp.filter_apply_neg (fun x => x ∈ S) m hi, hm i hi]
  rw [hfilt]

/-- `proj S m p` depends only on variables outside `S`. -/
theorem proj_mem_supported (S : Finset (Fin n)) (m : Fin n →₀ ℕ) (p : MvPolynomial (Fin n) F) :
    proj S m p ∈ MvPolynomial.supported F (Sᶜ : Set (Fin n)) := by
  rw [proj]
  refine Subalgebra.sum_mem _ fun d _ => ?_
  rw [MvPolynomial.monomial_eq]
  refine Subalgebra.mul_mem _ (by rw [← MvPolynomial.algebraMap_eq]; exact algebraMap_mem _ _) ?_
  rw [Finsupp.prod]
  refine Subalgebra.prod_mem _ fun i hi => Subalgebra.pow_mem _ ?_ _
  have hiS : i ∉ S := by
    intro hmem
    have := Finsupp.mem_support_iff.mp hi
    rw [Finsupp.filter_apply_neg (fun x => x ∉ S) d (not_not.mpr hmem)] at this
    exact this rfl
  exact MvPolynomial.X_mem_supported.mpr hiS

/-- `proj S m p` is nonzero iff `p` contains a monomial agreeing with `m` on `S`. -/
theorem proj_ne_zero_iff (S : Finset (Fin n)) (m : Fin n →₀ ℕ) (p : MvPolynomial (Fin n) F) :
    proj S m p ≠ 0 ↔ ∃ d ∈ p.support, ∀ i ∈ S, d i = m i := by
  constructor
  · intro hne
    rw [← MvPolynomial.support_nonempty] at hne
    rcases hne with ⟨m', hm'⟩
    rw [MvPolynomial.mem_support_iff, coeff_proj] at hm'
    split_ifs at hm' with hS
    · refine ⟨m.filter (· ∈ S) + m', MvPolynomial.mem_support_iff.mpr hm', fun i hi => ?_⟩
      simp only [Finsupp.add_apply, Finsupp.filter_apply_pos (fun x => x ∈ S) m hi,
        hS i hi, add_zero]
    · exact absurd rfl hm'
  · rintro ⟨d, hd, hS⟩ h0
    have hcoeff : (proj S m p).coeff (d.filter (· ∉ S)) = 0 := by
      rw [h0]
      exact rfl
    rw [coeff_proj] at hcoeff
    have hzero : ∀ i ∈ S, (d.filter (· ∉ S)) i = 0 := fun i hi =>
      Finsupp.filter_apply_neg (fun x => x ∉ S) d (not_not.mpr hi)
    rw [ite_eq_left hzero] at hcoeff
    have hsum : m.filter (· ∈ S) + d.filter (· ∉ S) = d := by
      ext i
      by_cases hi : i ∈ S
      · simp only [Finsupp.add_apply, Finsupp.filter_apply_pos (fun x => x ∈ S) m hi,
          Finsupp.filter_apply_neg (fun x => x ∉ S) d (not_not.mpr hi), add_zero, hS i hi]
      · simp only [Finsupp.add_apply, Finsupp.filter_apply_neg (fun x => x ∈ S) m hi,
          Finsupp.filter_apply_pos (fun x => x ∉ S) d hi, zero_add]
    rw [hsum] at hcoeff
    exact (MvPolynomial.mem_support_iff.mp hd) hcoeff

/-- A monomial `m*` supported on `K ∪ L` is `(K, L)`-unminored in `p` when every monomial `d`
in `p.support` either agrees with `m*` on `K ∪ L`, has strictly larger `x_i`-degree for some
`i ∈ K`, or has strictly smaller `x_i`-degree for some `i ∈ L` (Definition 12). -/
@[expose] def IsUnminored (K L : Finset (Fin n)) (m : Fin n →₀ ℕ)
    (p : MvPolynomial (Fin n) F) : Prop :=
  (∀ i ∉ K ∪ L, m i = 0) ∧
    ∀ d ∈ p.support,
      (∀ i ∈ K ∪ L, d i = m i) ∨ (∃ i ∈ K, m i < d i) ∨ (∃ i ∈ L, d i < m i)

/-- Equivalent characterization of `IsUnminored` via vanishing of projections (Definition 12). -/
theorem isUnminored_iff_proj_eq_zero {K L : Finset (Fin n)} {m : Fin n →₀ ℕ}
    {p : MvPolynomial (Fin n) F} (hm : ∀ i ∉ K ∪ L, m i = 0) :
    IsUnminored K L m p ↔
      ∀ m' : Fin n →₀ ℕ, (∀ i ∉ K ∪ L, m' i = 0) → m' ≠ m →
        (∀ i ∈ K, m' i ≤ m i) → (∀ i ∈ L, m i ≤ m' i) → proj (K ∪ L) m' p = 0 := by
  constructor
  · rintro ⟨_, hunm⟩ m' hm' hne hK hL
    by_contra hproj
    rcases (proj_ne_zero_iff (K ∪ L) m' p).mp hproj with ⟨d, hd, hdag⟩
    rcases hunm d hd with hsame | ⟨i, hiK, hgt⟩ | ⟨i, hiL, hlt⟩
    · apply hne
      ext i
      by_cases hi : i ∈ K ∪ L
      · rw [← hdag i hi, hsame i hi]
      · rw [hm' i hi, hm i hi]
    · have := hdag i (Finset.mem_union_left L hiK)
      exact not_lt_of_ge (hK i hiK) (this ▸ hgt)
    · have := hdag i (Finset.mem_union_right K hiL)
      exact not_lt_of_ge (hL i hiL) (this ▸ hlt)
  · intro h
    refine ⟨hm, fun d hd => ?_⟩
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨⟨i₀, hi₀, hdi₀⟩, hK, hL⟩
    let m' : Fin n →₀ ℕ := d.filter (· ∈ K ∪ L)
    have hm' : ∀ i ∉ K ∪ L, m' i = 0 := fun i hi =>
      Finsupp.filter_apply_neg (fun x => x ∈ K ∪ L) d hi
    have hne : m' ≠ m := by
      intro heq
      have h1 := Finsupp.ext_iff.mp heq i₀
      rw [Finsupp.filter_apply_pos (fun x => x ∈ K ∪ L) d hi₀] at h1
      exact hdi₀ h1
    have hK' : ∀ i ∈ K, m' i ≤ m i := fun i hi => by
      rw [show m' i = d i from
        Finsupp.filter_apply_pos (fun x => x ∈ K ∪ L) d (Finset.mem_union_left L hi)]
      exact hK i hi
    have hL' : ∀ i ∈ L, m i ≤ m' i := fun i hi => by
      rw [show m' i = d i from
        Finsupp.filter_apply_pos (fun x => x ∈ K ∪ L) d (Finset.mem_union_right K hi)]
      exact hL i hi
    have hproj0 := h m' hm' hne hK' hL'
    have hproj_ne : proj (K ∪ L) m' p ≠ 0 :=
      (proj_ne_zero_iff (K ∪ L) m' p).mpr ⟨d, hd, fun i hi =>
        (Finsupp.filter_apply_pos (fun x => x ∈ K ∪ L) d hi).symm⟩
    exact hproj_ne hproj0

end CoredAndProjection

end Papers.lipics_itcs_2022_119
