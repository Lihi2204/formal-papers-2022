module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Alexandros Hollender, Siddhartha
   Jain, Gilbert Maystre, William Pires, Robert Robere, Ran Tao, "Separations in Proof
   Complexity and TFNP", arXiv:2205.02168, https://arxiv.org/abs/2205.02168, DOI:
   https://doi.org/10.1145/3663758. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Pebbling.Pyramid
public import CslibFrontier.Computability.Pebbling.Reversible
public import CslibFrontier.Logics.Propositional.Algebraic.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Combination
public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Proof
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.LinearAlgebra.Span.Defs
public import Papers.arxiv_2205_02168.Defs

import Mathlib.Order.Zorn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Nullstellensatz Designs, Meet Claim, and Lower Bounds for `SoD` and `SoL`

This module formalizes:
- Nullstellensatz `d`-designs over any commutative ring `R`, soundness and field completeness
  (`not_refutableInDegree_iff_nonempty_nsDesign`), and Claim 2 (`clm:meet`: tensor product of
  `d`-designs for disjoint-variable CNF contradictions `F ∧ G`).
- Explicit reversible-pebbling `d`-design for the pyramid pebbling contradiction `Peb(Π_h)` over
  any nontrivial commutative ring `R`, yielding an `Ω(h)` `F-NS` degree lower bound for `SoD_{h+1}`.
- Universal `ℤ`-valued fresh-hole inclusion-exclusion `d`-design for the functional injective
  pigeonhole principle `fPHP_m^n` (`m ≥ d(d+1)/2`), yielding an `Ω(√n)` `F-NS` degree lower bound
  for `SoL_n` over every field `F`.
-/

namespace Papers.arxiv_2205_02168

open Cslib Cslib.Logic.PL Cslib.Pebbling

public section

/-! ## Nullstellensatz `d`-designs and Claim 2 (`clm:meet`) -/

/-- A Nullstellensatz `d`-design over `R` for a list of polynomial axioms `F`: an `R`-linear
functional `lin : MvPolynomial V R →ₗ[R] R` with `lin 1 = 1` that vanishes on every multiple
`q * f` (`f ∈ F`) with `q.totalDegree + f.totalDegree < d`. -/
public structure NSDesign {V R : Type*} [CommRing R]
    (F : List (MvPolynomial V R)) (d : ℕ) where
  /-- Underlying `R`-linear functional on polynomials. -/
  lin : MvPolynomial V R →ₗ[R] R
  /-- Normalization on the constant polynomial `1`. -/
  map_one : lin 1 = 1
  /-- Annihilation of all low-degree axiom multiples. -/
  map_mul_axiom : ∀ f ∈ F, ∀ q : MvPolynomial V R,
    q.totalDegree + f.totalDegree < d → lin (q * f) = 0

/-- Soundness of a `d`-design: existence of a `d`-design rules out any NS refutation of degree
strictly below `d`. -/
public theorem not_refutableInDegree_of_nsDesign {V R : Type*} [CommRing R] [Nontrivial R]
    {F : List (MvPolynomial V R)} {d d' : ℕ}
    (φ : NSDesign F d) (hd : d' < d) :
    ¬ NS.RefutableInDegree F d' := by
  rintro ⟨P, hP, hdeg⟩
  have h1 : φ.lin 1 = 1 := φ.map_one
  have hproof : (∑ i : Fin F.length, F.get i * P i) = 1 := hP
  rw [← hproof, map_sum] at h1
  have hzero : (∑ i : Fin F.length, φ.lin (F.get i * P i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hPi : P i = 0
    · simp [hPi]
    · have hle := NS.degree_le_iff.mp hdeg i hPi
      have hlt : (P i).totalDegree + (F.get i).totalDegree < d := by omega
      rw [mul_comm]
      exact φ.map_mul_axiom (F.get i) (List.get_mem F i) (P i) hlt
  rw [hzero] at h1
  exact zero_ne_one h1

/-- Completeness of `d`-designs over a field `K`: if `F` has no degree-`d` NS refutation, then
`F` admits a `(d + 1)`-design. -/
public theorem exists_nsDesign_of_not_refutableInDegree {V K : Type*} [Field K]
    {F : List (MvPolynomial V K)} {d : ℕ}
    (h : ¬ NS.RefutableInDegree F d) :
    Nonempty (NSDesign F (d + 1)) := by
  classical
  let S : Set (MvPolynomial V K) :=
    { p | ∃ f ∈ F, ∃ q : MvPolynomial V K, q.totalDegree + f.totalDegree ≤ d ∧ p = q * f }
  let W : Submodule K (MvPolynomial V K) := Submodule.span K S
  have h1_not_mem : (1 : MvPolynomial V K) ∉ W := by
    intro h1W
    rw [Submodule.mem_span_set] at h1W
    rcases h1W with ⟨c, hc, hsum⟩
    have hmem : ∀ p ∈ c.support,
        ∃ f ∈ F, ∃ q : MvPolynomial V K, q.totalDegree + f.totalDegree ≤ d ∧ p = q * f :=
      fun p hp => hc hp
    choose f hf q hdeg hp using fun p : c.support => hmem p.1 p.2
    have hsum' :
        (∑ p ∈ c.support.attach, f p * (c p.1 • q p)) = (1 : MvPolynomial V K) := by
      rw [← hsum]
      simp only [Finsupp.sum]
      rw [← Finset.sum_attach (s := c.support)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hp p, mul_comm (f p), smul_mul_assoc]
    have hns := NS.exists_isProof_of_sum (V := V) (R := K) (F := F)
      c.support.attach f (fun p => c p.1 • q p)
      (fun p _ => hf p)
      (d := d)
      (fun p _ _ => by
        have hq : (c p.1 • q p).totalDegree ≤ (q p).totalDegree :=
          MvPolynomial.totalDegree_smul_le (c p.1) (q p)
        have hdp := hdeg p
        omega)
    rcases hns with ⟨P, hP, hPdeg⟩
    rw [hsum'] at hP
    exact h ⟨P, hP, hPdeg⟩
  -- Extend `W` via Zorn's lemma to a maximal submodule `M₀` not containing `1`.
  let fam : Set (Submodule K (MvPolynomial V K)) := { N | W ≤ N ∧ (1 : MvPolynomial V K) ∉ N }
  obtain ⟨M₀, _, hM₀max⟩ :=
    zorn_le_nonempty₀ fam (fun c hc hchain N₀ hN₀ => by
      refine ⟨sSup c, ⟨?_, ?_⟩, fun N hN => le_sSup hN⟩
      · exact le_trans (hc hN₀).1 (le_sSup hN₀)
      · intro h1mem
        have hdir : DirectedOn (· ≤ ·) c := hchain.directedOn
        rcases (Submodule.mem_sSup_of_directed ⟨N₀, hN₀⟩ hdir).mp h1mem with ⟨N, hNc, h1N⟩
        exact (hc hNc).2 h1N) W ⟨le_rfl, h1_not_mem⟩
  have hWM₀ : W ≤ M₀ := hM₀max.prop.1
  have h1M₀ : (1 : MvPolynomial V K) ∉ M₀ := hM₀max.prop.2
  have hmax : ∀ N ∈ fam, M₀ ≤ N → N = M₀ := fun N hN hle =>
    le_antisymm (hM₀max.le_of_ge hN hle) hle
  have hexists : ∀ p : MvPolynomial V K, ∃ r : K, p - r • (1 : MvPolynomial V K) ∈ M₀ := by
    intro p
    by_cases hp : p ∈ M₀
    · exact ⟨0, by simpa using hp⟩
    · let N : Submodule K (MvPolynomial V K) := M₀ ⊔ Submodule.span K {p}
      have h1N : (1 : MvPolynomial V K) ∈ N := by
        by_contra h1not
        have hNeq : N = M₀ := hmax N ⟨le_trans hWM₀ le_sup_left, h1not⟩ le_sup_left
        have hpN : p ∈ N := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton p))
        rw [hNeq] at hpN
        exact hp hpN
      rcases Submodule.mem_sup.mp h1N with ⟨m, hm, s, hs, hms⟩
      rcases Submodule.mem_span_singleton.mp hs with ⟨c, rfl⟩
      have hc0 : c ≠ 0 := by
        intro hc
        subst hc
        simp only [zero_smul, add_zero] at hms
        rw [← hms] at h1M₀
        exact h1M₀ hm
      refine ⟨c⁻¹, ?_⟩
      have heq : p - c⁻¹ • (1 : MvPolynomial V K) = (-c⁻¹) • m := by
        have h1 : c • p = (1 : MvPolynomial V K) - m := eq_sub_of_add_eq' hms
        calc p - c⁻¹ • (1 : MvPolynomial V K)
            = c⁻¹ • (c • p) - c⁻¹ • (1 : MvPolynomial V K) := by rw [inv_smul_smul₀ hc0]
          _ = c⁻¹ • ((1 : MvPolynomial V K) - m) - c⁻¹ • (1 : MvPolynomial V K) := by rw [h1]
          _ = (-c⁻¹) • m := by
              rw [smul_sub, neg_smul]
              abel
      rw [heq]
      exact M₀.smul_mem (-c⁻¹) hm
  have huniq : ∀ {p : MvPolynomial V K} {r₁ r₂ : K},
      p - r₁ • (1 : MvPolynomial V K) ∈ M₀ → p - r₂ • (1 : MvPolynomial V K) ∈ M₀ → r₁ = r₂ := by
    intro p r₁ r₂ h1 h2
    by_contra hne
    have hdiff : (r₂ - r₁) • (1 : MvPolynomial V K) ∈ M₀ := by
      have heq : (r₂ - r₁) • (1 : MvPolynomial V K) =
          (p - r₁ • (1 : MvPolynomial V K)) - (p - r₂ • (1 : MvPolynomial V K)) := by
        rw [sub_smul]; abel
      rw [heq]
      exact M₀.sub_mem h1 h2
    have hsub0 : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have h1in : (1 : MvPolynomial V K) ∈ M₀ := by
      have := M₀.smul_mem (r₂ - r₁)⁻¹ hdiff
      rwa [inv_smul_smul₀ hsub0] at this
    exact h1M₀ h1in
  let lin : MvPolynomial V K →ₗ[K] K :=
    { toFun := fun p => Classical.choose (hexists p)
      map_add' := fun p q => by
        have hp := Classical.choose_spec (hexists p)
        have hq := Classical.choose_spec (hexists q)
        have hpq := Classical.choose_spec (hexists (p + q))
        have hsum : (p + q) - (Classical.choose (hexists p) + Classical.choose (hexists q)) •
            (1 : MvPolynomial V K) ∈ M₀ := by
          have heq : (p + q) - (Classical.choose (hexists p) + Classical.choose (hexists q)) •
              (1 : MvPolynomial V K) =
              (p - Classical.choose (hexists p) • (1 : MvPolynomial V K)) +
              (q - Classical.choose (hexists q) • (1 : MvPolynomial V K)) := by
            rw [add_smul]; abel
          rw [heq]
          exact M₀.add_mem hp hq
        exact huniq hpq hsum
      map_smul' := fun a p => by
        simp only [RingHom.id_apply, smul_eq_mul]
        have hp := Classical.choose_spec (hexists p)
        have hap := Classical.choose_spec (hexists (a • p))
        have hsm : a • p - (a * Classical.choose (hexists p)) • (1 : MvPolynomial V K) ∈ M₀ := by
          have heq : a • p - (a * Classical.choose (hexists p)) • (1 : MvPolynomial V K) =
              a • (p - Classical.choose (hexists p) • (1 : MvPolynomial V K)) := by
            rw [smul_sub, mul_smul]
          rw [heq]
          exact M₀.smul_mem a hp
        exact huniq hap hsm }
  refine ⟨⟨lin, ?_, ?_⟩⟩
  · have h1spec := Classical.choose_spec (hexists (1 : MvPolynomial V K))
    have h1mem : (1 : MvPolynomial V K) - (1 : K) • (1 : MvPolynomial V K) ∈ M₀ := by
      simp [M₀.zero_mem]
    exact huniq h1spec h1mem
  · intro f hf q hlt
    have hmem : q * f ∈ M₀ := hWM₀ (Submodule.subset_span ⟨f, hf, q, by omega, rfl⟩)
    have hspec := Classical.choose_spec (hexists (q * f))
    have h0mem : q * f - (0 : K) • (1 : MvPolynomial V K) ∈ M₀ := by simpa using hmem
    exact huniq hspec h0mem

/-- Construct an `R`-linear functional on `MvPolynomial V R` from its values on monomials. -/
public noncomputable def mvPolyLinearMap {V R : Type*} [CommRing R]
    (basisVal : (V →₀ ℕ) → R) : MvPolynomial V R →ₗ[R] R where
  toFun p := ∑ m ∈ p.support, p.coeff m * basisVal m
  map_add' p q := by
    classical
    have hsub1 : (p + q).support ⊆ p.support ∪ q.support := MvPolynomial.support_add
    have hsub2 : p.support ⊆ p.support ∪ q.support := Finset.subset_union_left
    have hsub3 : q.support ⊆ p.support ∪ q.support := Finset.subset_union_right
    have hz : ∀ (r : MvPolynomial V R) (m : V →₀ ℕ), m ∉ r.support → r.coeff m * basisVal m = 0 :=
      fun r m hm => by rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]
    rw [Finset.sum_subset hsub1 (fun m _ hm => hz (p + q) m hm),
      Finset.sum_subset hsub2 (fun m _ hm => hz p m hm),
      Finset.sum_subset hsub3 (fun m _ hm => hz q m hm),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul]
  map_smul' r p := by
    classical
    simp only [RingHom.id_apply, smul_eq_mul]
    have hsub : (r • p).support ⊆ p.support := MvPolynomial.support_smul
    rw [Finset.sum_subset hsub (fun m _ hm => by
        rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]

public theorem mvPolyLinearMap_monomial {V R : Type*} [CommRing R]
    (basisVal : (V →₀ ℕ) → R) (m : V →₀ ℕ) (c : R) :
    mvPolyLinearMap basisVal (MvPolynomial.monomial m c) = c * basisVal m := by
  classical
  change (∑ k ∈ (MvPolynomial.monomial m c).support,
    (MvPolynomial.monomial m c).coeff k * basisVal k) = c * basisVal m
  by_cases hc : c = 0
  · subst hc; simp
  · rw [MvPolynomial.support_monomial, ite_eq_right_iff.mpr (fun h => (hc h).elim),
      Finset.sum_singleton, MvPolynomial.coeff_monomial,
      ite_eq_left_iff.mpr (fun h => (h rfl).elim)]

/-- Characterization of NS refutation degree via `d`-designs over any field `K`. -/
public theorem not_refutableInDegree_iff_nonempty_nsDesign {V K : Type*} [Field K]
    {F : List (MvPolynomial V K)} {d : ℕ} :
    ¬ NS.RefutableInDegree F d ↔ Nonempty (NSDesign F (d + 1)) :=
  ⟨exists_nsDesign_of_not_refutableInDegree,
    fun ⟨φ⟩ => not_refutableInDegree_of_nsDesign φ (Nat.lt_succ_self d)⟩

private noncomputable def splitLeft {V W : Type*} (m : (V ⊕ W) →₀ ℕ) : V →₀ ℕ :=
  m.comapDomain Sum.inl Sum.inl_injective.injOn

private noncomputable def splitRight {V W : Type*} (m : (V ⊕ W) →₀ ℕ) : W →₀ ℕ :=
  m.comapDomain Sum.inr Sum.inr_injective.injOn

private theorem splitLeft_add {V W : Type*} (m₁ m₂ : (V ⊕ W) →₀ ℕ) :
    splitLeft (m₁ + m₂) = splitLeft m₁ + splitLeft m₂ := by
  ext v; simp [splitLeft]

private theorem splitRight_add {V W : Type*} (m₁ m₂ : (V ⊕ W) →₀ ℕ) :
    splitRight (m₁ + m₂) = splitRight m₁ + splitRight m₂ := by
  ext w; simp [splitRight]

private theorem splitLeft_mapDomain_inl {V W : Type*} (m : V →₀ ℕ) :
    splitLeft (m.mapDomain Sum.inl : (V ⊕ W) →₀ ℕ) = m := by
  ext v
  simp [splitLeft, Finsupp.comapDomain_apply,
    Finsupp.mapDomain_apply_of_injective Sum.inl_injective]

private theorem splitRight_mapDomain_inl {V W : Type*} (m : V →₀ ℕ) :
    splitRight (m.mapDomain Sum.inl : (V ⊕ W) →₀ ℕ) = 0 := by
  ext w
  simp only [splitRight, Finsupp.comapDomain_apply, Finsupp.coe_zero, Pi.zero_apply]
  rw [Finsupp.mapDomain_of_notMem_range]
  rintro ⟨v, h⟩
  cases h

private theorem splitLeft_mapDomain_inr {V W : Type*} (m : W →₀ ℕ) :
    splitLeft (m.mapDomain Sum.inr : (V ⊕ W) →₀ ℕ) = 0 := by
  ext v
  simp only [splitLeft, Finsupp.comapDomain_apply, Finsupp.coe_zero, Pi.zero_apply]
  rw [Finsupp.mapDomain_of_notMem_range]
  rintro ⟨w, h⟩
  cases h

private theorem splitRight_mapDomain_inr {V W : Type*} (m : W →₀ ℕ) :
    splitRight (m.mapDomain Sum.inr : (V ⊕ W) →₀ ℕ) = m := by
  ext w
  simp [splitRight, Finsupp.comapDomain_apply,
    Finsupp.mapDomain_apply_of_injective Sum.inr_injective]

private theorem sum_splitLeft_le {V W : Type*} (m : (V ⊕ W) →₀ ℕ) :
    (splitLeft m).sum (fun _ k => k) ≤ m.sum (fun _ k => k) := by
  classical
  simp only [Finsupp.sum]
  have h1 : ∑ v ∈ (splitLeft m).support, splitLeft m v =
      ∑ x ∈ (splitLeft m).support.image Sum.inl, m x := by
    rw [Finset.sum_image (fun a _ b _ h => Sum.inl_injective h)]
    refine Finset.sum_congr rfl fun v _ => rfl
  rw [h1]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
  exact (Finsupp.mem_support_iff (a := Sum.inl v)).mpr ((Finsupp.mem_support_iff (a := v)).mp hv)

private theorem sum_splitRight_le {V W : Type*} (m : (V ⊕ W) →₀ ℕ) :
    (splitRight m).sum (fun _ k => k) ≤ m.sum (fun _ k => k) := by
  classical
  simp only [Finsupp.sum]
  have h1 : ∑ w ∈ (splitRight m).support, splitRight m w =
      ∑ x ∈ (splitRight m).support.image Sum.inr, m x := by
    rw [Finset.sum_image (fun a _ b _ h => Sum.inr_injective h)]
    refine Finset.sum_congr rfl fun w _ => rfl
  rw [h1]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
  exact (Finsupp.mem_support_iff (a := Sum.inr w)).mpr ((Finsupp.mem_support_iff (a := w)).mp hw)

/-- Tensor product of two `d`-designs on disjoint variable sets `V` and `W` (`clm:meet`). -/
public noncomputable def NSDesign.tensor {V W R : Type*} [CommRing R]
    {F : List (MvPolynomial V R)} {G : List (MvPolynomial W R)} {d : ℕ}
    (φ : NSDesign F d) (ψ : NSDesign G d) :
    NSDesign (F.map (MvPolynomial.rename Sum.inl) ++ G.map (MvPolynomial.rename Sum.inr)) d := by
  classical
  let basisVal : ((V ⊕ W) →₀ ℕ) → R := fun m =>
    φ.lin (MvPolynomial.monomial (splitLeft m) 1) *
    ψ.lin (MvPolynomial.monomial (splitRight m) 1)
  let Φ : MvPolynomial (V ⊕ W) R →ₗ[R] R := mvPolyLinearMap basisVal
  have hΦ_mon : ∀ (m : (V ⊕ W) →₀ ℕ) (c : R), Φ (MvPolynomial.monomial m c) = c * basisVal m :=
    mvPolyLinearMap_monomial basisVal
  have hΦ_mul_inl : ∀ (m : (V ⊕ W) →₀ ℕ) (a : MvPolynomial V R),
      Φ (MvPolynomial.monomial m 1 * MvPolynomial.rename Sum.inl a) =
        φ.lin (MvPolynomial.monomial (splitLeft m) 1 * a) *
        ψ.lin (MvPolynomial.monomial (splitRight m) 1) := by
    intro m a
    induction a using MvPolynomial.induction_on' with
    | monomial n c =>
      rw [MvPolynomial.rename_monomial, MvPolynomial.monomial_mul_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul, hΦ_mon]
      dsimp only [basisVal]
      rw [splitLeft_add, splitRight_add, splitLeft_mapDomain_inl,
        splitRight_mapDomain_inl, add_zero]
      have hsc : MvPolynomial.monomial (splitLeft m + n) c =
          c • MvPolynomial.monomial (splitLeft m + n) 1 := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hsc, map_smul, smul_eq_mul]
      ring
    | add p q ihp ihq =>
      rw [map_add, mul_add, mul_add, map_add, map_add, add_mul, ihp, ihq]
  have hΦ_mul_inr : ∀ (m : (V ⊕ W) →₀ ℕ) (b : MvPolynomial W R),
      Φ (MvPolynomial.monomial m 1 * MvPolynomial.rename Sum.inr b) =
        φ.lin (MvPolynomial.monomial (splitLeft m) 1) *
        ψ.lin (MvPolynomial.monomial (splitRight m) 1 * b) := by
    intro m b
    induction b using MvPolynomial.induction_on' with
    | monomial n c =>
      rw [MvPolynomial.rename_monomial, MvPolynomial.monomial_mul_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul, hΦ_mon]
      dsimp only [basisVal]
      rw [splitLeft_add, splitRight_add, splitLeft_mapDomain_inr,
        splitRight_mapDomain_inr, add_zero]
      have hsc : MvPolynomial.monomial (splitRight m + n) c =
          c • MvPolynomial.monomial (splitRight m + n) 1 := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hsc, map_smul, smul_eq_mul]
      ring
    | add p q ihp ihq =>
      rw [map_add, mul_add, mul_add, map_add, map_add, mul_add, ihp, ihq]
  refine ⟨Φ, ?_, ?_⟩
  · have h1 : (1 : MvPolynomial (V ⊕ W) R) = MvPolynomial.monomial 0 1 := rfl
    rw [h1, hΦ_mon]
    have h0L : splitLeft (0 : (V ⊕ W) →₀ ℕ) = 0 := by ext v; simp [splitLeft]
    have h0R : splitRight (0 : (V ⊕ W) →₀ ℕ) = 0 := by ext w; simp [splitRight]
    dsimp only [basisVal]
    rw [h0L, h0R, one_mul]
    change φ.lin 1 * ψ.lin 1 = 1
    rw [φ.map_one, ψ.map_one, mul_one]
  · intro f hf q hdeg
    rw [MvPolynomial.as_sum q, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hmsum : m.sum (fun _ k => k) ≤ q.totalDegree := MvPolynomial.le_totalDegree hm
    have hsc : MvPolynomial.monomial m (q.coeff m) * f =
        q.coeff m • (MvPolynomial.monomial m 1 * f) := by
      rw [← smul_mul_assoc, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsc, map_smul]
    suffices h0 : Φ (MvPolynomial.monomial m 1 * f) = 0 by simp [h0]
    rw [List.mem_append] at hf
    rcases hf with hf | hf
    · rw [List.mem_map] at hf
      rcases hf with ⟨a, haF, rfl⟩
      rw [hΦ_mul_inl]
      have hdegA : a.totalDegree = (MvPolynomial.rename (Sum.inl : V → V ⊕ W) a).totalDegree := by
        have hle1 := MvPolynomial.totalDegree_rename_le (R := R) (Sum.inl : V → V ⊕ W) a
        have hle2 : a.totalDegree ≤ (MvPolynomial.rename (Sum.inl : V → V ⊕ W) a).totalDegree := by
          by_cases hV : Nonempty V
          · have hle' := MvPolynomial.totalDegree_rename_le
              (Sum.elim (id : V → V) (fun _ : W => Classical.choice hV))
              (MvPolynomial.rename (Sum.inl : V → V ⊕ W) a)
            rw [MvPolynomial.rename_rename] at hle'
            have hcomp : Sum.elim (id : V → V) (fun _ : W => Classical.choice hV) ∘ Sum.inl = id :=
              rfl
            rw [hcomp, MvPolynomial.rename_id] at hle'
            exact hle'
          · have ha0 : a.totalDegree = 0 := by
              rw [MvPolynomial.totalDegree]
              refine Finset.sup_eq_zero.mpr fun s _ => ?_
              rw [Finsupp.sum]
              refine Finset.sum_eq_zero fun v _ => (hV ⟨v⟩).elim
            omega
        omega
      have hmonDeg : (MvPolynomial.monomial (splitLeft m) (1 : R)).totalDegree ≤
          (splitLeft m).sum (fun _ k => k) := MvPolynomial.totalDegree_monomial_le (splitLeft m) 1
      have hlt :
          (MvPolynomial.monomial (splitLeft m) (1 : R)).totalDegree + a.totalDegree < d := by
        have := sum_splitLeft_le m
        omega
      rw [φ.map_mul_axiom a haF _ hlt, zero_mul]
    · rw [List.mem_map] at hf
      rcases hf with ⟨b, hbG, rfl⟩
      rw [hΦ_mul_inr]
      have hdegB : b.totalDegree = (MvPolynomial.rename (Sum.inr : W → V ⊕ W) b).totalDegree := by
        have hle1 := MvPolynomial.totalDegree_rename_le (R := R) (Sum.inr : W → V ⊕ W) b
        have hle2 : b.totalDegree ≤ (MvPolynomial.rename (Sum.inr : W → V ⊕ W) b).totalDegree := by
          by_cases hW : Nonempty W
          · have hle' := MvPolynomial.totalDegree_rename_le
              (Sum.elim (fun _ : V => Classical.choice hW) (id : W → W))
              (MvPolynomial.rename (Sum.inr : W → V ⊕ W) b)
            rw [MvPolynomial.rename_rename] at hle'
            have hcomp : Sum.elim (fun _ : V => Classical.choice hW) (id : W → W) ∘ Sum.inr = id :=
              rfl
            rw [hcomp, MvPolynomial.rename_id] at hle'
            exact hle'
          · have hb0 : b.totalDegree = 0 := by
              rw [MvPolynomial.totalDegree]
              refine Finset.sup_eq_zero.mpr fun s _ => ?_
              rw [Finsupp.sum]
              refine Finset.sum_eq_zero fun w _ => (hW ⟨w⟩).elim
            omega
        omega
      have hmonDeg : (MvPolynomial.monomial (splitRight m) (1 : R)).totalDegree ≤
          (splitRight m).sum (fun _ k => k) := MvPolynomial.totalDegree_monomial_le (splitRight m) 1
      have hlt :
          (MvPolynomial.monomial (splitRight m) (1 : R)).totalDegree + b.totalDegree < d := by
        have := sum_splitRight_le m
        omega
      rw [ψ.map_mul_axiom b hbG _ hlt, mul_zero]

private theorem toBoolPoly_relabel {V W R : Type*} [CommRing R] (f : V → W) (c : Clause V) :
    (c.relabel f).toBoolPoly R = MvPolynomial.rename f (c.toBoolPoly R) := by
  induction c with
  | nil => simp [Clause.relabel, Clause.toBoolPoly_nil]
  | cons l cs ih =>
    simp only [Clause.relabel, List.map_cons, Clause.toBoolPoly_cons, map_mul, map_sub, map_one]
    rw [← Clause.relabel, ih]
    congr 2
    cases l with
    | mk v b =>
      cases b <;> simp [Literal.truthPoly, MvPolynomial.rename_X]

private theorem toBoolPolys_relabel {V W R : Type*} [CommRing R] (f : V → W) (φ : CNF V) :
    (φ.relabel f).toBoolPolys R = (φ.toBoolPolys R).map (MvPolynomial.rename f) := by
  simp [CNF.relabel, CNF.toBoolPolys, List.map_map, Function.comp_def, toBoolPoly_relabel]

/-- Claim 2 (`clm:meet`, `main.tex:821-823`): if `F` and `G` over disjoint variable sets `V` and
`W` each require `K`-NS degree `> d`, then `F ∧ G` requires `K`-NS degree `> d`. -/
public theorem claim_meet {V W K : Type*} [Field K] [Fintype V] [Fintype W]
    {F : CNF V} {G : CNF W} {d : ℕ}
    (hF : ¬ NS.RefutableInDegree (F.toBoolPolys K ++ Algebraic.boolAxioms V K) d)
    (hG : ¬ NS.RefutableInDegree (G.toBoolPolys K ++ Algebraic.boolAxioms W K) d) :
    ¬ NS.RefutableInDegree
        ((F.relabel Sum.inl ++ G.relabel Sum.inr).toBoolPolys K ++
          Algebraic.boolAxioms (V ⊕ W) K) d := by
  obtain ⟨φ⟩ := exists_nsDesign_of_not_refutableInDegree hF
  obtain ⟨ψ⟩ := exists_nsDesign_of_not_refutableInDegree hG
  have hT := φ.tensor ψ
  have hsub :
      ((F.relabel Sum.inl ++ G.relabel Sum.inr).toBoolPolys K ++
        Algebraic.boolAxioms (V ⊕ W) K) ⊆
      ((F.toBoolPolys K ++ Algebraic.boolAxioms V K).map (MvPolynomial.rename Sum.inl) ++
        (G.toBoolPolys K ++ Algebraic.boolAxioms W K).map (MvPolynomial.rename Sum.inr)) := by
    intro p hp
    simp only [List.mem_append, CNF.toBoolPolys, List.map_append] at hp ⊢
    rcases hp with (hp | hp) | hp
    · rw [← CNF.toBoolPolys, toBoolPolys_relabel] at hp
      exact Or.inl (Or.inl hp)
    · rw [← CNF.toBoolPolys, toBoolPolys_relabel] at hp
      exact Or.inr (Or.inl hp)
    · rw [Algebraic.mem_boolAxioms] at hp
      rcases hp with ⟨x, rfl⟩
      cases x with
      | inl v =>
        refine Or.inl (Or.inr (List.mem_map.mpr ⟨Algebraic.boolAxiom v,
          Algebraic.boolAxiom_mem_boolAxioms v, ?_⟩))
        simp [Algebraic.boolAxiom, MvPolynomial.rename_X]
      | inr w =>
        refine Or.inr (Or.inr (List.mem_map.mpr ⟨Algebraic.boolAxiom w,
          Algebraic.boolAxiom_mem_boolAxioms w, ?_⟩))
        simp [Algebraic.boolAxiom, MvPolynomial.rename_X]
  intro href
  exact not_refutableInDegree_of_nsDesign hT (Nat.lt_succ_self d) (href.mono hsub le_rfl)

/-! ## Reversible pebbling `d`-design for the pyramid graph `Π_h` -/

/-- The pyramid pebbling contradiction `Peb(Π_h)` as a 3-CNF over `PyramidVertex h`. -/
@[expose] public noncomputable def pyramidPebblingCNF (h : ℕ) : CNF (PyramidVertex h) :=
  let _ : Fintype (PyramidVertex h) :=
    Fintype.ofEquiv { p : Fin (h + 1) × Fin (h + 1) // p.1.val + p.2.val ≤ h }
      { toFun := fun x => ⟨x.1.1.val, x.1.2.val, x.2⟩
        invFun := fun v => ⟨(⟨v.level, by have := v.le; omega⟩,
          ⟨v.pos, by have := v.le; omega⟩), v.le⟩
        left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
  let verts := (Finset.univ : Finset (PyramidVertex h)).toList
  let srcClauses : CNF (PyramidVertex h) :=
    verts.filterMap fun v => if v.level = 0 then some [(v, true)] else none
  let intClauses : CNF (PyramidVertex h) :=
    verts.filterMap fun v =>
      if hv : 0 < v.level then
        let u₁ : PyramidVertex h := ⟨v.level - 1, v.pos, by have := v.le; omega⟩
        let u₂ : PyramidVertex h := ⟨v.level - 1, v.pos + 1, by have := v.le; omega⟩
        some [(u₁, false), (u₂, false), (v, true)]
      else none
  [(PyramidVertex.top h, false)] :: (srcClauses ++ intClauses)

public theorem mem_pyramidPebblingCNF_top (h : ℕ) :
    [(PyramidVertex.top h, false)] ∈ pyramidPebblingCNF h := by
  simp [pyramidPebblingCNF]

public theorem mem_pyramidPebblingCNF_src {h : ℕ} (v : PyramidVertex h) (hv : v.level = 0) :
    [(v, true)] ∈ pyramidPebblingCNF h := by
  unfold pyramidPebblingCNF
  simp only [List.mem_cons, List.mem_append, List.mem_filterMap]
  exact Or.inr (Or.inl ⟨v, by simp, by simp [hv]⟩)

public theorem mem_pyramidPebblingCNF_int {h : ℕ} (v : PyramidVertex h) (hv : 0 < v.level) :
    [(⟨v.level - 1, v.pos, by have := v.le; omega⟩, false),
      (⟨v.level - 1, v.pos + 1, by have := v.le; omega⟩, false), (v, true)] ∈
      pyramidPebblingCNF h := by
  unfold pyramidPebblingCNF
  simp only [List.mem_cons, List.mem_append, List.mem_filterMap]
  exact Or.inr (Or.inr ⟨v, by simp, by simp [hv]⟩)

/-- `Fintype` instance on `PyramidVertex h`. -/
@[instance_reducible] public def fintypePyramidVertex (h : ℕ) : Fintype (PyramidVertex h) :=
  Fintype.ofEquiv { p : Fin (h + 1) × Fin (h + 1) // p.1.val + p.2.val ≤ h }
    { toFun := fun x => ⟨x.1.1.val, x.1.2.val, x.2⟩
      invFun := fun v => ⟨(⟨v.level, by have := v.le; omega⟩,
        ⟨v.pos, by have := v.le; omega⟩), v.le⟩
      left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

/-- Reversible-pebbling `d`-design for `pyramidPebblingCNF h` over any commutative ring `R`,
for all `d ≤ h + 1` (`h ≥ 1`). -/
public noncomputable def pyramidPebblingDesign (R : Type*) [CommRing R]
    (h d : ℕ) (hh : h ≠ 0) (hd : d ≤ h + 1) :
    let _ := fintypePyramidVertex h
    NSDesign ((pyramidPebblingCNF h).toBoolPolys R ++
      Algebraic.boolAxioms (PyramidVertex h) R) (d + 1) := by
  classical
  let _ := fintypePyramidVertex h
  let reach : Finset (PyramidVertex h) → Prop := fun C =>
    ∃ ms, (reversiblePebbleGame (pyramid h) d).MTr ∅ ms C
  let lin : MvPolynomial (PyramidVertex h) R →ₗ[R] R :=
    mvPolyLinearMap fun m => if reach m.support then (1 : R) else 0
  have hlin_mon : ∀ (m : PyramidVertex h →₀ ℕ) (c : R),
      lin (MvPolynomial.monomial m c) = if reach m.support then c else 0 := by
    intro m c
    rw [mvPolyLinearMap_monomial]
    split_ifs <;> simp
  have hreach_step : ∀ {C : Finset (PyramidVertex h)} {v : PyramidVertex h},
      (insert v C).card ≤ d → (∀ u, (pyramid h).Adj u v → u ∈ C) →
      (reach C ↔ reach (insert v C)) := by
    intro C v hcard hadj
    by_cases hv : v ∈ C
    · rw [Finset.insert_eq_of_mem hv]
    · constructor
      · rintro ⟨ms, hms⟩
        have hstep : (reversiblePebbleGame (pyramid h) d).Tr C (.place v) (insert v C) := by
          rw [reversiblePebbleGame_tr]
          exact ⟨RevStep.place hv hadj, hcard⟩
        exact ⟨ms ++ [.place v], LTS.MTr.stepR _ hms hstep⟩
      · rintro ⟨ms, hms⟩
        have hstep : (reversiblePebbleGame (pyramid h) d).Tr (insert v C) (.remove v) C := by
          rw [reversiblePebbleGame_tr]
          refine ⟨?_, le_trans (Finset.card_le_card (Finset.subset_insert v C)) hcard⟩
          have hEq : (insert v C).erase v = C := Finset.erase_insert hv
          have hmem : v ∈ insert v C := Finset.mem_insert_self v C
          have hadj' : ∀ u, (pyramid h).Adj u v → u ∈ insert v C := fun u hu =>
            Finset.mem_insert_of_mem (hadj u hu)
          simpa [hEq] using RevStep.remove (G := pyramid h) hmem hadj'
        exact ⟨ms ++ [.remove v], LTS.MTr.stepR _ hms hstep⟩
  have hsupp_le : ∀ (m : PyramidVertex h →₀ ℕ), m.support.card ≤ m.sum (fun _ k => k) := by
    intro m
    calc m.support.card = ∑ _ ∈ m.support, 1 := by simp
      _ ≤ ∑ v ∈ m.support, m v :=
        Finset.sum_le_sum fun v hv => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
  refine ⟨lin, ?_, ?_⟩
  · have h1 : (1 : MvPolynomial (PyramidVertex h) R) = MvPolynomial.monomial 0 1 := rfl
    rw [h1, hlin_mon, Finsupp.support_zero]
    have h0 : reach ∅ := ⟨[], LTS.MTr.refl⟩
    rw [ite_eq_left_iff.mpr (fun h => (h h0).elim)]
  · intro f hf q hdeg
    rw [MvPolynomial.as_sum q, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hmsum : m.sum (fun _ k => k) ≤ q.totalDegree := MvPolynomial.le_totalDegree hm
    have hsc : MvPolynomial.monomial m (q.coeff m) * f =
        q.coeff m • (MvPolynomial.monomial m 1 * f) := by
      rw [← smul_mul_assoc, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsc, map_smul]
    suffices h0 : lin (MvPolynomial.monomial m 1 * f) = 0 by simp [h0]
    rw [List.mem_append] at hf
    rcases hf with hf | hf
    · -- f comes from pyramidPebblingCNF h
      simp only [CNF.toBoolPolys, List.mem_map] at hf
      rcases hf with ⟨c, hc, rfl⟩
      simp only [pyramidPebblingCNF, List.mem_cons, List.mem_append, List.mem_filterMap] at hc
      rcases hc with rfl | ⟨v, _, hv⟩ | ⟨v, _, hv⟩
      · -- Sink clause [(top h, false)]: poly is X (top h)
        have hpoly : Clause.toBoolPoly R [(PyramidVertex.top h, false)] =
            MvPolynomial.X (PyramidVertex.top h) := by
          simp [Clause.toBoolPoly_cons, Clause.toBoolPoly_nil, Literal.truthPoly]
        rw [hpoly, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, hlin_mon]
        have hnot : ¬ reach (m + Finsupp.single (PyramidVertex.top h) 1).support := by
          rintro ⟨ms, hms⟩
          have hmem : PyramidVertex.top h ∈
              (m + Finsupp.single (PyramidVertex.top h) 1).support := by
            rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]
            omega
          have hrev : ReversiblePebblable (pyramid h) d (PyramidVertex.top h) :=
            ⟨ms, _, hms, hmem⟩
          have hle := PyramidVertex.le_of_blackPebblable (v := PyramidVertex.top h)
            (by simpa [PyramidVertex.top_level] using hh) hrev.blackPebblable
          rw [PyramidVertex.top_level] at hle
          omega
        simp [hnot]
      · -- Source clause [(v, true)] with v.level = 0: poly is 1 - X v
        split_ifs at hv with hlv
        injection hv with hcv
        subst hcv
        have hpoly : Clause.toBoolPoly R [(v, true)] = 1 - MvPolynomial.X v := by
          simp [Clause.toBoolPoly_cons, Clause.toBoolPoly_nil, Literal.truthPoly]
        by_cases hnt : Nontrivial R
        · rw [hpoly, mul_sub, mul_one, map_sub, MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, one_mul, hlin_mon, hlin_mon]
          have hsup : (m + Finsupp.single v 1).support = insert v m.support := by
            ext w
            simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_insert]
            by_cases hw : w = v
            · subst hw; simp [Finsupp.single_eq_same]
            · simp [hw]
          rw [hsup]
          have hcard : (insert v m.support).card ≤ d := by
            have h1 : (insert v m.support).card ≤ m.support.card + 1 := Finset.card_insert_le _ _
            have h2 := hsupp_le m
            have h3 : (Clause.toBoolPoly R [(v, true)]).totalDegree = 1 := by
              rw [hpoly]
              have hc : (1 - MvPolynomial.X v : MvPolynomial (PyramidVertex h) R).coeff
                  (Finsupp.single v 1) ≠ 0 := by
                rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_one, MvPolynomial.coeff_X]
                have h0ne : (0 : PyramidVertex h →₀ ℕ) ≠ Finsupp.single v 1 :=
                  (Finsupp.single_ne_zero.mpr one_ne_zero).symm
                rw [ite_eq_right_iff.mpr (fun h => (h0ne h).elim),
                  ite_eq_left_iff.mpr (fun h => (h rfl).elim), zero_sub]
                exact neg_ne_zero.mpr one_ne_zero
              have hge := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hc)
              have hle :
                  (1 - MvPolynomial.X v : MvPolynomial (PyramidVertex h) R).totalDegree ≤ 1 :=
                le_trans (MvPolynomial.totalDegree_sub _ _) (by simp)
              simp at hge
              omega
            omega
          have hadj : ∀ u, (pyramid h).Adj u v → u ∈ m.support := by
            intro u hu
            rw [pyramid_adj] at hu
            omega
          rw [hreach_step hcard hadj, sub_self]
        · rw [not_nontrivial_iff_subsingleton] at hnt
          exact Subsingleton.elim _ _
      · -- Internal clause [(u₁, false), (u₂, false), (v, true)]: poly is X u₁ * X u₂ * (1 - X v)
        split_ifs at hv with hlv
        injection hv with hcv
        subst hcv
        set u₁ : PyramidVertex h := ⟨v.level - 1, v.pos, by have := v.le; omega⟩
        set u₂ : PyramidVertex h := ⟨v.level - 1, v.pos + 1, by have := v.le; omega⟩
        by_cases hnt : Nontrivial R
        · have hpoly : Clause.toBoolPoly R [(u₁, false), (u₂, false), (v, true)] =
              MvPolynomial.X u₁ * MvPolynomial.X u₂ * (1 - MvPolynomial.X v) := by
            simp only [Clause.toBoolPoly_cons, Clause.toBoolPoly_nil, Literal.truthPoly,
              Bool.false_eq_true, ↓reduceIte]
            ring
          have hne_u1_u2 : u₁ ≠ u₂ := by
            intro heq
            have hp := congrArg PyramidVertex.pos heq
            dsimp [u₁, u₂] at hp
            omega
          have hne_u1_v : u₁ ≠ v := by
            intro heq
            have hl := congrArg PyramidVertex.level heq
            dsimp [u₁] at hl
            omega
          have hne_u2_v : u₂ ≠ v := by
            intro heq
            have hl := congrArg PyramidVertex.level heq
            dsimp [u₂] at hl
            omega
          let e3 : PyramidVertex h →₀ ℕ :=
            Finsupp.single u₁ 1 + Finsupp.single u₂ 1 + Finsupp.single v 1
          have hdeg3 :
              3 ≤ (Clause.toBoolPoly R [(u₁, false), (u₂, false), (v, true)]).totalDegree := by
            rw [hpoly]
            have hcoeff :
                (MvPolynomial.X u₁ * MvPolynomial.X u₂ * (1 - MvPolynomial.X v) :
                  MvPolynomial (PyramidVertex h) R).coeff e3 = -1 := by
              rw [mul_sub, mul_one, MvPolynomial.coeff_sub]
              have h1 :
                  (MvPolynomial.X u₁ * MvPolynomial.X u₂ :
                    MvPolynomial (PyramidVertex h) R).coeff e3 = 0 := by
                rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
                  MvPolynomial.coeff_monomial]
                refine ite_eq_right_iff.mpr fun heq => ?_
                exfalso
                have hv0 := DFunLike.congr_fun heq v
                simp [e3, Finsupp.single_eq_same] at hv0
              have h2 :
                  (MvPolynomial.X u₁ * MvPolynomial.X u₂ * MvPolynomial.X v :
                    MvPolynomial (PyramidVertex h) R).coeff e3 = 1 := by
                simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, e3,
                  MvPolynomial.coeff_monomial, ↓reduceIte]
              rw [h1, h2, zero_sub]
            have hmem3 : e3 ∈ (MvPolynomial.X u₁ * MvPolynomial.X u₂ * (1 - MvPolynomial.X v) :
                MvPolynomial (PyramidVertex h) R).support := by
              rw [MvPolynomial.mem_support_iff, hcoeff]
              exact neg_ne_zero.mpr one_ne_zero
            have hsum3 : e3.sum (fun _ k => k) = 3 := by
              simp [e3, Finsupp.sum_add_index']
            simpa [hsum3] using MvPolynomial.le_totalDegree hmem3
          rw [hpoly, mul_sub, mul_one, mul_sub, map_sub]
          have hm1 : (MvPolynomial.monomial m (1 : R) * (MvPolynomial.X u₁ * MvPolynomial.X u₂) :
                MvPolynomial (PyramidVertex h) R) =
              MvPolynomial.monomial (m + Finsupp.single u₁ 1 + Finsupp.single u₂ 1) 1 := by
            simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, add_assoc]
          have hm2 : (MvPolynomial.monomial m (1 : R) *
                (MvPolynomial.X u₁ * MvPolynomial.X u₂ * MvPolynomial.X v) :
                MvPolynomial (PyramidVertex h) R) =
              MvPolynomial.monomial
                (m + Finsupp.single u₁ 1 + Finsupp.single u₂ 1 + Finsupp.single v 1) 1 := by
            simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, add_assoc]
          rw [hm1, hm2, hlin_mon, hlin_mon]
          set m' : PyramidVertex h →₀ ℕ := m + Finsupp.single u₁ 1 + Finsupp.single u₂ 1
          have hsup_v : (m' + Finsupp.single v 1).support = insert v m'.support := by
            ext w
            simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_insert]
            by_cases hw : w = v
            · subst hw; simp [Finsupp.single_eq_same]
            · simp [hw]
          have hsup_m' : m'.support = insert u₂ (insert u₁ m.support) := by
            ext w
            simp only [m', Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_insert]
            by_cases h1 : w = u₂
            · subst h1; simp [Finsupp.single_eq_same]
            · by_cases h2 : w = u₁
              · subst h2; simp [Finsupp.single_eq_same, h1]
              · simp [h1, h2]
          rw [hsup_v]
          have hcard : (insert v m'.support).card ≤ d := by
            rw [hsup_m']
            have h1 := Finset.card_insert_le v (insert u₂ (insert u₁ m.support))
            have h2 := Finset.card_insert_le u₂ (insert u₁ m.support)
            have h3 := Finset.card_insert_le u₁ m.support
            have h4 := hsupp_le m
            omega
          have hadj : ∀ u, (pyramid h).Adj u v → u ∈ m'.support := by
            intro u hu
            rw [pyramid_adj] at hu
            rw [hsup_m']
            rcases hu.2 with hp | hp
            · have : u = u₁ := by
                cases u; dsimp [u₁] at *; congr; omega
              subst this
              exact Finset.mem_insert_of_mem (Finset.mem_insert_self u₁ _)
            · have : u = u₂ := by
                cases u; dsimp [u₂] at *; congr; omega
              subst this
              exact Finset.mem_insert_self u₂ _
          rw [hreach_step hcard hadj, sub_self]
        · rw [not_nontrivial_iff_subsingleton] at hnt
          exact Subsingleton.elim _ _
    · -- Boolean axiom X v ^ 2 - X v
      rw [Algebraic.mem_boolAxioms] at hf
      rcases hf with ⟨v, rfl⟩
      simp only [Algebraic.boolAxiom, sq, mul_sub, map_sub]
      have hm1 : (MvPolynomial.monomial m (1 : R) * (MvPolynomial.X v * MvPolynomial.X v) :
            MvPolynomial (PyramidVertex h) R) =
          MvPolynomial.monomial (m + Finsupp.single v 1 + Finsupp.single v 1) 1 := by
        simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, add_assoc]
      have hm2 : (MvPolynomial.monomial m (1 : R) * MvPolynomial.X v :
            MvPolynomial (PyramidVertex h) R) =
          MvPolynomial.monomial (m + Finsupp.single v 1) 1 := by
        simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hm1, hm2, hlin_mon, hlin_mon]
      have hsup : (m + Finsupp.single v 1 + Finsupp.single v 1).support =
          (m + Finsupp.single v 1).support := by
        ext w
        simp only [Finsupp.mem_support_iff, Finsupp.add_apply]
        by_cases hw : w = v
        · subst hw; simp [Finsupp.single_eq_same]
        · simp [hw]
      rw [hsup, sub_self]

/-- Pyramid pebbling `F-NS` degree lower bound: `pyramidPebblingCNF h` requires `R`-NS degree
strictly greater than `h + 1` over every nontrivial commutative ring `R`. -/
public theorem pyramidPebblingCNF_not_ns_refutable (R : Type*) [CommRing R] [Nontrivial R]
    (h : ℕ) (hh : h ≠ 0) :
    let _ := fintypePyramidVertex h
    ¬ NS.RefutableInDegree
        ((pyramidPebblingCNF h).toBoolPolys R ++ Algebraic.boolAxioms (PyramidVertex h) R)
        (h + 1) := by
  let _ := fintypePyramidVertex h
  exact not_refutableInDegree_of_nsDesign
    (pyramidPebblingDesign R h (h + 1) hh le_rfl) (Nat.lt_succ_self (h + 1))

end

end Papers.arxiv_2205_02168
