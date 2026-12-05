module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Militaru, "On the structure and
   classification of Bernstein algebras", arXiv:2203.13627, https://arxiv.org/abs/2203.13627,
   DOI: https://doi.org/10.1142/s0219498825501774. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_13627.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Structure and Morphism Theorems for Bernstein Algebras

This module formalizes the characterization of semidirect product Bernstein algebras, the transport
of Bernstein structures along baric isomorphisms, the main structure theorem realizing every
(normal) Bernstein algebra as a semidirect product `baricKer ω ⋊_{(·, Ω)} k`, and the
classification of morphisms and isomorphisms between semidirect product Bernstein algebras from
G. Militaru, *On the structure and classification of Bernstein algebras* (`arXiv:2203.13627`).

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2203_13627

open NonAssocRing

/-! ### Private Algebraic Helpers -/

section Helpers

private theorem eq_zero_of_two_smul_eq_zero {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [NeZero (2 : k)] {v : V} (h : (2 : k) • v = 0) : v = 0 := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
  calc
    v = (1 : k) • v := (one_smul k v).symm
    _ = ((2 : k)⁻¹ * (2 : k)) • v := by rw [inv_mul_cancel₀ h2]
    _ = (2 : k)⁻¹ • ((2 : k) • v) := mul_smul (2 : k)⁻¹ (2 : k) v
    _ = 0 := by rw [h, smul_zero]

private theorem eq_zero_of_inv_two_smul_eq_zero {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] [NeZero (2 : k)] {v : V} (h : (2 : k)⁻¹ • v = 0) : v = 0 := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
  calc
    v = (1 : k) • v := (one_smul k v).symm
    _ = ((2 : k) * (2 : k)⁻¹) • v := by rw [mul_inv_cancel₀ h2]
    _ = (2 : k) • ((2 : k)⁻¹ • v) := mul_smul (2 : k) (2 : k)⁻¹ v
    _ = 0 := by rw [h, smul_zero]

private theorem coeff_eq_zero_of_cubic_eq_zero {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] [Infinite k] [NeZero (2 : k)] {c0 c1 c2 c3 : V}
    (h : ∀ α : k, c0 + α • c1 + (α ^ 2) • c2 + (α ^ 3) • c3 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
  classical
  have hc0 : c0 = 0 := by
    have h0 := h 0
    simp only [zero_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h0
    exact h0
  have h' : ∀ α : k, α • c1 + (α ^ 2) • c2 + (α ^ 3) • c3 = 0 := by
    intro α
    have hα := h α
    rw [hc0, zero_add] at hα
    exact hα
  have h1 : c1 + c2 + c3 = 0 := by
    have hp := h' 1
    simp only [one_smul, one_pow] at hp
    exact hp
  have hm1 : -c1 + c2 - c3 = 0 := by
    have hm := h' (-1)
    have hsq : (-1 : k) ^ 2 = 1 := by ring
    have hcube : (-1 : k) ^ 3 = -1 := by ring
    rw [hsq, hcube, neg_one_smul, one_smul, neg_one_smul] at hm
    simpa only [sub_eq_add_neg] using hm
  have hc2 : c2 = 0 := by
    apply eq_zero_of_two_smul_eq_zero (k := k)
    rw [two_smul]
    calc
      c2 + c2 = (c1 + c2 + c3) + (-c1 + c2 - c3) := by abel
      _ = 0 + 0 := by rw [h1, hm1]
      _ = 0 := add_zero 0
  have hc1_eq : c1 = -c3 := by
    rw [hc2, add_zero] at h1
    exact eq_neg_of_add_eq_zero_left h1
  obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset k)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hα
  rcases hα with ⟨hα0, hα1, hαm1⟩
  have hfac_ne : α ^ 3 - α ≠ 0 := by
    have hfac : α ^ 3 - α = α * (α - 1) * (α + 1) := by ring
    rw [hfac]
    refine mul_ne_zero (mul_ne_zero hα0 (sub_ne_zero.mpr hα1)) ?_
    intro hadd
    exact hαm1 (eq_neg_of_add_eq_zero_left hadd)
  have hα3 : (α ^ 3 - α) • c3 = 0 := by
    have hα' := h' α
    rw [hc2, smul_zero, add_zero, hc1_eq, smul_neg] at hα'
    rw [sub_smul, sub_eq_add_neg, add_comm]
    exact hα'
  have hc3 : c3 = 0 := by
    calc
      c3 = (1 : k) • c3 := (one_smul k c3).symm
      _ = ((α ^ 3 - α)⁻¹ * (α ^ 3 - α)) • c3 := by rw [inv_mul_cancel₀ hfac_ne]
      _ = (α ^ 3 - α)⁻¹ • ((α ^ 3 - α) • c3) := mul_smul _ _ _
      _ = 0 := by rw [hα3, smul_zero]
  have hc1 : c1 = 0 := by
    rw [hc1_eq, hc3, neg_zero]
  exact ⟨hc0, hc1, hc2, hc3⟩

private theorem eq_of_isBernsteinWeight_of_ne_zero {k A : Type*} [Field k]
    [NonUnitalNonAssocCommRing A] [Module k A] {ω π : A →ₙₐ[k] k}
    (hω : IsBernsteinWeight ω) (hπ : π ≠ 0) : ω = π := by
  have hsq : ∀ x : A, π x ≠ 0 → ω x ^ 2 = π x ^ 2 := by
    intro x hx
    have h := congrArg π (hω.sq_sq x)
    simp only [map_mul, map_smul, smul_eq_mul] at h
    have hx2 : π x * π x ≠ 0 := mul_ne_zero hx hx
    have heq := mul_right_cancel₀ hx2 h
    simpa only [sq] using heq.symm
  have hex : ∃ a : A, π a ≠ 0 := by
    by_contra h
    push Not at h
    apply hπ
    ext a
    exact h a
  obtain ⟨a, ha⟩ := hex
  let b : A := (π a)⁻¹ • a
  have hb : π b = 1 := by
    simp only [b, map_smul, smul_eq_mul, inv_mul_cancel₀ ha]
  let e : A := b * b
  have hπe : π e = 1 := by
    simp only [e, map_mul, hb, mul_one]
  have hωe : ω e = 1 := by
    have hωb : ω b ^ 2 = 1 := by
      have h := hsq b (by rw [hb]; exact one_ne_zero)
      rw [hb, one_pow] at h
      exact h
    simpa only [e, map_mul, sq] using hωb
  have hker : ∀ x : A, π x = 0 → ω x = 0 := by
    intro x hx
    have hplus : (ω x + 1) ^ 2 = 1 := by
      have hπp : π (x + e) = 1 := by rw [map_add, hx, hπe, zero_add]
      have h := hsq (x + e) (by rw [hπp]; exact one_ne_zero)
      rw [map_add, hωe, hπp, one_pow] at h
      exact h
    by_cases h2 : (2 : k) = 0
    · have hsq0 : ω x ^ 2 = 0 := by
        calc
          ω x ^ 2 = (ω x + 1) ^ 2 - (2 : k) * ω x - 1 := by ring
          _ = 1 - 0 * ω x - 1 := by rw [hplus, h2]
          _ = 0 := by ring
      exact sq_eq_zero_iff.mp hsq0
    · have hminus : (-ω x + 1) ^ 2 = 1 := by
        have hπm : π (-x + e) = 1 := by rw [map_add, map_neg, hx, neg_zero, hπe, zero_add]
        have h := hsq (-x + e) (by rw [hπm]; exact one_ne_zero)
        rw [map_add, map_neg, hωe, hπm, one_pow] at h
        exact h
      have h4 : (2 : k) * (2 : k) * ω x = 0 := by
        calc
          (2 : k) * (2 : k) * ω x = (ω x + 1) ^ 2 - (-ω x + 1) ^ 2 := by ring
          _ = 1 - 1 := by rw [hplus, hminus]
          _ = 0 := sub_self 1
      rcases mul_eq_zero.mp h4 with h22 | h0
      · exact absurd h22 (mul_ne_zero h2 h2)
      · exact h0
  ext x
  have hmem : π (x - π x • e) = 0 := by
    rw [map_sub, map_smul, hπe, smul_eq_mul, mul_one, sub_self]
  have h0 := hker (x - π x • e) hmem
  rw [map_sub, map_smul, hωe, smul_eq_mul, mul_one, sub_eq_zero] at h0
  exact h0

end Helpers

/-! ### Characterization of Semidirect Product Bernstein Algebras -/

section SemidirectStructure

variable {k V : Type*} [Field k] [NonUnitalNonAssocCommRing V] [Module k V]
  [IsScalarTower k V V] [SMulCommClass k V V]

private theorem semidirect_sq_sq_fst_sub [NeZero (2 : k)] (Ω : Module.End k V) (x : V) (α : k) :
    let p : SemidirectBernstein k V Ω := ⟨x, α⟩
    (((p * p) * (p * p)).fst - ((α ^ 2) • (p * p)).fst) =
      (x * x) * (x * x) + α • ((2 : k) • ((x * x) * Ω x)) +
        (α ^ 2) • (Ω x * Ω x + Ω (x * x) - x * x) + (α ^ 3) • (Ω (Ω x) - Ω x) := by
  intro p
  have hp2_fst : (p * p).fst = x * x + α • Ω x := SemidirectBernstein.fst_sq p
  have hp2_snd : (p * p).snd = α ^ 2 := SemidirectBernstein.snd_sq p
  have hlhs : ((p * p) * (p * p)).fst =
      (x * x) * (x * x) + α • ((2 : k) • ((x * x) * Ω x)) +
        (α ^ 2) • (Ω x * Ω x + Ω (x * x)) + (α ^ 3) • Ω (Ω x) := by
    rw [SemidirectBernstein.fst_sq (p * p), hp2_fst, hp2_snd]
    rw [add_mul, mul_add, mul_add, map_add, map_smul, smul_add]
    rw [mul_smul_comm, smul_mul_assoc, mul_comm (Ω x) (x * x), smul_mul_assoc, mul_smul_comm,
      smul_smul, smul_smul]
    have h2 : α • ((x * x) * Ω x) + α • ((x * x) * Ω x) = α • ((2 : k) • ((x * x) * Ω x)) := by
      rw [← smul_add, two_smul]
    have hsq : α * α = α ^ 2 := (sq α).symm
    have hcube : α ^ 2 * α = α ^ 3 := by ring
    rw [hsq, hcube, smul_add]
    calc
      (x * x) * (x * x) + α • ((x * x) * Ω x) +
          (α • ((x * x) * Ω x) + (α ^ 2) • (Ω x * Ω x)) +
          ((α ^ 2) • Ω (x * x) + (α ^ 3) • Ω (Ω x))
          = (x * x) * (x * x) + (α • ((x * x) * Ω x) + α • ((x * x) * Ω x)) +
              ((α ^ 2) • (Ω x * Ω x) + (α ^ 2) • Ω (x * x)) + (α ^ 3) • Ω (Ω x) := by abel
      _ = (x * x) * (x * x) + α • ((2 : k) • ((x * x) * Ω x)) +
            ((α ^ 2) • (Ω x * Ω x) + (α ^ 2) • Ω (x * x)) + (α ^ 3) • Ω (Ω x) := by rw [h2]
  have hrhs : ((α ^ 2) • (p * p)).fst = (α ^ 2) • (x * x) + (α ^ 3) • Ω x := by
    rw [SemidirectBernstein.fst_smul, hp2_fst, smul_add, smul_smul]
    have hcube : α ^ 2 * α = α ^ 3 := by ring
    rw [hcube]
  rw [hlhs, hrhs, smul_sub, smul_sub]
  abel

/-- If `(V, ·)` is a commutative 4-algebra and `Ω` is a Bernstein operator on `V`, then the
canonical projection `SemidirectBernstein.weightProj Ω` makes `SemidirectBernstein k V Ω` a
Bernstein algebra (valid over any field of characteristic not `2`). -/
theorem isBernsteinWeight_weightProj_of [NeZero (2 : k)] {Ω : Module.End k V}
    (hV : IsFourAlgebra V) (hΩ : IsBernsteinOperator Ω) :
    IsBernsteinWeight (SemidirectBernstein.weightProj Ω) := by
  rw [isBernsteinWeight_iff]
  refine ⟨SemidirectBernstein.weightProj_ne_zero Ω, fun p => ?_⟩
  rcases p with ⟨x, α⟩
  rw [SemidirectBernstein.weightProj_apply]
  ext
  · apply sub_eq_zero.mp
    rw [semidirect_sq_sq_fst_sub Ω x α]
    rw [hV.sq_sq x, hΩ.sq_mul_apply x, hΩ.apply_sq_add_apply_sq x, hΩ.idem_apply x]
    simp
  · simp only [SemidirectBernstein.snd_mul, SemidirectBernstein.snd_smul]
    ring

/-- The unique Bernstein weight homomorphism on a semidirect product Bernstein algebra associated
to a 4-algebra `V` and Bernstein operator `Ω` is the canonical projection `weightProj Ω`. -/
theorem eq_weightProj_of_isBernsteinWeight [NeZero (2 : k)] {Ω : Module.End k V}
    (hV : IsFourAlgebra V) (hΩ : IsBernsteinOperator Ω)
    {ω : SemidirectBernstein k V Ω →ₙₐ[k] k} (hω : IsBernsteinWeight ω) :
    ω = SemidirectBernstein.weightProj Ω :=
  hω.eq_of_isBernsteinWeight (isBernsteinWeight_weightProj_of hV hΩ)

/-- Over an infinite field of characteristic not `2`, the canonical projection `weightProj Ω` is a
Bernstein weight on `SemidirectBernstein k V Ω` if and only if `V` is a 4-algebra and `Ω` is a
Bernstein operator on `V`. -/
theorem isBernsteinWeight_weightProj_iff [Infinite k] [NeZero (2 : k)] (Ω : Module.End k V) :
    IsBernsteinWeight (SemidirectBernstein.weightProj Ω) ↔
      IsFourAlgebra V ∧ IsBernsteinOperator Ω := by
  constructor
  · intro hω
    have hcoeff : ∀ x : V,
        (x * x) * (x * x) = 0 ∧ (2 : k) • ((x * x) * Ω x) = 0 ∧
          Ω x * Ω x + Ω (x * x) - x * x = 0 ∧ Ω (Ω x) - Ω x = 0 := by
      intro x
      refine coeff_eq_zero_of_cubic_eq_zero (k := k) fun α => ?_
      have hsq := congrArg SemidirectBernstein.fst (hω.sq_sq ⟨x, α⟩)
      rw [SemidirectBernstein.weightProj_apply] at hsq
      have hsub := sub_eq_zero.mpr hsq
      rwa [semidirect_sq_sq_fst_sub Ω x α] at hsub
    refine ⟨(isFourAlgebra_iff V).mpr fun x => (hcoeff x).1, ?_⟩
    rw [isBernsteinOperator_iff]
    refine ⟨?_, fun x => ⟨?_, ?_⟩⟩
    · ext x
      exact sub_eq_zero.mp (hcoeff x).2.2.2
    · exact eq_zero_of_two_smul_eq_zero (k := k) (hcoeff x).2.1
    · exact sub_eq_zero.mp (hcoeff x).2.2.1
  · rintro ⟨hV, hΩ⟩
    exact isBernsteinWeight_weightProj_of hV hΩ

/-- Over an infinite field of characteristic not `2`, `SemidirectBernstein k V Ω` admits a
Bernstein weight homomorphism if and only if `V` is a 4-algebra and `Ω` is a Bernstein operator on
`V`. -/
theorem exists_isBernsteinWeight_semidirectBernstein_iff [Infinite k] [NeZero (2 : k)]
    (Ω : Module.End k V) :
    (∃ ω : SemidirectBernstein k V Ω →ₙₐ[k] k, IsBernsteinWeight ω) ↔
      IsFourAlgebra V ∧ IsBernsteinOperator Ω := by
  rw [← isBernsteinWeight_weightProj_iff Ω]
  constructor
  · rintro ⟨ω, hω⟩
    have heq : ω = SemidirectBernstein.weightProj Ω :=
      eq_of_isBernsteinWeight_of_ne_zero hω (SemidirectBernstein.weightProj_ne_zero Ω)
    rwa [← heq]
  · intro h
    exact ⟨SemidirectBernstein.weightProj Ω, h⟩

end SemidirectStructure

section SemidirectNormalStructure

variable {k V : Type*} [Field k] [NonUnitalNonAssocCommRing V] [Module k V]
  [IsScalarTower k V V]

private theorem semidirect_sq_mul_fst_sub [NeZero (2 : k)] (Ω : Module.End k V)
    (x y : V) (α β : k) :
    (((⟨x, α⟩ * ⟨x, α⟩) * ⟨y, β⟩ : SemidirectBernstein k V Ω).fst -
      (α • (⟨x, α⟩ * ⟨y, β⟩) : SemidirectBernstein k V Ω).fst) =
      (x * x) * y + α • (Ω x * y - x * y) + (2 : k)⁻¹ • (β • Ω (x * x)) +
        ((2 : k)⁻¹ * (α * β)) • (Ω (Ω x) - Ω x) := by
  have hp2_fst : ((⟨x, α⟩ * ⟨x, α⟩) : SemidirectBernstein k V Ω).fst = x * x + α • Ω x :=
    SemidirectBernstein.fst_sq ⟨x, α⟩
  have hp2_snd : ((⟨x, α⟩ * ⟨x, α⟩) : SemidirectBernstein k V Ω).snd = α ^ 2 :=
    SemidirectBernstein.snd_sq ⟨x, α⟩
  have hlhs : (((⟨x, α⟩ * ⟨x, α⟩) * ⟨y, β⟩) : SemidirectBernstein k V Ω).fst =
      (x * x) * y + α • (Ω x * y) +
        (2 : k)⁻¹ • ((α ^ 2) • Ω y) + (2 : k)⁻¹ • (β • Ω (x * x)) +
        ((2 : k)⁻¹ * (α * β)) • Ω (Ω x) := by
    rw [SemidirectBernstein.fst_mul, hp2_fst, hp2_snd]
    rw [add_mul, smul_mul_assoc, map_add, map_smul, smul_add, smul_add, smul_add]
    have hlast : (2 : k)⁻¹ • (β • (α • Ω (Ω x))) = ((2 : k)⁻¹ * (α * β)) • Ω (Ω x) := by
      rw [smul_smul, smul_smul]
      congr 1
      ring
    rw [hlast]
    abel
  have hrhs : (α • (⟨x, α⟩ * ⟨y, β⟩) : SemidirectBernstein k V Ω).fst =
      α • (x * y) + (2 : k)⁻¹ • ((α ^ 2) • Ω y) + ((2 : k)⁻¹ * (α * β)) • Ω x := by
    rw [SemidirectBernstein.fst_smul, SemidirectBernstein.fst_mul]
    dsimp only
    rw [smul_add, smul_add, smul_add]
    have h1 : α • ((2 : k)⁻¹ • (α • Ω y)) = (2 : k)⁻¹ • ((α ^ 2) • Ω y) := by
      rw [smul_smul, smul_smul, smul_smul]
      congr 1
      ring
    have h2 : α • ((2 : k)⁻¹ • (β • Ω x)) = ((2 : k)⁻¹ * (α * β)) • Ω x := by
      rw [smul_smul, smul_smul]
      congr 1
      ring
    rw [h1, h2]
    abel
  rw [hlhs, hrhs, smul_sub, smul_sub]
  abel

/-- Over any field of characteristic not `2`, the canonical projection `weightProj Ω` is a normal
Bernstein weight on `SemidirectBernstein k V Ω` if and only if `V` is a 4-algebra and `Ω` is a
normal Bernstein operator on `V`. -/
theorem isNormalBernsteinWeight_weightProj_iff [NeZero (2 : k)] (Ω : Module.End k V) :
    IsNormalBernsteinWeight (SemidirectBernstein.weightProj Ω) ↔
      IsFourAlgebra V ∧ IsNormalBernsteinOperator Ω := by
  rw [isNormalBernsteinWeight_iff]
  constructor
  · rintro ⟨_, hnorm⟩
    have hdiff : ∀ x y : V, ∀ α β : k,
        (x * x) * y + α • (Ω x * y - x * y) + (2 : k)⁻¹ • (β • Ω (x * x)) +
          ((2 : k)⁻¹ * (α * β)) • (Ω (Ω x) - Ω x) = 0 := by
      intro x y α β
      have h := congrArg SemidirectBernstein.fst (hnorm ⟨x, α⟩ ⟨y, β⟩)
      rw [SemidirectBernstein.weightProj_apply] at h
      have hsub := sub_eq_zero.mpr h
      rwa [semidirect_sq_mul_fst_sub Ω x y α β] at hsub
    have hsqmul : ∀ x y : V, (x * x) * y = 0 := by
      intro x y
      have h00 := hdiff x y 0 0
      simpa using h00
    have hmul : ∀ x y : V, Ω x * y = x * y := by
      intro x y
      have h10 := hdiff x y 1 0
      rw [hsqmul x y] at h10
      simp only [zero_add, one_smul, zero_smul, smul_zero, mul_zero, add_zero] at h10
      exact sub_eq_zero.mp h10
    have hΩsq : ∀ x : V, Ω (x * x) = 0 := by
      intro x
      have h01 := hdiff x x 0 1
      rw [hsqmul x x] at h01
      simp only [zero_add, zero_smul, one_smul, zero_mul, mul_zero, add_zero] at h01
      exact eq_zero_of_inv_two_smul_eq_zero (k := k) h01
    have hidem : Ω * Ω = Ω := by
      ext x
      have h11 := hdiff x x 1 1
      rw [hsqmul x x, hmul x x, sub_self, hΩsq x] at h11
      simp only [smul_zero, add_zero, zero_add, mul_one] at h11
      exact sub_eq_zero.mp (eq_zero_of_inv_two_smul_eq_zero (k := k) h11)
    refine ⟨(isFourAlgebra_iff V).mpr fun x => hsqmul x (x * x), ?_⟩
    rw [isNormalBernsteinOperator_iff]
    exact ⟨hidem, fun x y => ⟨hΩsq x, hmul x y⟩⟩
  · rintro ⟨_, hΩ⟩
    refine ⟨SemidirectBernstein.weightProj_ne_zero Ω, fun p q => ?_⟩
    rcases p with ⟨x, α⟩
    rcases q with ⟨y, β⟩
    rw [SemidirectBernstein.weightProj_apply]
    ext
    · apply sub_eq_zero.mp
      rw [semidirect_sq_mul_fst_sub Ω x y α β]
      rw [hΩ.sq_mul x y, hΩ.apply_mul x y, hΩ.apply_sq x, hΩ.idem_apply x]
      simp
    · simp only [SemidirectBernstein.snd_mul, SemidirectBernstein.snd_smul]
      ring

/-- Over any field of characteristic not `2`, `SemidirectBernstein k V Ω` admits a normal
Bernstein weight homomorphism if and only if `V` is a 4-algebra and `Ω` is a normal Bernstein
operator on `V`. -/
theorem exists_isNormalBernsteinWeight_semidirectBernstein_iff [NeZero (2 : k)]
    (Ω : Module.End k V) :
    (∃ ω : SemidirectBernstein k V Ω →ₙₐ[k] k, IsNormalBernsteinWeight ω) ↔
      IsFourAlgebra V ∧ IsNormalBernsteinOperator Ω := by
  rw [← isNormalBernsteinWeight_weightProj_iff Ω]
  constructor
  · rintro ⟨ω, hω⟩
    have heq : ω = SemidirectBernstein.weightProj Ω :=
      eq_of_isBernsteinWeight_of_ne_zero hω.isBernsteinWeight
        (SemidirectBernstein.weightProj_ne_zero Ω)
    rwa [← heq]
  · intro h
    exact ⟨SemidirectBernstein.weightProj Ω, h⟩

end SemidirectNormalStructure

/-! ### Trivial, Constant, and Unit Bernstein Algebras -/

section TrivialBernstein

/-- Over an infinite field of characteristic not `2`, the trivial semidirect product algebra
`TrivialBernstein k V Ω` is a Bernstein algebra (with weight `weightProj Ω`) if and only if `Ω`
is idempotent. -/
theorem isBernsteinWeight_trivialBernstein_iff {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] [Infinite k] [NeZero (2 : k)] (Ω : Module.End k (ZeroAlg k V)) :
    IsBernsteinWeight (SemidirectBernstein.weightProj Ω) ↔ Ω * Ω = Ω := by
  rw [isBernsteinWeight_weightProj_iff, isBernsteinOperator_iff]
  simp [ZeroAlg.isFourAlgebra]

/-- Over any field of characteristic not `2`, the trivial semidirect product algebra
`TrivialBernstein k V Ω` is a normal Bernstein algebra (with weight `weightProj Ω`) if and only
if `Ω` is idempotent. -/
theorem isNormalBernsteinWeight_trivialBernstein_iff {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] [NeZero (2 : k)] (Ω : Module.End k (ZeroAlg k V)) :
    IsNormalBernsteinWeight (SemidirectBernstein.weightProj Ω) ↔ Ω * Ω = Ω := by
  rw [isNormalBernsteinWeight_weightProj_iff, isNormalBernsteinOperator_iff]
  simp [ZeroAlg.isFourAlgebra]

/-- Over any field of characteristic not `2`, the constant Bernstein algebra `ConstantBernstein k V`
is a normal Bernstein algebra with weight `weightProj 0`. -/
theorem isNormalBernsteinWeight_constantBernstein (k V : Type*) [Field k] [AddCommGroup V]
    [Module k V] [NeZero (2 : k)] :
    IsNormalBernsteinWeight
      (SemidirectBernstein.weightProj (0 : Module.End k (ZeroAlg k V))) := by
  rw [isNormalBernsteinWeight_trivialBernstein_iff]
  exact mul_zero 0

/-- Over any field of characteristic not `2`, the unit Bernstein algebra `UnitBernstein k V` is a
normal Bernstein algebra with weight `weightProj LinearMap.id`. -/
theorem isNormalBernsteinWeight_unitBernstein (k V : Type*) [Field k] [AddCommGroup V]
    [Module k V] [NeZero (2 : k)] :
    IsNormalBernsteinWeight
      (SemidirectBernstein.weightProj (LinearMap.id : Module.End k (ZeroAlg k V))) := by
  rw [isNormalBernsteinWeight_trivialBernstein_iff]
  exact mul_one LinearMap.id

end TrivialBernstein

/-! ### Transport Along Baric Isomorphisms -/

section BaricTransport

variable {k A B : Type*} [Field k]
  [NonUnitalNonAssocCommRing A] [Module k A]
  [NonUnitalNonAssocCommRing B] [Module k B]

/-- If `(A, ωA)` is a Bernstein algebra and `ψ : BaricEquiv ωB ωA` is a baric algebra isomorphism,
then `(B, ωB)` is also a Bernstein algebra. -/
theorem isBernsteinWeight_of_baricEquiv {ωA : A →ₙₐ[k] k} {ωB : B →ₙₐ[k] k}
    (hA : IsBernsteinWeight ωA) (ψ : BaricEquiv ωB ωA) : IsBernsteinWeight ωB := by
  rw [isBernsteinWeight_iff]
  refine ⟨?_, fun b => ?_⟩
  · intro h0
    apply hA.ne_zero
    ext a
    calc
      ωA a = ωA (ψ (ψ.symm a)) := by rw [ψ.apply_symm_apply]
      _ = ωB (ψ.symm a) := ψ.map_weight (ψ.symm a)
      _ = 0 := DFunLike.congr_fun h0 (ψ.symm a)
  · apply ψ.injective
    calc
      ψ ((b * b) * (b * b)) = (ψ b * ψ b) * (ψ b * ψ b) := by simp only [map_mul]
      _ = (ωA (ψ b) ^ 2) • (ψ b * ψ b) := hA.sq_sq (ψ b)
      _ = (ωB b ^ 2) • (ψ b * ψ b) := by rw [ψ.map_weight]
      _ = ψ ((ωB b ^ 2) • (b * b)) := by simp only [map_smul, map_mul]

/-- If `(A, ωA)` is a normal Bernstein algebra and `ψ : BaricEquiv ωB ωA` is a baric algebra
isomorphism, then `(B, ωB)` is also a normal Bernstein algebra. -/
theorem isNormalBernsteinWeight_of_baricEquiv {ωA : A →ₙₐ[k] k} {ωB : B →ₙₐ[k] k}
    (hA : IsNormalBernsteinWeight ωA) (ψ : BaricEquiv ωB ωA) : IsNormalBernsteinWeight ωB := by
  rw [isNormalBernsteinWeight_iff]
  refine ⟨?_, fun b₁ b₂ => ?_⟩
  · intro h0
    apply hA.ne_zero
    ext a
    calc
      ωA a = ωA (ψ (ψ.symm a)) := by rw [ψ.apply_symm_apply]
      _ = ωB (ψ.symm a) := ψ.map_weight (ψ.symm a)
      _ = 0 := DFunLike.congr_fun h0 (ψ.symm a)
  · apply ψ.injective
    calc
      ψ ((b₁ * b₁) * b₂) = (ψ b₁ * ψ b₁) * ψ b₂ := by simp only [map_mul]
      _ = ωA (ψ b₁) • (ψ b₁ * ψ b₂) := hA.sq_mul (ψ b₁) (ψ b₂)
      _ = ωB b₁ • (ψ b₁ * ψ b₂) := by rw [ψ.map_weight]
      _ = ψ (ωB b₁ • (b₁ * b₂)) := by simp only [map_smul, map_mul]

end BaricTransport

/-! ### Structure Theorem for Bernstein and Normal Bernstein Algebras -/

section StructureOperator

variable {k A : Type*} [Field k] [NonUnitalNonAssocCommRing A] [Module k A]
  [SMulCommClass k A A]

/-- Given a weight homomorphism `ω : A →ₙₐ[k] k` and an element `e : A`, the linear endomorphism
`x ↦ 2 • (e * x)` on the bar-ideal `baricKer ω`. -/
def structureOperator (ω : A →ₙₐ[k] k) (e : A) : Module.End k (baricKer ω) where
  toFun x := ⟨(2 : k) • (e * x.1), (baricKer ω).smul_mem (2 : k) (baricKer_mul_mem_right x.2)⟩
  map_add' x y := by
    apply Subtype.ext
    change (2 : k) • (e * ((x : A) + (y : A))) = (2 : k) • (e * (x : A)) + (2 : k) • (e * (y : A))
    rw [mul_add, smul_add]
  map_smul' c x := by
    apply Subtype.ext
    change (2 : k) • (e * (c • (x : A))) = c • ((2 : k) • (e * (x : A)))
    rw [mul_smul_comm, smul_comm (2 : k) c (e * (x : A))]

/-- Coercion of `structureOperator ω e x` to `A` is `(2 : k) • (e * x.1)`. -/
@[simp, grind =]
theorem structureOperator_apply_coe (ω : A →ₙₐ[k] k) (e : A) (x : baricKer ω) :
    (structureOperator ω e x : A) = (2 : k) • (e * (x : A)) := by
  rfl

end StructureOperator

section StructureTheorem

variable {k A : Type*} [Field k] [NonUnitalNonAssocCommRing A] [Module k A]
  [IsScalarTower k A A] [SMulCommClass k A A]

/-- Given a weight-`1` idempotent `e : A`, the baric algebra isomorphism
`SemidirectBernstein k (baricKer ω) (structureOperator ω e) ≃ A` sending `(x, α) ↦ x + α • e`. -/
def structureBaricEquiv [NeZero (2 : k)] (ω : A →ₙₐ[k] k) (e : A) (he : e * e = e)
    (hωe : ω e = 1) : BaricEquiv (SemidirectBernstein.weightProj (structureOperator ω e)) ω where
  toFun p := (p.fst : A) + p.snd • e
  invFun y :=
    ⟨⟨y - ω y • e, by
        rw [mem_baricKer, map_sub, map_smul, hωe, smul_eq_mul, mul_one, sub_self]⟩,
      ω y⟩
  left_inv p := by
    have hωp : ω ((p.fst : A) + p.snd • e) = p.snd := by
      rw [map_add, mem_baricKer.mp p.fst.2, zero_add, map_smul, hωe, smul_eq_mul, mul_one]
    ext
    · change ((p.fst : A) + p.snd • e) - ω ((p.fst : A) + p.snd • e) • e = (p.fst : A)
      rw [hωp, add_sub_cancel_right]
    · exact hωp
  right_inv y := by
    change (y - ω y • e) + ω y • e = y
    exact sub_add_cancel y (ω y • e)
  map_mul' p q := by
    change ((p.fst : A) * (q.fst : A) +
        (2 : k)⁻¹ • (p.snd • ((2 : k) • (e * (q.fst : A))) +
          q.snd • ((2 : k) • (e * (p.fst : A))))) + (p.snd * q.snd) • e =
      ((p.fst : A) + p.snd • e) * ((q.fst : A) + q.snd • e)
    have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
    have hcancel : ∀ (c : k) (z : A), (2 : k)⁻¹ • (c • ((2 : k) • z)) = c • z := by
      intro c z
      rw [smul_comm c (2 : k) z, smul_smul, inv_mul_cancel₀ h2, one_smul]
    rw [smul_add, hcancel, hcancel]
    rw [add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
      smul_smul, he, mul_comm (p.fst : A) e]
    abel
  map_add' p q := by
    change ((p.fst : A) + (q.fst : A)) + (p.snd + q.snd) • e =
      ((p.fst : A) + p.snd • e) + ((q.fst : A) + q.snd • e)
    rw [add_smul]
    abel
  map_smul' c p := by
    change c • (p.fst : A) + (c * p.snd) • e = c • ((p.fst : A) + p.snd • e)
    rw [smul_add, mul_smul]
  map_weight' p := by
    rw [SemidirectBernstein.weightProj_apply]
    rw [map_add, mem_baricKer.mp p.fst.2, zero_add, map_smul, hωe, smul_eq_mul, mul_one]

/-- Evaluating `structureBaricEquiv ω e he hωe` at `p` returns `p.fst + p.snd • e`. -/
@[simp, grind =]
theorem structureBaricEquiv_apply [NeZero (2 : k)] (ω : A →ₙₐ[k] k) (e : A) (he : e * e = e)
    (hωe : ω e = 1) (p : SemidirectBernstein k (baricKer ω) (structureOperator ω e)) :
    structureBaricEquiv ω e he hωe p = (p.fst : A) + p.snd • e := by
  rfl

/-- Evaluating the inverse of `structureBaricEquiv ω e he hωe` at `y`. -/
@[simp, grind =]
theorem structureBaricEquiv_symm_apply [NeZero (2 : k)] (ω : A →ₙₐ[k] k) (e : A) (he : e * e = e)
    (hωe : ω e = 1) (y : A) :
    (structureBaricEquiv ω e he hωe).symm y =
      ⟨⟨y - ω y • e, by
          rw [mem_baricKer, map_sub, map_smul, hωe, smul_eq_mul, mul_one, sub_self]⟩,
        ω y⟩ := by
  apply EquivLike.injective (structureBaricEquiv ω e he hωe)
  rw [BaricEquiv.apply_symm_apply, structureBaricEquiv_apply]
  exact (sub_add_cancel y (ω y • e)).symm

/-- `structureBaricEquiv ω e he hωe` stabilizes the bar-ideal `baricKer ω`. -/
theorem structureBaricEquiv_basisElem [NeZero (2 : k)] (ω : A →ₙₐ[k] k) (e : A) (he : e * e = e)
    (hωe : ω e = 1) (x : baricKer ω) :
    structureBaricEquiv ω e he hωe (SemidirectBernstein.basisElem (structureOperator ω e) x) =
      (x : A) := by
  simp [structureBaricEquiv_apply]

/-- Structure theorem for Bernstein algebras over an infinite field of characteristic not `2`:
every Bernstein algebra `(A, ω)` is barically isomorphic to a semidirect product
`baricKer ω ⋊_{(·, Ω)} k` stabilizing `baricKer ω`, where `baricKer ω` is a 4-algebra and `Ω` is
a Bernstein operator on `baricKer ω`. -/
theorem structure_bernstein [Infinite k] [NeZero (2 : k)] {ω : A →ₙₐ[k] k}
    (hω : IsBernsteinWeight ω) :
    IsFourAlgebra (baricKer ω) ∧
      ∃ (Ω : Module.End k (baricKer ω)) (ψ : BaricEquiv (SemidirectBernstein.weightProj Ω) ω),
        IsBernsteinOperator Ω ∧ ∀ x : baricKer ω, ψ (SemidirectBernstein.basisElem Ω x) = x.1 := by
  obtain ⟨e, he, hωe⟩ := hω.exists_idempotent_weight_one
  let Ω : Module.End k (baricKer ω) := structureOperator ω e
  let ψ : BaricEquiv (SemidirectBernstein.weightProj Ω) ω := structureBaricEquiv ω e he hωe
  have hsd : IsBernsteinWeight (SemidirectBernstein.weightProj Ω) :=
    isBernsteinWeight_of_baricEquiv hω ψ
  obtain ⟨hfour, hΩ⟩ := (isBernsteinWeight_weightProj_iff Ω).mp hsd
  exact ⟨hfour, Ω, ψ, hΩ, fun x => structureBaricEquiv_basisElem ω e he hωe x⟩

/-- Structure theorem for normal Bernstein algebras over any field of characteristic not `2`:
every normal Bernstein algebra `(A, ω)` is barically isomorphic to a semidirect product
`baricKer ω ⋊_{(·, Ω)} k` stabilizing `baricKer ω`, where `baricKer ω` is a 4-algebra and `Ω` is
a normal Bernstein operator on `baricKer ω`. -/
theorem structure_normalBernstein [NeZero (2 : k)] {ω : A →ₙₐ[k] k}
    (hω : IsNormalBernsteinWeight ω) :
    IsFourAlgebra (baricKer ω) ∧
      ∃ (Ω : Module.End k (baricKer ω)) (ψ : BaricEquiv (SemidirectBernstein.weightProj Ω) ω),
        IsNormalBernsteinOperator Ω ∧
          ∀ x : baricKer ω, ψ (SemidirectBernstein.basisElem Ω x) = x.1 := by
  obtain ⟨e, he, hωe⟩ := hω.isBernsteinWeight.exists_idempotent_weight_one
  let Ω : Module.End k (baricKer ω) := structureOperator ω e
  let ψ : BaricEquiv (SemidirectBernstein.weightProj Ω) ω := structureBaricEquiv ω e he hωe
  have hsd : IsNormalBernsteinWeight (SemidirectBernstein.weightProj Ω) :=
    isNormalBernsteinWeight_of_baricEquiv hω ψ
  obtain ⟨hfour, hΩ⟩ := (isNormalBernsteinWeight_weightProj_iff Ω).mp hsd
  exact ⟨hfour, Ω, ψ, hΩ, fun x => structureBaricEquiv_basisElem ω e he hωe x⟩

end StructureTheorem

/-! ### Morphisms and Isomorphisms Between Semidirect Product Bernstein Algebras -/

section MorphismCompat

variable {k V W : Type*} [Field k]
  [NonUnitalNonAssocCommRing V] [Module k V]
  [NonUnitalNonAssocCommRing W] [Module k W]

/-- Compatibility condition on a pair `(v₀, f) ∈ W × (V →ₗ[k] W)` characterizing baric algebra
morphisms `SemidirectBernstein k V Ω → SemidirectBernstein k W Ω'`. -/
def IsCompatibleBernsteinPair (Ω : Module.End k V) (Ω' : Module.End k W) (v₀ : W)
    (f : V →ₗ[k] W) : Prop :=
  (∀ x y : V, f (x * y) = f x * f y) ∧
    (∀ x : V, f (Ω x) - Ω' (f x) = (2 : k) • (f x * v₀)) ∧
    Ω' v₀ = v₀ - v₀ * v₀

/-- Characterization of `IsCompatibleBernsteinPair`. -/
theorem isCompatibleBernsteinPair_iff (Ω : Module.End k V) (Ω' : Module.End k W) (v₀ : W)
    (f : V →ₗ[k] W) :
    IsCompatibleBernsteinPair Ω Ω' v₀ f ↔
      (∀ x y : V, f (x * y) = f x * f y) ∧
        (∀ x : V, f (Ω x) - Ω' (f x) = (2 : k) • (f x * v₀)) ∧
        Ω' v₀ = v₀ - v₀ * v₀ := by
  rfl

private def linearMapOfBaricHom {Ω : Module.End k V} {Ω' : Module.End k W}
    (ψ : BaricHom (SemidirectBernstein.weightProj Ω) (SemidirectBernstein.weightProj Ω')) :
    V →ₗ[k] W where
  toFun x := (ψ (SemidirectBernstein.basisElem Ω x)).fst
  map_add' x y := by
    have hadd : SemidirectBernstein.basisElem Ω (x + y) =
        SemidirectBernstein.basisElem Ω x + SemidirectBernstein.basisElem Ω y := by
      ext <;> simp
    rw [hadd, ψ.map_add, SemidirectBernstein.fst_add]
  map_smul' c x := by
    have hsmul : SemidirectBernstein.basisElem Ω (c • x) =
        c • SemidirectBernstein.basisElem Ω x := by
      ext <;> simp
    rw [hsmul, ψ.map_smul, SemidirectBernstein.fst_smul, RingHom.id_apply]

private theorem isCompatibleBernsteinPair_of_baricHom [NeZero (2 : k)]
    {Ω : Module.End k V} {Ω' : Module.End k W}
    (ψ : BaricHom (SemidirectBernstein.weightProj Ω) (SemidirectBernstein.weightProj Ω')) :
    IsCompatibleBernsteinPair Ω Ω' (ψ (SemidirectBernstein.distinguishedElem Ω)).fst
      (linearMapOfBaricHom ψ) := by
  have hsnd_basis : ∀ x : V, (ψ (SemidirectBernstein.basisElem Ω x)).snd = 0 := fun x => by
    have h := ψ.map_weight (SemidirectBernstein.basisElem Ω x)
    simpa only [SemidirectBernstein.weightProj_apply, SemidirectBernstein.snd_basisElem] using h
  have hsnd_dist : (ψ (SemidirectBernstein.distinguishedElem Ω)).snd = 1 := by
    have h := ψ.map_weight (SemidirectBernstein.distinguishedElem Ω)
    simpa only [SemidirectBernstein.weightProj_apply,
      SemidirectBernstein.snd_distinguishedElem] using h
  refine ⟨fun x y => ?_, fun x => ?_, ?_⟩
  · have hmul := congrArg SemidirectBernstein.fst
      (ψ.map_mul (SemidirectBernstein.basisElem Ω x) (SemidirectBernstein.basisElem Ω y))
    rw [SemidirectBernstein.basisElem_mul_basisElem, SemidirectBernstein.fst_mul,
      hsnd_basis x, hsnd_basis y] at hmul
    simpa [linearMapOfBaricHom] using hmul
  · have hmul := congrArg SemidirectBernstein.fst
      (ψ.map_mul (SemidirectBernstein.basisElem Ω x) (SemidirectBernstein.distinguishedElem Ω))
    rw [SemidirectBernstein.basisElem_mul_distinguishedElem, SemidirectBernstein.fst_mul,
      hsnd_basis x, hsnd_dist] at hmul
    have hsmul : SemidirectBernstein.basisElem Ω ((2 : k)⁻¹ • Ω x) =
        (2 : k)⁻¹ • SemidirectBernstein.basisElem Ω (Ω x) := by
      ext <;> simp
    rw [hsmul, ψ.map_smul, SemidirectBernstein.fst_smul] at hmul
    simp only [zero_smul, zero_add, one_smul] at hmul
    have hmul2 := congrArg (fun z : W => (2 : k) • z) hmul
    have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
    rw [smul_smul, mul_inv_cancel₀ h2, one_smul, smul_add, smul_smul,
      mul_inv_cancel₀ h2, one_smul] at hmul2
    change (linearMapOfBaricHom ψ) (Ω x) - Ω' ((linearMapOfBaricHom ψ) x) =
      (2 : k) • ((linearMapOfBaricHom ψ) x * (ψ (SemidirectBernstein.distinguishedElem Ω)).fst)
    exact sub_eq_of_eq_add hmul2
  · have hmul := congrArg SemidirectBernstein.fst
      (ψ.map_mul (SemidirectBernstein.distinguishedElem Ω)
        (SemidirectBernstein.distinguishedElem Ω))
    rw [SemidirectBernstein.distinguishedElem_sq, SemidirectBernstein.fst_sq, hsnd_dist,
      one_smul] at hmul
    exact eq_sub_of_add_eq' hmul.symm

private def nonUnitalAlgEquivOfBaricEquiv [NeZero (2 : k)]
    {Ω : Module.End k V} {Ω' : Module.End k W}
    (ψ : BaricEquiv (SemidirectBernstein.weightProj Ω) (SemidirectBernstein.weightProj Ω')) :
    V ≃ₙₐ[k] W :=
  let fLin := linearMapOfBaricHom ψ.toBaricHom
  let hcompat := isCompatibleBernsteinPair_of_baricHom ψ.toBaricHom
  { toFun := fun x => (ψ (SemidirectBernstein.basisElem Ω x)).fst
    invFun := fun y => (ψ.symm (SemidirectBernstein.basisElem Ω' y)).fst
    left_inv := fun x => by
      dsimp only
      have hbasis : ψ (SemidirectBernstein.basisElem Ω x) =
          SemidirectBernstein.basisElem Ω' (ψ (SemidirectBernstein.basisElem Ω x)).fst := by
        ext
        · exact (SemidirectBernstein.fst_basisElem Ω' _).symm
        · have hw := ψ.map_weight (SemidirectBernstein.basisElem Ω x)
          rw [SemidirectBernstein.weightProj_apply, SemidirectBernstein.weightProj_apply,
            SemidirectBernstein.snd_basisElem] at hw
          rw [hw, SemidirectBernstein.snd_basisElem]
      rw [← hbasis, ψ.symm_apply_apply, SemidirectBernstein.fst_basisElem]
    right_inv := fun y => by
      dsimp only
      have hbasis : ψ.symm (SemidirectBernstein.basisElem Ω' y) =
          SemidirectBernstein.basisElem Ω (ψ.symm (SemidirectBernstein.basisElem Ω' y)).fst := by
        ext
        · exact (SemidirectBernstein.fst_basisElem Ω _).symm
        · have hw := ψ.symm.map_weight (SemidirectBernstein.basisElem Ω' y)
          rw [SemidirectBernstein.weightProj_apply, SemidirectBernstein.weightProj_apply,
            SemidirectBernstein.snd_basisElem] at hw
          rw [hw, SemidirectBernstein.snd_basisElem]
      rw [← hbasis, ψ.apply_symm_apply, SemidirectBernstein.fst_basisElem]
    map_mul' := fun x y => by
      have h := hcompat.1 x y
      simpa only [linearMapOfBaricHom, LinearMap.coe_mk, AddHom.coe_mk,
        BaricEquiv.toBaricHom_apply] using h
    map_add' := fun x y => by
      have h := fLin.map_add x y
      simpa only [fLin, linearMapOfBaricHom, LinearMap.coe_mk, AddHom.coe_mk,
        BaricEquiv.toBaricHom_apply] using h
    map_smul' := fun c x => by
      have h := fLin.map_smul c x
      simpa only [fLin, linearMapOfBaricHom, LinearMap.coe_mk, AddHom.coe_mk,
        BaricEquiv.toBaricHom_apply] using h }

private theorem nonUnitalAlgEquivOfBaricEquiv_apply [NeZero (2 : k)]
    {Ω : Module.End k V} {Ω' : Module.End k W}
    (ψ : BaricEquiv (SemidirectBernstein.weightProj Ω) (SemidirectBernstein.weightProj Ω'))
    (x : V) :
    nonUnitalAlgEquivOfBaricEquiv ψ x = (ψ (SemidirectBernstein.basisElem Ω x)).fst := by
  rfl

end MorphismCompat

section Morphisms

variable {k V W : Type*} [Field k]
  [NonUnitalNonAssocCommRing V] [Module k V]
  [NonUnitalNonAssocCommRing W] [Module k W] [IsScalarTower k W W] [SMulCommClass k W W]

/-- The baric algebra morphism `SemidirectBernstein k V Ω → SemidirectBernstein k W Ω'`
associated to a compatible pair `(v₀, f)`, sending `(x, α) ↦ (f x + α • v₀, α)`. -/
def semidirectHomOfPair [NeZero (2 : k)] {Ω : Module.End k V} {Ω' : Module.End k W}
    (v₀ : W) (f : V →ₗ[k] W) (h : IsCompatibleBernsteinPair Ω Ω' v₀ f) :
    BaricHom (SemidirectBernstein.weightProj Ω) (SemidirectBernstein.weightProj Ω') where
  toFun p := ⟨f p.fst + p.snd • v₀, p.snd⟩
  map_zero' := by
    ext
    · simp
    · rfl
  map_add' p q := by
    ext
    · change f (p.fst + q.fst) + (p.snd + q.snd) • v₀ =
        (f p.fst + p.snd • v₀) + (f q.fst + q.snd • v₀)
      rw [map_add, add_smul]
      abel
    · rfl
  map_smul' c p := by
    ext
    · change f (c • p.fst) + (c * p.snd) • v₀ = c • (f p.fst + p.snd • v₀)
      rw [map_smul, smul_add, mul_smul]
    · rfl
  map_mul' p q := by
    rcases h with ⟨hmult, hΩ, hv₀⟩
    have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
    have hΩ' : ∀ x : V, (2 : k)⁻¹ • f (Ω x) = f x * v₀ + (2 : k)⁻¹ • Ω' (f x) := by
      intro x
      have hx : f (Ω x) = (2 : k) • (f x * v₀) + Ω' (f x) :=
        eq_add_of_sub_eq (hΩ x)
      rw [hx, smul_add, smul_smul, inv_mul_cancel₀ h2, one_smul]
    have hv₀' : v₀ = v₀ * v₀ + Ω' v₀ := (eq_sub_iff_add_eq'.mp hv₀).symm
    have hhalf :
        (2 : k)⁻¹ • (p.snd • (q.snd • Ω' v₀)) + (2 : k)⁻¹ • (q.snd • (p.snd • Ω' v₀)) =
          (p.snd * q.snd) • Ω' v₀ := by
      rw [smul_smul p.snd q.snd, smul_smul q.snd p.snd, mul_comm q.snd p.snd,
        ← smul_add, ← two_smul k ((p.snd * q.snd) • Ω' v₀), smul_smul,
        inv_mul_cancel₀ h2, one_smul]
    ext
    · change f (p.fst * q.fst + (2 : k)⁻¹ • (p.snd • Ω q.fst + q.snd • Ω p.fst)) +
          (p.snd * q.snd) • v₀ =
        (f p.fst + p.snd • v₀) * (f q.fst + q.snd • v₀) +
          (2 : k)⁻¹ • (p.snd • Ω' (f q.fst + q.snd • v₀) + q.snd • Ω' (f p.fst + p.snd • v₀))
      have hlhs :
          f (p.fst * q.fst + (2 : k)⁻¹ • (p.snd • Ω q.fst + q.snd • Ω p.fst)) +
              (p.snd * q.snd) • v₀ =
            f p.fst * f q.fst + p.snd • (f q.fst * v₀) + q.snd • (f p.fst * v₀) +
              (2 : k)⁻¹ • (p.snd • Ω' (f q.fst)) + (2 : k)⁻¹ • (q.snd • Ω' (f p.fst)) +
              (p.snd * q.snd) • (v₀ * v₀) + (p.snd * q.snd) • Ω' v₀ := by
        rw [map_add, hmult, map_smul, map_add, map_smul, map_smul, smul_add,
          smul_comm (2 : k)⁻¹ p.snd, smul_comm (2 : k)⁻¹ q.snd, hΩ' q.fst, hΩ' p.fst,
          smul_add, smul_add, smul_comm p.snd (2 : k)⁻¹, smul_comm q.snd (2 : k)⁻¹]
        have hlast : (p.snd * q.snd) • v₀ =
            (p.snd * q.snd) • (v₀ * v₀) + (p.snd * q.snd) • Ω' v₀ := by
          rw [← smul_add, ← hv₀']
        rw [hlast]
        abel
      have hrhs :
          (f p.fst + p.snd • v₀) * (f q.fst + q.snd • v₀) +
              (2 : k)⁻¹ • (p.snd • Ω' (f q.fst + q.snd • v₀) +
                q.snd • Ω' (f p.fst + p.snd • v₀)) =
            f p.fst * f q.fst + p.snd • (f q.fst * v₀) + q.snd • (f p.fst * v₀) +
              (2 : k)⁻¹ • (p.snd • Ω' (f q.fst)) + (2 : k)⁻¹ • (q.snd • Ω' (f p.fst)) +
              (p.snd * q.snd) • (v₀ * v₀) +
              ((2 : k)⁻¹ • (p.snd • (q.snd • Ω' v₀)) +
                (2 : k)⁻¹ • (q.snd • (p.snd • Ω' v₀))) := by
        rw [add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
          mul_smul_comm, smul_smul, mul_comm v₀ (f q.fst)]
        rw [map_add, map_add, map_smul, map_smul, smul_add, smul_add, smul_add, smul_add,
          smul_add]
        abel
      rw [hlhs, hrhs, hhalf]
    · rfl
  map_weight' p := by
    rw [SemidirectBernstein.weightProj_apply, SemidirectBernstein.weightProj_apply]

/-- Evaluating `semidirectHomOfPair v₀ f h` on `p` yields `⟨f p.fst + p.snd • v₀, p.snd⟩`. -/
@[simp, grind =]
theorem semidirectHomOfPair_apply [NeZero (2 : k)] {Ω : Module.End k V} {Ω' : Module.End k W}
    (v₀ : W) (f : V →ₗ[k] W) (h : IsCompatibleBernsteinPair Ω Ω' v₀ f)
    (p : SemidirectBernstein k V Ω) :
    semidirectHomOfPair v₀ f h p = ⟨f p.fst + p.snd • v₀, p.snd⟩ := by
  rfl

/-- The `fst` component of `semidirectHomOfPair v₀ f h p`. -/
theorem fst_semidirectHomOfPair [NeZero (2 : k)] {Ω : Module.End k V} {Ω' : Module.End k W}
    (v₀ : W) (f : V →ₗ[k] W) (h : IsCompatibleBernsteinPair Ω Ω' v₀ f)
    (p : SemidirectBernstein k V Ω) :
    (semidirectHomOfPair v₀ f h p).fst = f p.fst + p.snd • v₀ := by
  rfl

/-- The `snd` component of `semidirectHomOfPair v₀ f h p`. -/
theorem snd_semidirectHomOfPair [NeZero (2 : k)] {Ω : Module.End k V} {Ω' : Module.End k W}
    (v₀ : W) (f : V →ₗ[k] W) (h : IsCompatibleBernsteinPair Ω Ω' v₀ f)
    (p : SemidirectBernstein k V Ω) :
    (semidirectHomOfPair v₀ f h p).snd = p.snd := by
  rfl

/-- Bijection between baric algebra morphisms
`SemidirectBernstein k V Ω → SemidirectBernstein k W Ω'` and compatible pairs
`(v₀, f) ∈ W × (V →ₗ[k] W)`. -/
def baricHomEquivCompatiblePair [NeZero (2 : k)] (Ω : Module.End k V) (Ω' : Module.End k W) :
    BaricHom (SemidirectBernstein.weightProj Ω) (SemidirectBernstein.weightProj Ω') ≃
      {p : W × (V →ₗ[k] W) // IsCompatibleBernsteinPair Ω Ω' p.1 p.2} where
  toFun ψ :=
    ⟨((ψ (SemidirectBernstein.distinguishedElem Ω)).fst, linearMapOfBaricHom ψ),
      isCompatibleBernsteinPair_of_baricHom ψ⟩
  invFun q := semidirectHomOfPair q.1.1 q.1.2 q.2
  left_inv ψ := by
    ext p
    · change (ψ (SemidirectBernstein.basisElem Ω p.fst)).fst +
          p.snd • (ψ (SemidirectBernstein.distinguishedElem Ω)).fst = (ψ p).fst
      conv_rhs => rw [SemidirectBernstein.eq_basisElem_add_smul_distinguishedElem p]
      rw [ψ.map_add, ψ.map_smul, SemidirectBernstein.fst_add, SemidirectBernstein.fst_smul]
    · rw [snd_semidirectHomOfPair]
      have h := ψ.map_weight p
      simpa only [SemidirectBernstein.weightProj_apply] using h.symm
  right_inv q := by
    apply Subtype.ext
    apply Prod.ext
    · change (semidirectHomOfPair q.1.1 q.1.2 q.2 (SemidirectBernstein.distinguishedElem Ω)).fst =
        q.1.1
      simp
    · ext x
      change (semidirectHomOfPair q.1.1 q.1.2 q.2 (SemidirectBernstein.basisElem Ω x)).fst =
        q.1.2 x
      simp

/-- The inverse of `baricHomEquivCompatiblePair` produces `semidirectHomOfPair`. -/
@[simp, grind =]
theorem baricHomEquivCompatiblePair_symm_apply [NeZero (2 : k)]
    (Ω : Module.End k V) (Ω' : Module.End k W)
    (q : {p : W × (V →ₗ[k] W) // IsCompatibleBernsteinPair Ω Ω' p.1 p.2}) :
    (baricHomEquivCompatiblePair Ω Ω').symm q = semidirectHomOfPair q.1.1 q.1.2 q.2 := by
  rfl

/-- The vector component of `baricHomEquivCompatiblePair Ω Ω' ψ` is `(ψ (0, 1)).fst`. -/
@[simp, grind =]
theorem baricHomEquivCompatiblePair_apply_fst [NeZero (2 : k)]
    (Ω : Module.End k V) (Ω' : Module.End k W)
    (ψ : BaricHom (SemidirectBernstein.weightProj Ω) (SemidirectBernstein.weightProj Ω')) :
    (baricHomEquivCompatiblePair Ω Ω' ψ).1.1 =
      (ψ (SemidirectBernstein.distinguishedElem Ω)).fst := by
  rfl

/-- The linear map component of `baricHomEquivCompatiblePair Ω Ω' ψ` sends `x` to `(ψ (x, 0)).fst`.
-/
@[simp, grind =]
theorem baricHomEquivCompatiblePair_apply_snd_apply [NeZero (2 : k)]
    (Ω : Module.End k V) (Ω' : Module.End k W)
    (ψ : BaricHom (SemidirectBernstein.weightProj Ω) (SemidirectBernstein.weightProj Ω'))
    (x : V) :
    (baricHomEquivCompatiblePair Ω Ω' ψ).1.2 x =
      (ψ (SemidirectBernstein.basisElem Ω x)).fst := by
  rfl

/-- A semidirect product baric morphism `semidirectHomOfPair v₀ f h` is bijective if and only if
its linear component `f` is bijective. -/
theorem semidirectHomOfPair_bijective_iff [NeZero (2 : k)]
    {Ω : Module.End k V} {Ω' : Module.End k W}
    (v₀ : W) (f : V →ₗ[k] W) (h : IsCompatibleBernsteinPair Ω Ω' v₀ f) :
    Function.Bijective (semidirectHomOfPair v₀ f h) ↔ Function.Bijective f := by
  constructor
  · rintro ⟨hinj, hsurj⟩
    refine ⟨fun x y hxy => ?_, fun w => ?_⟩
    · have hpair : semidirectHomOfPair v₀ f h ⟨x, 0⟩ = semidirectHomOfPair v₀ f h ⟨y, 0⟩ := by
        simp [hxy]
      exact congrArg SemidirectBernstein.fst (hinj hpair)
    · obtain ⟨p, hp⟩ := hsurj ⟨w, 0⟩
      have hsnd : p.snd = 0 := congrArg SemidirectBernstein.snd hp
      have hfst : f p.fst + p.snd • v₀ = w := congrArg SemidirectBernstein.fst hp
      rw [hsnd, zero_smul, add_zero] at hfst
      exact ⟨p.fst, hfst⟩
  · rintro ⟨hinj, hsurj⟩
    refine ⟨fun p q hpq => ?_, fun q => ?_⟩
    · have hsnd : p.snd = q.snd := by
        simpa only [snd_semidirectHomOfPair] using congrArg SemidirectBernstein.snd hpq
      have hfst : f p.fst + p.snd • v₀ = f q.fst + q.snd • v₀ :=
        congrArg SemidirectBernstein.fst hpq
      rw [hsnd] at hfst
      exact SemidirectBernstein.ext (hinj (add_right_cancel hfst)) hsnd
    · obtain ⟨x, hx⟩ := hsurj (q.fst - q.snd • v₀)
      refine ⟨⟨x, q.snd⟩, ?_⟩
      ext
      · change f x + q.snd • v₀ = q.fst
        rw [hx, sub_add_cancel]
      · rfl

/-- The baric algebra isomorphism `SemidirectBernstein k V Ω ≃ SemidirectBernstein k W Ω'`
associated to an algebra isomorphism `f : V ≃ₙₐ[k] W` and compatible vector `v₀ : W`, with
explicit inverse `(y, α) ↦ (f.symm y - α • f.symm v₀, α)`. -/
def semidirectEquivOfPair [NeZero (2 : k)] {Ω : Module.End k V} {Ω' : Module.End k W}
    (v₀ : W) (f : V ≃ₙₐ[k] W)
    (h1 : ∀ x : V, f (Ω x) - Ω' (f x) = (2 : k) • (f x * v₀))
    (h2 : Ω' v₀ = v₀ - v₀ * v₀) :
    BaricEquiv (SemidirectBernstein.weightProj Ω) (SemidirectBernstein.weightProj Ω') :=
  let fLin : V →ₗ[k] W :=
    { toFun := f
      map_add' := map_add f
      map_smul' := fun c x => by simp }
  let hcomp : IsCompatibleBernsteinPair Ω Ω' v₀ fLin := ⟨fun x y => map_mul f x y, h1, h2⟩
  let φ := semidirectHomOfPair v₀ fLin hcomp
  { toFun := φ
    invFun := fun q => ⟨f.symm q.fst - q.snd • f.symm v₀, q.snd⟩
    left_inv := fun p => by
      ext
      · change f.symm (f p.fst + p.snd • v₀) - p.snd • f.symm v₀ = p.fst
        rw [map_add, map_smul, f.symm_apply_apply, add_sub_cancel_right]
      · rfl
    right_inv := fun q => by
      ext
      · change f (f.symm q.fst - q.snd • f.symm v₀) + q.snd • v₀ = q.fst
        rw [map_sub, map_smul, f.apply_symm_apply, f.apply_symm_apply, sub_add_cancel]
      · rfl
    map_mul' := φ.map_mul
    map_add' := φ.map_add
    map_smul' := φ.map_smul
    map_weight' := φ.map_weight }

/-- Evaluating `semidirectEquivOfPair v₀ f h1 h2` on `p`. -/
@[simp, grind =]
theorem semidirectEquivOfPair_apply [NeZero (2 : k)] {Ω : Module.End k V} {Ω' : Module.End k W}
    (v₀ : W) (f : V ≃ₙₐ[k] W)
    (h1 : ∀ x : V, f (Ω x) - Ω' (f x) = (2 : k) • (f x * v₀))
    (h2 : Ω' v₀ = v₀ - v₀ * v₀) (p : SemidirectBernstein k V Ω) :
    semidirectEquivOfPair v₀ f h1 h2 p = ⟨f p.fst + p.snd • v₀, p.snd⟩ := by
  rfl

/-- Evaluating the inverse of `semidirectEquivOfPair v₀ f h1 h2` on `q`. -/
@[simp, grind =]
theorem semidirectEquivOfPair_symm_apply [NeZero (2 : k)]
    {Ω : Module.End k V} {Ω' : Module.End k W}
    (v₀ : W) (f : V ≃ₙₐ[k] W)
    (h1 : ∀ x : V, f (Ω x) - Ω' (f x) = (2 : k) • (f x * v₀))
    (h2 : Ω' v₀ = v₀ - v₀ * v₀) (q : SemidirectBernstein k W Ω') :
    (semidirectEquivOfPair v₀ f h1 h2).symm q = ⟨f.symm q.fst - q.snd • f.symm v₀, q.snd⟩ := by
  apply EquivLike.injective (semidirectEquivOfPair v₀ f h1 h2)
  rw [BaricEquiv.apply_symm_apply, semidirectEquivOfPair_apply]
  ext
  · rw [map_sub, map_smul, f.apply_symm_apply, f.apply_symm_apply, sub_add_cancel]
  · rfl

/-- Bijection between baric algebra isomorphisms
`SemidirectBernstein k V Ω ≃ SemidirectBernstein k W Ω'` and compatible pairs
`(v₀, f) ∈ W × (V ≃ₙₐ[k] W)`. -/
def baricEquivEquivCompatibleEquiv [NeZero (2 : k)] (Ω : Module.End k V) (Ω' : Module.End k W) :
    BaricEquiv (SemidirectBernstein.weightProj Ω) (SemidirectBernstein.weightProj Ω') ≃
      {p : W × (V ≃ₙₐ[k] W) //
        (∀ x : V, p.2 (Ω x) - Ω' (p.2 x) = (2 : k) • (p.2 x * p.1)) ∧
          Ω' p.1 = p.1 - p.1 * p.1} where
  toFun ψ :=
    let hcompat := isCompatibleBernsteinPair_of_baricHom ψ.toBaricHom
    ⟨((ψ (SemidirectBernstein.distinguishedElem Ω)).fst, nonUnitalAlgEquivOfBaricEquiv ψ),
      ⟨fun x => by
          have h := hcompat.2.1 x
          simpa only [nonUnitalAlgEquivOfBaricEquiv_apply, linearMapOfBaricHom, LinearMap.coe_mk,
            AddHom.coe_mk, BaricEquiv.toBaricHom_apply] using h,
        by
          have h := hcompat.2.2
          simpa only [BaricEquiv.toBaricHom_apply] using h⟩⟩
  invFun q := semidirectEquivOfPair q.1.1 q.1.2 q.2.1 q.2.2
  left_inv ψ := by
    ext p
    · change (ψ (SemidirectBernstein.basisElem Ω p.fst)).fst +
          p.snd • (ψ (SemidirectBernstein.distinguishedElem Ω)).fst = (ψ p).fst
      conv_rhs => rw [SemidirectBernstein.eq_basisElem_add_smul_distinguishedElem p]
      rw [ψ.map_add, ψ.map_smul, SemidirectBernstein.fst_add, SemidirectBernstein.fst_smul]
    · rw [semidirectEquivOfPair_apply]
      have h := ψ.map_weight p
      simpa only [SemidirectBernstein.weightProj_apply] using h.symm
  right_inv q := by
    apply Subtype.ext
    apply Prod.ext
    · change (semidirectEquivOfPair q.1.1 q.1.2 q.2.1 q.2.2
          (SemidirectBernstein.distinguishedElem Ω)).fst = q.1.1
      simp
    · ext x
      change (semidirectEquivOfPair q.1.1 q.1.2 q.2.1 q.2.2
          (SemidirectBernstein.basisElem Ω x)).fst = q.1.2 x
      simp

/-- The inverse of `baricEquivEquivCompatibleEquiv` produces `semidirectEquivOfPair`. -/
@[simp, grind =]
theorem baricEquivEquivCompatibleEquiv_symm_apply [NeZero (2 : k)]
    (Ω : Module.End k V) (Ω' : Module.End k W)
    (q : {p : W × (V ≃ₙₐ[k] W) //
      (∀ x : V, p.2 (Ω x) - Ω' (p.2 x) = (2 : k) • (p.2 x * p.1)) ∧
        Ω' p.1 = p.1 - p.1 * p.1}) :
    (baricEquivEquivCompatibleEquiv Ω Ω').symm q =
      semidirectEquivOfPair q.1.1 q.1.2 q.2.1 q.2.2 := by
  rfl

/-- The vector component of `baricEquivEquivCompatibleEquiv Ω Ω' ψ` is `(ψ (0, 1)).fst`. -/
@[simp, grind =]
theorem baricEquivEquivCompatibleEquiv_apply_fst [NeZero (2 : k)]
    (Ω : Module.End k V) (Ω' : Module.End k W)
    (ψ : BaricEquiv (SemidirectBernstein.weightProj Ω) (SemidirectBernstein.weightProj Ω')) :
    (baricEquivEquivCompatibleEquiv Ω Ω' ψ).1.1 =
      (ψ (SemidirectBernstein.distinguishedElem Ω)).fst := by
  rfl

/-- The algebra isomorphism component of `baricEquivEquivCompatibleEquiv Ω Ω' ψ` sends `x` to
`(ψ (x, 0)).fst`. -/
@[simp, grind =]
theorem baricEquivEquivCompatibleEquiv_apply_snd_apply [NeZero (2 : k)]
    (Ω : Module.End k V) (Ω' : Module.End k W)
    (ψ : BaricEquiv (SemidirectBernstein.weightProj Ω) (SemidirectBernstein.weightProj Ω'))
    (x : V) :
    (baricEquivEquivCompatibleEquiv Ω Ω' ψ).1.2 x =
      (ψ (SemidirectBernstein.basisElem Ω x)).fst := by
  rfl

end Morphisms

end Papers.arxiv_2203_13627
