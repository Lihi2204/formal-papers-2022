module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiwang Cao, Gaojun Luo, "Fractional revival
   on abelian Cayley graphs", arXiv:2208.05107 (v1), https://arxiv.org/abs/2208.05107. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2208_05107.PrimePowerRamanujan

import Mathlib.Analysis.Real.Pi.Irrational

/-!
# Single Prime-Power Ramanujan-Sum Constructions and Worked Examples

This module formalizes the single prime-power Ramanujan-sum family (`\label{thm-1.6}`), worked
examples (`\label{exam-2}` and the order-6 boundary example), and the Remark 3 even-order
witnesses from Section 2 (`main.tex:501-637` and `main.tex:715-717`) of Xiwang Cao and Gaojun Luo,
*"Fractional revival on abelian Cayley graphs"*, `arXiv:2208.05107v1`, proved under standard Lean
axioms on canonical `Mathlib` and `PaperLib` carriers.

Prime-power Ramanujan sums and modular spectral helpers live in
`Papers.arxiv_2208_05107.PrimePowerRamanujan`, while the multi-prime-power direct-product family
(`\label{thm-2.8}`) lives in `Papers.arxiv_2208_05107.MultiPrimeConstructions`.

## Main declarations

- **Single prime-power product family (`\label{thm-1.6}`)**: `prop27Set`, `prop27Set_def`,
  `mem_prop27Set_iff`, `instDecidableMemProp27Set`, `neg_prop27Set`, `zero_notMem_prop27Set`,
  `cayleyDeg_prop27Set`, `connected_addCayley_prop27Set`, `prop27AddChar`, `prop27AddChar_def`,
  `prop27AddChar_apply`, `prop27AddChar_surjective`, `addCayleyAdjEig_prop27Set`,
  `isIntegral_addCayley_prop27Set`, `spectralGcd_prop27Set`,
  `prop27_hasProperFractionalRevivalAt`, `prop27_hasProperFractionalRevival`.
- **Order-18 worked example (`\label{exam-2}`)**: `example28Set`, `example28Set_def`,
  `mem_example28Set_iff`, `instDecidableMemExample28Set`, `example28EquivProp27`,
  `connected_addCayley_example28Set`, `addCayleyAdjEig_example28Set`,
  `isIntegral_addCayley_example28Set`, `spectralGcd_example28Set`,
  `example28_hasProperFractionalRevivalAt`, `quantumWalk_example28Set_two_pi_div_three`,
  `not_hasFractionalRevivalAt_example28Set_real_offDiag`.
- **Order-6 boundary example (`main.tex:615-637`), Remark 1 & Remark 3(1)**: `example29Set`,
  `example29Set_def`, `mem_example29Set_iff`, `instDecidableMemExample29Set`,
  `example29EquivProp27`, `connected_addCayley_example29Set`, `addCayleyAdjEig_example29Set`,
  `isIntegral_addCayley_example29Set`, `spectralGcd_example29Set`,
  `example29_hasProperFractionalRevivalAt`, `example29_hasProperFractionalRevival`,
  `example29_singlyEven_witness`, `not_rat_phase_of_example29`.
- **Remark 3(2) even-order existence**:
  `exists_connected_addCayley_hasProperFractionalRevival_of_even_of_odd_prime_sq_dvd`.

## Source correspondence & errata

Corresponds to `main.tex` (`arXiv:2208.05107v1`), lines 501–637
and Remark 3 (`main.tex:715-717`). In Remark 1 (`main.tex:392-402`), the phase `θ` in
`e^{i θ} (α₀, β₀)` satisfies `θ / π ∈ ℚ` rather than `θ ∈ ℚ`, as witnessed by
`not_rat_phase_of_example29` alongside `example29_hasProperFractionalRevivalAt`. In Example 2.8
(`\label{exam-2}`, `main.tex:597-610`), line 593 states `$(\cos(2\pi/3), i\sin(2\pi/3))$`, whereas
the displayed matrix omits `$i$` on off-diagonal entries (`$(-1/2, \sqrt{3}/2)$`); orthogonality
excludes real off-diagonal entries alongside `$\alpha = -1/2$`
(`not_hasFractionalRevivalAt_example28Set_real_offDiag`). See `README.md#formalization-notes`.
-/

public section

open scoped Matrix Pointwise

namespace Papers.arxiv_2208_05107

private def addCayleyIsoOfAddEquiv {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    {S₁ : Set G₁} {S₂ : Set G₂} (e : G₁ ≃+ G₂) (he : ∀ g, g ∈ S₁ ↔ e g ∈ S₂)
    (hSymm₂ : -S₂ = S₂) (h0₂ : (0 : G₂) ∉ S₂) :
    SimpleGraph.addCayley S₁ ≃g SimpleGraph.addCayley S₂ where
  toEquiv := e.toEquiv
  map_rel_iff' {u v} := by
    have hSymm₁ : -S₁ = S₁ := neg_set_eq_self_of_mem fun g hg ↦ by
      rw [he, map_neg]; change e g ∈ -S₂; rw [hSymm₂]; exact (he g).mp hg
    have h0₁ : (0 : G₁) ∉ S₁ := by rw [he, map_zero]; exact h0₂
    rw [SimpleGraph.addCayley_adj_iff_sub_mem_addCayleyAdjSet,
      SimpleGraph.addCayley_adj_iff_sub_mem_addCayleyAdjSet,
      SimpleGraph.addCayleyAdjSet_eq_of_neg_eq hSymm₁ h0₁,
      SimpleGraph.addCayleyAdjSet_eq_of_neg_eq hSymm₂ h0₂]
    change e v - e u ∈ S₂ ↔ v - u ∈ S₁
    rw [← map_sub e v u]; exact (he (v - u)).symm

/-! ### 1. Single Prime-Power Product Family -/

section Prop27Family

/-- The connection set `{(0, ℓ, h) | gcd(ℓ, p) = 1 ∧ 1 ≤ ℓ} ∪ {(1, 0, 0)}` inside
`ZMod 2 × ZMod (p ^ r) × H`. -/
def prop27Set (p r : ℕ) (H : Type*) [Zero H] : Set (ZMod 2 × ZMod (p ^ r) × H) :=
  {g | (g.1 = 0 ∧ g.2.1.val.Coprime p ∧ 1 ≤ g.2.1.val) ∨ g = (1, 0, 0)}

theorem prop27Set_def (p r : ℕ) (H : Type*) [Zero H] :
    prop27Set p r H =
      {g : ZMod 2 × ZMod (p ^ r) × H |
        (g.1 = 0 ∧ g.2.1.val.Coprime p ∧ 1 ≤ g.2.1.val) ∨ g = (1, 0, 0)} := by rfl

@[simp, grind =]
theorem mem_prop27Set_iff (p r : ℕ) {H : Type*} [Zero H] (g : ZMod 2 × ZMod (p ^ r) × H) :
    g ∈ prop27Set p r H ↔
      (g.1 = 0 ∧ g.2.1.val.Coprime p ∧ 1 ≤ g.2.1.val) ∨ g = (1, 0, 0) := by rfl

/-- Decidable membership in `prop27Set p r H` when `H` has decidable equality. -/
instance instDecidableMemProp27Set (p r : ℕ) (H : Type*) [Zero H] [DecidableEq H] :
    DecidablePred (· ∈ prop27Set p r H) :=
  fun g ↦ decidable_of_iff _ (mem_prop27Set_iff p r g).symm

/-- For prime `p` and `1 ≤ r`, `prop27Set p r H` is symmetric under negation. -/
theorem neg_prop27Set {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (H : Type*) [AddCommGroup H] :
    -prop27Set p r H = prop27Set p r H := by
  let _ : NeZero (p ^ r) := ⟨(pow_pos hp.pos r).ne'⟩
  refine neg_set_eq_self_of_mem fun ⟨x, y, z⟩ hg ↦ ?_
  rw [mem_prop27Set_iff] at hg ⊢
  rcases hg with ⟨rfl, hcop, hle⟩ | heq
  · exact Or.inl ⟨by simp, (coprime_prime_and_one_le_iff_isUnit hp hr (-y)).mpr
      ((coprime_prime_and_one_le_iff_isUnit hp hr y).mp ⟨hcop, hle⟩).neg⟩
  · rcases Prod.mk.inj heq with ⟨rfl, hyz⟩; rcases Prod.mk.inj hyz with ⟨rfl, rfl⟩
    exact Or.inr (Prod.ext (show (-1 : ZMod 2) = 1 by decide) (Prod.ext neg_zero neg_zero))

/-- Zero never belongs to `prop27Set p r H`. -/
theorem zero_notMem_prop27Set (p r : ℕ) (H : Type*) [Zero H] :
    (0 : ZMod 2 × ZMod (p ^ r) × H) ∉ prop27Set p r H := by
  rw [mem_prop27Set_iff]
  rintro (⟨-, -, hle⟩ | heq)
  · simp at hle
  · exact (by decide : (0 : ZMod 2) ≠ 1) (congrArg Prod.fst heq)

private noncomputable def prop27Finset (p r : ℕ) [NeZero (p ^ r)] (H : Type*) [Zero H]
    [Fintype H] : Finset (ZMod 2 × ZMod (p ^ r) × H) := by
  classical
  exact (({0} : Finset (ZMod 2)) ×ˢ
    ((Finset.univ.filter (IsUnit : ZMod (p ^ r) → Prop)) ×ˢ (Finset.univ : Finset H))) ∪
    {(1, 0, 0)}

private lemma coe_prop27Finset {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) [NeZero (p ^ r)]
    (H : Type*) [Zero H] [Fintype H] :
    (prop27Finset p r H : Set (ZMod 2 × ZMod (p ^ r) × H)) = prop27Set p r H := by
  classical
  ext ⟨x, y, z⟩
  simp only [prop27Finset, Finset.mem_coe, Finset.mem_union, Finset.mem_product,
    Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
    mem_prop27Set_iff, coprime_prime_and_one_le_iff_isUnit hp hr y]

private lemma prop27Finset_symm_and_zero {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) [NeZero (p ^ r)]
    (H : Type*) [AddCommGroup H] [Fintype H] :
    (∀ s ∈ prop27Finset p r H, -s ∈ prop27Finset p r H) ∧
      (0 : ZMod 2 × ZMod (p ^ r) × H) ∉ prop27Finset p r H := by
  have hcoe := coe_prop27Finset hp hr H
  refine ⟨fun s hs ↦ ?_, fun h0 ↦ ?_⟩
  · rw [← Finset.mem_coe, hcoe] at hs ⊢
    rw [← neg_prop27Set hp hr H]; exact Set.neg_mem_neg.mpr hs
  · rw [← Finset.mem_coe, hcoe] at h0; exact zero_notMem_prop27Set p r H h0

/-- Effective Cayley degree of `prop27Set p r H`:
`cayleyDeg (prop27Set p r H) = p ^ (r - 1) * (p - 1) * Fintype.card H + 1`. -/
theorem cayleyDeg_prop27Set {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) [NeZero (p ^ r)] (H : Type*)
    [AddCommGroup H] [Fintype H] :
    cayleyDeg (prop27Set p r H) = p ^ (r - 1) * (p - 1) * Fintype.card H + 1 := by
  classical
  obtain ⟨hTsymm, hT0⟩ := prop27Finset_symm_and_zero hp hr H
  rw [← coe_prop27Finset hp hr H, cayleyDeg_finset hTsymm hT0]
  dsimp only [prop27Finset]
  rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr (by simp)),
    Finset.card_product, Finset.card_product, Finset.card_singleton, Finset.card_singleton,
    Finset.card_univ, one_mul]
  convert congrArg (· * Fintype.card H + 1) (card_filter_isUnit_zmod_prime_pow hp hr)

/-- The Cayley graph `SimpleGraph.addCayley (prop27Set p r H)` is connected for every prime `p`,
`1 ≤ r`, and abelian group `H`. -/
theorem connected_addCayley_prop27Set {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (H : Type*)
    [AddCommGroup H] :
    (SimpleGraph.addCayley (prop27Set p r H)).Connected := by
  have hpr2 : 2 ≤ p ^ r := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  let _ : NeZero (p ^ r) := ⟨by omega⟩
  have h1_ne : (1 : ZMod (p ^ r)) ≠ 0 := by
    simpa using natCast_zmod_ne_zero (N := p ^ r) zero_lt_one (by omega)
  refine connected_addCayley_of_reachableAddSubgroup_eq_top fun ⟨x, y, z⟩ ↦ ?_
  set K := reachableAddSubgroup (prop27Set p r H)
  have hu (w : H) : ((0 : ZMod 2), (1 : ZMod (p ^ r)), w) ∈ K := mem_reachableAddSubgroup_of_mem
    (Or.inl ⟨rfl, (coprime_prime_and_one_le_iff_isUnit hp hr 1).mpr isUnit_one⟩)
    (fun h ↦ h1_ne (congrArg (fun g ↦ g.2.1) h))
  have hum1 : ((0 : ZMod 2), (-1 : ZMod (p ^ r)), (0 : H)) ∈ K := mem_reachableAddSubgroup_of_mem
    (Or.inl ⟨rfl, (coprime_prime_and_one_le_iff_isUnit hp hr (-1)).mpr isUnit_one.neg⟩)
    (fun h ↦ neg_ne_zero.mpr h1_ne (congrArg (fun g ↦ g.2.1) h))
  have hx1 : ((1 : ZMod 2), (0 : ZMod (p ^ r)), (0 : H)) ∈ K := mem_reachableAddSubgroup_of_mem
    (Or.inr rfl) (fun h ↦ (by decide : (1 : ZMod 2) ≠ 0) (congrArg Prod.fst h))
  have hz : ((0 : ZMod 2), (0 : ZMod (p ^ r)), z) ∈ K := by simpa using K.add_mem (hu z) hum1
  have hy : ((0 : ZMod 2), y, (0 : H)) ∈ K := by
    simpa [ZMod.natCast_zmod_val] using K.nsmul_mem (hu 0) y.val
  have hx : (x, (0 : ZMod (p ^ r)), (0 : H)) ∈ K := by
    simpa [ZMod.natCast_zmod_val] using K.nsmul_mem hx1 x.val
  simpa using K.add_mem (K.add_mem hx hy) hz

/-- Product additive character `(x, y, z) ↦ e₂(u * x) * e_{p^r}(v * y) * ψ(z)` on
`ZMod 2 × ZMod (p ^ r) × H`. -/
noncomputable def prop27AddChar {p r : ℕ} [NeZero (p ^ r)] {H : Type*} [AddCommGroup H]
    (u : ZMod 2) (v : ZMod (p ^ r)) (ψ : AddChar H ℂ) :
    AddChar (ZMod 2 × ZMod (p ^ r) × H) ℂ where
  toFun g := ZMod.stdAddChar (u * g.1) * ZMod.stdAddChar (v * g.2.1) * ψ g.2.2
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    simp only [Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]; ring

theorem prop27AddChar_def {p r : ℕ} [NeZero (p ^ r)] {H : Type*} [AddCommGroup H]
    (u : ZMod 2) (v : ZMod (p ^ r)) (ψ : AddChar H ℂ) :
    (prop27AddChar u v ψ : ZMod 2 × ZMod (p ^ r) × H → ℂ) =
      fun g ↦ ZMod.stdAddChar (u * g.1) * ZMod.stdAddChar (v * g.2.1) * ψ g.2.2 := by rfl

@[simp, grind =]
theorem prop27AddChar_apply {p r : ℕ} [NeZero (p ^ r)] {H : Type*} [AddCommGroup H]
    (u : ZMod 2) (v : ZMod (p ^ r)) (ψ : AddChar H ℂ) (g : ZMod 2 × ZMod (p ^ r) × H) :
    prop27AddChar u v ψ g =
      ZMod.stdAddChar (u * g.1) * ZMod.stdAddChar (v * g.2.1) * ψ g.2.2 := by rfl

/-- Every complex additive character on `ZMod 2 × ZMod (p ^ r) × H` has the form
`prop27AddChar u v ψ`. -/
theorem prop27AddChar_surjective {p r : ℕ} [NeZero (p ^ r)] {H : Type*} [AddCommGroup H]
    (χ : AddChar (ZMod 2 × ZMod (p ^ r) × H) ℂ) :
    ∃ (u : ZMod 2) (v : ZMod (p ^ r)) (ψ : AddChar H ℂ), prop27AddChar u v ψ = χ := by
  let χ₁ : AddChar (ZMod 2) ℂ := ⟨fun x ↦ χ (x, 0, 0), χ.map_zero_eq_one, fun a b ↦ by
    rw [show (a + b, (0 : ZMod (p ^ r)), (0 : H)) = (a, 0, 0) + (b, 0, 0) by simp,
      χ.map_add_eq_mul]⟩
  let χ₂ : AddChar (ZMod (p ^ r)) ℂ := ⟨fun y ↦ χ (0, y, 0), χ.map_zero_eq_one, fun a b ↦ by
    rw [show ((0 : ZMod 2), a + b, (0 : H)) = (0, a, 0) + (0, b, 0) by simp,
      χ.map_add_eq_mul]⟩
  let ψ : AddChar H ℂ := ⟨fun z ↦ χ (0, 0, z), χ.map_zero_eq_one, fun a b ↦ by
    rw [show ((0 : ZMod 2), (0 : ZMod (p ^ r)), a + b) = (0, 0, a) + (0, 0, b) by simp,
      χ.map_add_eq_mul]⟩
  refine ⟨(ZMod.stdAddCharEquiv 2).symm χ₁, (ZMod.stdAddCharEquiv (p ^ r)).symm χ₂, ψ, ?_⟩
  ext ⟨x, y, z⟩
  rw [prop27AddChar_apply, zmod_stdAddCharEquiv_symm_mul χ₁ x,
    zmod_stdAddCharEquiv_symm_mul χ₂ y, show ψ z = χ (0, 0, z) from rfl,
    show ((x, y, z) : ZMod 2 × ZMod (p ^ r) × H) = (x, 0, 0) + (0, y, 0) + (0, 0, z) by simp,
    χ.map_add_eq_mul, χ.map_add_eq_mul]
  rfl

/-- Exact adjacency eigenvalue formula for `SimpleGraph.addCayley (prop27Set p r H)` at every
product character `prop27AddChar u v ψ`. -/
theorem addCayleyAdjEig_prop27Set {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) [NeZero (p ^ r)]
    {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq (AddChar H ℂ)]
    (u : ZMod 2) (v : ZMod (p ^ r)) (ψ : AddChar H ℂ) :
    SimpleGraph.addCayleyAdjEig (prop27Set p r H) (prop27AddChar u v ψ) =
      (-1 : ℝ) ^ u.val +
        if ψ = 0 then
          if v = 0 then ((p ^ (r - 1) * (p - 1) * Fintype.card H : ℕ) : ℝ)
          else if padicValNat p v.val = r - 1 then
            -(((p ^ (r - 1) * Fintype.card H : ℕ) : ℝ))
          else 0
        else 0 := by
  classical
  apply Complex.ofReal_injective
  obtain ⟨hTsymm, hT0⟩ := prop27Finset_symm_and_zero hp hr H
  rw [← coe_prop27Finset hp hr H, SimpleGraph.ofReal_addCayleyAdjEig_finset hTsymm hT0]
  dsimp only [prop27Finset]
  rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr (by simp)), Finset.sum_singleton,
    Finset.sum_product, Finset.sum_singleton, Finset.sum_product]
  have hmain : (∑ y ∈ Finset.univ.filter (IsUnit : ZMod (p ^ r) → Prop),
      ∑ z : H, prop27AddChar u v ψ (0, y, z)) =
      ZMod.ramanujanSum (p ^ r) v * ∑ z : H, ψ z := by
    rw [ZMod.ramanujanSum_eq_sum_ite_isUnit, ← Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ ↦ by simp [prop27AddChar_apply]
  have h100 : prop27AddChar u v ψ (1, 0, 0) = (-1 : ℂ) ^ u.val := by
    simp [prop27AddChar_apply, stdAddChar_zmodTwo]
  have hlhs : (∑ y ∈ Finset.univ.filter (IsUnit : ZMod (p ^ r) → Prop),
        ∑ z : H, prop27AddChar u v ψ (0, y, z)) + prop27AddChar u v ψ (1, 0, 0) =
      ZMod.ramanujanSum (p ^ r) v * ∑ z : H, ψ z + (-1 : ℂ) ^ u.val := by rw [hmain, h100]
  rw [hlhs, AddChar.sum_eq_ite, ramanujanSum_prime_pow_padicValNat hp hr v]
  by_cases hψ : ψ = 0
  · by_cases hv : v = 0
    · simp [hψ, hv]; ring
    · by_cases hpad : padicValNat p v.val = r - 1
      · simp [hψ, hv, hpad]; ring
      · simp [hψ, hv, hpad]
  · simp [hψ]

private lemma prop27_mod_eig {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) [NeZero (p ^ r)] {H : Type*}
    [AddCommGroup H] [Fintype H] :
    (∀ χ ∈ charSet0 ((1 : ZMod 2), (0 : ZMod (p ^ r)), (0 : H)),
      ∃ k : ℤ, ((1 + ((p ^ (r - 1) * Fintype.card H : ℕ) : ℤ) * k : ℤ) : ℝ) =
        SimpleGraph.addCayleyAdjEig (prop27Set p r H) χ) ∧
    (∀ χ ∈ charSet1 ((1 : ZMod 2), (0 : ZMod (p ^ r)), (0 : H)),
      ∃ k : ℤ, ((-1 + ((p ^ (r - 1) * Fintype.card H : ℕ) : ℤ) * k : ℤ) : ℝ) =
        SimpleGraph.addCayleyAdjEig (prop27Set p r H) χ) := by
  classical
  set M : ℕ := p ^ (r - 1) * Fintype.card H
  have hfac (u : ZMod 2) (v : ZMod (p ^ r)) (ψ : AddChar H ℂ) :
      ∃ k : ℤ, SimpleGraph.addCayleyAdjEig (prop27Set p r H) (prop27AddChar u v ψ) =
        (-1 : ℝ) ^ u.val + ((M : ℤ) : ℝ) * (k : ℝ) := by
    rw [addCayleyAdjEig_prop27Set hp hr u v ψ]
    by_cases hψ : ψ = 0
    · by_cases hv : v = 0
      · exact ⟨(p - 1 : ℕ), by simp [hψ, hv, M]; ring⟩
      · by_cases hpad : padicValNat p v.val = r - 1
        · exact ⟨-1, by simp [hψ, hv, hpad, M]⟩
        · exact ⟨0, by simp [hψ, hv, hpad]⟩
    · exact ⟨0, by simp [hψ]⟩
  refine ⟨fun χ hχ ↦ ?_, fun χ hχ ↦ ?_⟩
  · obtain ⟨u, v, ψ, rfl⟩ := prop27AddChar_surjective χ
    have h1 := (mem_charSet0_iff _ _).mp hχ
    simp only [prop27AddChar_apply, mul_one, mul_zero, ZMod.stdAddChar.map_zero_eq_one,
      AddChar.map_zero_eq_one, stdAddChar_zmodTwo] at h1
    rcases eq_zero_of_neg_one_pow_zmod2 h1 with rfl
    obtain ⟨k, hk⟩ := hfac 0 v ψ; exact ⟨k, by rw [hk]; simp⟩
  · obtain ⟨u, v, ψ, rfl⟩ := prop27AddChar_surjective χ
    have hm1 := (mem_charSet1_iff _ _).mp hχ
    simp only [prop27AddChar_apply, mul_one, mul_zero, ZMod.stdAddChar.map_zero_eq_one,
      AddChar.map_zero_eq_one, stdAddChar_zmodTwo] at hm1
    rcases eq_one_of_neg_one_pow_zmod2 hm1 with rfl
    obtain ⟨k, hk⟩ := hfac 1 v ψ
    exact ⟨k, by rw [hk, show (1 : ZMod 2).val = 1 by decide]; simp⟩

/-- The Cayley graph `SimpleGraph.addCayley (prop27Set p r H)` is integral for every
prime `p`, `1 ≤ r`, and finite abelian group `H`. -/
theorem isIntegral_addCayley_prop27Set {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    [NeZero (p ^ r)] (H : Type*) [AddCommGroup H] [Fintype H] [DecidableEq H] :
    (SimpleGraph.addCayley (prop27Set p r H)).IsIntegral :=
  isIntegral_of_mod_eig
    (Prod.ext (show 2 • (1 : ZMod 2) = 0 by decide) (Prod.ext (nsmul_zero 2) (nsmul_zero 2)))
    (prop27_mod_eig hp hr (H := H)).1 (prop27_mod_eig hp hr (H := H)).2

/-- Whenever `p ^ (r - 1) * Fintype.card H ≠ 1`, the spectral GCD of `prop27Set p r H` with
respect to `(1, 0, 0)` equals `p ^ (r - 1) * Fintype.card H`. -/
theorem spectralGcd_prop27Set {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) [NeZero (p ^ r)] (H : Type*)
    [AddCommGroup H] [Fintype H] (hM1 : p ^ (r - 1) * Fintype.card H ≠ 1) :
    spectralGcd (prop27Set p r H) (1, 0, 0) = p ^ (r - 1) * Fintype.card H := by
  classical
  set M : ℕ := p ^ (r - 1) * Fintype.card H
  set a : ZMod 2 × ZMod (p ^ r) × H := (1, 0, 0)
  obtain ⟨he0, he1⟩ := prop27_mod_eig hp hr (H := H)
  have hdeg : (cayleyDeg (prop27Set p r H) : ℤ) = 1 + (M : ℤ) * ((p - 1 : ℕ) : ℤ) := by
    rw [cayleyDeg_prop27Set hp hr H]; dsimp only [M]; push_cast; ring
  refine Nat.dvd_antisymm ?_ (dvd_spectralGcd_of_mod_eig hdeg he0 he1)
  have hv_lt : p ^ (r - 1) < p ^ r := by
    rw [← show p ^ (r - 1) * p = p ^ r by rw [← pow_succ, Nat.sub_add_cancel hr]]
    exact lt_mul_of_one_lt_right (pow_pos hp.pos _) hp.one_lt
  let v₀ : ZMod (p ^ r) := (p ^ (r - 1) : ℕ)
  have hv₀_val : v₀.val = p ^ (r - 1) := ZMod.val_natCast_of_lt hv_lt
  have hv₀_ne : v₀ ≠ 0 := natCast_zmod_ne_zero (pow_pos hp.pos _) hv_lt
  have hv₀_pad : padicValNat p v₀.val = r - 1 :=
    (dvd_prime_pow_pred_val_iff_padicValNat hp hr hv₀_ne).mp (hv₀_val ▸ dvd_rfl)
  have hχ_a_eig : intCayleyEig (prop27Set p r H) (prop27AddChar 0 v₀ 0) = 1 - (M : ℤ) := by
    refine intCayleyEig_eq_of_coe_eq ?_
    rw [addCayleyAdjEig_prop27Set hp hr 0 v₀ 0]; simp [hv₀_ne, hv₀_pad, M]; ring
  have hdvd_Mp : spectralGcd (prop27Set p r H) a ∣ M * p :=
    spectralGcd_dvd_deg_sub_of_mem (χ := prop27AddChar 0 v₀ 0) (by simp [a]) (n := M * p) (by
      rw [hdeg, hχ_a_eig, show ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 by have := hp.pos; omega]
      push_cast; ring)
  have hex_one : ∃ χ_b ∈ charFinset0 a, intCayleyEig (prop27Set p r H) χ_b = 1 := by
    by_cases hr2 : 2 ≤ r
    · have h1_lt : 1 < p ^ (r - 1) := one_lt_pow₀ hp.one_lt (by omega)
      have hv₁_ne : (1 : ZMod (p ^ r)) ≠ 0 := by
        simpa using natCast_zmod_ne_zero zero_lt_one (lt_trans h1_lt hv_lt)
      have hv₁_npad : padicValNat p (1 : ZMod (p ^ r)).val ≠ r - 1 := by
        refine mt (dvd_prime_pow_pred_val_iff_padicValNat hp hr hv₁_ne).mpr ?_
        rw [@ZMod.val_one (p ^ r) ⟨lt_trans h1_lt hv_lt⟩]
        exact Nat.not_dvd_of_pos_of_lt zero_lt_one h1_lt
      refine ⟨prop27AddChar 0 1 0, by simp [a], intCayleyEig_eq_of_coe_eq ?_⟩
      rw [addCayleyAdjEig_prop27Set hp hr 0 1 0]; simp [hv₁_ne, hv₁_npad]
    · have hr1 : r = 1 := by omega
      have hcard_ne1 : Fintype.card H ≠ 1 := fun hc1 ↦ hM1 (by simp [M, hr1, hc1])
      have hcard_gt1 : 1 < Fintype.card (AddChar H ℂ) := by
        rw [AddChar.card_eq]; have := Fintype.card_pos (α := H); omega
      obtain ⟨ψ, -, hψ_ne⟩ := Finset.exists_mem_ne hcard_gt1 (0 : AddChar H ℂ)
      refine ⟨prop27AddChar 0 0 ψ, by simp [a], intCayleyEig_eq_of_coe_eq ?_⟩
      rw [addCayleyAdjEig_prop27Set hp hr 0 0 ψ]; simp [hψ_ne]
  obtain ⟨χ_b, hχ_b_mem, hχ_b_eig⟩ := hex_one
  have hdvd_Mp1 : spectralGcd (prop27Set p r H) a ∣ M * (p - 1) :=
    spectralGcd_dvd_deg_sub_of_mem hχ_b_mem (n := M * (p - 1))
      (by rw [hdeg, hχ_b_eig]; push_cast; ring)
  have hcop : Nat.Coprime p (p - 1) := by
    have := hp.two_le; rw [show p = (p - 1) + 1 by omega]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  rw [← show Nat.gcd (M * p) (M * (p - 1)) = M by rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]]
  exact Nat.dvd_gcd hdvd_Mp hdvd_Mp1

/-- When `p ^ (r - 1) * Fintype.card H ∉ {1, 2, 4}`, `SimpleGraph.addCayley (prop27Set p r H)`
exhibits proper fractional revival between `(x, y, z)` and `(x + 1, y, z)` at time
`t = 2 * π / (p ^ (r - 1) * Fintype.card H)`. -/
theorem prop27_hasProperFractionalRevivalAt {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    [NeZero (p ^ r)] {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (h1 : p ^ (r - 1) * Fintype.card H ≠ 1)
    (h2 : p ^ (r - 1) * Fintype.card H ≠ 2)
    (h4 : p ^ (r - 1) * Fintype.card H ≠ 4)
    (x : ZMod 2) (y : ZMod (p ^ r)) (z : H) :
    HasProperFractionalRevivalAt (SimpleGraph.addCayley (prop27Set p r H))
      (Complex.cos (2 * Real.pi / ((p ^ (r - 1) * Fintype.card H : ℕ) : ℝ)))
      (Complex.I * Complex.sin (2 * Real.pi / ((p ^ (r - 1) * Fintype.card H : ℕ) : ℝ)))
      (x, y, z) (x + 1, y, z)
      (2 * Real.pi / ((p ^ (r - 1) * Fintype.card H : ℕ) : ℝ)) := by
  have ha : addOrderOf ((1 : ZMod 2), (0 : ZMod (p ^ r)), (0 : H)) = 2 :=
    addOrderOf_eq_two_iff.mpr
      ⟨fun h ↦ (by decide : (1 : ZMod 2) ≠ 0) (congrArg Prod.fst h),
        Prod.ext (show 2 • (1 : ZMod 2) = 0 by decide) (Prod.ext (nsmul_zero 2) (nsmul_zero 2))⟩
  have h0 : p ^ (r - 1) * Fintype.card H ≠ 0 :=
    (Nat.mul_pos (pow_pos hp.pos _) Fintype.card_pos).ne'
  obtain ⟨he0, he1⟩ := prop27_mod_eig hp hr (H := H)
  simpa using hasProperFractionalRevivalAt_of_mod_eig ha h0 h1 h2 h4 he0 he1 (x, y, z)

/-- Existence of proper fractional revival between `(x, y, z)` and `(x + 1, y, z)` on
`SimpleGraph.addCayley (prop27Set p r H)` when `p ^ (r - 1) * Fintype.card H ∉ {1, 2, 4}`. -/
theorem prop27_hasProperFractionalRevival {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    [NeZero (p ^ r)] {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (h1 : p ^ (r - 1) * Fintype.card H ≠ 1)
    (h2 : p ^ (r - 1) * Fintype.card H ≠ 2)
    (h4 : p ^ (r - 1) * Fintype.card H ≠ 4)
    (x : ZMod 2) (y : ZMod (p ^ r)) (z : H) :
    HasProperFractionalRevival (SimpleGraph.addCayley (prop27Set p r H))
      (x, y, z) (x + 1, y, z) := by
  rw [hasProperFractionalRevival_def]
  have hMpos : (0 : ℝ) < ((p ^ (r - 1) * Fintype.card H : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (pow_pos hp.pos _) Fintype.card_pos)
  exact ⟨2 * Real.pi / ((p ^ (r - 1) * Fintype.card H : ℕ) : ℝ),
    div_pos (by positivity) hMpos, _, _,
    prop27_hasProperFractionalRevivalAt hp hr h1 h2 h4 x y z⟩

end Prop27Family

/-! ### 2. Order-18 Worked Example (`ZMod 2 × ZMod 9`) -/

section Example28

/-- Connection set `{(0, 1), (0, 2), (0, 4), (0, 5), (0, 7), (0, 8), (1, 0)}` in
`ZMod 2 × ZMod 9`. -/
def example28Set : Set (ZMod 2 × ZMod 9) :=
  {(0, 1), (0, 2), (0, 4), (0, 5), (0, 7), (0, 8), (1, 0)}

theorem example28Set_def :
    example28Set =
      ({(0, 1), (0, 2), (0, 4), (0, 5), (0, 7), (0, 8), (1, 0)} : Set (ZMod 2 × ZMod 9)) := by
  rfl

@[simp, grind =]
theorem mem_example28Set_iff (g : ZMod 2 × ZMod 9) :
    g ∈ example28Set ↔
      g = (0, 1) ∨ g = (0, 2) ∨ g = (0, 4) ∨ g = (0, 5) ∨
        g = (0, 7) ∨ g = (0, 8) ∨ g = (1, 0) := by
  simp [example28Set_def]

/-- Decidable membership in `example28Set`. -/
instance instDecidableMemExample28Set : DecidablePred (· ∈ example28Set) :=
  fun g ↦ decidable_of_iff _ (mem_example28Set_iff g).symm

/-- Canonical additive equivalence `ZMod 2 × ZMod 9 ≃+ ZMod 2 × ZMod (3 ^ 2) × Unit`. -/
def example28EquivProp27 : (ZMod 2 × ZMod 9) ≃+ (ZMod 2 × ZMod (3 ^ 2) × Unit) where
  toFun g := (g.1, g.2, ())
  invFun g := (g.1, g.2.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private lemma example28EquivProp27_mem_iff (g : ZMod 2 × ZMod 9) :
    g ∈ example28Set ↔ example28EquivProp27 g ∈ prop27Set 3 2 Unit := by
  rw [mem_example28Set_iff, mem_prop27Set_iff]
  change (g = (0, 1) ∨ g = (0, 2) ∨ g = (0, 4) ∨ g = (0, 5) ∨ g = (0, 7) ∨ g = (0, 8) ∨
      g = (1, 0)) ↔ (g.1 = 0 ∧ g.2.val.Coprime 3 ∧ 1 ≤ g.2.val) ∨ (g.1, g.2, ()) = (1, 0, ())
  revert g; decide

private def example28GraphIso :
    SimpleGraph.addCayley example28Set ≃g SimpleGraph.addCayley (prop27Set 3 2 Unit) :=
  addCayleyIsoOfAddEquiv example28EquivProp27 example28EquivProp27_mem_iff
    (neg_prop27Set (by decide) (by omega) Unit) (zero_notMem_prop27Set 3 2 Unit)

/-- `SimpleGraph.addCayley example28Set` is connected. -/
theorem connected_addCayley_example28Set :
    (SimpleGraph.addCayley example28Set).Connected :=
  example28GraphIso.symm.connected_iff.mp
    (connected_addCayley_prop27Set (by decide) (by omega) Unit)

/-- Exact eigenvalue evaluation on `SimpleGraph.addCayley example28Set`. -/
theorem addCayleyAdjEig_example28Set (u : ZMod 2) (v : ZMod 9) :
    SimpleGraph.addCayleyAdjEig example28Set
        (AddChar.compAddMonoidHom (prop27AddChar u (v : ZMod (3 ^ 2)) (0 : AddChar Unit ℂ))
          example28EquivProp27.toAddMonoidHom) =
      (-1 : ℝ) ^ u.val +
        if v = 0 then 6 else if v = 3 ∨ v = 6 then -3 else 0 := by
  rw [addCayleyAdjEig_of_addEquiv example28EquivProp27 example28EquivProp27_mem_iff
      (neg_prop27Set (by decide) (by omega) Unit) (zero_notMem_prop27Set 3 2 Unit),
    addCayleyAdjEig_prop27Set (p := 3) (r := 2) (by decide) (by omega) u (v : ZMod (3 ^ 2)) 0]
  by_cases hv : v = 0
  · subst hv; simp
  · have hdvd : 3 ^ (2 - 1) ∣ v.val ↔ v = 3 ∨ v = 6 :=
      (by decide : ∀ w : ZMod 9, w ≠ 0 → (3 ^ (2 - 1) ∣ w.val ↔ w = 3 ∨ w = 6)) v hv
    have hpad : padicValNat 3 (v : ZMod (3 ^ 2)).val = 1 ↔ v = 3 ∨ v = 6 :=
      (dvd_prime_pow_pred_val_iff_padicValNat (p := 3) (r := 2) (by decide) (by omega)
        (hv : (v : ZMod (3 ^ 2)) ≠ 0)).symm.trans hdvd
    simp [hv, hpad]

/-- `SimpleGraph.addCayley example28Set` is integral. -/
theorem isIntegral_addCayley_example28Set :
    (SimpleGraph.addCayley example28Set).IsIntegral :=
  example28GraphIso.isIntegral_iff.mpr
    (isIntegral_addCayley_prop27Set (p := 3) (r := 2) (by decide) (by omega) Unit)

/-- The spectral GCD invariant of `example28Set` at `(1, 0)` equals `3`. -/
theorem spectralGcd_example28Set : spectralGcd example28Set (1, 0) = 3 := by
  rw [spectralGcd_of_addEquiv example28EquivProp27 example28EquivProp27_mem_iff
    (neg_prop27Set (by decide) (by omega) Unit) (zero_notMem_prop27Set 3 2 Unit) (1, 0)]
  exact (spectralGcd_prop27Set (p := 3) (r := 2) (by decide) (by omega) Unit (by decide)).trans
    (by norm_num)

/-- Proper fractional revival on `SimpleGraph.addCayley example28Set` between `(x, y)` and
`(x + 1, y)` at `t = 2 * π / 3` with amplitudes `(-1 / 2, i √3 / 2)`. -/
theorem example28_hasProperFractionalRevivalAt (x : ZMod 2) (y : ZMod 9) :
    HasProperFractionalRevivalAt (SimpleGraph.addCayley example28Set)
      (-1 / 2) (Complex.I * (Real.sqrt 3 / 2)) (x, y) (x + 1, y) (2 * Real.pi / 3) := by
  have hprop := prop27_hasProperFractionalRevivalAt (p := 3) (r := 2) (H := Unit)
    (by decide) (by omega) (by decide) (by decide) (by decide) x y ()
  have hc_eq : (2 * Real.pi / ((3 ^ (2 - 1) * Fintype.card Unit : ℕ) : ℝ)) = 2 * Real.pi / 3 := by
    norm_num
  have hcos : Complex.cos (2 * Real.pi / 3 : ℂ) = (-1 / 2 : ℂ) := by
    rw [show (2 * Real.pi / 3 : ℂ) = ((Real.pi - Real.pi / 3 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos, Real.cos_pi_sub, Real.cos_pi_div_three]; push_cast; ring
  have hsin : Complex.I * Complex.sin (2 * Real.pi / 3 : ℂ) = Complex.I * (Real.sqrt 3 / 2) := by
    rw [show (2 * Real.pi / 3 : ℂ) = ((Real.pi - Real.pi / 3 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_sin, Real.sin_pi_sub, Real.sin_pi_div_three]; push_cast; ring
  rw [hc_eq] at hprop
  have hprop' : HasProperFractionalRevivalAt (SimpleGraph.addCayley (prop27Set 3 2 Unit))
      (-1 / 2) (Complex.I * (Real.sqrt 3 / 2)) (x, y, ()) (x + 1, y, ()) (2 * Real.pi / 3) := by
    simpa [hcos, hsin] using hprop
  exact (hasProperFractionalRevivalAt_iso_iff example28GraphIso
    (-1 / 2) (Complex.I * (Real.sqrt 3 / 2)) (x, y) (x + 1, y) (2 * Real.pi / 3)).mp hprop'

/-- Block-diagonal evaluation of `(SimpleGraph.addCayley example28Set).quantumWalk (2 * π / 3)`.
-/
theorem quantumWalk_example28Set_two_pi_div_three (u v : ZMod 2 × ZMod 9) :
    (SimpleGraph.addCayley example28Set).quantumWalk (2 * Real.pi / 3) u v =
      if v = u then (-1 / 2 : ℂ)
      else if v = (u.1 + 1, u.2) then Complex.I * (Real.sqrt 3 / 2) else 0 := by
  have hrow := congrArg (fun M : Matrix (ZMod 2 × ZMod 9) (ZMod 2 × ZMod 9) ℂ ↦ M u v)
    (quantumWalk_addCayley_eq_permMatrix
      (example28_hasProperFractionalRevivalAt u.1 u.2).hasFractionalRevivalAt)
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, permMatrix_apply,
    Equiv.coe_addRight, smul_eq_mul, show (u.1 + 1, u.2) - (u.1, u.2) = (1, 0) by ext <;> simp]
    at hrow
  have hne : u ≠ (u.1 + 1, u.2) := fun h ↦
    (by decide : (0 : ZMod 2) ≠ 1) (by linear_combination congrArg Prod.fst h)
  rw [hrow]
  by_cases hvu : v = u
  · subst hvu
    have hneq : v ≠ v + (1, 0) := fun (hc : v = v + (1, 0)) ↦
      hne (hc.trans (Prod.ext rfl (add_zero _)))
    simp [hneq]
  · by_cases hv1 : v = (u.1 + 1, u.2)
    · subst hv1; simp [show (u.1 + 1, u.2) = u + (1, 0) from Prod.ext rfl (add_zero u.2).symm]
    · have hneq : v ≠ u + (1, 0) := fun (hc : v = u + (1, 0)) ↦
        hv1 (hc.trans (Prod.ext rfl (add_zero u.2)))
      simp [hvu, hv1, hneq, Ne.symm hvu]

/-- Disproof of the real off-diagonal amplitude ansatz on `SimpleGraph.addCayley example28Set`:
`(-1 / 2, √3 / 2)` cannot occur as fractional revival amplitudes. -/
theorem not_hasFractionalRevivalAt_example28Set_real_offDiag :
    ¬ (SimpleGraph.addCayley example28Set).HasFractionalRevivalAt
      (-1 / 2) (Real.sqrt 3 / 2) (0, 0) (1, 0) (2 * Real.pi / 3) := by
  intro hfr
  have horth := alpha_mul_star_beta_add_of_hasFractionalRevivalAt hfr
  simp only [Complex.star_def, map_div₀, map_neg, map_one, map_ofNat, Complex.conj_ofReal]
    at horth
  have hre := congrArg Complex.re horth
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.div_ofNat_re, Complex.one_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.neg_im,
    Complex.div_ofNat_im, Complex.one_im] at hre
  linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)]

end Example28

/-! ### 3. Order-6 Boundary Example (`ZMod 2 × ZMod 3`) & Remark 3(1) -/

section Example29

/-- Connection set `{(0, 1), (0, 2), (1, 0)}` in `ZMod 2 × ZMod 3`. -/
def example29Set : Set (ZMod 2 × ZMod 3) := {(0, 1), (0, 2), (1, 0)}

theorem example29Set_def :
    example29Set = ({(0, 1), (0, 2), (1, 0)} : Set (ZMod 2 × ZMod 3)) := by rfl

@[simp, grind =]
theorem mem_example29Set_iff (g : ZMod 2 × ZMod 3) :
    g ∈ example29Set ↔ g = (0, 1) ∨ g = (0, 2) ∨ g = (1, 0) := by simp [example29Set_def]

/-- Decidable membership in `example29Set`. -/
instance instDecidableMemExample29Set : DecidablePred (· ∈ example29Set) :=
  fun g ↦ decidable_of_iff _ (mem_example29Set_iff g).symm

/-- Canonical additive equivalence `ZMod 2 × ZMod 3 ≃+ ZMod 2 × ZMod (3 ^ 1) × Unit`. -/
def example29EquivProp27 : (ZMod 2 × ZMod 3) ≃+ (ZMod 2 × ZMod (3 ^ 1) × Unit) where
  toFun g := (g.1, g.2, ())
  invFun g := (g.1, g.2.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private lemma example29EquivProp27_mem_iff (g : ZMod 2 × ZMod 3) :
    g ∈ example29Set ↔ example29EquivProp27 g ∈ prop27Set 3 1 Unit := by
  rw [mem_example29Set_iff, mem_prop27Set_iff]
  change (g = (0, 1) ∨ g = (0, 2) ∨ g = (1, 0)) ↔
    (g.1 = 0 ∧ g.2.val.Coprime 3 ∧ 1 ≤ g.2.val) ∨ (g.1, g.2, ()) = (1, 0, ())
  revert g; decide

private def example29GraphIso :
    SimpleGraph.addCayley example29Set ≃g SimpleGraph.addCayley (prop27Set 3 1 Unit) :=
  addCayleyIsoOfAddEquiv example29EquivProp27 example29EquivProp27_mem_iff
    (neg_prop27Set (by decide) (by omega) Unit) (zero_notMem_prop27Set 3 1 Unit)

/-- `SimpleGraph.addCayley example29Set` is connected. -/
theorem connected_addCayley_example29Set : (SimpleGraph.addCayley example29Set).Connected :=
  example29GraphIso.symm.connected_iff.mp
    (connected_addCayley_prop27Set (by decide) (by omega) Unit)

/-- Exact eigenvalue evaluation on `SimpleGraph.addCayley example29Set`. -/
theorem addCayleyAdjEig_example29Set (u : ZMod 2) (v : ZMod 3) :
    SimpleGraph.addCayleyAdjEig example29Set
        (AddChar.compAddMonoidHom (prop27AddChar u (v : ZMod (3 ^ 1)) (0 : AddChar Unit ℂ))
          example29EquivProp27.toAddMonoidHom) =
      (-1 : ℝ) ^ u.val + if v = 0 then 2 else -1 := by
  rw [addCayleyAdjEig_of_addEquiv example29EquivProp27 example29EquivProp27_mem_iff
      (neg_prop27Set (by decide) (by omega) Unit) (zero_notMem_prop27Set 3 1 Unit),
    addCayleyAdjEig_prop27Set (p := 3) (r := 1) (by decide) (by omega) u (v : ZMod (3 ^ 1)) 0]
  by_cases hv : v = 0
  · subst hv; simp
  · have hpad : padicValNat 3 (v : ZMod (3 ^ 1)).val = 0 :=
      (dvd_prime_pow_pred_val_iff_padicValNat (p := 3) (r := 1) (by decide) (by omega)
        (hv : (v : ZMod (3 ^ 1)) ≠ 0)).mp (by simp)
    simp [hv, hpad]

/-- `SimpleGraph.addCayley example29Set` is integral. -/
theorem isIntegral_addCayley_example29Set :
    (SimpleGraph.addCayley example29Set).IsIntegral :=
  example29GraphIso.isIntegral_iff.mpr
    (isIntegral_addCayley_prop27Set (p := 3) (r := 1) (by decide) (by omega) Unit)

private lemma example29AddChar_surjective (χ : AddChar (ZMod 2 × ZMod 3) ℂ) :
    ∃ (u : ZMod 2) (v : ZMod 3),
      χ = AddChar.compAddMonoidHom
        (prop27AddChar u (v : ZMod (3 ^ 1)) (0 : AddChar Unit ℂ))
        example29EquivProp27.toAddMonoidHom := by
  obtain ⟨u, v, φ, hφ⟩ := prop27AddChar_surjective
    (AddChar.compAddMonoidHom χ example29EquivProp27.symm.toAddMonoidHom)
  have hφ0 : φ = 0 := by ext ⟨⟩; exact φ.map_zero_eq_one
  subst hφ0; refine ⟨u, v, ?_⟩; ext g
  exact (congrArg (fun f : AddChar (ZMod 2 × ZMod (3 ^ 1) × Unit) ℂ ↦
    f (example29EquivProp27 g)) hφ).symm

private lemma example29Char_apply_one_zero (u : ZMod 2) (v : ZMod 3) :
    (AddChar.compAddMonoidHom (prop27AddChar u (v : ZMod (3 ^ 1)) (0 : AddChar Unit ℂ))
      example29EquivProp27.toAddMonoidHom) (1, 0) = (-1 : ℂ) ^ u.val := by
  change ZMod.stdAddChar (u * 1) * ZMod.stdAddChar ((v : ZMod (3 ^ 1)) * 0) * 1 = _
  simp [stdAddChar_zmodTwo]

private lemma example29_mod_eig :
    (∀ χ ∈ charSet0 ((1 : ZMod 2), (0 : ZMod 3)), ∃ k : ℤ,
      ((0 + (3 : ℤ) * k : ℤ) : ℝ) = SimpleGraph.addCayleyAdjEig example29Set χ) ∧
    (∀ χ ∈ charSet1 ((1 : ZMod 2), (0 : ZMod 3)), ∃ k : ℤ,
      ((1 + (3 : ℤ) * k : ℤ) : ℝ) = SimpleGraph.addCayleyAdjEig example29Set χ) := by
  refine ⟨fun χ hχ ↦ ?_, fun χ hχ ↦ ?_⟩
  · obtain ⟨u, v, rfl⟩ := example29AddChar_surjective χ
    have h1 := (mem_charSet0_iff _ _).mp hχ
    rw [example29Char_apply_one_zero] at h1
    rcases eq_zero_of_neg_one_pow_zmod2 h1 with rfl
    rw [addCayleyAdjEig_example29Set 0 v]
    by_cases hv : v = 0
    · exact ⟨1, by norm_num [hv]⟩
    · exact ⟨0, by norm_num [hv]⟩
  · obtain ⟨u, v, rfl⟩ := example29AddChar_surjective χ
    have hm1 := (mem_charSet1_iff _ _).mp hχ
    rw [example29Char_apply_one_zero] at hm1
    rcases eq_one_of_neg_one_pow_zmod2 hm1 with rfl
    rw [addCayleyAdjEig_example29Set 1 v, show (1 : ZMod 2).val = 1 by decide]
    by_cases hv : v = 0
    · exact ⟨0, by norm_num [hv]⟩
    · exact ⟨-1, by norm_num [hv]⟩

/-- The spectral GCD invariant of `example29Set` at `(1, 0)` equals `3`. -/
theorem spectralGcd_example29Set : spectralGcd example29Set (1, 0) = 3 := by
  have hdeg : (cayleyDeg example29Set : ℤ) = 0 + (3 : ℤ) * 1 := by
    have hT : ({(0, 1), (0, 2), (1, 0)} : Finset (ZMod 2 × ZMod 3)).card = 3 := by decide
    have hcoe : (({(0, 1), (0, 2), (1, 0)} : Finset (ZMod 2 × ZMod 3)) :
        Set (ZMod 2 × ZMod 3)) = example29Set := by simp [example29Set_def]
    rw [← hcoe, cayleyDeg_finset (by decide) (by decide), hT]; norm_num
  have hdvd3 := dvd_spectralGcd_of_mod_eig hdeg example29_mod_eig.1 example29_mod_eig.2
  have hχ₁_mem : AddChar.compAddMonoidHom
      (prop27AddChar (0 : ZMod 2) ((1 : ZMod 3) : ZMod (3 ^ 1)) (0 : AddChar Unit ℂ))
      example29EquivProp27.toAddMonoidHom ∈ charFinset0 (1, 0) := by
    rw [mem_charFinset0_iff, example29Char_apply_one_zero]; simp
  refine Nat.dvd_antisymm (spectralGcd_dvd_deg_sub_of_mem hχ₁_mem (n := 3) ?_) hdvd3
  rw [intCayleyEig_eq_of_coe_eq (k := 0) (by rw [addCayleyAdjEig_example29Set 0 1]; norm_num),
    hdeg]
  norm_num

/-- Proper fractional revival on `SimpleGraph.addCayley example29Set` between `(x, y)` and
`(x + 1, y)` at `t = 2 * π / 3` with amplitudes `e^{i π / 3} (1 / 2, -i √3 / 2)`. -/
theorem example29_hasProperFractionalRevivalAt (x : ZMod 2) (y : ZMod 3) :
    HasProperFractionalRevivalAt (SimpleGraph.addCayley example29Set)
      (Complex.exp (Complex.I * (Real.pi / 3 : ℝ)) * (1 / 2 : ℂ))
      (Complex.exp (Complex.I * (Real.pi / 3 : ℝ)) * (-Complex.I * (Real.sqrt 3 / 2)))
      (x, y) (x + 1, y) (2 * Real.pi / 3) := by
  have hsub : (x, y) - (x + 1, y) = (1, 0) := by revert x y; decide
  have ha : addOrderOf ((x, y) - (x + 1, y) : ZMod 2 × ZMod 3) = 2 := by
    rw [hsub]; exact addOrderOf_eq_two_iff.mpr ⟨by decide, by decide⟩
  have hα : Complex.exp (Complex.I * (Real.pi / 3 : ℝ)) * (1 / 2 : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (by norm_num)
  have hβ : Complex.exp (Complex.I * (Real.pi / 3 : ℝ)) * (-Complex.I * (Real.sqrt 3 / 2)) ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (div_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
        two_ne_zero))
  rw [hasProperFractionalRevivalAt_addCayley_iff example29Set hα hβ (x, y) (x + 1, y)
    (2 * Real.pi / 3)]
  have he_pi3 : Complex.exp (Complex.I * (Real.pi / 3 : ℝ)) =
      (1 / 2 : ℂ) + Complex.I * (Real.sqrt 3 / 2) := by
    rw [show Complex.I * (Real.pi / 3 : ℝ) = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_three, Real.sin_pi_div_three]; push_cast; ring
  have hsum_eq : Complex.exp (Complex.I * (Real.pi / 3 : ℝ)) *
      ((1 / 2 : ℂ) + (-Complex.I * (Real.sqrt 3 / 2))) = 1 := by
    have hsq : ((Real.sqrt 3 : ℂ) ^ 2) = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    rw [he_pi3]; ring_nf; rw [Complex.I_sq, hsq]; ring
  have hdiff_eq : Complex.exp (Complex.I * (Real.pi / 3 : ℝ)) *
      ((1 / 2 : ℂ) - (-Complex.I * (Real.sqrt 3 / 2))) =
      Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) := by
    rw [show (1 / 2 : ℂ) - (-Complex.I * (Real.sqrt 3 / 2)) =
        (1 / 2 : ℂ) + Complex.I * (Real.sqrt 3 / 2) by ring, ← he_pi3, ← Complex.exp_add]
    congr 1; push_cast; ring
  refine ⟨ha, isIntegral_addCayley_example29Set, fun χ hχ ↦ ?_, fun χ hχ ↦ ?_⟩
  · rw [hsub] at hχ; obtain ⟨k, hk⟩ := example29_mod_eig.1 χ hχ
    rw [← hk, ← mul_add, hsum_eq, Complex.exp_eq_one_iff]; exact ⟨k, by push_cast; ring⟩
  · rw [hsub] at hχ; obtain ⟨k, hk⟩ := example29_mod_eig.2 χ hχ
    rw [← hk, ← mul_sub, hdiff_eq, show Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ) *
        (((1 + 3 * k : ℤ) : ℝ) : ℂ) = Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ) +
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `SimpleGraph.addCayley example29Set` exhibits proper fractional revival between `(x, y)` and
`(x + 1, y)`. -/
theorem example29_hasProperFractionalRevival (x : ZMod 2) (y : ZMod 3) :
    HasProperFractionalRevival (SimpleGraph.addCayley example29Set) (x, y) (x + 1, y) := by
  rw [hasProperFractionalRevival_def]
  exact ⟨2 * Real.pi / 3, by positivity, _, _, example29_hasProperFractionalRevivalAt x y⟩

/-- Singly-even boundary witness: `ZMod 2 × ZMod 3` has order `6` (not divisible by `4`), yet
`SimpleGraph.addCayley example29Set` is connected and exhibits proper fractional revival between
`(0, 0)` and `(1, 0)`. -/
theorem example29_singlyEven_witness :
    Fintype.card (ZMod 2 × ZMod 3) = 6 ∧ ¬ 4 ∣ Fintype.card (ZMod 2 × ZMod 3) ∧
      (SimpleGraph.addCayley example29Set).Connected ∧
      HasProperFractionalRevival (SimpleGraph.addCayley example29Set) (0, 0) (1, 0) :=
  ⟨by decide, by decide, connected_addCayley_example29Set,
    by simpa using example29_hasProperFractionalRevival 0 0⟩

/-- Irrationality of the global phase parameter on `SimpleGraph.addCayley example29Set`: any
phase-normalized proper fractional revival `e^{i θ} (α₀, β₀)` (`θ, α₀ : ℝ`, `β₀ : ℂ`) between
`(0, 0)` and `(1, 0)` at any time `t : ℝ` forces `θ ∉ Set.range (Rat.cast : ℚ → ℝ)`. -/
theorem not_rat_phase_of_example29 {t θ α₀ : ℝ} {β₀ : ℂ}
    (h : HasProperFractionalRevivalAt (SimpleGraph.addCayley example29Set)
      (Complex.exp (Complex.I * (θ : ℂ)) * (α₀ : ℂ))
      (Complex.exp (Complex.I * (θ : ℂ)) * β₀) (0, 0) (1, 0) t) :
    θ ∉ Set.range (Rat.cast : ℚ → ℝ) := by
  have hβ_re : β₀.re = 0 :=
    (re_eq_zero_and_div_pi_mem_rat_of_phase_properFractionalRevivalAt h).1
  obtain ⟨_, hfr⟩ := (hasProperFractionalRevivalAt_def _ _ _ (0, 0) (1, 0) t).mp h
  have hnorm_e : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hβ₀_eq : β₀ = (β₀.im : ℂ) * Complex.I :=
    Complex.ext (by simp [hβ_re]) (by simp)
  have hsq_sum : α₀ ^ 2 + β₀.im ^ 2 = 1 := by
    have hn := hfr.norm_sq_add_norm_sq
    rwa [norm_mul, norm_mul, hnorm_e, one_mul, one_mul, Complex.norm_real, hβ₀_eq, norm_mul,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs] at hn
  have hprod_one : ((α₀ : ℂ) + β₀) * ((α₀ : ℂ) - β₀) = 1 := by
    rw [hβ₀_eq]
    have hsq_c : (α₀ : ℂ) ^ 2 + (β₀.im : ℂ) ^ 2 = 1 := by exact_mod_cast hsq_sum
    linear_combination hsq_c - (β₀.im : ℂ) ^ 2 * Complex.I_sq
  have hsub : ((0 : ZMod 2), (0 : ZMod 3)) - (1, 0) = (1, 0) := by decide
  obtain ⟨heig0, heig1⟩ := exp_addCayleyAdjEig_charSet_of_hasFractionalRevivalAt hfr
  set χ₀₀ : AddChar (ZMod 2 × ZMod 3) ℂ :=
    AddChar.compAddMonoidHom (prop27AddChar (0 : ZMod 2) (0 : ZMod (3 ^ 1)) (0 : AddChar Unit ℂ))
      example29EquivProp27.toAddMonoidHom
  set χ₀₁ : AddChar (ZMod 2 × ZMod 3) ℂ :=
    AddChar.compAddMonoidHom
      (prop27AddChar (0 : ZMod 2) ((1 : ZMod 3) : ZMod (3 ^ 1)) (0 : AddChar Unit ℂ))
      example29EquivProp27.toAddMonoidHom
  set χ₁₀ : AddChar (ZMod 2 × ZMod 3) ℂ :=
    AddChar.compAddMonoidHom (prop27AddChar (1 : ZMod 2) (0 : ZMod (3 ^ 1)) (0 : AddChar Unit ℂ))
      example29EquivProp27.toAddMonoidHom
  have hχ₀₀ : χ₀₀ ∈ charSet0 (((0 : ZMod 2), (0 : ZMod 3)) - (1, 0)) := by
    rw [hsub, mem_charSet0_iff, example29Char_apply_one_zero]; simp
  have hχ₀₁ : χ₀₁ ∈ charSet0 (((0 : ZMod 2), (0 : ZMod 3)) - (1, 0)) := by
    rw [hsub, mem_charSet0_iff, example29Char_apply_one_zero]; simp
  have hχ₁₀ : χ₁₀ ∈ charSet1 (((0 : ZMod 2), (0 : ZMod 3)) - (1, 0)) := by
    rw [hsub, mem_charSet1_iff, example29Char_apply_one_zero,
      show (1 : ZMod 2).val = 1 by decide, pow_one]
  have he₀₀ := heig0 χ₀₀ hχ₀₀
  have he₀₁ := heig0 χ₀₁ hχ₀₁
  have he₁₀ := heig1 χ₁₀ hχ₁₀
  rw [addCayleyAdjEig_example29Set 0 0] at he₀₀
  rw [addCayleyAdjEig_example29Set 0 1] at he₀₁
  rw [addCayleyAdjEig_example29Set 1 0] at he₁₀
  simp only [ZMod.val_zero, pow_zero, ↓reduceIte, Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_ofNat] at he₀₀
  simp only [ZMod.val_zero, pow_zero, (by decide : (1 : ZMod 3) ≠ 0), ↓reduceIte,
    add_neg_cancel, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at he₀₁
  simp only [show (1 : ZMod 2).val = 1 by decide, pow_one, ↓reduceIte, Complex.ofReal_add,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat,
    show (-1 : ℂ) + 2 = 1 by ring, mul_one] at he₁₀
  have h2θ : Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) = Complex.exp (Complex.I * (t : ℂ)) := by
    rw [show Complex.I * ((2 * θ : ℝ) : ℂ) =
        Complex.I * (θ : ℂ) + Complex.I * (θ : ℂ) by push_cast; ring, Complex.exp_add]
    calc
      Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ))
          = (Complex.exp (Complex.I * (θ : ℂ)) * ((α₀ : ℂ) + β₀)) *
              (Complex.exp (Complex.I * (θ : ℂ)) * ((α₀ : ℂ) - β₀)) := by
            linear_combination
              Complex.exp (Complex.I * (θ : ℂ)) ^ 2 * hprod_one.symm
      _ = (Complex.exp (Complex.I * (θ : ℂ)) * (α₀ : ℂ) + Complex.exp (Complex.I * (θ : ℂ)) * β₀) *
            (Complex.exp (Complex.I * (θ : ℂ)) * (α₀ : ℂ) -
              Complex.exp (Complex.I * (θ : ℂ)) * β₀) := by ring
      _ = 1 * Complex.exp (Complex.I * (t : ℂ)) := by rw [he₀₁, he₁₀]
      _ = Complex.exp (Complex.I * (t : ℂ)) := one_mul _
  have h2θ_ne : Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) ≠ 1 := by
    intro h1
    rw [h1] at h2θ
    have hdiff : Complex.exp (Complex.I * (θ : ℂ)) * (2 * β₀) = 0 := by
      have hsub_eq := he₀₁.symm.trans (h2θ.trans he₁₀)
      linear_combination hsub_eq
    rcases mul_eq_zero.mp hdiff with hexp0 | h2b
    · exact Complex.exp_ne_zero _ hexp0
    · have hb0 : β₀ = 0 := (mul_eq_zero.mp h2b).resolve_left two_ne_zero
      exact hfr.beta_ne_zero (by simp [hb0])
  have h6θ : Complex.exp (Complex.I * ((6 * θ : ℝ) : ℂ)) = 1 := by
    calc
      Complex.exp (Complex.I * ((6 * θ : ℝ) : ℂ))
          = Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) ^ 3 := by
            rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      _ = Complex.exp (Complex.I * (t : ℂ)) ^ 3 := by rw [h2θ]
      _ = Complex.exp (Complex.I * (t : ℂ) * (1 + 2)) := by
            rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      _ = 1 := by simpa [he₀₁.symm] using he₀₀
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h6θ
  have him : 6 * θ = (k : ℝ) * (2 * Real.pi) := by
    have hc := congrArg Complex.im hk
    simpa [mul_comm, mul_assoc, mul_left_comm] using hc
  have hk_ne : k ≠ 0 := by
    rintro rfl
    apply h2θ_ne
    simp only [Int.cast_zero, zero_mul] at him
    have hθ0 : θ = 0 := by linarith
    simp [hθ0]
  have hθ_eq : θ = (((k : ℚ) / 3 : ℚ) : ℝ) * Real.pi := by
    push_cast; linarith
  rw [hθ_eq]
  exact irrational_pi.ratCast_mul (div_ne_zero (Int.cast_ne_zero.mpr hk_ne) three_ne_zero)

end Example29

/-! ### 4. Even-Order Existence with an Odd Prime-Square Divisor -/

section EvenOrderExistence

/-- For every positive even integer `n` divisible by `q ^ 2` for some odd prime `q`, there exists
a finite abelian group `G` of order `n` and a symmetric loopless connection set `S ⊆ G` whose
Cayley graph is connected and admits proper fractional revival. -/
theorem exists_connected_addCayley_hasProperFractionalRevival_of_even_of_odd_prime_sq_dvd
    {n : ℕ} (hn : 0 < n) (heven : Even n) (hq : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ^ 2 ∣ n) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (_ : DecidableEq G)
      (S : Set G) (_ : DecidablePred (· ∈ S)) (x y : G),
      Fintype.card G = n ∧ -S = S ∧ (0 : G) ∉ S ∧
        (SimpleGraph.addCayley S).Connected ∧
        HasProperFractionalRevival (SimpleGraph.addCayley S) x y := by
  obtain ⟨q, hq_prime, hq_odd, hq2_dvd⟩ := hq
  have hcop : Nat.Coprime 2 (q ^ 2) :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
      fun h ↦ by obtain ⟨t, ht⟩ := hq_odd; omega).pow_right 2
  have h2q2_dvd : 2 * q ^ 2 ∣ n := hcop.mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp heven) hq2_dvd
  set m : ℕ := n / (2 * q ^ 2)
  have hmul : 2 * q ^ 2 * m = n := Nat.mul_div_cancel' h2q2_dvd
  have hm_pos : 0 < m :=
    Nat.div_pos (Nat.le_of_dvd hn h2q2_dvd) (mul_pos zero_lt_two (pow_pos hq_prime.pos 2))
  let _ : NeZero m := ⟨hm_pos.ne'⟩
  let _ : NeZero (q ^ 2) := ⟨(pow_pos hq_prime.pos 2).ne'⟩
  have hq3 : 3 ≤ q := by obtain ⟨t, ht⟩ := hq_odd; have := hq_prime.two_le; omega
  have hqm_ne1 : q ^ (2 - 1) * Fintype.card (ZMod m) ≠ 1 := by rw [ZMod.card, pow_one]; nlinarith
  have hqm_ne2 : q ^ (2 - 1) * Fintype.card (ZMod m) ≠ 2 := by rw [ZMod.card, pow_one]; nlinarith
  have hqm_ne4 : q ^ (2 - 1) * Fintype.card (ZMod m) ≠ 4 := by
    rw [ZMod.card, pow_one]; intro h4
    have hq_eq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_two).mp
      (hq_prime.dvd_of_dvd_pow (n := 2) ⟨m, by linarith⟩)
    omega
  refine ⟨ZMod 2 × ZMod (q ^ 2) × ZMod m, inferInstance, inferInstance, inferInstance,
    prop27Set q 2 (ZMod m), inferInstance, (0, 0, 0), ((0 : ZMod 2) + 1, 0, 0), ?_, ?_, ?_, ?_, ?_⟩
  · simp [Fintype.card_prod, ZMod.card]; linarith
  · exact neg_prop27Set hq_prime (by omega) (ZMod m)
  · exact zero_notMem_prop27Set q 2 (ZMod m)
  · exact connected_addCayley_prop27Set hq_prime (by omega) (ZMod m)
  · exact prop27_hasProperFractionalRevival hq_prime (by omega) hqm_ne1 hqm_ne2 hqm_ne4 0 0 0

end EvenOrderExistence

end Papers.arxiv_2208_05107
