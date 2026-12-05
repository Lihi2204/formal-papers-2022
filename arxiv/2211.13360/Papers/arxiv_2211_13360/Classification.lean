module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Lopes, Manpreet Singh, "Constructing
   an infinite family of quandles from a quandle", arXiv:2211.13360,
   https://arxiv.org/abs/2211.13360. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.SetTheory.Cardinal.Basic
public import Papers.arxiv_2211_13360.InfFamilyGL2

import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Centralizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ScalarUnipotent

/-!
# Classification of Conjugacy-Class Subquandles of $\mathrm{GL}(2, \mathbb{C})$

Formalization of the first half of Section 6 of Pedro Lopes and Manpreet Singh, *Constructing an
infinite family of quandles from a quandle*, `arXiv:2211.13360`
(`document.tex`, lines 1257–1364), proved under standard Lean
axioms.

We establish non-isomorphism between Jordan classes $M_\mu$ and diagonalizable classes
$M_{\mu_1, \mu_2}$ in `Quandle.ConjN (-1) (GL (Fin 2) ℂ)`, compute `Quandle.type` on
$M_{\mu_1, \mu_2}$ to separate classes by primitive-root order of $\mu_2 / \mu_1$, lift quandle
isomorphisms along $n$-th powers when $\mu_2 / \mu_1$ is not a root of unity (together with the
contrapositive for $n$-th roots), and determine the greatest cardinality of trivial subquandles
of $M_{\mu_1, \mu_2}$ ($2$ for $\mu_1 \ne \mu_2$) and $M_\mu$ (`Cardinal.mk ℝ`).

## Main declarations

- `isNQuandle_diagClass_iff`: characterization of when `diagClass μ₁ μ₂` is an `n`-quandle via
  `((μ₂ : ℂ) / (μ₁ : ℂ)) ^ n = 1`.
- `isEmpty_jordanClass_equiv_diagClass`: `jordanClass μ` and `diagClass μ₁ μ₂` are never
  isomorphic as quandles.
- `type_diagClass_eq_of_isPrimitiveRoot`, `type_diagClass_eq_top`,
  `isEmpty_diagClass_equiv_of_isPrimitiveRoot_of_not_rootOfUnity`,
  `isEmpty_diagClass_equiv_of_isPrimitiveRoot_ne`: computation of `Quandle.type` on
  `diagClass μ₁ μ₂` and non-isomorphism across distinct primitive-root orders or non-roots.
- `diagClassOnePowEquiv`, `nonempty_diagClass_one_pow_equiv`, `diagClassPowEquiv`,
  `nonempty_diagClass_pow_equiv`, `isEmpty_diagClass_nthRoot_equiv`: lifting quandle isomorphisms
  along $n$-th powers and contrapositive non-isomorphism for $n$-th roots.
- `diagPairSubquandle`, `diagPairSubquandle_def`, `mem_diagPairSubquandle`,
  `isTrivial_diagPairSubquandle`, `natCard_diagPairSubquandle`,
  `finite_and_natCard_le_two_of_isTrivial_diagClass`,
  `isGreatest_card_trivial_subquandle_diagClass`: maximal trivial subquandle cardinality `2` for
  `diagClass μ₁ μ₂` (`μ₁ ≠ μ₂`).
- `jordanUpperSubquandle`, `jordanUpperSubquandle_def`, `mem_jordanUpperSubquandle`,
  `isTrivial_jordanUpperSubquandle`, `card_jordanUpperSubquandle`,
  `card_le_real_of_subquandle_jordanClass`, `isGreatest_card_trivial_subquandle_jordanClass`:
  maximal trivial subquandle cardinality `#ℝ` for `jordanClass μ`.

## Source correspondence

`document.tex`, Section 6 (lines 1257–1364):
-  (`L1261–1278`): `isEmpty_jordanClass_equiv_diagClass`.
-  (`L1281–1299`): `type_diagClass_eq_of_isPrimitiveRoot`, `type_diagClass_eq_top`,
  `isEmpty_diagClass_equiv_of_isPrimitiveRoot_of_not_rootOfUnity`,
  `isEmpty_diagClass_equiv_of_isPrimitiveRoot_ne`.
-  (`L1300–1336`): `diagClassOnePowEquiv`,
  `nonempty_diagClass_one_pow_equiv`.
-  (`L1338–1343`): `diagClassPowEquiv`, `nonempty_diagClass_pow_equiv`.
- Corollary 6.5 (`L1345–1347`): `isEmpty_diagClass_nthRoot_equiv`.
- Proposition 6.6 (`L1349–1358`): `diagPairSubquandle`, `isTrivial_diagPairSubquandle`,
  `natCard_diagPairSubquandle`, `finite_and_natCard_le_two_of_isTrivial_diagClass`,
  `isGreatest_card_trivial_subquandle_diagClass`.
- Proposition 6.7 (`L1361–1363`): `jordanUpperSubquandle`, `isTrivial_jordanUpperSubquandle`,
  `card_jordanUpperSubquandle`, `card_le_real_of_subquandle_jordanClass`,
  `isGreatest_card_trivial_subquandle_jordanClass`.

## Formalization notes

None.
-/

public section

open scoped Quandles Cardinal

namespace Papers.arxiv_2211_13360

/-! ### Internal Commutation and Action Helpers -/

section Helpers

private lemma conj_inv_eq_self_iff_commute {G : Type*} [Group G] {a b : G} :
    a⁻¹ * b * a = b ↔ Commute a b := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  exact ⟨fun h ↦ h.symm, fun h ↦ h.eq.symm⟩

private lemma commute_conj {G : Type*} [Group G] (P : G) {a b : G} (h : Commute a b) :
    Commute (P * a * P⁻¹) (P * b * P⁻¹) := by
  change (P * a * P⁻¹) * (P * b * P⁻¹) = (P * b * P⁻¹) * (P * a * P⁻¹)
  calc
    (P * a * P⁻¹) * (P * b * P⁻¹) = P * (a * b) * P⁻¹ := by group
    _ = P * (b * a) * P⁻¹ := by rw [h.eq]
    _ = (P * b * P⁻¹) * (P * a * P⁻¹) := by group

private lemma act_eq_right_iff_commute {G : Type*} [Group G] {x y : Quandle.ConjN (-1) G} :
    x ◃ y = y ↔ Commute x.val y.val := by
  rw [Quandle.ConjN.ext_iff, conjNNegOne_act_val, conj_inv_eq_self_iff_commute]

private lemma subrack_act_eq_right_iff_commute {G : Type*} [Group G]
    {S : Subquandle (Quandle.ConjN (-1) G)} {x y : S} :
    x ◃ y = y ↔ Commute x.1.val y.1.val := by
  rw [Subtype.ext_iff, Subrack.coe_act, act_eq_right_iff_commute]

private lemma pow_innerAut_subquandle_val {G : Type*} [Group G]
    {S : Subquandle (Quandle.ConjN (-1) G)} (x y : S) (n : ℕ) :
    (((Rack.innerAut x ^ n) y : S).1).val = (x.1.val ^ n)⁻¹ * y.1.val * (x.1.val ^ n) := by
  rw [val_pow_innerAut_subquandle_conjN]
  simp [zpow_neg, zpow_natCast]

private lemma map_pow_innerAut {R₁ R₂ : Type*} [Rack R₁] [Rack R₂]
    (f : R₁ →◃ R₂) (x y : R₁) (n : ℕ) :
    f ((Rack.innerAut x ^ n) y) = (Rack.innerAut (f x) ^ n) (f y) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', ShelfEquiv.mul_apply, ShelfEquiv.mul_apply,
      Rack.innerAut_apply, Rack.innerAut_apply, f.map_act, ih]

/-- `diagClass μ₁ μ₂` is an `n`-quandle if and only if `((μ₂ : ℂ) / (μ₁ : ℂ)) ^ n = 1`. -/
theorem isNQuandle_diagClass_iff (μ₁ μ₂ : ℂˣ) (n : ℕ) :
    Quandle.IsNQuandle n (diagClass μ₁ μ₂) ↔ ((μ₂ : ℂ) / (μ₁ : ℂ)) ^ n = 1 := by
  rw [diagClass_def, isNQuandle_glDiagSubquandle_iff]
  have hinv : (μ₁ / μ₂) ^ n = 1 ↔ (μ₂ / μ₁) ^ n = 1 := by
    rw [← inv_div μ₂ μ₁, inv_pow, inv_eq_one]
  rw [hinv, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one, div_eq_mul_inv,
    Units.val_mul, Units.val_inv_eq_inv_val, ← div_eq_mul_inv]

end Helpers

/-! ### Commuting Triples in Diagonal Classes and Jordan-vs-Diagonal Separation -/

section JordanVsDiagonal

private lemma diagClass_eq_diagGL_or_swap_of_isDiag {μ₁ μ₂ : ℂˣ} {g : GL (Fin 2) ℂ}
    (hmem : g ∈ TauCeti.diagonalTorus ℂ 2) (hconj : IsConj g (TauCeti.diagGL ![μ₁, μ₂])) :
    g = TauCeti.diagGL ![μ₁, μ₂] ∨ g = TauCeti.diagGL ![μ₂, μ₁] := by
  obtain ⟨t, rfl⟩ := TauCeti.mem_diagonalTorus_iff_exists_diagGL.mp hmem
  have ht : t = ![t 0, t 1] := by ext i; fin_cases i <;> rfl
  rw [ht] at hconj ⊢
  rcases (TauCeti.isConj_diagGL_iff (t 0) (t 1) μ₁ μ₂).mp hconj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma commute_triple_eq_in_diagClass {μ₁ μ₂ : ℂˣ} {x₁ x₂ x₃ : diagClass μ₁ μ₂}
    (hc₁₂ : Commute x₁.1.val x₂.1.val) (hc₁₃ : Commute x₁.1.val x₃.1.val) :
    x₁ = x₂ ∨ x₁ = x₃ ∨ x₂ = x₃ := by
  by_cases h₁₂ : μ₁ = μ₂
  · subst h₁₂
    have _ : Subsingleton (diagClass μ₁ μ₁) := subsingleton_diagClass_self μ₁
    exact Or.inl (Subsingleton.elim x₁ x₂)
  · obtain ⟨P, hP⟩ := isConj_iff.mp (mem_diagClass_iff.mp x₁.2)
    have conj_in_pair : ∀ z : diagClass μ₁ μ₂, Commute x₁.1.val z.1.val →
        P * z.1.val * P⁻¹ = TauCeti.diagGL ![μ₁, μ₂] ∨
          P * z.1.val * P⁻¹ = TauCeti.diagGL ![μ₂, μ₁] := fun z hcz ↦ by
      have hcommD : Commute (TauCeti.diagGL ![μ₁, μ₂]) (P * z.1.val * P⁻¹) := by
        rw [← hP]; exact commute_conj P hcz
      have hcent : P * z.1.val * P⁻¹ ∈ Subgroup.centralizer {TauCeti.diagGL ![μ₁, μ₂]} :=
        Subgroup.mem_centralizer_iff.mpr fun _ hd ↦ by
          rw [Set.mem_singleton_iff.mp hd]; exact hcommD
      rw [TauCeti.centralizer_diagGL (t := ![μ₁, μ₂]) h₁₂] at hcent
      exact diagClass_eq_diagGL_or_swap_of_isDiag hcent
        ((isConj_iff.mpr ⟨P, rfl⟩).symm.trans (mem_diagClass_iff.mp z.2))
    have cancelP : ∀ u v : diagClass μ₁ μ₂, P * u.1.val * P⁻¹ = P * v.1.val * P⁻¹ → u = v :=
      fun u v huv ↦ Subtype.ext <| Quandle.ConjN.ext <| by
        calc
          u.1.val = P⁻¹ * (P * u.1.val * P⁻¹) * P := by group
          _ = v.1.val := by rw [huv]; group
    rcases conj_in_pair x₂ hc₁₂ with h₂ | h₂
    · exact Or.inl (cancelP x₁ x₂ (hP.trans h₂.symm))
    · rcases conj_in_pair x₃ hc₁₃ with h₃ | h₃
      · exact Or.inr (Or.inl (cancelP x₁ x₃ (hP.trans h₃.symm)))
      · exact Or.inr (Or.inr (cancelP x₂ x₃ (h₂.trans h₃.symm)))

/-- For any nonzero complex scalars `μ, μ₁, μ₂ : ℂˣ`, the Jordan conjugacy-class subquandle
`jordanClass μ` is not isomorphic to the diagonal conjugacy-class subquandle `diagClass μ₁ μ₂`. -/
theorem isEmpty_jordanClass_equiv_diagClass (μ μ₁ μ₂ : ℂˣ) :
    IsEmpty (jordanClass μ ≃◃ diagClass μ₁ μ₂) := by
  refine ⟨fun e ↦ ?_⟩
  let u₁ : ℂˣ := 1
  let u₂ : ℂˣ := Units.mk0 2 (by norm_num)
  let u₃ : ℂˣ := Units.mk0 3 (by norm_num)
  let j : ℂˣ → jordanClass μ := fun u ↦
    ⟨Quandle.ConjN.ofVal (TauCeti.jordanGL μ (u : ℂ)), jordanGL_mem_jordanClass μ u⟩
  have map_comm : ∀ a b : ℂˣ, Commute (e (j a)).1.val (e (j b)).1.val := fun a b ↦ by
    have hj_act : j a ◃ j b = j b := subrack_act_eq_right_iff_commute.mpr <|
      setLike_mul_comm (TauCeti.jordanGL_mem_gl2ScalarUnipotent μ (a : ℂ))
        (TauCeti.jordanGL_mem_gl2ScalarUnipotent μ (b : ℂ))
    exact subrack_act_eq_right_iff_commute.mp (by rw [← e.map_act, hj_act])
  rcases commute_triple_eq_in_diagClass (map_comm u₁ u₂) (map_comm u₁ u₃) with h | h | h
  · exact absurd (TauCeti.jordanGL_injective2 (congrArg (·.1.val) (e.injective h))).2
      (by simp [u₁, u₂])
  · exact absurd (TauCeti.jordanGL_injective2 (congrArg (·.1.val) (e.injective h))).2
      (by simp [u₁, u₃])
  · exact absurd (TauCeti.jordanGL_injective2 (congrArg (·.1.val) (e.injective h))).2
      (by simp [u₂, u₃])

end JordanVsDiagonal

/-! ### Quandle Type of Diagonal Classes -/

section TypeDiagonal

/-- When `(μ₂ : ℂ) / (μ₁ : ℂ)` is a primitive `p`-th root of unity (`0 < p`), the quandle type of
`diagClass μ₁ μ₂` equals `p`. -/
theorem type_diagClass_eq_of_isPrimitiveRoot {μ₁ μ₂ : ℂˣ} {p : ℕ} (hp : 0 < p)
    (hprim : IsPrimitiveRoot ((μ₂ : ℂ) / (μ₁ : ℂ)) p) :
    Quandle.type (diagClass μ₁ μ₂) = (p : ℕ∞) := by
  rw [Quandle.type_eq_coe_iff]
  refine ⟨hp, (isNQuandle_diagClass_iff μ₁ μ₂ p).mpr hprim.pow_eq_one, fun m hm hnq ↦ ?_⟩
  exact Nat.le_of_dvd hm (hprim.dvd_of_pow_eq_one m ((isNQuandle_diagClass_iff μ₁ μ₂ m).mp hnq))

/-- When `(μ₂ : ℂ) / (μ₁ : ℂ)` is not a root of unity, `diagClass μ₁ μ₂` has infinite quandle type
(`⊤`). -/
theorem type_diagClass_eq_top {μ₁ μ₂ : ℂˣ}
    (h : ¬ ∃ k : ℕ, 0 < k ∧ ((μ₂ : ℂ) / (μ₁ : ℂ)) ^ k = 1) :
    Quandle.type (diagClass μ₁ μ₂) = ⊤ :=
  Quandle.type_eq_top_iff.mpr fun n hn hnq ↦ h ⟨n, hn, (isNQuandle_diagClass_iff μ₁ μ₂ n).mp hnq⟩

/-- If `(μ₂ : ℂ) / (μ₁ : ℂ)` is a primitive `p`-th root of unity (`0 < p`) and
`(μ₂' : ℂ) / (μ₁' : ℂ)` is not a root of unity, then `diagClass μ₁ μ₂` and `diagClass μ₁' μ₂'`
are not isomorphic. -/
theorem isEmpty_diagClass_equiv_of_isPrimitiveRoot_of_not_rootOfUnity {μ₁ μ₂ μ₁' μ₂' : ℂˣ}
    {p : ℕ} (hp : 0 < p) (hprim : IsPrimitiveRoot ((μ₂ : ℂ) / (μ₁ : ℂ)) p)
    (hnroot : ¬ ∃ k : ℕ, 0 < k ∧ ((μ₂' : ℂ) / (μ₁' : ℂ)) ^ k = 1) :
    IsEmpty (diagClass μ₁ μ₂ ≃◃ diagClass μ₁' μ₂') := by
  refine ⟨fun e ↦ ?_⟩
  have ht := Quandle.type_congr e
  rw [type_diagClass_eq_of_isPrimitiveRoot hp hprim, type_diagClass_eq_top hnroot] at ht
  exact ENat.natCast_ne_top p ht

/-- If `(μ₂ : ℂ) / (μ₁ : ℂ)` is a primitive `p`-th root of unity (`0 < p`) and
`(μ₂' : ℂ) / (μ₁' : ℂ)` is a primitive `q`-th root of unity (`0 < q`) with `p ≠ q`, then
`diagClass μ₁ μ₂` and `diagClass μ₁' μ₂'` are not isomorphic. -/
theorem isEmpty_diagClass_equiv_of_isPrimitiveRoot_ne {μ₁ μ₂ μ₁' μ₂' : ℂˣ}
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q)
    (hprim : IsPrimitiveRoot ((μ₂ : ℂ) / (μ₁ : ℂ)) p)
    (hprim' : IsPrimitiveRoot ((μ₂' : ℂ) / (μ₁' : ℂ)) q) :
    IsEmpty (diagClass μ₁ μ₂ ≃◃ diagClass μ₁' μ₂') := by
  refine ⟨fun e ↦ hpq ?_⟩
  have ht := Quandle.type_congr e
  rw [type_diagClass_eq_of_isPrimitiveRoot hp hprim,
    type_diagClass_eq_of_isPrimitiveRoot hq hprim'] at ht
  exact Nat.cast_inj.mp ht

end TypeDiagonal

/-! ### Power Isomorphisms and Root Non-Isomorphism -/

section PowerEquivs

private lemma pow_mem_diagClass_one (μ : ℂˣ) (n : ℕ) {x : Quandle.ConjN (-1) (GL (Fin 2) ℂ)}
    (hx : x ∈ diagClass 1 μ) :
    Quandle.ConjN.ofVal (x.val ^ n) ∈ diagClass 1 (μ ^ n) := by
  obtain ⟨P, hP⟩ := isConj_iff.mp (mem_diagClass_iff.mp hx)
  exact mem_diagClass_iff.mpr <|
    isConj_iff.mpr ⟨P, by rw [← conj_pow, hP, diagGL_pair_pow, one_pow]⟩

private lemma pow_bijective_diagClass_one {μ : ℂˣ}
    (hμ : ¬ ∃ k : ℕ, 0 < k ∧ (μ : ℂ) ^ k = 1) {n : ℕ} (hn : 0 < n) :
    Function.Bijective (fun x : diagClass 1 μ ↦
      (⟨Quandle.ConjN.ofVal (x.1.val ^ n), pow_mem_diagClass_one μ n x.2⟩ :
        diagClass 1 (μ ^ n))) := by
  have hμn_ne : (1 : ℂˣ) ≠ μ ^ n := fun h1 ↦
    hμ ⟨n, hn, by simpa [Units.val_pow_eq_pow_val] using (congrArg Units.val h1).symm⟩
  have base_uniq : ∀ C : GL (Fin 2) ℂ, IsConj C (TauCeti.diagGL ![1, μ]) →
      C ^ n = TauCeti.diagGL ![1, μ ^ n] → C = TauCeti.diagGL ![1, μ] := by
    intro C hC_conj hC_pow
    have hcomm : Commute (TauCeti.diagGL ![1, μ ^ n]) C := by
      rw [← hC_pow]; exact Commute.pow_left (Commute.refl C) n
    have hcent : C ∈ Subgroup.centralizer {TauCeti.diagGL ![1, μ ^ n]} :=
      Subgroup.mem_centralizer_iff.mpr fun _ hd ↦ by
        rw [Set.mem_singleton_iff.mp hd]; exact hcomm
    rw [TauCeti.centralizer_diagGL (t := ![1, μ ^ n]) hμn_ne] at hcent
    rcases diagClass_eq_diagGL_or_swap_of_isDiag hcent hC_conj with hC | hC
    · exact hC
    · rw [hC, diagGL_pair_pow, one_pow] at hC_pow
      have h0 := congrFun (TauCeti.diagGL_injective hC_pow) 0
      exact absurd (by simpa using h0.symm : (1 : ℂˣ) = μ ^ n) hμn_ne
  refine ⟨fun x₁ x₂ hx ↦ ?_, fun y ↦ ?_⟩
  · have hpow_eq : x₁.1.val ^ n = x₂.1.val ^ n := congrArg (·.1.val) hx
    obtain ⟨P, hP⟩ := isConj_iff.mp (mem_diagClass_iff.mp x₂.2)
    let C : GL (Fin 2) ℂ := P * x₁.1.val * P⁻¹
    have hC_conj : IsConj C (TauCeti.diagGL ![1, μ]) :=
      (isConj_iff.mpr ⟨P, rfl⟩).symm.trans (mem_diagClass_iff.mp x₁.2)
    have hC_pow : C ^ n = TauCeti.diagGL ![1, μ ^ n] := by
      rw [conj_pow, hpow_eq, ← conj_pow, hP, diagGL_pair_pow, one_pow]
    have hC_eq : P * x₁.1.val * P⁻¹ = P * x₂.1.val * P⁻¹ :=
      (base_uniq C hC_conj hC_pow).trans hP.symm
    refine Subtype.ext <| Quandle.ConjN.ext <| ?_
    calc
      x₁.1.val = P⁻¹ * (P * x₁.1.val * P⁻¹) * P := by group
      _ = x₂.1.val := by rw [hC_eq]; group
  · obtain ⟨P, hP⟩ := isConj_iff.mp (mem_diagClass_iff.mp y.2)
    let A : GL (Fin 2) ℂ := P⁻¹ * TauCeti.diagGL ![1, μ] * P
    have hA_mem : Quandle.ConjN.ofVal A ∈ diagClass 1 μ :=
      mem_diagClass_iff.mpr <|
        isConj_iff.mpr ⟨P, by change P * (P⁻¹ * _ * P) * P⁻¹ = _; group⟩
    refine ⟨⟨Quandle.ConjN.ofVal A, hA_mem⟩, Subtype.ext <| Quandle.ConjN.ext <| ?_⟩
    change (P⁻¹ * TauCeti.diagGL ![1, μ] * P) ^ n = y.1.val
    calc
      (P⁻¹ * TauCeti.diagGL ![1, μ] * P) ^ n = P⁻¹ * (TauCeti.diagGL ![1, μ] ^ n) * P := by
        simpa [inv_inv] using conj_pow (a := P⁻¹) (b := TauCeti.diagGL ![1, μ]) (i := n)
      _ = P⁻¹ * (P * y.1.val * P⁻¹) * P := by rw [diagGL_pair_pow, one_pow, hP]
      _ = y.1.val := by group

/-- Explicit quandle isomorphism `diagClass 1 (μ ^ n) ≃◃ diagClass 1 (μ' ^ n)` induced by an
isomorphism `e : diagClass 1 μ ≃◃ diagClass 1 μ'` when `μ` is not a root of unity and `0 < n`. -/
noncomputable def diagClassOnePowEquiv {μ μ' : ℂˣ}
    (e : diagClass 1 μ ≃◃ diagClass 1 μ')
    (hμ : ¬ ∃ k : ℕ, 0 < k ∧ (μ : ℂ) ^ k = 1) {n : ℕ} (hn : 0 < n) :
    diagClass 1 (μ ^ n) ≃◃ diagClass 1 (μ' ^ n) := by
  have hμ' : ¬ ∃ k : ℕ, 0 < k ∧ (μ' : ℂ) ^ k = 1 := by
    rintro ⟨k, hk, hk1⟩
    have hnq' : Quandle.IsNQuandle k (diagClass 1 μ') :=
      (isNQuandle_diagClass_iff 1 μ' k).mpr (by simpa using hk1)
    have hpow := (isNQuandle_diagClass_iff 1 μ k).mp ((Quandle.isNQuandle_congr e).mpr hnq')
    exact hμ ⟨k, hk, by simpa using hpow⟩
  let pμ : diagClass 1 μ ≃ diagClass 1 (μ ^ n) :=
    Equiv.ofBijective _ (pow_bijective_diagClass_one hμ hn)
  let pμ' : diagClass 1 μ' ≃ diagClass 1 (μ' ^ n) :=
    Equiv.ofBijective _ (pow_bijective_diagClass_one hμ' hn)
  have hpμ_val : ∀ x : diagClass 1 μ, (pμ x).1.val = x.1.val ^ n := fun _ ↦ rfl
  have hpμ'_val : ∀ x : diagClass 1 μ', (pμ' x).1.val = x.1.val ^ n := fun _ ↦ rfl
  refine { pμ.symm.trans (e.toEquiv.trans pμ') with map_act' := ?_ }
  intro Q P
  obtain ⟨B, rfl⟩ := pμ.surjective Q
  obtain ⟨A, rfl⟩ := pμ.surjective P
  have hQP : pμ B ◃ pμ A = pμ ((Rack.innerAut B ^ n) A) := Subtype.ext <| Quandle.ConjN.ext <| by
    rw [Subrack.coe_act, conjNNegOne_act_val, hpμ_val, hpμ_val, hpμ_val,
      pow_innerAut_subquandle_val]
    simpa [inv_inv] using (conj_pow (a := (B.1.val ^ n)⁻¹) (b := A.1.val) (i := n)).symm
  dsimp
  rw [hQP, pμ.symm_apply_apply, pμ.symm_apply_apply, pμ.symm_apply_apply,
    ← ShelfEquiv.coe_toShelfHom e, map_pow_innerAut e.toShelfHom B A n, ShelfEquiv.coe_toShelfHom]
  refine Subtype.ext <| Quandle.ConjN.ext <| ?_
  rw [hpμ'_val, pow_innerAut_subquandle_val, Subrack.coe_act, conjNNegOne_act_val,
    hpμ'_val, hpμ'_val]
  simpa [inv_inv] using conj_pow (a := ((e B).1.val ^ n)⁻¹) (b := (e A).1.val) (i := n)

/-- If `diagClass 1 μ` is isomorphic to `diagClass 1 μ'` and `μ` is not a root of unity, then
`diagClass 1 (μ ^ n)` is isomorphic to `diagClass 1 (μ' ^ n)` for every positive integer `n`. -/
theorem nonempty_diagClass_one_pow_equiv {μ μ' : ℂˣ}
    (he : Nonempty (diagClass 1 μ ≃◃ diagClass 1 μ'))
    (hμ : ¬ ∃ k : ℕ, 0 < k ∧ (μ : ℂ) ^ k = 1) {n : ℕ} (hn : 0 < n) :
    Nonempty (diagClass 1 (μ ^ n) ≃◃ diagClass 1 (μ' ^ n)) :=
  he.map fun e ↦ diagClassOnePowEquiv e hμ hn

/-- Explicit quandle isomorphism `diagClass (μ₁ ^ n) (μ₂ ^ n) ≃◃ diagClass (μ₁' ^ n) (μ₂' ^ n)`
induced by `e : diagClass μ₁ μ₂ ≃◃ diagClass μ₁' μ₂'` when `(μ₂ : ℂ) / (μ₁ : ℂ)` is not a root of
unity and `0 < n`. -/
noncomputable def diagClassPowEquiv {μ₁ μ₂ μ₁' μ₂' : ℂˣ}
    (e : diagClass μ₁ μ₂ ≃◃ diagClass μ₁' μ₂')
    (h : ¬ ∃ k : ℕ, 0 < k ∧ ((μ₂ : ℂ) / (μ₁ : ℂ)) ^ k = 1) {n : ℕ} (hn : 0 < n) :
    diagClass (μ₁ ^ n) (μ₂ ^ n) ≃◃ diagClass (μ₁' ^ n) (μ₂' ^ n) := by
  let eL := (diagClassScaleEquiv 1 (μ₂ / μ₁) μ₁).trans
    (diagClassCastEquiv (mul_one μ₁) (by rw [mul_comm, div_mul_cancel]))
  let eR := (diagClassScaleEquiv μ₁' μ₂' μ₁'⁻¹).trans
    (diagClassCastEquiv (inv_mul_cancel μ₁') (inv_mul_eq_div μ₁' μ₂'))
  have hdiv : ((μ₂ / μ₁ : ℂˣ) : ℂ) = (μ₂ : ℂ) / (μ₁ : ℂ) := by
    rw [div_eq_mul_inv, Units.val_mul, Units.val_inv_eq_inv_val, ← div_eq_mul_inv]
  let ePow := diagClassOnePowEquiv (eL.trans (e.trans eR)) (by rwa [hdiv]) hn
  let sL := ((diagClassScaleEquiv 1 ((μ₂ / μ₁) ^ n) (μ₁ ^ n)).trans
    (diagClassCastEquiv (mul_one _) (by rw [div_pow, mul_comm, div_mul_cancel]))).symm
  let sR := (diagClassScaleEquiv 1 ((μ₂' / μ₁') ^ n) (μ₁' ^ n)).trans
    (diagClassCastEquiv (mul_one _) (by rw [div_pow, mul_comm, div_mul_cancel]))
  exact sL.trans (ePow.trans sR)

/-- If `diagClass μ₁ μ₂` is isomorphic to `diagClass μ₁' μ₂'` and `(μ₂ : ℂ) / (μ₁ : ℂ)` is not a
root of unity, then `diagClass (μ₁ ^ n) (μ₂ ^ n)` is isomorphic to `diagClass (μ₁' ^ n) (μ₂' ^ n)`
for every positive integer `n`. -/
theorem nonempty_diagClass_pow_equiv {μ₁ μ₂ μ₁' μ₂' : ℂˣ}
    (he : Nonempty (diagClass μ₁ μ₂ ≃◃ diagClass μ₁' μ₂'))
    (h : ¬ ∃ k : ℕ, 0 < k ∧ ((μ₂ : ℂ) / (μ₁ : ℂ)) ^ k = 1) {n : ℕ} (hn : 0 < n) :
    Nonempty (diagClass (μ₁ ^ n) (μ₂ ^ n) ≃◃ diagClass (μ₁' ^ n) (μ₂' ^ n)) :=
  he.map fun e ↦ diagClassPowEquiv e h hn

/-- If `(μ₂ : ℂ) / (μ₁ : ℂ)` is not a root of unity and `diagClass μ₁ μ₂` is not isomorphic to
`diagClass μ₁' μ₂'`, then for any positive integer `n` and any `n`-th roots `ν₁, ν₂, ν₁', ν₂' : ℂˣ`
of `μ₁, μ₂, μ₁', μ₂'`, `diagClass ν₁ ν₂` is not isomorphic to `diagClass ν₁' ν₂'`. -/
theorem isEmpty_diagClass_nthRoot_equiv {μ₁ μ₂ μ₁' μ₂' ν₁ ν₂ ν₁' ν₂' : ℂˣ}
    (h : ¬ ∃ k : ℕ, 0 < k ∧ ((μ₂ : ℂ) / (μ₁ : ℂ)) ^ k = 1)
    (hne : IsEmpty (diagClass μ₁ μ₂ ≃◃ diagClass μ₁' μ₂')) {n : ℕ} (hn : 0 < n)
    (hν₁ : ν₁ ^ n = μ₁) (hν₂ : ν₂ ^ n = μ₂) (hν₁' : ν₁' ^ n = μ₁') (hν₂' : ν₂' ^ n = μ₂') :
    IsEmpty (diagClass ν₁ ν₂ ≃◃ diagClass ν₁' ν₂') := by
  refine ⟨fun e ↦ ?_⟩
  have hν_root : ¬ ∃ k : ℕ, 0 < k ∧ ((ν₂ : ℂ) / (ν₁ : ℂ)) ^ k = 1 := fun ⟨k, hk, hmk⟩ ↦
    h ⟨k, hk, by
      rw [show (μ₁ : ℂ) = (ν₁ : ℂ) ^ n by rw [← hν₁, Units.val_pow_eq_pow_val],
        show (μ₂ : ℂ) = (ν₂ : ℂ) ^ n by rw [← hν₂, Units.val_pow_eq_pow_val],
        ← div_pow, ← pow_mul, mul_comm, pow_mul, hmk, one_pow]⟩
  obtain ⟨e_pow⟩ := nonempty_diagClass_pow_equiv ⟨e⟩ hν_root hn
  rw [hν₁, hν₂, hν₁', hν₂'] at e_pow
  exact hne.false e_pow

end PowerEquivs

/-! ### Maximal Trivial Subquandles -/

section MaximalTrivialSubquandles

private lemma commute_of_diag_pair {μ₁ μ₂ : ℂˣ} {x y : diagClass μ₁ μ₂}
    (hx : x.1.val = TauCeti.diagGL ![μ₁, μ₂] ∨ x.1.val = TauCeti.diagGL ![μ₂, μ₁])
    (hy : y.1.val = TauCeti.diagGL ![μ₁, μ₂] ∨ y.1.val = TauCeti.diagGL ![μ₂, μ₁]) :
    Commute x.1.val y.1.val := by
  have hxT : x.1.val ∈ TauCeti.diagonalTorus ℂ 2 := by
    rcases hx with h | h <;> exact TauCeti.mem_diagonalTorus_iff_exists_diagGL.mpr ⟨_, h.symm⟩
  have hyT : y.1.val ∈ TauCeti.diagonalTorus ℂ 2 := by
    rcases hy with h | h <;> exact TauCeti.mem_diagonalTorus_iff_exists_diagGL.mpr ⟨_, h.symm⟩
  exact setLike_mul_comm hxT hyT

/-- Two-element diagonal subquandle `{D(μ₁, μ₂), D(μ₂, μ₁)}` of `diagClass μ₁ μ₂`. -/
def diagPairSubquandle (μ₁ μ₂ : ℂˣ) : Subquandle (diagClass μ₁ μ₂) where
  carrier := {x | x.1.val = TauCeti.diagGL ![μ₁, μ₂] ∨ x.1.val = TauCeti.diagGL ![μ₂, μ₁]}
  act_mem' hx hy := by rwa [subrack_act_eq_right_iff_commute.mpr (commute_of_diag_pair hx hy)]
  invAct_mem' {x y} hx hy := by
    have hinv : x ◃⁻¹ y = y := by
      rw [← Rack.left_cancel x, Rack.act_invAct_eq]
      exact (subrack_act_eq_right_iff_commute.mpr (commute_of_diag_pair hx hy)).symm
    rwa [hinv]

/-- Definitional unfolding of `diagPairSubquandle`. -/
theorem diagPairSubquandle_def (μ₁ μ₂ : ℂˣ) :
    (diagPairSubquandle μ₁ μ₂ : Set (diagClass μ₁ μ₂)) =
      {x | x.1.val = TauCeti.diagGL ![μ₁, μ₂] ∨ x.1.val = TauCeti.diagGL ![μ₂, μ₁]} := by rfl

/-- Membership in `diagPairSubquandle μ₁ μ₂` characterizes the two diagonal matrices in
`diagClass μ₁ μ₂`. -/
@[simp, grind =]
theorem mem_diagPairSubquandle {μ₁ μ₂ : ℂˣ} {x : diagClass μ₁ μ₂} :
    x ∈ diagPairSubquandle μ₁ μ₂ ↔
      x.1.val = TauCeti.diagGL ![μ₁, μ₂] ∨ x.1.val = TauCeti.diagGL ![μ₂, μ₁] := Iff.rfl

/-- `diagPairSubquandle μ₁ μ₂` is a trivial quandle. -/
theorem isTrivial_diagPairSubquandle (μ₁ μ₂ : ℂˣ) :
    Shelf.IsTrivial (diagPairSubquandle μ₁ μ₂) := fun x y ↦
  Subtype.ext (subrack_act_eq_right_iff_commute.mpr (commute_of_diag_pair x.2 y.2))

private noncomputable def boolEquivDiagPairSubquandle {μ₁ μ₂ : ℂˣ} (h : μ₁ ≠ μ₂) :
    Bool ≃ diagPairSubquandle μ₁ μ₂ := by
  let d₁ : diagPairSubquandle μ₁ μ₂ :=
    ⟨⟨Quandle.ConjN.ofVal (TauCeti.diagGL ![μ₁, μ₂]), mem_diagClass_self μ₁ μ₂⟩, Or.inl rfl⟩
  let d₂ : diagPairSubquandle μ₁ μ₂ :=
    ⟨⟨Quandle.ConjN.ofVal (TauCeti.diagGL ![μ₂, μ₁]), diagGL_swap_mem_diagClass μ₁ μ₂⟩, Or.inr rfl⟩
  refine Equiv.ofBijective (fun b ↦ cond b d₁ d₂) ⟨fun b₁ b₂ hb ↦ ?_, fun z ↦ ?_⟩
  · cases b₁ <;> cases b₂
    · rfl
    · exact absurd (congrFun (TauCeti.diagGL_injective (congrArg (·.1.1.val) hb)) 0).symm h
    · exact absurd (congrFun (TauCeti.diagGL_injective (congrArg (·.1.1.val) hb)) 0) h
    · rfl
  · rcases z.2 with hz | hz
    · exact ⟨true, Subtype.ext (Subtype.ext (Quandle.ConjN.ext hz.symm))⟩
    · exact ⟨false, Subtype.ext (Subtype.ext (Quandle.ConjN.ext hz.symm))⟩

/-- For distinct `μ₁ ≠ μ₂ : ℂˣ`, `diagPairSubquandle μ₁ μ₂` has cardinality `2`. -/
theorem natCard_diagPairSubquandle {μ₁ μ₂ : ℂˣ} (h : μ₁ ≠ μ₂) :
    Nat.card (diagPairSubquandle μ₁ μ₂) = 2 := by
  rw [← Nat.card_congr (boolEquivDiagPairSubquandle h)]
  simp

private lemma trivial_diagClass_cover_bool {μ₁ μ₂ : ℂˣ}
    (T : Subquandle (diagClass μ₁ μ₂)) (hT : Shelf.IsTrivial T) :
    Subsingleton T ∨ ∃ g : Bool → T, Function.Surjective g := by
  have pair_comm : ∀ a b : T, Commute a.1.1.val b.1.1.val := fun a b ↦ by
    rw [← subrack_act_eq_right_iff_commute, ← Subrack.coe_act, hT a b]
  by_cases hne : Nonempty T
  · obtain ⟨a⟩ := hne
    by_cases h2 : ∃ b : T, b ≠ a
    · obtain ⟨b, hba⟩ := h2
      refine Or.inr ⟨fun z ↦ cond z a b, fun c ↦ ?_⟩
      rcases commute_triple_eq_in_diagClass (pair_comm a b) (pair_comm a c) with h | h | h
      · exact absurd (Subtype.ext h).symm hba
      · exact ⟨true, Subtype.ext h⟩
      · exact ⟨false, Subtype.ext h⟩
    · push Not at h2
      exact Or.inl ⟨fun x y ↦ (h2 x).trans (h2 y).symm⟩
  · rw [not_nonempty_iff] at hne
    exact Or.inl inferInstance

/-- Every trivial subquandle `T` of `diagClass μ₁ μ₂` is finite of cardinality at most `2`. -/
theorem finite_and_natCard_le_two_of_isTrivial_diagClass {μ₁ μ₂ : ℂˣ}
    (T : Subquandle (diagClass μ₁ μ₂)) (hT : Shelf.IsTrivial T) :
    Finite T ∧ Nat.card T ≤ 2 := by
  rcases trivial_diagClass_cover_bool T hT with hsub | ⟨g, hg⟩
  · exact ⟨Finite.of_subsingleton, (Nat.card_le_card_of_injective (fun _ : T ↦ true)
      (fun x y _ ↦ Subsingleton.elim x y)).trans (by simp)⟩
  · exact ⟨Finite.of_surjective g hg, (Nat.card_le_card_of_surjective g hg).trans (by simp)⟩

/-- For distinct `μ₁ ≠ μ₂ : ℂˣ`, the greatest cardinality among trivial subquandles of
`diagClass μ₁ μ₂` is `2`. -/
theorem isGreatest_card_trivial_subquandle_diagClass {μ₁ μ₂ : ℂˣ} (h : μ₁ ≠ μ₂) :
    IsGreatest
      {c : Cardinal | ∃ T : Subquandle (diagClass μ₁ μ₂), Shelf.IsTrivial T ∧ #T = c} 2 := by
  refine ⟨⟨diagPairSubquandle μ₁ μ₂, isTrivial_diagPairSubquandle μ₁ μ₂, ?_⟩, ?_⟩
  · rw [← Cardinal.mk_congr (boolEquivDiagPairSubquandle h)]
    simp
  · rintro c ⟨T, hT, rfl⟩
    rcases trivial_diagClass_cover_bool T hT with hsub | ⟨g, hg⟩
    · exact (Cardinal.mk_le_of_injective (f := fun _ : T ↦ true)
        (fun x y _ ↦ Subsingleton.elim x y)).trans (by simp)
    · exact (Cardinal.mk_le_of_surjective hg).trans (by simp)

private lemma commute_of_jordan_upper {μ : ℂˣ} {x y : jordanClass μ}
    (hx : ∃ α : ℂˣ, x.1.val = TauCeti.jordanGL μ (α : ℂ))
    (hy : ∃ α : ℂˣ, y.1.val = TauCeti.jordanGL μ (α : ℂ)) : Commute x.1.val y.1.val := by
  obtain ⟨α, hα⟩ := hx
  obtain ⟨β, hβ⟩ := hy
  rw [hα, hβ]
  exact setLike_mul_comm (TauCeti.jordanGL_mem_gl2ScalarUnipotent μ (α : ℂ))
    (TauCeti.jordanGL_mem_gl2ScalarUnipotent μ (β : ℂ))

/-- Upper-triangular Jordan subquandle `{jordanGL μ α | α ∈ ℂˣ}` inside `jordanClass μ`. -/
def jordanUpperSubquandle (μ : ℂˣ) : Subquandle (jordanClass μ) where
  carrier := {x | ∃ α : ℂˣ, x.1.val = TauCeti.jordanGL μ (α : ℂ)}
  act_mem' hx hy := by rwa [subrack_act_eq_right_iff_commute.mpr (commute_of_jordan_upper hx hy)]
  invAct_mem' {x y} hx hy := by
    have hinv : x ◃⁻¹ y = y := by
      rw [← Rack.left_cancel x, Rack.act_invAct_eq]
      exact (subrack_act_eq_right_iff_commute.mpr (commute_of_jordan_upper hx hy)).symm
    rwa [hinv]

/-- Definitional unfolding of `jordanUpperSubquandle`. -/
theorem jordanUpperSubquandle_def (μ : ℂˣ) :
    (jordanUpperSubquandle μ : Set (jordanClass μ)) =
      {x | ∃ α : ℂˣ, x.1.val = TauCeti.jordanGL μ (α : ℂ)} := by rfl

/-- Membership in `jordanUpperSubquandle μ` characterizes Jordan blocks `jordanGL μ α` with
`α : ℂˣ`. -/
@[simp, grind =]
theorem mem_jordanUpperSubquandle {μ : ℂˣ} {x : jordanClass μ} :
    x ∈ jordanUpperSubquandle μ ↔ ∃ α : ℂˣ, x.1.val = TauCeti.jordanGL μ (α : ℂ) := Iff.rfl

/-- `jordanUpperSubquandle μ` is a trivial quandle. -/
theorem isTrivial_jordanUpperSubquandle (μ : ℂˣ) :
    Shelf.IsTrivial (jordanUpperSubquandle μ) := fun x y ↦
  Subtype.ext (subrack_act_eq_right_iff_commute.mpr (commute_of_jordan_upper x.2 y.2))

private lemma card_complex_eq_card_real : #ℂ = #ℝ := by
  rw [Cardinal.mk_congr Complex.equivRealProd, Cardinal.mk_prod, Cardinal.lift_id]
  exact Cardinal.mul_eq_self (Cardinal.aleph0_le_mk ℝ)

/-- `jordanUpperSubquandle μ` has cardinality `#ℝ`. -/
theorem card_jordanUpperSubquandle (μ : ℂˣ) : #(jordanUpperSubquandle μ) = #ℝ := by
  have heq : ℂˣ ≃ jordanUpperSubquandle μ :=
    Equiv.ofBijective
      (fun α ↦ ⟨⟨Quandle.ConjN.ofVal (TauCeti.jordanGL μ (α : ℂ)),
        jordanGL_mem_jordanClass μ α⟩, α, rfl⟩)
      ⟨fun _ _ h ↦ Units.ext (TauCeti.jordanGL_injective2 (congrArg (·.1.1.val) h)).2,
       fun ⟨⟨_, _⟩, α, hα⟩ ↦ ⟨α, Subtype.ext (Subtype.ext (Quandle.ConjN.ext hα.symm))⟩⟩
  rw [← Cardinal.mk_congr heq]
  refine le_antisymm ((Cardinal.mk_le_of_injective Units.val_injective).trans
    (le_of_eq card_complex_eq_card_real)) ?_
  refine Cardinal.mk_le_of_injective
    (f := fun r : ℝ ↦ Units.mk0 (⟨r, 1⟩ : ℂ) (fun h ↦ one_ne_zero (congrArg Complex.im h)))
    (fun _ _ hr ↦ congrArg (fun u : ℂˣ ↦ (u : ℂ).re) hr)

/-- Every subquandle `T` of `jordanClass μ` has cardinality at most `#ℝ`. -/
theorem card_le_real_of_subquandle_jordanClass {μ : ℂˣ} (T : Subquandle (jordanClass μ)) :
    #T ≤ #ℝ := by
  let f : T → (ℂ × ℂ) × (ℂ × ℂ) := fun z ↦
    let M : Matrix (Fin 2) (Fin 2) ℂ := z.1.1.val
    ((M 0 0, M 0 1), (M 1 0, M 1 1))
  have hf : Function.Injective f := fun z₁ z₂ hz ↦ by
    apply Subtype.ext
    apply Subtype.ext
    apply Quandle.ConjN.ext
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j
    · exact congrArg (Prod.fst ∘ Prod.fst) hz
    · exact congrArg (Prod.snd ∘ Prod.fst) hz
    · exact congrArg (Prod.fst ∘ Prod.snd) hz
    · exact congrArg (Prod.snd ∘ Prod.snd) hz
  have h2 : #(ℂ × ℂ) = #ℝ := by
    rw [Cardinal.mk_prod, Cardinal.lift_id', card_complex_eq_card_real]
    exact Cardinal.mul_eq_self (Cardinal.aleph0_le_mk ℝ)
  have hprod : #((ℂ × ℂ) × (ℂ × ℂ)) = #ℝ := by
    rw [Cardinal.mk_prod, Cardinal.lift_id', h2]
    exact Cardinal.mul_eq_self (Cardinal.aleph0_le_mk ℝ)
  exact (Cardinal.mk_le_of_injective hf).trans (le_of_eq hprod)

/-- For every `μ : ℂˣ`, the greatest cardinality among trivial subquandles of `jordanClass μ`
equals `#ℝ`. -/
theorem isGreatest_card_trivial_subquandle_jordanClass (μ : ℂˣ) :
    IsGreatest {c : Cardinal | ∃ T : Subquandle (jordanClass μ), Shelf.IsTrivial T ∧ #T = c} #ℝ :=
  ⟨⟨jordanUpperSubquandle μ, isTrivial_jordanUpperSubquandle μ, card_jordanUpperSubquandle μ⟩,
    by rintro _ ⟨T, _, rfl⟩; exact card_le_real_of_subquandle_jordanClass T⟩

end MaximalTrivialSubquandles

end Papers.arxiv_2211_13360
