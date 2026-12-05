module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ceballos, David A. Towers, "Abelian
   subalgebras and ideals of maximal dimension in Zinbiel algebras", arXiv:2202.03214,
   https://arxiv.org/abs/2202.03214, DOI: https://doi.org/10.1080/00927872.2022.2134409.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03214.Basic
public import Mathlib.Basic.Complex.Basic

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Maximal Subalgebras and Codimension-Two Abelian Subalgebras in Zinbiel Algebras

Formalization of Section 3 (`main.tex`:98–167) of Ceballos–Towers (`arXiv:2202.03214`):
maximal subalgebras, quotient Zinbiel algebras, codimension-one maximal subalgebras in
supersolvable Zinbiel algebras, the dichotomy $\beta(Z) \in \{n - 2, n - 3\}$ when
$\alpha(Z) = n - 2$, and the six-dimensional complex example with $\alpha(Z) = 4, \beta(Z) = 3$.

## Main declarations

- `Papers.arxiv_2202_03214.IsMaximalSubalgebra`, `quotientAlg`
- `Papers.arxiv_2202_03214.IsSubalgebra.one_dim_isAbelian`,
  `Papers.arxiv_2202_03214.IsIdeal.codim_one_prec_self_mem`,
  `Papers.arxiv_2202_03214.IsSupersolvable.one_le_betaInv`,
  `Papers.arxiv_2202_03214.IsSupersolvable.quotient_chain_one`
- `Papers.arxiv_2202_03214.IsSupersolvable.maximalSubalgebra_codim_one` (`main.tex`:101–102)
- `Papers.arxiv_2202_03214.betaInv_eq_sub_two_or_sub_three` (, `main.tex`:106–107)
- `Papers.arxiv_2202_03214.exDim6`, `isNilpotent_exDim6`, `isSupersolvable_exDim6`,
  `alphaInv_exDim6`, `betaInv_exDim6` (`main.tex`:152–167)

## Source correspondence

- `main.tex`:
  - Section 3 (L101–104): maximal subalgebras of supersolvable Zinbiel algebras have codimension 1.
  - Section 3 (L106–148): Theorem .
  - Section 3 (L152–167): six-dimensional complex example with $\alpha(Z) = 4$ and $\beta(Z) = 3$.
-/

public section

namespace Papers.arxiv_2202_03214

/-! ### 1. Maximal subalgebras and quotient Zinbiel algebras -/

section MaximalAndQuotient

variable {R A : Type*}

/-- A submodule `M` is a maximal subalgebra of `Z` if it is a proper subalgebra (`M < ⊤`) with no
strictly intermediate subalgebras. -/
def IsMaximalSubalgebra [CommSemiring R] [AddCommMonoid A] [Module R A]
    (Z : ZinbielAlgebra R A) (M : Submodule R A) : Prop :=
  IsSubalgebra Z M ∧ M < ⊤ ∧ ∀ S : Submodule R A, IsSubalgebra Z S → M ≤ S → S = M ∨ S = ⊤

theorem isMaximalSubalgebra_def [CommSemiring R] [AddCommMonoid A] [Module R A]
    (Z : ZinbielAlgebra R A) (M : Submodule R A) :
    IsMaximalSubalgebra Z M =
      (IsSubalgebra Z M ∧ M < ⊤ ∧
        ∀ S : Submodule R A, IsSubalgebra Z S → M ≤ S → S = M ∨ S = ⊤) := by rfl

@[simp] theorem isMaximalSubalgebra_iff [CommSemiring R] [AddCommMonoid A] [Module R A]
    {Z : ZinbielAlgebra R A} {M : Submodule R A} :
    IsMaximalSubalgebra Z M ↔
      IsSubalgebra Z M ∧ M < ⊤ ∧
        ∀ S : Submodule R A, IsSubalgebra Z S → M ≤ S → S = M ∨ S = ⊤ := Iff.rfl

theorem IsMaximalSubalgebra.isSubalgebra [CommSemiring R] [AddCommMonoid A] [Module R A]
    {Z : ZinbielAlgebra R A} {M : Submodule R A} (hM : IsMaximalSubalgebra Z M) :
    IsSubalgebra Z M := hM.1

theorem IsMaximalSubalgebra.lt_top [CommSemiring R] [AddCommMonoid A] [Module R A]
    {Z : ZinbielAlgebra R A} {M : Submodule R A} (hM : IsMaximalSubalgebra Z M) :
    M < ⊤ := hM.2.1

theorem IsMaximalSubalgebra.ne_top [CommSemiring R] [AddCommMonoid A] [Module R A]
    {Z : ZinbielAlgebra R A} {M : Submodule R A} (hM : IsMaximalSubalgebra Z M) :
    M ≠ ⊤ := hM.lt_top.ne

theorem IsMaximalSubalgebra.eq_or_eq_top [CommSemiring R] [AddCommMonoid A] [Module R A]
    {Z : ZinbielAlgebra R A} {M S : Submodule R A} (hM : IsMaximalSubalgebra Z M)
    (hS : IsSubalgebra Z S) (hle : M ≤ S) : S = M ∨ S = ⊤ := hM.2.2 S hS hle

private noncomputable def quotientPrecRight [CommRing R] [AddCommGroup A] [Module R A]
    (Z : ZinbielAlgebra R A) {I : Submodule R A} (hI : IsIdeal Z I) (x : A) :
    (A ⧸ I) →ₗ[R] (A ⧸ I) :=
  I.liftQ (I.mkQ.comp (Z.prec x)) fun y hy ↦ by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact ((isIdeal_iff.mp hI) y hy x).2

private noncomputable def quotientPrec [CommRing R] [AddCommGroup A] [Module R A]
    (Z : ZinbielAlgebra R A) {I : Submodule R A} (hI : IsIdeal Z I) :
    (A ⧸ I) →ₗ[R] (A ⧸ I) →ₗ[R] (A ⧸ I) :=
  I.liftQ
    { toFun := quotientPrecRight Z hI
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun q ↦ by
        obtain ⟨y, rfl⟩ := I.mkQ_surjective q
        simp [quotientPrecRight]
      map_smul' := fun r x ↦ LinearMap.ext fun q ↦ by
        obtain ⟨y, rfl⟩ := I.mkQ_surjective q
        simp [quotientPrecRight] }
    fun x hx ↦ by
      rw [LinearMap.mem_ker]
      refine LinearMap.ext fun q ↦ ?_
      obtain ⟨y, rfl⟩ := I.mkQ_surjective q
      simp only [LinearMap.coe_mk, AddHom.coe_mk, quotientPrecRight, Submodule.liftQ_apply,
        LinearMap.comp_apply, LinearMap.zero_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact ((isIdeal_iff.mp hI) x hx y).1

/-- Quotient Zinbiel algebra `A ⧸ I` modulo a two-sided ideal `I`. -/
noncomputable def quotientAlg [CommRing R] [AddCommGroup A] [Module R A]
    (Z : ZinbielAlgebra R A) {I : Submodule R A} (hI : IsIdeal Z I) :
    ZinbielAlgebra R (A ⧸ I) where
  prec := quotientPrec Z hI
  prec_prec' q₁ q₂ q₃ := by
    obtain ⟨x, rfl⟩ := I.mkQ_surjective q₁
    obtain ⟨y, rfl⟩ := I.mkQ_surjective q₂
    obtain ⟨z, rfl⟩ := I.mkQ_surjective q₃
    change I.mkQ (Z.prec (Z.prec x y) z) = I.mkQ (Z.prec x (Z.prec y z + Z.prec z y))
    exact congrArg I.mkQ (Z.prec_prec x y z)

theorem quotientAlg_prec_mk [CommRing R] [AddCommGroup A] [Module R A]
    (Z : ZinbielAlgebra R A) {I : Submodule R A} (hI : IsIdeal Z I) (x y : A) :
    (quotientAlg Z hI).prec (I.mkQ x) (I.mkQ y) = I.mkQ (Z.prec x y) := by rfl

@[simp] theorem quotientAlg_prec_quotientMk [CommRing R] [AddCommGroup A] [Module R A]
    (Z : ZinbielAlgebra R A) {I : Submodule R A} (hI : IsIdeal Z I) (x y : A) :
    (quotientAlg Z hI).prec (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (Z.prec x y) := by rfl

end MaximalAndQuotient

/-! ### 2. One-dimensional subalgebras, codimension-one ideals, and supersolvability -/

section SupersolvablePrelims

universe u v
variable {F : Type u} {A : Type v} [Field F] [AddCommGroup A] [Module F A]

/-- Over any field `F`, every 1-dimensional Zinbiel subalgebra is abelian. -/
theorem IsSubalgebra.one_dim_isAbelian {Z : ZinbielAlgebra F A} {S : Submodule F A}
    (hS : IsSubalgebra Z S) (hdim : Module.finrank F S = 1) : IsAbelian Z S := by
  have hnt : Nontrivial S := Module.nontrivial_of_finrank_eq_succ hdim
  have hfin : Module.Finite F S := Module.finite_of_finrank_eq_succ hdim
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : S)
  have hspan₀ : Submodule.span F ({e₀} : Set S) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_singleton he₀, hdim]
  let e : A := e₀.1
  have heS : e ∈ S := e₀.2
  have he0 : e ≠ 0 := fun h ↦ he₀ (Subtype.ext h)
  have hmem_span : ∀ s ∈ S, ∃ a : F, s = a • e := by
    intro s hs
    have hs₀ : (⟨s, hs⟩ : S) ∈ Submodule.span F ({e₀} : Set S) := hspan₀.symm ▸ Submodule.mem_top
    rcases Submodule.mem_span_singleton.mp hs₀ with ⟨a, ha⟩
    exact ⟨a, (congrArg Subtype.val ha).symm⟩
  obtain ⟨c, hc⟩ := hmem_span (Z.prec e e) (isSubalgebra_iff.mp hS e heS e heS)
  have hid := Z.prec_prec e e e
  have hL : Z.prec (Z.prec e e) e = (c * c) • e := by
    rw [hc, map_smul, LinearMap.smul_apply, hc, smul_smul]
  have hR : Z.prec e (Z.prec e e + Z.prec e e) = (c * c + c * c) • e := by
    rw [map_add, hc, map_smul, hc, smul_smul, ← add_smul]
  rw [hL, hR] at hid
  have hc2 : c * c = 0 := by
    have hsub : (c * c + c * c - c * c) • e = 0 := by rw [sub_smul, hid, sub_self]
    rw [add_sub_cancel_right] at hsub
    exact (smul_eq_zero.mp hsub).resolve_right he0
  have hc0 : c = 0 := mul_self_eq_zero.mp hc2
  have hee : Z.prec e e = 0 := by rw [hc, hc0, zero_smul]
  rw [isAbelian_iff]
  intro x hx y hy
  obtain ⟨a, rfl⟩ := hmem_span x hx
  obtain ⟨b, rfl⟩ := hmem_span y hy
  simp [hee]

/-- For any codimension-one ideal `I` of `Z`, `Z.prec z z ∈ I` for every `z : A`. -/
theorem IsIdeal.codim_one_prec_self_mem {Z : ZinbielAlgebra F A} {I : Submodule F A}
    (hI : IsIdeal Z I) (hcod : Module.finrank F (A ⧸ I) = 1) (z : A) :
    Z.prec z z ∈ I := by
  have hdimQ : Module.finrank F (⊤ : Submodule F (A ⧸ I)) = 1 := by
    rwa [finrank_top]
  have habQ : IsAbelian (quotientAlg Z hI) ⊤ :=
    (isSubalgebra_top (quotientAlg Z hI)).one_dim_isAbelian hdimQ
  have h0 : (quotientAlg Z hI).prec (I.mkQ z) (I.mkQ z) = 0 :=
    isAbelian_iff.mp habQ (I.mkQ z) Submodule.mem_top (I.mkQ z) Submodule.mem_top
  rw [quotientAlg_prec_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
  exact h0

/-- If `Z` is supersolvable and `0 < finrank F A`, then `1 ≤ betaInv Z`. -/
theorem IsSupersolvable.one_le_betaInv [Module.Finite F A] {Z : ZinbielAlgebra F A}
    (hss : IsSupersolvable Z) (hpos : 0 < Module.finrank F A) : 1 ≤ betaInv Z := by
  rcases isSupersolvable_iff.mp hss with ⟨chain, _, _, _, hideal, hdim⟩
  let idx : Fin (Module.finrank F A + 1) := ⟨1, by omega⟩
  have hid1 : IsIdeal Z (chain idx) := hideal idx
  have hdim1 : Module.finrank F (chain idx) = 1 := hdim idx
  have hab1 : IsAbelian Z (chain idx) := hid1.isSubalgebra.one_dim_isAbelian hdim1
  calc 1 = Module.finrank F (chain idx) := hdim1.symm
    _ ≤ betaInv Z := finrank_le_betaInv hid1 hab1

/-- Quotienting a supersolvable Zinbiel algebra by a 1-dimensional ideal `I` belonging to a
supersolvable chain yields a supersolvable Zinbiel algebra. -/
theorem IsSupersolvable.quotient_chain_one [Module.Finite F A] {Z : ZinbielAlgebra F A}
    {chain : Fin (Module.finrank F A + 1) → Submodule F A}
    (htop : chain ⟨Module.finrank F A, Nat.lt_succ_self _⟩ = ⊤)
    (hmono : Monotone chain)
    (hideal : ∀ i, IsIdeal Z (chain i))
    (hdim : ∀ i, Module.finrank F (chain i) = i.1)
    (hpos : 0 < Module.finrank F A) :
    IsSupersolvable (quotientAlg Z (hideal ⟨1, by omega⟩)) := by
  have h1lt : 1 < Module.finrank F A + 1 := by omega
  have hdimI : Module.finrank F (chain ⟨1, h1lt⟩) = 1 := hdim ⟨1, h1lt⟩
  have hdimQ : Module.finrank F (A ⧸ chain ⟨1, h1lt⟩) = Module.finrank F A - 1 := by
    have hq := (chain ⟨1, h1lt⟩).finrank_quotient_add_finrank
    omega
  rw [isSupersolvable_iff]
  have hjbound : ∀ j : Fin (Module.finrank F (A ⧸ chain ⟨1, h1lt⟩) + 1),
      j.1 + 1 < Module.finrank F A + 1 := fun j ↦ by have := j.2; omega
  let qchain : Fin (Module.finrank F (A ⧸ chain ⟨1, h1lt⟩) + 1) →
      Submodule F (A ⧸ chain ⟨1, h1lt⟩) :=
    fun j ↦ (chain ⟨j.1 + 1, hjbound j⟩).map (chain ⟨1, h1lt⟩).mkQ
  refine ⟨qchain, ?_, ?_, ?_, ?_, ?_⟩
  · ext q
    simp only [qchain, Submodule.mem_map, Submodule.mem_bot, Submodule.mkQ_apply]
    refine ⟨?_, fun h ↦ ⟨0, Submodule.zero_mem _, ?_⟩⟩
    · rintro ⟨x, hx, hqx⟩
      have hx' : x ∈ chain ⟨1, h1lt⟩ := by simpa using hx
      rw [← hqx, Submodule.Quotient.mk_eq_zero]
      exact hx'
    · rw [h, Submodule.Quotient.mk_zero]
  · dsimp only [qchain]
    have hlast : (⟨(⟨Module.finrank F (A ⧸ chain ⟨1, h1lt⟩), Nat.lt_succ_self _⟩ :
        Fin (Module.finrank F (A ⧸ chain ⟨1, h1lt⟩) + 1)).1 + 1,
        hjbound ⟨Module.finrank F (A ⧸ chain ⟨1, h1lt⟩), Nat.lt_succ_self _⟩⟩ :
        Fin (Module.finrank F A + 1)) = ⟨Module.finrank F A, Nat.lt_succ_self _⟩ := by
      ext; dsimp; omega
    rw [hlast, htop, Submodule.map_top, Submodule.range_mkQ]
  · intro i j hij
    exact Submodule.map_mono (hmono (show (⟨i.1 + 1, _⟩ : Fin _) ≤ ⟨j.1 + 1, _⟩ by
      change i.1 + 1 ≤ j.1 + 1; omega))
  · intro j
    rw [isIdeal_iff]
    intro qx hqx qy
    rcases Submodule.mem_map.mp hqx with ⟨x, hx, rfl⟩
    obtain ⟨y, rfl⟩ := (chain ⟨1, h1lt⟩).mkQ_surjective qy
    rw [quotientAlg_prec_mk, quotientAlg_prec_mk]
    have hj := isIdeal_iff.mp (hideal ⟨j.1 + 1, hjbound j⟩) x hx y
    exact ⟨Submodule.mem_map_of_mem hj.1, Submodule.mem_map_of_mem hj.2⟩
  · intro j
    dsimp only [qchain]
    have hIJ : chain ⟨1, h1lt⟩ ≤ chain ⟨j.1 + 1, hjbound j⟩ :=
      hmono (show (⟨1, h1lt⟩ : Fin _) ≤ ⟨j.1 + 1, hjbound j⟩ by change 1 ≤ j.1 + 1; omega)
    let f : chain ⟨j.1 + 1, hjbound j⟩ →ₗ[F] (A ⧸ chain ⟨1, h1lt⟩) :=
      (chain ⟨1, h1lt⟩).mkQ.comp (chain ⟨j.1 + 1, hjbound j⟩).subtype
    have hrange : LinearMap.range f = (chain ⟨j.1 + 1, hjbound j⟩).map (chain ⟨1, h1lt⟩).mkQ := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    have hker_eq : LinearMap.ker f =
        (chain ⟨1, h1lt⟩).comap (chain ⟨j.1 + 1, hjbound j⟩).subtype := by
      ext x
      simp [f, Submodule.Quotient.mk_eq_zero]
    have hmap_ker :
        (LinearMap.ker f).map (chain ⟨j.1 + 1, hjbound j⟩).subtype = chain ⟨1, h1lt⟩ := by
      rw [hker_eq, Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hIJ]
    have hfin_ker : Module.finrank F (LinearMap.ker f) = 1 := by
      have heq := Submodule.finrank_map_subtype_eq (chain ⟨j.1 + 1, hjbound j⟩) (LinearMap.ker f)
      rw [hmap_ker, hdimI] at heq
      exact heq.symm
    have hsum : Module.finrank F ((chain ⟨j.1 + 1, hjbound j⟩).map (chain ⟨1, h1lt⟩).mkQ) + 1 =
        j.1 + 1 := by
      calc Module.finrank F ((chain ⟨j.1 + 1, hjbound j⟩).map (chain ⟨1, h1lt⟩).mkQ) + 1
          = Module.finrank F (LinearMap.range f) + Module.finrank F (LinearMap.ker f) :=
            congrArg₂ (· + ·) (congrArg (fun U : Submodule F _ ↦ Module.finrank F U) hrange.symm)
              hfin_ker.symm
        _ = Module.finrank F (chain ⟨j.1 + 1, hjbound j⟩) := f.finrank_range_add_finrank_ker
        _ = j.1 + 1 := hdim ⟨j.1 + 1, hjbound j⟩
    exact Nat.add_right_cancel hsum

/-- In a finite-dimensional supersolvable Zinbiel algebra over a field `F`, every maximal
subalgebra has codimension one. -/
theorem IsSupersolvable.maximalSubalgebra_codim_one [Module.Finite F A] {Z : ZinbielAlgebra F A}
    (hss : IsSupersolvable Z) {M : Submodule F A} (hM : IsMaximalSubalgebra Z M) :
    Module.finrank F (A ⧸ M) = 1 := by
  suffices ∀ (n : ℕ) (B : Type v) [AddCommGroup B] [Module F B] [Module.Finite F B]
      (W : ZinbielAlgebra F B) (N : Submodule F B),
      Module.finrank F B = n → IsSupersolvable W → IsMaximalSubalgebra W N →
      Module.finrank F (B ⧸ N) = 1 from
    this (Module.finrank F A) A Z M rfl hss hM
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro B _ _ _ W N hn hssW hN
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have htop : N = ⊤ := Submodule.eq_top_of_finrank_eq
        (le_antisymm (Submodule.finrank_le N) (by omega))
      exact (hN.ne_top htop).elim
    · have hposB : 0 < Module.finrank F B := by omega
      rcases isSupersolvable_iff.mp hssW with ⟨chain, _, htop, hmono, hideal, hdim⟩
      let idx1 : Fin (Module.finrank F B + 1) := ⟨1, by omega⟩
      let I := chain idx1
      have hI : IsIdeal W I := hideal idx1
      have hdimI : Module.finrank F I = 1 := hdim idx1
      by_cases hIN : I ≤ N
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | hgt1
        · have hB1 : Module.finrank F B = 1 := by omega
          have hN1 : Module.finrank F N = 1 :=
            le_antisymm (hB1 ▸ Submodule.finrank_le N) (hdimI ▸ Submodule.finrank_mono hIN)
          have hNtop : N = ⊤ := Submodule.eq_top_of_finrank_eq (hN1.trans hB1.symm)
          exact (hN.ne_top hNtop).elim
        · let Wq := quotientAlg W hI
          let Nq := N.map I.mkQ
          have hcomap_Nq : Nq.comap I.mkQ = N := by
            rw [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr hIN]
          have hsubNq : IsSubalgebra Wq Nq := by
            rw [isSubalgebra_iff]
            intro qx hqx qy hqy
            rcases Submodule.mem_map.mp hqx with ⟨x, hx, rfl⟩
            rcases Submodule.mem_map.mp hqy with ⟨y, hy, rfl⟩
            rw [quotientAlg_prec_mk]
            exact Submodule.mem_map_of_mem (isSubalgebra_iff.mp hN.isSubalgebra x hx y hy)
          have hltNq : Nq < ⊤ := by
            rw [lt_top_iff_ne_top]
            intro htopNq
            apply hN.ne_top
            rw [← hcomap_Nq, htopNq, Submodule.comap_top]
          have hmaxNq : IsMaximalSubalgebra Wq Nq := by
            refine isMaximalSubalgebra_iff.mpr ⟨hsubNq, hltNq, fun Sq hSq hleSq ↦ ?_⟩
            let S := Sq.comap I.mkQ
            have hsubS : IsSubalgebra W S := by
              rw [isSubalgebra_iff]
              intro x hx y hy
              rw [Submodule.mem_comap, ← quotientAlg_prec_mk W hI]
              exact isSubalgebra_iff.mp hSq (I.mkQ x) hx (I.mkQ y) hy
            have hNS : N ≤ S := by
              rw [← hcomap_Nq]
              exact Submodule.comap_mono hleSq
            rcases hN.eq_or_eq_top hsubS hNS with hSM | hStop
            · left
              have hmapEq := congrArg (Submodule.map I.mkQ) hSM
              rwa [Submodule.map_comap_eq_self (by rw [Submodule.range_mkQ]; exact le_top)]
                at hmapEq
            · right
              have hmapEq := congrArg (Submodule.map I.mkQ) hStop
              rwa [Submodule.map_comap_eq_self (by rw [Submodule.range_mkQ]; exact le_top),
                Submodule.map_top, Submodule.range_mkQ] at hmapEq
          have hdimBq : Module.finrank F (B ⧸ I) = n - 1 := by
            have := I.finrank_quotient_add_finrank
            omega
          have hssWq : IsSupersolvable Wq :=
            IsSupersolvable.quotient_chain_one htop hmono hideal hdim hposB
          have hcodNq : Module.finrank F ((B ⧸ I) ⧸ Nq) = 1 :=
            ih (n - 1) (by omega) (B ⧸ I) Wq Nq hdimBq hssWq hmaxNq
          let f : N →ₗ[F] (B ⧸ I) := I.mkQ.comp N.subtype
          have hrange : LinearMap.range f = Nq := by
            rw [LinearMap.range_comp, Submodule.range_subtype]
          have hker : LinearMap.ker f = I.comap N.subtype := by
            ext x; simp [f, Submodule.Quotient.mk_eq_zero]
          have hmap_ker : (LinearMap.ker f).map N.subtype = I := by
            rw [hker, Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hIN]
          have hfin_ker : Module.finrank F (LinearMap.ker f) = 1 := by
            have heq := Submodule.finrank_map_subtype_eq N (LinearMap.ker f)
            rw [hmap_ker, hdimI] at heq
            exact heq.symm
          have hrn := f.finrank_range_add_finrank_ker
          rw [hrange, hfin_ker] at hrn
          have hqNq := Nq.finrank_quotient_add_finrank
          have hqN := N.finrank_quotient_add_finrank
          omega
      · have hsup_sub : IsSubalgebra W (N ⊔ I) := hN.isSubalgebra.sup_ideal hI
        have hsup_ne : N ⊔ I ≠ N := fun heq ↦ hIN (le_sup_right.trans heq.le)
        have hsup_top : N ⊔ I = ⊤ :=
          (hN.eq_or_eq_top hsup_sub le_sup_left).resolve_left hsup_ne
        have hinf_lt : Module.finrank F (N ⊓ I : Submodule F B) < 1 := by
          refine lt_of_le_of_ne (hdimI ▸ Submodule.finrank_mono inf_le_right) ?_
          intro heq
          have hI_eq : (N ⊓ I : Submodule F B) = I :=
            Submodule.eq_of_le_of_finrank_eq inf_le_right (heq.trans hdimI.symm)
          exact hIN (hI_eq ▸ inf_le_left)
        have hinf_zero : Module.finrank F (N ⊓ I : Submodule F B) = 0 := by omega
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq N I
        rw [hsup_top, finrank_top, hdimI, hinf_zero] at hmod
        have hqN := N.finrank_quotient_add_finrank
        omega

end SupersolvablePrelims

/-! ### 3. Codimension-two abelian subalgebras in supersolvable Zinbiel algebras -/

section CodimTwoTheorem

variable {F A : Type*} [Field F] [AddCommGroup A] [Module F A]

/-- If `S ≤ M` are subalgebras with `S` abelian, `finrank (M ⧸ S) = 1`, and `finrank (A ⧸ M) = 1`,
then `S` is an ideal in `M`, `[Z, S] ⊆ M`, and `[S, Z] ⊆ M`. -/
private theorem codim_two_prec_mem_intermediate {Z : ZinbielAlgebra F A} {S M : Submodule F A}
    (habS : IsAbelian Z S) (hsubM : IsSubalgebra Z M) (hSM : S ≤ M)
    (hcodSM : Module.finrank F (M ⧸ S.comap M.subtype) = 1)
    (hcodMA : Module.finrank F (A ⧸ M) = 1) :
    (∀ m ∈ M, ∀ a ∈ S, Z.prec m a ∈ S ∧ Z.prec a m ∈ S) ∧
      (∀ z : A, ∀ a ∈ S, Z.prec z a ∈ M) ∧ (∀ a ∈ S, ∀ z : A, Z.prec a z ∈ M) := by
  have habSM : IsAbelian (subalgebraAlg Z hsubM) (S.comap M.subtype) := by
    rw [isAbelian_iff]
    intro x hx y hy
    apply Subtype.ext
    rw [subalgebraAlg_prec_apply, ZeroMemClass.coe_zero]
    exact isAbelian_iff.mp habS x.1 hx y.1 hy
  have hidSM : IsIdeal (subalgebraAlg Z hsubM) (S.comap M.subtype) :=
    abelian_subalgebra_codim_one_isIdeal (subalgebraAlg Z hsubM) (S.comap M.subtype) habSM hcodSM
  have hMS_mem : ∀ m ∈ M, ∀ a ∈ S, Z.prec m a ∈ S ∧ Z.prec a m ∈ S := by
    intro m hm a ha
    have h := isIdeal_iff.mp hidSM ⟨a, hSM ha⟩ ha ⟨m, hm⟩
    have h1 : (((subalgebraAlg Z hsubM).prec ⟨a, hSM ha⟩ ⟨m, hm⟩ : M) : A) ∈ S := h.1
    have h2 : (((subalgebraAlg Z hsubM).prec ⟨m, hm⟩ ⟨a, hSM ha⟩ : M) : A) ∈ S := h.2
    rw [subalgebraAlg_prec_apply] at h1 h2
    exact ⟨h2, h1⟩
  have hnt : Nontrivial (A ⧸ M) := Module.nontrivial_of_finrank_eq_succ hcodMA
  obtain ⟨q₀, hq₀⟩ := exists_ne (0 : A ⧸ M)
  obtain ⟨z₀, rfl⟩ := M.mkQ_surjective q₀
  have hz₀ : z₀ ∉ M := fun h ↦ hq₀ ((Submodule.Quotient.mk_eq_zero M).mpr h)
  have htop₀ : M ⊔ Submodule.span F {z₀} = ⊤ :=
    sup_span_singleton_eq_top_of_finrank_quot_eq_one hcodMA hz₀
  have hleft₀ : ∀ a ∈ S, Z.prec z₀ a ∈ M := by
    intro a ha
    by_contra hnot
    have htop' := sup_span_singleton_eq_top_of_finrank_quot_eq_one hcodMA hnot
    have hzmem : z₀ ∈ M ⊔ Submodule.span F {Z.prec z₀ a} := htop' ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hzmem with ⟨m, hm, w, hw, hzw⟩
    rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
    have hcalc : Z.prec z₀ a ∈ S := by
      have heq : Z.prec z₀ a = Z.prec m a + c • Z.prec (Z.prec z₀ a) a := by
        conv_lhs => rw [← hzw]
        simp
      have h0 : Z.prec (Z.prec z₀ a) a = 0 := by
        rw [Z.prec_prec z₀ a a, isAbelian_iff.mp habS a ha a ha, add_zero, map_zero]
      rw [heq, h0, smul_zero, add_zero]
      exact (hMS_mem m hm a ha).1
    exact hnot (hSM hcalc)
  have hright₀ : ∀ a ∈ S, Z.prec a z₀ ∈ M := by
    intro a ha
    by_contra hnot
    have htop' := sup_span_singleton_eq_top_of_finrank_quot_eq_one hcodMA hnot
    have hzmem : z₀ ∈ M ⊔ Submodule.span F {Z.prec a z₀} := htop' ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hzmem with ⟨m, hm, w, hw, hzw⟩
    rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
    have hza : Z.prec z₀ a ∈ M := hleft₀ a ha
    have ha_za : Z.prec a (Z.prec z₀ a) ∈ S := (hMS_mem (Z.prec z₀ a) hza a ha).2
    have ha_az : Z.prec a (Z.prec a z₀) ∈ S := by
      have h0 : Z.prec (Z.prec a a) z₀ = 0 := by
        rw [isAbelian_iff.mp habS a ha a ha, map_zero, LinearMap.zero_apply]
      rw [Z.prec_prec a a z₀, map_add] at h0
      have hneg : Z.prec a (Z.prec a z₀) = -Z.prec a (Z.prec z₀ a) :=
        eq_neg_of_add_eq_zero_left h0
      rw [hneg]
      exact S.neg_mem ha_za
    have hcalc : Z.prec a z₀ ∈ S := by
      have heq : Z.prec a z₀ = Z.prec a m + c • Z.prec a (Z.prec a z₀) := by
        conv_lhs => rw [← hzw]
        simp
      rw [heq]
      exact S.add_mem (hMS_mem m hm a ha).2 (S.smul_mem c ha_az)
    exact hnot (hSM hcalc)
  refine ⟨hMS_mem, fun x a ha ↦ ?_, fun a ha x ↦ ?_⟩
  · have hx : x ∈ M ⊔ Submodule.span F {z₀} := htop₀ ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hx with ⟨m, hm, w, hw, rfl⟩
    rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply]
    exact M.add_mem (hSM (hMS_mem m hm a ha).1) (M.smul_mem c (hleft₀ a ha))
  · have hx : x ∈ M ⊔ Submodule.span F {z₀} := htop₀ ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hx with ⟨m, hm, w, hw, rfl⟩
    rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
    simp only [map_add, map_smul]
    exact M.add_mem (hSM (hMS_mem m hm a ha).2) (M.smul_mem c (hright₀ a ha))

/-- In an `n`-dimensional supersolvable Zinbiel algebra over a field `F` satisfying
`α(Z) = n - 2`, either `β(Z) = n - 2` or `β(Z) = n - 3`. -/
theorem betaInv_eq_sub_two_or_sub_three [Module.Finite F A]
    (Z : ZinbielAlgebra F A) (hss : IsSupersolvable Z)
    (hα : alphaInv Z = Module.finrank F A - 2) :
    betaInv Z = Module.finrank F A - 2 ∨ betaInv Z = Module.finrank F A - 3 := by
  let n := Module.finrank F A
  have hn_eq : Module.finrank F A = n := rfl
  rcases lt_or_ge n 3 with hn3 | hn3
  · interval_cases n
    · left
      have hle : betaInv Z ≤ 0 := by
        have := betaInv_le_alphaInv Z
        omega
      omega
    · exfalso
      have h1 : 1 ≤ betaInv Z := hss.one_le_betaInv (by omega)
      have hle := betaInv_le_alphaInv Z
      omega
    · exfalso
      have h1 : 1 ≤ betaInv Z := hss.one_le_betaInv (by omega)
      have hle := betaInv_le_alphaInv Z
      omega
  · have hle_beta : betaInv Z ≤ n - 2 := hα ▸ betaInv_le_alphaInv Z
    suffices hge_beta : n - 3 ≤ betaInv Z by omega
    obtain ⟨S, hsubS, habS, hdimS⟩ := exists_abelianSubalgebra_finrank_eq_alphaInv Z
    have hdimS' : Module.finrank F S = n - 2 := hdimS.trans hα
    by_cases hidS : IsIdeal Z S
    · have hge' : n - 2 ≤ betaInv Z := hdimS' ▸ finrank_le_betaInv hidS habS
      omega
    · rcases isSupersolvable_iff.mp hss with ⟨chain, hbot, htop, hmono, hideal, hdim⟩
      have hex_not_le : ∃ k : ℕ, ∃ hk : k < n + 1, ¬ chain ⟨k, hk⟩ ≤ S := by
        refine ⟨n, Nat.lt_succ_self n, fun hle ↦ ?_⟩
        have hStop : S = ⊤ := top_unique (htop ▸ hle)
        have hSn : Module.finrank F S = n := by rw [hStop, finrank_top]
        omega
      classical
      let k := Nat.find hex_not_le
      obtain ⟨hk_lt, hk_not_le⟩ := Nat.find_spec hex_not_le
      have hk_pos : 0 < k := by
        by_contra hk0
        have hk0' : k = 0 := by omega
        apply hk_not_le
        have h0eq : (⟨k, hk_lt⟩ : Fin (n + 1)) = 0 := by ext; exact hk0'
        rw [h0eq, hbot]
        exact bot_le
      have hk_prev_le : chain ⟨k - 1, by omega⟩ ≤ S := by
        by_contra hnot
        exact Nat.find_min hex_not_le (by omega : k - 1 < k) ⟨by omega, hnot⟩
      let Ik := chain ⟨k, hk_lt⟩
      let Ik1 := chain ⟨k - 1, by omega⟩
      have hIk_ideal : IsIdeal Z Ik := hideal ⟨k, hk_lt⟩
      have hIk1_le_Ik : Ik1 ≤ Ik :=
        hmono (show (⟨k - 1, by omega⟩ : Fin (n + 1)) ≤ ⟨k, hk_lt⟩ by change k - 1 ≤ k; omega)
      have hIk1_le_inf : Ik1 ≤ S ⊓ Ik := le_inf hk_prev_le hIk1_le_Ik
      have hinf_lt_Ik : S ⊓ Ik < Ik :=
        lt_of_le_of_ne inf_le_right fun heq ↦ hk_not_le (heq.symm.trans_le inf_le_left)
      have hdim_inf : Module.finrank F (S ⊓ Ik : Submodule F A) = k - 1 := by
        have h1 : k - 1 ≤ Module.finrank F (S ⊓ Ik : Submodule F A) := by
          have := Submodule.finrank_mono hIk1_le_inf
          have hd1 : Module.finrank F Ik1 = k - 1 := hdim ⟨k - 1, by omega⟩
          omega
        have h2 : Module.finrank F (S ⊓ Ik : Submodule F A) < k := by
          have hd0 : Module.finrank F Ik = k := hdim ⟨k, hk_lt⟩
          have := Submodule.finrank_lt_finrank_of_lt hinf_lt_Ik
          omega
        omega
      let M : Submodule F A := S ⊔ Ik
      have hSM : S ≤ M := le_sup_left
      have hIkM : Ik ≤ M := le_sup_right
      have hdimM : Module.finrank F M = n - 1 := by
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq S Ik
        have hd0 : Module.finrank F Ik = k := hdim ⟨k, hk_lt⟩
        change Module.finrank F M + Module.finrank F (S ⊓ Ik : Submodule F A) =
          Module.finrank F S + Module.finrank F Ik at hmod
        omega
      have hsubM : IsSubalgebra Z M := hsubS.sup_ideal hIk_ideal
      have hcodMA : Module.finrank F (A ⧸ M) = 1 := by
        have := M.finrank_quotient_add_finrank
        omega
      have hcodSM : Module.finrank F (M ⧸ S.comap M.subtype) = 1 := by
        have hmap : (S.comap M.subtype).map M.subtype = S := by
          rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hSM]
        have hfin_comap : Module.finrank F (S.comap M.subtype) = n - 2 := by
          have heq := Submodule.finrank_map_subtype_eq M (S.comap M.subtype)
          rw [hmap, hdimS'] at heq
          exact heq.symm
        have := (S.comap M.subtype).finrank_quotient_add_finrank
        omega
      obtain ⟨hMS_S, hZS_M, hSZ_M⟩ :=
        codim_two_prec_mem_intermediate habS hsubM hSM hcodSM hcodMA
      have hidM : IsIdeal Z M := by
        rw [isIdeal_iff]
        intro x hx w
        rcases Submodule.mem_sup.mp hx with ⟨s, hs, u, hu, rfl⟩
        simp only [map_add, LinearMap.add_apply]
        have hIu := isIdeal_iff.mp hIk_ideal u hu w
        exact ⟨M.add_mem (hSZ_M s hs w) (hIkM hIu.1),
          M.add_mem (hZS_M w s hs) (hIkM hIu.2)⟩
      -- Pick z ∉ M so A = M + F z
      have hntQ : Nontrivial (A ⧸ M) := Module.nontrivial_of_finrank_eq_succ hcodMA
      obtain ⟨qz, hqz⟩ := exists_ne (0 : A ⧸ M)
      obtain ⟨z, rfl⟩ := M.mkQ_surjective qz
      have hzM : z ∉ M := fun h ↦ hqz ((Submodule.Quotient.mk_eq_zero M).mpr h)
      have htopZ : M ⊔ Submodule.span F {z} = ⊤ :=
        sup_span_singleton_eq_top_of_finrank_quot_eq_one hcodMA hzM
      have hzzM : Z.prec z z ∈ M := hidM.codim_one_prec_self_mem hcodMA z
      -- Decomposition M = S + F w for any w ∈ M \ S
      have hM_decomp : ∀ w ∈ M, w ∉ S → ∀ m ∈ M, ∃ s ∈ S, ∃ c : F, m = s + c • w := by
        intro w hwM hwS m hm
        have hw_comap : (⟨w, hwM⟩ : M) ∉ S.comap M.subtype := hwS
        have htopM := sup_span_singleton_eq_top_of_finrank_quot_eq_one hcodSM hw_comap
        have hm_mem : (⟨m, hm⟩ : M) ∈ S.comap M.subtype ⊔ Submodule.span F {⟨w, hwM⟩} :=
          htopM ▸ Submodule.mem_top
        rcases Submodule.mem_sup.mp hm_mem with ⟨s₀, hs₀, u₀, hu₀, hsum⟩
        rcases Submodule.mem_span_singleton.mp hu₀ with ⟨c, rfl⟩
        exact ⟨s₀.1, hs₀, c, (congrArg Subtype.val hsum).symm⟩
      -- M is not abelian since α(Z) = n - 2 < n - 1
      have hM_not_ab : ¬ IsAbelian Z M := by
        intro habM
        have hle := finrank_le_alphaInv hsubM habM
        omega
      -- Step (4): [z, S] ⊈ S
      have hex_za : ∃ a₁ ∈ S, Z.prec z a₁ ∉ S := by
        by_contra h_all
        push Not at h_all
        have hex_az : ∃ a ∈ S, Z.prec a z ∉ S := by
          by_contra h_all_r
          push Not at h_all_r
          apply hidS
          rw [isIdeal_iff]
          intro a ha x
          have hx : x ∈ M ⊔ Submodule.span F {z} := htopZ ▸ Submodule.mem_top
          rcases Submodule.mem_sup.mp hx with ⟨m, hm, u, hu, rfl⟩
          rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
          simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply]
          exact ⟨S.add_mem (hMS_S m hm a ha).2 (S.smul_mem c (h_all_r a ha)),
            S.add_mem (hMS_S m hm a ha).1 (S.smul_mem c (h_all a ha))⟩
        rcases hex_az with ⟨a, haS, haz_not_S⟩
        have hazM : Z.prec a z ∈ M := hSZ_M a haS z
        have hSM_zero : ∀ a' ∈ S, Z.prec a' (Z.prec a z) = 0 := by
          intro a' ha'
          have h0 : Z.prec (Z.prec a' a) z = 0 := by
            rw [isAbelian_iff.mp habS a' ha' a haS, map_zero, LinearMap.zero_apply]
          rw [Z.prec_prec a' a z, map_add,
            isAbelian_iff.mp habS a' ha' (Z.prec z a) (h_all a haS), add_zero] at h0
          exact h0
        have hAM_zero : ∀ a' ∈ S, ∀ m ∈ M, Z.prec a' m = 0 := by
          intro a' ha' m hm
          rcases hM_decomp (Z.prec a z) hazM haz_not_S m hm with ⟨s, hs, c, rfl⟩
          rw [map_add, map_smul, isAbelian_iff.mp habS a' ha' s hs, hSM_zero a' ha',
            smul_zero, add_zero]
        have hMA_zero : ∀ a' ∈ S, Z.prec (Z.prec a z) a' = 0 := by
          intro a' ha'
          rw [Z.prec_prec a z a', map_add,
            isAbelian_iff.mp habS a haS (Z.prec z a') (h_all a' ha'),
            hAM_zero a haS (Z.prec a' z) (hSZ_M a' ha' z), add_zero]
        have hsq_zero : Z.prec (Z.prec a z) (Z.prec a z) = 0 := by
          rw [Z.prec_prec a z (Z.prec a z), map_add,
            hAM_zero a haS (Z.prec z (Z.prec a z)) ((isIdeal_iff.mp hidM _ hazM z).2),
            hAM_zero a haS (Z.prec (Z.prec a z) z) ((isIdeal_iff.mp hidM _ hazM z).1),
            add_zero]
        apply hM_not_ab
        rw [isAbelian_iff]
        intro m₁ hm₁ m₂ hm₂
        rcases hM_decomp (Z.prec a z) hazM haz_not_S m₁ hm₁ with ⟨s₁, hs₁, c₁, rfl⟩
        rcases hM_decomp (Z.prec a z) hazM haz_not_S m₂ hm₂ with ⟨s₂, hs₂, c₂, rfl⟩
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply]
        rw [isAbelian_iff.mp habS s₁ hs₁ s₂ hs₂, hSM_zero s₁ hs₁, hMA_zero s₂ hs₂, hsq_zero]
        simp
      rcases hex_za with ⟨a₁, ha₁S, hy_not_S⟩
      let y := Z.prec z a₁
      have hyM : y ∈ M := hZS_M z a₁ ha₁S
      -- Step (5): [M, S] = 0, [y, z] = 0, y^2 = 0
      have hya_zero : ∀ a' ∈ S, Z.prec y a' = 0 := by
        intro a' ha'
        change Z.prec (Z.prec z a₁) a' = 0
        rw [Z.prec_prec z a₁ a', isAbelian_iff.mp habS a₁ ha₁S a' ha',
          isAbelian_iff.mp habS a' ha' a₁ ha₁S, add_zero, map_zero]
      have hMS_zero : ∀ m ∈ M, ∀ a' ∈ S, Z.prec m a' = 0 := by
        intro m hm a' ha'
        rcases hM_decomp y hyM hy_not_S m hm with ⟨s, hs, c, rfl⟩
        rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
          isAbelian_iff.mp habS s hs a' ha', hya_zero a' ha', smul_zero, add_zero]
      have hyz_zero : Z.prec y z = 0 := by
        have h1 : Z.prec (Z.prec z z) a₁ = 0 := hMS_zero (Z.prec z z) hzzM a₁ ha₁S
        rw [Z.prec_prec z z a₁, map_add] at h1
        have h2 : Z.prec y z = 0 := by
          -- Wait: Z.prec_prec z a₁ z = Z.prec z (Z.prec a₁ z + y)
          -- Let's check: [y, z] = [[z, a₁], z] vs [[z, z], a₁] = [z, [z, a₁] + [a₁, z]]!
          -- Wait: [[z, a₁], z] = [z, [a₁, z] + [z, a₁]] = [[z, z], a₁]! YES!
          calc Z.prec y z = Z.prec (Z.prec z a₁) z := rfl
            _ = Z.prec z (Z.prec a₁ z + Z.prec z a₁) := Z.prec_prec z a₁ z
            _ = Z.prec z (Z.prec z a₁ + Z.prec a₁ z) := by rw [add_comm]
            _ = Z.prec (Z.prec z z) a₁ := (Z.prec_prec z z a₁).symm
            _ = 0 := hMS_zero (Z.prec z z) hzzM a₁ ha₁S
        exact h2
      have hyy_zero : Z.prec y y = 0 := by
        have hzyM : Z.prec z y ∈ M := (isIdeal_iff.mp hidM y hyM z).2
        have hzy_a₁ : Z.prec (Z.prec z y) a₁ = 0 := hMS_zero (Z.prec z y) hzyM a₁ ha₁S
        rw [Z.prec_prec z y a₁, hya_zero a₁ ha₁S, zero_add] at hzy_a₁
        calc Z.prec y y = Z.prec (Z.prec z a₁) y := rfl
          _ = Z.prec z (Z.prec a₁ y + Z.prec y a₁) := Z.prec_prec z a₁ y
          _ = Z.prec z (Z.prec a₁ y) := by rw [hya_zero a₁ ha₁S, add_zero]
          _ = 0 := hzy_a₁
      -- Step (6): [a', z] + [z, a'] ∈ S for all a' ∈ S
      have hsym_mem_S : ∀ a' ∈ S, Z.prec a' z + Z.prec z a' ∈ S := by
        intro a' ha'
        by_contra hnotS
        let w := Z.prec a' z + Z.prec z a'
        have hwM : w ∈ M := M.add_mem (hSZ_M a' ha' z) (hZS_M z a' ha')
        have hSw_zero : ∀ a'' ∈ S, Z.prec a'' w = 0 := by
          intro a'' ha''
          have h0 : Z.prec (Z.prec a'' a') z = 0 := by
            rw [isAbelian_iff.mp habS a'' ha'' a' ha', map_zero, LinearMap.zero_apply]
          rwa [Z.prec_prec a'' a' z] at h0
        have hSM_zero : ∀ a'' ∈ S, ∀ m ∈ M, Z.prec a'' m = 0 := by
          intro a'' ha'' m hm
          rcases hM_decomp w hwM hnotS m hm with ⟨s, hs, c, rfl⟩
          rw [map_add, map_smul, isAbelian_iff.mp habS a'' ha'' s hs, hSw_zero a'' ha'',
            smul_zero, add_zero]
        have hSy_zero : ∀ a'' ∈ S, Z.prec a'' y = 0 := fun a'' ha'' ↦ hSM_zero a'' ha'' y hyM
        apply hM_not_ab
        rw [isAbelian_iff]
        intro m₁ hm₁ m₂ hm₂
        rcases hM_decomp y hyM hy_not_S m₁ hm₁ with ⟨s₁, hs₁, c₁, rfl⟩
        rcases hM_decomp y hyM hy_not_S m₂ hm₂ with ⟨s₂, hs₂, c₂, rfl⟩
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply]
        rw [isAbelian_iff.mp habS s₁ hs₁ s₂ hs₂, hSy_zero s₁ hs₁, hya_zero s₂ hs₂, hyy_zero]
        simp
      -- Step (7): Build φ : M →ₗ[F] F with ker φ = S.comap M.subtype and φ ⟨y, hyM⟩ = 1
      let SM : Submodule F M := S.comap M.subtype
      let yM : M := ⟨y, hyM⟩
      have hyM_not_SM : yM ∉ SM := hy_not_S
      have hqy_ne : SM.mkQ yM ≠ 0 :=
        fun h ↦ hyM_not_SM ((Submodule.Quotient.mk_eq_zero SM).mp h)
      have hspan_qy : Submodule.span F ({SM.mkQ yM} : Set (M ⧸ SM)) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_singleton hqy_ne, hcodSM]
      have hlin_qy : LinearIndependent F (fun _ : Unit ↦ SM.mkQ yM) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg u
        cases u
        rw [Finset.univ_unique, Finset.sum_singleton] at hg
        exact (smul_eq_zero.mp hg).resolve_right hqy_ne
      let bQ : Module.Basis Unit F (M ⧸ SM) :=
        Module.Basis.mk hlin_qy (by rw [Set.range_const, hspan_qy])
      let φQ : (M ⧸ SM) →ₗ[F] F := bQ.coord ()
      have hφQ_y : φQ (SM.mkQ yM) = 1 := by
        change bQ.coord () (SM.mkQ yM) = 1
        have hb : bQ () = SM.mkQ yM := Module.Basis.mk_apply hlin_qy _ ()
        rw [← hb, bQ.coord_apply, bQ.repr_self, Finsupp.single_eq_same]
      let φ : M →ₗ[F] F := φQ.comp SM.mkQ
      have hφ_S : ∀ m : M, m.1 ∈ S ↔ φ m = 0 := by
        intro m
        constructor
        · intro hmS
          have hmk : SM.mkQ m = 0 := (Submodule.Quotient.mk_eq_zero SM).mpr hmS
          simp [φ, hmk]
        · intro hφ0
          have htop_M := sup_span_singleton_eq_top_of_finrank_quot_eq_one hcodSM hyM_not_SM
          have hm_mem : m ∈ SM ⊔ Submodule.span F {yM} := htop_M ▸ Submodule.mem_top
          rcases Submodule.mem_sup.mp hm_mem with ⟨s₀, hs₀, u₀, hu₀, rfl⟩
          rcases Submodule.mem_span_singleton.mp hu₀ with ⟨c, rfl⟩
          have hs₀_φ : φ s₀ = 0 := by
            have hmk : SM.mkQ s₀ = 0 := (Submodule.Quotient.mk_eq_zero SM).mpr hs₀
            simp [φ, hmk]
          have hy_φ : φ yM = 1 := hφQ_y
          rw [map_add, map_smul, hs₀_φ, hy_φ, zero_add, smul_eq_mul, mul_one] at hφ0
          rw [hφ0, zero_smul, add_zero]
          exact hs₀
      -- Step (8): Build ψ : S →ₗ[F] F via ψ a = φ ⟨[z, a], _⟩
      let zLeftS : S →ₗ[F] M :=
        { toFun := fun a ↦ ⟨Z.prec z a.1, hZS_M z a.1 a.2⟩
          map_add' := fun u v ↦ Subtype.ext (by simp)
          map_smul' := fun r u ↦ Subtype.ext (by simp) }
      let ψ : S →ₗ[F] F := φ.comp zLeftS
      have hψ_a₁ : ψ ⟨a₁, ha₁S⟩ = 1 := hφQ_y
      let B₀ : Submodule F S := LinearMap.ker ψ
      let B : Submodule F A := B₀.map S.subtype
      have hBS : B ≤ S := by rintro x ⟨b, _, rfl⟩; exact b.2
      have hmem_B_iff : ∀ x : A, x ∈ B ↔ ∃ hx : x ∈ S, Z.prec z x ∈ S := by
        intro x
        constructor
        · rintro ⟨b, hb, rfl⟩
          exact ⟨b.2, (hφ_S ⟨Z.prec z b.1, hZS_M z b.1 b.2⟩).mpr hb⟩
        · rintro ⟨hxS, hzxS⟩
          exact ⟨⟨x, hxS⟩, (hφ_S ⟨Z.prec z x, hZS_M z x hxS⟩).mp hzxS, rfl⟩
      have hdimB : Module.finrank F B = n - 3 := by
        have hmap_eq : Module.finrank F B = Module.finrank F B₀ :=
          Submodule.finrank_map_subtype_eq S B₀
        have hrk_ψ : Module.finrank F (LinearMap.range ψ) = 1 := by
          have htop_rng : LinearMap.range ψ = ⊤ := by
            rw [eq_top_iff]
            intro r _
            exact ⟨r • ⟨a₁, ha₁S⟩, by rw [map_smul, hψ_a₁, smul_eq_mul, mul_one]⟩
          rw [htop_rng, finrank_top, Module.finrank_self]
        have hrn := ψ.finrank_range_add_finrank_ker
        change Module.finrank F (LinearMap.range ψ) + Module.finrank F B₀ = Module.finrank F S
          at hrn
        omega
      have hS_decomp : ∀ s ∈ S, ∃ b ∈ B, ∃ c : F, s = b + c • a₁ := by
        intro s hs
        let c := ψ ⟨s, hs⟩
        let b₀ : S := ⟨s, hs⟩ - c • ⟨a₁, ha₁S⟩
        have hb₀ : b₀ ∈ B₀ := by
          change ψ b₀ = 0
          rw [map_sub, map_smul, hψ_a₁, smul_eq_mul, mul_one, sub_self]
        exact ⟨b₀.1, ⟨b₀, hb₀, rfl⟩, c, by change s = (s - c • a₁) + c • a₁; abel⟩
      have ha₁z_not_S : Z.prec a₁ z ∉ S := by
        intro ha₁zS
        have hyS : y ∈ S := by
          have heq : y = (Z.prec a₁ z + y) - Z.prec a₁ z := by abel
          rw [heq]
          exact S.sub_mem (hsym_mem_S a₁ ha₁S) ha₁zS
        exact hy_not_S hyS
      have h_zb_z_zero : ∀ b ∈ S, Z.prec (Z.prec z b) z = 0 := fun b hbS ↦ by
        calc Z.prec (Z.prec z b) z = Z.prec z (Z.prec b z + Z.prec z b) := Z.prec_prec z b z
          _ = Z.prec z (Z.prec z b + Z.prec b z) := by rw [add_comm]
          _ = Z.prec (Z.prec z z) b := (Z.prec_prec z z b).symm
          _ = 0 := hMS_zero (Z.prec z z) hzzM b hbS
      have hzb_mem_B : ∀ b ∈ B, Z.prec z b ∈ B := by
        intro b hbB
        obtain ⟨hbS, hzbS⟩ := (hmem_B_iff b).mp hbB
        rcases hS_decomp (Z.prec z b) hzbS with ⟨b', hb'B, c₁, hzb_eq⟩
        obtain ⟨hb'S, hzb'S⟩ := (hmem_B_iff b').mp hb'B
        have hb'zS : Z.prec b' z ∈ S := by
          have heq : Z.prec b' z = (Z.prec b' z + Z.prec z b') - Z.prec z b' := by abel
          rw [heq]
          exact S.sub_mem (hsym_mem_S b' hb'S) hzb'S
        have hc₁0 : c₁ = 0 := by
          by_contra hc₁_ne
          have h1 : Z.prec b' z + c₁ • Z.prec a₁ z = 0 := by
            calc Z.prec b' z + c₁ • Z.prec a₁ z = Z.prec (b' + c₁ • a₁) z := by simp
              _ = Z.prec (Z.prec z b) z := by rw [← hzb_eq]
              _ = 0 := h_zb_z_zero b hbS
          have h2 : c₁ • Z.prec a₁ z ∈ S :=
            (eq_neg_of_add_eq_zero_right h1) ▸ S.neg_mem hb'zS
          exact ha₁z_not_S ((Submodule.smul_mem_iff S hc₁_ne).mp h2)
        rw [hzb_eq, hc₁0, zero_smul, add_zero]
        exact hb'B
      have hbz_mem_B : ∀ b ∈ B, Z.prec b z ∈ B := by
        intro b hbB
        obtain ⟨hbS, hzbS⟩ := (hmem_B_iff b).mp hbB
        have hbzS : Z.prec b z ∈ S := by
          have heq : Z.prec b z = (Z.prec b z + Z.prec z b) - Z.prec z b := by abel
          rw [heq]
          exact S.sub_mem (hsym_mem_S b hbS) hzbS
        have h_z_zb_S : Z.prec z (Z.prec z b) ∈ S :=
          ((hmem_B_iff (Z.prec z b)).mp (hzb_mem_B b hbB)).2
        have h_z_bz_S : Z.prec z (Z.prec b z) ∈ S := by
          have h0 := Z.prec_prec z b z
          rw [h_zb_z_zero b hbS, map_add] at h0
          exact (eq_neg_of_add_eq_zero_left h0.symm) ▸ S.neg_mem h_z_zb_S
        exact (hmem_B_iff (Z.prec b z)).mpr ⟨hbzS, h_z_bz_S⟩
      have hby_mem_B : ∀ b ∈ B, Z.prec b y ∈ B := by
        intro b hbB
        obtain ⟨hbS, hzbS⟩ := (hmem_B_iff b).mp hbB
        have h1 : Z.prec (Z.prec z b) y ∈ S := (hMS_S y hyM (Z.prec z b) hzbS).2
        rw [Z.prec_prec z b y, hya_zero b hbS, add_zero] at h1
        exact (hmem_B_iff (Z.prec b y)).mpr ⟨(hMS_S y hyM b hbS).2, h1⟩
      have habB : IsAbelian Z B :=
        isAbelian_iff.mpr fun x hx y' hy' ↦ isAbelian_iff.mp habS x (hBS hx) y' (hBS hy')
      have hidB : IsIdeal Z B := by
        rw [isIdeal_iff]
        intro b hbB x
        have hbS : b ∈ S := hBS hbB
        have hx : x ∈ M ⊔ Submodule.span F {z} := htopZ ▸ Submodule.mem_top
        rcases Submodule.mem_sup.mp hx with ⟨m, hm, u, hu, rfl⟩
        rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
        rcases hM_decomp y hyM hy_not_S m hm with ⟨s, hs, d, rfl⟩
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply]
        simp only [isAbelian_iff.mp habS b hbS s hs, isAbelian_iff.mp habS s hs b hbS,
          hya_zero b hbS, smul_zero, zero_add, add_zero]
        exact ⟨B.add_mem (B.smul_mem d (hby_mem_B b hbB)) (B.smul_mem c (hbz_mem_B b hbB)),
          B.smul_mem c (hzb_mem_B b hbB)⟩
      exact hdimB ▸ finrank_le_betaInv hidB habB

end CodimTwoTheorem

/-! ### 4. Six-dimensional complex example with $\alpha(Z) = 4$ and $\beta(Z) = 3$ -/

section ExDim6

/-- Integer structure constants for `exDim6`, indexed on `0..5` corresponding to `e₁..e₆`:
- `[e₁, e₁] = e₅ - e₆`,
- `[e₁, e₂] = [e₃, e₂] = e₄ + e₅ - e₆`,
- `[e₁, e₃] = [e₁, e₅] = [e₁, e₆] = e₂`, `[e₃, e₁] = -e₂`,
- `[e₅, e₂] = [e₆, e₂] = e₄`,
- `[e₅, e₁] = [e₆, e₁] = -e₂ + 2 e₄`. -/
private def exDim6StructZ (i j m : ℕ) : ℤ :=
  match i, j, m with
  | 0, 0, 4 => 1
  | 0, 0, 5 => -1
  | 0, 1, 3 => 1
  | 0, 1, 4 => 1
  | 0, 1, 5 => -1
  | 2, 1, 3 => 1
  | 2, 1, 4 => 1
  | 2, 1, 5 => -1
  | 0, 2, 1 => 1
  | 0, 4, 1 => 1
  | 0, 5, 1 => 1
  | 2, 0, 1 => -1
  | 4, 1, 3 => 1
  | 5, 1, 3 => 1
  | 4, 0, 1 => -1
  | 4, 0, 3 => 2
  | 5, 0, 1 => -1
  | 5, 0, 3 => 2
  | _, _, _ => 0

private def exDim6StructQ (i j m : Fin 6) : ℚ :=
  (exDim6StructZ i.1 j.1 m.1 : ℚ)

private theorem exDim6StructZ_zinbiel :
    ∀ i j k m : Fin 6,
      ∑ p : Fin 6, exDim6StructZ i.1 j.1 p.1 * exDim6StructZ p.1 k.1 m.1 =
        ∑ q : Fin 6, exDim6StructZ i.1 q.1 m.1 *
          (exDim6StructZ j.1 k.1 q.1 + exDim6StructZ k.1 j.1 q.1) := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

private theorem exDim6StructQ_zinbiel :
    ∀ i j k m : Fin 6,
      ∑ p : Fin 6, exDim6StructQ i j p * exDim6StructQ p k m =
        ∑ q : Fin 6, exDim6StructQ i q m * (exDim6StructQ j k q + exDim6StructQ k j q) := by
  intro i j k m
  have hZ := congrArg (Int.cast : ℤ → ℚ) (exDim6StructZ_zinbiel i j k m)
  simpa only [exDim6StructQ, Int.cast_sum, Int.cast_mul, Int.cast_add] using hZ

/-- Six-dimensional nilpotent complex Zinbiel algebra satisfying `α(Z) = 4` and `β(Z) = 3`. -/
noncomputable def exDim6 : ZinbielAlgebra ℂ (Fin 6 → ℂ) :=
  ofStruct (fun i j m ↦ (exDim6StructQ i j m : ℂ))
    (isZinbielOp_structPrec_ratCast exDim6StructQ exDim6StructQ_zinbiel)

private theorem vec6_ext {u v : Fin 6 → ℂ}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2)
    (h3 : u 3 = v 3) (h4 : u 4 = v 4) (h5 : u 5 = v 5) : u = v := by
  ext m
  fin_cases m
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

private theorem exDim6_prec_coords (x y : Fin 6 → ℂ) :
    exDim6.prec x y 0 = 0 ∧
    exDim6.prec x y 1 = x 0 * (y 2 + y 4 + y 5) - (x 2 + x 4 + x 5) * y 0 ∧
    exDim6.prec x y 2 = 0 ∧
    exDim6.prec x y 3 = (x 0 + x 2 + x 4 + x 5) * y 1 + 2 * (x 4 + x 5) * y 0 ∧
    exDim6.prec x y 4 = x 0 * y 0 + (x 0 + x 2) * y 1 ∧
    exDim6.prec x y 5 = -(x 0 * y 0 + (x 0 + x 2) * y 1) := by
  have hexp (m : Fin 6) :
      exDim6.prec x y m =
        ∑ i : Fin 6, ∑ j : Fin 6, x i * y j * ((exDim6StructZ i.1 j.1 m.1 : ℤ) : ℂ) := by
    simp only [exDim6, ofStruct_prec_apply, exDim6StructQ, Rat.cast_intCast]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hexp 0]; simp only [Fin.sum_univ_six]; dsimp [exDim6StructZ]; push_cast; ring
  · rw [hexp 1]; simp only [Fin.sum_univ_six]; dsimp [exDim6StructZ]; push_cast; ring
  · rw [hexp 2]; simp only [Fin.sum_univ_six]; dsimp [exDim6StructZ]; push_cast; ring
  · rw [hexp 3]; simp only [Fin.sum_univ_six]; dsimp [exDim6StructZ]; push_cast; ring
  · rw [hexp 4]; simp only [Fin.sum_univ_six]; dsimp [exDim6StructZ]; push_cast; ring
  · rw [hexp 5]; simp only [Fin.sum_univ_six]; dsimp [exDim6StructZ]; push_cast; ring

private theorem exDim6_prec_eq (x y : Fin 6 → ℂ) :
    exDim6.prec x y =
      (x 0 * (y 2 + y 4 + y 5) - (x 2 + x 4 + x 5) * y 0) • Pi.single 1 1 +
      ((x 0 + x 2 + x 4 + x 5) * y 1 + 2 * (x 4 + x 5) * y 0) • Pi.single 3 1 +
      (x 0 * y 0 + (x 0 + x 2) * y 1) • (Pi.single 4 1 - Pi.single 5 1) := by
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := exDim6_prec_coords x y
  refine vec6_ext ?_ ?_ ?_ ?_ ?_ ?_
  · rw [c0]; simp
  · rw [c1]; simp
  · rw [c2]; simp
  · rw [c3]; simp
  · rw [c4]; simp
  · rw [c5]; simp

/-- `exDim6` is nilpotent (`Z^4 = ⊥`). -/
theorem isNilpotent_exDim6 : IsNilpotent exDim6 := by
  let V2 : Submodule ℂ (Fin 6 → ℂ) :=
    { carrier := {w | w 0 = 0 ∧ w 2 = 0 ∧ w 4 + w 5 = 0}
      add_mem' := fun {u v} hu hv ↦ ⟨by simp [hu.1, hv.1], by simp [hu.2.1, hv.2.1], by
        simp only [Pi.add_apply]
        calc u 4 + v 4 + (u 5 + v 5) = (u 4 + u 5) + (v 4 + v 5) := by ring
          _ = 0 := by rw [hu.2.2, hv.2.2, add_zero]⟩
      zero_mem' := ⟨rfl, rfl, by simp⟩
      smul_mem' := fun c {u} hu ↦ ⟨by simp [hu.1], by simp [hu.2.1], by
        simp only [Pi.smul_apply, smul_eq_mul]
        calc c * u 4 + c * u 5 = c * (u 4 + u 5) := by ring
          _ = 0 := by rw [hu.2.2, mul_zero]⟩ }
  let V3 : Submodule ℂ (Fin 6 → ℂ) :=
    { carrier := {w | w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 4 + w 5 = 0}
      add_mem' := fun {u v} hu hv ↦ ⟨by simp [hu.1, hv.1], by simp [hu.2.1, hv.2.1],
        by simp [hu.2.2.1, hv.2.2.1], by
        simp only [Pi.add_apply]
        calc u 4 + v 4 + (u 5 + v 5) = (u 4 + u 5) + (v 4 + v 5) := by ring
          _ = 0 := by rw [hu.2.2.2, hv.2.2.2, add_zero]⟩
      zero_mem' := ⟨rfl, rfl, rfl, by simp⟩
      smul_mem' := fun c {u} hu ↦ ⟨by simp [hu.1], by simp [hu.2.1], by simp [hu.2.2.1], by
        simp only [Pi.smul_apply, smul_eq_mul]
        calc c * u 4 + c * u 5 = c * (u 4 + u 5) := by ring
          _ = 0 := by rw [hu.2.2.2, mul_zero]⟩ }
  refine isNilpotent_iff.mpr ⟨4, by omega, le_bot_iff.mp ?_⟩
  have h2 : lowerSeries exDim6 2 ≤ V2 := by
    rw [lowerSeries_two, mulSubmodule_le_iff]
    intro x _ y _
    obtain ⟨c0, _, c2, _, c4, c5⟩ := exDim6_prec_coords x y
    exact ⟨c0, c2, by rw [c4, c5]; ring⟩
  have h3 : lowerSeries exDim6 3 ≤ V3 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, lowerSeries_succ exDim6 (by omega), mulSubmodule_le_iff]
    intro x _ y hy
    obtain ⟨hy0, hy2, hy45⟩ := h2 hy
    obtain ⟨c0, c1, c2, _, c4, c5⟩ := exDim6_prec_coords x y
    refine ⟨c0, ?_, c2, by rw [c4, c5]; ring⟩
    rw [c1, hy0, hy2, zero_add, hy45, mul_zero, mul_zero, sub_self]
  rw [show (4 : ℕ) = 3 + 1 from rfl, lowerSeries_succ exDim6 (by omega), mulSubmodule_le_iff]
  intro x _ y hy
  obtain ⟨hy0, hy1, hy2, hy45⟩ := h3 hy
  rw [Submodule.mem_bot, exDim6_prec_eq, hy0, hy1, hy2, zero_add, hy45]
  simp

private def exDim6Basis : Fin 6 → (Fin 6 → ℂ)
  | 0 => Pi.single 3 1
  | 1 => Pi.single 4 1 - Pi.single 5 1
  | 2 => Pi.single 1 1
  | 3 => Pi.single 4 1
  | 4 => Pi.single 2 1
  | 5 => Pi.single 0 1

private def exDim6Pivot : Fin 6 → Fin 6
  | 0 => 3
  | 1 => 5
  | 2 => 1
  | 3 => 4
  | 4 => 2
  | 5 => 0

private theorem exDim6Basis_prec_mem (r : Fin 6) (y : Fin 6 → ℂ) :
    exDim6.prec (exDim6Basis r) y ∈
      Submodule.span ℂ (Set.range fun t : Fin r.1 ↦ exDim6Basis ⟨t.1, lt_trans t.2 r.2⟩) ∧
    exDim6.prec y (exDim6Basis r) ∈
      Submodule.span ℂ (Set.range fun t : Fin r.1 ↦ exDim6Basis ⟨t.1, lt_trans t.2 r.2⟩) := by
  rcases lt_or_ge r.1 3 with hr3 | hr3
  · rcases r with ⟨rv, hrv⟩
    change rv < 3 at hr3
    interval_cases rv
    · have hL : exDim6.prec (exDim6Basis 0) y = 0 := by rw [exDim6_prec_eq]; simp [exDim6Basis]
      have hR : exDim6.prec y (exDim6Basis 0) = 0 := by rw [exDim6_prec_eq]; simp [exDim6Basis]
      change exDim6.prec (exDim6Basis 0) y ∈ _ ∧ exDim6.prec y (exDim6Basis 0) ∈ _
      rw [hL, hR]
      exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
    · have hL : exDim6.prec (exDim6Basis 1) y = 0 := by rw [exDim6_prec_eq]; simp [exDim6Basis]
      have hR : exDim6.prec y (exDim6Basis 1) = 0 := by rw [exDim6_prec_eq]; simp [exDim6Basis]
      change exDim6.prec (exDim6Basis 1) y ∈ _ ∧ exDim6.prec y (exDim6Basis 1) ∈ _
      rw [hL, hR]
      exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
    · let S := Submodule.span ℂ
        (Set.range fun t : Fin 2 ↦ exDim6Basis ⟨t.1, lt_trans t.2 hrv⟩)
      have hL : exDim6.prec (exDim6Basis 2) y = 0 := by rw [exDim6_prec_eq]; simp [exDim6Basis]
      have hR : exDim6.prec y (exDim6Basis 2) =
          (y 0 + y 2 + y 4 + y 5) • exDim6Basis 0 + (y 0 + y 2) • exDim6Basis 1 := by
        rw [exDim6_prec_eq]; simp [exDim6Basis]
      change exDim6.prec (exDim6Basis 2) y ∈ S ∧ exDim6.prec y (exDim6Basis 2) ∈ S
      rw [hL, hR]
      exact ⟨S.zero_mem, S.add_mem
        (S.smul_mem _ (Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩))
        (S.smul_mem _ (Submodule.subset_span ⟨⟨1, by omega⟩, rfl⟩))⟩
  · let S := Submodule.span ℂ (Set.range fun t : Fin r.1 ↦ exDim6Basis ⟨t.1, lt_trans t.2 r.2⟩)
    have hmem : ∀ s : ℕ, (hs : s < r.1) → exDim6Basis ⟨s, lt_trans hs r.2⟩ ∈ S :=
      fun s hs ↦ Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩
    have hall : ∀ u v : Fin 6 → ℂ, exDim6.prec u v ∈ S := by
      intro u v
      have heq : exDim6.prec u v =
          (u 0 * (v 2 + v 4 + v 5) - (u 2 + u 4 + u 5) * v 0) • exDim6Basis 2 +
          ((u 0 + u 2 + u 4 + u 5) * v 1 + 2 * (u 4 + u 5) * v 0) • exDim6Basis 0 +
          (u 0 * v 0 + (u 0 + u 2) * v 1) • exDim6Basis 1 := by
        rw [exDim6_prec_eq]; rfl
      rw [heq]
      exact S.add_mem (S.add_mem (S.smul_mem _ (hmem 2 (by omega)))
        (S.smul_mem _ (hmem 0 (by omega)))) (S.smul_mem _ (hmem 1 (by omega)))
    exact ⟨hall _ _, hall _ _⟩

/-- `exDim6` is supersolvable, via the chain of ideals spanned by
`e₄`, `e₅ - e₆`, `e₂`, `e₅`, `e₃`, `e₁`. -/
theorem isSupersolvable_exDim6 : IsSupersolvable exDim6 := by
  have hfin6 : Module.finrank ℂ (Fin 6 → ℂ) = 6 := Module.finrank_fin_fun ℂ
  rw [isSupersolvable_iff]
  let chain : Fin (Module.finrank ℂ (Fin 6 → ℂ) + 1) → Submodule ℂ (Fin 6 → ℂ) :=
    fun k ↦ Submodule.span ℂ
      (Set.range (fun i : Fin k.1 ↦ exDim6Basis ⟨i.1, by have := k.2; omega⟩))
  have hchain_dim : ∀ k : Fin (Module.finrank ℂ (Fin 6 → ℂ) + 1),
      Module.finrank ℂ (chain k) = k.1 := by
    intro k
    dsimp only [chain]
    apply finrank_span_range_eq_of_tri
      (fun i : Fin k.1 ↦ exDim6Basis ⟨i.1, by have := k.2; omega⟩)
      (fun i : Fin k.1 ↦ exDim6Pivot ⟨i.1, by have := k.2; omega⟩)
    · intro i
      have hi : i.1 < 6 := by have := i.2; have := k.2; omega
      rcases i with ⟨i, hi_k⟩
      interval_cases i <;> simp [exDim6Basis, exDim6Pivot]
    · intro i j hji
      have hi : i.1 < 6 := by have := i.2; have := k.2; omega
      have hj : j.1 < 6 := by have := j.2; have := k.2; omega
      rcases i with ⟨i, hi_k⟩
      rcases j with ⟨j, hj_k⟩
      change j < i at hji
      interval_cases i <;> interval_cases j <;> simp [exDim6Basis, exDim6Pivot]
  refine ⟨chain, ?_, ?_, ?_, ?_, hchain_dim⟩
  · have hempty : Set.range (fun i : Fin (0 : Fin (Module.finrank ℂ (Fin 6 → ℂ) + 1)).1 ↦
        exDim6Basis ⟨i.1, by omega⟩) = ∅ := by
      ext x; simp
    change Submodule.span ℂ _ = ⊥
    rw [hempty, Submodule.span_empty]
  · apply Submodule.eq_top_of_finrank_eq
    rw [hchain_dim]
  · intro a b hab
    dsimp only [chain]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨i.1, lt_of_lt_of_le i.2 hab⟩, rfl⟩
  · intro k
    dsimp only [chain]
    rw [isIdeal_span_range_iff _ (fun j : Fin 6 ↦ Pi.single j (1 : ℂ))
      (span_range_piSingle_eq_top ℂ 6)]
    intro i j
    let r : Fin 6 := ⟨i.1, by have := i.2; have := k.2; omega⟩
    have hsub : Submodule.span ℂ (Set.range fun t : Fin r.1 ↦
        exDim6Basis ⟨t.1, lt_trans t.2 r.2⟩) ≤ chain k := by
      refine Submodule.span_mono ?_
      rintro _ ⟨t, rfl⟩
      exact ⟨⟨t.1, lt_trans t.2 i.2⟩, rfl⟩
    obtain ⟨hL, hR⟩ := exDim6Basis_prec_mem r (Pi.single j 1)
    exact ⟨hsub hL, hsub hR⟩

/-- The maximal abelian subalgebra dimension of `exDim6` is `α(exDim6) = 4`. -/
theorem alphaInv_exDim6 : alphaInv exDim6 = 4 := by
  have hfin6 : Module.finrank ℂ (Fin 6 → ℂ) = 6 := Module.finrank_fin_fun ℂ
  refine le_antisymm ?_ ?_
  · by_contra hgt
    have hge5 : 5 ≤ alphaInv exDim6 := by omega
    obtain ⟨S, _, habS, hdimS⟩ := exists_abelianSubalgebra_finrank_eq_alphaInv exDim6
    have hcod1 : Module.finrank ℂ (Fin 6 → ℂ) - 1 ≤ Module.finrank ℂ S := by omega
    obtain ⟨a, b, hab_ne, hmem⟩ :=
      finrank_sub_one_inter_pair hcod1 (Pi.single 0 (1 : ℂ)) (Pi.single 1 (1 : ℂ))
    have ha0 : a = 0 := by
      have hxx : exDim6.prec (a • Pi.single 0 1 + b • Pi.single 1 1)
          (a • Pi.single 0 1 + b • Pi.single 1 1) = 0 :=
        isAbelian_iff.mp habS _ hmem _ hmem
      obtain ⟨_, _, _, h3, h4, _⟩ :=
        exDim6_prec_coords (a • Pi.single 0 1 + b • Pi.single 1 1)
          (a • Pi.single 0 1 + b • Pi.single 1 1)
      have h3' : a * b = 0 := by
        have := congrFun hxx 3; rw [h3] at this; simpa using this
      have h4' : a * a + a * b = 0 := by
        have := congrFun hxx 4; rw [h4] at this; simpa using this
      rw [h3', add_zero] at h4'
      exact mul_self_eq_zero.mp h4'
    have hb_ne : b ≠ 0 := hab_ne.resolve_left (not_not.mpr ha0)
    have he2_S : Pi.single 1 (1 : ℂ) ∈ S := by
      rw [ha0, zero_smul, zero_add] at hmem
      exact (Submodule.smul_mem_iff S hb_ne).mp hmem
    obtain ⟨c, d, hcd_ne, hmem2⟩ :=
      finrank_sub_one_inter_pair hcod1 (Pi.single 0 (1 : ℂ)) (Pi.single 2 (1 : ℂ))
    have hc0 : c = 0 := by
      have hxx := congrFun (isAbelian_iff.mp habS _ hmem2 _ hmem2) 4
      obtain ⟨_, _, _, _, h4, _⟩ :=
        exDim6_prec_coords (c • Pi.single 0 1 + d • Pi.single 2 1)
          (c • Pi.single 0 1 + d • Pi.single 2 1)
      rw [h4] at hxx
      exact mul_self_eq_zero.mp (by simpa using hxx)
    have hd_ne : d ≠ 0 := hcd_ne.resolve_left (not_not.mpr hc0)
    have he3_S : Pi.single 2 (1 : ℂ) ∈ S := by
      rw [hc0, zero_smul, zero_add] at hmem2
      exact (Submodule.smul_mem_iff S hd_ne).mp hmem2
    have h32 := congrFun (isAbelian_iff.mp habS _ he3_S _ he2_S) 3
    obtain ⟨_, _, _, h3, _, _⟩ :=
      exDim6_prec_coords (Pi.single 2 (1 : ℂ)) (Pi.single 1 (1 : ℂ))
    rw [h3] at h32
    norm_num at h32
  · let v : Fin 4 → (Fin 6 → ℂ)
      | 0 => Pi.single 2 1
      | 1 => Pi.single 3 1
      | 2 => Pi.single 4 1
      | 3 => Pi.single 5 1
    let p : Fin 4 → Fin 6
      | 0 => 2
      | 1 => 3
      | 2 => 4
      | 3 => 5
    have hdimV : Module.finrank ℂ (Submodule.span ℂ (Set.range v)) = 4 := by
      apply finrank_span_range_eq_of_tri v p
      · intro i; fin_cases i <;> simp [v, p]
      · intro i j hji; fin_cases i <;> fin_cases j <;> simp at hji <;> simp [v, p]
    have habV : IsAbelian exDim6 (Submodule.span ℂ (Set.range v)) := by
      rw [isAbelian_span_range_iff]
      intro i j
      rw [exDim6_prec_eq]
      fin_cases i <;> fin_cases j <;> simp [v]
    calc 4 = Module.finrank ℂ (Submodule.span ℂ (Set.range v)) := hdimV.symm
      _ ≤ alphaInv exDim6 := finrank_le_alphaInv habV.isSubalgebra habV

/-- The maximal abelian ideal dimension of `exDim6` is `β(exDim6) = 3`. -/
theorem betaInv_exDim6 : betaInv exDim6 = 3 := by
  refine le_antisymm ?_ ?_
  · rw [betaInv_le_iff]
    intro I hidI habI
    let A := I ⊔ centre exDim6
    have hidA : IsIdeal exDim6 A := hidI.sup (isIdeal_centre exDim6)
    have habA : IsAbelian exDim6 A := habI.sup_centre
    suffices hAdim : Module.finrank ℂ A ≤ 3 from
      le_trans (Submodule.finrank_mono le_sup_left) hAdim
    have hcen_le : centre exDim6 ≤ A := le_sup_right
    have he4_A : Pi.single 3 (1 : ℂ) ∈ A := hcen_le <| mem_centre_iff.mpr fun y ↦ by
      rw [exDim6_prec_eq, exDim6_prec_eq]; simp
    have he56_A : Pi.single 4 (1 : ℂ) - Pi.single 5 (1 : ℂ) ∈ A :=
      hcen_le <| mem_centre_iff.mpr fun y ↦ by rw [exDim6_prec_eq, exDim6_prec_eq]; simp
    have hx_e5 : ∀ x ∈ A, x 0 • (Pi.single 1 (1 : ℂ)) ∈ A := by
      intro x hxA
      have hmem : exDim6.prec x (Pi.single 4 1) ∈ A := (isIdeal_iff.mp hidA x hxA _).1
      have heq : exDim6.prec x (Pi.single 4 1) = x 0 • Pi.single 1 1 := by
        rw [exDim6_prec_eq]; simp
      rwa [heq] at hmem
    by_cases he2_A : Pi.single 1 (1 : ℂ) ∈ A
    · let wZ2 : Fin 3 → (Fin 6 → ℂ)
        | 0 => Pi.single 1 1
        | 1 => Pi.single 3 1
        | 2 => Pi.single 4 1 - Pi.single 5 1
      have hA_le : A ≤ Submodule.span ℂ (Set.range wZ2) := by
        intro x hxA
        have hxe2 := isAbelian_iff.mp habA x hxA (Pi.single 1 1) he2_A
        obtain ⟨_, _, _, c3, c4, _⟩ := exDim6_prec_coords x (Pi.single 1 1)
        have hc3 : x 0 + x 2 + x 4 + x 5 = 0 := by
          have h := congrFun hxe2 3; rw [c3] at h; simpa using h
        have hc4 : x 0 + x 2 = 0 := by
          have h := congrFun hxe2 4; rw [c4] at h; simpa using h
        have hx45 : x 4 + x 5 = 0 := by
          calc x 4 + x 5 = (x 0 + x 2 + x 4 + x 5) - (x 0 + x 2) := by ring
            _ = 0 := by rw [hc3, hc4, sub_self]
        have hxx := isAbelian_iff.mp habA x hxA x hxA
        obtain ⟨_, _, _, _, d4, _⟩ := exDim6_prec_coords x x
        have hx0 : x 0 = 0 := by
          have h := congrFun hxx 4
          rw [d4, hc4, zero_mul, add_zero] at h
          exact mul_self_eq_zero.mp (by simpa using h)
        have hx2 : x 2 = 0 := by rw [hx0, zero_add] at hc4; exact hc4
        have hx5 : x 5 = -x 4 := eq_neg_of_add_eq_zero_right hx45
        have hdecomp : x = x 1 • wZ2 0 + x 3 • wZ2 1 + x 4 • wZ2 2 := by
          refine vec6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [wZ2, hx0, hx2, hx5]
        rw [hdecomp]
        exact Submodule.add_mem _
          (Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
      exact le_trans (Submodule.finrank_mono hA_le)
        (le_trans (finrank_span_le_card _)
          (by rw [Set.toFinset_range]; exact le_trans Finset.card_image_le (by simp)))
    · have hx0_zero : ∀ x ∈ A, x 0 = 0 := fun x hxA ↦ by
        by_contra hx0
        exact he2_A ((Submodule.smul_mem_iff A hx0).mp (hx_e5 x hxA))
      have hx245_zero : ∀ x ∈ A, x 2 + x 4 + x 5 = 0 := by
        intro x hxA
        have hx0 := hx0_zero x hxA
        have hxe1_A : exDim6.prec x (Pi.single 0 1) ∈ A :=
          (isIdeal_iff.mp hidA x hxA _).1
        have hsub : (-(x 2 + x 4 + x 5)) • Pi.single 1 (1 : ℂ) ∈ A := by
          convert A.sub_mem hxe1_A (A.smul_mem (2 * (x 4 + x 5)) he4_A) using 1
          rw [exDim6_prec_eq, hx0]
          refine vec6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp
        by_contra hsum_ne
        exact he2_A ((Submodule.smul_mem_iff A (neg_ne_zero.mpr hsum_ne)).mp hsub)
      have hz2_x1 : ∀ z ∈ A, ∀ x ∈ A, z 2 * x 1 = 0 := by
        intro z hzA x hxA
        have hzx := congrFun (isAbelian_iff.mp habA z hzA x hxA) 4
        obtain ⟨_, _, _, _, c4, _⟩ := exDim6_prec_coords z x
        rw [c4, hx0_zero z hzA] at hzx
        simpa using hzx
      by_cases hex1 : ∃ y ∈ A, y 1 ≠ 0
      · rcases hex1 with ⟨y, hyA, hy1_ne⟩
        have hy0 : y 0 = 0 := hx0_zero y hyA
        have hy2 : y 2 = 0 := (mul_eq_zero.mp (hz2_x1 y hyA y hyA)).resolve_right hy1_ne
        have hy45 : y 4 + y 5 = 0 := by
          have h := hx245_zero y hyA; rw [hy2, zero_add] at h; exact h
        have hy5 : y 5 = -y 4 := eq_neg_of_add_eq_zero_right hy45
        have hy_eq : y 1 • Pi.single 1 (1 : ℂ) =
            y - y 3 • Pi.single 3 1 - y 4 • (Pi.single 4 1 - Pi.single 5 1) := by
          refine vec6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [hy0, hy2, hy5]
        have hy1_mem : y 1 • Pi.single 1 (1 : ℂ) ∈ A := by
          rw [hy_eq]
          exact A.sub_mem (A.sub_mem hyA (A.smul_mem _ he4_A)) (A.smul_mem _ he56_A)
        exact (he2_A ((Submodule.smul_mem_iff A hy1_ne).mp hy1_mem)).elim
      · push Not at hex1
        let wC : Fin 3 → (Fin 6 → ℂ)
          | 0 => Pi.single 3 1
          | 1 => Pi.single 4 1 - Pi.single 2 1
          | 2 => Pi.single 5 1 - Pi.single 2 1
        have hA_le : A ≤ Submodule.span ℂ (Set.range wC) := by
          intro x hxA
          have hx0 := hx0_zero x hxA
          have hx1 := hex1 x hxA
          have hx2 : x 2 = -(x 4 + x 5) := by
            have h := hx245_zero x hxA
            have h' : x 2 + (x 4 + x 5) = 0 := by rwa [add_assoc] at h
            exact eq_neg_of_add_eq_zero_left h'
          have hdecomp : x = x 3 • wC 0 + x 4 • wC 1 + x 5 • wC 2 := by
            refine vec6_ext ?_ ?_ ?_ ?_ ?_ ?_
            · simp [wC, hx0]
            · simp [wC, hx1]
            · simp [wC, hx2]; ring
            · simp [wC]
            · simp [wC]
            · simp [wC]
          rw [hdecomp]
          exact Submodule.add_mem _
            (Submodule.add_mem _
              (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
              (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
        exact le_trans (Submodule.finrank_mono hA_le)
          (le_trans (finrank_span_le_card _)
            (by rw [Set.toFinset_range]; exact le_trans Finset.card_image_le (by simp)))
  · have hfin6 : Module.finrank ℂ (Fin 6 → ℂ) = 6 := Module.finrank_fin_fun ℂ
    have hcod2 := betaInv_eq_sub_two_or_sub_three exDim6 isSupersolvable_exDim6
      (by rw [alphaInv_exDim6, hfin6])
    rw [hfin6] at hcod2
    omega

end ExDim6

end Papers.arxiv_2202_03214
