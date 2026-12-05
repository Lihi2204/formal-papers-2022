module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Driss Bennis, Juan Ramón García Rozas,
   Hanane Ouberka, Luis Oyonarte, "A new approach to projectivity in the categories of
   complexes, II", arXiv:2203.01067 (v1), https://arxiv.org/abs/2203.01067. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.QuasiFrobenius.FaithWalker
public import PaperLib.RingTheory.Semisimple.Homological
public import Papers.arxiv_2203_01067.HomAndFlat

import PaperLib.RingTheory.Artinian.Semiartinian.Basic
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import TauCeti.RingTheory.Idempotents.Semiperfect
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Subprojectivity Domains of Particular Chain Complexes

Over an associative ring with unit `R` (without commutativity assumptions unless explicitly stated),
we formalize under standard Lean axioms the theory of subprojectivity domains of individual chain
complexes:

1. **Faith's projective-implies-injective characterization of quasi-Frobenius rings**:
   establishing `isQuasiFrobenius_iff_forall_projective_injective` and
   `isQuasiFrobenius_iff_forall_projective_injective_moduleCat` over an arbitrary ring `R` via the
   ascending chain condition on left annihilators, Utumi's self-injective radical theorem,
   Mewborn--Winton radical nilpotence, infinite orthogonal idempotent lifting, Kaplansky--Goodearl
   semisimplicity of `R ⧸ Ring.jacobson R`, and Nakayama's socle-top bijection over semiprimary
   left self-injective rings.
2. **Subprojectivity of exact complexes against bounded-above complexes and quasi-Frobenius rings**:
   the three-way equivalence `subprojective_of_cycles_tfae` characterizing `Ring.IsQuasiFrobenius R`
   via cyclewise subprojectivity of exact chain complexes against bounded-above complexes and
   shifted sphere complexes.
3. **Shifted disk complexes and infinite coproducts of shifted disks**:
   `mem_subprojDomObj_chainShift_diskComplex_iff`, `mem_subprojDomObj_diskComplex_iff`, and
   `mem_subprojDomObj_sigma_chainShift_diskComplex_iff`.
4. **Cyclewise subprojectivity for bounded-below complexes against exact complexes**:
   `mem_subprojDomObj_of_acyclic_of_isBoundedBelow` and its specializations to bounded-below
   complexes of finitely presented modules (`flatComplexes_le_subprojDomObj_of_boundedBelow_fp`) and
   projective modules (`acyclic_le_subprojDomObj_of_boundedBelow_projective`).
5. **Counterexamples to removing boundedness-below and to reversing the cyclewise criterion**:
   unbounded complete resolutions over non-semisimple quasi-Frobenius rings
   (`exists_not_isBounded_and_acyclic_not_mem_subprojDomObj`, instantiated on `ZMod 4`), left IF
   rings (`IsLeftIFRing`), and disk-complex counterexamples over non-regular left IF rings
   (`exists_fp_not_projective_and_acyclic_mem_subprojDomObj_diskComplex` and
   `exists_boundedBelow_fp_and_acyclic_mem_subprojDomObj_not_cycles`, instantiated on `ZMod 4`).

## Main declarations

- `Papers.arxiv_2203_01067.isQuasiFrobenius_iff_forall_projective_injective`,
  `Papers.arxiv_2203_01067.isQuasiFrobenius_iff_forall_projective_injective_moduleCat`,
  `Papers.arxiv_2203_01067.isContravariantHomExact_isProjective_of_acyclic`,
  `Papers.arxiv_2203_01067.subprojective_of_cycles_tfae`,
  `Papers.arxiv_2203_01067.isQuasiFrobenius_iff_forall_acyclic_isBoundedAbove_subprojDomObj`,
  `Papers.arxiv_2203_01067.isQuasiFrobenius_iff_forall_acyclic_sphereComplex_subprojDomObj`.
- `Papers.arxiv_2203_01067.mem_subprojDomObj_chainShift_diskComplex_iff`,
  `Papers.arxiv_2203_01067.mem_subprojDomObj_diskComplex_iff`,
  `Papers.arxiv_2203_01067.mem_subprojDomObj_sigma_chainShift_diskComplex_iff`,
  `Papers.arxiv_2203_01067.mem_subprojDomObj_of_acyclic_of_isBoundedBelow`,
  `Papers.arxiv_2203_01067.flatComplexes_le_subprojDomObj_of_boundedBelow_fp`,
  `Papers.arxiv_2203_01067.acyclic_le_subprojDomObj_of_boundedBelow_projective`.
- `Papers.arxiv_2203_01067.exists_not_isBounded_and_acyclic_not_mem_subprojDomObj`,
  `Papers.arxiv_2203_01067.exists_not_isBounded_and_acyclic_not_mem_subprojDomObj_zmod_four`,
  `Papers.arxiv_2203_01067.IsLeftIFRing`,
  `Papers.arxiv_2203_01067.IsLeftIFRing.of_isQuasiFrobenius`,
  `Papers.arxiv_2203_01067.exists_fp_not_projective_and_acyclic_mem_subprojDomObj_diskComplex`,
  `Papers.arxiv_2203_01067.exists_boundedBelow_fp_and_acyclic_mem_subprojDomObj_not_cycles`,
  `Papers.arxiv_2203_01067.exists_boundedBelow_fp_and_acyclic_mem_subprojDomObj_zmod_four`.

## Source correspondence

- `main.tex` (`arXiv:2203.01067v1`), Section 2 ("Subprojectivity
  domains of particular complexes", lines 190–312):
  - Proposition 2.2 (, lines 210–222, together with Faith's characterization cited
    in its proof): `isQuasiFrobenius_iff_forall_projective_injective`,
    `isQuasiFrobenius_iff_forall_projective_injective_moduleCat`,
    `isContravariantHomExact_isProjective_of_acyclic`, `subprojective_of_cycles_tfae`,
    `isQuasiFrobenius_iff_forall_acyclic_isBoundedAbove_subprojDomObj`,
    `isQuasiFrobenius_iff_forall_acyclic_sphereComplex_subprojDomObj`.
  - Lemma 2.3 (, lines 228–234): `mem_subprojDomObj_chainShift_diskComplex_iff`,
    `mem_subprojDomObj_diskComplex_iff`.
  - Proposition 2.4 (, lines 236–241):
    `mem_subprojDomObj_sigma_chainShift_diskComplex_iff`,
    `subprojDomObj_sigma_chainShift_diskComplex_eq`.
  - Theorem 2.6 (, lines 265–269):
    `mem_subprojDomObj_of_acyclic_of_isBoundedBelow`.
  - First unnumbered corollary (`main.tex` lines 272–274):
    `flatComplexes_le_subprojDomObj_of_boundedBelow_fp`.
  - Second unnumbered corollary (`main.tex` lines 275–277):
    `acyclic_le_subprojDomObj_of_boundedBelow_projective`.
  - Example 2.9 (, lines 280–302):
    `exists_not_isBounded_and_acyclic_not_mem_subprojDomObj`,
    `exists_not_isBounded_and_acyclic_not_mem_subprojDomObj_zmod_four`.
  - Example 2.10 (, lines 309–311): `IsLeftIFRing`, `isLeftIFRing_iff`,
    `IsLeftIFRing.of_isQuasiFrobenius`,
    `exists_fp_not_projective_and_acyclic_mem_subprojDomObj_diskComplex`,
    `exists_boundedBelow_fp_and_acyclic_mem_subprojDomObj_not_cycles`,
    `exists_boundedBelow_fp_and_acyclic_mem_subprojDomObj_zmod_four`.

## Formalization Notes

None.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open scoped Pointwise

universe u

namespace Papers.arxiv_2203_01067

/-! ### 1. Faith's Projective-Implies-Injective Theorem for Quasi-Frobenius Rings -/

section FaithTheorem

variable {R : Type u} [Ring R]

private lemma not_strictMono_leftAnnihilator_of_baer_finsupp
    (hBaerNat : Module.Baer R (ℕ →₀ R)) {L : ℕ → Ideal R} (hstrict : StrictMono L)
    (hclosed : ∀ n : ℕ, Ring.leftAnnihilator (Ring.rightAnnihilator (L n : Set R) : Set R) = L n) :
    False := by
  classical
  let B : ℕ → Submodule Rᵐᵒᵖ R := fun n ↦ Ring.rightAnnihilator (L n : Set R)
  have hex_b : ∀ n : ℕ, ∃ b : R, b ∈ B n ∧ b ∉ B (n + 1) := fun n ↦ by
    by_contra! hle
    have hleL : L (n + 1) ≤ L n := by
      rw [← hclosed n, ← hclosed (n + 1)]; exact Ring.leftAnnihilator_anti hle
    exact (lt_self_iff_false (L n)).mp ((hstrict (Nat.lt_succ_self n)).trans_le hleL)
  choose b hb_in hb_out using hex_b
  let U : Ideal R := ⨆ m : ℕ, L m
  have hmemU : ∀ x : U, ∃ m : ℕ, x.1 ∈ L m := fun x ↦
    (Submodule.mem_iSup_of_directed L hstrict.monotone.directed_le).mp x.2
  have hvanish : ∀ (x : R) {m n : ℕ}, x ∈ L m → m ≤ n → x * b n = 0 := fun x {m n} hxm hmn ↦
    Ring.mem_rightAnnihilator.mp (hb_in n) x (hstrict.monotone hmn hxm)
  let f : U →ₗ[R] (ℕ →₀ R) :=
    { toFun := fun x ↦
        Finsupp.onFinset (Finset.range (hmemU x).choose) (fun n ↦ x.1 * b n) fun n hn ↦ by
          rw [Finset.mem_range]; by_contra hge
          exact hn (hvanish x.1 (hmemU x).choose_spec (Nat.le_of_not_lt hge))
      map_add' := fun x y ↦ by ext n; simp [add_mul]
      map_smul' := fun r x ↦ by ext n; simp [mul_assoc] }
  obtain ⟨g, hg⟩ := hBaerNat U f
  let u : ℕ →₀ R := g 1
  let N : ℕ := u.support.sup fun k ↦ k + 1
  have huN : u N = 0 := Finsupp.notMem_support_iff.mp fun hmem ↦ by
    have := Finset.le_sup (f := fun k ↦ k + 1) hmem; omega
  have hnotB : ¬ ∀ y ∈ L (N + 1), y * b N = 0 := fun hall ↦
    hb_out N (Ring.mem_rightAnnihilator.mpr hall)
  push Not at hnotB
  obtain ⟨y, hyL, hyb⟩ := hnotB
  have hyU : y ∈ U := Submodule.mem_iSup_of_mem (N + 1) hyL
  have hgy : g y = y • u := by simpa [u] using g.map_smul y (1 : R)
  refine hyb ?_
  calc
    y * b N = f ⟨y, hyU⟩ N := rfl
    _ = g y N := (congrArg (fun w : ℕ →₀ R ↦ w N) (hg y hyU)).symm
    _ = (y • u) N := congrArg (fun w : ℕ →₀ R ↦ w N) hgy
    _ = 0 := by rw [Finsupp.smul_apply, huN, smul_zero]

private lemma monotone_leftAnnihilator_stabilizes_of_baer_finsupp
    (hBaerNat : Module.Baer R (ℕ →₀ R)) (I : ℕ → Ideal R) (hmono : Monotone I)
    (hann : ∀ n : ℕ, ∃ S : Set R, I n = Ring.leftAnnihilator S) :
    ∃ N : ℕ, ∀ m ≥ N, I m = I N := by
  classical
  have hclosed : ∀ n : ℕ,
      Ring.leftAnnihilator (Ring.rightAnnihilator (I n : Set R) : Set R) = I n := fun n ↦ by
    obtain ⟨S, hS⟩ := hann n; rw [hS, Ring.leftAnnihilator_rightAnnihilator_leftAnnihilator]
  by_contra hnot; push Not at hnot
  let step : ℕ → ℕ := fun k ↦ (hnot k).choose
  let idx : ℕ → ℕ := fun n ↦ step^[n] 0
  have hstrict : StrictMono (fun n ↦ I (idx n)) :=
    strictMono_nat_of_lt_succ fun n ↦ by
      rw [show idx (n + 1) = step (idx n) from Function.iterate_succ_apply' step n 0]
      exact lt_of_le_of_ne (hmono (hnot (idx n)).choose_spec.1) (hnot (idx n)).choose_spec.2.symm
  exact not_strictMono_leftAnnihilator_of_baer_finsupp hBaerNat hstrict fun n ↦ hclosed (idx n)

private lemma exists_maximal_leftAnnihilator_of_baer_finsupp
    (hBaerNat : Module.Baer R (ℕ →₀ R)) (𝒜 : Set (Ideal R)) (hne : 𝒜.Nonempty)
    (hann : ∀ I ∈ 𝒜, ∃ S : Set R, I = Ring.leftAnnihilator S) :
    ∃ M ∈ 𝒜, ∀ J ∈ 𝒜, M ≤ J → J = M := by
  classical
  by_contra hno; push Not at hno
  obtain ⟨I₀, hI₀⟩ := hne
  have hex : ∀ x : 𝒜, ∃ y : 𝒜, x.1 < y.1 := fun x ↦
    let ⟨J, hJ𝒜, hle, hneJ⟩ := hno x.1 x.2; ⟨⟨J, hJ𝒜⟩, lt_of_le_of_ne hle hneJ.symm⟩
  choose nxt hnxt using hex
  let seq : ℕ → 𝒜 := fun n ↦ nxt^[n] ⟨I₀, hI₀⟩
  have hstrict : StrictMono (fun n ↦ (seq n).1) :=
    strictMono_nat_of_lt_succ fun n ↦ by
      rw [show seq (n + 1) = nxt (seq n) from Function.iterate_succ_apply' nxt n _]
      exact hnxt (seq n)
  exact not_strictMono_leftAnnihilator_of_baer_finsupp hBaerNat hstrict fun n ↦ by
    obtain ⟨S, hS⟩ := hann (seq n).1 (seq n).2
    rw [hS, Ring.leftAnnihilator_rightAnnihilator_leftAnnihilator]

private lemma exists_mul_mul_eq_of_disjoint_leftAnnihilator [Ring.IsLeftSelfInjective R]
    (a : R) {K : Ideal R} (hdisj : Ring.leftAnnihilator ({a} : Set R) ⊓ K = ⊥) :
    ∃ b : R, ∀ k ∈ K, k * a * b = k := by
  let ψ : K →ₗ[R] R := (LinearMap.mulRight R a).comp K.subtype
  have hψ_inj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro k hk
    have hka : k.1 ∈ Ring.leftAnnihilator ({a} : Set R) :=
      Ring.mem_leftAnnihilator.mpr fun _ h ↦ h ▸ hk
    exact Subtype.ext ((Submodule.mem_bot R).mp (hdisj ▸ ⟨hka, k.2⟩))
  let e : K ≃ₗ[R] LinearMap.range ψ := LinearEquiv.ofInjective ψ hψ_inj
  let α : LinearMap.range ψ →ₗ[R] R := K.subtype.comp e.symm.toLinearMap
  obtain ⟨g, hg⟩ := Ring.IsLeftSelfInjective.baer_self (LinearMap.range ψ) α
  refine ⟨g 1, fun k hk ↦ ?_⟩
  have hmem : k * a ∈ LinearMap.range ψ := ⟨⟨k, hk⟩, rfl⟩
  have hesymm : e.symm ⟨k * a, hmem⟩ = ⟨k, hk⟩ := e.injective (by rw [e.apply_symm_apply]; rfl)
  have hga : g (k * a) = k * a * g 1 := by simpa [smul_eq_mul] using g.map_smul (k * a) (1 : R)
  exact hga.symm.trans ((hg (k * a) hmem).trans (by simp [α, hesymm]))

variable (R) in
private def utumiIdeal : Ideal R where
  carrier := {a : R | TauCeti.IsEssential (Ring.leftAnnihilator ({a} : Set R))}
  zero_mem' := by
    change TauCeti.IsEssential (Ring.leftAnnihilator ({0} : Set R))
    rw [Ring.leftAnnihilator_singleton_zero]; exact TauCeti.isEssential_top
  add_mem' {a b} ha hb := by
    refine (ha.inf hb).mono fun x ⟨hxa, hxb⟩ ↦ Ring.mem_leftAnnihilator.mpr ?_
    rintro _ rfl
    rw [mul_add, Ring.mem_leftAnnihilator.mp hxa a rfl,
      Ring.mem_leftAnnihilator.mp hxb b rfl, add_zero]
  smul_mem' r {a} ha := by
    have hcomap : Ring.leftAnnihilator ({r • a} : Set R) =
        Submodule.comap (LinearMap.mulRight R r) (Ring.leftAnnihilator ({a} : Set R)) := by
      ext x; simp [smul_eq_mul, ← mul_assoc]
    change TauCeti.IsEssential (Ring.leftAnnihilator ({r • a} : Set R))
    rw [hcomap]; exact ha.comap (LinearMap.mulRight R r)

private instance instIsTwoSidedUtumiIdeal : (utumiIdeal R).IsTwoSided where
  mul_mem_of_left {a} b ha := by
    refine ha.mono fun x hx ↦ Ring.mem_leftAnnihilator.mpr ?_
    rintro _ rfl; rw [← mul_assoc, Ring.mem_leftAnnihilator.mp hx a rfl, zero_mul]

private lemma leftAnnihilator_one_sub_eq_bot_of_mem_utumiIdeal {w : R} (hw : w ∈ utumiIdeal R) :
    Ring.leftAnnihilator ({1 - w} : Set R) = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_
  by_contra hx0
  have hxw : x * w = x := by
    have h0 : x * (1 - w) = 0 := Ring.mem_leftAnnihilator.mp hx (1 - w) rfl
    rw [mul_sub, mul_one, sub_eq_zero] at h0; exact h0.symm
  obtain ⟨s, hsw, hsx⟩ := TauCeti.isEssential_iff_forall_exists_smul.mp hw x hx0
  have hsw0 : (s * x) * w = 0 := by
    simpa [smul_eq_mul] using Ring.mem_leftAnnihilator.mp hsw w rfl
  exact hsx (by rw [smul_eq_mul, ← hxw, ← mul_assoc, hsw0])

private lemma utumiIdeal_eq_jacobson [Ring.IsLeftSelfInjective R] :
    utumiIdeal R = Ring.jacobson R := by
  have hright_inv : ∀ w ∈ utumiIdeal R, ∃ b : R, (1 - w) * b = 1 := fun w hw ↦ by
    have hdisj : Ring.leftAnnihilator ({1 - w} : Set R) ⊓ ⊤ = ⊥ := by
      rw [leftAnnihilator_one_sub_eq_bot_of_mem_utumiIdeal hw, bot_inf_eq]
    obtain ⟨b, hb⟩ := exists_mul_mul_eq_of_disjoint_leftAnnihilator (1 - w) hdisj
    exact ⟨b, by simpa using hb 1 Submodule.mem_top⟩
  have hisUnit : ∀ w ∈ utumiIdeal R, IsUnit (1 - w) := fun w hw ↦ by
    obtain ⟨b, hb⟩ := hright_inv w hw
    have hwb : -(w * b) ∈ utumiIdeal R :=
      (utumiIdeal R).neg_mem (Ideal.IsTwoSided.mul_mem_of_left b hw)
    obtain ⟨c, hc⟩ := hright_inv (-(w * b)) hwb
    have hb_eq : 1 - -(w * b) = b := by
      have hb' : b - w * b = 1 := by simpa [sub_mul] using hb
      calc
        1 - -(w * b) = (b - w * b) + w * b := by rw [hb', sub_neg_eq_add]
        _ = b := sub_add_cancel b (w * b)
    rw [hb_eq] at hc
    have hwc : 1 - w = c := by
      calc
        1 - w = (1 - w) * (b * c) := by rw [hc, mul_one]
        _ = ((1 - w) * b) * c := (mul_assoc _ _ _).symm
        _ = c := by rw [hb, one_mul]
    exact ⟨⟨1 - w, b, hb, hwc ▸ hc⟩, rfl⟩
  refine le_antisymm (fun x hx ↦ ?_) (fun j hj ↦ ?_)
  · rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right]
    intro y
    have hxy : -(x * y) ∈ utumiIdeal R :=
      (utumiIdeal R).neg_mem (Ideal.IsTwoSided.mul_mem_of_left y hx)
    have hunit := hisUnit (-(x * y)) hxy
    rwa [sub_neg_eq_add] at hunit
  · change TauCeti.IsEssential (Ring.leftAnnihilator ({j} : Set R))
    rw [TauCeti.isEssential_iff]
    intro K hK
    obtain ⟨b, hb⟩ := exists_mul_mul_eq_of_disjoint_leftAnnihilator j hK
    have hu : IsUnit (1 - j * b) := by
      have hu' := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp hj (-b)
      rwa [mul_neg, ← sub_eq_add_neg] at hu'
    obtain ⟨u, hu_eq⟩ := hu
    refine (Submodule.eq_bot_iff _).mpr fun k hk ↦ ?_
    have hk0 : k * (1 - j * b) = 0 := by rw [mul_sub, mul_one, ← mul_assoc, hb k hk, sub_self]
    calc
      k = k * ((u : R) * (↑u⁻¹ : R)) := by rw [u.mul_inv, mul_one]
      _ = (k * (1 - j * b)) * (↑u⁻¹ : R) := by rw [hu_eq, mul_assoc]
      _ = 0 := by rw [hk0, zero_mul]

private lemma isVonNeumannRegular_quotient_jacobson [Ring.IsLeftSelfInjective R] :
    Ring.IsVonNeumannRegular (R ⧸ Ring.jacobson R) := by
  rw [Ring.isVonNeumannRegular_iff]
  intro ā
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective ā
  let L : Ideal R := Ring.leftAnnihilator ({a} : Set R)
  have hchain : ∀ c ⊆ {K : Ideal R | Disjoint L K}, IsChain (· ≤ ·) c →
      ∀ y ∈ c, ∃ ub ∈ {K : Ideal R | Disjoint L K}, ∀ z ∈ c, z ≤ ub := by
    intro c hcS hch y hyc
    refine ⟨sSup c, Submodule.disjoint_def.mpr fun x hxL hxSup ↦ ?_, fun _ hz ↦ le_sSup hz⟩
    obtain ⟨K, hKc, hxK⟩ := (Submodule.mem_sSup_of_directed ⟨y, hyc⟩ hch.directedOn).mp hxSup
    exact Submodule.disjoint_def.mp (hcS hKc) x hxL hxK
  obtain ⟨K, -, hKmax⟩ := zorn_le_nonempty₀ {K : Ideal R | Disjoint L K} hchain ⊥ disjoint_bot_right
  have hKdisj : Disjoint L K := hKmax.prop
  have hEss : TauCeti.IsEssential (L ⊔ K) := by
    rw [TauCeti.isEssential_iff]
    intro M hM
    have hdisjKM : Disjoint L (K ⊔ M) := Submodule.disjoint_def.mpr fun x hxL hxKM ↦ by
      obtain ⟨k, hkK, m, hmM, rfl⟩ := Submodule.mem_sup.mp hxKM
      have hm_eq : m = (k + m) - k := by abel
      have hm_in : m ∈ (L ⊔ K) ⊓ M :=
        ⟨hm_eq ▸ (L ⊔ K).sub_mem (Submodule.mem_sup_left hxL) (Submodule.mem_sup_right hkK), hmM⟩
      have hm0 : m = 0 := (Submodule.mem_bot R).mp (hM ▸ hm_in)
      rw [hm0, add_zero] at hxL ⊢
      exact Submodule.disjoint_def.mp hKdisj k hxL hkK
    have hKeq : K ⊔ M = K := (hKmax.eq_of_le hdisjKM le_sup_left).symm
    have hMle : M ≤ L ⊔ K := le_sup_right.trans (hKeq.le.trans le_sup_right)
    exact (inf_eq_right.mpr hMle).symm.trans hM
  obtain ⟨b, hb⟩ := exists_mul_mul_eq_of_disjoint_leftAnnihilator a (disjoint_iff.mp hKdisj)
  have hle_ann : L ⊔ K ≤ Ring.leftAnnihilator ({a - a * b * a} : Set R) := by
    refine sup_le (fun l hl ↦ Ring.mem_leftAnnihilator.mpr ?_)
      (fun k hk ↦ Ring.mem_leftAnnihilator.mpr ?_)
    · rintro _ rfl
      have hla : l * a = 0 := Ring.mem_leftAnnihilator.mp hl a rfl
      rw [mul_sub, hla, ← mul_assoc, ← mul_assoc, hla, zero_mul, zero_mul, sub_zero]
    · rintro _ rfl; rw [mul_sub, ← mul_assoc, ← mul_assoc, hb k hk, sub_self]
  have hmemU : a - a * b * a ∈ utumiIdeal R := hEss.mono hle_ann
  rw [utumiIdeal_eq_jacobson] at hmemU
  refine ⟨Ideal.Quotient.mk (Ring.jacobson R) b, ?_⟩
  rw [← map_mul, ← map_mul]
  exact Ideal.Quotient.eq.mpr (by simpa [neg_sub] using (Ring.jacobson R).neg_mem hmemU)

private lemma isNilpotent_jacobson_of_baer_finsupp [Ring.IsLeftSelfInjective R]
    (hBaerNat : Module.Baer R (ℕ →₀ R)) : IsNilpotent (Ring.jacobson R) := by
  classical
  let J : Ideal R := Ring.jacobson R
  let L : ℕ → Ideal R := fun m ↦ Ring.leftAnnihilator ((J ^ m : Ideal R) : Set R)
  have hmono : Monotone L := fun _ _ hm ↦ Ring.leftAnnihilator_anti (Ideal.pow_le_pow_right hm)
  obtain ⟨m, hm⟩ :=
    monotone_leftAnnihilator_stabilizes_of_baer_finsupp hBaerNat L hmono fun _ ↦ ⟨_, rfl⟩
  refine ⟨m, ?_⟩
  rw [Submodule.zero_eq_bot]
  by_contra hne
  have h1not : (1 : R) ∉ L m := fun h1 ↦ hne <| (Submodule.eq_bot_iff _).mpr fun y hy ↦ by
    simpa using Ring.mem_leftAnnihilator.mp h1 y hy
  let 𝒜 : Set (Ideal R) := {I | ∃ x : R, x ∉ L m ∧ I = Ring.leftAnnihilator ({x} : Set R)}
  obtain ⟨I₀, ⟨x₀, hx₀, rfl⟩, hmax⟩ := exists_maximal_leftAnnihilator_of_baer_finsupp hBaerNat 𝒜
    ⟨Ring.leftAnnihilator ({1} : Set R), 1, h1not, rfl⟩ (fun _ ⟨x, _, hxI⟩ ↦ ⟨{x}, hxI⟩)
  have hx₀_succ : x₀ ∉ L (m + 1) := by rwa [hm (m + 1) (Nat.le_succ m)]
  have hex_j : ∃ j ∈ J, x₀ * j ∉ L m := by
    by_contra! hall; apply hx₀_succ
    refine Ring.mem_leftAnnihilator.mpr fun y hy ↦ ?_
    rw [Ideal.IsTwoSided.pow_succ (I := J) (n := m)] at hy
    refine Submodule.mul_induction_on hy (fun j hj w hw ↦ ?_) (fun u v hu hv ↦ ?_)
    · rw [← mul_assoc]; exact Ring.mem_leftAnnihilator.mp (hall j hj) w hw
    · rw [mul_add, hu, hv, add_zero]
  obtain ⟨j, hjJ, hxj_not⟩ := hex_j
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ hx₀ (h0 ▸ (L m).zero_mem)
  have hj_ess : TauCeti.IsEssential (Ring.leftAnnihilator ({j} : Set R)) := by
    change j ∈ utumiIdeal R; rwa [utumiIdeal_eq_jacobson]
  obtain ⟨r, hrj, hrx₀⟩ := TauCeti.isEssential_iff_forall_exists_smul.mp hj_ess x₀ hx₀_ne
  have hr_in : r ∈ Ring.leftAnnihilator ({x₀ * j} : Set R) := by
    rw [Ring.mem_leftAnnihilator]; rintro _ rfl; rw [← mul_assoc]
    simpa [smul_eq_mul] using Ring.mem_leftAnnihilator.mp hrj j rfl
  have hr_out : r ∉ Ring.leftAnnihilator ({x₀} : Set R) := fun hr ↦
    hrx₀ (by simpa [smul_eq_mul] using Ring.mem_leftAnnihilator.mp hr x₀ rfl)
  have hle : Ring.leftAnnihilator ({x₀} : Set R) ≤ Ring.leftAnnihilator ({x₀ * j} : Set R) :=
    fun s hs ↦ Ring.mem_leftAnnihilator.mpr fun _ h ↦ by
      rw [h, ← mul_assoc, Ring.mem_leftAnnihilator.mp hs x₀ rfl, zero_mul]
  exact hr_out (hmax (Ring.leftAnnihilator ({x₀ * j} : Set R)) ⟨x₀ * j, hxj_not, rfl⟩ hle ▸ hr_in)

private lemma lift_isOrthogonalIdempotentSeq_of_ker_isNilpotent {S : Type*} [Ring S]
    (f : R →+* S) (hf : Function.Surjective f) (hker : ∀ x ∈ RingHom.ker f, IsNilpotent x)
    {ē : ℕ → S} (hē : Ring.IsOrthogonalIdempotentSeq ē) :
    ∃ e : ℕ → R, Ring.IsOrthogonalIdempotentSeq e := by
  classical
  have hstep : ∀ (n : ℕ) (t : Fin n → R),
      OrthogonalIdempotents t → (∀ i : Fin n, f (t i) = ē i) →
      ∃ en : R, IsIdempotentElem en ∧ f en = ē n ∧
        OrthogonalIdempotents (Fin.snoc (α := fun _ ↦ R) t en) ∧
        ∀ i : Fin (n + 1), f (Fin.snoc (α := fun _ ↦ R) t en i) = ē i := by
    intro n t ht hmap
    let s : R := ∑ i : Fin n, t i
    have h1 : ē n * f s = 0 := by
      rw [map_sum, Finset.mul_sum]
      exact Finset.sum_eq_zero fun i _ ↦ hmap i ▸ hē.mul_eq_zero (Nat.ne_of_gt i.isLt)
    have h2 : f s * ē n = 0 := by
      rw [map_sum, Finset.sum_mul]
      exact Finset.sum_eq_zero fun i _ ↦ hmap i ▸ hē.mul_eq_zero (Nat.ne_of_lt i.isLt)
    obtain ⟨en, hen_idem, hen_f, hen_s, hs_en⟩ :=
      exists_isIdempotentElem_mul_eq_zero_of_ker_isNilpotent f hker (ē n)
        (RingHom.mem_range.mpr (hf (ē n))) (hē.isIdempotentElem n) s ht.isIdempotentElem_sum h1 h2
    have hst : ∀ i : Fin n, s * t i = t i := fun i ↦ by
      dsimp [s]
      rw [Finset.sum_mul, Finset.sum_eq_single i
        (fun j _ hji ↦ ht.ortho hji) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      exact (ht.idem i).eq
    have hts : ∀ i : Fin n, t i * s = t i := fun i ↦ ht.mul_sum_of_mem (Finset.mem_univ i)
    refine ⟨en, hen_idem, hen_f, ⟨?_, ?_⟩, ?_⟩
    · intro i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Fin.snoc_last]; exact hen_idem
      · rw [Fin.snoc_castSucc]; exact ht.idem j
    · intro i j; refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · refine Fin.lastCases (fun hij ↦ absurd rfl hij) (fun j' _ ↦ ?_) j
        dsimp only; rw [Fin.snoc_last, Fin.snoc_castSucc, ← hst j', ← mul_assoc, hen_s, zero_mul]
      · refine Fin.lastCases (fun _ ↦ ?_) (fun j' hij ↦ ?_) j
        · dsimp only; rw [Fin.snoc_castSucc, Fin.snoc_last, ← hts i', mul_assoc, hs_en, mul_zero]
        · dsimp only; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact ht.ortho fun heq ↦ hij (congrArg Fin.castSucc heq)
    · intro i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Fin.snoc_last]; exact hen_f
      · rw [Fin.snoc_castSucc]; exact hmap j
  let pref : ∀ n : ℕ,
      {t : Fin n → R // OrthogonalIdempotents t ∧ ∀ i : Fin n, f (t i) = ē i} :=
    Nat.rec ⟨Fin.elim0, ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩, fun i ↦ i.elim0⟩ fun n p ↦
      let h := hstep n p.1 p.2.1 p.2.2
      ⟨Fin.snoc (α := fun _ ↦ R) p.1 h.choose, h.choose_spec.2.2.1, h.choose_spec.2.2.2⟩
  have hpref_cast : ∀ (n : ℕ) (i : Fin n),
      (pref (n + 1)).1 (Fin.castSucc i) = (pref n).1 i := fun n i ↦
    Fin.snoc_castSucc (α := fun _ ↦ R) _ _ i
  let e : ℕ → R := fun n ↦ (pref (n + 1)).1 (Fin.last n)
  have he_at : ∀ {k m : ℕ} (hkm : k ≤ m),
      (pref (m + 1)).1 ⟨k, Nat.lt_succ_of_le hkm⟩ = e k := fun {k m} hkm ↦ by
    induction hkm with
    | refl => rfl
    | @step m' hkm' ih => exact (hpref_cast (m' + 1) ⟨k, Nat.lt_succ_of_le hkm'⟩).trans ih
  refine ⟨e, ⟨fun n h0 ↦ ?_, fun n ↦ (pref (n + 1)).2.1.idem (Fin.last n), fun i j hij ↦ ?_⟩⟩
  · have hfn : f (e n) = ē n := (pref (n + 1)).2.2 (Fin.last n)
    rw [h0, map_zero] at hfn; exact hē.ne_zero n hfn.symm
  · let M : ℕ := max i j
    change e i * e j = 0
    rw [← he_at (le_max_left i j), ← he_at (le_max_right i j)]
    exact (pref (M + 1)).2.1.ortho fun heq ↦ hij (Fin.mk.inj_iff.mp heq)

private lemma isSemiprimaryRing_of_baer_finsupp [Ring.IsLeftSelfInjective R]
    (hBaerNat : Module.Baer R (ℕ →₀ R)) : IsSemiprimaryRing R := by
  have hnil : IsNilpotent (Ring.jacobson R) := isNilpotent_jacobson_of_baer_finsupp hBaerNat
  have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) := by
    rw [Ring.isSemisimpleRing_iff_isVonNeumannRegular_and_not_exists_isOrthogonalIdempotentSeq]
    refine ⟨isVonNeumannRegular_quotient_jacobson, fun ⟨ē, hē⟩ ↦ ?_⟩
    let π := Ideal.Quotient.mk (Ring.jacobson R)
    have hker : ∀ x ∈ RingHom.ker π, IsNilpotent x := fun x hx ↦ by
      obtain ⟨m, hm⟩ := hnil; rw [Ideal.mk_ker] at hx
      exact ⟨m, by simpa [hm] using Ideal.pow_mem_pow hx m⟩
    obtain ⟨e, he⟩ :=
      lift_isOrthogonalIdempotentSeq_of_ker_isNilpotent π Ideal.Quotient.mk_surjective hker hē
    let A : ℕ → Ideal R := fun n ↦ Ring.leftAnnihilator {x : R | ∃ k ≥ n, x = e k}
    have hstrict : StrictMono A := strictMono_nat_of_lt_succ fun n ↦ by
      refine lt_of_le_of_ne
        (Ring.leftAnnihilator_anti fun _ ⟨k, hkn, hke⟩ ↦ ⟨k, Nat.le_of_succ_le hkn, hke⟩)
        fun heq ↦ ?_
      have hen_in : e n ∈ A (n + 1) := Ring.mem_leftAnnihilator.mpr fun _ ⟨k, hkn, hke⟩ ↦
        hke ▸ he.mul_eq_zero (by omega)
      have hen_out : e n ∉ A n := fun hin ↦
        he.ne_zero n ((he.isIdempotentElem n).eq ▸
          Ring.mem_leftAnnihilator.mp hin (e n) ⟨n, le_rfl, rfl⟩)
      exact hen_out (heq ▸ hen_in)
    exact not_strictMono_leftAnnihilator_of_baer_finsupp hBaerNat hstrict fun n ↦ by
      dsimp [A]; rw [Ring.leftAnnihilator_rightAnnihilator_leftAnnihilator]
  exact ⟨hss, hnil⟩

private lemma isSemiartinian_of_isSemiprimaryRing [IsSemiprimaryRing R]
    (M : Type*) [AddCommGroup M] [Module R M] : PaperLib.Module.IsSemiartinian R M := by
  refine PaperLib.Module.IsSemiartinian.of_hasFiniteLoewyLength
    (PaperLib.Module.hasFiniteLoewyLength_iff_exists_jacobson_pow_smul_top_eq_bot.mpr ?_)
  obtain ⟨m, hm⟩ := IsSemiprimaryRing.isNilpotent (R := R)
  exact ⟨m, by rw [hm, Submodule.zero_eq_bot, Submodule.bot_smul]⟩

private lemma nonempty_linearEquiv_iff_socle_of_isSemiprimaryRing [IsSemiprimaryRing R]
    {Q₁ Q₂ : Type u} [AddCommGroup Q₁] [Module R Q₁] [AddCommGroup Q₂] [Module R Q₂]
    [Module.Injective R Q₁] [Module.Injective R Q₂] :
    Nonempty (Q₁ ≃ₗ[R] Q₂) ↔ Nonempty (TauCeti.socle R Q₁ ≃ₗ[R] TauCeti.socle R Q₂) := by
  have : PaperLib.Module.IsSemiartinian R Q₁ := isSemiartinian_of_isSemiprimaryRing Q₁
  have : PaperLib.Module.IsSemiartinian R Q₂ := isSemiartinian_of_isSemiprimaryRing Q₂
  refine ⟨fun ⟨e⟩ ↦ ⟨TauCeti.socleEquiv e⟩, fun ⟨α⟩ ↦ ?_⟩
  have hs₁ : TauCeti.IsEssential (LinearMap.range (TauCeti.socle R Q₁).subtype) := by
    rw [Submodule.range_subtype]; exact PaperLib.Module.IsSemiartinian.isEssential_socle
  let g : TauCeti.socle R Q₁ →ₗ[R] Q₂ := (TauCeti.socle R Q₂).subtype ∘ₗ α.toLinearMap
  obtain ⟨h, hh⟩ := Module.Injective.out
    (TauCeti.socle R Q₁).subtype (TauCeti.socle R Q₁).injective_subtype g
  have h_inj : Function.Injective h := hs₁.injective_of_injective_comp
    ((LinearMap.ext hh : h ∘ₗ (TauCeti.socle R Q₁).subtype = g) ▸
      (TauCeti.socle R Q₂).injective_subtype.comp α.injective)
  obtain ⟨σ, hσ⟩ := Module.Injective.out h h_inj LinearMap.id
  have hrange : TauCeti.IsEssential (LinearMap.range h) :=
    (PaperLib.Module.IsSemiartinian.isEssential_socle (R := R) (M := Q₂)).mono fun y hy ↦
      ⟨(TauCeti.socle R Q₁).subtype (α.symm ⟨y, hy⟩), by simpa [g] using hh (α.symm ⟨y, hy⟩)⟩
  have hσ_inj : Function.Injective σ := hrange.injective_of_injective_comp
    (by rw [show σ ∘ₗ h = LinearMap.id from LinearMap.ext hσ]; exact Function.injective_id)
  exact ⟨LinearEquiv.ofBijective h ⟨h_inj, fun y ↦ ⟨σ y, hσ_inj (by simpa using hσ (σ y))⟩⟩⟩

private lemma nonempty_linearEquiv_span_singleton_iff_top_of_isSemiprimaryRing
    [IsSemiprimaryRing R] {e₁ e₂ : R}
    (h₁ : TauCeti.IsPrimitiveIdempotent e₁) (h₂ : TauCeti.IsPrimitiveIdempotent e₂) :
    Nonempty ((Ideal.span {e₁} : Ideal R) ≃ₗ[R] (Ideal.span {e₂} : Ideal R)) ↔
      Nonempty (((Ideal.span {e₁} : Ideal R) ⧸
          Ring.jacobson R • (⊤ : Submodule R (Ideal.span {e₁} : Ideal R))) ≃ₗ[R]
        ((Ideal.span {e₂} : Ideal R) ⧸
          Ring.jacobson R • (⊤ : Submodule R (Ideal.span {e₂} : Ideal R)))) := by
  let top (e : R) := (Ideal.span {e} : Ideal R) ⧸
    Ring.jacobson R • (⊤ : Submodule R (Ideal.span {e} : Ideal R))
  have := h₁.isIdempotentElem.projective_span_singleton
  have := h₂.isIdempotentElem.projective_span_singleton
  have : IsSimpleModule R (top e₁) :=
    (TauCeti.isPrimitiveIdempotent_iff_isSimpleModule_quotient_jacobson_smul_top
      h₁.isIdempotentElem).mp h₁
  have : IsSimpleModule R (top e₂) :=
    (TauCeti.isPrimitiveIdempotent_iff_isSimpleModule_quotient_jacobson_smul_top
      h₂.isIdempotentElem).mp h₂
  have : Nontrivial (top e₂) := IsSimpleModule.nontrivial R _
  refine ⟨fun ⟨φ⟩ ↦ ⟨h₁.isIndecomposableModule.quotientJacobsonEquivOfSurjective _
    ((Ring.jacobson R • (⊤ : Submodule R (Ideal.span {e₂} : Ideal R))).mkQ ∘ₗ φ.toLinearMap)
    ((Submodule.mkQ_surjective _).comp φ.surjective)⟩, fun ⟨ψ⟩ ↦ ?_⟩
  obtain ⟨φ, -⟩ := (h₁.isIndecomposableModule.isProjectiveCover_of_surjective _
    (ψ.toLinearMap ∘ₗ (Ring.jacobson R • (⊤ : Submodule R (Ideal.span {e₁} : Ideal R))).mkQ)
    (ψ.surjective.comp (Submodule.mkQ_surjective _))).exists_linearEquiv
    (h₂.isIndecomposableModule.isProjectiveCover_of_surjective _
      (Ring.jacobson R • (⊤ : Submodule R (Ideal.span {e₂} : Ideal R))).mkQ
      (Submodule.mkQ_surjective _))
  exact ⟨φ⟩

private lemma exists_primitiveIdempotent_embedding_into_injective
    [IsSemiprimaryRing R] [Ring.IsLeftSelfInjective R]
    {T K : Type u} [AddCommGroup T] [Module R T] [IsSimpleModule R T]
    [AddCommGroup K] [Module R K] [Module.Injective R K]
    (j : T →ₗ[R] K) (hj : Function.Injective j) :
    ∃ (e : R), TauCeti.IsPrimitiveIdempotent e ∧
      ∃ ψ : (Ideal.span {e} : Ideal R) →ₗ[R] K, Function.Injective ψ := by
  classical
  obtain ⟨n, e, he, hloc⟩ :=
    TauCeti.IsSemiperfectRing.exists_completeOrthogonalIdempotents_isLocalRing_corner (A := R)
  have hprim : ∀ i : Fin n, TauCeti.IsPrimitiveIdempotent (e i) := fun i ↦ by
    have := hloc i
    have : IsLocalRing (Module.End R (Ideal.span {e i} : Ideal R)) :=
      (he.idem i).isLocalRing_end_of_isLocalRing_corner
    have hnt : Nontrivial (Ideal.span {e i} : Ideal R) :=
      ⟨⟨e i, Ideal.mem_span_singleton_self _⟩, 0, fun h ↦
        one_ne_zero (α := (he.idem i).Corner) (Subtype.ext (by simpa using congrArg Subtype.val h))⟩
    exact TauCeti.isPrimitiveIdempotent_of_isIndecomposableModule (he.idem i)
      (TauCeti.isIndecomposableModule_iff_nontrivial_and_forall_isIdempotentElem.mpr
        ⟨hnt, fun _ hf ↦ IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing hf⟩)
  let I (i : Fin n) : Ideal R := Ideal.span {e i}
  have hproj : ∀ i, Module.Projective R (I i) := fun i ↦ (he.idem i).projective_span_singleton
  have hinj : ∀ i, Module.Injective R (I i) := fun i ↦ (he.idem i).moduleInjective_span_singleton
  have hsemi : ∀ i, PaperLib.Module.IsSemiartinian R (I i) :=
    fun _ ↦ isSemiartinian_of_isSemiprimaryRing _
  have hsoc_simple : ∀ i, IsSimpleModule R (TauCeti.socle R (I i)) := fun i ↦ by
    have : Nontrivial (I i) := (hprim i).isIndecomposableModule.nontrivial
    have hne : TauCeti.socle R (I i) ≠ ⊥ :=
      PaperLib.Module.IsSemiartinian.socle_ne_bot_of_nontrivial
    have hexS : ∃ S : Submodule R (I i), IsSimpleModule R S := by
      by_contra! hall; exact hne (TauCeti.socle_eq_bot_iff.mpr hall)
    obtain ⟨S, hS⟩ := hexS
    exact le_antisymm (TauCeti.socle_le fun S' hS' ↦ le_of_eq
      (@TauCeti.IsIndecomposableModule.eq_of_isSimpleModule R (I i) _ _ _ (hinj i)
        (hprim i).isIndecomposableModule S' S hS' hS)) (TauCeti.le_socle hS) ▸ hS
  let s : Setoid (Fin n) :=
    { r := fun i₁ i₂ ↦ Nonempty (I i₁ ≃ₗ[R] I i₂)
      iseqv := ⟨fun _ ↦ ⟨LinearEquiv.refl R _⟩, fun ⟨φ⟩ ↦ ⟨φ.symm⟩, fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩⟩ }
  have hex_top : ∀ i : Fin n, ∃ k : Fin n, Nonempty
      (TauCeti.socle R (I i) ≃ₗ[R] (I k ⧸ Ring.jacobson R • (⊤ : Submodule R (I k)))) := fun i ↦ by
    obtain ⟨k, f, hf⟩ := he.exists_surjective_of_isSimpleModule (TauCeti.socle R (I i))
    have : Nontrivial (TauCeti.socle R (I i)) := IsSimpleModule.nontrivial R _
    exact ⟨k, ⟨((hprim k).isIndecomposableModule.quotientJacobsonEquivOfSurjective _ f hf).symm⟩⟩
  choose idx hidx using hex_top
  let φ : Quotient s → Quotient s := Quotient.map' idx fun i₁ i₂ hii ↦ by
    obtain ⟨α⟩ := (nonempty_linearEquiv_iff_socle_of_isSemiprimaryRing (Q₁ := I i₁)
      (Q₂ := I i₂)).mp hii
    obtain ⟨β₁⟩ := hidx i₁; obtain ⟨β₂⟩ := hidx i₂
    exact (nonempty_linearEquiv_span_singleton_iff_top_of_isSemiprimaryRing
      (hprim (idx i₁)) (hprim (idx i₂))).mpr ⟨β₁.symm.trans (α.trans β₂)⟩
  have hφ_inj : Function.Injective φ := Quotient.ind₂ fun i₁ i₂ hij ↦ Quotient.sound <| by
    obtain ⟨γ⟩ := (nonempty_linearEquiv_span_singleton_iff_top_of_isSemiprimaryRing
      (hprim (idx i₁)) (hprim (idx i₂))).mp (Quotient.exact hij)
    obtain ⟨β₁⟩ := hidx i₁; obtain ⟨β₂⟩ := hidx i₂
    exact (nonempty_linearEquiv_iff_socle_of_isSemiprimaryRing (Q₁ := I i₁) (Q₂ := I i₂)).mpr
      ⟨β₁.trans (γ.trans β₂.symm)⟩
  have : Finite (Quotient s) := Finite.of_surjective Quotient.mk'' Quotient.mk''_surjective
  obtain ⟨k, f, hf⟩ := he.exists_surjective_of_isSimpleModule T
  have : Nontrivial T := IsSimpleModule.nontrivial R T
  let ψT := ((hprim k).isIndecomposableModule.quotientJacobsonEquivOfSurjective T f hf).symm
  obtain ⟨q, hq⟩ := (Finite.injective_iff_surjective.mp hφ_inj) (Quotient.mk'' k)
  obtain ⟨i, rfl⟩ := Quotient.mk''_surjective q
  obtain ⟨γ⟩ := (nonempty_linearEquiv_span_singleton_iff_top_of_isSemiprimaryRing
    (hprim (idx i)) (hprim k)).mp (Quotient.exact hq)
  obtain ⟨β⟩ := hidx i
  let α : T ≃ₗ[R] TauCeti.socle R (I i) := ψT.trans (γ.symm.trans β.symm)
  let g : TauCeti.socle R (I i) →ₗ[R] K := j ∘ₗ α.symm.toLinearMap
  obtain ⟨ψ, hψ⟩ := Module.Injective.out
    (TauCeti.socle R (I i)).subtype (TauCeti.socle R (I i)).injective_subtype g
  have hEss : TauCeti.IsEssential (LinearMap.range (TauCeti.socle R (I i)).subtype) := by
    rw [Submodule.range_subtype]; exact PaperLib.Module.IsSemiartinian.isEssential_socle
  refine ⟨e i, hprim i, ψ, hEss.injective_of_injective_comp ?_⟩
  rw [show ψ ∘ₗ (TauCeti.socle R (I i)).subtype = g from LinearMap.ext hψ]
  exact hj.comp α.symm.injective

private lemma moduleProjective_of_injective_of_isSemiprimaryRing [IsSemiprimaryRing R]
    (hProjInj : ∀ (P : Type u) [AddCommGroup P] [Module R P],
      Module.Projective R P → Module.Injective R P)
    (E : Type u) [AddCommGroup E] [Module R E] [Module.Injective R E] :
    Module.Projective R E := by
  have : Ring.IsLeftSelfInjective R :=
    Ring.IsLeftSelfInjective.of_forall_projective_injective fun P _ _ hP ↦ hProjInj P hP
  let ℱ : Set (Set (Submodule R E)) :=
    {𝒞 | (∀ Q ∈ 𝒞, Nontrivial Q ∧ Module.Projective R Q) ∧
      iSupIndep (Subtype.val : 𝒞 → Submodule R E)}
  have hchain : ∀ 𝒟 ⊆ ℱ, IsChain (· ⊆ ·) 𝒟 → ∃ ub ∈ ℱ, ∀ 𝒞 ∈ 𝒟, 𝒞 ⊆ ub := fun 𝒟 h𝒟 hc ↦ by
    refine ⟨⋃₀ 𝒟, ⟨fun Q ⟨𝒞, h𝒞D, hQ𝒞⟩ ↦ (h𝒟 h𝒞D).1 Q hQ𝒞, ?_⟩,
      fun 𝒞 h𝒞 ↦ Set.subset_sUnion_of_mem h𝒞⟩
    classical
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv hsum q₀ hq₀
    choose C hCD hqC using fun q : {q // q ∈ s} ↦ q.1.2
    have hexM : ∀ t : Finset {q // q ∈ s}, ∃ M ∈ 𝒟, ∀ q ∈ t, C q ⊆ M := fun t ↦
      Finset.induction ⟨C ⟨q₀, hq₀⟩, hCD ⟨q₀, hq₀⟩, by simp⟩
        (fun a _ _ ⟨M, hMD, hM⟩ ↦
          let ⟨M', hM'D, haM', hMM'⟩ := hc.directedOn _ (hCD a) _ hMD
          ⟨M', hM'D, fun q hq ↦ (Finset.mem_insert.mp hq).elim
            (fun hqa ↦ hqa ▸ haM') (fun hq' ↦ (hM q hq').trans hMM')⟩) t
    obtain ⟨M, hMD, hleM⟩ := hexM Finset.univ
    let emb : {q // q ∈ s} → M := fun q ↦ ⟨q.1.1, hleM q (Finset.mem_univ _) (hqC q)⟩
    have hemb : Function.Injective emb := fun _ _ h ↦
      Subtype.ext (Subtype.ext (congrArg (Subtype.val : M → Submodule R E) h))
    have hInd_s : iSupIndep (fun q : {q // q ∈ s} ↦ q.1.1) := ((h𝒟 hMD).2).comp hemb
    have hsum_u : ∑ q : {q // q ∈ s}, v q.1 = 0 := by
      rw [Finset.univ_eq_attach, Finset.sum_attach s v]; exact hsum
    exact (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hInd_s Finset.univ
      (fun q ↦ v q.1) (fun q _ ↦ hv q.1 q.2) hsum_u ⟨q₀, hq₀⟩ (Finset.mem_univ _)
  obtain ⟨𝒞, h𝒞⟩ := zorn_subset ℱ hchain
  have h𝒞F : 𝒞 ∈ ℱ := h𝒞.prop
  let S : Submodule R E := ⨆ Q : 𝒞, Q.1
  have hQ_proj : ∀ Q : 𝒞, Module.Projective R ↥Q.1 := fun Q ↦ (h𝒞F.1 Q.1 Q.2).2
  have hS_inj : Module.Injective R S := hProjInj S h𝒞F.2.moduleProjective_iSup
  obtain ⟨ρ, hρ⟩ := hS_inj.out S.subtype S.injective_subtype LinearMap.id
  let K : Submodule R E := LinearMap.ker ρ
  have hdisj : Disjoint S K := Submodule.disjoint_def.mpr fun x hxS hxK ↦
    congrArg Subtype.val ((hρ ⟨x, hxS⟩).symm.trans (LinearMap.mem_ker.mp hxK))
  have hsup : S ⊔ K = ⊤ := top_unique fun x _ ↦ by
    have hxK : x - S.subtype (ρ x) ∈ K := by
      rw [LinearMap.mem_ker, map_sub, hρ (ρ x), LinearMap.id_apply, sub_self]
    rw [show x = S.subtype (ρ x) + (x - S.subtype (ρ x)) by abel]
    exact Submodule.add_mem_sup (ρ x).2 hxK
  let πK : E →ₗ[R] K := (LinearMap.id - S.subtype ∘ₗ ρ).codRestrict K fun x ↦ by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
      LinearMap.comp_apply, hρ (ρ x), LinearMap.id_apply, sub_self]
  have hK_inj : Module.Injective R K :=
    ((Module.Baer.of_injective (inferInstance : Module.Injective R E)).of_leftInverse
      K.subtype πK fun k ↦ Subtype.ext <| by
        change k.1 - S.subtype (ρ k.1) = k.1
        rw [LinearMap.mem_ker.mp k.2, map_zero, sub_zero]).injective
  have hK_bot : K = ⊥ := by
    classical
    by_contra hK_ne
    have : Nontrivial K := K.nontrivial_iff_ne_bot.mpr hK_ne
    have : PaperLib.Module.IsSemiartinian R K := isSemiartinian_of_isSemiprimaryRing K
    have hexT : ∃ T₀ : Submodule R K, IsSimpleModule R T₀ := by
      by_contra! hall
      exact PaperLib.Module.IsSemiartinian.socle_ne_bot_of_nontrivial
        (TauCeti.socle_eq_bot_iff.mpr hall)
    obtain ⟨T₀, hT₀⟩ := hexT
    obtain ⟨e, he, ψ, hψ_inj⟩ :=
      exists_primitiveIdempotent_embedding_into_injective T₀.subtype T₀.injective_subtype
    let Q₀ : Submodule R E := LinearMap.range (K.subtype ∘ₗ ψ)
    let φ : (Ideal.span {e} : Ideal R) ≃ₗ[R] Q₀ :=
      LinearEquiv.ofInjective (K.subtype ∘ₗ ψ) (K.injective_subtype.comp hψ_inj)
    have hQ₀_le_K : Q₀ ≤ K := by rintro _ ⟨y, rfl⟩; exact (ψ y).2
    have hQ₀_nt : Nontrivial Q₀ :=
      have := he.isIndecomposableModule.nontrivial; φ.symm.surjective.nontrivial
    have hQ₀_proj : Module.Projective R Q₀ :=
      have := he.isIdempotentElem.projective_span_singleton; Module.Projective.of_equiv' φ
    have hQ₀_not_mem : Q₀ ∉ 𝒞 := fun hmem ↦
      (Q₀.nontrivial_iff_ne_bot.mp hQ₀_nt)
        (le_bot_iff.mp (hdisj (le_iSup (Subtype.val : 𝒞 → Submodule R E) ⟨Q₀, hmem⟩) hQ₀_le_K))
    have hins_ind : iSupIndep (Subtype.val : ↥(insert Q₀ 𝒞) → Submodule R E) := by
      have hsum : iSupIndep (Sum.elim (fun _ : Unit ↦ Q₀) (Subtype.val : 𝒞 → Submodule R E)) :=
        (iSupIndep_subsingleton (fun _ : Unit ↦ Q₀)).sum_elim h𝒞F.2
          (by rw [iSup_const]; exact hdisj.symm.mono_left hQ₀_le_K)
      let emb : ↥(insert Q₀ 𝒞) → Unit ⊕ ↥𝒞 := fun q ↦
        if h : q.1 = Q₀ then Sum.inl ()
        else Sum.inr ⟨q.1, (Set.mem_insert_iff.mp q.2).resolve_left h⟩
      have hemb_inj : Function.Injective emb := fun a b hab ↦ by
        by_cases ha : a.1 = Q₀ <;> by_cases hb : b.1 = Q₀ <;>
          simp only [emb, ha, hb, ↓reduceDIte, reduceCtorEq, Sum.inr.injEq, Subtype.mk.injEq] at hab
        · exact Subtype.ext (ha.trans hb.symm)
        · exact Subtype.ext hab
      have hcomp : Sum.elim (fun _ : Unit ↦ Q₀) (Subtype.val : 𝒞 → Submodule R E) ∘ emb =
          (Subtype.val : ↥(insert Q₀ 𝒞) → Submodule R E) := by
        ext q : 1; dsimp [emb]; split_ifs with h
        · exact h.symm
        · rfl
      exact hcomp ▸ hsum.comp hemb_inj
    have hins : insert Q₀ 𝒞 ∈ ℱ :=
      ⟨fun Q hQ ↦ (Set.mem_insert_iff.mp hQ).elim
        (fun hQe ↦ hQe ▸ ⟨hQ₀_nt, hQ₀_proj⟩) (h𝒞F.1 Q), hins_ind⟩
    exact hQ₀_not_mem (h𝒞.eq_of_subset hins (Set.subset_insert Q₀ 𝒞) ▸ Set.mem_insert Q₀ 𝒞)
  have hS_top : S = ⊤ := by rwa [hK_bot, sup_bot_eq] at hsup
  have : Module.Projective R S := h𝒞F.2.moduleProjective_iSup
  exact Module.Projective.of_equiv' ((LinearEquiv.ofEq _ ⊤ hS_top).trans Submodule.topEquiv)

/-- **Faith's theorem**: an associative ring `R : Type u` is quasi-Frobenius if and only if every
projective left `R`-module in `Type u` is injective. -/
theorem isQuasiFrobenius_iff_forall_projective_injective :
    Ring.IsQuasiFrobenius R ↔
      ∀ (P : Type u) [AddCommGroup P] [Module R P],
        Module.Projective R P → Module.Injective R P := by
  refine ⟨fun hQF P _ _ hP ↦ ?_, fun hProjInj ↦ ?_⟩
  · have : Ring.IsQuasiFrobenius R := hQF
    exact (Ring.IsQuasiFrobenius.moduleProjective_iff_moduleInjective_univ P).mp hP
  · obtain ⟨hSelf, hFinsupp, -⟩ :=
      Ring.isLeftSelfInjective_and_injective_finsupp_of_projective_injective
        fun P _ _ hP ↦ hProjInj P hP
    have : Ring.IsLeftSelfInjective R := hSelf
    have hBaerNat : Module.Baer R (ℕ →₀ R) :=
      (Module.Baer.of_injective (hFinsupp (ULift.{u} ℕ))).of_equiv
        (Finsupp.domLCongr Equiv.ulift)
    have : IsSemiprimaryRing R := isSemiprimaryRing_of_baer_finsupp hBaerNat
    exact Ring.isQuasiFrobenius_iff_projective_iff_injective_of_isSemiprimaryRing.mpr
      fun M _ _ ↦ ⟨fun hP ↦ hProjInj M hP, fun _ ↦
        moduleProjective_of_injective_of_isSemiprimaryRing hProjInj M⟩

/-- Categorical form of Faith's theorem on `ModuleCat.{u} R`: `R` is quasi-Frobenius if and only if
every projective object of `ModuleCat.{u} R` is injective. -/
theorem isQuasiFrobenius_iff_forall_projective_injective_moduleCat :
    Ring.IsQuasiFrobenius R ↔
      ∀ P : ModuleCat.{u} R, Projective P → Injective P := by
  rw [isQuasiFrobenius_iff_forall_projective_injective]
  refine ⟨fun H P hP ↦ ?_, fun H P _ _ hP ↦ ?_⟩
  · have : Projective P := hP
    exact (Module.injective_iff_injective_object R P).mp (H P P.projective_of_module_projective)
  · have : Module.Projective R P := hP
    exact (Module.injective_iff_injective_object R P).mpr
      (H (ModuleCat.of R P) (ModuleCat.of R P).projective_of_categoryTheory_projective)

end FaithTheorem

/-! ### 2. Subprojectivity of Exact Complexes Against Bounded-Above Complexes -/

section QuasiFrobeniusComplexCharacterization

variable {R : Type u} [Ring R]

/-- Over a quasi-Frobenius ring `R`, every exact chain complex is contravariantly `Hom`-exact
with respect to projective `R`-modules. -/
theorem isContravariantHomExact_isProjective_of_acyclic [Ring.IsQuasiFrobenius R]
    {M : ChainComplex (ModuleCat.{u} R) ℤ} (hM : M.Acyclic) :
    IsContravariantHomExact (isProjective (ModuleCat.{u} R)) M := by
  rw [isContravariantHomExact_iff_extensions]
  intro G hG n f hf
  have hInj : Injective G :=
    (isQuasiFrobenius_iff_forall_projective_injective_moduleCat (R := R)).mp inferInstance G hG
  have : IsIso (M.opcyclesToCycles n (n - 1)) :=
    M.isIso_opcyclesToCycles (by simp) (hM n) (hM (n - 1))
  let t : M.cycles (n - 1) ⟶ G :=
    inv (M.opcyclesToCycles n (n - 1)) ≫ M.descOpcycles f (n + 1) (by simp) hf
  let g : M.X (n - 1) ⟶ G :=
    @Injective.factorThru _ _ G _ _ hInj t (M.iCycles (n - 1)) inferInstance
  have hg : M.iCycles (n - 1) ≫ g = t :=
    @Injective.comp_factorThru _ _ G _ _ hInj t (M.iCycles (n - 1)) inferInstance
  refine ⟨g, ?_⟩
  rw [← M.toCycles_i n (n - 1), Category.assoc, hg]
  dsimp [t]
  rw [← M.pOpcycles_opcyclesToCycles n (n - 1), Category.assoc, IsIso.hom_inv_id_assoc,
    M.p_descOpcycles]

private def threeTermObj {A B : ModuleCat.{u} R} (ι : A ⟶ B) : ℤ → ModuleCat.{u} R
  | Int.ofNat 0 => A
  | Int.ofNat (_ + 1) => ModuleCat.of R PUnit
  | Int.negSucc 0 => B
  | Int.negSucc 1 => ModuleCat.of R (B ⧸ LinearMap.range ι.hom)
  | Int.negSucc (_ + 2) => ModuleCat.of R PUnit

private def threeTermDiff {A B : ModuleCat.{u} R} (ι : A ⟶ B) :
    ∀ n : ℤ, threeTermObj ι (n + 1) ⟶ threeTermObj ι n
  | Int.ofNat _ => 0
  | Int.negSucc 0 => ι
  | Int.negSucc 1 => ModuleCat.ofHom (LinearMap.range ι.hom).mkQ
  | Int.negSucc (_ + 2) => 0

private lemma threeTermDiff_sq {A B : ModuleCat.{u} R} (ι : A ⟶ B) (n : ℤ) :
    threeTermDiff ι (n + 1) ≫ threeTermDiff ι n = 0 := by
  rcases n with (_ | m) | (_ | _ | m)
  · exact zero_comp
  · exact zero_comp
  · exact zero_comp
  · ext x; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
  · exact comp_zero

/-- Exact 3-term chain complex `⋯ → 0 → A (deg 0) →[ι] B (deg -1) →[mkQ] B ⧸ range ι (deg -2) → 0`
associated to an injective morphism `ι : A ⟶ B` in `ModuleCat.{u} R`. -/
private def threeTermExactComplex {A B : ModuleCat.{u} R} (ι : A ⟶ B) :
    ChainComplex (ModuleCat.{u} R) ℤ :=
  ChainComplex.of (threeTermObj ι) (threeTermDiff ι) (threeTermDiff_sq ι)

private lemma threeTermExactComplex_d_zero_negOne {A B : ModuleCat.{u} R} (ι : A ⟶ B) :
    (threeTermExactComplex ι).d 0 (-1) = ι := by
  change ChainComplex.of.d (threeTermObj ι) (threeTermDiff ι) (-1 + 1) (-1) = threeTermDiff ι (-1)
  exact ChainComplex.of_d (threeTermObj ι) (threeTermDiff ι) (-1)

private lemma threeTermExactComplex_d_one_zero {A B : ModuleCat.{u} R} (ι : A ⟶ B) :
    (threeTermExactComplex ι).d 1 0 = 0 := by
  change ChainComplex.of.d (threeTermObj ι) (threeTermDiff ι) (0 + 1) 0 = threeTermDiff ι 0
  exact ChainComplex.of_d (threeTermObj ι) (threeTermDiff ι) 0

private lemma threeTermExactComplex_acyclic {A B : ModuleCat.{u} R} (ι : A ⟶ B)
    (hι : Function.Injective ι.hom) : (threeTermExactComplex ι).Acyclic := by
  intro n; obtain ⟨m, rfl⟩ : ∃ m : ℤ, m + 1 = n := ⟨n - 1, sub_add_cancel n 1⟩
  rw [(threeTermExactComplex ι).exactAt_iff' (m + 1 + 1) (m + 1) m (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff_ker_sub_range]
  dsimp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor'_obj_f,
    HomologicalComplex.shortComplexFunctor'_obj_g]
  change LinearMap.ker ((threeTermExactComplex ι).d (m + 1) m).hom ≤
    LinearMap.range ((threeTermExactComplex ι).d (m + 1 + 1) (m + 1)).hom
  dsimp only [threeTermExactComplex, ChainComplex.of]; rw [ChainComplex.of_d, ChainComplex.of_d]
  rcases m with (_ | k) | (_ | _ | k)
  · intro x _; exact ⟨0, PUnit.ext _ _⟩
  · intro x _; exact ⟨0, PUnit.ext _ _⟩
  · intro x hx; exact ⟨0, ((injective_iff_map_eq_zero _).mp hι x hx).symm⟩
  · intro x hx; exact (Submodule.Quotient.mk_eq_zero (LinearMap.range ι.hom)).mp hx
  · rcases k with _ | k'
    · intro x _; exact Submodule.Quotient.mk_surjective (LinearMap.range ι.hom) x
    · intro x _; exact ⟨0, PUnit.ext _ _⟩

private noncomputable def threeTermExactComplexCyclesNegOneIso {A B : ModuleCat.{u} R}
    (ι : A ⟶ B) (hι : Function.Injective ι.hom) :
    A ≅ (threeTermExactComplex ι).cycles (-1) := by
  let X := threeTermExactComplex ι
  have hepi : Epi (X.toCycles 0 (-1)) :=
    HomologicalComplex.epi_toCycles_of_exactAt (threeTermExactComplex_acyclic ι hι (-1)) (by simp)
  have hmono_d : Mono (X.d 0 (-1)) :=
    threeTermExactComplex_d_zero_negOne ι ▸ (ModuleCat.mono_iff_injective _).mpr hι
  have hmono : Mono (X.toCycles 0 (-1)) := by
    have : Mono (X.toCycles 0 (-1) ≫ X.iCycles (-1)) := by rw [X.toCycles_i 0 (-1)]; exact hmono_d
    exact mono_of_mono (X.toCycles 0 (-1)) (X.iCycles (-1))
  exact @asIso _ _ _ _ (X.toCycles 0 (-1)) (isIso_of_mono_of_epi (X.toCycles 0 (-1)))

/-- Three-way characterization of quasi-Frobenius rings via subprojectivity of exact chain
complexes against bounded-above complexes and shifted sphere complexes:
1. For every exact complex `M` and bounded-above complex `N`, if
   `subprojDomObj (M.cycles (n - 1)) (N.X n)` holds for all `n : ℤ`, then `subprojDomObj M N`.
2. For every exact complex `M`, module `N`, and `n : ℤ`, if
   `subprojDomObj (M.cycles (n - 1)) N`, then
   `subprojDomObj M ((chainShift n).obj (sphereComplex N))`.
3. `Ring.IsQuasiFrobenius R`. -/
theorem subprojective_of_cycles_tfae :
    List.TFAE
      [∀ (M N : ChainComplex (ModuleCat.{u} R) ℤ), M.Acyclic → IsBoundedAbove N →
          (∀ n : ℤ, subprojDomObj (M.cycles (n - 1)) (N.X n)) → subprojDomObj M N,
       ∀ (M : ChainComplex (ModuleCat.{u} R) ℤ), M.Acyclic → ∀ (N : ModuleCat.{u} R) (n : ℤ),
          subprojDomObj (M.cycles (n - 1)) N →
          subprojDomObj M ((chainShift n).obj (sphereComplex N)),
       Ring.IsQuasiFrobenius R] := by
  tfae_have 1 → 2 := fun H M hM N n hsub ↦ by
    refine H M ((chainShift n).obj (sphereComplex N)) hM
      ((isBoundedAbove_chainShift_iff (sphereComplex N) n).mpr (isBounded_sphereComplex N).1)
      fun k ↦ ?_
    rw [subprojDomObj_iff]
    by_cases hk : k = n
    · subst hk
      let e : ((chainShift k).obj (sphereComplex N)).X k ≅ N :=
        (sphereComplex N).XIsoOfEq (sub_self k) ≪≫ sphereComplexXIsoZero N
      exact IsSubprojective.of_iso_right e.symm (subprojDomObj_iff.mp hsub)
    · have : Projective (((chainShift n).obj (sphereComplex N)).X k) :=
        (isZero_sphereComplex_X N (k - n) (sub_ne_zero.mpr hk)).projective
      exact Projective.isSubprojective_right _
  tfae_have 2 → 3 := fun H ↦ by
    rw [isQuasiFrobenius_iff_forall_projective_injective_moduleCat]
    intro P hP
    let E : ModuleCat.{u} R := Injective.under P
    let ι : P ⟶ E := Injective.ι P
    have hι : Function.Injective ι.hom := (ModuleCat.mono_iff_injective ι).mp (Injective.ι_mono P)
    let X := threeTermExactComplex ι
    have hXAcyc : X.Acyclic := threeTermExactComplex_acyclic ι hι
    have hPZ : Projective (X.cycles (0 - 1)) :=
      Projective.of_iso (threeTermExactComplexCyclesNegOneIso ι hι) hP
    have hext : ∀ (M : ModuleCat.{u} R) (f : P ⟶ M), ∃ g : E ⟶ M, ι ≫ g = f := fun M f ↦ by
      have hsub0 : subprojDomObj (X.cycles (0 - 1)) M :=
        subprojDomObj_iff.mpr (@Projective.isSubprojective _ _ _ hPZ M)
      have hXS : IsSubprojective X (sphereComplex M) :=
        IsSubprojective.of_iso_right ((chainShiftZeroIso (R := R)).app (sphereComplex M))
          (subprojDomObj_iff.mp (H X hXAcyc M 0 hsub0))
      let f0 : X.X 0 ⟶ M := f
      let φf : ∀ k : ℤ, X.X k ⟶ (sphereComplex M).X k
        | Int.ofNat 0 => f0 ≫ (sphereComplexXIsoZero M).inv
        | Int.ofNat (_ + 1) => 0
        | Int.negSucc _ => 0
      let φ : X ⟶ sphereComplex M := ChainComplex.ofHom φf fun k ↦ by
        rw [sphereComplex_d, comp_zero]
        rcases k with (_ | m) | m
        · change 0 = X.d 1 0 ≫ φf 0; rw [threeTermExactComplex_d_one_zero ι, zero_comp]
        · exact (comp_zero).symm
        · exact (comp_zero).symm
      obtain ⟨h⟩ := hXS.nonempty_homotopy_zero φ
      have hc := h.comm 0
      rw [dNext_eq h.hom (show (ComplexShape.down ℤ).Rel 0 (-1) by simp),
        prevD_eq h.hom (show (ComplexShape.down ℤ).Rel 1 0 by simp),
        sphereComplex_d, comp_zero, add_zero, HomologicalComplex.zero_f, add_zero] at hc
      let g : X.X (-1) ⟶ M := h.hom (-1) 0 ≫ (sphereComplexXIsoZero M).hom
      have hφ0 : φ.f 0 = f0 ≫ (sphereComplexXIsoZero M).inv := rfl
      have hcomp : X.d 0 (-1) ≫ g = f0 := by
        dsimp [g]
        rw [← Category.assoc, ← hc, hφ0, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact ⟨g, by rwa [threeTermExactComplex_d_zero_negOne ι] at hcomp⟩
    obtain ⟨r, hr⟩ := hext P (𝟙 P)
    exact (Retract.mk ι r hr).injective
  tfae_have 3 → 1 := fun hQF M N hM hN hsub ↦ by
    have : Ring.IsQuasiFrobenius R := hQF
    rw [subprojDomObj_iff, isSubprojective_iff_forall_factorsThroughProjective]
    intro f
    have hfac : ∀ (n : ℤ) (φ : M.cycles (n - 1) ⟶ N.X n),
        FactorsThroughClass (isProjective (ModuleCat.{u} R)) φ := fun n φ ↦
      factorsThroughClass_isProjective_iff.mpr
        ((isSubprojective_iff_forall_factorsThroughProjective.mp
          (subprojDomObj_iff.mp (hsub n))) φ)
    obtain ⟨h, hh⟩ := exists_homotopy_factorsThroughClass_of_isBoundedAbove
      (isProjective (ModuleCat.{u} R)) hM (isContravariantHomExact_isProjective_of_acyclic hM)
      hN hfac f
    exact factorsThroughProjective_chainComplex_iff.mpr
      ⟨h, fun n ↦ factorsThroughClass_isProjective_iff.mp (hh n)⟩
  tfae_finish

/-- Equivalence between `Ring.IsQuasiFrobenius R` and cyclewise subprojectivity of exact complexes
against bounded-above complexes. -/
theorem isQuasiFrobenius_iff_forall_acyclic_isBoundedAbove_subprojDomObj :
    Ring.IsQuasiFrobenius R ↔
      ∀ (M N : ChainComplex (ModuleCat.{u} R) ℤ), M.Acyclic → IsBoundedAbove N →
        (∀ n : ℤ, subprojDomObj (M.cycles (n - 1)) (N.X n)) → subprojDomObj M N :=
  (subprojective_of_cycles_tfae (R := R)).out 3 1

/-- Equivalence between `Ring.IsQuasiFrobenius R` and cyclewise subprojectivity of exact complexes
against shifted sphere complexes. -/
theorem isQuasiFrobenius_iff_forall_acyclic_sphereComplex_subprojDomObj :
    Ring.IsQuasiFrobenius R ↔
      ∀ (M : ChainComplex (ModuleCat.{u} R) ℤ), M.Acyclic → ∀ (N : ModuleCat.{u} R) (n : ℤ),
        subprojDomObj (M.cycles (n - 1)) N →
        subprojDomObj M ((chainShift n).obj (sphereComplex N)) :=
  (subprojective_of_cycles_tfae (R := R)).out 3 2

end QuasiFrobeniusComplexCharacterization

/-! ### 3. Subprojectivity Domains of Shifted Disks and Infinite Coproducts of Shifted Disks -/

section ShiftedDisks

variable {R : Type u} [Ring R]

/-- For any `n : ℤ`, chain complex `N`, and left `R`-module `M`, `N` lies in the subprojectivity
domain of `(chainShift n).obj (diskComplex M)` if and only if `N.X (n + 1)` lies in the
subprojectivity domain of `M`. -/
theorem mem_subprojDomObj_chainShift_diskComplex_iff (n : ℤ)
    (N : ChainComplex (ModuleCat.{u} R) ℤ) (M : ModuleCat.{u} R) :
    subprojDomObj ((chainShift n).obj (diskComplex M)) N ↔ subprojDomObj M (N.X (n + 1)) := by
  rw [subprojDomObj_iff, subprojDomObj_iff]
  exact isSubprojective_chainShift_diskComplex_left_iff M N n

/-- Unshifted specialization: `N` lies in `subprojDomObj (diskComplex M)` if and only if `N.X 1`
lies in `subprojDomObj M`. -/
theorem mem_subprojDomObj_diskComplex_iff
    (N : ChainComplex (ModuleCat.{u} R) ℤ) (M : ModuleCat.{u} R) :
    subprojDomObj (diskComplex M) N ↔ subprojDomObj M (N.X 1) := by
  let hiso : (chainShift 0).obj (diskComplex M) ≅ diskComplex M :=
    (chainShiftZeroIso (R := R)).app (diskComplex M)
  refine ⟨fun h ↦ (mem_subprojDomObj_chainShift_diskComplex_iff 0 N M).mp
      (subprojDomObj_iff.mpr (IsSubprojective.of_iso_left hiso.symm (subprojDomObj_iff.mp h))),
    fun h ↦ subprojDomObj_iff.mpr (IsSubprojective.of_iso_left hiso
      (subprojDomObj_iff.mp ((mem_subprojDomObj_chainShift_diskComplex_iff 0 N M).mpr h)))⟩

/-- Equality of the subprojectivity domain of `∐ fun n : ℤ ↦ (chainShift n).obj (diskComplex (M n))`
with the subprojectivity domain of the indexed family `{(chainShift n).obj (diskComplex (M n))}`. -/
theorem subprojDomObj_sigma_chainShift_diskComplex_eq (M : ℤ → ModuleCat.{u} R) :
    subprojDomObj (∐ fun n : ℤ ↦ (chainShift n).obj (diskComplex (M n))) =
      subprojDom (fun X ↦ ∃ n : ℤ, X = (chainShift n).obj (diskComplex (M n))) := by
  ext N
  simp only [subprojDomObj_iff, isSubprojective_sigma_iff, subprojDom_iff]
  exact ⟨fun H _ ⟨n, hX⟩ ↦ hX ▸ H n, fun H n ↦ H ⟨n, rfl⟩⟩

/-- For any chain complex `N` and `ℤ`-indexed family of modules `M`, `N` lies in the subprojectivity
domain of `∐ fun n : ℤ ↦ (chainShift n).obj (diskComplex (M n))` if and only if `N.X (n + 1)` lies
in `subprojDomObj (M n)` for every `n : ℤ`. -/
theorem mem_subprojDomObj_sigma_chainShift_diskComplex_iff
    (N : ChainComplex (ModuleCat.{u} R) ℤ) (M : ℤ → ModuleCat.{u} R) :
    subprojDomObj (∐ fun n : ℤ ↦ (chainShift n).obj (diskComplex (M n))) N ↔
      ∀ n : ℤ, subprojDomObj (M n) (N.X (n + 1)) := by
  rw [subprojDomObj_iff, isSubprojective_sigma_iff]
  exact forall_congr' fun n ↦
    subprojDomObj_iff.symm.trans (mem_subprojDomObj_chainShift_diskComplex_iff n N (M n))

end ShiftedDisks

/-! ### 4. Cyclewise Subprojectivity for Bounded-Below Complexes Against Exact Complexes -/

section BoundedBelowSubprojectivity

variable {R : Type u} [Ring R]

/-- If `N` is an exact chain complex, `M` is bounded below, and `N.cycles n` lies in
`subprojDomObj (M.X n)` for every `n : ℤ`, then `N` lies in `subprojDomObj M`. -/
theorem mem_subprojDomObj_of_acyclic_of_isBoundedBelow
    {M N : ChainComplex (ModuleCat.{u} R) ℤ} (hN : N.Acyclic) (hM : IsBoundedBelow M)
    (hZ : ∀ n : ℤ, subprojDomObj (M.X n) (N.cycles n)) :
    subprojDomObj M N := by
  rw [subprojDomObj_iff, isSubprojective_iff_forall_factorsThroughProjective]
  intro f
  have hfac : ∀ (n : ℤ) (φ : M.X n ⟶ N.cycles n),
      FactorsThroughClass (isProjective (ModuleCat.{u} R)) φ := fun n φ ↦
    factorsThroughClass_isProjective_iff.mpr
      ((isSubprojective_iff_forall_factorsThroughProjective.mp
        (subprojDomObj_iff.mp (hZ n))) φ)
  obtain ⟨h, hh⟩ := exists_homotopy_factorsThroughClass_of_isBoundedBelow
    (isProjective (ModuleCat.{u} R)) hM hN (isCovariantHomExact_isProjective_of_acyclic hN) hfac f
  exact factorsThroughProjective_chainComplex_iff.mpr
    ⟨h, fun n ↦ factorsThroughClass_isProjective_iff.mp (hh n)⟩

/-- The subprojectivity domain of any bounded-below chain complex of finitely presented `R`-modules
contains all flat chain complexes (`flatComplexes R`). -/
theorem flatComplexes_le_subprojDomObj_of_boundedBelow_fp
    {M : ChainComplex (ModuleCat.{u} R) ℤ} (hM : boundedBelowTermwiseClass (fpModules R) M) :
    flatComplexes R ≤ subprojDomObj M := by
  intro N hN
  rw [boundedBelowTermwiseClass_iff] at hM
  rw [flatComplexes_iff] at hN
  refine mem_subprojDomObj_of_acyclic_of_isBoundedBelow hN.1 hM.1 fun n ↦ ?_
  have hsub : subprojDom (fpModules R) (N.cycles n) := by
    rw [subprojDom_fpModules R, flatModules_iff]; exact hN.2 n
  exact subprojDomObj_iff.mpr (subprojDom_iff.mp hsub (hM.2 n))

/-- The subprojectivity domain of any bounded-below chain complex of projective `R`-modules contains
all exact chain complexes. -/
theorem acyclic_le_subprojDomObj_of_boundedBelow_projective
    {M : ChainComplex (ModuleCat.{u} R) ℤ}
    (hM : boundedBelowTermwiseClass (isProjective (ModuleCat.{u} R)) M) :
    (fun N : ChainComplex (ModuleCat.{u} R) ℤ ↦ N.Acyclic) ≤ subprojDomObj M := by
  intro N hN
  rw [boundedBelowTermwiseClass_iff] at hM
  refine mem_subprojDomObj_of_acyclic_of_isBoundedBelow hN hM.1 fun n ↦ ?_
  rw [subprojDomObj_iff]
  have : Projective (M.X n) := hM.2 n
  exact Projective.isSubprojective (N.cycles n)

end BoundedBelowSubprojectivity

/-! ### 5. Counterexample Without Boundedness Below Over Non-Semisimple Quasi-Frobenius Rings -/

section UnboundedCounterexample

variable {R : Type u} [Ring R]

variable (R) in
private structure CoresStep where
  (Z E : ModuleCat.{u} R) (ι : Z ⟶ E) (injE : Injective E) (mono_ι : Function.Injective ι.hom)

private noncomputable def coresSeq (W : ModuleCat.{u} R) : ℕ → CoresStep R
  | 0 => ⟨W, Injective.under W, Injective.ι W, inferInstance,
      (ModuleCat.mono_iff_injective (Injective.ι W)).mp (Injective.ι_mono W)⟩
  | k + 1 =>
    let Z' := ModuleCat.of R ((coresSeq W k).E ⧸ LinearMap.range (coresSeq W k).ι.hom)
    ⟨Z', Injective.under Z', Injective.ι Z', inferInstance,
      (ModuleCat.mono_iff_injective (Injective.ι Z')).mp (Injective.ι_mono Z')⟩

private noncomputable def coresQuo (W : ModuleCat.{u} R) (k : ℕ) :
    (coresSeq W k).E ⟶ (coresSeq W (k + 1)).Z :=
  ModuleCat.ofHom (LinearMap.range (coresSeq W k).ι.hom).mkQ

private noncomputable def coresDiff (W : ModuleCat.{u} R) (k : ℕ) :
    (coresSeq W k).E ⟶ (coresSeq W (k + 1)).E :=
  coresQuo W k ≫ (coresSeq W (k + 1)).ι

private lemma cores_ι_comp_quo (W : ModuleCat.{u} R) (k : ℕ) :
    (coresSeq W k).ι ≫ coresQuo W k = 0 := by
  ext x; exact (Submodule.Quotient.mk_eq_zero (LinearMap.range (coresSeq W k).ι.hom)).mpr ⟨x, rfl⟩

private lemma cores_ι_comp_diff (W : ModuleCat.{u} R) (k : ℕ) :
    (coresSeq W k).ι ≫ coresDiff W k = 0 := by
  rw [coresDiff, ← Category.assoc, cores_ι_comp_quo, zero_comp]

private lemma coresDiff_comp_coresDiff (W : ModuleCat.{u} R) (k : ℕ) :
    coresDiff W k ≫ coresDiff W (k + 1) = 0 := by
  rw [coresDiff, Category.assoc, cores_ι_comp_diff, comp_zero]

private lemma cores_ker_diff (W : ModuleCat.{u} R) (k : ℕ) :
    LinearMap.ker (coresDiff W k).hom = LinearMap.range (coresSeq W k).ι.hom := by
  ext x; refine ⟨fun h ↦ (Submodule.Quotient.mk_eq_zero _).mp
    ((coresSeq W (k + 1)).mono_ι (h.trans (map_zero _).symm)), fun h ↦ ?_⟩
  have hq : (coresQuo W k).hom x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr h
  change (coresSeq W (k + 1)).ι.hom ((coresQuo W k).hom x) = 0; rw [hq, map_zero]

private lemma cores_range_diff (W : ModuleCat.{u} R) (k : ℕ) :
    LinearMap.range (coresDiff W k).hom = LinearMap.range (coresSeq W (k + 1)).ι.hom := by
  ext y; refine ⟨fun ⟨x, hx⟩ ↦ ⟨(coresQuo W k).hom x, hx⟩, fun ⟨z, hz⟩ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range (coresSeq W k).ι.hom) z
  exact ⟨x, hz⟩

variable (R) in
private structure ResStep where
  (Z P : ModuleCat.{u} R) (π : P ⟶ Z) (projP : Projective P) (epi_π : Function.Surjective π.hom)

private noncomputable def resSeq (W : ModuleCat.{u} R) : ℕ → ResStep R
  | 0 => ⟨W, Projective.over W, Projective.π W, inferInstance,
      (ModuleCat.epi_iff_surjective (Projective.π W)).mp inferInstance⟩
  | k + 1 =>
    let Z' := ModuleCat.of R (LinearMap.ker (resSeq W k).π.hom)
    ⟨Z', Projective.over Z', Projective.π Z', inferInstance,
      (ModuleCat.epi_iff_surjective (Projective.π Z')).mp inferInstance⟩

private noncomputable def resSub (W : ModuleCat.{u} R) (k : ℕ) :
    (resSeq W (k + 1)).Z ⟶ (resSeq W k).P :=
  ModuleCat.ofHom (LinearMap.ker (resSeq W k).π.hom).subtype

private noncomputable def resDiff (W : ModuleCat.{u} R) (k : ℕ) :
    (resSeq W (k + 1)).P ⟶ (resSeq W k).P := (resSeq W (k + 1)).π ≫ resSub W k

private lemma resSub_comp_π (W : ModuleCat.{u} R) (k : ℕ) :
    resSub W k ≫ (resSeq W k).π = 0 := by ext x; exact x.2

private lemma resDiff_comp_π (W : ModuleCat.{u} R) (k : ℕ) :
    resDiff W k ≫ (resSeq W k).π = 0 := by rw [resDiff, Category.assoc, resSub_comp_π, comp_zero]

private lemma resDiff_comp_resDiff (W : ModuleCat.{u} R) (k : ℕ) :
    resDiff W (k + 1) ≫ resDiff W k = 0 := by
  rw [resDiff, resDiff, Category.assoc, ← Category.assoc (resSub W (k + 1)), resSub_comp_π,
    zero_comp, comp_zero]

private noncomputable def resZeroπ (W : ModuleCat.{u} R) : (resSeq W 0).P ⟶ W := (resSeq W 0).π
private noncomputable def coresZeroι (W : ModuleCat.{u} R) : W ⟶ (coresSeq W 0).E :=
  (coresSeq W 0).ι

private noncomputable def augCoresObj (N : ModuleCat.{u} R) : ℤ → ModuleCat.{u} R
  | Int.ofNat 0 => (coresSeq N 0).E | Int.ofNat 1 => N
  | Int.ofNat (_ + 2) => ModuleCat.of R PUnit | Int.negSucc k => (coresSeq N (k + 1)).E

private noncomputable def augCoresDiff (N : ModuleCat.{u} R) :
    ∀ n : ℤ, augCoresObj N (n + 1) ⟶ augCoresObj N n
  | Int.ofNat 0 => coresZeroι N | Int.ofNat (_ + 1) => 0
  | Int.negSucc 0 => coresDiff N 0 | Int.negSucc (k + 1) => coresDiff N (k + 1)

private lemma augCoresDiff_sq (N : ModuleCat.{u} R) (n : ℤ) :
    augCoresDiff N (n + 1) ≫ augCoresDiff N n = 0 := by
  rcases n with (_ | _) | (_ | k)
  · exact zero_comp
  · exact zero_comp
  · exact cores_ι_comp_diff N 0
  · rcases k with _ | k'
    · exact coresDiff_comp_coresDiff N 0
    · exact coresDiff_comp_coresDiff N (k' + 1)

private noncomputable def augmentedCoresolution (N : ModuleCat.{u} R) :
    ChainComplex (ModuleCat.{u} R) ℤ :=
  ChainComplex.of (augCoresObj N) (augCoresDiff N) (augCoresDiff_sq N)

private lemma augmentedCoresolution_acyclic (N : ModuleCat.{u} R) :
    (augmentedCoresolution N).Acyclic := by
  intro n; obtain ⟨m, rfl⟩ : ∃ m : ℤ, m + 1 = n := ⟨n - 1, sub_add_cancel n 1⟩
  rw [(augmentedCoresolution N).exactAt_iff' (m + 1 + 1) (m + 1) m (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff_ker_sub_range]
  dsimp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor'_obj_f,
    HomologicalComplex.shortComplexFunctor'_obj_g]
  change LinearMap.ker ((augmentedCoresolution N).d (m + 1) m).hom ≤
    LinearMap.range ((augmentedCoresolution N).d (m + 1 + 1) (m + 1)).hom
  dsimp only [augmentedCoresolution, ChainComplex.of]; rw [ChainComplex.of_d, ChainComplex.of_d]
  rcases m with (_ | _) | (_ | k)
  · intro x hx
    exact ⟨0, ((injective_iff_map_eq_zero _).mp (coresSeq N 0).mono_ι x hx).symm⟩
  · intro x _; exact ⟨0, PUnit.ext _ _⟩
  · intro x hx; change x ∈ LinearMap.ker (coresDiff N 0).hom at hx; rwa [cores_ker_diff N 0] at hx
  · intro x hx; change x ∈ LinearMap.ker (coresDiff N (k + 1)).hom at hx
    rw [cores_ker_diff N (k + 1), ← cores_range_diff N k] at hx
    rcases k with _ | k' <;> exact hx

private noncomputable def compResObj (M : ModuleCat.{u} R) : ℤ → ModuleCat.{u} R
  | Int.ofNat 0 => (coresSeq M 0).E | Int.ofNat (k + 1) => (resSeq M k).P
  | Int.negSucc k => (coresSeq M (k + 1)).E

private noncomputable def compResDiff (M : ModuleCat.{u} R) :
    ∀ n : ℤ, compResObj M (n + 1) ⟶ compResObj M n
  | Int.ofNat 0 => resZeroπ M ≫ coresZeroι M | Int.ofNat (k + 1) => resDiff M k
  | Int.negSucc 0 => coresDiff M 0 | Int.negSucc (k + 1) => coresDiff M (k + 1)

private lemma compResDiff_sq (M : ModuleCat.{u} R) (n : ℤ) :
    compResDiff M (n + 1) ≫ compResDiff M n = 0 := by
  rcases n with (_ | k) | (_ | k)
  · change resDiff M 0 ≫ (resZeroπ M ≫ coresZeroι M) = 0
    have h0 : resDiff M 0 ≫ resZeroπ M = 0 := resDiff_comp_π M 0
    rw [← Category.assoc, h0, zero_comp]
  · exact resDiff_comp_resDiff M k
  · change (resZeroπ M ≫ coresZeroι M) ≫ coresDiff M 0 = 0
    have h0 : coresZeroι M ≫ coresDiff M 0 = 0 := cores_ι_comp_diff M 0
    rw [Category.assoc, h0, comp_zero]
  · rcases k with _ | k'
    · exact coresDiff_comp_coresDiff M 0
    · exact coresDiff_comp_coresDiff M (k' + 1)

private noncomputable def completeResolution (M : ModuleCat.{u} R) :
    ChainComplex (ModuleCat.{u} R) ℤ :=
  ChainComplex.of (compResObj M) (compResDiff M) (compResDiff_sq M)

private structure CoresMapStep (M N : ModuleCat.{u} R) (k : ℕ) where
  (z : (coresSeq M k).Z ⟶ (coresSeq N k).Z) (g : (coresSeq M k).E ⟶ (coresSeq N k).E)
  (comm : (coresSeq M k).ι ≫ g = z ≫ (coresSeq N k).ι)

private noncomputable def coresMapSeq {M N : ModuleCat.{u} R} (f : M ⟶ N) :
    ∀ k : ℕ, CoresMapStep M N k
  | 0 =>
    let mono₀ : Mono (coresSeq M 0).ι := (ModuleCat.mono_iff_injective _).mpr (coresSeq M 0).mono_ι
    let inj₀ : Injective (coresSeq N 0).E := (coresSeq N 0).injE
    ⟨f, @Injective.factorThru _ _ _ _ _ inj₀ (f ≫ (coresSeq N 0).ι) (coresSeq M 0).ι mono₀,
      @Injective.comp_factorThru _ _ _ _ _ inj₀ (f ≫ (coresSeq N 0).ι) (coresSeq M 0).ι mono₀⟩
  | k + 1 =>
    let prev := coresMapSeq f k
    have hmap : (LinearMap.range (coresSeq M k).ι.hom).map prev.g.hom ≤
        LinearMap.range (coresSeq N k).ι.hom := by
      rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨prev.z.hom w,
        (congrArg (fun φ : (coresSeq M k).Z ⟶ (coresSeq N k).E ↦ φ.hom w) prev.comm).symm⟩
    let z' : (coresSeq M (k + 1)).Z ⟶ (coresSeq N (k + 1)).Z :=
      ModuleCat.ofHom (Submodule.mapQ _ _ prev.g.hom (Submodule.map_le_iff_le_comap.mp hmap))
    let m' : Mono (coresSeq M (k + 1)).ι :=
      (ModuleCat.mono_iff_injective _).mpr (coresSeq M (k + 1)).mono_ι
    let i' : Injective (coresSeq N (k + 1)).E := (coresSeq N (k + 1)).injE
    ⟨z', @Injective.factorThru _ _ _ _ _ i' (z' ≫ (coresSeq N (k + 1)).ι) (coresSeq M (k + 1)).ι m',
      @Injective.comp_factorThru _ _ _ _ _ i' (z' ≫ (coresSeq N (k + 1)).ι)
        (coresSeq M (k + 1)).ι m'⟩

private lemma coresMapSeq_diff_comm {M N : ModuleCat.{u} R} (f : M ⟶ N) (k : ℕ) :
    (coresMapSeq f k).g ≫ coresDiff N k = coresDiff M k ≫ (coresMapSeq f (k + 1)).g := by
  have hmk : (coresMapSeq f k).g ≫ coresQuo N k = coresQuo M k ≫ (coresMapSeq f (k + 1)).z := by
    ext x; rfl
  rw [coresDiff, coresDiff, ← Category.assoc, hmk, Category.assoc,
    ← (coresMapSeq f (k + 1)).comm, Category.assoc]

private noncomputable def comparisonTerm {M N : ModuleCat.{u} R} (f : M ⟶ N) :
    ∀ n : ℤ, (completeResolution M).X n ⟶ (augmentedCoresolution N).X n
  | Int.ofNat 0 => (coresMapSeq f 0).g | Int.ofNat 1 => resZeroπ M ≫ f
  | Int.ofNat (_ + 2) => 0 | Int.negSucc k => (coresMapSeq f (k + 1)).g

private noncomputable def comparisonChainMap {M N : ModuleCat.{u} R} (f : M ⟶ N) :
    completeResolution M ⟶ augmentedCoresolution N :=
  ChainComplex.ofHom (comparisonTerm f) fun n ↦ by
    dsimp only [completeResolution, augmentedCoresolution, ChainComplex.of]
    rw [ChainComplex.of_d, ChainComplex.of_d]
    rcases n with (_ | k) | (_ | k)
    · change (resZeroπ M ≫ f) ≫ coresZeroι N = (resZeroπ M ≫ coresZeroι M) ≫ (coresMapSeq f 0).g
      have hcomm0 : coresZeroι M ≫ (coresMapSeq f 0).g = f ≫ coresZeroι N := (coresMapSeq f 0).comm
      rw [Category.assoc, ← hcomm0, Category.assoc]
    · rcases k with _ | k'
      · change 0 ≫ 0 = resDiff M 0 ≫ (resZeroπ M ≫ f)
        have h0 : resDiff M 0 ≫ resZeroπ M = 0 := resDiff_comp_π M 0
        rw [zero_comp, ← Category.assoc, h0, zero_comp]
      · ext x; exact PUnit.ext _ _
    · exact coresMapSeq_diff_comm f 0
    · exact coresMapSeq_diff_comm f (k + 1)

/-- Over any quasi-Frobenius ring `R` that is not semisimple, there exist an unbounded (and not
bounded below) chain complex `P` and an exact chain complex `E` such that `¬ subprojDomObj P E`
even though `subprojDomObj (P.X n) (E.cycles n)` holds for every `n : ℤ`. -/
theorem exists_not_isBounded_and_acyclic_not_mem_subprojDomObj
    [Ring.IsQuasiFrobenius R] (hnotSS : ¬ IsSemisimpleRing R) :
    ∃ P E : ChainComplex (ModuleCat.{u} R) ℤ,
      ¬ IsBounded P ∧ ¬ IsBoundedBelow P ∧ E.Acyclic ∧ ¬ subprojDomObj P E ∧
        ∀ n : ℤ, subprojDomObj (P.X n) (E.cycles n) := by
  have hnotAllProj : ¬ ∀ (M₀ : Type u) [AddCommGroup M₀] [Module R M₀], Module.Projective R M₀ :=
    fun hall ↦ hnotSS (((isSemisimpleRing_homological_tfae R).out 1 2).mpr hall)
  push Not at hnotAllProj; obtain ⟨M₀, hAdd, hMod, hnotP₀⟩ := hnotAllProj
  let M : ModuleCat.{u} R := @ModuleCat.of R _ M₀ hAdd hMod
  have hnotPM : ¬ Projective M := fun hP ↦ by
    have : Projective M := hP; exact hnotP₀ M.projective_of_module_projective
  have hexN : ∃ N : ModuleCat.{u} R, ¬ IsSubprojective M N := by
    by_contra! hall; exact hnotPM (projective_iff_forall_isSubprojective.mpr hall)
  obtain ⟨N, hnotSubMN⟩ := hexN
  let P := completeResolution M; let E := augmentedCoresolution N
  have hP_proj : ∀ n : ℤ, Projective (P.X n) := fun n ↦ by
    rcases n with (_ | k) | k
    · have hInj :=
        (Module.injective_iff_injective_object R (coresSeq M 0).E).mpr (coresSeq M 0).injE
      have : Module.Projective R (coresSeq M 0).E :=
        (Ring.IsQuasiFrobenius.moduleProjective_iff_moduleInjective_univ _).mpr hInj
      exact ((coresSeq M 0).E).projective_of_categoryTheory_projective
    · exact (resSeq M k).projP
    · have hInj := (Module.injective_iff_injective_object R (coresSeq M (k + 1)).E).mpr
        (coresSeq M (k + 1)).injE
      have : Module.Projective R (coresSeq M (k + 1)).E :=
        (Ring.IsQuasiFrobenius.moduleProjective_iff_moduleInjective_univ _).mpr hInj
      exact ((coresSeq M (k + 1)).E).projective_of_categoryTheory_projective
  have hZ : ∀ n : ℤ, subprojDomObj (P.X n) (E.cycles n) := fun n ↦ by
    rw [subprojDomObj_iff]; have := hP_proj n; exact Projective.isSubprojective (E.cycles n)
  have hEAcyc : E.Acyclic := augmentedCoresolution_acyclic N
  have hnotPE : ¬ subprojDomObj P E := fun hPE ↦ hnotSubMN <| by
    rw [isSubprojective_iff_forall_factorsThroughProjective]; intro f
    obtain ⟨h⟩ := (subprojDomObj_iff.mp hPE).nonempty_homotopy_zero (comparisonChainMap f)
    have hc := h.comm 1
    rw [dNext_eq h.hom (show (ComplexShape.down ℤ).Rel 1 0 by simp),
      prevD_eq h.hom (show (ComplexShape.down ℤ).Rel 2 1 by simp)] at hc
    let π0 : P.X 1 ⟶ M := resZeroπ M
    let ι0 : M ⟶ P.X 0 := coresZeroι M
    let f1 : M ⟶ E.X 1 := f
    have hdE : E.d 2 1 = 0 := by
      change ChainComplex.of.d (augCoresObj N) (augCoresDiff N) (1 + 1) 1 = augCoresDiff N 1
      exact ChainComplex.of_d (augCoresObj N) (augCoresDiff N) 1
    have hdP : P.d 1 0 = π0 ≫ ι0 := by
      change ChainComplex.of.d (compResObj M) (compResDiff M) (0 + 1) 0 = compResDiff M 0
      exact ChainComplex.of_d (compResObj M) (compResDiff M) 0
    have hg1 : (comparisonChainMap f).f 1 = π0 ≫ f1 := rfl
    rw [hdE, comp_zero, add_zero, HomologicalComplex.zero_f, add_zero, hdP, hg1,
      Category.assoc] at hc
    have hepi : Epi π0 := (ModuleCat.epi_iff_surjective _).mpr (resSeq M 0).epi_π
    exact ⟨P.X 0, hP_proj 0, ι0, h.hom 0 1, ((cancel_epi π0).mp hc).symm⟩
  have hnotBB : ¬ IsBoundedBelow P := fun hBB ↦
    hnotPE (mem_subprojDomObj_of_acyclic_of_isBoundedBelow hEAcyc hBB hZ)
  exact ⟨P, E, fun hB ↦ hnotBB hB.2, hnotBB, hEAcyc, hnotPE, hZ⟩

/-- Concrete nontrivial witness on `ZMod 4` (`ℤ/4ℤ` is quasi-Frobenius and not semisimple) for the
failure of the bounded-below cyclewise theorem on unbounded complexes. -/
theorem exists_not_isBounded_and_acyclic_not_mem_subprojDomObj_zmod_four :
    ∃ P E : ChainComplex (ModuleCat.{0} (ZMod 4)) ℤ,
      ¬ IsBounded P ∧ ¬ IsBoundedBelow P ∧ E.Acyclic ∧ ¬ subprojDomObj P E ∧
        ∀ n : ℤ, subprojDomObj (P.X n) (E.cycles n) :=
  exists_not_isBounded_and_acyclic_not_mem_subprojDomObj Ring.not_isSemisimpleRing_zmod_four

end UnboundedCounterexample

/-! ### 6. Left IF Rings and Failure of the Converse of the Bounded-Below Theorem -/

section LeftIFRingCounterexample

/-- A ring `R : Type u` is a *left IF ring* (Colby) if every injective left `R`-module in
`ModuleCat.{u} R` is flat (`Module.IsFlat R E`). -/
class IsLeftIFRing (R : Type u) [Ring R] : Prop where
  /-- Every injective object `E` of `ModuleCat.{u} R` is a flat left `R`-module. -/
  isFlat_of_injective : ∀ (E : ModuleCat.{u} R), Injective E → Module.IsFlat R E

/-- Unfolding characterization of `IsLeftIFRing R` on `ModuleCat.{u} R`. -/
@[simp, grind =]
theorem isLeftIFRing_iff (R : Type u) [Ring R] :
    IsLeftIFRing R ↔ ∀ (E : ModuleCat.{u} R), Injective E → Module.IsFlat R E :=
  ⟨fun h ↦ h.isFlat_of_injective, fun h ↦ ⟨h⟩⟩

/-- Module-level characterization of `IsLeftIFRing R` in `Type u`. -/
theorem isLeftIFRing_iff_module (R : Type u) [Ring R] :
    IsLeftIFRing R ↔
      ∀ (E : Type u) [AddCommGroup E] [Module R E], Module.Injective R E → Module.IsFlat R E := by
  rw [isLeftIFRing_iff]
  exact ⟨fun H E _ _ hE ↦
      H (ModuleCat.of R E) ((Module.injective_iff_injective_object R E).mp hE),
    fun H E hE ↦ H E ((Module.injective_iff_injective_object R E).mpr hE)⟩

/-- Every quasi-Frobenius ring is a left IF ring (since every injective left module is projective,
hence flat). -/
theorem IsLeftIFRing.of_isQuasiFrobenius (R : Type u) [Ring R] [Ring.IsQuasiFrobenius R] :
    IsLeftIFRing R where
  isFlat_of_injective E hE := by
    have hInj : Module.Injective R E := (Module.injective_iff_injective_object R E).mpr hE
    have hProj : Module.Projective R E :=
      (Ring.IsQuasiFrobenius.moduleProjective_iff_moduleInjective_univ E).mpr hInj
    exact Module.Projective.isFlat

/-- Low-priority instance promoting any quasi-Frobenius ring to a left IF ring. -/
instance (priority := 100) instIsLeftIFRingOfIsQuasiFrobenius (R : Type u) [Ring R]
    [Ring.IsQuasiFrobenius R] : IsLeftIFRing R :=
  IsLeftIFRing.of_isQuasiFrobenius R

/-- Over any ring `R` that is not von Neumann regular, there exists a cyclic finitely presented left
`R`-module `M` that is not projective. -/
theorem exists_fpModules_not_projective_of_not_isVonNeumannRegular {R : Type u} [Ring R]
    (hnotVNR : ¬ Ring.IsVonNeumannRegular R) :
    ∃ M : ModuleCat.{u} R, fpModules R M ∧ ¬ Projective M := by
  rw [Ring.isVonNeumannRegular_iff] at hnotVNR
  push Not at hnotVNR
  obtain ⟨a, ha⟩ := hnotVNR
  let I : Ideal R := Ideal.span ({a} : Set R)
  let M : ModuleCat.{u} R := ModuleCat.of R (R ⧸ I)
  have hfp : Module.FinitePresentation R (R ⧸ I) :=
    Module.finitePresentation_of_surjective I.mkQ I.mkQ_surjective
      (by rw [Submodule.ker_mkQ]; exact Submodule.fg_span_singleton a)
  refine ⟨M, hfp, fun hP ↦ ?_⟩
  have : Projective M := hP
  have : Module.Projective R (R ⧸ I) := M.projective_of_module_projective
  obtain ⟨s, hs⟩ :=
    Module.projective_lifting_property I.mkQ LinearMap.id (Submodule.mkQ_surjective I)
  let c : R := s (I.mkQ 1)
  have h1c : 1 - c ∈ I := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub,
      ← LinearMap.comp_apply, hs, LinearMap.id_apply, sub_self]
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp h1c
  have hac : a * c = 0 := by
    calc
      a * c = a • s (I.mkQ 1) := (smul_eq_mul a c).symm
      _ = s (a • I.mkQ 1) := (s.map_smul a (I.mkQ 1)).symm
      _ = s (I.mkQ a) := congrArg s (by rw [← map_smul, smul_eq_mul, mul_one])
      _ = 0 := by
        rw [Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero I).mpr (Ideal.mem_span_singleton_self a), map_zero]
  have hc_eq : c = 1 - x * a := (sub_sub_cancel 1 c).symm.trans (by rw [hx])
  rw [hc_eq, mul_sub, mul_one, ← mul_assoc, sub_eq_zero] at hac
  exact ha x hac.symm

/-- Over any left IF ring `R` that is not von Neumann regular, there exist a finitely presented
non-projective module `M` and a bounded exact complex `N` with `subprojDomObj (diskComplex M) N`
such that `¬ subprojDomObj M (N.cycles 1)`. -/
theorem exists_fp_not_projective_and_acyclic_mem_subprojDomObj_diskComplex {R : Type u} [Ring R]
    [IsLeftIFRing R] (hnotVNR : ¬ Ring.IsVonNeumannRegular R) :
    ∃ (M : ModuleCat.{u} R) (N : ChainComplex (ModuleCat.{u} R) ℤ),
      fpModules R M ∧ ¬ Projective M ∧ N.Acyclic ∧
        subprojDomObj (diskComplex M) N ∧ ¬ subprojDomObj M (N.cycles 1) := by
  obtain ⟨M, hfpM, hnotPM⟩ := exists_fpModules_not_projective_of_not_isVonNeumannRegular hnotVNR
  have hexK : ∃ K : ModuleCat.{u} R, ¬ IsSubprojective M K := by
    by_contra! hall
    exact hnotPM (projective_iff_forall_isSubprojective.mpr hall)
  obtain ⟨K, hnotMK⟩ := hexK
  let E : ModuleCat.{u} R := Injective.under K
  let ι : K ⟶ E := Injective.ι K
  have hmono_ι : Mono ι := Injective.ι_mono K
  have hι : Function.Injective ι.hom := (ModuleCat.mono_iff_injective ι).mp hmono_ι
  let X := threeTermExactComplex ι
  let N : ChainComplex (ModuleCat.{u} R) ℤ := (chainShift 2).obj X
  have hNAcyc : N.Acyclic := (acyclic_chainShift_iff X 2).mpr (threeTermExactComplex_acyclic ι hι)
  have hEflat : Module.IsFlat R E := IsLeftIFRing.isFlat_of_injective E inferInstance
  have hsubME : subprojDomObj M (N.X 1) := by
    have hEsub : subprojDom (fpModules R) E := by
      rw [subprojDom_fpModules R, flatModules_iff]; exact hEflat
    exact subprojDomObj_iff.mpr (subprojDom_iff.mp hEsub hfpM)
  have hsubDisk : subprojDomObj (diskComplex M) N :=
    (mem_subprojDomObj_diskComplex_iff N M).mpr hsubME
  have hepi : Epi (N.toCycles 2 1) :=
    HomologicalComplex.epi_toCycles_of_exactAt (hNAcyc 1) (by simp)
  have hdN : N.d 2 1 = ι := by
    change (2 : ℤ).negOnePow • X.d (2 - 2) (1 - 2) = ι
    have hpow : (2 : ℤ).negOnePow = 1 := by decide
    rw [hpow, one_smul]; exact threeTermExactComplex_d_zero_negOne ι
  have hmono_to : Mono (N.toCycles 2 1) := by
    have : Mono (N.toCycles 2 1 ≫ N.iCycles 1) := by rw [N.toCycles_i 2 1, hdN]; exact hmono_ι
    exact mono_of_mono (N.toCycles 2 1) (N.iCycles 1)
  let eKZ : K ≅ N.cycles 1 :=
    @asIso _ _ _ _ (N.toCycles 2 1) (isIso_of_mono_of_epi (N.toCycles 2 1))
  have hnotMZ : ¬ subprojDomObj M (N.cycles 1) := fun hMZ ↦
    hnotMK (IsSubprojective.of_iso_right eKZ.symm (subprojDomObj_iff.mp hMZ))
  exact ⟨M, N, hfpM, hnotPM, hNAcyc, hsubDisk, hnotMZ⟩

/-- Failure of the converse of `mem_subprojDomObj_of_acyclic_of_isBoundedBelow`: over any left IF
ring `R` that is not von Neumann regular, there exist a bounded complex `D` of finitely presented
modules (`diskComplex M`) and an exact complex `N` such that `subprojDomObj D N` holds while
`subprojDomObj (D.X 1) (N.cycles 1)` fails. -/
theorem exists_boundedBelow_fp_and_acyclic_mem_subprojDomObj_not_cycles {R : Type u} [Ring R]
    [IsLeftIFRing R] (hnotVNR : ¬ Ring.IsVonNeumannRegular R) :
    ∃ D N : ChainComplex (ModuleCat.{u} R) ℤ,
      boundedTermwiseClass (fpModules R) D ∧ IsBoundedBelow D ∧ N.Acyclic ∧
        subprojDomObj D N ∧ ¬ ∀ n : ℤ, subprojDomObj (D.X n) (N.cycles n) := by
  obtain ⟨M, N, hfpM, _, hNAcyc, hsubDisk, hnotMZ⟩ :=
    exists_fp_not_projective_and_acyclic_mem_subprojDomObj_diskComplex hnotVNR
  have hD_bdd : boundedTermwiseClass (fpModules R) (diskComplex M) := by
    let hiso : (chainShift 0).obj (diskComplex M) ≅ diskComplex M :=
      (chainShiftZeroIso (R := R)).app (diskComplex M)
    have hmem0 := diskComplex_mem_boundedTermwiseClass
      (ModuleCat.isZero_of_subsingleton (ModuleCat.of R PUnit)) (zero_mem_fpModules R) hfpM 0
    refine ⟨isBounded_of_iso hiso hmem0.1, fun i ↦ ?_⟩
    exact (fpModules R).prop_of_iso (HomologicalComplex.eval _ _ i |>.mapIso hiso) (hmem0.2 i)
  refine ⟨diskComplex M, N, hD_bdd, hD_bdd.1.2, hNAcyc, hsubDisk, fun hall ↦ hnotMZ ?_⟩
  exact subprojDomObj_iff.mpr
    (IsSubprojective.of_iso_left (diskComplexXIsoOne M) (subprojDomObj_iff.mp (hall 1)))

/-- Concrete nontrivial witness on `ZMod 4` (`ZMod 4` is quasi-Frobenius hence left IF, and not von
Neumann regular) showing that the converse of `mem_subprojDomObj_of_acyclic_of_isBoundedBelow`
fails. -/
theorem exists_boundedBelow_fp_and_acyclic_mem_subprojDomObj_zmod_four :
    IsLeftIFRing (ZMod 4) ∧ ¬ Ring.IsVonNeumannRegular (ZMod 4) ∧
      ∃ D N : ChainComplex (ModuleCat.{0} (ZMod 4)) ℤ,
        boundedTermwiseClass (fpModules (ZMod 4)) D ∧ IsBoundedBelow D ∧ N.Acyclic ∧
          subprojDomObj D N ∧ ¬ ∀ n : ℤ, subprojDomObj (D.X n) (N.cycles n) :=
  ⟨inferInstance, Ring.not_isVonNeumannRegular_zmod_four,
    exists_boundedBelow_fp_and_acyclic_mem_subprojDomObj_not_cycles
      Ring.not_isVonNeumannRegular_zmod_four⟩

end LeftIFRingCounterexample

end Papers.arxiv_2203_01067
