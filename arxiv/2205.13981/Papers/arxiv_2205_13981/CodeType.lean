module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minjia Shi, Shukai Wang, Xiaoxiao Li,
   "$\mathbb{Z}_p\mathbb{Z}_{p^2}$-linear codes: rank and kernel", arXiv:2205.13981 (v1),
   https://arxiv.org/abs/2205.13981. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_13981.Carry

import PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm
import PaperLib.InformationTheory.Coding.PrimePowerCodes
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Data.ZMod.MulCastHom

/-!
# Code Types, Sizes, Bounds, and Generator Bases

This module establishes the type classification of $\mathbb{Z}_p\mathbb{Z}_{p^2}$-additive codes
from Section 2 of Minjia Shi, Shukai Wang, and Xiaoxiao Li,
*$\mathbb{Z}_p\mathbb{Z}_{p^2}$-linear codes: rank and kernel* (`arXiv:2205.13981v1`):

1. **Type existence and uniqueness**: every $\mathbb{Z}_p\mathbb{Z}_{p^2}$-additive code has a
   unique type $(\alpha, \beta; \gamma, \delta; \kappa)$.
2. **Cardinalities and necessary bounds**: a code of type $(\alpha, \beta; \gamma, \delta; \kappa)$
   has cardinality $p^{\gamma + 2\delta}$, $p$-torsion size $p^{\gamma + \delta}$, rank lower bound
   $\gamma + 2\delta \le \mathrm{rank}(C)$, and satisfies $\kappa \le \alpha$, $\kappa \le \gamma$,
   and $\delta + \gamma \le \beta + \kappa$.
3. **Generator bases**: every code of type $(\alpha, \beta; \gamma, \delta; \kappa)$ admits a
   generator basis `IsGeneratorBasis C u v`, and any generator basis induces an additive
   isomorphism $\mathcal{C} \simeq_+ \mathbb{Z}_p^\gamma \times \mathbb{Z}_{p^2}^\delta$.

## Main declarations

* `Papers.arxiv_2205_13981.pow_sq_nsmul_zpZp2Word`.
* `Papers.arxiv_2205_13981.exists_isType`, `Papers.arxiv_2205_13981.IsType.unique`.
* `Papers.arxiv_2205_13981.IsType.natCard_eq`,
  `Papers.arxiv_2205_13981.IsType.natCard_pTorsionSubgroup_eq`,
  `Papers.arxiv_2205_13981.IsType.codeRank_ge`,
  `Papers.arxiv_2205_13981.IsType.bounds`.
* `Papers.arxiv_2205_13981.IsType.exists_isGeneratorBasis`,
  `Papers.arxiv_2205_13981.IsGeneratorBasis.addEquiv`.
* `Papers.arxiv_2205_13981.evalGen_add_of_order`,
  `Papers.arxiv_2205_13981.evalGen_sub_of_order`.

## Source correspondence

* `main.tex` (`arXiv:2205.13981v1`):
  * Section 2 (lines 196–213): `exists_isType`, `IsType.unique`, `IsType.natCard_eq`,
    `IsType.natCard_pTorsionSubgroup_eq`, `IsType.codeRank_ge`, `IsType.bounds`,
    `IsType.exists_isGeneratorBasis`, `IsGeneratorBasis.addEquiv`.

## Formalization Notes

None for the declarations in this file.
-/

public section

namespace Papers.arxiv_2205_13981

open Finset

private lemma zpZp2Word_nsmul_fst {p α β : ℕ} (n : ℕ) (w : ZpZp2Word p α β) (i : Fin α) :
    (n • w).1 i = (n : ZMod p) * w.1 i := by
  change n • w.1 i = _
  rw [nsmul_eq_mul]

private lemma zpZp2Word_nsmul_snd' {p α β : ℕ} (n : ℕ) (w : ZpZp2Word p α β) (j : Fin β) :
    (n • w).2 j = (n : ZMod (p ^ 2)) * w.2 j := by
  change n • w.2 j = _
  rw [nsmul_eq_mul]

/-- Every element of $\mathbb{Z}_p^\alpha \times \mathbb{Z}_{p^2}^\beta$ is annihilated by
$p^2$. -/
theorem pow_sq_nsmul_zpZp2Word {p α β : ℕ} (w : ZpZp2Word p α β) :
    p ^ 2 • w = 0 := by
  ext i
  · rw [zpZp2Word_nsmul_fst, Nat.cast_pow, ZMod.natCast_self, zero_pow (by decide), zero_mul,
      Prod.fst_zero, Pi.zero_apply]
  · rw [zpZp2Word_nsmul_snd', ZMod.natCast_self, zero_mul, Prod.snd_zero, Pi.zero_apply]

private lemma zmod_prime_pow_nsmul_eq_zero_of_dvd {p q e : ℕ} [Fact p.Prime]
    (hq : q.Prime) (he : 0 < e) (hkill : p ^ 2 • (1 : ZMod (q ^ e)) = 0) :
    q = p ∧ (e = 1 ∨ e = 2) := by
  have hp : p.Prime := Fact.out
  have : NeZero (q ^ e) := ⟨pow_ne_zero e hq.ne_zero⟩
  have hdvd : q ^ e ∣ p ^ 2 := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa [nsmul_eq_mul, mul_one] using hkill
  have hqp : q ∣ p := hq.dvd_of_dvd_pow (dvd_trans (dvd_pow_self q he.ne') hdvd)
  have hqeq : q = p := ((hp.dvd_iff_eq hq.ne_one).mp hqp).symm
  subst hqeq
  have he_le : e ≤ 2 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
  exact ⟨rfl, by omega⟩

/-- Every $\mathbb{Z}_p\mathbb{Z}_{p^2}$-additive code admits some type
$(\alpha, \beta; \gamma, \delta; \kappa)$. -/
theorem exists_isType {p α β : ℕ} [Fact p.Prime] (C : ZpZp2AdditiveCode p α β) :
    ∃ γ δ κ : ℕ, IsType C γ δ κ := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let _ : Finite (ZpZp2Word p α β) := inferInstance
  let _ : Finite ↥C := Subtype.finite
  obtain ⟨ι, q, e, _, hq, he, ⟨iso⟩⟩ :=
    AddCommGroup.exists_pi_zmod_prime_pow_pos_addEquiv (↥C)
  let _ := Fintype.ofFinite ι
  have hqe : ∀ i : ι, q i = p ∧ (e i = 1 ∨ e i = 2) := by
    intro i
    apply zmod_prime_pow_nsmul_eq_zero_of_dvd (hq i) (he i)
    have hkill : p ^ 2 • (iso.symm (Pi.single i (1 : ZMod (q i ^ e i)))) = 0 :=
      Subtype.ext (pow_sq_nsmul_zpZp2Word _)
    have h1 := congrFun (congrArg iso hkill) i
    rw [map_nsmul, iso.apply_symm_apply, map_zero] at h1
    simpa only [Pi.smul_apply, Pi.single_eq_same, Pi.zero_apply] using h1
  let ι₁ := {i : ι // e i = 1}
  let ι₂ := {i : ι // e i = 2}
  let γ := Fintype.card ι₁
  let δ := Fintype.card ι₂
  let splitEquiv : (∀ i : ι, ZMod (q i ^ e i)) ≃+ (Fin γ → ZMod p) × (Fin δ → ZMod (p ^ 2)) :=
    { toFun := fun f ↦
        (fun a ↦
          let i := (Fintype.equivFin ι₁).symm a
          (ZMod.ringEquivCongr (by rw [(hqe i.1).1, i.2, pow_one])).toAddEquiv (f i.1),
         fun b ↦
          let i := (Fintype.equivFin ι₂).symm b
          (ZMod.ringEquivCongr (by rw [(hqe i.1).1, i.2])).toAddEquiv (f i.1))
      invFun := fun ⟨g, h⟩ i ↦
        if h1 : e i = 1 then
          (ZMod.ringEquivCongr (by rw [(hqe i).1, h1, pow_one])).toAddEquiv.symm
            (g (Fintype.equivFin ι₁ ⟨i, h1⟩))
        else
          have h2 : e i = 2 := ((hqe i).2).resolve_left h1
          (ZMod.ringEquivCongr (by rw [(hqe i).1, h2])).toAddEquiv.symm
            (h (Fintype.equivFin ι₂ ⟨i, h2⟩))
      left_inv := fun f ↦ funext fun i ↦ by
        have hcast : ∀ {a a' b : ℕ} (ha : a = a') (h1 : a = b) (h2 : a' = b)
            (x : ZMod a') (y : ZMod a), HEq x y →
            (ZMod.ringEquivCongr h1).toAddEquiv.symm ((ZMod.ringEquivCongr h2).toAddEquiv x) =
              y := by
          intro a a' b ha h1 h2 x y hxy
          subst ha; subst h1; simp [eq_of_heq hxy]
        dsimp only
        split_ifs with h1
        · have hj : (Fintype.equivFin ι₁).symm (Fintype.equivFin ι₁ ⟨i, h1⟩) = ⟨i, h1⟩ :=
            Equiv.symm_apply_apply _ _
          exact hcast (congrArg (fun j : ι₁ ↦ q j.1 ^ e j.1) hj.symm) _ _ _ (f i)
            (by rw [hj])
        · have h2 : e i = 2 := ((hqe i).2).resolve_left h1
          have hj : (Fintype.equivFin ι₂).symm (Fintype.equivFin ι₂ ⟨i, h2⟩) = ⟨i, h2⟩ :=
            Equiv.symm_apply_apply _ _
          exact hcast (congrArg (fun j : ι₂ ↦ q j.1 ^ e j.1) hj.symm) _ _ _ (f i)
            (by rw [hj])
      right_inv := fun ⟨g, h⟩ ↦ by
        ext a
        · dsimp only
          split_ifs with h1
          · rw [AddEquiv.apply_symm_apply]
            simp
          · exact absurd ((Fintype.equivFin ι₁).symm a).2 h1
        · dsimp only
          split_ifs with h1
          · have h2 := ((Fintype.equivFin ι₂).symm a).2
            omega
          · rw [AddEquiv.apply_symm_apply]
            simp
      map_add' := fun f₁ f₂ ↦ by
        ext a <;> dsimp only <;> rw [Pi.add_apply, map_add] <;> rfl }
  refine ⟨γ, δ, Module.finrank (ZMod p) (pTorsionProjX C), ?_⟩
  rw [isType_iff]
  exact ⟨⟨iso.trans splitEquiv⟩, rfl⟩

/-- The type $(\gamma, \delta, \kappa)$ of a $\mathbb{Z}_p\mathbb{Z}_{p^2}$-additive code is
uniquely determined by Ulm invariants and $(\mathcal{C}_p)_X$. -/
theorem IsType.unique {p α β γ₁ δ₁ κ₁ γ₂ δ₂ κ₂ : ℕ} [Fact p.Prime]
    {C : ZpZp2AdditiveCode p α β} (h₁ : IsType C γ₁ δ₁ κ₁) (h₂ : IsType C γ₂ δ₂ κ₂) :
    γ₁ = γ₂ ∧ δ₁ = δ₂ ∧ κ₁ = κ₂ := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  obtain ⟨⟨e₁⟩, hk₁⟩ := (isType_iff).mp h₁
  obtain ⟨⟨e₂⟩, hk₂⟩ := (isType_iff).mp h₂
  have hulm_zmod : ∀ k : ℕ,
      AddCommGroup.ulmInvariant (ZMod p) p k = if k = 0 then 1 else 0 := fun k ↦ by
    rw [AddCommGroup.ulmInvariant_congr (ZMod.ringEquivCongr (pow_one p).symm).toAddEquiv p k,
      AddCommGroup.ulmInvariant_zmod_prime_pow hp hp 1 k]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · simp [hk0]
  have hulm0 : ∀ γ δ : ℕ,
      AddCommGroup.ulmInvariant ((Fin γ → ZMod p) × (Fin δ → ZMod (p ^ 2))) p 0 = γ := by
    intro γ δ
    rw [AddCommGroup.ulmInvariant_prod hp 0, AddCommGroup.ulmInvariant_pi _ hp 0,
      AddCommGroup.ulmInvariant_pi _ hp 0]
    simp [hulm_zmod, AddCommGroup.ulmInvariant_zmod_prime_pow hp hp 2 0]
  have hulm1 : ∀ γ δ : ℕ,
      AddCommGroup.ulmInvariant ((Fin γ → ZMod p) × (Fin δ → ZMod (p ^ 2))) p 1 = δ := by
    intro γ δ
    rw [AddCommGroup.ulmInvariant_prod hp 1, AddCommGroup.ulmInvariant_pi _ hp 1,
      AddCommGroup.ulmInvariant_pi _ hp 1]
    simp [hulm_zmod, AddCommGroup.ulmInvariant_zmod_prime_pow hp hp 2 1]
  refine ⟨?_, ?_, hk₁.symm.trans hk₂⟩
  · have h := (AddCommGroup.ulmInvariant_congr e₁ p 0).symm.trans
      (AddCommGroup.ulmInvariant_congr e₂ p 0)
    rwa [hulm0, hulm0] at h
  · have h := (AddCommGroup.ulmInvariant_congr e₁ p 1).symm.trans
      (AddCommGroup.ulmInvariant_congr e₂ p 1)
    rwa [hulm1, hulm1] at h

/-- A code of type $(\alpha, \beta; \gamma, \delta; \kappa)$ has cardinality $p^{\gamma + 2\delta}$.
-/
theorem IsType.natCard_eq {p α β γ δ κ : ℕ} [Fact p.Prime] {C : ZpZp2AdditiveCode p α β}
    (hC : IsType C γ δ κ) :
    Nat.card C = p ^ (γ + 2 * δ) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  obtain ⟨⟨e⟩, _⟩ := (isType_iff).mp hC
  rw [Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_pi, Nat.card_pi]
  simp [pow_add, pow_mul]

/-- The $p$-torsion subcode $\mathcal{C}_p$ of a code of type $(\alpha, \beta; \gamma, \delta;
\kappa)$ has cardinality $p^{\gamma + \delta}$. -/
theorem IsType.natCard_pTorsionSubgroup_eq {p α β γ δ κ : ℕ} [Fact p.Prime]
    {C : ZpZp2AdditiveCode p α β} (hC : IsType C γ δ κ) :
    Nat.card (pTorsionSubgroup C) = p ^ (γ + δ) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  obtain ⟨⟨e⟩, _⟩ := (isType_iff).mp hC
  have hiso : ↥(pTorsionSubgroup C) ≃+ ↥(AddSubgroup.torsionBy C (p : ℤ)) := by
    rw [pTorsionSubgroup_def]
    exact (AddSubgroup.equivMapOfInjective (AddSubgroup.torsionBy C (p : ℤ)) C.subtype
      C.subtype_injective).symm
  rw [Nat.card_congr hiso.toEquiv, AddCommGroup.card_torsionBy_prime_eq_pow_pRank hp,
    AddCommGroup.pRank_congr e p, AddCommGroup.pRank_prod, AddCommGroup.pRank_pi,
    AddCommGroup.pRank_pi]
  simp [AddCommGroup.pRank_zmod hp, dvd_pow_self p (by decide : 2 ≠ 0)]

/-- Lower bound $\gamma + 2\delta \le \mathrm{rank}(C)$ for any code of type
$(\alpha, \beta; \gamma, \delta; \kappa)$. -/
theorem IsType.codeRank_ge {p α β γ δ κ : ℕ} [Fact p.Prime] {C : ZpZp2AdditiveCode p α β}
    (hC : IsType C γ δ κ) :
    γ + 2 * δ ≤ codeRank (zpZp2LinearCode C) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  classical
  let _ : Finite (ZpZp2Image p α β) := inferInstance
  let _ : Fintype (codeSpan (zpZp2LinearCode C)) := Fintype.ofFinite _
  have hsub : zpZp2LinearCode C ⊆ (codeSpan (zpZp2LinearCode C) : Set (ZpZp2Image p α β)) := by
    rw [codeSpan_def]
    exact Submodule.subset_span
  have hcard_le : Nat.card C ≤ Nat.card (codeSpan (zpZp2LinearCode C)) := by
    have hinj : Function.Injective (fun w : C ↦
        (⟨extGrayMap p α β w.1, hsub (mem_zpZp2LinearCode_iff.mpr ⟨w.1, w.2, rfl⟩)⟩ :
          codeSpan (zpZp2LinearCode C))) := fun u v huv ↦
      Subtype.ext (extGrayMap_injective (congrArg Subtype.val huv))
    exact Nat.card_le_card_of_injective _ hinj
  rw [hC.natCard_eq, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := ZMod p) (V := codeSpan (zpZp2LinearCode C)),
    ZMod.card p, ← codeRank_def] at hcard_le
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hcard_le

/-- A code of type $(\alpha, \beta; \gamma, \delta; \kappa)$ satisfies $\kappa \le \alpha$,
$\kappa \le \gamma$, and $\delta + \gamma \le \beta + \kappa$. -/
theorem IsType.bounds {p α β γ δ κ : ℕ} [Fact p.Prime] {C : ZpZp2AdditiveCode p α β}
    (hC : IsType C γ δ κ) :
    κ ≤ α ∧ κ ≤ γ ∧ δ + γ ≤ β + κ := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  classical
  let πX : ↥(pTorsionSubgroup C) →+ (Fin α → ZMod p) :=
    { toFun := fun w ↦ w.1.1
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hrange : πX.range = (pTorsionProjX C).toAddSubgroup := by
    ext x
    rw [AddMonoidHom.mem_range, Submodule.mem_toAddSubgroup, mem_pTorsionProjX_iff]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨w.1.2, hw ▸ w.2⟩, fun ⟨y, hy⟩ ↦ ⟨⟨(x, y), hy⟩, rfl⟩⟩
  have hκα : κ ≤ α := by
    rw [← (isType_iff.mp hC).2]
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le (pTorsionProjX C)
  have hrange_card : Nat.card πX.range = p ^ κ := by
    have hr : Nat.card πX.range = Nat.card ↥(pTorsionProjX C) := by
      rw [hrange]
      rfl
    let _ : Fintype ↥(pTorsionProjX C) := Fintype.ofFinite _
    rw [hr, Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := ZMod p) (V := pTorsionProjX C), ZMod.card p,
      (isType_iff.mp hC).2]
  have hrk_card : Nat.card πX.ker * p ^ κ = p ^ (γ + δ) := by
    have hmul := AddSubgroup.card_ker_mul_card_range πX
    rw [hrange_card, hC.natCard_pTorsionSubgroup_eq] at hmul
    exact hmul
  have hnsmul_card : Nat.card (AddCommGroup.nsmulSubgroup C p) = p ^ δ := by
    have hmul := AddCommGroup.card_nsmulSubgroup_mul_card_torsionBy (↥C) p
    have hiso : ↥(pTorsionSubgroup C) ≃+ ↥(AddSubgroup.torsionBy C (p : ℤ)) := by
      rw [pTorsionSubgroup_def]
      exact (AddSubgroup.equivMapOfInjective (AddSubgroup.torsionBy C (p : ℤ)) C.subtype
        C.subtype_injective).symm
    rw [← Nat.card_congr hiso.toEquiv, hC.natCard_pTorsionSubgroup_eq, hC.natCard_eq] at hmul
    have hpow : p ^ (γ + 2 * δ) = p ^ δ * p ^ (γ + δ) := by
      rw [← pow_add, show δ + (γ + δ) = γ + 2 * δ by omega]
    rw [hpow] at hmul
    exact Nat.mul_right_cancel (pow_pos hp.pos _) hmul
  have hδ_le_ker : p ^ δ ≤ Nat.card πX.ker := by
    let f : AddCommGroup.nsmulSubgroup C p → πX.ker := fun x ↦
      ⟨⟨(x.1 : ZpZp2Word p α β), by
        rw [mem_pTorsionSubgroup_iff]
        refine ⟨x.1.2, ?_⟩
        obtain ⟨y, hy⟩ := AddCommGroup.mem_nsmulSubgroup_iff.mp x.2
        have hy' : p • (y : ZpZp2Word p α β) = x.1 := congrArg Subtype.val hy
        rw [← hy', ← mul_nsmul', ← sq]
        exact pow_sq_nsmul_zpZp2Word y.1⟩, by
        rw [AddMonoidHom.mem_ker]
        obtain ⟨y, hy⟩ := AddCommGroup.mem_nsmulSubgroup_iff.mp x.2
        have hy' : p • (y : ZpZp2Word p α β) = x.1 := congrArg Subtype.val hy
        change (x.1 : ZpZp2Word p α β).1 = 0
        rw [← hy']
        ext i
        rw [zpZp2Word_nsmul_fst, ZMod.natCast_self, zero_mul, Pi.zero_apply]⟩
    have hf : Function.Injective f := fun a b hab ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : πX.ker ↦ (z.1.1 : ZpZp2Word p α β)) hab))
    have hcard := Nat.card_le_card_of_injective f hf
    rwa [hnsmul_card] at hcard
  have hker_le_β : Nat.card πX.ker ≤ p ^ β := by
    have hmem : ∀ (w : πX.ker) (j : Fin β),
        w.1.1.2 j ∈ Set.range (ZMod.primePowMulHom p 2 (by decide)) := fun w j ↦
      (ZMod.mem_range_primePowMulHom_iff (p := p) (t := 2) (by decide) hp.ne_zero).mpr (by
        have hw := congrFun (congrArg Prod.snd (mem_pTorsionSubgroup_iff.mp w.1.2).2) j
        simpa [zpZp2Word_nsmul_snd'] using hw)
    let g : πX.ker → Fin β → ZMod p := fun w j ↦ Classical.choose (hmem w j)
    have hg : Function.Injective g := by
      intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      ext i
      · exact congrFun ((AddMonoidHom.mem_ker.mp a.2).trans (AddMonoidHom.mem_ker.mp b.2).symm) i
      · have ha : ZMod.primePowMulHom p 2 (by decide) (g a i) = a.1.1.2 i :=
          Classical.choose_spec (hmem a i)
        have hb : ZMod.primePowMulHom p 2 (by decide) (g b i) = b.1.1.2 i :=
          Classical.choose_spec (hmem b i)
        rw [← ha, ← hb, congrFun hab i]
    have hcard := Nat.card_le_card_of_injective g hg
    rw [Nat.card_pi, Nat.card_zmod] at hcard
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hcard
  have hκγ : κ ≤ γ := by
    have hle : p ^ (δ + κ) ≤ p ^ (γ + δ) := by
      rw [pow_add, ← hrk_card]
      exact Nat.mul_le_mul_right _ hδ_le_ker
    have hle' := (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
    omega
  have hβ_le : δ + γ ≤ β + κ := by
    have hle : p ^ (γ + δ) ≤ p ^ (β + κ) := by
      rw [← hrk_card, pow_add]
      exact Nat.mul_le_mul_right _ hker_le_β
    have hle' := (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
    omega
  exact ⟨hκα, hκγ, hβ_le⟩

/-- Additivity of `evalGen` when `u` is `p`-torsion and `v` is `p ^ 2`-torsion. -/
theorem evalGen_add_of_order {p α β γ δ : ℕ} [Fact p.Prime]
    {u : Fin γ → ZpZp2Word p α β} {v : Fin δ → ZpZp2Word p α β}
    (hu : ∀ i, p • u i = 0) (hv : ∀ j, p ^ 2 • v j = 0)
    (c₁ c₂ : (Fin γ → ZMod p) × (Fin δ → ZMod (p ^ 2))) :
    evalGen u v (c₁ + c₂) = evalGen u v c₁ + evalGen u v c₂ := by
  have hu_sum :
      ∑ i : Fin γ, ((c₁.1 + c₂.1) i).val • u i =
        ∑ i : Fin γ, (c₁.1 i).val • u i + ∑ i : Fin γ, (c₂.1 i).val • u i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.add_apply, ← add_smul, ZMod.val_add]
    have hd := Nat.div_add_mod ((c₁.1 i).val + (c₂.1 i).val) p
    conv_rhs => rw [← hd, add_smul, mul_comm p _, mul_smul, hu i, smul_zero, zero_add]
  have hv_sum :
      ∑ j : Fin δ, ((c₁.2 + c₂.2) j).val • v j =
        ∑ j : Fin δ, (c₁.2 j).val • v j + ∑ j : Fin δ, (c₂.2 j).val • v j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Pi.add_apply, ← add_smul, ZMod.val_add]
    have hd := Nat.div_add_mod ((c₁.2 j).val + (c₂.2 j).val) (p ^ 2)
    conv_rhs => rw [← hd, add_smul, mul_comm (p ^ 2) _, mul_smul, hv j, smul_zero, zero_add]
  rw [evalGen_def, evalGen_def, evalGen_def, Prod.fst_add, Prod.snd_add, hu_sum, hv_sum]
  abel

/-- Subtraction linearity of `evalGen` when `u` is `p`-torsion and `v` is `p ^ 2`-torsion. -/
theorem evalGen_sub_of_order {p α β γ δ : ℕ} [Fact p.Prime]
    {u : Fin γ → ZpZp2Word p α β} {v : Fin δ → ZpZp2Word p α β}
    (hu : ∀ i, p • u i = 0) (hv : ∀ j, p ^ 2 • v j = 0)
    (c₁ c₂ : (Fin γ → ZMod p) × (Fin δ → ZMod (p ^ 2))) :
    evalGen u v (c₁ - c₂) = evalGen u v c₁ - evalGen u v c₂ := by
  have heq : evalGen u v (c₁ - c₂) + evalGen u v c₂ = evalGen u v c₁ := by
    rw [← evalGen_add_of_order hu hv, sub_add_cancel]
  exact eq_sub_of_add_eq heq

/-- Every code of type $(\alpha, \beta; \gamma, \delta; \kappa)$ admits a generator basis of
$\gamma$ order-$p$ words and $\delta$ order-$p^2$ words. -/
theorem IsType.exists_isGeneratorBasis {p α β γ δ κ : ℕ} [Fact p.Prime]
    {C : ZpZp2AdditiveCode p α β} (hC : IsType C γ δ κ) :
    ∃ (u : Fin γ → ZpZp2Word p α β) (v : Fin δ → ZpZp2Word p α β),
      IsGeneratorBasis C u v := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  obtain ⟨⟨e⟩, _⟩ := (isType_iff).mp hC
  let u : Fin γ → ZpZp2Word p α β := fun i ↦ (e.symm (Pi.single i (1 : ZMod p), 0)).1
  let v : Fin δ → ZpZp2Word p α β := fun j ↦ (e.symm (0, Pi.single j (1 : ZMod (p ^ 2)))).1
  have heval : ∀ c : (Fin γ → ZMod p) × (Fin δ → ZMod (p ^ 2)),
      evalGen u v c = (e.symm c).1 := by
    intro ⟨c₁, c₂⟩
    have hc : (c₁, c₂) =
        ∑ i : Fin γ,
          (c₁ i).val •
            ((Pi.single i (1 : ZMod p) : Fin γ → ZMod p), (0 : Fin δ → ZMod (p ^ 2))) +
        ∑ j : Fin δ,
          (c₂ j).val • ((0 : Fin γ → ZMod p),
            (Pi.single j (1 : ZMod (p ^ 2)) : Fin δ → ZMod (p ^ 2))) := by
      ext k
      · rw [Prod.fst_add, Prod.fst_sum, Prod.fst_sum, Pi.add_apply, Finset.sum_apply,
          Finset.sum_apply]
        have h0 : ∑ j : Fin δ,
            ((c₂ j).val • ((0 : Fin γ → ZMod p),
              (Pi.single j (1 : ZMod (p ^ 2)) : Fin δ → ZMod (p ^ 2)))).1 k = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by simp
        rw [h0, add_zero, Finset.sum_eq_single k (fun i _ hi ↦ by simp [hi])
            (fun h ↦ absurd (Finset.mem_univ k) h)]
        change c₁ k = (c₁ k).val • ((Pi.single k (1 : ZMod p) : Fin γ → ZMod p) k)
        rw [Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      · rw [Prod.snd_add, Prod.snd_sum, Prod.snd_sum, Pi.add_apply, Finset.sum_apply,
          Finset.sum_apply]
        have h0 : ∑ i : Fin γ,
            ((c₁ i).val • ((Pi.single i (1 : ZMod p) : Fin γ → ZMod p),
              (0 : Fin δ → ZMod (p ^ 2)))).2 k = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by simp
        rw [h0, zero_add, Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj])
            (fun h ↦ absurd (Finset.mem_univ k) h)]
        change c₂ k = (c₂ k).val • ((Pi.single k (1 : ZMod (p ^ 2)) : Fin δ → ZMod (p ^ 2)) k)
        rw [Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    conv_rhs => rw [hc]
    rw [map_add, map_sum, map_sum]
    simp only [map_nsmul, evalGen_def]
    push_cast
    rfl
  refine ⟨u, v, ?_⟩
  rw [isGeneratorBasis_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    have hord_rhs :
        addOrderOf ((Pi.single i (1 : ZMod p) : Fin γ → ZMod p), (0 : Fin δ → ZMod (p ^ 2))) =
          p := by
      apply (addOrderOf_eq_iff hp.pos).mpr
      refine ⟨by ext k <;> simp [Pi.single_apply], fun m hm hm0 h0 ↦ ?_⟩
      have h1 := congrFun (congrArg Prod.fst h0) i
      change (m • (Pi.single i (1 : ZMod p) : Fin γ → ZMod p)) i = 0 at h1
      rw [Pi.smul_apply, nsmul_eq_mul, Pi.single_eq_same, mul_one, ZMod.natCast_eq_zero_iff] at h1
      exact absurd (Nat.le_of_dvd hm0 h1) (not_le_of_gt hm)
    have hinj : Function.Injective (fun x ↦ (e.symm x).1) :=
      Subtype.val_injective.comp e.symm.injective
    have hord := addOrderOf_injective
      ({ toFun := fun x ↦ (e.symm x).1, map_zero' := by simp,
         map_add' := fun a b ↦ by simp } :
        (Fin γ → ZMod p) × (Fin δ → ZMod (p ^ 2)) →+ ZpZp2Word p α β)
      hinj ((Pi.single i (1 : ZMod p) : Fin γ → ZMod p), (0 : Fin δ → ZMod (p ^ 2)))
    exact hord.trans hord_rhs
  · intro j
    have hp2pos : 0 < p ^ 2 := pow_pos hp.pos 2
    have hord_rhs :
        addOrderOf ((0 : Fin γ → ZMod p),
          (Pi.single j (1 : ZMod (p ^ 2)) : Fin δ → ZMod (p ^ 2))) = p ^ 2 := by
      apply (addOrderOf_eq_iff hp2pos).mpr
      refine ⟨by
        ext k
        · change p ^ 2 • (0 : ZMod p) = 0; simp
        · change (p ^ 2 • (Pi.single j (1 : ZMod (p ^ 2)) : Fin δ → ZMod (p ^ 2))) k = 0
          rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul],
        fun m hm hm0 h0 ↦ ?_⟩
      have h1 := congrFun (congrArg Prod.snd h0) j
      change (m • (Pi.single j (1 : ZMod (p ^ 2)) : Fin δ → ZMod (p ^ 2))) j = 0 at h1
      rw [Pi.smul_apply, nsmul_eq_mul, Pi.single_eq_same, mul_one, ZMod.natCast_eq_zero_iff] at h1
      exact absurd (Nat.le_of_dvd hm0 h1) (not_le_of_gt hm)
    have hinj : Function.Injective (fun x ↦ (e.symm x).1) :=
      Subtype.val_injective.comp e.symm.injective
    have hord := addOrderOf_injective
      ({ toFun := fun x ↦ (e.symm x).1, map_zero' := by simp,
         map_add' := fun a b ↦ by simp } :
        (Fin γ → ZMod p) × (Fin δ → ZMod (p ^ 2)) →+ ZpZp2Word p α β)
      hinj ((0 : Fin γ → ZMod p), (Pi.single j (1 : ZMod (p ^ 2)) : Fin δ → ZMod (p ^ 2)))
    exact hord.trans hord_rhs
  · ext w
    simp only [Set.mem_range, heval, SetLike.mem_coe]
    exact ⟨fun ⟨c, hc⟩ ↦ hc ▸ (e.symm c).2, fun hw ↦ ⟨e ⟨w, hw⟩, by simp⟩⟩
  · intro c₁ c₂ h
    rw [heval, heval] at h
    exact e.symm.injective (Subtype.ext h)

/-- An additive isomorphism $\mathcal{C} \simeq_+ \mathbb{Z}_p^\gamma \times
\mathbb{Z}_{p^2}^\delta$ constructed from any generator basis. -/
noncomputable def IsGeneratorBasis.addEquiv {p α β γ δ : ℕ} [Fact p.Prime]
    {C : ZpZp2AdditiveCode p α β} {u : Fin γ → ZpZp2Word p α β} {v : Fin δ → ZpZp2Word p α β}
    (hb : IsGeneratorBasis C u v) :
    ↥C ≃+ (Fin γ → ZMod p) × (Fin δ → ZMod (p ^ 2)) :=
  have hb' := (isGeneratorBasis_def C u v).mp hb
  have hu_kill : ∀ i : Fin γ, p • u i = 0 := fun i ↦ by
    have h := addOrderOf_nsmul_eq_zero (u i)
    rwa [hb'.1 i] at h
  have hv_kill : ∀ j : Fin δ, p ^ 2 • v j = 0 := fun j ↦ by
    have h := addOrderOf_nsmul_eq_zero (v j)
    rwa [hb'.2.1 j] at h
  let hhom : (Fin γ → ZMod p) × (Fin δ → ZMod (p ^ 2)) →+ ↥C :=
    { toFun := fun c ↦ ⟨evalGen u v c, by
        rw [← SetLike.mem_coe, ← hb'.2.2.1]
        exact Set.mem_range_self c⟩
      map_zero' := Subtype.ext (by simp [evalGen_def])
      map_add' := fun c₁ c₂ ↦ Subtype.ext (evalGen_add_of_order hu_kill hv_kill c₁ c₂) }
  have hbij : Function.Bijective hhom := by
    constructor
    · intro c₁ c₂ hc
      have hval : evalGen u v c₁ = evalGen u v c₂ := congrArg Subtype.val hc
      exact hb'.2.2.2 hval
    · intro ⟨w, hw⟩
      have hw' : w ∈ Set.range (evalGen u v) := by rwa [hb'.2.2.1]
      obtain ⟨c, hc⟩ := hw'
      exact ⟨c, Subtype.ext (by change evalGen u v c = w; exact hc)⟩
  (AddEquiv.ofBijective hhom hbij).symm

/-- Applying the inverse of `IsGeneratorBasis.addEquiv` yields the underlying generator linear
combination `evalGen u v c`. -/
theorem IsGeneratorBasis.addEquiv_symm_coe {p α β γ δ : ℕ} [Fact p.Prime]
    {C : ZpZp2AdditiveCode p α β} {u : Fin γ → ZpZp2Word p α β} {v : Fin δ → ZpZp2Word p α β}
    (hb : IsGeneratorBasis C u v) (c : (Fin γ → ZMod p) × (Fin δ → ZMod (p ^ 2))) :
    (hb.addEquiv.symm c : ZpZp2Word p α β) = evalGen u v c := by
  unfold IsGeneratorBasis.addEquiv
  rfl

end Papers.arxiv_2205_13981
