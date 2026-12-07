module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipak K. Bhunia, Cristina
   Fernández-Córdoba, Mercè Villanueva, "Construction and Linearity of Z_pZ_{p^2}-Linear
   Generalized Hadamard Codes", arXiv:2203.15657 (v1), https://arxiv.org/abs/2203.15657.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_15657.ZpSqCodes

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-!
# Linearity, Kernel Dimension, and Non-Equivalence for $\mathbb{Z}_{p^2}$-Linear GH Codes

This module establishes the linearity and kernel dimensions of `zpSqLinearGHCode p t₁ t₂ ht₁`
(`arXiv:2203.15657v1`, Section 6 and Table 1):

* `isLinearCode_zpSqLinearGHCode_one`, `codeRank_zpSqLinearGHCode_one`, and
  `codeKernelDim_zpSqLinearGHCode_one`: for $t_1 = 1$, $\mathbb{F}_p$-linearity and
  $(r, k) = (t_2 + 2, t_2 + 2)$,
* `codeKernelDim_zpSqLinearGHCode`: for $p \ge 3$ prime and $t_1 \ge 2$, exact kernel dimension
  $k = t_1 + t_2$,
* `ne_perm_of_codeKernelDim_ne`, `ne_monomialEquiv_of_codeKernelDim_ne`, and
  `ne_perm_of_codeRank_ne`: permutation and monomial non-equivalence helpers from `(r, k)`
  invariants.
-/

public section

namespace Papers.arxiv_2203_15657

open Finset Function

section ZpSqOneLinear

/-- $\mathbb{F}_p$-linear map generating `zpSqLinearGHCode p 1 t₂ le_rfl`. -/
def zpSqOneLinearMap (p t₂ : ℕ) [Fact p.Prime] :
    (ZMod p × ZMod p × (Fin t₂ → ZMod p)) →ₗ[ZMod p]
      (Fin (0 + p * zpSqAlpha2 p 1 t₂) → ZMod p) where
  toFun v s :=
    let col := (zpSqLenEquiv p (zpSqAlpha2 p 1 t₂) s).1
    let j := (zpSqLenEquiv p (zpSqAlpha2 p 1 t₂) s).2
    v.2.1 + (∑ k : Fin t₂, v.2.2 k * (zpSqColEquiv p 1 t₂ le_rfl col).2 k) +
      (j.val : ZMod p) * v.1
  map_add' u v := by
    ext s
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c v := by
    ext s
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum, mul_add]
    have hsum : (∑ k : Fin t₂, c * v.2.2 k * (zpSqColEquiv p 1 t₂ le_rfl
        (zpSqLenEquiv p (zpSqAlpha2 p 1 t₂) s).1).2 k) =
        ∑ k : Fin t₂, c * (v.2.2 k * (zpSqColEquiv p 1 t₂ le_rfl
          (zpSqLenEquiv p (zpSqAlpha2 p 1 t₂) s).1).2 k) :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum]
    ring

private lemma zpSqOneLinearMap_injective (p t₂ : ℕ) [Fact p.Prime] :
    Function.Injective (zpSqOneLinearMap p t₂) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hcol : ∀ (y : Fin t₂ → ZMod p) (j : Fin p),
      v.2.1 + (∑ k : Fin t₂, v.2.2 k * y k) + (j.val : ZMod p) * v.1 = 0 := by
    intro y j
    let col := (zpSqColEquiv p 1 t₂ le_rfl).symm (Fin.elim0, y)
    let s := (zpSqLenEquiv p (zpSqAlpha2 p 1 t₂)).symm (col, j)
    have h0 := congrFun hv s
    simpa only [zpSqOneLinearMap, LinearMap.coe_mk, AddHom.coe_mk, s, col,
      Equiv.apply_symm_apply, Pi.zero_apply] using h0
  have ha1 : v.2.1 = 0 := by simpa using hcol 0 ⟨0, hp.pos⟩
  have ha0 : v.1 = 0 := by
    have h1 := hcol 0 ⟨1, hp.one_lt⟩
    simpa [ha1] using h1
  have hd : v.2.2 = 0 := by
    ext k
    have hk := hcol (Pi.single k 1) ⟨0, hp.pos⟩
    simp only [ha1, ha0, zero_add, mul_zero, add_zero] at hk
    rw [Finset.sum_eq_single k] at hk
    · simpa using hk
    · intro l _ hl; simp [Pi.single_eq_of_ne hl]
    · intro hmem; exact absurd (Finset.mem_univ k) hmem
  exact Prod.ext ha0 (Prod.ext ha1 hd)

private lemma zpSqLinearGHCode_one_eq_range (p t₂ : ℕ) [Fact p.Prime] :
    zpSqLinearGHCode p 1 t₂ le_rfl = Set.range (zpSqOneLinearMap p t₂) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have h_carlet_eval : ∀ (a₀ a₁ : ZMod p) (d : Fin t₂ → ZMod p) (y : Fin t₂ → ZMod p) (j : Fin p),
      Coding.carletGrayMap p
          (((a₀.val : ZMod (p ^ 2)) + (a₁.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) +
            ∑ k : Fin t₂, liftMulP p (d k) * (y k).val) j =
        a₁ + (∑ k : Fin t₂, d k * y k) + (j.val : ZMod p) * a₀ := by
    intro a₀ a₁ d y j
    let S : ZMod p := a₁ + ∑ k : Fin t₂, d k * y k
    have hS_eq : ((a₀.val : ZMod (p ^ 2)) + (a₁.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) +
          (∑ k : Fin t₂, liftMulP p (d k) * (y k).val) =
        (a₀.val : ZMod (p ^ 2)) + (S.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
      have hterm : ∀ k : Fin t₂, liftMulP p (d k) * (y k).val =
          ((d k).val * (y k).val : ℕ) * (p : ZMod (p ^ 2)) := fun k ↦ by
        rw [liftMulP_apply]; push_cast; ring
      simp_rw [hterm, ← Finset.sum_mul]
      have hcast_sum : (((a₁.val + ∑ k : Fin t₂, (d k).val * (y k).val : ℕ) : ZMod p).val :
          ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) =
          ((a₁.val + ∑ k : Fin t₂, (d k).val * (y k).val : ℕ) : ZMod (p ^ 2)) *
            (p : ZMod (p ^ 2)) := by
        set N := a₁.val + ∑ k : Fin t₂, (d k).val * (y k).val
        rw [ZMod.val_natCast]
        have hdiv := Nat.div_add_mod N p
        conv_rhs => rw [← hdiv]
        push_cast
        have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
          have h := ZMod.natCast_self (p ^ 2); push_cast at h; simpa [sq] using h
        calc ((N % p : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))
            = (0 * (N / p : ℕ) : ZMod (p ^ 2)) + ((N % p : ℕ) : ZMod (p ^ 2)) * p := by ring
          _ = ((p : ZMod (p ^ 2)) * p) * (N / p : ℕ) + ((N % p : ℕ) : ZMod (p ^ 2)) * p := by
              rw [hp2]
          _ = ((p : ZMod (p ^ 2)) * (N / p : ℕ) + (N % p : ℕ)) * p := by ring
      have hS_cast : S = ((a₁.val + ∑ k : Fin t₂, (d k).val * (y k).val : ℕ) : ZMod p) := by
        simp only [S, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val]
      rw [hS_cast, hcast_sum]
      push_cast
      ring
    rw [hS_eq, Coding.carletGrayMap_add_mul_p, Pi.add_apply]
    have ha0_lt : a₀.val < p ^ 2 :=
      lt_trans (ZMod.val_lt _) (by rw [sq]; exact lt_mul_of_one_lt_right hp.pos hp.one_lt)
    rw [Coding.carletGrayMap_apply, Coding.pAryHigh_def, Coding.pAryLow_def,
      ZMod.val_natCast_of_lt ha0_lt, Nat.div_eq_of_lt (ZMod.val_lt _),
      Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.cast_zero, add_zero, ZMod.natCast_zmod_val]
    ring
  have hsum0 : ∀ f : Fin (1 - 1) → ZMod (p ^ 2), (∑ i : Fin (1 - 1), f i) = 0 := fun f ↦
    Finset.sum_eq_zero fun i _ ↦ Fin.elim0 (finCongr (Nat.sub_self 1) i)
  rw [zpSqLinearGHCode_eq_range]
  ext w
  simp only [Set.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨⟨c, d⟩, rfl⟩
    let a₀ : ZMod p := (Coding.pAryLow p (c 0) : ZMod p)
    let a₁ : ZMod p := (Coding.pAryHigh p (c 0) : ZMod p)
    refine ⟨(a₀, a₁, d), ?_⟩
    ext s
    obtain ⟨⟨col, j⟩, rfl⟩ := (zpSqLenEquiv p (zpSqAlpha2 p 1 t₂)).symm.surjective s
    simp only [zpSqOneLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Equiv.apply_symm_apply]
    rw [zpSqLenEquiv_symm_apply, Coding.mixedGrayMap_inr, zpSqComboHom_apply_snd, hsum0, add_zero]
    dsimp only
    have hc0 : c ⟨0, by omega⟩ =
        (a₀.val : ZMod (p ^ 2)) + (a₁.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
      have ha0_v : a₀.val = Coding.pAryLow p (c 0) :=
        ZMod.val_natCast_of_lt (by rw [Coding.pAryLow_def]; exact Nat.mod_lt _ hp.pos)
      have ha1_v : a₁.val = Coding.pAryHigh p (c 0) :=
        ZMod.val_natCast_of_lt (Coding.pAryHigh_lt hp.pos _)
      rw [ha0_v, ha1_v]
      exact (Coding.pAryLow_add_mul_p hp.pos _).symm
    rw [hc0]
    exact (h_carlet_eval a₀ a₁ d (zpSqColEquiv p 1 t₂ le_rfl col).2 j).symm
  · rintro ⟨⟨a₀, a₁, d⟩, rfl⟩
    refine ⟨(fun _ ↦ (a₀.val : ZMod (p ^ 2)) + (a₁.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)), d),
      ?_⟩
    ext s
    obtain ⟨⟨col, j⟩, rfl⟩ := (zpSqLenEquiv p (zpSqAlpha2 p 1 t₂)).symm.surjective s
    simp only [zpSqOneLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Equiv.apply_symm_apply]
    rw [zpSqLenEquiv_symm_apply, Coding.mixedGrayMap_inr, zpSqComboHom_apply_snd, hsum0, add_zero]
    exact h_carlet_eval a₀ a₁ d (zpSqColEquiv p 1 t₂ le_rfl col).2 j

/-- For every prime $p$ and $t_2 \ge 0$, `zpSqLinearGHCode p 1 t₂ le_rfl` is
$\mathbb{F}_p$-linear. -/
theorem isLinearCode_zpSqLinearGHCode_one (p t₂ : ℕ) [Fact p.Prime] :
    Coding.IsLinearCode (ZMod p) (zpSqLinearGHCode p 1 t₂ le_rfl) := by
  rw [zpSqLinearGHCode_one_eq_range, Coding.isLinearCode_def]
  exact ⟨LinearMap.range (zpSqOneLinearMap p t₂), rfl⟩

/-- Exact rank $r = t_2 + 2$ for `zpSqLinearGHCode p 1 t₂ le_rfl`. -/
theorem codeRank_zpSqLinearGHCode_one (p t₂ : ℕ) [Fact p.Prime] :
    Coding.codeRank (ZMod p) (zpSqLinearGHCode p 1 t₂ le_rfl) = t₂ + 2 := by
  rw [zpSqLinearGHCode_one_eq_range, Coding.codeRank_def, ← LinearMap.coe_range,
    Submodule.span_coe_eq_restrictScalars, Submodule.restrictScalars_self,
    LinearMap.finrank_range_of_inj (zpSqOneLinearMap_injective p t₂),
    Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  omega

/-- Exact kernel dimension $k = t_2 + 2$ for `zpSqLinearGHCode p 1 t₂ le_rfl`. -/
theorem codeKernelDim_zpSqLinearGHCode_one (p t₂ : ℕ) [Fact p.Prime] :
    Coding.codeKernelDim p (zpSqLinearGHCode p 1 t₂ le_rfl) = t₂ + 2 := by
  rw [← Coding.codeRank_eq_codeKernelDim_of_isLinearCode (isLinearCode_zpSqLinearGHCode_one p t₂),
    codeRank_zpSqLinearGHCode_one]

end ZpSqOneLinear

section ZpSqKernel

private lemma liftMulP_inj_local (p : ℕ) [Fact p.Prime] :
    Function.Injective (liftMulP p) := by
  have hp : p.Prime := Fact.out
  let f : ZMod p →+ ZMod (p ^ 2) :=
    { toFun := liftMulP p
      map_zero' := liftMulP_zero p
      map_add' := liftMulP_add }
  change Function.Injective f
  rw [injective_iff_map_eq_zero]
  intro u hu
  change liftMulP p u = 0 at hu
  rw [liftMulP_apply] at hu
  have hlt : p * u.val < p ^ 2 := by
    rw [sq]; exact Nat.mul_lt_mul_of_pos_left u.val_lt hp.pos
  have hcast : ((p * u.val : ℕ) : ZMod (p ^ 2)) = 0 := by push_cast; exact hu
  have hv := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero, ← mul_zero p] at hv
  exact ZMod.val_injective p
    ((Nat.eq_of_mul_eq_mul_left hp.pos hv).trans (ZMod.val_zero (n := p)).symm)

private lemma neg_carletGrayMap_eq_local {p : ℕ} [Fact p.Prime] (u : ZMod (p ^ 2)) :
    -Coding.carletGrayMap p u =
      Coding.carletGrayMap p
        (-u + if u.val % p = 0 then 0 else (p : ZMod (p ^ 2))) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hsum_zero : ((u.val + (-u).val : ℕ) : ZMod (p ^ 2)) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_neg_cancel]
  have hdvd : p ∣ Coding.pAryLow p u + Coding.pAryLow p (-u) := by
    have hdvd2 : p ^ 2 ∣ u.val + (-u).val :=
      (ZMod.natCast_eq_zero_iff (u.val + (-u).val) (p ^ 2)).mp hsum_zero
    have hdvd1 : p ∣ u.val + (-u).val :=
      dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hdvd2
    rw [Coding.pAryLow_def, Coding.pAryLow_def]
    exact Nat.dvd_iff_mod_eq_zero.mpr (by
      rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.dvd_iff_mod_eq_zero.mp hdvd1])
  have hadd := Coding.carletGrayMap_add u (-u)
  rw [add_neg_cancel, Coding.carletGrayMap_zero] at hadd
  by_cases hmod : u.val % p = 0
  · have hneg_mod : (-u).val % p = 0 := by
      rw [Coding.pAryLow_def, Coding.pAryLow_def, hmod, zero_add] at hdvd
      exact Nat.eq_zero_of_dvd_of_lt hdvd (Nat.mod_lt (-u).val hp.pos)
    have hnot : ¬ p ≤ Coding.pAryLow p u + Coding.pAryLow p (-u) := by
      rw [Coding.pAryLow_def, Coding.pAryLow_def, hmod, hneg_mod, add_zero]
      exact not_le.mpr hp.pos
    simp only [hnot, ↓reduceIte, hmod, add_zero] at hadd ⊢
    ext j
    have hj := congrFun hadd j
    simp only [Pi.zero_apply, Pi.add_apply, Pi.neg_apply, add_zero] at hj ⊢
    exact neg_eq_of_add_eq_zero_right hj.symm
  · have hpos : 0 < Coding.pAryLow p u + Coding.pAryLow p (-u) := by
      rw [Coding.pAryLow_def]
      exact Nat.add_pos_left (Nat.pos_of_ne_zero hmod) _
    have hle : p ≤ Coding.pAryLow p u + Coding.pAryLow p (-u) :=
      Nat.le_of_dvd hpos hdvd
    simp only [hle, ↓reduceIte, hmod] at hadd ⊢
    have h1 : -Coding.carletGrayMap p u = Coding.carletGrayMap p (-u) + fun _ ↦ 1 := by
      ext j
      have hj := congrFun hadd j
      simp only [Pi.zero_apply, Pi.add_apply, Pi.neg_apply] at hj ⊢
      exact neg_eq_of_add_eq_zero_right (by rw [← add_assoc]; exact hj.symm)
    have hval1 : ((1 : ZMod p).val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) := by
      rw [ZMod.val_one p]
      simp
    rw [h1, ← Coding.carletGrayMap_add_mul_p (-u) 1, hval1]

/-- Linear map giving the order-$p$ subgroup in the translation kernel of
`zpSqLinearGHCode p t₁ t₂ ht₁`: `(c₁, d) ↦ (col, j) ↦ c₁ 0 + ∑ c₁(i+1) xᵢ + ∑ dⱼ yⱼ`. -/
def zpSqOrderPMap (p t₁ t₂ : ℕ) [Fact p.Prime] (ht₁ : 1 ≤ t₁) :
    ((Fin t₁ → ZMod p) × (Fin t₂ → ZMod p)) →ₗ[ZMod p]
      (Fin (0 + p * zpSqAlpha2 p t₁ t₂) → ZMod p) where
  toFun cd s :=
    let col := (zpSqLenEquiv p (zpSqAlpha2 p t₁ t₂) s).1
    let xy := zpSqColEquiv p t₁ t₂ ht₁ col
    cd.1 ⟨0, by omega⟩ +
      (∑ i : Fin (t₁ - 1), cd.1 ⟨i.val + 1, by omega⟩ * ((xy.1 i).val : ZMod p)) +
      (∑ j : Fin t₂, cd.2 j * xy.2 j)
  map_add' u v := by
    ext s
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c v := by
    ext s
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum, mul_add]
    have hsum1 : (∑ i : Fin (t₁ - 1), c * v.1 ⟨i.val + 1, by omega⟩ *
        ((zpSqColEquiv p t₁ t₂ ht₁ (zpSqLenEquiv p (zpSqAlpha2 p t₁ t₂) s).1).1 i).val) =
        ∑ i : Fin (t₁ - 1), c * (v.1 ⟨i.val + 1, by omega⟩ *
          ((zpSqColEquiv p t₁ t₂ ht₁ (zpSqLenEquiv p (zpSqAlpha2 p t₁ t₂) s).1).1 i).val) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum2 : (∑ j : Fin t₂, c * v.2 j *
        (zpSqColEquiv p t₁ t₂ ht₁ (zpSqLenEquiv p (zpSqAlpha2 p t₁ t₂) s).1).2 j) =
        ∑ j : Fin t₂, c * (v.2 j *
          (zpSqColEquiv p t₁ t₂ ht₁ (zpSqLenEquiv p (zpSqAlpha2 p t₁ t₂) s).1).2 j) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum1, hsum2]

/-- The gray image of `(fun i ↦ liftMulP p (cd.1 i), cd.2)` under `zpSqComboHom` equals
`zpSqOrderPMap p t₁ t₂ ht₁ cd`. -/
theorem zpSqOrderPMap_eq_mixedGrayMap (p t₁ t₂ : ℕ) [Fact p.Prime] (ht₁ : 1 ≤ t₁)
    (cd : (Fin t₁ → ZMod p) × (Fin t₂ → ZMod p)) :
    zpSqOrderPMap p t₁ t₂ ht₁ cd =
      Coding.mixedGrayMap p 0 (zpSqAlpha2 p t₁ t₂)
        (zpSqComboHom p t₁ t₂ ht₁ (fun i ↦ liftMulP p (cd.1 i), cd.2)) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  ext s
  obtain ⟨⟨col, j⟩, rfl⟩ := (zpSqLenEquiv p (zpSqAlpha2 p t₁ t₂)).symm.surjective s
  simp only [zpSqOrderPMap, LinearMap.coe_mk, AddHom.coe_mk, Equiv.apply_symm_apply]
  rw [zpSqLenEquiv_symm_apply, Coding.mixedGrayMap_inr, zpSqComboHom_apply_snd]
  let xy := zpSqColEquiv p t₁ t₂ ht₁ col
  let N : ℕ := (cd.1 ⟨0, by omega⟩).val +
    (∑ i : Fin (t₁ - 1), (cd.1 ⟨i.val + 1, by omega⟩).val * (xy.1 i).val) +
    (∑ j : Fin t₂, (cd.2 j).val * (xy.2 j).val)
  have hmul : liftMulP p (cd.1 ⟨0, by omega⟩) +
      (∑ i : Fin (t₁ - 1), liftMulP p (cd.1 ⟨i.val + 1, by omega⟩) * xy.1 i) +
      (∑ j : Fin t₂, liftMulP p (cd.2 j) * (xy.2 j).val) =
      ((N * p : ℕ) : ZMod (p ^ 2)) := by
    have hs1 : (∑ i : Fin (t₁ - 1), liftMulP p (cd.1 ⟨i.val + 1, by omega⟩) * xy.1 i) =
        (p : ZMod (p ^ 2)) *
          ∑ i : Fin (t₁ - 1), ((cd.1 ⟨i.val + 1, by omega⟩).val : ZMod (p ^ 2)) * xy.1 i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [liftMulP_apply]; ring
    have hs2 : (∑ j : Fin t₂, liftMulP p (cd.2 j) * (xy.2 j).val) =
        (p : ZMod (p ^ 2)) * ∑ j : Fin t₂, ((cd.2 j).val : ZMod (p ^ 2)) * (xy.2 j).val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [liftMulP_apply]; ring
    rw [liftMulP_apply, hs1, hs2]
    dsimp only [N]
    push_cast
    simp only [ZMod.natCast_zmod_val]
    ring
  have hx : cd.1 ⟨0, by omega⟩ +
      (∑ i : Fin (t₁ - 1), cd.1 ⟨i.val + 1, by omega⟩ * ((xy.1 i).val : ZMod p)) +
      (∑ j : Fin t₂, cd.2 j * xy.2 j) =
      (((liftMulP p (cd.1 ⟨0, by omega⟩) +
        (∑ i : Fin (t₁ - 1), liftMulP p (cd.1 ⟨i.val + 1, by omega⟩) * xy.1 i) +
        (∑ j : Fin t₂, liftMulP p (cd.2 j) * (xy.2 j).val)).val / p : ℕ) : ZMod p) := by
    have hdiv : ((N * p : ℕ) : ZMod (p ^ 2)).val / p = N % p := by
      rw [ZMod.val_natCast, sq, Nat.mul_mod_mul_right, Nat.mul_div_left _ hp.pos]
    rw [hmul, hdiv, ZMod.natCast_mod]
    simp only [N, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val]
  have hmod0 : (liftMulP p (cd.1 ⟨0, by omega⟩) +
      (∑ i : Fin (t₁ - 1), liftMulP p (cd.1 ⟨i.val + 1, by omega⟩) * xy.1 i) +
      (∑ j : Fin t₂, liftMulP p (cd.2 j) * (xy.2 j).val)).val % p = 0 := by
    rw [hmul, ZMod.val_natCast]
    have hdvd : p ∣ (N * p) % (p ^ 2) := by
      have : p ∣ p ^ 2 := dvd_pow_self p (by decide : 2 ≠ 0)
      exact Nat.dvd_mod_iff this |>.mpr (dvd_mul_left p N)
    exact Nat.mod_eq_zero_of_dvd hdvd
  rw [Coding.carletGrayMap_apply, Coding.pAryHigh_def, Coding.pAryLow_def, hmod0]
  simp only [Nat.cast_zero, mul_zero, zero_add]
  exact hx

/-- Entry formula for `zpSqOrderPMap p t₁ t₂ ht₁`. -/
theorem zpSqOrderPMap_apply (p t₁ t₂ : ℕ) [Fact p.Prime] (ht₁ : 1 ≤ t₁)
    (cd : (Fin t₁ → ZMod p) × (Fin t₂ → ZMod p))
    (col : Fin (zpSqAlpha2 p t₁ t₂)) (j : Fin p) :
    zpSqOrderPMap p t₁ t₂ ht₁ cd ((zpSqLenEquiv p (zpSqAlpha2 p t₁ t₂)).symm (col, j)) =
      cd.1 ⟨0, by omega⟩ +
        (∑ i : Fin (t₁ - 1), cd.1 ⟨i.val + 1, by omega⟩ *
          (((zpSqColEquiv p t₁ t₂ ht₁ col).1 i).val : ZMod p)) +
        (∑ r : Fin t₂, cd.2 r * (zpSqColEquiv p t₁ t₂ ht₁ col).2 r) := by
  simp only [zpSqOrderPMap, LinearMap.coe_mk, AddHom.coe_mk, Equiv.apply_symm_apply]

/-- Every codeword in the range of `zpSqOrderPMap p t₁ t₂ ht₁` belongs to
`zpSqLinearGHCode p t₁ t₂ ht₁`. -/
theorem zpSqOrderPMap_mem (p t₁ t₂ : ℕ) [Fact p.Prime] (ht₁ : 1 ≤ t₁)
    (cd : (Fin t₁ → ZMod p) × (Fin t₂ → ZMod p)) :
    zpSqOrderPMap p t₁ t₂ ht₁ cd ∈ zpSqLinearGHCode p t₁ t₂ ht₁ := by
  rw [zpSqOrderPMap_eq_mixedGrayMap, zpSqLinearGHCode_eq_range]
  exact ⟨_, rfl⟩

private lemma zpSqOrderPMap_injective (p t₁ t₂ : ℕ) [Fact p.Prime] (ht₁ : 1 ≤ t₁) :
    Function.Injective (zpSqOrderPMap p t₁ t₂ ht₁) := by
  intro u v h
  rw [zpSqOrderPMap_eq_mixedGrayMap, zpSqOrderPMap_eq_mixedGrayMap] at h
  have h1 := Coding.mixedGrayMap_injective p _ _ h
  have h2 := zpSqComboHom_injective p t₁ t₂ ht₁ h1
  ext i
  · exact liftMulP_inj_local p (congrFun (congrArg Prod.fst h2) i)
  · exact congrFun (congrArg Prod.snd h2) i

/-- Every entry of `zpSqComboHom p t₁ t₂ ht₁ (fun i ↦ liftMulP p (cd.1 i), cd.2)` is divisible
by `p`. -/
theorem zpSqComboHom_orderP_snd_mod (p t₁ t₂ : ℕ) [Fact p.Prime] (ht₁ : 1 ≤ t₁)
    (cd : (Fin t₁ → ZMod p) × (Fin t₂ → ZMod p)) :
    ∀ col : Fin (zpSqAlpha2 p t₁ t₂),
      ((zpSqComboHom p t₁ t₂ ht₁ (fun i ↦ liftMulP p (cd.1 i), cd.2)).2 col).val % p = 0 := by
  intro col
  refine (mem_mul_p_iff_mod_eq_zero _).mp ⟨(cd.1 ⟨0, by omega⟩).val +
    (∑ i : Fin (t₁ - 1), ((cd.1 ⟨i.val + 1, by omega⟩).val : ZMod (p ^ 2)) *
      (zpSqColEquiv p t₁ t₂ ht₁ col).1 i) +
    (∑ j : Fin t₂, ((cd.2 j).val : ZMod (p ^ 2)) *
      (((zpSqColEquiv p t₁ t₂ ht₁ col).2 j).val : ZMod (p ^ 2))), ?_⟩
  rw [zpSqComboHom_apply_snd]
  dsimp only
  rw [liftMulP_apply]
  have hs1 : (∑ i : Fin (t₁ - 1), liftMulP p (cd.1 ⟨i.val + 1, by omega⟩) *
      (zpSqColEquiv p t₁ t₂ ht₁ col).1 i) =
      (p : ZMod (p ^ 2)) * ∑ i : Fin (t₁ - 1),
        ((cd.1 ⟨i.val + 1, by omega⟩).val : ZMod (p ^ 2)) *
          (zpSqColEquiv p t₁ t₂ ht₁ col).1 i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [liftMulP_apply]; ring
  have hs2 : (∑ j : Fin t₂, liftMulP p (cd.2 j) * ((zpSqColEquiv p t₁ t₂ ht₁ col).2 j).val) =
      (p : ZMod (p ^ 2)) * ∑ j : Fin t₂,
        ((cd.2 j).val : ZMod (p ^ 2)) *
          (((zpSqColEquiv p t₁ t₂ ht₁ col).2 j).val : ZMod (p ^ 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [liftMulP_apply]; ring
  rw [hs1, hs2]
  ring

private lemma range_zpSqOrderPMap_le_kernel (p t₁ t₂ : ℕ) [Fact p.Prime] (ht₁ : 1 ≤ t₁) :
    LinearMap.range (zpSqOrderPMap p t₁ t₂ ht₁) ≤
      Coding.zmodCodeKernelSubmodule p (zpSqLinearGHCode p t₁ t₂ ht₁) := by
  rintro _ ⟨cd, rfl⟩
  rw [Coding.mem_zmodCodeKernelSubmodule_iff, Coding.mem_codeKernel_iff_forall]
  have hadd_code : ∀ (cd' : (Fin t₁ → ZMod p) × (Fin t₂ → ZMod p)) {y},
      y ∈ zpSqLinearGHCode p t₁ t₂ ht₁ →
      zpSqOrderPMap p t₁ t₂ ht₁ cd' + y ∈ zpSqLinearGHCode p t₁ t₂ ht₁ := by
    intro cd' y hy
    rw [zpSqLinearGHCode_eq_range] at hy ⊢
    rcases hy with ⟨ab, rfl⟩
    rw [zpSqOrderPMap_eq_mixedGrayMap]
    change Coding.mixedGrayMap p 0 _ _ + Coding.mixedGrayMap p 0 _ _ ∈ _
    rw [← mixedGrayMap_add_of_snd_mod_zero (zpSqComboHom_orderP_snd_mod p t₁ t₂ ht₁ cd'),
      ← map_add]
    exact ⟨_, rfl⟩
  refine ⟨fun y hy ↦ hadd_code cd hy, fun y hy ↦ ?_⟩
  rw [← map_neg (zpSqOrderPMap p t₁ t₂ ht₁) cd]
  exact hadd_code (-cd) hy

private lemma neg_mixedGrayMap_zero_left {p α₂ : ℕ} [Fact p.Prime] (v : MixedWord p 0 α₂) :
    -Coding.mixedGrayMap p 0 α₂ v =
      Coding.mixedGrayMap p 0 α₂
        (0, fun k ↦ -v.2 k + if (v.2 k).val % p = 0 then 0 else (p : ZMod (p ^ 2))) := by
  ext idx
  obtain ⟨x, rfl⟩ := (Coding.mixedGrayIndexEquiv p 0 α₂).surjective idx
  rcases x with i | ⟨k, j⟩
  · exact Fin.elim0 i
  · simp only [Pi.neg_apply, Coding.mixedGrayMap_inr]
    exact congrFun (neg_carletGrayMap_eq_local (v.2 k)) j

private lemma mem_codeKernel_zpSqLinearGHCode_iff (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁)
    (x : Fin (0 + p * zpSqAlpha2 p t₁ t₂) → ZMod p) :
    x ∈ Coding.codeKernel (zpSqLinearGHCode p t₁ t₂ (by omega)) ↔
      x ∈ Set.range (zpSqOrderPMap p t₁ t₂ (by omega)) := by
  have hp_prime : p.Prime := Fact.out
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp_prime.ne_zero⟩
  refine ⟨fun hx ↦ ?_, fun hx ↦
    Coding.mem_zmodCodeKernelSubmodule_iff.mp
      (range_zpSqOrderPMap_le_kernel p t₁ t₂ (by omega) hx)⟩
  have hzero : (0 : Fin (0 + p * zpSqAlpha2 p t₁ t₂) → ZMod p) ∈
      zpSqLinearGHCode p t₁ t₂ (by omega) := by
    rw [zpSqLinearGHCode_eq_range]
    exact ⟨0, by simp [Coding.mixedGrayMap_zero]⟩
  have hx_mem := Coding.codeKernel_subset_self hzero hx
  have hneg_mem := Coding.codeKernel_subset_self hzero (Coding.neg_mem_codeKernel hx)
  rw [zpSqLinearGHCode_eq_range] at hx_mem hneg_mem
  rcases hx_mem with ⟨⟨c, d⟩, hx_eq⟩
  rcases hneg_mem with ⟨⟨c₀, d₀⟩, hz_eq⟩
  let v := zpSqComboHom p t₁ t₂ (by omega) (c, d)
  let z := zpSqComboHom p t₁ t₂ (by omega) (c₀, d₀)
  have hzv_eq : z + v = zpSqComboHom p t₁ t₂ (by omega) (c₀ + c, d₀ + d) := (map_add _ _ _).symm
  have hz_val :
      z = (0, fun k ↦ -v.2 k + if (v.2 k).val % p = 0 then 0 else (p : ZMod (p ^ 2))) := by
    apply Coding.mixedGrayMap_injective p 0 _
    dsimp only [z]
    simp only [Function.comp_apply] at hz_eq hx_eq
    rw [hz_eq, ← hx_eq, neg_mixedGrayMap_zero_left v]
  have hzv_snd : ∀ col : Fin (zpSqAlpha2 p t₁ t₂),
      (zpSqComboHom p t₁ t₂ (by omega) (c₀ + c, d₀ + d)).2 col =
        if (v.2 col).val % p = 0 then 0 else (p : ZMod (p ^ 2)) := by
    intro col
    rw [← hzv_eq, Prod.snd_add, Pi.add_apply, hz_val]
    simp
  have hc'_mod : ∀ i : Fin (t₁ - 1), (c ⟨i.val + 1, by omega⟩).val % p = 0 := by
    intro i
    by_contra hne
    have h0_mod : ((c₀ + c) ⟨0, by omega⟩).val % p = 0 := by
      let col₀ := (zpSqColEquiv p t₁ t₂ (by omega)).symm (0, 0)
      have h0 := hzv_snd col₀
      rw [zpSqComboHom_apply_snd, Equiv.apply_symm_apply] at h0
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, ZMod.val_zero, Nat.cast_zero,
        add_zero] at h0
      rw [h0]
      split_ifs
      · simp
      · exact (mem_mul_p_iff_mod_eq_zero (p : ZMod (p ^ 2))).mp ⟨1, by ring⟩
    have hi_mod : ((c₀ + c) ⟨i.val + 1, by omega⟩).val % p = 0 := by
      let col₁ := (zpSqColEquiv p t₁ t₂ (by omega)).symm (Pi.single i 1, 0)
      have h1 := hzv_snd col₁
      rw [zpSqComboHom_apply_snd, Equiv.apply_symm_apply] at h1
      simp only [Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, mul_zero, Finset.sum_const_zero,
        add_zero] at h1
      rw [Finset.sum_eq_single i] at h1
      · simp only [Pi.single_eq_same, mul_one] at h1
        have hadd_mod : (((c₀ + c) ⟨0, by omega⟩ + (c₀ + c) ⟨i.val + 1, by omega⟩).val) % p =
            0 := by
          rw [h1]
          split_ifs
          · simp
          · exact (mem_mul_p_iff_mod_eq_zero (p : ZMod (p ^ 2))).mp ⟨1, by ring⟩
        obtain ⟨r₀, hr₀⟩ := (mem_mul_p_iff_mod_eq_zero _).mpr h0_mod
        obtain ⟨rsum, hrsum⟩ := (mem_mul_p_iff_mod_eq_zero _).mpr hadd_mod
        refine (mem_mul_p_iff_mod_eq_zero _).mp ⟨rsum - r₀, ?_⟩
        calc (c₀ + c) ⟨i.val + 1, by omega⟩
            = ((c₀ + c) ⟨0, by omega⟩ + (c₀ + c) ⟨i.val + 1, by omega⟩) -
                (c₀ + c) ⟨0, by omega⟩ := by ring
          _ = (p : ZMod (p ^ 2)) * rsum - (p : ZMod (p ^ 2)) * r₀ := by rw [hrsum, hr₀]
          _ = (p : ZMod (p ^ 2)) * (rsum - r₀) := by ring
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    obtain ⟨y₀, hy₀⟩ := (mem_mul_p_iff_mod_eq_zero _).mpr h0_mod
    obtain ⟨y₁, hy₁⟩ := (mem_mul_p_iff_mod_eq_zero _).mpr hi_mod
    have hval_eval : ∀ a : ZMod (p ^ 2),
        (if ((c ⟨0, by omega⟩ + c ⟨i.val + 1, by omega⟩ * a).val % p = 0)
          then (0 : ZMod (p ^ 2)) else p) =
          (p : ZMod (p ^ 2)) * (y₀ + y₁ * a) := by
      intro a
      let col := (zpSqColEquiv p t₁ t₂ (by omega)).symm (Pi.single i a, 0)
      have hv : v.2 col = c ⟨0, by omega⟩ + c ⟨i.val + 1, by omega⟩ * a := by
        dsimp only [v]
        rw [zpSqComboHom_apply_snd, Equiv.apply_symm_apply]
        simp only [Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, mul_zero, Finset.sum_const_zero,
          add_zero]
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hzv := hzv_snd col
      rw [hv, zpSqComboHom_apply_snd, Equiv.apply_symm_apply] at hzv
      simp only [Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, mul_zero, Finset.sum_const_zero,
        add_zero] at hzv
      rw [Finset.sum_eq_single i] at hzv
      · simp only [Pi.single_eq_same] at hzv
        rw [← hzv, hy₀, hy₁]; ring
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    let c0p : ZMod p := (c ⟨0, by omega⟩).val
    let cip : ZMod p := (c ⟨i.val + 1, by omega⟩).val
    have hcip : cip ≠ 0 := by
      intro h0
      apply hne
      have hv := congrArg ZMod.val h0
      dsimp only [cip] at hv
      rwa [ZMod.val_natCast, ZMod.val_zero] at hv
    let a₀p : ZMod p := -c0p * cip⁻¹
    have hdvd : p ∣ p ^ 2 := dvd_pow_self p (by decide : 2 ≠ 0)
    have hcast_eq : ∀ a : ZMod (p ^ 2),
        ((c ⟨0, by omega⟩ + c ⟨i.val + 1, by omega⟩ * a).val % p = 0) ↔
          ZMod.castHom hdvd (ZMod p) a = a₀p := by
      intro a
      have hp_mod : ∀ z : ZMod (p ^ 2), z.val % p = 0 ↔ ZMod.castHom hdvd (ZMod p) z = 0 :=
        fun z ↦ by
          have hz : ZMod.castHom hdvd (ZMod p) z = (z.val : ZMod p) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val z, map_natCast]
          rw [hz]
          constructor
          · intro h; rw [← ZMod.natCast_mod, h, Nat.cast_zero]
          · intro h
            have hv := congrArg ZMod.val h
            rwa [ZMod.val_natCast, ZMod.val_zero] at hv
      rw [hp_mod, map_add, map_mul]
      have hc0_eq : ZMod.castHom hdvd (ZMod p) (c ⟨0, by omega⟩) = c0p := by
        conv_lhs => rw [← ZMod.natCast_zmod_val (c ⟨0, by omega⟩), map_natCast]
      have hci_eq : ZMod.castHom hdvd (ZMod p) (c ⟨i.val + 1, by omega⟩) = cip := by
        conv_lhs => rw [← ZMod.natCast_zmod_val (c ⟨i.val + 1, by omega⟩), map_natCast]
      rw [hc0_eq, hci_eq]
      constructor
      · intro h
        calc ZMod.castHom hdvd (ZMod p) a
            = cip⁻¹ * (cip * ZMod.castHom hdvd (ZMod p) a) := by
              rw [← mul_assoc, inv_mul_cancel₀ hcip, one_mul]
          _ = cip⁻¹ * (-c0p) := by rw [← eq_neg_of_add_eq_zero_right h]
          _ = a₀p := by simp [a₀p, mul_comm]
      · intro h
        rw [h]
        simp only [a₀p]
        calc c0p + cip * (-c0p * cip⁻¹) = c0p - c0p * (cip * cip⁻¹) := by ring
          _ = 0 := by rw [mul_inv_cancel₀ hcip]; ring
    let a₀ : ZMod (p ^ 2) := (a₀p.val : ℕ)
    have hcast0 : ZMod.castHom hdvd (ZMod p) a₀ = a₀p := by
      simp [a₀]
    have h1_ne : (1 : ZMod p) ≠ 0 := one_ne_zero
    have h2_ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hv : (2 : ZMod p).val = 2 := by
        rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) from rfl,
          ZMod.val_natCast_of_lt (show 2 < p by omega)]
      rw [h0, ZMod.val_zero] at hv
      omega
    have ha0 := hval_eval a₀
    have ha1 := hval_eval (a₀ + 1)
    have ha2 := hval_eval (a₀ + 2)
    split_ifs at ha0 with hc0_if
    · split_ifs at ha1 with hc1_if
      · exfalso; apply h1_ne
        have heq := (hcast_eq (a₀ + 1)).mp hc1_if
        rw [map_add, hcast0, map_one] at heq
        calc (1 : ZMod p) = (a₀p + 1) - a₀p := by ring
          _ = 0 := by rw [heq, sub_self]
      · split_ifs at ha2 with hc2_if
        · exfalso; apply h2_ne
          have heq := (hcast_eq (a₀ + 2)).mp hc2_if
          rw [map_add, hcast0, map_ofNat] at heq
          calc (2 : ZMod p) = (a₀p + 2) - a₀p := by ring
            _ = 0 := by rw [heq, sub_self]
        · have hpy1 : (p : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) * y₁ := by
            calc (p : ZMod (p ^ 2))
                = (p : ZMod (p ^ 2)) * (y₀ + y₁ * (a₀ + 1)) -
                    (p : ZMod (p ^ 2)) * (y₀ + y₁ * a₀) := by rw [← ha1, ← ha0, sub_zero]
              _ = (p : ZMod (p ^ 2)) * y₁ := by ring
          have hpy0 : (0 : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) * y₁ := by
            calc (0 : ZMod (p ^ 2))
                = (p : ZMod (p ^ 2)) * (y₀ + y₁ * (a₀ + 2)) -
                    (p : ZMod (p ^ 2)) * (y₀ + y₁ * (a₀ + 1)) := by rw [← ha2, ← ha1, sub_self]
              _ = (p : ZMod (p ^ 2)) * y₁ := by ring
          have hp0 : (p : ZMod (p ^ 2)) = 0 := hpy1.trans hpy0.symm
          have hlt : p < p ^ 2 := by
            rw [sq]; exact lt_mul_of_one_lt_right hp_prime.pos hp_prime.one_lt
          have hv := congrArg ZMod.val hp0
          rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
          exact hp_prime.ne_zero hv
    · exact hc0_if ((hcast_eq a₀).mpr hcast0)
  have hc0_mod : (c ⟨0, by omega⟩).val % p = 0 := by
    by_contra hc0_nmod
    let eIdx0 : Fin (t₁ - 1) := ⟨0, by omega⟩
    obtain ⟨e₁, he₁⟩ := (mem_mul_p_iff_mod_eq_zero _).mpr (hc'_mod eIdx0)
    let w := zpSqComboHom p t₁ t₂ (by omega) (Pi.single ⟨1, by omega⟩ 1, 0)
    have hw_mem : Coding.mixedGrayMap p 0 (zpSqAlpha2 p t₁ t₂) w ∈
        zpSqLinearGHCode p t₁ t₂ (by omega) := by
      rw [zpSqLinearGHCode_eq_range]; exact ⟨_, rfl⟩
    have hsum_mem : x + Coding.mixedGrayMap p 0 (zpSqAlpha2 p t₁ t₂) w ∈
        zpSqLinearGHCode p t₁ t₂ (by omega) :=
      (Coding.mem_codeKernel_iff_forall.mp hx).1 _ hw_mem
    rw [zpSqLinearGHCode_eq_range] at hsum_mem
    rcases hsum_mem with ⟨⟨c'', d''⟩, hsum_eq⟩
    let w'' := zpSqComboHom p t₁ t₂ (by omega) (c'', d'')
    have hcarry : ∀ a : ZMod (p ^ 2),
        w''.2 ((zpSqColEquiv p t₁ t₂ (by omega)).symm (Pi.single eIdx0 a, 0)) =
          (c ⟨0, by omega⟩ + (p : ZMod (p ^ 2)) * e₁ * a) + a -
            (p : ZMod (p ^ 2)) * Coding.pAryCarry p
              (c ⟨0, by omega⟩ + (p : ZMod (p ^ 2)) * e₁ * a) a := by
      intro a
      let col := (zpSqColEquiv p t₁ t₂ (by omega)).symm (Pi.single eIdx0 a, 0)
      have hv_col : v.2 col = c ⟨0, by omega⟩ + (p : ZMod (p ^ 2)) * e₁ * a := by
        dsimp only [v, col]
        rw [zpSqComboHom_apply_snd, Equiv.apply_symm_apply]
        simp only [Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, mul_zero, Finset.sum_const_zero,
          add_zero]
        rw [Finset.sum_eq_single eIdx0]
        · rw [Pi.single_eq_same, show (⟨eIdx0.val + 1, by omega⟩ : Fin t₁) = ⟨1, by omega⟩ from
            Fin.ext rfl, he₁]
        · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        · intro hi; exact absurd (Finset.mem_univ eIdx0) hi
      have hw_col : w.2 col = a := by
        dsimp only [w, col]
        rw [zpSqComboHom_apply_snd, Equiv.apply_symm_apply]
        simp only [Pi.zero_apply, liftMulP_zero, ZMod.val_zero, Nat.cast_zero, mul_zero,
          Finset.sum_const_zero, add_zero]
        have h00 : (Pi.single (M := fun _ : Fin t₁ ↦ ZMod (p ^ 2)) ⟨1, by omega⟩ 1)
            ⟨0, by omega⟩ = 0 :=
          Pi.single_eq_of_ne (M := fun _ : Fin t₁ ↦ ZMod (p ^ 2))
            (by intro h; simp [Fin.ext_iff] at h) 1
        rw [h00, zero_add, Finset.sum_eq_single eIdx0]
        · rw [show (⟨eIdx0.val + 1, by omega⟩ : Fin t₁) = ⟨1, by omega⟩ from Fin.ext rfl,
            Pi.single_eq_same, Pi.single_eq_same, one_mul]
        · intro k _ hk
          have hk2 : (Pi.single (M := fun _ : Fin (t₁ - 1) ↦ ZMod (p ^ 2)) eIdx0 a) k = 0 :=
            Pi.single_eq_of_ne (M := fun _ : Fin (t₁ - 1) ↦ ZMod (p ^ 2)) hk a
          rw [hk2, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ eIdx0) hi
      have hgray : Coding.carletGrayMap p (w''.2 col) =
          Coding.carletGrayMap p (v.2 col) + Coding.carletGrayMap p (w.2 col) := by
        ext j
        let s := (zpSqLenEquiv p (zpSqAlpha2 p t₁ t₂)).symm (col, j)
        have hpt := congrFun hsum_eq s
        simp only [Function.comp_apply, Pi.add_apply] at hpt
        have hs' : s = Coding.mixedGrayIndexEquiv p 0 (zpSqAlpha2 p t₁ t₂) (Sum.inr (col, j)) :=
          zpSqLenEquiv_symm_apply p (zpSqAlpha2 p t₁ t₂) (col, j)
        rw [hs', ← hx_eq] at hpt
        simp only [Function.comp_apply, Coding.mixedGrayMap_inr] at hpt
        dsimp only [v, w'']
        rw [Pi.add_apply]
        exact hpt
      rw [Coding.carletGrayMap_add_eq_sub_carry] at hgray
      have hinj := Coding.carletGrayMap_injective p hgray
      rwa [hv_col, hw_col] at hinj
    have hlow_eq : ∀ a : ZMod (p ^ 2),
        Coding.pAryLow p (c ⟨0, by omega⟩ + (p : ZMod (p ^ 2)) * e₁ * a) =
          Coding.pAryLow p (c ⟨0, by omega⟩) := by
      intro a
      rw [Coding.pAryLow_def, Coding.pAryLow_def]
      have hmul : ((p : ZMod (p ^ 2)) * e₁ * a).val % p = 0 :=
        (mem_mul_p_iff_mod_eq_zero _).mp ⟨e₁ * a, by ring⟩
      have hval : (c ⟨0, by omega⟩ + (p : ZMod (p ^ 2)) * e₁ * a).val =
          ((c ⟨0, by omega⟩).val + ((p : ZMod (p ^ 2)) * e₁ * a).val) % p ^ 2 := by
        rw [ZMod.val_add]
      rw [hval, Nat.mod_mod_of_dvd _ (dvd_pow_self p (by decide : 2 ≠ 0)), Nat.add_mod, hmul,
        add_zero, Nat.mod_mod]
    have hp_carry : ∀ u v' : ZMod (p ^ 2),
        (p : ZMod (p ^ 2)) * Coding.pAryCarry p u v' =
          if p ≤ Coding.pAryLow p u + Coding.pAryLow p v' then (p : ZMod (p ^ 2)) else 0 := by
      intro u v'
      have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
        have h := ZMod.natCast_self (p ^ 2); push_cast at h; simpa [sq] using h
      simp only [Coding.pAryCarry_def]
      split_ifs <;> push_cast <;> simp [mul_add, hp2]
    have hw_eval : ∀ a : ZMod (p ^ 2),
        w''.2 ((zpSqColEquiv p t₁ t₂ (by omega)).symm (Pi.single eIdx0 a, 0)) =
          c'' ⟨0, by omega⟩ + c'' ⟨1, by omega⟩ * a := by
      intro a
      dsimp only [w'']
      rw [zpSqComboHom_apply_snd, Equiv.apply_symm_apply]
      simp only [Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, mul_zero, Finset.sum_const_zero,
        add_zero]
      rw [Finset.sum_eq_single eIdx0]
      · rw [Pi.single_eq_same, show (⟨eIdx0.val + 1, by omega⟩ : Fin t₁) = ⟨1, by omega⟩ from
          Fin.ext rfl]
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro hi; exact absurd (Finset.mem_univ eIdx0) hi
    have hc''0 : c'' ⟨0, by omega⟩ = c ⟨0, by omega⟩ := by
      have h0 := hcarry 0
      rw [hw_eval, mul_zero, add_zero, add_zero, hp_carry, hlow_eq, Coding.pAryLow_zero,
        add_zero] at h0
      have hnot : ¬ p ≤ Coding.pAryLow p (c ⟨0, by omega⟩) :=
        not_le.mpr (Coding.pAryLow_lt hp_prime.pos _)
      simpa [hnot] using h0
    have hdiff_eq : ∀ a : ZMod (p ^ 2),
        (c'' ⟨1, by omega⟩ - (p : ZMod (p ^ 2)) * e₁ - 1) * a =
          -(if p ≤ Coding.pAryLow p (c ⟨0, by omega⟩) + Coding.pAryLow p a
            then (p : ZMod (p ^ 2)) else 0) := by
      intro a
      have h := hcarry a
      rw [hw_eval, hc''0, hp_carry, hlow_eq] at h
      calc (c'' ⟨1, by omega⟩ - (p : ZMod (p ^ 2)) * e₁ - 1) * a
          = (c ⟨0, by omega⟩ + c'' ⟨1, by omega⟩ * a) -
              ((c ⟨0, by omega⟩ + (p : ZMod (p ^ 2)) * e₁ * a) + a) := by ring
        _ = -if p ≤ Coding.pAryLow p (c ⟨0, by omega⟩) + Coding.pAryLow p a
            then (p : ZMod (p ^ 2)) else 0 := by rw [h]; ring
    set r := Coding.pAryLow p (c ⟨0, by omega⟩)
    have hr_pos : 1 ≤ r := by
      have hr0 : r ≠ 0 := by dsimp [r]; rw [Coding.pAryLow_def]; exact hc0_nmod
      omega
    have hr_lt : r < p := Coding.pAryLow_lt hp_prime.pos _
    have hlt2 : p < p ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right hp_prime.pos hp_prime.one_lt
    have hp_ne0 : (p : ZMod (p ^ 2)) ≠ 0 := by
      intro h0; have hv := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt hlt2, ZMod.val_zero] at hv; exact hp_prime.ne_zero hv
    have h1_lt2 : 1 < p ^ 2 := lt_trans hp_prime.one_lt hlt2
    have h1_low : Coding.pAryLow p (1 : ZMod (p ^ 2)) = 1 := by
      rw [Coding.pAryLow_def, ← Nat.cast_one, ZMod.val_natCast_of_lt h1_lt2,
        Nat.mod_eq_of_lt hp_prime.one_lt]
    by_cases hr1 : r + 1 < p
    · have h1 := hdiff_eq 1
      rw [mul_one, h1_low] at h1
      split_ifs at h1 with hle
      · omega
      · rw [neg_zero] at h1
        have hpr_lt : p - r < p := by omega
        have hpr_lt2 : p - r < p ^ 2 := lt_trans hpr_lt hlt2
        have hm := hdiff_eq ((p - r : ℕ) : ZMod (p ^ 2))
        have hm_low : Coding.pAryLow p ((p - r : ℕ) : ZMod (p ^ 2)) = p - r := by
          rw [Coding.pAryLow_def, ZMod.val_natCast_of_lt hpr_lt2, Nat.mod_eq_of_lt hpr_lt]
        rw [h1, zero_mul, hm_low] at hm
        split_ifs at hm with hle2
        · exact hp_ne0 (neg_eq_zero.mp hm.symm)
        · omega
    · have hr_eq : r = p - 1 := by omega
      have h1 := hdiff_eq 1
      rw [mul_one, h1_low] at h1
      split_ifs at h1 with hle1
      · have h2_lt2 : 2 < p ^ 2 := lt_trans (by omega) hlt2
        have h2_low : Coding.pAryLow p (2 : ZMod (p ^ 2)) = 2 := by
          rw [Coding.pAryLow_def,
            show (2 : ZMod (p ^ 2)) = ((2 : ℕ) : ZMod (p ^ 2)) from rfl,
            ZMod.val_natCast_of_lt h2_lt2, Nat.mod_eq_of_lt (by omega)]
        have h2 := hdiff_eq 2
        rw [h1, h2_low] at h2
        split_ifs at h2 with hle2
        · have hpeq : (p : ZMod (p ^ 2)) = 0 := by
            calc (p : ZMod (p ^ 2)) = (-(p : ZMod (p ^ 2))) - (-(p : ZMod (p ^ 2)) * 2) := by ring
              _ = -(p : ZMod (p ^ 2)) - -(p : ZMod (p ^ 2)) := by rw [h2]
              _ = 0 := sub_self _
          exact hp_ne0 hpeq
        · omega
      · omega
  have hc_mod : ∀ i : Fin t₁, (c i).val % p = 0 := by
    intro i
    by_cases hi0 : i.val = 0
    · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]; exact hc0_mod
    · have := hc'_mod ⟨i.val - 1, by omega⟩
      rwa [show (⟨(⟨i.val - 1, by omega⟩ : Fin (t₁ - 1)).val + 1, by omega⟩ : Fin t₁) = i from
        Fin.ext (by simp; omega)] at this
  refine ⟨(fun i ↦ (Coding.pAryHigh p (c i) : ZMod p), d), ?_⟩
  rw [zpSqOrderPMap_eq_mixedGrayMap, ← hx_eq]
  congr 2
  ext i
  · dsimp only
    rw [liftMulP_apply, ZMod.val_natCast_of_lt (Coding.pAryHigh_lt hp_prime.pos _)]
    have hlow0 : Coding.pAryLow p (c i) = 0 := by rw [Coding.pAryLow_def]; exact hc_mod i
    have hd := Coding.pAryLow_add_mul_p hp_prime.pos (c i)
    rw [hlow0, Nat.cast_zero, zero_add] at hd
    rw [mul_comm]
    exact hd
  · rfl

/-- Exact kernel dimension $k = t_1 + t_2$ for `zpSqLinearGHCode p t₁ t₂` whenever
$p \ge 3$ prime and $t_1 \ge 2$. -/
theorem codeKernelDim_zpSqLinearGHCode (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (t₁ t₂ : ℕ) (ht₁ : 2 ≤ t₁) :
    Coding.codeKernelDim p (zpSqLinearGHCode p t₁ t₂ (by omega)) = t₁ + t₂ := by
  have hsub : Coding.zmodCodeKernelSubmodule p (zpSqLinearGHCode p t₁ t₂ (by omega)) =
      LinearMap.range (zpSqOrderPMap p t₁ t₂ (by omega)) := by
    ext x
    rw [Coding.mem_zmodCodeKernelSubmodule_iff,
      mem_codeKernel_zpSqLinearGHCode_iff p hp t₁ t₂ ht₁ x]
    rfl
  rw [Coding.codeKernelDim_def, hsub,
    LinearMap.finrank_range_of_inj (zpSqOrderPMap_injective p t₁ t₂ (by omega)),
    Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin, Fintype.card_fin]

end ZpSqKernel

section NonEquivalenceHelpers

/-- If two codes have distinct kernel dimensions, no coordinate permutation can map one to
the other. -/
theorem ne_perm_of_codeKernelDim_ne {p m n : ℕ} [Fact p.Prime]
    {C₁ : Set (Fin m → ZMod p)} {C₂ : Set (Fin n → ZMod p)}
    (hdim : Coding.codeKernelDim p C₁ ≠ Coding.codeKernelDim p C₂)
    (σ : Fin m ≃ Fin n) :
    LinearEquiv.funCongrLeft (ZMod p) (ZMod p) σ.symm '' C₁ ≠ C₂ := by
  intro heq
  have hk := congrArg (Coding.codeKernelDim p) heq
  rw [Coding.codeKernelDim_image_perm] at hk
  exact hdim hk

/-- If two codes have distinct kernel dimensions, no monomial equivalence can map one to
the other. -/
theorem ne_monomialEquiv_of_codeKernelDim_ne {p m n : ℕ} [Fact p.Prime]
    {C₁ : Set (Fin m → ZMod p)} {C₂ : Set (Fin n → ZMod p)}
    (hdim : Coding.codeKernelDim p C₁ ≠ Coding.codeKernelDim p C₂)
    (u : Fin m → (ZMod p)ˣ) (σ : Fin m ≃ Fin n) :
    TauCeti.monomialEquiv u σ '' C₁ ≠ C₂ := by
  intro heq
  have hk := congrArg (Coding.codeKernelDim p) heq
  rw [Coding.codeKernelDim_image_monomialEquiv] at hk
  exact hdim hk

/-- If two codes have distinct $\mathbb{F}_p$-ranks, no coordinate permutation can map one to
the other. -/
theorem ne_perm_of_codeRank_ne {p m n : ℕ} [Fact p.Prime]
    {C₁ : Set (Fin m → ZMod p)} {C₂ : Set (Fin n → ZMod p)}
    (hrank : Coding.codeRank (ZMod p) C₁ ≠ Coding.codeRank (ZMod p) C₂)
    (σ : Fin m ≃ Fin n) :
    LinearEquiv.funCongrLeft (ZMod p) (ZMod p) σ.symm '' C₁ ≠ C₂ := by
  intro heq
  have hr := congrArg (Coding.codeRank (ZMod p)) heq
  rw [Coding.codeRank_image_perm] at hr
  exact hrank hr

end NonEquivalenceHelpers

end Papers.arxiv_2203_15657
