/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yikun Zhou, Yilan Tan, Limeng Xia, "Simple
   weight modules for Yangian $\mathrm{Y}(\mathfrak{sl}_{2})$", arXiv:2207.04432,
   https://arxiv.org/abs/2207.04432, DOI: https://doi.org/10.1142/s0219498824502347. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
module

public import Papers.arxiv_2207_04432.Preliminary

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Non-Annihilation of Weight Vectors in Simple $\mathrm{Y}(\mathfrak{sl}_{2})$-Modules

This module proves the Section 4 annihilation lemmas (Zhou, Tan, and Xia, `arXiv:2207.04432`):

1. `exists_common_eigenvector_of_h_simple` (private): Any nonzero vector in an
   $H$-simple, countably-generated $\mathbb{C}$-subspace of a $\mathrm{Y}(\mathfrak{sl}_{2})$-module
   is a common eigenvector for all $H_k$ ($k \in \mathbb{N}$).
2. `exists_xPlus_annihilated_impossible` & `exists_xMinus_annihilated_impossible`: No nonzero
   weight vector in a simple $\mathrm{Y}(\mathfrak{sl}_{2})$-module that is neither highest weight
   nor lowest weight can be annihilated by $X_0^+$ or $X_0^-$.
-/

public section

namespace Papers.arxiv_2207_04432

open Yangian

section Section4Annihilation

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module YangianSl2 V]
  [IsScalarTower ℂ YangianSl2 V]

private lemma y_smul_c_smul (y : YangianSl2) (c : ℂ) (v : V) :
    y • (c • v) = c • (y • v) := by
  rw [← algebraMap_smul YangianSl2 c v, ← mul_smul, ← Algebra.commutes, mul_smul,
    algebraMap_smul]

omit [Module ℂ V] [IsScalarTower ℂ YangianSl2 V] in
private lemma span_y_eq_top_of_ne_zero (hsimp : IsSimpleModule YangianSl2 V)
    {v : V} (hv : v ≠ 0) :
    Submodule.span YangianSl2 {v} = ⊤ := by
  refine (hsimp.eq_bot_or_eq_top (Submodule.span YangianSl2 {v})).resolve_left ?_
  intro hbot
  have hmem : v ∈ Submodule.span YangianSl2 {v} := Submodule.mem_span_singleton_self v
  rw [hbot, Submodule.mem_bot] at hmem
  exact hv hmem

private lemma exists_common_eigenvector_of_h_simple {x : V} (hx_ne : x ≠ 0)
    (N₀ : Submodule ℂ V) (hx_N0 : x ∈ N₀)
    (hN0_h : ∀ (k : ℕ) {y : V}, y ∈ N₀ → sl2H k • y ∈ N₀)
    (hN0_rank : Module.rank ℂ N₀ ≤ Cardinal.aleph0)
    (hN0_h_simple : ∀ M' : Submodule ℂ V, M' ≤ N₀ → M' ≠ ⊥ →
      (∀ (k : ℕ) {y : V}, y ∈ M' → sl2H k • y ∈ M') → M' = N₀) :
    ∃ μ : ℕ → ℂ, ∀ k : ℕ, sl2H k • x = μ k • x := by
  have hex_eig : ∀ k : ℕ, ∃ μ_k : ℂ, sl2H k • x = μ_k • x := by
    intro k
    by_contra! hno
    let Tk : N₀ →ₗ[ℂ] N₀ :=
      { toFun := fun y ↦ ⟨sl2H k • (y : V), hN0_h k y.2⟩
        map_add' := fun a b ↦ Subtype.ext (smul_add _ _ _)
        map_smul' := fun c a ↦ Subtype.ext (y_smul_c_smul (sl2H k) c (a : V)) }
    let x₀ : N₀ := ⟨x, hx_N0⟩
    have hx₀_ne : x₀ ≠ 0 := fun h ↦ hx_ne (congr_arg Subtype.val h)
    let idN : N₀ →ₗ[ℂ] N₀ := LinearMap.id
    have hTk_inj : ∀ c : ℂ, Function.Injective (Tk - c • idN) := by
      intro c
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro z hz
      let K : Submodule ℂ V :=
        { carrier := {y : V | y ∈ N₀ ∧ sl2H k • y = c • y}
          zero_mem' := ⟨N₀.zero_mem, by simp⟩
          add_mem' := fun ha hb ↦ ⟨N₀.add_mem ha.1 hb.1, by
            rw [smul_add, smul_add, ha.2, hb.2]⟩
          smul_mem' := fun α _ ha ↦ ⟨N₀.smul_mem α ha.1, by
            rw [y_smul_c_smul, ha.2, smul_comm]⟩ }
      have hK_ne_top : K ≠ N₀ := by
        intro htop
        have hxK : x ∈ K := htop ▸ hx_N0
        exact hno c hxK.2
      have hK_bot : K = ⊥ := by
        by_contra hne
        exact hK_ne_top (hN0_h_simple K (fun _ hy ↦ hy.1) hne fun m y hy ↦
          ⟨hN0_h m hy.1, by
            rw [← mul_smul, sl2H_comm k m, mul_smul, hy.2, y_smul_c_smul]⟩)
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, sub_eq_zero] at hz
      have hzK : (z : V) ∈ K := ⟨z.2, congr_arg Subtype.val hz⟩
      rw [hK_bot, Submodule.mem_bot] at hzK
      exact Subtype.ext hzK
    have h_res : ∀ c : ℂ, ∃ w : N₀, (Tk - c • idN) w = x₀ := by
      intro c
      let R : Submodule ℂ V := (LinearMap.range (Tk - c • idN)).map N₀.subtype
      have hx_in_R : x ∈ R := by
        have hR_ne_bot : R ≠ ⊥ := by
          intro hbot
          have hm : sl2H k • x - c • x ∈ R := ⟨(Tk - c • idN) x₀, ⟨x₀, rfl⟩, rfl⟩
          rw [hbot, Submodule.mem_bot, sub_eq_zero] at hm
          exact hno c hm
        have hR_eq : R = N₀ :=
          hN0_h_simple R (by rintro _ ⟨y, _, rfl⟩; exact y.2) hR_ne_bot
            fun m _ ⟨y, ⟨w, hw⟩, hy_eq⟩ ↦ by
              refine ⟨(Tk - c • idN) ⟨sl2H m • (w : V), hN0_h m w.2⟩,
                ⟨⟨sl2H m • (w : V), hN0_h m w.2⟩, rfl⟩, ?_⟩
              have h1 : sl2H m • (sl2H k • (w : V) - c • (w : V)) =
                  sl2H k • (sl2H m • (w : V)) - c • (sl2H m • (w : V)) := by
                rw [smul_sub, ← mul_smul, sl2H_comm m k, mul_smul, y_smul_c_smul]
              have hw' : sl2H k • (w : V) - c • (w : V) = (y : V) :=
                congr_arg Subtype.val hw
              simp only [Submodule.coe_subtype, LinearMap.sub_apply, LinearMap.smul_apply,
                LinearMap.id_apply, idN]
              rw [← hy_eq, Submodule.coe_subtype, ← hw', h1]
              rfl
        rw [hR_eq]
        exact hx_N0
      rcases hx_in_R with ⟨y, ⟨w, hw⟩, hyx⟩
      exact ⟨w, hw.trans (Subtype.ext hyx)⟩
    choose w hw using h_res
    have hli : LinearIndependent ℂ w := by
      rw [linearIndependent_iff']
      intro s g hsum c₀ hc₀
      let Q : Finset ℂ → Polynomial ℂ := fun t ↦ ∏ d ∈ t, (Polynomial.X - Polynomial.C d)
      have hQ_eval : ∀ (t : Finset ℂ) (c : ℂ), c ∈ t →
          Polynomial.aeval Tk (Q t) (w c) = Polynomial.aeval Tk (Q (t.erase c)) x₀ := by
        intro t c hc
        have hQ_split : Q t = Q (t.erase c) * (Polynomial.X - Polynomial.C c) := by
          rw [mul_comm]
          exact (Finset.mul_prod_erase t (fun d ↦ Polynomial.X - Polynomial.C d) hc).symm
        rw [hQ_split, map_mul, mul_apply_eq_comp]
        have hlin : Polynomial.aeval Tk (Polynomial.X - Polynomial.C c) = Tk - c • idN := by
          simp [Algebra.algebraMap_eq_smul_one, Module.End.one_eq_id, idN]
        rw [hlin, hw c]
      have h0 := congr_arg (Polynomial.aeval Tk (Q s)) hsum
      rw [map_zero, map_sum] at h0
      let P : Polynomial ℂ := ∑ c ∈ s, Polynomial.C (g c) * Q (s.erase c)
      have hP_x0 : Polynomial.aeval Tk P x₀ = 0 := by
        simp only [P, map_sum, map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
          Module.End.one_eq_id, LinearMap.sum_apply, mul_apply_eq_comp, LinearMap.smul_apply,
          LinearMap.id_apply]
        refine Eq.trans ?_ h0
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        rw [map_smul, hQ_eval s c hc]
      have hP_zero : P = 0 := by
        by_contra hP_ne
        have hP_eq := (IsAlgClosed.splits P).eq_prod_roots
        let roots := P.roots
        have h_eval := hP_x0
        rw [hP_eq, map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
          Module.End.one_eq_id, mul_apply_eq_comp, LinearMap.smul_apply,
          LinearMap.id_apply] at h_eval
        have h_prod_inj : Function.Injective
            (Polynomial.aeval Tk
              (roots.map (fun r ↦ Polynomial.X - Polynomial.C r)).prod) := by
          induction roots using Multiset.induction_on with
          | empty => simp [Function.injective_id]
          | cons r rs ihrs =>
            rw [Multiset.map_cons, Multiset.prod_cons, map_mul]
            have hlin : Polynomial.aeval Tk (Polynomial.X - Polynomial.C r) = Tk - r • idN := by
              simp [Algebra.algebraMap_eq_smul_one, Module.End.one_eq_id, idN]
            rw [hlin]
            intro x y hxy
            apply ihrs
            apply hTk_inj r
            simpa [mul_apply_eq_comp] using hxy
        have h_nonz : Polynomial.aeval Tk
            (roots.map (fun r ↦ Polynomial.X - Polynomial.C r)).prod x₀ ≠ 0 := by
          intro hz
          apply hx₀_ne
          apply h_prod_inj
          rw [map_zero]
          exact hz
        rcases smul_eq_zero.mp h_eval with hlc | h_zero
        · exact Polynomial.leadingCoeff_ne_zero.mpr hP_ne hlc
        · exact h_nonz h_zero
      have heval_c0 := congr_arg (Polynomial.evalRingHom c₀) hP_zero
      simp only [P, Q, map_zero, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
        at heval_c0
      rw [Finset.sum_eq_single c₀
        (fun c _ hcc0 ↦ by
          have h0 : ∏ d ∈ s.erase c, (c₀ - d) = 0 :=
            Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hcc0.symm, hc₀⟩) (sub_self c₀)
          rw [h0, mul_zero])
        (fun hc0 ↦ absurd hc₀ hc0)] at heval_c0
      refine (mul_eq_zero.mp heval_c0).resolve_right ?_
      rw [Finset.prod_eq_zero_iff]
      push Not
      intro d hd
      exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hd).symm
    have hcard : Cardinal.lift (Cardinal.mk ℂ) ≤ Module.rank ℂ N₀ := by
      have h1 := hli.cardinal_lift_le_rank
      rwa [Cardinal.lift_uzero] at h1
    have hle_aleph0 : Cardinal.lift (Cardinal.mk ℂ) ≤ Cardinal.aleph0 :=
      le_trans hcard hN0_rank
    have halt : (Cardinal.aleph0 : Cardinal) < Cardinal.lift (Cardinal.mk ℂ) := by
      have hlt : (Cardinal.aleph0 : Cardinal.{0}) < Cardinal.mk ℂ :=
        lt_of_lt_of_le (by rw [Cardinal.mk_real]; exact Cardinal.aleph0_lt_continuum)
          (Cardinal.mk_le_of_injective Complex.ofReal_injective)
      simpa using Cardinal.lift_lt.mpr hlt
    exact not_le_of_gt halt hle_aleph0
  choose μ hμ using hex_eig
  exact ⟨μ, hμ⟩

private lemma h_xPlus_annihilate_step {z : V} (hz : ∀ k : ℕ, sl2E k • z = 0) :
    ∀ (m k : ℕ), sl2E k • (sl2H m • z) = 0 := by
  intro m
  induction m with
  | zero =>
    intro k
    have h := congr_arg (fun a : YangianSl2 ↦ a • z) (sl2H_zero_comm_sl2E k)
    simp only [sub_smul, mul_smul, smul_assoc, hz k, smul_zero, zero_sub,
      neg_eq_zero] at h
    exact h
  | succ m ihm =>
    intro k
    have h := congr_arg (fun a : YangianSl2 ↦ a • z) (sl2H_succ_comm_sl2E m k)
    simp only [sub_smul, add_smul, mul_smul, hz k, hz (k + 1),
      ihm (k + 1), ihm k, smul_zero, zero_sub, sub_zero, zero_add, neg_eq_zero] at h
    exact h

private lemma h_xMinus_annihilate_step {z : V} (hz : ∀ k : ℕ, sl2F k • z = 0) :
    ∀ (m k : ℕ), sl2F k • (sl2H m • z) = 0 := by
  intro m
  induction m with
  | zero =>
    intro k
    have h := congr_arg (fun a : YangianSl2 ↦ a • z) (sl2H_zero_comm_sl2F k)
    simp only [sub_smul, neg_smul, mul_smul, smul_assoc, hz k, smul_zero,
      zero_sub, neg_zero, neg_eq_zero] at h
    exact h
  | succ m ihm =>
    intro k
    have h := congr_arg (fun a : YangianSl2 ↦ a • z) (sl2H_succ_comm_sl2F m k)
    simp only [sub_smul, add_smul, neg_smul, mul_smul, hz k, hz (k + 1),
      ihm (k + 1), ihm k, smul_zero, zero_sub, sub_zero, zero_add, neg_zero, neg_eq_zero] at h
    exact h

private lemma h_xMinus_in_span {W : Submodule ℂ V}
    (hW_h : ∀ (m : ℕ) {y : V}, y ∈ W → sl2H m • y ∈ W) :
    ∀ (m k : ℕ) {y : V}, y ∈ W →
      sl2H m • (sl2F k • y) ∈
        ⨆ (j : ℕ), Submodule.span ℂ { sl2F j • z | z ∈ W } := by
  set L : Submodule ℂ V := ⨆ (j : ℕ), Submodule.span ℂ { sl2F j • z | z ∈ W }
  have hmem_L : ∀ (j : ℕ) {z : V}, z ∈ W → sl2F j • z ∈ L := fun j z hz ↦
    Submodule.mem_iSup_of_mem j (Submodule.subset_span ⟨z, hz, rfl⟩)
  intro m
  induction m with
  | zero =>
    intro k y hy
    have h := congr_arg (fun a : YangianSl2 ↦ a • y) (sl2H_zero_comm_sl2F k)
    simp only [sub_smul, neg_smul, mul_smul, smul_assoc] at h
    have heq : sl2H 0 • (sl2F k • y) =
        sl2F k • (sl2H 0 • y) - (2 : ℂ) • (sl2F k • y) := by
      rw [sub_eq_iff_eq_add, add_comm, ← sub_eq_add_neg] at h
      exact h
    rw [heq]
    exact L.sub_mem (hmem_L k (hW_h 0 hy)) (L.smul_mem 2 (hmem_L k hy))
  | succ m ihm =>
    intro k y hy
    have h := congr_arg (fun a : YangianSl2 ↦ a • y) (sl2H_succ_comm_sl2F m k)
    simp only [sub_smul, add_smul, neg_smul, mul_smul] at h
    have heq : sl2H (m + 1) • (sl2F k • y) =
        sl2F k • (sl2H (m + 1) • y) + sl2H m • (sl2F (k + 1) • y) -
          sl2F (k + 1) • (sl2H m • y) - sl2H m • (sl2F k • y) - sl2F k • (sl2H m • y) := by
      rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add] at h
      rw [h]; abel
    rw [heq]
    exact L.sub_mem (L.sub_mem (L.sub_mem
      (L.add_mem (hmem_L k (hW_h (m + 1) hy)) (ihm (k + 1) hy))
      (hmem_L (k + 1) (hW_h m hy))) (ihm k hy)) (hmem_L k (hW_h m hy))

private lemma h_xPlus_in_span {W : Submodule ℂ V}
    (hW_h : ∀ (m : ℕ) {y : V}, y ∈ W → sl2H m • y ∈ W) :
    ∀ (m k : ℕ) {y : V}, y ∈ W →
      sl2H m • (sl2E k • y) ∈
        ⨆ (j : ℕ), Submodule.span ℂ { sl2E j • z | z ∈ W } := by
  set L : Submodule ℂ V := ⨆ (j : ℕ), Submodule.span ℂ { sl2E j • z | z ∈ W }
  have hmem_L : ∀ (j : ℕ) {z : V}, z ∈ W → sl2E j • z ∈ L := fun j z hz ↦
    Submodule.mem_iSup_of_mem j (Submodule.subset_span ⟨z, hz, rfl⟩)
  intro m
  induction m with
  | zero =>
    intro k y hy
    have h := congr_arg (fun a : YangianSl2 ↦ a • y) (sl2H_zero_comm_sl2E k)
    simp only [sub_smul, mul_smul, smul_assoc] at h
    have heq : sl2H 0 • (sl2E k • y) =
        sl2E k • (sl2H 0 • y) + (2 : ℂ) • (sl2E k • y) := by
      rw [sub_eq_iff_eq_add, add_comm] at h
      exact h
    rw [heq]
    exact L.add_mem (hmem_L k (hW_h 0 hy)) (L.smul_mem 2 (hmem_L k hy))
  | succ m ihm =>
    intro k y hy
    have h := congr_arg (fun a : YangianSl2 ↦ a • y) (sl2H_succ_comm_sl2E m k)
    simp only [sub_smul, add_smul, mul_smul] at h
    have heq : sl2H (m + 1) • (sl2E k • y) =
        sl2E k • (sl2H (m + 1) • y) + sl2H m • (sl2E (k + 1) • y) -
          sl2E (k + 1) • (sl2H m • y) + sl2H m • (sl2E k • y) + sl2E k • (sl2H m • y) := by
      rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add] at h
      rw [h]; abel
    rw [heq]
    exact L.add_mem (L.add_mem (L.sub_mem
      (L.add_mem (hmem_L k (hW_h (m + 1) hy)) (ihm (k + 1) hy))
      (hmem_L (k + 1) (hW_h m hy))) (ihm k hy)) (hmem_L k (hW_h m hy))

private lemma submodule_y_mem_of_lowGenerators {S : Submodule ℂ V}
    (hxp0 : ∀ {y : V}, y ∈ S → sl2E 0 • y ∈ S)
    (hxm0 : ∀ {y : V}, y ∈ S → sl2F 0 • y ∈ S)
    (hh0 : ∀ {y : V}, y ∈ S → sl2H 0 • y ∈ S)
    (hh1 : ∀ {y : V}, y ∈ S → sl2H 1 • y ∈ S)
    (a : YangianSl2) {y : V} (hy : y ∈ S) : a • y ∈ S := by
  have ha : a ∈ Algebra.adjoin ℂ ({sl2E 0, sl2F 0, sl2H 0, sl2H 1} : Set YangianSl2) :=
    lemma2_4_adjoin_lowGenerators.symm ▸ Algebra.mem_top
  revert y
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact fun hy ↦ hxp0 hy
    · exact fun hy ↦ hxm0 hy
    · exact fun hy ↦ hh0 hy
    · exact fun hy ↦ hh1 hy
  | algebraMap c =>
    intro y hy
    rw [algebraMap_smul]
    exact S.smul_mem c hy
  | add x z _ _ ihx ihz =>
    intro y hy
    rw [add_smul]
    exact S.add_mem (ihx hy) (ihz hy)
  | mul x z _ _ ihx ihz =>
    intro y hy
    rw [mul_smul]
    exact ihx (ihz hy)

private noncomputable def cartanSpan (x : V) : Submodule ℂ V :=
  ⨆ (s : List ℕ), Submodule.span ℂ {s.foldr (fun k acc ↦ sl2H k • acc) x}

omit [IsScalarTower ℂ YangianSl2 V] in
private lemma mem_cartanSpan (x : V) : x ∈ cartanSpan x :=
  Submodule.mem_iSup_of_mem [] (Submodule.mem_span_singleton_self x)

private lemma cartanSpan_le_sl2WeightSpace {ν : ℂ} {x : V} (hx_ws : x ∈ sl2WeightSpace V ν) :
    cartanSpan x ≤ sl2WeightSpace V ν := by
  refine iSup_le fun s ↦ ?_
  rw [Submodule.span_singleton_le_iff_mem]
  induction s with
  | nil => exact hx_ws
  | cons k s ihs => exact lemma2_9_h_mem ihs k

private lemma sl2H_mem_cartanSpan (x : V) (k : ℕ) {y : V} (hy : y ∈ cartanSpan x) :
    sl2H k • y ∈ cartanSpan x := by
  induction hy using Submodule.iSup_induction' with
  | mem s z hz =>
    rw [Submodule.mem_span_singleton] at hz
    rcases hz with ⟨c, rfl⟩
    rw [y_smul_c_smul]
    exact (cartanSpan x).smul_mem c
      (Submodule.mem_iSup_of_mem (k :: s) (Submodule.mem_span_singleton_self _))
  | zero => simp
  | add a b _ _ ha hb => rw [smul_add]; exact (cartanSpan x).add_mem ha hb

omit [IsScalarTower ℂ YangianSl2 V] in
private lemma rank_cartanSpan_le (x : V) :
    Module.rank ℂ (cartanSpan x) ≤ Cardinal.aleph0 := by
  let f : List ℕ → cartanSpan x := fun s ↦
    ⟨s.foldr (fun k acc ↦ sl2H k • acc) x,
      Submodule.mem_iSup_of_mem s (Submodule.mem_span_singleton_self _)⟩
  have hspan_top : Submodule.span ℂ (Set.range f) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    suffices hmem : ∀ (v : V) (hv : v ∈ cartanSpan x),
        (⟨v, hv⟩ : cartanSpan x) ∈ Submodule.span ℂ (Set.range f) from hmem y.1 y.2
    intro v hv
    induction hv using Submodule.iSup_induction' with
    | mem s z hz =>
      rw [Submodule.mem_span_singleton] at hz
      rcases hz with ⟨c, rfl⟩
      exact (Submodule.span ℂ (Set.range f)).smul_mem c (Submodule.subset_span ⟨s, rfl⟩)
    | zero => exact (Submodule.span ℂ (Set.range f)).zero_mem
    | add a b ha hb iha ihb =>
      exact (Submodule.span ℂ (Set.range f)).add_mem iha ihb
  have hcnt : Countable (Set.range f) := Set.countable_range f
  calc Module.rank ℂ (cartanSpan x)
      = Module.rank ℂ (⊤ : Submodule ℂ (cartanSpan x)) := (rank_top ℂ (cartanSpan x)).symm
    _ = Module.rank ℂ (Submodule.span ℂ (Set.range f)) := by rw [hspan_top]
    _ ≤ Cardinal.mk (Set.range f) := rank_span_le _
    _ ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0

private lemma submodule_eq_of_chain_simple (hsimp : IsSimpleModule YangianSl2 V)
    {ν : ℂ} {N₀ M' : Submodule ℂ V} (hN0_ws : N₀ ≤ sl2WeightSpace V ν)
    (hM'_le : M' ≤ N₀) (hM'_ne : M' ≠ ⊥) (L : ℕ → Submodule ℂ V) (hL0 : L 0 = M')
    (hL_ws : ∀ r : ℕ, r ≠ 0 → ∃ μ : ℂ, μ ≠ ν ∧ L r ≤ sl2WeightSpace V μ)
    (hxp0 : ∀ {y : V}, y ∈ (⨆ r : ℕ, L r) → sl2E 0 • y ∈ (⨆ r : ℕ, L r))
    (hxm0 : ∀ {y : V}, y ∈ (⨆ r : ℕ, L r) → sl2F 0 • y ∈ (⨆ r : ℕ, L r))
    (hh0 : ∀ {y : V}, y ∈ (⨆ r : ℕ, L r) → sl2H 0 • y ∈ (⨆ r : ℕ, L r))
    (hh1 : ∀ {y : V}, y ∈ (⨆ r : ℕ, L r) → sl2H 1 • y ∈ (⨆ r : ℕ, L r)) :
    M' = N₀ := by
  let S : Submodule ℂ V := ⨆ r : ℕ, L r
  let S' : Submodule YangianSl2 V :=
    { carrier := S
      add_mem' := S.add_mem
      zero_mem' := S.zero_mem
      smul_mem' := fun a _ hw ↦ submodule_y_mem_of_lowGenerators hxp0 hxm0 hh0 hh1 a hw }
  have hS_top : S = ⊤ := by
    have hS'_top : S' = ⊤ := by
      refine (hsimp.eq_bot_or_eq_top S').resolve_left ?_
      intro hbot
      apply hM'_ne
      rw [eq_bot_iff]
      intro z hz
      have hzS : z ∈ S' := Submodule.mem_iSup_of_mem 0 (hL0 ▸ hz)
      rw [hbot] at hzS
      exact hzS
    ext z
    refine ⟨fun _ ↦ Submodule.mem_top, fun _ ↦ ?_⟩
    have hz : z ∈ S' := hS'_top ▸ Submodule.mem_top
    exact hz
  refine le_antisymm hM'_le fun y hy ↦ ?_
  have hyS : y ∈ S := hS_top ▸ Submodule.mem_top
  have hdecomp : y ∈ L 0 ⊔ ⨆ (r : ℕ) (_ : r ≠ 0), L r := by
    have hS_le : S ≤ L 0 ⊔ ⨆ (r : ℕ) (_ : r ≠ 0), L r := by
      refine iSup_le fun r ↦ ?_
      by_cases hr0 : r = 0
      · subst hr0; exact le_sup_left
      · exact le_trans (le_iSup₂ (f := fun (r : ℕ) (_ : r ≠ 0) ↦ L r) r hr0) le_sup_right
    exact hS_le hyS
  rw [Submodule.mem_sup] at hdecomp
  rcases hdecomp with ⟨y0, hy0, y_rest, hy_rest, rfl⟩
  have hy0_M' : y0 ∈ M' := hL0 ▸ hy0
  have hy_ws : y0 + y_rest ∈ sl2WeightSpace V ν := hN0_ws hy
  have hy0_ws : y0 ∈ sl2WeightSpace V ν := hN0_ws (hM'_le hy0_M')
  have hyr_ws : y_rest ∈ sl2WeightSpace V ν :=
    add_sub_cancel_left y0 y_rest ▸ (sl2WeightSpace V ν).sub_mem hy_ws hy0_ws
  have hyr_rest : y_rest ∈ ⨆ (μ : ℂ) (_ : μ ≠ ν), sl2WeightSpace V μ := by
    have h_le : (⨆ (r : ℕ) (_ : r ≠ 0), L r) ≤
        ⨆ (μ : ℂ) (_ : μ ≠ ν), sl2WeightSpace V μ := by
      refine iSup₂_le fun r hr ↦ ?_
      obtain ⟨μ, hne, hsub⟩ := hL_ws r hr
      exact le_trans hsub
        (le_iSup₂ (f := fun (μ : ℂ) (_ : μ ≠ ν) ↦ sl2WeightSpace V μ) μ hne)
    exact h_le hy_rest
  have hyr0 : y_rest = 0 :=
    Submodule.disjoint_def.mp (sl2WeightSpace_iSupIndep V ν) y_rest hyr_ws hyr_rest
  rw [hyr0, add_zero]
  exact hy0_M'

/-- No nonzero weight vector in a simple non-highest-weight
$\mathrm{Y}(\mathfrak{sl}_{2})$-module is annihilated by all $X_n^+$ ($n \in \mathbb{N}$). -/
theorem exists_all_xPlus_annihilated_impossible (hsimp : IsSimpleModule YangianSl2 V)
    (h_not_hw : ¬ IsHighestWeightModule V) {ν : ℂ} {x : V} (hx_ws : x ∈ sl2WeightSpace V ν)
    (hx_ne : x ≠ 0) (hxp_all : ∀ n : ℕ, sl2E n • x = 0) : False := by
  let N₀ := cartanSpan x
  have hN0_xp : ∀ (k : ℕ) {y : V}, y ∈ N₀ → sl2E k • y = 0 := by
    have hgen_xp : ∀ (s : List ℕ) (k : ℕ),
        sl2E k • s.foldr (fun k acc ↦ sl2H k • acc) x = 0 := by
      intro s
      induction s with
      | nil => exact hxp_all
      | cons m s ihs => exact h_xPlus_annihilate_step ihs m
    intro k y hy
    induction hy using Submodule.iSup_induction' with
    | mem s z hz =>
      rw [Submodule.mem_span_singleton] at hz
      rcases hz with ⟨c, rfl⟩
      rw [y_smul_c_smul, hgen_xp s k, smul_zero]
    | zero => simp
    | add a b _ _ ha hb => rw [smul_add, ha, hb, add_zero]
  obtain ⟨μ, hμ⟩ := exists_common_eigenvector_of_h_simple hx_ne N₀ (mem_cartanSpan x)
    (fun k _ hy ↦ sl2H_mem_cartanSpan x k hy) (rank_cartanSpan_le x)
    (by
      intro M' hM'_le hM'_ne hM'_h
      let L : ℕ → Submodule ℂ V := Nat.rec M'
        (fun _ prev ↦ ⨆ (j : ℕ), Submodule.span ℂ { sl2F j • z | z ∈ prev })
      have hL_ws : ∀ r : ℕ, L r ≤ sl2WeightSpace V (ν - 2 * (r : ℂ)) := by
        intro r
        induction r with
        | zero => simpa [L] using le_trans hM'_le (cartanSpan_le_sl2WeightSpace hx_ws)
        | succ r ihr =>
          refine iSup_le fun j ↦ Submodule.span_le.mpr ?_
          rintro _ ⟨z, hz, rfl⟩
          have hm := lemma2_9_xMinus_mem (ihr hz) j
          have heq : ν - 2 * (r : ℂ) - 2 = ν - 2 * ((r + 1 : ℕ) : ℂ) := by push_cast; ring
          rwa [heq] at hm
      have hL_h : ∀ (r m : ℕ) {y : V}, y ∈ L r → sl2H m • y ∈ L r := by
        intro r
        induction r with
        | zero => exact hM'_h
        | succ r ihr =>
          intro m y hy
          induction hy using Submodule.iSup_induction' with
          | mem j z hz =>
            induction hz using Submodule.span_induction with
            | mem _ hmem =>
              rcases hmem with ⟨u, hu, rfl⟩
              exact h_xMinus_in_span ihr m j hu
            | zero => simp
            | add a b _ _ ha hb => rw [smul_add]; exact (L (r + 1)).add_mem ha hb
            | smul c a _ ha => rw [y_smul_c_smul]; exact (L (r + 1)).smul_mem c ha
          | zero => simp
          | add a b _ _ ha hb => rw [smul_add]; exact (L (r + 1)).add_mem ha hb
      have hL_xm : ∀ (r j : ℕ) {y : V}, y ∈ L r → sl2F j • y ∈ L (r + 1) := fun r j y hy ↦
        Submodule.mem_iSup_of_mem j (Submodule.subset_span ⟨y, hy, rfl⟩)
      have hL_xp : ∀ (r k : ℕ) {y : V}, y ∈ L (r + 1) → sl2E k • y ∈ L r := by
        intro r
        induction r with
        | zero =>
          intro k y hy
          induction hy using Submodule.iSup_induction' with
          | mem j z hz =>
            induction hz using Submodule.span_induction with
            | mem _ hmem =>
              rcases hmem with ⟨u, hu, rfl⟩
              have hc := congr_arg (fun a : YangianSl2 ↦ a • u) (sl2E_comm_sl2F k j)
              simp only [sub_smul, mul_smul] at hc
              have hxp0 : sl2E k • u = 0 := hN0_xp k (hM'_le hu)
              have heq : sl2E k • (sl2F j • u) = sl2H (k + j) • u := by
                rw [hxp0, smul_zero, sub_zero] at hc
                exact hc
              rw [heq]
              exact hM'_h (k + j) hu
            | zero => simp
            | add a b _ _ ha hb => rw [smul_add]; exact (L 0).add_mem ha hb
            | smul c a _ ha => rw [y_smul_c_smul]; exact (L 0).smul_mem c ha
          | zero => simp
          | add a b _ _ ha hb => rw [smul_add]; exact (L 0).add_mem ha hb
        | succ r ihr =>
          intro k y hy
          induction hy using Submodule.iSup_induction' with
          | mem j z hz =>
            induction hz using Submodule.span_induction with
            | mem _ hmem =>
              rcases hmem with ⟨u, hu, rfl⟩
              have hc := congr_arg (fun a : YangianSl2 ↦ a • u) (sl2E_comm_sl2F k j)
              simp only [sub_smul, mul_smul] at hc
              have heq : sl2E k • (sl2F j • u) =
                  sl2H (k + j) • u + sl2F j • (sl2E k • u) := sub_eq_iff_eq_add.mp hc
              rw [heq]
              exact (L (r + 1)).add_mem (hL_h (r + 1) (k + j) hu) (hL_xm r j (ihr k hu))
            | zero => simp
            | add a b _ _ ha hb => rw [smul_add]; exact (L (r + 1)).add_mem ha hb
            | smul c a _ ha => rw [y_smul_c_smul]; exact (L (r + 1)).smul_mem c ha
          | zero => simp
          | add a b _ _ ha hb => rw [smul_add]; exact (L (r + 1)).add_mem ha hb
      let S : Submodule ℂ V := ⨆ r : ℕ, L r
      have hS_h : ∀ (m : ℕ) {y : V}, y ∈ S → sl2H m • y ∈ S := by
        intro m y hy
        induction hy using Submodule.iSup_induction' with
        | mem r z hz => exact Submodule.mem_iSup_of_mem r (hL_h r m hz)
        | zero => simp
        | add a b _ _ ha hb => rw [smul_add]; exact S.add_mem ha hb
      have hS_xm : ∀ {y : V}, y ∈ S → sl2F 0 • y ∈ S := by
        intro y hy
        induction hy using Submodule.iSup_induction' with
        | mem r z hz => exact Submodule.mem_iSup_of_mem (r + 1) (hL_xm r 0 hz)
        | zero => simp
        | add a b _ _ ha hb => rw [smul_add]; exact S.add_mem ha hb
      have hS_xp : ∀ {y : V}, y ∈ S → sl2E 0 • y ∈ S := by
        intro y hy
        induction hy using Submodule.iSup_induction' with
        | mem r z hz =>
          cases r with
          | zero =>
            rw [hN0_xp 0 (hM'_le hz)]
            exact S.zero_mem
          | succ r =>
            exact Submodule.mem_iSup_of_mem r (hL_xp r 0 hz)
        | zero => simp
        | add a b _ _ ha hb => rw [smul_add]; exact S.add_mem ha hb
      exact submodule_eq_of_chain_simple hsimp (cartanSpan_le_sl2WeightSpace hx_ws)
        hM'_le hM'_ne L rfl
        (fun r hr ↦ ⟨ν - 2 * (r : ℂ), fun heq ↦ hr (Nat.cast_eq_zero.mp
          ((mul_eq_zero.mp (show (2 : ℂ) * (r : ℂ) = 0 by
            linear_combination -heq)).resolve_left two_ne_zero)), hL_ws r⟩)
        hS_xp hS_xm (hS_h 0) (hS_h 1))
  exact h_not_hw ((isHighestWeightModule_iff_sl2 V).mpr
    ⟨x, μ, hx_ne, span_y_eq_top_of_ne_zero hsimp hx_ne, hxp_all, hμ⟩)

/-- A nonzero common $H$-eigenvector in a simple non-highest-weight
$\mathrm{Y}(\mathfrak{sl}_{2})$-module cannot be annihilated by $X_0^+$. -/
theorem exists_xPlus_annihilated_impossible (hsimp : IsSimpleModule YangianSl2 V)
    (h_not_hw : ¬ IsHighestWeightModule V) {ν : ℂ} {x : V} (hx_ws : x ∈ sl2WeightSpace V ν)
    (hx_ne : x ≠ 0) (hx_eig : ∀ m : ℕ, ∃ c : ℂ, sl2H m • x = c • x)
    (hx_xp0 : sl2E 0 • x = 0) : False := by
  choose μ hx_μ using hx_eig
  have hxp_all : ∀ n : ℕ, sl2E n • x = 0 := by
    intro n
    induction n with
    | zero => exact hx_xp0
    | succ k ih =>
      have hs := congr_arg (fun a : YangianSl2 ↦ a • x) (lemma2_4_step_xPlus k)
      rw [smul_assoc, bracket_def, sub_smul, mul_smul, mul_smul, ih, smul_zero, zero_sub] at hs
      have ht : (sl2H 1 - ((1 : ℂ) / 2) • (sl2H 0 ^ 2)) • x =
          (μ 1 - ((1 : ℂ) / 2) * (μ 0 * μ 0)) • x := by
        rw [sub_smul, smul_assoc, pow_two, mul_smul, hx_μ 1, hx_μ 0, y_smul_c_smul, hx_μ 0,
          smul_smul, smul_smul, ← sub_smul, mul_assoc]
      rw [ht, y_smul_c_smul, ih, smul_zero, neg_zero, smul_zero] at hs
      exact hs
  exact exists_all_xPlus_annihilated_impossible hsimp h_not_hw hx_ws hx_ne hxp_all

/-- In a simple non-highest-weight $\mathrm{Y}(\mathfrak{sl}_{2})$-module, no nonzero weight
space $V_\nu$ is annihilated by $X_0^+$. -/
theorem exists_xPlus_annihilated_weightSpace_impossible (hsimp : IsSimpleModule YangianSl2 V)
    (h_not_hw : ¬ IsHighestWeightModule V) {ν : ℂ} {x : V} (hx_ws : x ∈ sl2WeightSpace V ν)
    (hx_ne : x ≠ 0) (hws_xp0 : ∀ y ∈ sl2WeightSpace V ν, sl2E 0 • y = 0) : False := by
  have hws_all : ∀ (n : ℕ) {y : V}, y ∈ sl2WeightSpace V ν → sl2E n • y = 0 := by
    intro n
    induction n with
    | zero => intro y hy; exact hws_xp0 y hy
    | succ k ih =>
      intro y hy
      have hs := congr_arg (fun a : YangianSl2 ↦ a • y) (lemma2_4_step_xPlus k)
      rw [smul_assoc, bracket_def, sub_smul, mul_smul, mul_smul, ih hy, smul_zero, zero_sub] at hs
      have ht : (sl2H 1 - ((1 : ℂ) / 2) • (sl2H 0 ^ 2)) • y ∈ sl2WeightSpace V ν := by
        rw [sub_smul, smul_assoc, pow_two, mul_smul]
        exact (sl2WeightSpace V ν).sub_mem (lemma2_9_h_mem hy 1)
          ((sl2WeightSpace V ν).smul_mem _ (lemma2_9_h_mem (lemma2_9_h_mem hy 0) 0))
      rw [ih ht, neg_zero, smul_zero] at hs
      exact hs
  exact exists_all_xPlus_annihilated_impossible hsimp h_not_hw hx_ws hx_ne
    fun n ↦ hws_all n hx_ws

/-- No nonzero weight vector in a simple non-lowest-weight
$\mathrm{Y}(\mathfrak{sl}_{2})$-module is annihilated by all $X_n^-$ ($n \in \mathbb{N}$). -/
theorem exists_all_xMinus_annihilated_impossible (hsimp : IsSimpleModule YangianSl2 V)
    (h_not_lw : ¬ IsLowestWeightModule V) {ν : ℂ} {x : V} (hx_ws : x ∈ sl2WeightSpace V ν)
    (hx_ne : x ≠ 0) (hxm_all : ∀ n : ℕ, sl2F n • x = 0) : False := by
  let N₀ := cartanSpan x
  have hN0_xm : ∀ (k : ℕ) {y : V}, y ∈ N₀ → sl2F k • y = 0 := by
    have hgen_xm : ∀ (s : List ℕ) (k : ℕ),
        sl2F k • s.foldr (fun k acc ↦ sl2H k • acc) x = 0 := by
      intro s
      induction s with
      | nil => exact hxm_all
      | cons m s ihs => exact h_xMinus_annihilate_step ihs m
    intro k y hy
    induction hy using Submodule.iSup_induction' with
    | mem s z hz =>
      rw [Submodule.mem_span_singleton] at hz
      rcases hz with ⟨c, rfl⟩
      rw [y_smul_c_smul, hgen_xm s k, smul_zero]
    | zero => simp
    | add a b _ _ ha hb => rw [smul_add, ha, hb, add_zero]
  obtain ⟨μ, hμ⟩ := exists_common_eigenvector_of_h_simple hx_ne N₀ (mem_cartanSpan x)
    (fun k _ hy ↦ sl2H_mem_cartanSpan x k hy) (rank_cartanSpan_le x)
    (by
      intro M' hM'_le hM'_ne hM'_h
      let L : ℕ → Submodule ℂ V := Nat.rec M'
        (fun _ prev ↦ ⨆ (j : ℕ), Submodule.span ℂ { sl2E j • z | z ∈ prev })
      have hL_ws : ∀ r : ℕ, L r ≤ sl2WeightSpace V (ν + 2 * (r : ℂ)) := by
        intro r
        induction r with
        | zero => simpa [L] using le_trans hM'_le (cartanSpan_le_sl2WeightSpace hx_ws)
        | succ r ihr =>
          refine iSup_le fun j ↦ Submodule.span_le.mpr ?_
          rintro _ ⟨z, hz, rfl⟩
          have hm := lemma2_9_xPlus_mem (ihr hz) j
          have heq : ν + 2 * (r : ℂ) + 2 = ν + 2 * ((r + 1 : ℕ) : ℂ) := by push_cast; ring
          rwa [heq] at hm
      have hL_h : ∀ (r m : ℕ) {y : V}, y ∈ L r → sl2H m • y ∈ L r := by
        intro r
        induction r with
        | zero => exact hM'_h
        | succ r ihr =>
          intro m y hy
          induction hy using Submodule.iSup_induction' with
          | mem j z hz =>
            induction hz using Submodule.span_induction with
            | mem _ hmem =>
              rcases hmem with ⟨u, hu, rfl⟩
              exact h_xPlus_in_span ihr m j hu
            | zero => simp
            | add a b _ _ ha hb => rw [smul_add]; exact (L (r + 1)).add_mem ha hb
            | smul c a _ ha => rw [y_smul_c_smul]; exact (L (r + 1)).smul_mem c ha
          | zero => simp
          | add a b _ _ ha hb => rw [smul_add]; exact (L (r + 1)).add_mem ha hb
      have hL_xp : ∀ (r j : ℕ) {y : V}, y ∈ L r → sl2E j • y ∈ L (r + 1) := fun r j y hy ↦
        Submodule.mem_iSup_of_mem j (Submodule.subset_span ⟨y, hy, rfl⟩)
      have hL_xm : ∀ (r k : ℕ) {y : V}, y ∈ L (r + 1) → sl2F k • y ∈ L r := by
        intro r
        induction r with
        | zero =>
          intro k y hy
          induction hy using Submodule.iSup_induction' with
          | mem j z hz =>
            induction hz using Submodule.span_induction with
            | mem _ hmem =>
              rcases hmem with ⟨u, hu, rfl⟩
              have hc := congr_arg (fun a : YangianSl2 ↦ a • u) (sl2E_comm_sl2F j k)
              simp only [sub_smul, mul_smul] at hc
              have hxm0 : sl2F k • u = 0 := hN0_xm k (hM'_le hu)
              have heq : sl2F k • (sl2E j • u) = -(sl2H (j + k) • u) := by
                rw [hxm0, smul_zero, zero_sub] at hc
                exact neg_inj.mp (by simpa using hc)
              rw [heq]
              exact (L 0).neg_mem (hM'_h (j + k) hu)
            | zero => simp
            | add a b _ _ ha hb => rw [smul_add]; exact (L 0).add_mem ha hb
            | smul c a _ ha => rw [y_smul_c_smul]; exact (L 0).smul_mem c ha
          | zero => simp
          | add a b _ _ ha hb => rw [smul_add]; exact (L 0).add_mem ha hb
        | succ r ihr =>
          intro k y hy
          induction hy using Submodule.iSup_induction' with
          | mem j z hz =>
            induction hz using Submodule.span_induction with
            | mem _ hmem =>
              rcases hmem with ⟨u, hu, rfl⟩
              have hc := congr_arg (fun a : YangianSl2 ↦ a • u) (sl2E_comm_sl2F j k)
              simp only [sub_smul, mul_smul] at hc
              have heq : sl2F k • (sl2E j • u) =
                  sl2E j • (sl2F k • u) - sl2H (j + k) • u := by
                rw [sub_eq_iff_eq_add] at hc
                rw [hc, add_sub_cancel_left]
              rw [heq]
              exact (L (r + 1)).sub_mem (hL_xp r j (ihr k hu)) (hL_h (r + 1) (j + k) hu)
            | zero => simp
            | add a b _ _ ha hb => rw [smul_add]; exact (L (r + 1)).add_mem ha hb
            | smul c a _ ha => rw [y_smul_c_smul]; exact (L (r + 1)).smul_mem c ha
          | zero => simp
          | add a b _ _ ha hb => rw [smul_add]; exact (L (r + 1)).add_mem ha hb
      let S : Submodule ℂ V := ⨆ r : ℕ, L r
      have hS_h : ∀ (m : ℕ) {y : V}, y ∈ S → sl2H m • y ∈ S := by
        intro m y hy
        induction hy using Submodule.iSup_induction' with
        | mem r z hz => exact Submodule.mem_iSup_of_mem r (hL_h r m hz)
        | zero => simp
        | add a b _ _ ha hb => rw [smul_add]; exact S.add_mem ha hb
      have hS_xp : ∀ {y : V}, y ∈ S → sl2E 0 • y ∈ S := by
        intro y hy
        induction hy using Submodule.iSup_induction' with
        | mem r z hz => exact Submodule.mem_iSup_of_mem (r + 1) (hL_xp r 0 hz)
        | zero => simp
        | add a b _ _ ha hb => rw [smul_add]; exact S.add_mem ha hb
      have hS_xm : ∀ {y : V}, y ∈ S → sl2F 0 • y ∈ S := by
        intro y hy
        induction hy using Submodule.iSup_induction' with
        | mem r z hz =>
          cases r with
          | zero =>
            rw [hN0_xm 0 (hM'_le hz)]
            exact S.zero_mem
          | succ r =>
            exact Submodule.mem_iSup_of_mem r (hL_xm r 0 hz)
        | zero => simp
        | add a b _ _ ha hb => rw [smul_add]; exact S.add_mem ha hb
      exact submodule_eq_of_chain_simple hsimp (cartanSpan_le_sl2WeightSpace hx_ws)
        hM'_le hM'_ne L rfl
        (fun r hr ↦ ⟨ν + 2 * (r : ℂ), fun heq ↦ hr (Nat.cast_eq_zero.mp
          ((mul_eq_zero.mp (show (2 : ℂ) * (r : ℂ) = 0 by
            linear_combination heq)).resolve_left two_ne_zero)), hL_ws r⟩)
        hS_xp hS_xm (hS_h 0) (hS_h 1))
  exact h_not_lw ((isLowestWeightModule_iff V).mpr
    ⟨μ, (isSl2LowestWeightModule_iff V μ).mpr
      ⟨x, hx_ne, span_y_eq_top_of_ne_zero hsimp hx_ne, hxm_all, hμ⟩⟩)

/-- A nonzero common $H$-eigenvector in a simple non-lowest-weight
$\mathrm{Y}(\mathfrak{sl}_{2})$-module cannot be annihilated by $X_0^-$. -/
theorem exists_xMinus_annihilated_impossible (hsimp : IsSimpleModule YangianSl2 V)
    (h_not_lw : ¬ IsLowestWeightModule V) {ν : ℂ} {x : V} (hx_ws : x ∈ sl2WeightSpace V ν)
    (hx_ne : x ≠ 0) (hx_eig : ∀ m : ℕ, ∃ c : ℂ, sl2H m • x = c • x)
    (hx_xm0 : sl2F 0 • x = 0) : False := by
  choose μ hx_μ using hx_eig
  have hxm_all : ∀ n : ℕ, sl2F n • x = 0 := by
    intro n
    induction n with
    | zero => exact hx_xm0
    | succ k ih =>
      have hs := congr_arg (fun a : YangianSl2 ↦ a • x) (lemma2_4_step_xMinus k)
      rw [neg_smul, smul_assoc, bracket_def, sub_smul, mul_smul, mul_smul, ih, smul_zero,
        zero_sub] at hs
      have ht : (sl2H 1 - ((1 : ℂ) / 2) • (sl2H 0 ^ 2)) • x =
          (μ 1 - ((1 : ℂ) / 2) * (μ 0 * μ 0)) • x := by
        rw [sub_smul, smul_assoc, pow_two, mul_smul, hx_μ 1, hx_μ 0, y_smul_c_smul, hx_μ 0,
          smul_smul, smul_smul, ← sub_smul, mul_assoc]
      rw [ht, y_smul_c_smul, ih, smul_zero, neg_zero, smul_zero, neg_zero] at hs
      exact hs
  exact exists_all_xMinus_annihilated_impossible hsimp h_not_lw hx_ws hx_ne hxm_all

/-- In a simple non-lowest-weight $\mathrm{Y}(\mathfrak{sl}_{2})$-module, no nonzero weight
space $V_\nu$ is annihilated by $X_0^-$. -/
theorem exists_xMinus_annihilated_weightSpace_impossible (hsimp : IsSimpleModule YangianSl2 V)
    (h_not_lw : ¬ IsLowestWeightModule V) {ν : ℂ} {x : V} (hx_ws : x ∈ sl2WeightSpace V ν)
    (hx_ne : x ≠ 0) (hws_xm0 : ∀ y ∈ sl2WeightSpace V ν, sl2F 0 • y = 0) : False := by
  have hws_all : ∀ (n : ℕ) {y : V}, y ∈ sl2WeightSpace V ν → sl2F n • y = 0 := by
    intro n
    induction n with
    | zero => intro y hy; exact hws_xm0 y hy
    | succ k ih =>
      intro y hy
      have hs := congr_arg (fun a : YangianSl2 ↦ a • y) (lemma2_4_step_xMinus k)
      rw [neg_smul, smul_assoc, bracket_def, sub_smul, mul_smul, mul_smul, ih hy, smul_zero,
        zero_sub] at hs
      have ht : (sl2H 1 - ((1 : ℂ) / 2) • (sl2H 0 ^ 2)) • y ∈ sl2WeightSpace V ν := by
        rw [sub_smul, smul_assoc, pow_two, mul_smul]
        exact (sl2WeightSpace V ν).sub_mem (lemma2_9_h_mem hy 1)
          ((sl2WeightSpace V ν).smul_mem _ (lemma2_9_h_mem (lemma2_9_h_mem hy 0) 0))
      rw [ih ht, neg_zero, smul_zero, neg_zero] at hs
      exact hs
  exact exists_all_xMinus_annihilated_impossible hsimp h_not_lw hx_ws hx_ne
    fun n ↦ hws_all n hx_ws

end Section4Annihilation

end Papers.arxiv_2207_04432
