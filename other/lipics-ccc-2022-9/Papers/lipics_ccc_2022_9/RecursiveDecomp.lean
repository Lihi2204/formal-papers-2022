module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harm Derksen, Visu Makam, Jeroen Zuiddam,
   "Subrank and Optimal Reduction of Scalar Multiplications to Generic Tensors",
   lipics-ccc-2022-9, DOI: https://doi.org/10.4230/LIPIcs.CCC.2022.9. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2022_9.Defs
public import PaperLib.LinearAlgebra.PiTensorProduct.Basic

import Papers.lipics_ccc_2022_9.DirectSumDecomp
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases

/-!
# Recursive Tensor Space Decompositions (Theorems 7–8, Lemmas 22–23, 26–27)

Formalization of the base 2×2×2 and 3×3×3 decompositions, the negative 2-tensor remark, the
blow-up lemma, and the recursive all-order decomposition from Harm Derksen, Visu Makam, and
Jeroen Zuiddam, *Subrank and Optimal Reduction of Scalar Multiplications to Generic Tensors*
(LIPIcs CCC 2022, DOI `10.4230/LIPIcs.CCC.2022.9`, §1.2, §3, and §4.2).
-/

public section

namespace Papers.lipics_ccc_2022_9

open scoped PiTensorProduct TensorProduct

/-! ### Helper equivalences and sum identities -/

private lemma mem_iSup_fin_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {k : ℕ} (M : Fin k → Submodule K V) (v : V) :
    v ∈ ⨆ i, M i ↔ ∃ f : ∀ i, M i, ∑ i, (f i : V) = v := by
  refine ⟨fun hv ↦ ?_, fun ⟨f, hf⟩ ↦ hf ▸ Submodule.sum_mem _ fun i _ ↦
    Submodule.mem_iSup_of_mem i (f i).2⟩
  induction k generalizing v with
  | zero =>
    rw [iSup_of_empty, Submodule.mem_bot] at hv
    exact ⟨fun i ↦ i.elim0, by simp [hv]⟩
  | succ k ih =>
    have hsplit : (⨆ i : Fin (k + 1), M i) = (⨆ i : Fin k, M i.castSucc) ⊔ M (Fin.last k) :=
      le_antisymm (iSup_le (Fin.lastCases le_sup_right
        (fun i ↦ (le_iSup (fun j ↦ M j.castSucc) i).trans le_sup_left)))
        (sup_le (iSup_le fun i ↦ le_iSup M i.castSucc) (le_iSup M (Fin.last k)))
    rw [hsplit, Submodule.mem_sup] at hv
    obtain ⟨u, hu, w, hw, rfl⟩ := hv
    obtain ⟨f, hf⟩ := ih (fun i ↦ M i.castSucc) u hu
    exact ⟨Fin.lastCases ⟨w, hw⟩ f, by simp [Fin.sum_univ_castSucc, hf]⟩

private lemma hasGenericTensorDecomp_cast {K : Type*} [Field K] {d₁ d₂ : ℕ} (h : d₁ = d₂)
    {n₁ a₁ : Fin d₁ → ℕ} {n₂ a₂ : Fin d₂ → ℕ}
    (hn : ∀ j : Fin d₂, n₂ j = n₁ (Fin.cast h.symm j))
    (ha : ∀ j : Fin d₂, a₂ j = a₁ (Fin.cast h.symm j))
    (hdec : HasGenericTensorDecomp K n₁ a₁) :
    HasGenericTensorDecomp K n₂ a₂ := by
  subst h
  have hn' : n₂ = n₁ := funext fun j ↦ by simpa using hn j
  have ha' : a₂ = a₁ := funext fun j ↦ by simpa using ha j
  rwa [hn', ha']

/-! ### Base case `![2, 2, 2] / ![0, 3, 1]` and Lemma 26 -/

section BaseCase

private def mk222 (a b c : Fin 2) : ∀ j : Fin 3, Fin (![2, 2, 2] j)
  | 0 => a
  | 1 => b
  | 2 => c

private def base222Sym00 {K : Type*} [Field K] :
    (∀ j : ({(1 : Fin 3)}ᶜ : Set (Fin 3)), Fin (![2, 2, 2] j)) → K :=
  fun y ↦ if (y ⟨0, by decide⟩).val = 0 ∧ (y ⟨2, by decide⟩).val = 0 then 1 else 0

private def base222Sym11 {K : Type*} [Field K] :
    (∀ j : ({(1 : Fin 3)}ᶜ : Set (Fin 3)), Fin (![2, 2, 2] j)) → K :=
  fun y ↦ if (y ⟨0, by decide⟩).val = 1 ∧ (y ⟨2, by decide⟩).val = 1 then 1 else 0

private def base222Sym01 {K : Type*} [Field K] :
    (∀ j : ({(1 : Fin 3)}ᶜ : Set (Fin 3)), Fin (![2, 2, 2] j)) → K :=
  fun y ↦ if (y ⟨0, by decide⟩).val ≠ (y ⟨2, by decide⟩).val then 1 else 0

private def base222DiagId {K : Type*} [Field K] :
    (∀ j : ({(2 : Fin 3)}ᶜ : Set (Fin 3)), Fin (![2, 2, 2] j)) → K :=
  fun y ↦ if (y ⟨0, by decide⟩).val = (y ⟨1, by decide⟩).val then 1 else 0

private def mkCompl1 (a c : Fin 2) :
    ∀ j : ({(1 : Fin 3)}ᶜ : Set (Fin 3)), Fin (![2, 2, 2] j)
  | ⟨0, _⟩ => a
  | ⟨1, h⟩ => (h rfl).elim
  | ⟨2, _⟩ => c

private def mkCompl2 (a b : Fin 2) :
    ∀ j : ({(2 : Fin 3)}ᶜ : Set (Fin 3)), Fin (![2, 2, 2] j)
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, h⟩ => (h rfl).elim

private lemma lift_mkCompl2 (a b k : Fin 2) :
    Function.subtypeNeLift (M := fun j ↦ Fin (![2, 2, 2] j)) (2 : Fin 3) (mkCompl2 a b) k =
      mk222 a b k := by
  funext j
  fin_cases j
  · exact Function.subtypeNeLift_compl_of_ne (M := fun j ↦ Fin (![2, 2, 2] j))
      (2 : Fin 3) (mkCompl2 a b) k 0 (by decide)
  · exact Function.subtypeNeLift_compl_of_ne (M := fun j ↦ Fin (![2, 2, 2] j))
      (2 : Fin 3) (mkCompl2 a b) k 1 (by decide)
  · exact Function.subtypeNeLift_compl_self (M := fun j ↦ Fin (![2, 2, 2] j))
      (2 : Fin 3) (mkCompl2 a b) k

private lemma lift_mkCompl1 (a j c : Fin 2) :
    Function.subtypeNeLift (M := fun idx ↦ Fin (![2, 2, 2] idx)) (1 : Fin 3) (mkCompl1 a c) j =
      mk222 a j c := by
  funext idx
  fin_cases idx
  · exact Function.subtypeNeLift_compl_of_ne (M := fun idx ↦ Fin (![2, 2, 2] idx))
      (1 : Fin 3) (mkCompl1 a c) j 0 (by decide)
  · exact Function.subtypeNeLift_compl_self (M := fun idx ↦ Fin (![2, 2, 2] idx))
      (1 : Fin 3) (mkCompl1 a c) j
  · exact Function.subtypeNeLift_compl_of_ne (M := fun idx ↦ Fin (![2, 2, 2] idx))
      (1 : Fin 3) (mkCompl1 a c) j 2 (by decide)

/-- Explicit base decomposition `![2, 2, 2] / ![0, 3, 1] ∈ 𝒮` (§4.2, lines 695–716). -/
theorem hasGenericTensorDecomp_two_two_two {K : Type*} [Field K] :
    HasGenericTensorDecomp K ![2, 2, 2] ![0, 3, 1] := by
  rw [hasGenericTensorDecomp_iff_exists_submodules, isDecompParam_iff]
  refine ⟨⟨fun i ↦ by fin_cases i <;> decide, by decide⟩, ?_⟩
  let W₁ : Submodule K ((∀ j : ({(1 : Fin 3)}ᶜ : Set (Fin 3)), Fin (![2, 2, 2] j)) → K) :=
    Submodule.span K (Set.range ![base222Sym00, base222Sym11, base222Sym01])
  let W₂ : Submodule K ((∀ j : ({(2 : Fin 3)}ᶜ : Set (Fin 3)), Fin (![2, 2, 2] j)) → K) :=
    Submodule.span K {base222DiagId}
  have hli1 : LinearIndependent K
      ![(base222Sym00 (K := K)), base222Sym11, base222Sym01] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsum_eval : ∀ y, c 0 * base222Sym00 y + c 1 * base222Sym11 y +
        c 2 * base222Sym01 y = 0 := fun y ↦ by
      have hpt := congrFun hc y
      simpa [Fin.sum_univ_three] using hpt
    have h00 := hsum_eval (mkCompl1 0 0)
    have h11 := hsum_eval (mkCompl1 1 1)
    have h01 := hsum_eval (mkCompl1 0 1)
    have hv00 : base222Sym00 (K := K) (mkCompl1 0 0) = 1 ∧
        base222Sym11 (K := K) (mkCompl1 0 0) = 0 ∧
        base222Sym01 (K := K) (mkCompl1 0 0) = 0 := by
      simp [base222Sym00, base222Sym11, base222Sym01, mkCompl1]
    have hv11 : base222Sym00 (K := K) (mkCompl1 1 1) = 0 ∧
        base222Sym11 (K := K) (mkCompl1 1 1) = 1 ∧
        base222Sym01 (K := K) (mkCompl1 1 1) = 0 := by
      simp [base222Sym00, base222Sym11, base222Sym01, mkCompl1]
    have hv01 : base222Sym00 (K := K) (mkCompl1 0 1) = 0 ∧
        base222Sym11 (K := K) (mkCompl1 0 1) = 0 ∧
        base222Sym01 (K := K) (mkCompl1 0 1) = 1 := by
      simp [base222Sym00, base222Sym11, base222Sym01, mkCompl1]
    rw [hv00.1, hv00.2.1, hv00.2.2] at h00
    rw [hv11.1, hv11.2.1, hv11.2.2] at h11
    rw [hv01.1, hv01.2.1, hv01.2.2] at h01
    simp only [mul_one, mul_zero, add_zero, zero_add] at h00 h11 h01
    fin_cases i <;> [exact h00; exact h11; exact h01]
  have hdim1 : Module.finrank K W₁ = 3 := by
    rw [finrank_span_eq_card hli1, Fintype.card_fin]
  have hdiag_ne : (base222DiagId (K := K)) ≠ 0 := by
    intro h0
    have hpt := congrFun h0 (mkCompl2 0 0)
    simp [base222DiagId, mkCompl2] at hpt
  have hdim2 : Module.finrank K W₂ = 1 := finrank_span_singleton hdiag_ne
  have hW1_sym : ∀ f ∈ W₁, f (mkCompl1 0 1) = f (mkCompl1 1 0) := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t, rfl⟩ := hx
      fin_cases t <;> simp [base222Sym00, base222Sym11, base222Sym01, mkCompl1]
    | zero => rfl
    | add _ _ _ _ ih1 ih2 => simp [ih1, ih2]
    | smul c _ _ ih => simp [ih]
  have hW2_diag : ∀ g ∈ W₂,
      g (mkCompl2 0 1) = 0 ∧ g (mkCompl2 1 0) = 0 ∧ g (mkCompl2 0 0) = g (mkCompl2 1 1) := by
    intro g hg
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hg
    simp [base222DiagId, mkCompl2]
  let W : ∀ i : Fin 3, Submodule K ((∀ j : ({i}ᶜ : Set (Fin 3)), Fin (![2, 2, 2] j)) → K)
    | 0 => ⊥
    | 1 => W₁
    | 2 => W₂
  refine ⟨W, fun i ↦ by fin_cases i <;> [simp [W]; exact hdim1; exact hdim2], ?_⟩
  have hdisj : sliceLift K 1 W₁ ⊓ sliceLift K 2 W₂ = ⊥ := by
    rw [eq_bot_iff]
    intro T hT
    rcases hT with ⟨hT1, hT2⟩
    have h2 : ∀ k : Fin 2,
        sliceAt K 2 k T (mkCompl2 0 1) = 0 ∧
        sliceAt K 2 k T (mkCompl2 1 0) = 0 ∧
        sliceAt K 2 k T (mkCompl2 0 0) = sliceAt K 2 k T (mkCompl2 1 1) :=
      fun k ↦ hW2_diag _ ((mem_sliceLift_iff (K := K)).1 hT2 k)
    have h1 : ∀ j : Fin 2,
        sliceAt K 1 j T (mkCompl1 0 1) = sliceAt K 1 j T (mkCompl1 1 0) :=
      fun j ↦ hW1_sym _ ((mem_sliceLift_iff (K := K)).1 hT1 j)
    have ht : ∀ a b c : Fin 2, T (mk222 a b c) = 0 := by
      have hsat2 (a b : Fin 2) (k : Fin (![2, 2, 2] (2 : Fin 3))) :
          sliceAt K 2 k T (mkCompl2 a b) = T (mk222 a b k) := by
        rw [sliceAt_apply]
        exact congrArg T (lift_mkCompl2 a b k)
      have hsat1 (a : Fin 2) (j : Fin (![2, 2, 2] (1 : Fin 3))) (c : Fin 2) :
          sliceAt K 1 j T (mkCompl1 a c) = T (mk222 a j c) := by
        rw [sliceAt_apply]
        exact congrArg T (lift_mkCompl1 a j c)
      have hp01 : ∀ k : Fin 2, T (mk222 0 1 k) = 0 := fun k ↦ (hsat2 0 1 k).symm.trans (h2 k).1
      have hp10 : ∀ k : Fin 2, T (mk222 1 0 k) = 0 := fun k ↦ (hsat2 1 0 k).symm.trans (h2 k).2.1
      have hpdiag : ∀ k : Fin 2, T (mk222 0 0 k) = T (mk222 1 1 k) := fun k ↦
        (hsat2 0 0 k).symm.trans ((h2 k).2.2.trans (hsat2 1 1 k))
      have hsym : ∀ j : Fin 2, T (mk222 0 j 1) = T (mk222 1 j 0) := fun j ↦
        (hsat1 0 j 1).symm.trans ((h1 j).trans (hsat1 1 j 0))
      have h001 : T (mk222 0 0 1) = 0 := (hsym 0).trans (hp10 0)
      have h111 : T (mk222 1 1 1) = 0 := (hpdiag 1).symm.trans h001
      have h110 : T (mk222 1 1 0) = 0 := (hsym 1).symm.trans (hp01 1)
      have h000 : T (mk222 0 0 0) = 0 := (hpdiag 0).trans h110
      intro a b c
      fin_cases a <;> fin_cases b <;> fin_cases c
      · exact h000
      · exact h001
      · exact hp01 0
      · exact hp01 1
      · exact hp10 0
      · exact hp10 1
      · exact h110
      · exact h111
    rw [Submodule.mem_bot]
    ext x
    have hx : x = mk222 (x 0) (x 1) (x 2) := by
      ext i; fin_cases i <;> rfl
    rw [hx]
    exact ht (x 0) (x 1) (x 2)
  have hsup_dim : Module.finrank K ↥(sliceLift K 1 W₁ ⊔ sliceLift K 2 W₂) = 8 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (sliceLift K 1 W₁) (sliceLift K 2 W₂)
    rw [hdisj, finrank_bot, add_zero, finrank_sliceLift, finrank_sliceLift, hdim1, hdim2] at hsum
    simpa using hsum
  have hamb_dim : Module.finrank K ((∀ j : Fin 3, Fin (![2, 2, 2] j)) → K) = 8 := by
    rw [Module.finrank_pi_fintype]
    simp [Fin.prod_univ_three]
  have hsup_top : sliceLift K 1 W₁ ⊔ sliceLift K 2 W₂ = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hsup_dim.trans hamb_dim.symm)
  refine le_antisymm le_top ?_
  rw [← hsup_top]
  exact sup_le (le_iSup (fun i ↦ sliceLift K i (W i)) 1)
    (le_iSup (fun i ↦ sliceLift K i (W i)) 2)

/-- **Lemma 26 (Base case, §4.2, line 693)**: `![3, 3, 3] / ![3, 3, 3] ∈ 𝒮`. -/
theorem lemma_26 {K : Type*} [Field K] [Infinite K] :
    HasGenericTensorDecomp K ![3, 3, 3] ![3, 3, 3] := by
  have h122 : HasGenericTensorDecomp K ![1, 2, 2] ![0, 0, 2] := by
    have h := hasGenericTensorDecomp_single_full (K := K) ![1, 2, 2]
      (fun i ↦ by fin_cases i <;> decide) 2
    have ha : (fun i : Fin 3 ↦ if i = 2 then
        ∏ j : ({(2 : Fin 3)}ᶜ : Set (Fin 3)), ![1, 2, 2] j else 0) = ![0, 0, 2] := by
      ext i
      have hprod : (∏ j : ({(2 : Fin 3)}ᶜ : Set (Fin 3)), ![1, 2, 2] j) = 2 := by
        let e : ({(2 : Fin 3)}ᶜ : Set (Fin 3)) ≃ Fin 2 :=
          { toFun := fun ⟨j, hj⟩ ↦ ⟨j.val, by fin_cases j <;> simp_all⟩
            invFun := fun k ↦ ⟨k.castSucc, by fin_cases k <;> decide⟩
            left_inv := fun ⟨j, hj⟩ ↦ by fin_cases j <;> [rfl; rfl; exact (hj rfl).elim]
            right_inv := fun k ↦ by fin_cases k <;> rfl }
        rw [Fintype.prod_equiv e _ (fun k ↦ ![1, 2, 2] k.castSucc) fun ⟨j, hj⟩ ↦ by
          fin_cases j <;> [rfl; rfl; exact (hj rfl).elim]]
        simp
      fin_cases i <;> simp [hprod]
    rwa [ha] at h
  have h322 : HasGenericTensorDecomp K ![3, 2, 2] ![0, 3, 3] := by
    have h := lemma_25_at 0 (n₁ := ![2, 2, 2]) (n₂ := ![1, 2, 2])
      (a₁ := ![0, 3, 1]) (a₂ := ![0, 0, 2])
      (fun i hi ↦ by fin_cases i <;> simp_all) rfl hasGenericTensorDecomp_two_two_two h122
    have hn : (fun i : Fin 3 ↦ if i = 0 then ![2, 2, 2] 0 + ![1, 2, 2] 0 else ![2, 2, 2] i) =
        ![3, 2, 2] := by ext i; fin_cases i <;> rfl
    have ha : (fun i : Fin 3 ↦ if i = 0 then ![0, 3, 1] 0 else ![0, 3, 1] i + ![0, 0, 2] i) =
        ![0, 3, 3] := by ext i; fin_cases i <;> rfl
    rwa [hn, ha] at h
  have h311_0 : HasGenericTensorDecomp K ![3, 1, 1] ![1, 0, 0] := by
    have h := hasGenericTensorDecomp_single_full (K := K) ![3, 1, 1]
      (fun i ↦ by fin_cases i <;> decide) 0
    have ha : (fun i : Fin 3 ↦ if i = 0 then
        ∏ j : ({(0 : Fin 3)}ᶜ : Set (Fin 3)), ![3, 1, 1] j else 0) = ![1, 0, 0] := by
      ext i
      have hprod : (∏ j : ({(0 : Fin 3)}ᶜ : Set (Fin 3)), ![3, 1, 1] j) = 1 :=
        Finset.prod_eq_one fun ⟨j, hj⟩ _ ↦ by fin_cases j <;> [exact (hj rfl).elim; rfl; rfl]
      fin_cases i <;> simp [hprod]
    rwa [ha] at h
  have h311_1 : HasGenericTensorDecomp K ![3, 1, 1] ![0, 3, 0] := by
    have h := hasGenericTensorDecomp_single_full (K := K) ![3, 1, 1]
      (fun i ↦ by fin_cases i <;> decide) 1
    have ha : (fun i : Fin 3 ↦ if i = 1 then
        ∏ j : ({(1 : Fin 3)}ᶜ : Set (Fin 3)), ![3, 1, 1] j else 0) = ![0, 3, 0] := by
      ext i
      have hprod : (∏ j : ({(1 : Fin 3)}ᶜ : Set (Fin 3)), ![3, 1, 1] j) = 3 := by
        let e : ({(1 : Fin 3)}ᶜ : Set (Fin 3)) ≃ Fin 2 :=
          { toFun := fun ⟨j, _⟩ ↦ if j = 0 then 0 else 1
            invFun := fun k ↦ if k = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩
            left_inv := fun ⟨j, hj⟩ ↦ by fin_cases j <;> [rfl; exact (hj rfl).elim; rfl]
            right_inv := fun k ↦ by fin_cases k <;> rfl }
        rw [Fintype.prod_equiv e _ (fun k ↦ if k = 0 then 3 else 1) fun ⟨j, hj⟩ ↦ by
          fin_cases j <;> [rfl; exact (hj rfl).elim; rfl]]
        simp
      fin_cases i <;> simp [hprod]
    rwa [ha] at h
  have h311_2 : HasGenericTensorDecomp K ![3, 1, 1] ![0, 0, 3] := by
    have h := hasGenericTensorDecomp_single_full (K := K) ![3, 1, 1]
      (fun i ↦ by fin_cases i <;> decide) 2
    have ha : (fun i : Fin 3 ↦ if i = 2 then
        ∏ j : ({(2 : Fin 3)}ᶜ : Set (Fin 3)), ![3, 1, 1] j else 0) = ![0, 0, 3] := by
      ext i
      have hprod : (∏ j : ({(2 : Fin 3)}ᶜ : Set (Fin 3)), ![3, 1, 1] j) = 3 := by
        let e : ({(2 : Fin 3)}ᶜ : Set (Fin 3)) ≃ Fin 2 :=
          { toFun := fun ⟨j, hj⟩ ↦ ⟨j.val, by fin_cases j <;> simp_all⟩
            invFun := fun k ↦ ⟨k.castSucc, by fin_cases k <;> decide⟩
            left_inv := fun ⟨j, hj⟩ ↦ by fin_cases j <;> [rfl; rfl; exact (hj rfl).elim]
            right_inv := fun k ↦ by fin_cases k <;> rfl }
        rw [Fintype.prod_equiv e _ (fun k ↦ ![3, 1, 1] k.castSucc) fun ⟨j, hj⟩ ↦ by
          fin_cases j <;> [rfl; rfl; exact (hj rfl).elim]]
        simp
      fin_cases i <;> simp [hprod]
    rwa [ha] at h
  have h312 : HasGenericTensorDecomp K ![3, 1, 2] ![1, 3, 0] := by
    have h := lemma_25_at 2 (n₁ := ![3, 1, 1]) (n₂ := ![3, 1, 1])
      (a₁ := ![1, 0, 0]) (a₂ := ![0, 3, 0]) (fun _ _ ↦ rfl) rfl h311_0 h311_1
    have hn : (fun i : Fin 3 ↦ if i = 2 then ![3, 1, 1] 2 + ![3, 1, 1] 2 else ![3, 1, 1] i) =
        ![3, 1, 2] := by ext i; fin_cases i <;> rfl
    have ha : (fun i : Fin 3 ↦ if i = 2 then ![1, 0, 0] 2 else ![1, 0, 0] i + ![0, 3, 0] i) =
        ![1, 3, 0] := by ext i; fin_cases i <;> rfl
    rwa [hn, ha] at h
  have h332 : HasGenericTensorDecomp K ![3, 3, 2] ![1, 3, 3] := by
    have h := lemma_25_at 1 (n₁ := ![3, 2, 2]) (n₂ := ![3, 1, 2])
      (a₁ := ![0, 3, 3]) (a₂ := ![1, 3, 0])
      (fun i hi ↦ by fin_cases i <;> simp_all) rfl h322 h312
    have hn : (fun i : Fin 3 ↦ if i = 1 then ![3, 2, 2] 1 + ![3, 1, 2] 1 else ![3, 2, 2] i) =
        ![3, 3, 2] := by ext i; fin_cases i <;> rfl
    have ha : (fun i : Fin 3 ↦ if i = 1 then ![0, 3, 3] 1 else ![0, 3, 3] i + ![1, 3, 0] i) =
        ![1, 3, 3] := by ext i; fin_cases i <;> rfl
    rwa [hn, ha] at h
  have h321 : HasGenericTensorDecomp K ![3, 2, 1] ![1, 0, 3] := by
    have h := lemma_25_at 1 (n₁ := ![3, 1, 1]) (n₂ := ![3, 1, 1])
      (a₁ := ![1, 0, 0]) (a₂ := ![0, 0, 3]) (fun _ _ ↦ rfl) rfl h311_0 h311_2
    have hn : (fun i : Fin 3 ↦ if i = 1 then ![3, 1, 1] 1 + ![3, 1, 1] 1 else ![3, 1, 1] i) =
        ![3, 2, 1] := by ext i; fin_cases i <;> rfl
    have ha : (fun i : Fin 3 ↦ if i = 1 then ![1, 0, 0] 1 else ![1, 0, 0] i + ![0, 0, 3] i) =
        ![1, 0, 3] := by ext i; fin_cases i <;> rfl
    rwa [hn, ha] at h
  have h331 : HasGenericTensorDecomp K ![3, 3, 1] ![2, 0, 3] := by
    have h := lemma_25_at 1 (n₁ := ![3, 2, 1]) (n₂ := ![3, 1, 1])
      (a₁ := ![1, 0, 3]) (a₂ := ![1, 0, 0])
      (fun i hi ↦ by fin_cases i <;> simp_all) rfl h321 h311_0
    have hn : (fun i : Fin 3 ↦ if i = 1 then ![3, 2, 1] 1 + ![3, 1, 1] 1 else ![3, 2, 1] i) =
        ![3, 3, 1] := by ext i; fin_cases i <;> rfl
    have ha : (fun i : Fin 3 ↦ if i = 1 then ![1, 0, 3] 1 else ![1, 0, 3] i + ![1, 0, 0] i) =
        ![2, 0, 3] := by ext i; fin_cases i <;> rfl
    rwa [hn, ha] at h
  have h333 := lemma_25_at 2 (n₁ := ![3, 3, 1]) (n₂ := ![3, 3, 2])
    (a₁ := ![2, 0, 3]) (a₂ := ![1, 3, 3])
    (fun i hi ↦ by fin_cases i <;> simp_all) rfl h331 h332
  have hn : (fun i : Fin 3 ↦ if i = 2 then ![3, 3, 1] 2 + ![3, 3, 2] 2 else ![3, 3, 1] i) =
      ![3, 3, 3] := by ext i; fin_cases i <;> rfl
  have ha : (fun i : Fin 3 ↦ if i = 2 then ![2, 0, 3] 2 else ![2, 0, 3] i + ![1, 3, 3] i) =
      ![3, 3, 3] := by ext i; fin_cases i <;> rfl
  rwa [hn, ha] at h333

end BaseCase

/-! ### Theorem 7, Lemma 22, and negative 2-tensor remark -/

section ThreeTensor

/-- **Lemma 22 (§3, line 629)**: generic 3-dimensional matrix subspaces `X₁, X₂, X₃ ⊆ Mat_{3,3}`
satisfy `X₁[1] + X₂[2] + X₃[3] = K^{3,3,3}`. -/
theorem lemma_22 {K : Type*} [Field K] [Infinite K] :
    HasGenericSliceCover K (cubeDims 3 3) (fun _ ↦ 3) := by
  have h := (hasGenericTensorDecomp_iff.mp (lemma_26 (K := K))).2
  have hcube : cubeDims 3 3 = ![3, 3, 3] := by ext i; fin_cases i <;> rfl
  have ha : (fun _ : Fin 3 ↦ 3) = ![3, 3, 3] := by ext i; fin_cases i <;> rfl
  rwa [hcube, ha]

/-- **Theorem 7 (§1.2, line 141)**: there exist 3-dimensional matrix subspaces
`Xᵢ ⊆ Mat_{3,3}(K)` such that `K^{3,3,3} = X₀[0] + X₁[1] + X₂[2]`. -/
theorem theorem_7 {K : Type*} [Field K] [Infinite K] :
    ∃ X : Fin 3 → Submodule K (Matrix (Fin 3) (Fin 3) K),
      (∀ i, Module.finrank K (X i) = 3) ∧ ⨆ i, matSliceLift K i (X i) = ⊤ := by
  obtain ⟨W, hdim, hcov⟩ := hasGenericSliceCover_iff_exists_submodules.mp (lemma_22 (K := K))
  refine ⟨fun i ↦ (W i).map (matEquivCompl K i 3).symm.toLinearMap, fun i ↦ ?_, ?_⟩
  · rw [LinearEquiv.finrank_map_eq, hdim i]
  · have heq : ∀ i : Fin 3, matSliceLift K i ((W i).map (matEquivCompl K i 3).symm.toLinearMap) =
        sliceLift K i (W i) := fun i ↦ by
      rw [matSliceLift_eq, ← Submodule.map_comp]
      simp [LinearEquiv.comp_coe]
    simpa [heq] using hcov

/-- **Negative 2-tensor remark (§1.2, line 149)**: for any `m > 0`, no `(m, m)`-dimensional pair
of row/column subspaces `X₀, X₁` can span `K^{2m, 2m}` via `X₀[0] + X₁[1]`. -/
theorem not_matrix_slice_decomp {K : Type*} [Field K] {m : ℕ} (hm : 0 < m)
    (X₀ : Submodule K ((∀ _ : ({(0 : Fin 2)}ᶜ : Set (Fin 2)), Fin (2 * m)) → K))
    (X₁ : Submodule K ((∀ _ : ({(1 : Fin 2)}ᶜ : Set (Fin 2)), Fin (2 * m)) → K))
    (h0 : Module.finrank K X₀ = m) (h1 : Module.finrank K X₁ = m) :
    sliceLift K (0 : Fin 2) (n := cubeDims 2 (2 * m)) X₀ ⊔
      sliceLift K (1 : Fin 2) (n := cubeDims 2 (2 * m)) X₁ ≠ ⊤ := by
  have hne0 : X₀ ≠ ⊥ := by intro h; rw [h, finrank_bot] at h0; omega
  have hne1 : X₁ ≠ ⊥ := by intro h; rw [h, finrank_bot] at h1; omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne0
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne1
  let v0 : Fin (2 * m) → K := fun a ↦ v (fun _ ↦ a)
  let w1 : Fin (2 * m) → K := fun b ↦ w (fun _ ↦ b)
  let T : (∀ _ : Fin 2, Fin (2 * m)) → K := fun x ↦ v0 (x 0) * w1 (x 1)
  have hv0_nz : ∃ a : Fin (2 * m), v0 a ≠ 0 := by
    by_contra h
    push Not at h
    apply hv0
    ext y
    have hy : y = fun _ ↦ y ⟨0, by decide⟩ := by
      ext ⟨j, hj⟩; fin_cases j <;> [rfl; exact (hj rfl).elim]
    rw [hy]
    exact h _
  have hw1_nz : ∃ b : Fin (2 * m), w1 b ≠ 0 := by
    by_contra h
    push Not at h
    apply hw0
    ext y
    have hy : y = fun _ ↦ y ⟨1, by decide⟩ := by
      ext ⟨j, hj⟩; fin_cases j <;> [exact (hj rfl).elim; rfl]
    rw [hy]
    exact h _
  have hT_nz : T ≠ 0 := by
    obtain ⟨a, ha⟩ := hv0_nz
    obtain ⟨b, hb⟩ := hw1_nz
    intro h0T
    have hpt := congrFun h0T ![a, b]
    simp only [T, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, mul_eq_zero] at hpt
    exact hpt.elim ha hb
  have hT_mem0 : T ∈ sliceLift K (0 : Fin 2) (n := cubeDims 2 (2 * m)) X₀ := by
    rw [mem_sliceLift_iff]
    intro a
    have hslice : sliceAt K (0 : Fin 2) (n := cubeDims 2 (2 * m)) a T = v0 a • w := by
      ext y
      simp only [sliceAt_apply, T, Pi.smul_apply, smul_eq_mul, w1]
      rw [Function.subtypeNeLift_compl_self]
      congr 1
      have h1 : Function.subtypeNeLift (M := fun _ ↦ Fin (2 * m)) (0 : Fin 2) y a 1 =
          y ⟨1, by decide⟩ :=
        Function.subtypeNeLift_compl_of_ne (M := fun _ ↦ Fin (2 * m)) (0 : Fin 2) y a 1 (by decide)
      rw [h1]
      congr 1
      ext ⟨j, hj⟩
      fin_cases j <;> [exact (hj rfl).elim; rfl]
    rw [hslice]
    exact X₀.smul_mem _ hw
  have hT_mem1 : T ∈ sliceLift K (1 : Fin 2) (n := cubeDims 2 (2 * m)) X₁ := by
    rw [mem_sliceLift_iff]
    intro b
    have hslice : sliceAt K (1 : Fin 2) (n := cubeDims 2 (2 * m)) b T = w1 b • v := by
      ext y
      simp only [sliceAt_apply, T, Pi.smul_apply, smul_eq_mul, v0]
      rw [Function.subtypeNeLift_compl_self, mul_comm]
      congr 1
      have h0' : Function.subtypeNeLift (M := fun _ ↦ Fin (2 * m)) (1 : Fin 2) y b 0 =
          y ⟨0, by decide⟩ :=
        Function.subtypeNeLift_compl_of_ne (M := fun _ ↦ Fin (2 * m)) (1 : Fin 2) y b 0 (by decide)
      rw [h0']
      congr 1
      ext ⟨j, hj⟩
      fin_cases j <;> [rfl; exact (hj rfl).elim]
    rw [hslice]
    exact X₁.smul_mem _ hv
  have hinf_pos : 0 < Module.finrank K
      ↥(sliceLift K (0 : Fin 2) (n := cubeDims 2 (2 * m)) X₀ ⊓
        sliceLift K (1 : Fin 2) (n := cubeDims 2 (2 * m)) X₁) := by
    rw [Module.finrank_pos_iff]
    exact ⟨⟨⟨T, hT_mem0, hT_mem1⟩, 0, fun h ↦ hT_nz (congrArg Subtype.val h)⟩⟩
  have hsup_lt : Module.finrank K
      ↥(sliceLift K (0 : Fin 2) (n := cubeDims 2 (2 * m)) X₀ ⊔
        sliceLift K (1 : Fin 2) (n := cubeDims 2 (2 * m)) X₁) < (2 * m) * (2 * m) := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq
      (sliceLift K (0 : Fin 2) (n := cubeDims 2 (2 * m)) X₀)
      (sliceLift K (1 : Fin 2) (n := cubeDims 2 (2 * m)) X₁)
    rw [finrank_sliceLift, finrank_sliceLift, h0, h1] at hsum
    change _ + _ = 2 * m * m + 2 * m * m at hsum
    have : 2 * m * m + 2 * m * m = (2 * m) * (2 * m) := by ring
    linarith
  intro htop
  have hdim_top : Module.finrank K ((∀ _ : Fin 2, Fin (2 * m)) → K) = (2 * m) * (2 * m) := by
    rw [Module.finrank_pi_fintype]
    simp [sq]
  have heq := congrArg (fun S : Submodule K ((∀ _ : Fin 2, Fin (2 * m)) → K) ↦
    Module.finrank K ↥S) htop
  rw [finrank_top, hdim_top] at heq
  exact hsup_lt.ne heq

end ThreeTensor

/-! ### Lemma 23: Blow-up construction (§3, line 633) -/

section BlowUp

/-- **Lemma 23 (General blow-up)**: if `(n, a) ∈ 𝒮` and `d > 0`, then
`(d * n, d^(k - 1) * a) ∈ 𝒮`. -/
theorem lemma_23_general {K : Type*} [Field K] {k : ℕ} (n a : Fin k → ℕ)
    {d : ℕ} (hd : 0 < d) (h : HasGenericTensorDecomp K n a) :
    HasGenericTensorDecomp K (fun i ↦ d * n i) (fun i ↦ d ^ (k - 1) * a i) := by
  rw [hasGenericTensorDecomp_iff_exists_submodules] at h ⊢
  obtain ⟨hp, Y, hdim, hcov⟩ := h
  rw [isDecompParam_iff] at hp ⊢
  cases k with
  | zero =>
    have h01 := hp.2
    simp at h01
  | succ k' =>
    have hparam : (∀ i : Fin (k' + 1), 0 < d * n i) ∧
        ∑ i : Fin (k' + 1), (d ^ (k' + 1 - 1) * a i) * (d * n i) =
          ∏ i : Fin (k' + 1), d * n i := by
      refine ⟨fun i ↦ Nat.mul_pos hd (hp.1 i), ?_⟩
      simp only [Nat.succ_sub_one]
      have hterm : ∀ i : Fin (k' + 1), d ^ k' * a i * (d * n i) = d ^ (k' + 1) * (a i * n i) :=
        fun i ↦ by rw [pow_succ]; ring
      simp_rw [hterm, ← Finset.mul_sum, hp.2, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    refine ⟨hparam, ?_⟩
    let eCompl (i : Fin (k' + 1)) :
        ((∀ j : ({i}ᶜ : Set (Fin (k' + 1))), Fin (d * n j)) → K) ≃ₗ[K]
          ((({i}ᶜ : Set (Fin (k' + 1))) → Fin d) →
            ((∀ j : ({i}ᶜ : Set (Fin (k' + 1))), Fin (n j)) → K)) :=
      { toFun := fun S u y ↦ S fun j ↦ finProdFinEquiv (u j, y j)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun F z ↦
          F (fun j ↦ (finProdFinEquiv.symm (z j)).1) (fun j ↦ (finProdFinEquiv.symm (z j)).2)
        left_inv := fun S ↦ by ext z; dsimp; simp only [finProdFinEquiv.apply_symm_apply]
        right_inv := fun F ↦ by ext u y; simp }
    let piSub (i : Fin (k' + 1)) :
        Submodule K ((({i}ᶜ : Set (Fin (k' + 1))) → Fin d) →
          ((∀ j : ({i}ᶜ : Set (Fin (k' + 1))), Fin (n j)) → K)) :=
      Submodule.pi Set.univ fun _ ↦ Y i
    let X : ∀ i : Fin (k' + 1),
        Submodule K ((∀ j : ({i}ᶜ : Set (Fin (k' + 1))), Fin (d * n j)) → K) :=
      fun i ↦ (piSub i).map (eCompl i).symm.toLinearMap
    refine ⟨X, fun i ↦ ?_, ?_⟩
    · let piEquiv : ↥(piSub i) ≃ₗ[K] ((({i}ᶜ : Set (Fin (k' + 1))) → Fin d) → ↥(Y i)) :=
        { toFun := fun f u ↦ ⟨f.1 u, f.2 u (Set.mem_univ u)⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          invFun := fun g ↦ ⟨fun u ↦ (g u).1, fun u _ ↦ (g u).2⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hcard : Fintype.card ({i}ᶜ : Set (Fin (k' + 1))) = k' := by
        rw [show Fintype.card ({i}ᶜ : Set (Fin (k' + 1))) =
            Fintype.card {x : Fin (k' + 1) // ¬ x = i} from rfl,
          Fintype.card_subtype_compl, Fintype.card_fin]
        simp
      rw [LinearEquiv.finrank_map_eq, piEquiv.finrank_eq, Module.finrank_pi_fintype]
      simp [hdim i, hcard]
    · refine le_antisymm le_top fun T _ ↦ ?_
      have hdecomp : ∀ u : Fin (k' + 1) → Fin d,
          ∃ f : ∀ i : Fin (k' + 1), sliceLift K i (Y i),
            ∑ i, (f i : (∀ j, Fin (n j)) → K) =
              fun y ↦ T fun j ↦ finProdFinEquiv (u j, y j) :=
        fun u ↦ (mem_iSup_fin_iff (fun i ↦ sliceLift K i (Y i)) _).1 (by rw [hcov]; trivial)
      choose f hf using hdecomp
      let Tpart (i : Fin (k' + 1)) : (∀ j, Fin (d * n j)) → K :=
        fun x ↦ (f (fun j ↦ (finProdFinEquiv.symm (x j)).1) i).1
          (fun j ↦ (finProdFinEquiv.symm (x j)).2)
      have hsum : ∑ i : Fin (k' + 1), Tpart i = T := by
        ext x
        rw [Finset.sum_apply]
        have hpt := congrFun (hf fun j ↦ (finProdFinEquiv.symm (x j)).1)
          (fun j ↦ (finProdFinEquiv.symm (x j)).2)
        rw [Finset.sum_apply] at hpt
        dsimp only [Tpart]
        rw [hpt]
        congr 1
        funext j
        exact finProdFinEquiv.apply_symm_apply (x j)
      rw [← hsum]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i ?_
      rw [mem_sliceLift_iff]
      intro c
      refine ⟨eCompl i (sliceAt K i c (Tpart i)), fun u _ ↦ ?_, (eCompl i).symm_apply_apply _⟩
      let c₁ := (finProdFinEquiv.symm c).1
      let c₂ := (finProdFinEquiv.symm c).2
      let u' : Fin (k' + 1) → Fin d := Function.subtypeNeLift i u c₁
      have hmem := (mem_sliceLift_iff (K := K)).1 (f u' i).2 c₂
      have heq : eCompl i (sliceAt K i c (Tpart i)) u = sliceAt K i c₂ (f u' i).1 := by
        refine funext fun (y : ∀ j : ({i}ᶜ : Set (Fin (k' + 1))), Fin (n j)) ↦ ?_
        change sliceAt K i c (Tpart i) (fun j ↦ finProdFinEquiv (u j, y j)) =
          sliceAt K i c₂ (f u' i).1 y
        rw [sliceAt_apply, sliceAt_apply]
        dsimp only [Tpart]
        have hsub_self : Function.subtypeNeLift (M := fun k ↦ Fin (d * n k)) i
            (fun l ↦ finProdFinEquiv (u l, y l)) c i = c :=
          Function.subtypeNeLift_compl_self (M := fun k ↦ Fin (d * n k)) i
            (fun l ↦ finProdFinEquiv (u l, y l)) c
        have hsub_ne : ∀ (j : Fin (k' + 1)) (hj : j ≠ i),
            Function.subtypeNeLift (M := fun k ↦ Fin (d * n k)) i
              (fun l ↦ finProdFinEquiv (u l, y l)) c j =
              finProdFinEquiv (u ⟨j, hj⟩, y ⟨j, hj⟩) :=
          fun j hj ↦ Function.subtypeNeLift_compl_of_ne (M := fun k ↦ Fin (d * n k)) i
            (fun l ↦ finProdFinEquiv (u l, y l)) c j hj
        have hfst : (fun j ↦ (finProdFinEquiv.symm (Function.subtypeNeLift
            (M := fun k ↦ Fin (d * n k)) i
            (fun l ↦ finProdFinEquiv (u l, y l)) c j)).1) = u' := by
          funext j
          by_cases hj : j = i
          · subst hj
            dsimp only [u', c₁]
            rw [hsub_self, Function.subtypeNeLift_compl_self]
          · dsimp only [u']
            rw [hsub_ne j hj, finProdFinEquiv.symm_apply_apply,
              Function.subtypeNeLift_compl_of_ne (M := fun _ ↦ Fin d) i u c₁ j hj]
        have hsnd : (fun j ↦ (finProdFinEquiv.symm (Function.subtypeNeLift
            (M := fun k ↦ Fin (d * n k)) i
            (fun l ↦ finProdFinEquiv (u l, y l)) c j)).2) =
            Function.subtypeNeLift (M := fun k ↦ Fin (n k)) i y c₂ := by
          funext j
          by_cases hj : j = i
          · subst hj
            dsimp only [c₂]
            rw [hsub_self, Function.subtypeNeLift_compl_self]
          · rw [hsub_ne j hj, finProdFinEquiv.symm_apply_apply,
              Function.subtypeNeLift_compl_of_ne (M := fun k ↦ Fin (n k)) i y c₂ j hj]
        have hpair : ((fun j ↦ (finProdFinEquiv.symm (Function.subtypeNeLift
            (M := fun k ↦ Fin (d * n k)) i
            (fun l ↦ finProdFinEquiv (u l, y l)) c j)).1),
            (fun j ↦ (finProdFinEquiv.symm (Function.subtypeNeLift
            (M := fun k ↦ Fin (d * n k)) i
            (fun l ↦ finProdFinEquiv (u l, y l)) c j)).2)) =
            (u', Function.subtypeNeLift (M := fun k ↦ Fin (n k)) i y c₂) :=
          Prod.ext hfst hsnd
        exact congrArg (fun p : (Fin (k' + 1) → Fin d) × (∀ j, Fin (n j)) ↦ (f p.1 i).1 p.2)
          hpair
      rwa [heq]

/-- Blown-up decomposition `(3d, 3d, 3d) / (3d², 3d², 3d²) ∈ 𝒮` for all `d > 0`. -/
theorem lemma_23_decomp {K : Type*} [Field K] [Infinite K] {d : ℕ} (hd : 0 < d) :
    HasGenericTensorDecomp K (cubeDims 3 (3 * d)) (fun _ ↦ 3 * d ^ 2) := by
  have h := lemma_23_general ![3, 3, 3] ![3, 3, 3] hd (lemma_26 (K := K))
  have hn : (fun i : Fin 3 ↦ d * ![3, 3, 3] i) = cubeDims 3 (3 * d) := by
    ext i; fin_cases i <;> simp [mul_comm]
  have ha : (fun i : Fin 3 ↦ d ^ (3 - 1) * ![3, 3, 3] i) = fun _ ↦ 3 * d ^ 2 := by
    ext i; fin_cases i <;> simp [mul_comm]
  rwa [hn, ha] at h

/-- **Lemma 23 (§3, line 633)**: generic `3d²`-dimensional subspaces of `Mat_{3d,3d}(K)` cover
`K^{3d,3d,3d}` for all `d > 0`. -/
theorem lemma_23 {K : Type*} [Field K] [Infinite K] {d : ℕ} (hd : 0 < d) :
    HasGenericSliceCover K (cubeDims 3 (3 * d)) (fun _ ↦ 3 * d ^ 2) :=
  (hasGenericTensorDecomp_iff.mp (lemma_23_decomp hd)).2

end BlowUp

/-! ### Concatenation, Lemma 27, and Theorem 8 -/

section AllOrder

/-- Concatenation `⊙` of parameter tuples (`paper.md:728–738`). -/
def concatDecomp {d₁ d₂ : ℕ} (f : Fin d₁ → ℕ) (g : Fin d₂ → ℕ) : Fin (d₁ + d₂) → ℕ :=
  Fin.append f g

@[simp]
theorem concatDecomp_left {d₁ d₂ : ℕ} (f : Fin d₁ → ℕ) (g : Fin d₂ → ℕ) (i : Fin d₁) :
    concatDecomp f g (Fin.castAdd d₂ i) = f i :=
  Fin.append_left f g i

@[simp]
theorem concatDecomp_right {d₁ d₂ : ℕ} (f : Fin d₁ → ℕ) (g : Fin d₂ → ℕ) (j : Fin d₂) :
    concatDecomp f g (Fin.natAdd d₁ j) = g j :=
  Fin.append_right f g j

private lemma concatDecomp_apply {d₁ d₂ : ℕ} (f : Fin d₁ → ℕ) (g : Fin d₂ → ℕ)
    (x : Fin (d₁ + d₂)) :
    concatDecomp f g x =
      if h : x.val < d₁ then f ⟨x.val, h⟩
      else g ⟨x.val - d₁, by have := x.isLt; omega⟩ := by
  by_cases h : x.val < d₁
  · have hx : x = Fin.castAdd d₂ ⟨x.val, h⟩ := Fin.ext rfl
    conv_lhs => rw [hx]
    rw [concatDecomp_left]
    symm
    exact dite_eq_left h
  · have hx : x = Fin.natAdd d₁ ⟨x.val - d₁, by have := x.isLt; omega⟩ :=
      Fin.ext (by dsimp; omega)
    conv_lhs => rw [hx]
    rw [concatDecomp_right]
    symm
    exact dite_eq_right h

/-- `k`-fold repeated concatenation `⊙ k` of parameter tuples (`paper.md:744–757`). -/
def repDecomp (k d : ℕ) (f : Fin d → ℕ) : Fin (k * d) → ℕ :=
  fun x ↦ f (finProdFinEquiv.symm x).2

@[simp]
theorem repDecomp_apply (k d : ℕ) (f : Fin d → ℕ) (i : Fin k) (j : Fin d) :
    repDecomp k d f (finProdFinEquiv (i, j)) = f j := by
  simp [repDecomp]

private lemma sum_fin_ite_lt (n k c : ℕ) (hk : k ≤ n) :
    (∑ i : Fin n, if i.val < k then c else 0) = k * c := by
  have hcard : (Finset.univ.filter fun i : Fin n ↦ i.val < k).card = k := by
    let e : {i : Fin n // i.val < k} ≃ Fin k :=
      { toFun := fun ⟨i, hi⟩ ↦ ⟨i.val, hi⟩
        invFun := fun j ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩, j.isLt⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_subtype]
    exact (Fintype.card_congr e).trans (Fintype.card_fin k)
  simp [Finset.sum_ite, hcard]

private lemma sum_fin_ite_gt (n k c : ℕ) (hk : k < n) :
    (∑ i : Fin n, if k < i.val then c else 0) = (n - (k + 1)) * c := by
  have hcard : (Finset.univ.filter fun i : Fin n ↦ k < i.val).card = n - (k + 1) := by
    let e : {i : Fin n // k < i.val} ≃ Fin (n - (k + 1)) :=
      { toFun := fun ⟨i, hi⟩ ↦ ⟨i.val - (k + 1), by have := i.isLt; omega⟩
        invFun := fun j ↦ ⟨⟨j.val + (k + 1), by have := j.isLt; omega⟩, by dsimp; omega⟩
        left_inv := fun ⟨i, hi⟩ ↦ Subtype.ext (Fin.ext (by dsimp; omega))
        right_inv := fun j ↦ Fin.ext (by dsimp; omega) }
    rw [← Fintype.card_subtype]
    exact (Fintype.card_congr e).trans (Fintype.card_fin (n - (k + 1)))
  simp [Finset.sum_ite, hcard]

private lemma sum_fin_ite_eq (n k c : ℕ) (hk : k < n) :
    (∑ i : Fin n, if i.val = k then c else 0) = c := by
  have hsing : (Finset.univ.filter fun i : Fin n ↦ i.val = k) = {⟨k, hk⟩} := by
    ext i; simp [Fin.ext_iff]
  simp [Finset.sum_ite, hsing]

private lemma hasGenericTensorDecomp_replicate_one {K : Type*} [Field K] :
    ∀ (r d₀ b₀ : ℕ) (n₀ a₀ : Fin d₀ → ℕ),
      HasGenericTensorDecomp K (Fin.snoc n₀ 1) (Fin.snoc a₀ ((r + 1) * b₀)) →
        HasGenericTensorDecomp K
          (concatDecomp n₀ (fun _ : Fin (r + 1) ↦ 1))
          (concatDecomp a₀ (fun _ : Fin (r + 1) ↦ b₀))
  | 0, d₀, b₀, n₀, a₀, h => by
    refine hasGenericTensorDecomp_cast rfl (fun j ↦ ?_) (fun j ↦ ?_) h
    · rw [concatDecomp_apply]
      split_ifs with hj
      · have hj' : (Fin.cast rfl.symm j) = (⟨j.val, hj⟩ : Fin d₀).castSucc := Fin.ext rfl
        rw [hj', Fin.snoc_castSucc]
      · have hj' : (Fin.cast rfl.symm j) = Fin.last d₀ := by
          ext; have := j.isLt; simp; omega
        rw [hj', Fin.snoc_last]
    · rw [concatDecomp_apply]
      split_ifs with hj
      · have hj' : (Fin.cast rfl.symm j) = (⟨j.val, hj⟩ : Fin d₀).castSucc := Fin.ext rfl
        rw [hj', Fin.snoc_castSucc]
      · have hj' : (Fin.cast rfl.symm j) = Fin.last d₀ := by
          ext; have := j.isLt; simp; omega
        rw [hj', Fin.snoc_last]; simp
  | r + 1, d₀, b₀, n₀, a₀, h => by
    have hsplit_eq : (r + 1 + 1) * b₀ = b₀ + (r + 1) * b₀ := by ring
    rw [hsplit_eq] at h
    have h1 := (hasGenericTensorDecomp_split_one_one n₀ a₀ b₀ ((r + 1) * b₀)).mpr h
    have hih := hasGenericTensorDecomp_replicate_one r (d₀ + 1) b₀
      (Fin.snoc n₀ 1) (Fin.snoc a₀ b₀) h1
    have hdim : d₀ + 1 + (r + 1) = d₀ + (r + 1 + 1) := by omega
    refine hasGenericTensorDecomp_cast hdim (fun j ↦ ?_) (fun j ↦ ?_) hih
    · rw [concatDecomp_apply, concatDecomp_apply]
      by_cases hj1 : j.val < d₀
      · have hj2 : (Fin.cast hdim.symm j).val < d₀ + 1 := by
          rw [Fin.val_cast]; exact Nat.lt_succ_of_lt hj1
        rw [dite_eq_left hj1, dite_eq_left hj2]
        have hcast : (⟨(Fin.cast hdim.symm j).val, hj2⟩ : Fin (d₀ + 1)) =
            (⟨j.val, hj1⟩ : Fin d₀).castSucc := Fin.ext rfl
        rw [hcast, Fin.snoc_castSucc]
      · rw [dite_eq_right hj1]
        by_cases hj0 : j.val = d₀
        · have hj2 : (Fin.cast hdim.symm j).val < d₀ + 1 := by
            rw [Fin.val_cast, hj0]; exact Nat.lt_succ_self d₀
          rw [dite_eq_left hj2]
          have hlast : (⟨(Fin.cast hdim.symm j).val, hj2⟩ : Fin (d₀ + 1)) = Fin.last d₀ :=
            Fin.ext (by simp [hj0])
          rw [hlast, Fin.snoc_last]
        · have hj2 : ¬ (Fin.cast hdim.symm j).val < d₀ + 1 := by rw [Fin.val_cast]; omega
          rw [dite_eq_right hj2]
    · rw [concatDecomp_apply, concatDecomp_apply]
      by_cases hj1 : j.val < d₀
      · have hj2 : (Fin.cast hdim.symm j).val < d₀ + 1 := by
          rw [Fin.val_cast]; exact Nat.lt_succ_of_lt hj1
        rw [dite_eq_left hj1, dite_eq_left hj2]
        have hcast : (⟨(Fin.cast hdim.symm j).val, hj2⟩ : Fin (d₀ + 1)) =
            (⟨j.val, hj1⟩ : Fin d₀).castSucc := Fin.ext rfl
        rw [hcast, Fin.snoc_castSucc]
      · rw [dite_eq_right hj1]
        by_cases hj0 : j.val = d₀
        · have hj2 : (Fin.cast hdim.symm j).val < d₀ + 1 := by
            rw [Fin.val_cast, hj0]; exact Nat.lt_succ_self d₀
          rw [dite_eq_left hj2]
          have hlast : (⟨(Fin.cast hdim.symm j).val, hj2⟩ : Fin (d₀ + 1)) = Fin.last d₀ :=
            Fin.ext (by simp [hj0])
          rw [hlast, Fin.snoc_last]
        · have hj2 : ¬ (Fin.cast hdim.symm j).val < d₀ + 1 := by rw [Fin.val_cast]; omega
          rw [dite_eq_right hj2]

private def lemma27A (n : ℕ) (i : Fin n) : ℕ :=
  if n % 2 = 0 then (if i.val < n / 2 then 2 else 0)
  else (if i.val = 0 then 3 else if i.val < n / 2 then 2 else 0)

private def lemma27B (n : ℕ) (i : Fin n) : ℕ :=
  if n % 2 = 0 then (if i.val < n / 2 then 0 else 2)
  else (if i.val = n / 2 then 1 else if n / 2 < i.val then 2 else 0)

private lemma lemma27AB_disj {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    lemma27A n i = 0 ∨ lemma27B n i = 0 := by
  dsimp only [lemma27A, lemma27B]
  split_ifs <;> omega

private lemma lemma27AB_le3 {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    lemma27A n i + lemma27B n i ≤ 3 := by
  dsimp only [lemma27A, lemma27B]
  split_ifs <;> omega

private lemma lemma27A_sum {n : ℕ} (hn : 4 ≤ n) : ∑ i : Fin n, lemma27A n i = n := by
  by_cases hev : n % 2 = 0
  · simp only [lemma27A, hev, ↓reduceIte]
    rw [sum_fin_ite_lt n (n / 2) 2 (by omega)]
    omega
  · simp only [lemma27A, hev, ↓reduceIte]
    have hsplit : ∀ i : Fin n,
        (if i.val = 0 then 3 else if i.val < n / 2 then 2 else 0) =
          (if i.val = 0 then 1 else 0) + (if i.val < n / 2 then 2 else 0) := fun i ↦ by
      split_ifs <;> omega
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [sum_fin_ite_eq n 0 1 (by omega), sum_fin_ite_lt n (n / 2) 2 (by omega)]
    omega

private lemma lemma27B_sum {n : ℕ} (hn : 4 ≤ n) : ∑ i : Fin n, lemma27B n i = n := by
  by_cases hev : n % 2 = 0
  · simp only [lemma27B, hev, ↓reduceIte]
    have hsplit : ∀ i : Fin n,
        (if i.val < n / 2 then 0 else 2) = (if n / 2 - 1 < i.val then 2 else 0) := fun i ↦ by
      split_ifs <;> omega
    simp_rw [hsplit]
    rw [sum_fin_ite_gt n (n / 2 - 1) 2 (by omega)]
    omega
  · simp only [lemma27B, hev, ↓reduceIte]
    have hsplit : ∀ i : Fin n,
        (if i.val = n / 2 then 1 else if n / 2 < i.val then 2 else 0) =
          (if i.val = n / 2 then 1 else 0) + (if n / 2 < i.val then 2 else 0) := fun i ↦ by
      split_ifs <;> omega
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [sum_fin_ite_eq n (n / 2) 1 (by omega), sum_fin_ite_gt n (n / 2) 2 (by omega)]
    omega

private lemma lemma_27_step_four {K : Type*} [Field K] {n aᵢ bᵢ : ℕ} (hn : 4 ≤ n)
    (hdisj : aᵢ = 0 ∨ bᵢ = 0) (hle3 : aᵢ + bᵢ ≤ 3) :
    HasGenericTensorDecomp K ![n, n, 1, 1] ![aᵢ, bᵢ, n, n ^ 2 - (aᵢ + bᵢ + 1) * n] := by
  have h3 : HasGenericTensorDecomp K ![n, n, 1] ![aᵢ, bᵢ, n ^ 2 - (aᵢ + bᵢ) * n] := by
    rcases hdisj with hai | hbi
    · have hbi_le : bᵢ ≤ n := by omega
      have hraw := hasGenericTensorDecomp_permute (Equiv.swap 0 1)
        (hasGenericTensorDecomp_three_one (K := K) (n := n) (k := bᵢ) (by omega) hbi_le)
      have hn' : ![n, n, 1] ∘ ⇑(Equiv.swap (0 : Fin 3) 1) = ![n, n, 1] := by
        ext j; fin_cases j <;> rfl
      have hsw2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
      have ha' : ![bᵢ, 0, n ^ 2 - bᵢ * n] ∘ ⇑(Equiv.swap (0 : Fin 3) 1) =
          ![aᵢ, bᵢ, n ^ 2 - (aᵢ + bᵢ) * n] := by
        ext j; fin_cases j <;> simp [hai, hsw2]
      rwa [hn', ha'] at hraw
    · have hai_le : aᵢ ≤ n := by omega
      have hraw := hasGenericTensorDecomp_three_one (K := K) (n := n) (k := aᵢ) (by omega) hai_le
      simpa [hbi] using hraw
  have hadd_eq : n + (n ^ 2 - (aᵢ + bᵢ + 1) * n) = n ^ 2 - (aᵢ + bᵢ) * n := by
    have hle4 : (aᵢ + bᵢ + 1) * n ≤ n ^ 2 := by
      have h1 : aᵢ + bᵢ + 1 ≤ 4 := by omega
      calc (aᵢ + bᵢ + 1) * n ≤ 4 * n := Nat.mul_le_mul_right n h1
        _ ≤ n * n := Nat.mul_le_mul_right n hn
        _ = n ^ 2 := (sq n).symm
    have hmul : (aᵢ + bᵢ + 1) * n = (aᵢ + bᵢ) * n + n := by ring
    omega
  have hsnoc_n : Fin.snoc ![n, n] 1 = ![n, n, 1] := by ext j; fin_cases j <;> rfl
  have hsnoc_a : Fin.snoc ![aᵢ, bᵢ] (n + (n ^ 2 - (aᵢ + bᵢ + 1) * n)) =
      ![aᵢ, bᵢ, n ^ 2 - (aᵢ + bᵢ) * n] := by
    ext j; fin_cases j <;> [rfl; rfl; exact hadd_eq]
  have h3' : HasGenericTensorDecomp K (Fin.snoc ![n, n] 1)
      (Fin.snoc ![aᵢ, bᵢ] (n + (n ^ 2 - (aᵢ + bᵢ + 1) * n))) := by
    rwa [hsnoc_n, hsnoc_a]
  have hsplit := (hasGenericTensorDecomp_split_one_one ![n, n] ![aᵢ, bᵢ] n
    (n ^ 2 - (aᵢ + bᵢ + 1) * n)).mpr h3'
  have hsnoc_n2 : Fin.snoc (Fin.snoc ![n, n] 1) 1 = ![n, n, 1, 1] := by
    ext j; fin_cases j <;> rfl
  have hsnoc_a2 : Fin.snoc (Fin.snoc ![aᵢ, bᵢ] n) (n ^ 2 - (aᵢ + bᵢ + 1) * n) =
      ![aᵢ, bᵢ, n, n ^ 2 - (aᵢ + bᵢ + 1) * n] := by
    ext j; fin_cases j <;> rfl
  rwa [hsnoc_n2, hsnoc_a2] at hsplit

private lemma lemma_27_ge4_base {K : Type*} [Field K] [Infinite K] {n : ℕ} (hn : 4 ≤ n) :
    HasGenericTensorDecomp K
      (fun j : Fin n ↦ if j.val < 3 then n else 1)
      (fun j : Fin n ↦ if j.val < 3 then n ^ (3 - 2) else n ^ (3 - 1)) := by
  have hsum_a := lemma27A_sum hn
  have hsum_b := lemma27B_sum hn
  have hsum_step := lemma_25_sum (K := K) (2 : Fin 4) (m := n) (by omega)
    (fun _ ↦ ![n, n, 1, 1])
    (fun t ↦ ![lemma27A n t, lemma27B n t, n, n ^ 2 - (lemma27A n t + lemma27B n t + 1) * n])
    (fun _ _ _ ↦ rfl) (fun _ ↦ by simp)
    (fun t ↦ lemma_27_step_four (K := K) hn (lemma27AB_disj hn t) (lemma27AB_le3 hn t))
  have ha2_eq : (![lemma27A n ⟨0, by omega⟩, lemma27B n ⟨0, by omega⟩, n,
      n ^ 2 - (lemma27A n ⟨0, by omega⟩ + lemma27B n ⟨0, by omega⟩ + 1) * n] :
      Fin 4 → ℕ) 2 = n := rfl
  rw [ha2_eq] at hsum_step
  have hn_out : (fun j : Fin 4 ↦ if j = 2 then ∑ _ : Fin n, (![n, n, 1, 1] : Fin 4 → ℕ) 2
      else ![n, n, 1, 1] j) = ![n, n, n, 1] := by
    ext j; fin_cases j <;> simp
  have ha_last : (∑ t : Fin n, (n ^ 2 - (lemma27A n t + lemma27B n t + 1) * n)) =
      (n - 3) * n ^ 2 := by
    have hle : ∀ t : Fin n, (lemma27A n t + lemma27B n t + 1) * n ≤ n ^ 2 := fun t ↦ by
      have h1 : lemma27A n t + lemma27B n t + 1 ≤ 4 := by have := lemma27AB_le3 hn t; omega
      calc (lemma27A n t + lemma27B n t + 1) * n ≤ 4 * n := Nat.mul_le_mul_right n h1
        _ ≤ n * n := Nat.mul_le_mul_right n hn
        _ = n ^ 2 := (sq n).symm
    have hadd : (∑ t : Fin n, (n ^ 2 - (lemma27A n t + lemma27B n t + 1) * n)) +
        ∑ t : Fin n, (lemma27A n t + lemma27B n t + 1) * n = ∑ _ : Fin n, n ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ Nat.sub_add_cancel (hle t)
    have hsub_sum : (∑ t : Fin n, (lemma27A n t + lemma27B n t + 1) * n) = 3 * n ^ 2 := by
      simp_rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one, hsum_a, hsum_b]
      ring
    have hsq_sum : (∑ _ : Fin n, n ^ 2) = n * n ^ 2 := by simp
    rw [hsub_sum, hsq_sum] at hadd
    have hdiff : (n - 3) * n ^ 2 + 3 * n ^ 2 = n * n ^ 2 := by
      rw [← add_mul, Nat.sub_add_cancel (by omega)]
    omega
  have ha_out : (fun j : Fin 4 ↦ if j = 2 then n
      else ∑ t : Fin n,
        (![lemma27A n t, lemma27B n t, n, n ^ 2 - (lemma27A n t + lemma27B n t + 1) * n] :
          Fin 4 → ℕ) j) = ![n, n, n, (n - 3) * n ^ 2] := by
    ext j; fin_cases j <;> simp [hsum_a, hsum_b, ha_last]
  rw [hn_out, ha_out] at hsum_step
  have hsnoc_in : HasGenericTensorDecomp K (Fin.snoc ![n, n, n] 1)
      (Fin.snoc ![n, n, n] (((n - 4) + 1) * n ^ 2)) := by
    have hn_s : Fin.snoc ![n, n, n] 1 = ![n, n, n, 1] := by ext j; fin_cases j <;> rfl
    have ha_s : Fin.snoc ![n, n, n] (((n - 4) + 1) * n ^ 2) = ![n, n, n, (n - 3) * n ^ 2] := by
      ext j; fin_cases j <;> [rfl; rfl; rfl; simp [show n - 4 + 1 = n - 3 from by omega]]
    rwa [hn_s, ha_s]
  have hrep := hasGenericTensorDecomp_replicate_one (n - 4) 3 (n ^ 2) ![n, n, n] ![n, n, n] hsnoc_in
  have h3n : ∀ k : Fin 3, (![n, n, n] : Fin 3 → ℕ) k = n := fun k ↦ by fin_cases k <;> rfl
  have hdim : 3 + (n - 4 + 1) = n := by omega
  refine hasGenericTensorDecomp_cast hdim (fun j ↦ ?_) (fun j ↦ ?_) hrep
  · rw [concatDecomp_apply]
    by_cases hj : j.val < 3
    · rw [dite_eq_left (by rw [Fin.val_cast]; exact hj), h3n,
        ite_eq_left_iff.mpr (fun h ↦ (h hj).elim)]
    · rw [dite_eq_right (by rw [Fin.val_cast]; exact hj),
        ite_eq_right_iff.mpr (fun h ↦ (hj h).elim)]
  · rw [concatDecomp_apply]
    by_cases hj : j.val < 3
    · rw [dite_eq_left (by rw [Fin.val_cast]; exact hj), h3n,
        ite_eq_left_iff.mpr (fun h ↦ (h hj).elim)]
      simp
    · rw [dite_eq_right (by rw [Fin.val_cast]; exact hj),
        ite_eq_right_iff.mpr (fun h ↦ (hj h).elim)]

/-- **Lemma 27 (§4.2, line 761)**: for all `n ≥ 3`,
`(n, n, ..., n) / (n^{n-2}, n^{n-2}, ..., n^{n-2}) ∈ 𝒮`. -/
theorem lemma_27 {K : Type*} [Field K] [Infinite K] {n : ℕ} (hn : 3 ≤ n) :
    HasGenericTensorDecomp K (cubeDims n n) (fun _ ↦ n ^ (n - 2)) := by
  by_cases hn3 : n = 3
  · subst hn3
    have hcube : cubeDims 3 3 = ![3, 3, 3] := by ext i; fin_cases i <;> rfl
    have ha : (fun _ : Fin 3 ↦ 3 ^ (3 - 2)) = ![3, 3, 3] := by ext i; fin_cases i <;> simp
    rw [hcube, ha]
    exact lemma_26
  · have hn4 : 4 ≤ n := by omega
    have hstep : ∀ d : ℕ, 3 ≤ d → d ≤ n →
        HasGenericTensorDecomp K
          (fun j : Fin n ↦ if j.val < d then n else 1)
          (fun j : Fin n ↦ if j.val < d then n ^ (d - 2) else n ^ (d - 1)) := by
      intro d hd3 hdn
      induction d with
      | zero => omega
      | succ d ih =>
        by_cases hd2 : d = 2
        · subst hd2
          exact lemma_27_ge4_base hn4
        · have hd3' : 3 ≤ d := by omega
          have hih := ih hd3' (by omega)
          let idx : Fin n := ⟨d, hdn⟩
          have hsum := lemma_25_sum idx (m := n) (by omega)
            (fun _ j ↦ if j.val < d then n else 1)
            (fun _ j ↦ if j.val < d then n ^ (d - 2) else n ^ (d - 1))
            (fun _ _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ hih)
          have hn_eq : (fun j : Fin n ↦ if j = idx then
                ∑ _ : Fin n, (if idx.val < d then n else 1)
              else if j.val < d then n else 1) =
              fun j : Fin n ↦ if j.val < d + 1 then n else 1 := by
            ext j
            by_cases hj : j = idx
            · subst hj
              have hlt : ¬ (idx.val < d) := by simp [idx]
              have hlt1 : idx.val < d + 1 := by simp [idx]
              simp [hlt, hlt1]
            · have hne : j.val ≠ d := fun h ↦ hj (Fin.ext h)
              have hiff : j.val < d + 1 ↔ j.val < d := by omega
              simp [hj, hiff]
          have ha_eq : (fun j : Fin n ↦ if j = idx then
                if idx.val < d then n ^ (d - 2) else n ^ (d - 1)
              else ∑ _ : Fin n, (if j.val < d then n ^ (d - 2) else n ^ (d - 1))) =
              fun j : Fin n ↦ if j.val < d + 1 then n ^ (d + 1 - 2) else n ^ (d + 1 - 1) := by
            ext j
            by_cases hj : j = idx
            · subst hj
              have hlt : ¬ (idx.val < d) := by simp [idx]
              have hlt1 : idx.val < d + 1 := by simp [idx]
              simp [hlt, hlt1]
            · have hne : j.val ≠ d := fun h ↦ hj (Fin.ext h)
              have hiff : j.val < d + 1 ↔ j.val < d := by omega
              simp only [hj, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul, hiff]
              split_ifs with hlt
              · rw [show d + 1 - 2 = (d - 2) + 1 from by omega, pow_succ']
              · rw [show d + 1 - 1 = (d - 1) + 1 from by omega, pow_succ']
          rwa [hn_eq, ha_eq] at hsum
    have hfinal := hstep n (by omega) le_rfl
    have hn_eq : (fun j : Fin n ↦ if j.val < n then n else 1) = cubeDims n n := by
      ext j; simp [j.isLt]
    have ha_eq : (fun j : Fin n ↦ if j.val < n then n ^ (n - 2) else n ^ (n - 1)) =
        fun _ ↦ n ^ (n - 2) := by
      ext j; simp [j.isLt]
    rwa [hn_eq, ha_eq] at hfinal

/-- **Theorem 8 (§1.2, line 157, coordinate slice formulation)**: for every `n ≥ 3`, there exist
subspaces `Xᵢ ⊆ K^{n^{n-1}}` of dimension `n^{n-2}` such that `K^{n,...,n} = ∑ᵢ Xᵢ[i]`. -/
theorem theorem_8 {K : Type*} [Field K] [Infinite K] {n : ℕ} (hn : 3 ≤ n) :
    ∃ X : ∀ i : Fin n, Submodule K ((∀ _ : ({i}ᶜ : Set (Fin n)), Fin n) → K),
      (∀ i, Module.finrank K (X i) = n ^ (n - 2)) ∧
        ⨆ i, sliceLift K (n := cubeDims n n) i (X i) = ⊤ :=
  hasGenericSliceCover_iff_exists_submodules.mp (hasGenericTensorDecomp_iff.mp (lemma_27 hn)).2

/-- **Theorem 8 (§1.2, line 157, `PiTensorProduct` formulation)**: for every `n ≥ 3`, there exist
subspaces `Wᵢ ⊆ ⨂_{j ≠ i} K^n` of dimension `n^{n-2}` whose single-slot insertions span
`⨂_{j : Fin n} K^n`. -/
theorem theorem_8_piTensorProduct {K : Type*} [Field K] [Infinite K] {n : ℕ} (hn : 3 ≤ n) :
    ∃ W : ∀ i : Fin n, Submodule K (⨂[K] _ : ({i}ᶜ : Set (Fin n)), (Fin n → K)),
      (∀ i, Module.finrank K (W i) = n ^ (n - 2)) ∧
        ⨆ i : Fin n, Submodule.map
          (PiTensorProduct.singleSlotInsertEquiv K (fun _ : Fin n ↦ Fin n → K) i).toLinearMap
          (LinearMap.range (TensorProduct.map
            (LinearMap.id : (Fin n → K) →ₗ[K] (Fin n → K)) (W i).subtype)) = ⊤ := by
  obtain ⟨X, hdim, hcov⟩ := theorem_8 (K := K) hn
  let eCompl (i : Fin n) := PiTensorProduct.piFunEquiv (R := K)
    (fun j : ({i}ᶜ : Set (Fin n)) ↦ Fin (cubeDims n n j))
  let eAll := PiTensorProduct.piFunEquiv (R := K) (fun j : Fin n ↦ Fin (cubeDims n n j))
  let W : ∀ i : Fin n, Submodule K (⨂[K] _ : ({i}ᶜ : Set (Fin n)), (Fin n → K)) :=
    fun i ↦ (X i).comap (eCompl i).toLinearMap
  refine ⟨W, fun i ↦ ?_, ?_⟩
  · have hcomap : W i = (X i).map (eCompl i).symm.toLinearMap := by
      ext z
      simp only [W, Submodule.mem_comap, Submodule.mem_map, LinearEquiv.coe_coe]
      exact ⟨fun h ↦ ⟨eCompl i z, h, (eCompl i).symm_apply_apply z⟩,
        fun ⟨y, hy, hyz⟩ ↦ hyz ▸ by simpa using hy⟩
    rw [hcomap, LinearEquiv.finrank_map_eq, hdim i]
  · have hslice : ∀ i : Fin n, sliceLift K (n := cubeDims n n) i (X i) =
        Submodule.map eAll.toLinearMap
          (Submodule.map
            (PiTensorProduct.singleSlotInsertEquiv K (fun _ : Fin n ↦ Fin n → K) i).toLinearMap
            (LinearMap.range (TensorProduct.map
              (LinearMap.id : (Fin n → K) →ₗ[K] (Fin n → K)) (W i).subtype))) :=
      fun i ↦ sliceLift_eq_piFunEquiv_singleSlotInsert (n := cubeDims n n) i (X i)
    simp_rw [hslice, ← Submodule.map_iSup] at hcov
    exact Submodule.map_injective_of_injective eAll.injective
      (by simpa [Submodule.map_top, LinearEquiv.range] using hcov)

end AllOrder

end Papers.lipics_ccc_2022_9
