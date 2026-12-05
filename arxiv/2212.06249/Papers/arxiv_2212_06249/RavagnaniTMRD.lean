module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Cotardo, "Zeta Functions for
   Tensor Codes", arXiv:2212.06249 (v1), https://arxiv.org/abs/2212.06249. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_06249.Defs
import Papers.arxiv_2212_06249.Preliminaries

/-!
# Section 3: $j$-TMRD Codes for Ravagnani-Type Anticodes

This module formalizes Section 3 (`sec:TMRD`) of Giuseppe Cotardo,
*Zeta Functions for Tensor Codes* (`arXiv:2212.06249v1`), under standard Lean axioms.

## Main declarations

* `ravagnaniStep_dvd_ravagnaniWeight`, `ravagnaniWeight_mono`,
  `ravagnaniWeight_le_totalDim_of_le_finrank`, `ravagnaniWeight_bot_one`, `ravagnaniWeight_top_one`,
  `ravagnaniWeight_add_step_le`, `ravagnaniWeight_singleton_bound`, `le_ravagnaniWeight`,
  `weiDualSet_eq_diff_weiPrimalBarSet`, `counterexample_weiduality_typo_bound`,
  `ravagnaniWeight_one_dim_two`, `isOneTMRD_dim_two_iff`, `IsJTMRD.add_ravagnaniStep`,
  `isJTMRD_bot_one`, `isJTMRD_top_one`, `forall_isJTMRD_iff`, `IsJTMRD.dualCode_of_dvd`,
  `ravagnaniWeight_one_add_dual_of_dvd`, `ravagnaniWeight_one_add_dual_of_not_dvd`,
  `ravagnaniWeight_of_isJTBMD_step`, `ravagnaniWeight_dichotomy_of_isJTBMD_small_dual`,
  `ravagnaniWeight_dichotomy_of_isMinimallyJTBMD_small_dual`, `counterexample_lem_oldpaper2`,
  `ravagnaniWeight_finrank_of_isJTBMD`, `IsJTBMD.isJTMRD`, `not_isJTMRD_pred_of_isMinimallyJTBMD`,
  `exists_oneTMRD_not_oneTBMD` (all in `namespace Papers.arxiv_2212_06249`).

## Source correspondence

* `Zeta_Functions_for_Tensor_Codes.tex` (`arXiv:2212.06249v1`), Section 3 (`sec:TMRD`):
  `prop:proptR`, `thm:weiduality`, `lem:j+mTBMD`, `prop:jTMRD`, `lem:CCdual1TMRD`,
  `prop:boundt1+t1perp`, `lem:oldpaper1`, `lem:oldpaper2`, `lem:tkR`, `thm:jTBMDjTMRD`, and the
  minimal $j$-TBMD non-$(j-1)$-TMRD theorem (`L856–858`).

## Formalization notes

* `thm:weiduality` (`L596`), `lem:oldpaper1` (`L802`), and `lem:oldpaper2` (`L807`) have minor
  literal typos/scope restrictions documented in `Papers/arxiv_2212_06249/README.md`.
-/

public section
namespace Papers.arxiv_2212_06249
open scoped BigOperators TensorProduct

/-! ### Private Ambient, Duality, and Slot-Anticode Helpers -/

local instance instFiniteDimensionalTensorSpace (Fq : Type*) [Field Fq] {r : ℕ}
    (dims : Fin r → ℕ) : FiniteDimensional Fq (TensorSpace Fq dims) :=
  Module.Finite.equiv (PiTensorProduct.piFunEquiv (R := Fq) (fun i : Fin r ↦ Fin (dims i))).symm

private theorem two_le_dims_of_isTensorDims {r : ℕ} {dims : Fin r → ℕ}
    (hdims : IsTensorDims dims) (i : Fin r) : 2 ≤ dims i :=
  le_trans (isTensorDims_iff.mp hdims).2.1 ((isTensorDims_iff.mp hdims).2.2.1 i)

private theorem dims_pos_of_isTensorDims {r : ℕ} {dims : Fin r → ℕ}
    (hdims : IsTensorDims dims) (i : Fin r) : 0 < dims i :=
  lt_of_lt_of_le (by decide) (two_le_dims_of_isTensorDims hdims i)

private theorem firstDim_mul_ravagnaniStep {r : ℕ} {dims : Fin r → ℕ}
    (hdims : IsTensorDims dims) : firstDim dims * ravagnaniStep dims = totalDim dims := by
  have hr : 0 < r := by have := (isTensorDims_iff.mp hdims).1; omega
  rw [ravagnaniStep_def, firstDim_of_pos dims hr, totalDim_def]
  exact Nat.mul_div_cancel' (Finset.dvd_prod_of_mem dims (Finset.mem_univ (⟨0, hr⟩ : Fin r)))

private theorem ravagnaniStep_mul_firstDim {r : ℕ} {dims : Fin r → ℕ}
    (hdims : IsTensorDims dims) : ravagnaniStep dims * firstDim dims = totalDim dims :=
  (mul_comm _ _).trans (firstDim_mul_ravagnaniStep hdims)

private theorem two_le_ravagnaniStep {r : ℕ} {dims : Fin r → ℕ} (hdims : IsTensorDims dims) :
    2 ≤ ravagnaniStep dims := by
  have hr : 2 ≤ r := (isTensorDims_iff.mp hdims).1
  let i0 : Fin r := ⟨0, by omega⟩; let i1 : Fin r := ⟨1, by omega⟩
  have hne : i1 ≠ i0 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have hprod : firstDim dims * 2 ≤ totalDim dims := by
    rw [firstDim_of_pos dims (by omega), totalDim_def,
      ← Finset.mul_prod_erase Finset.univ dims (Finset.mem_univ i0),
      ← Finset.mul_prod_erase (Finset.univ.erase i0) dims
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i1⟩)]
    exact Nat.mul_le_mul_left _ <| by
      simpa only [mul_one] using Nat.mul_le_mul (two_le_dims_of_isTensorDims hdims i1)
        (Finset.one_le_prod fun j _ ↦ Nat.one_le_of_lt (dims_pos_of_isTensorDims hdims j))
  exact Nat.le_of_mul_le_mul_left (hprod.trans_eq (firstDim_mul_ravagnaniStep hdims).symm)
    (by have := (isTensorDims_iff.mp hdims).2.1; omega)

private theorem ravagnaniStep_pos {r : ℕ} {dims : Fin r → ℕ} (hdims : IsTensorDims dims) :
    0 < ravagnaniStep dims := lt_of_lt_of_le (by decide) (two_le_ravagnaniStep hdims)

private theorem nat_div_eq_of_bounds {a m q : ℕ} (hm : 0 < m) (hlo : m * q ≤ a)
    (hhi : a < m * (q + 1)) : a / m = q := by
  rw [show a = (a - m * q) + m * q by omega, Nat.add_mul_div_left _ _ hm,
    Nat.div_eq_of_lt (by rw [mul_add_one] at hhi; omega), zero_add]

private theorem finrank_le_totalDim {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (C : TensorCode Fq dims) : Module.finrank Fq ↥C ≤ totalDim dims := by
  simpa [finrank_tensorSpace] using Submodule.finrank_le C

private theorem finrank_add_finrank_dualCode {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (C : TensorCode Fq dims) :
    Module.finrank Fq ↥C + Module.finrank Fq ↥(dualCode C) = totalDim dims := by
  have := finrank_le_totalDim C; rw [finrank_dualCode]; omega

private theorem finrank_slotAnticode_of_eq_firstDim {Fq : Type*} [Field Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) {i : Fin r} (hi : dims i = firstDim dims)
    (W : Submodule Fq (Fin (dims i) → Fq)) :
    Module.finrank Fq ↥(slotAnticode i W) = Module.finrank Fq ↥W * ravagnaniStep dims := by
  rw [finrank_slotAnticode (dims_pos_of_isTensorDims hdims), ravagnaniStep_def, mul_comm]
  exact congrArg (fun d ↦ Module.finrank Fq ↥W * (totalDim dims / d)) hi

private theorem top_mem_ravagnaniAnticodes {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) :
    (⊤ : TensorCode Fq dims) ∈ ravagnaniAnticodes Fq dims := by
  have hr : 0 < r := by have := (isTensorDims_iff.mp hdims).1; omega
  exact mem_ravagnaniAnticodes_iff.mpr ⟨⟨0, hr⟩, (firstDim_of_pos dims hr).symm, ⊤,
    (slotAnticode_eq_top_iff (dims_pos_of_isTensorDims hdims)).mpr rfl⟩

private theorem tensorRank_le_finrank_of_mem_slotAnticode_fin_two {Fq : Type*} [Field Fq]
    {dims : Fin 2 → ℕ} (hdims : IsTensorDims dims) (i : Fin 2)
    (W : Submodule Fq (Fin (dims i) → Fq)) {c : TensorSpace Fq dims} (hc : c ∈ slotAnticode i W) :
    PiTensorProduct.tensorRank Fq (fun j : Fin 2 ↦ Fin (dims j) → Fq) c ≤
      Module.finrank Fq ↥W := by
  let e := PiTensorProduct.piFunEquiv (R := Fq) (fun j : Fin 2 ↦ Fin (dims j))
  have hslice (p : ∀ j : Fin 2, Fin (dims j)) :
      (fun a : Fin (dims i) ↦ e c (Function.update p i a)) ∈ W := by
    revert hc; rw [slotAnticode_def, closureSubspace_def]
    refine Submodule.span_induction (fun _ ⟨x, hx, heq⟩ ↦ ?_)
      (by convert W.zero_mem using 1; ext; simp)
      (fun _ _ _ _ hx hy ↦ by convert W.add_mem hx hy using 1; ext; simp)
      (fun r _ _ hx ↦ by convert W.smul_mem r hx using 1; ext; simp)
    subst heq; have hval : (fun a : Fin (dims i) ↦ e (⨂ₜ[Fq] j, x j) (Function.update p i a)) =
        (∏ j ∈ Finset.univ.erase i, x j (p j)) • x i := by
      funext a; dsimp only [e]; rw [PiTensorProduct.piFunEquiv_tprod_eq_coordSegreMap,
        PiTensorProduct.coordSegreMap_apply, ← Finset.mul_prod_erase Finset.univ _
        (Finset.mem_univ i), Function.update_self]
      simp only [Pi.smul_apply, smul_eq_mul, mul_comm (x i a)]; exact congrArg (· * x i a)
        (Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
    rw [hval]; exact W.smul_mem _ (by simpa [finCongr] using hx i)
  let bW := Module.finBasis Fq ↥W
  have hrepr (w : ↥W) (a : Fin (dims i)) :
      ∑ x : Fin (Module.finrank Fq ↥W), bW.repr w x * (bW x).1 a = w.1 a := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] using congrArg (fun u : ↥W ↦ u.1 a) (bW.sum_repr w)
  let p₀ : ∀ j : Fin 2, Fin (dims j) := fun j ↦ ⟨0, dims_pos_of_isTensorDims hdims j⟩
  rw [PiTensorProduct.tensorRank_le_iff, PiTensorProduct.hasTensorRankAtMost_iff]
  refine ⟨fun s j ↦ if hji : j = i then fun a ↦ (bW s).1 (cast (congrArg (Fin ∘ dims) hji) a)
    else fun a ↦ bW.repr ⟨_, hslice (Function.update p₀ j a)⟩ s, e.injective <| funext fun p ↦ ?_⟩
  simp only [map_sum, Finset.sum_apply, e, PiTensorProduct.piFunEquiv_tprod_eq_coordSegreMap,
    PiTensorProduct.coordSegreMap_apply, Fin.prod_univ_two]; fin_cases i
  · simp only [↓reduceDIte, Fin.isValue, Fin.zero_eta, cast_eq]
    exact (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _).trans <|
      (hrepr ⟨_, hslice (Function.update p₀ 1 (p 1))⟩ (p 0)).trans <| congrArg (e c) <| by
      funext j; fin_cases j <;> simp [Function.update]
  · simp only [↓reduceDIte, Fin.isValue, Fin.reduceFinMk, zero_ne_one, cast_eq]
    exact (hrepr ⟨_, hslice (Function.update p₀ 0 (p 0))⟩ (p 1)).trans <| congrArg (e c) <| by
      funext j; fin_cases j <;> simp [Function.update]

private theorem dual_singleton_target_of_pos {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (hdims : IsTensorDims dims) {C : TensorCode Fq dims}
    (hkd : 1 ≤ Module.finrank Fq ↥(dualCode C)) :
    Module.finrank Fq ↥C / ravagnaniStep dims < firstDim dims ∧ totalDim dims -
      ravagnaniStep dims * ((Module.finrank Fq ↥(dualCode C) - 1) / ravagnaniStep dims) =
        (Module.finrank Fq ↥C / ravagnaniStep dims + 1) * ravagnaniStep dims := by
  have hm_pos := ravagnaniStep_pos hdims; have hn_eq := ravagnaniStep_mul_firstDim hdims
  have hk_sum := finrank_add_finrank_dualCode C
  have hk_div := Nat.div_add_mod (Module.finrank Fq ↥C) (ravagnaniStep dims)
  have hmod_lt := Nat.mod_lt (Module.finrank Fq ↥C) hm_pos
  generalize hq : Module.finrank Fq ↥C / ravagnaniStep dims = q at hk_div ⊢
  generalize hrem : Module.finrank Fq ↥C % ravagnaniStep dims = rem at hk_div hmod_lt
  have hq_lt : q < firstDim dims := by
    by_contra hge
    have := Nat.mul_le_mul_left (ravagnaniStep dims) (show firstDim dims ≤ q by omega); omega
  have hkd_div : (Module.finrank Fq ↥(dualCode C) - 1) / ravagnaniStep dims =
      firstDim dims - 1 - q := nat_div_eq_of_bounds hm_pos
    (by have : ravagnaniStep dims * (firstDim dims - 1 - q + (q + 1)) = totalDim dims := by
          rw [show firstDim dims - 1 - q + (q + 1) = firstDim dims by omega, hn_eq]
        rw [mul_add, mul_add_one] at this; omega)
    (by have : ravagnaniStep dims * (firstDim dims - 1 - q + 1 + q) = totalDim dims := by
          rw [show firstDim dims - 1 - q + 1 + q = firstDim dims by omega, hn_eq]
        rw [mul_add] at this; omega)
  exact ⟨hq_lt, by rw [hkd_div, ← hn_eq, ← Nat.mul_sub_left_distrib, mul_comm]; congr 1; omega⟩

section RavagnaniTheory

variable {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ} {dims : Fin r → ℕ}

private theorem ravagnaniWeight_le_of_mem {C B : TensorCode Fq dims} {j : ℕ}
    (hB : B ∈ ravagnaniAnticodes Fq dims) (hj : j ≤ Module.finrank Fq ↥(C ⊓ B)) :
    ravagnaniWeight C j ≤ Module.finrank Fq ↥B := by
  rw [ravagnaniWeight_def, tensorWeight_def]; split_ifs with hex
  · exact Nat.sInf_le ⟨B, hB, hj, rfl⟩
  · exact absurd ⟨B, hB, hj⟩ hex

private theorem exists_mem_ravagnaniAnticodes_eq_ravagnaniWeight {C : TensorCode Fq dims} {j : ℕ}
    (hex : ∃ B ∈ ravagnaniAnticodes Fq dims, j ≤ Module.finrank Fq ↥(C ⊓ B)) :
    ∃ B ∈ ravagnaniAnticodes Fq dims,
      j ≤ Module.finrank Fq ↥(C ⊓ B) ∧ Module.finrank Fq ↥B = ravagnaniWeight C j := by
  rw [ravagnaniWeight_def, tensorWeight_def]; split_ifs; rcases hex with ⟨B₀, hB₀, hj₀⟩
  exact Nat.sInf_mem (s := { d : ℕ | ∃ B ∈ ravagnaniAnticodes Fq dims,
    j ≤ Module.finrank Fq ↥(C ⊓ B) ∧ Module.finrank Fq ↥B = d }) ⟨_, B₀, hB₀, hj₀, rfl⟩

private theorem ravagnaniWeight_eq_fallback_of_not_exists {C : TensorCode Fq dims} {j : ℕ}
    (hno : ¬∃ B ∈ ravagnaniAnticodes Fq dims, j ≤ Module.finrank Fq ↥(C ⊓ B)) :
    ravagnaniWeight C j = totalDim dims + ravagnaniStep dims := by
  rw [ravagnaniWeight_def, tensorWeight_def]; split_ifs; rfl

/-! ### Ravagnani Weight Structural Properties and `prop:proptR` -/

/-- Every Ravagnani tensor weight $t_j^{\mathrm{R}}(\mathcal{C})$ is divisible by $n / n_1$. -/
theorem ravagnaniStep_dvd_ravagnaniWeight (hdims : IsTensorDims dims) (C : TensorCode Fq dims)
    (j : ℕ) : ravagnaniStep dims ∣ ravagnaniWeight C j := by
  by_cases hex : ∃ B ∈ ravagnaniAnticodes Fq dims, j ≤ Module.finrank Fq ↥(C ⊓ B)
  · rcases exists_mem_ravagnaniAnticodes_eq_ravagnaniWeight hex with ⟨B, hB, -, hBd⟩
    rcases mem_ravagnaniAnticodes_iff.mp hB with ⟨i, hi, W, rfl⟩
    rw [← hBd, finrank_slotAnticode_of_eq_firstDim hdims hi]; exact dvd_mul_left _ _
  · rw [ravagnaniWeight_eq_fallback_of_not_exists hex]
    exact dvd_add ⟨firstDim dims, (ravagnaniStep_mul_firstDim hdims).symm⟩ dvd_rfl

/-- Monotonicity: $t_{j_1}^{\mathrm{R}}(\mathcal{C}) \le t_{j_2}^{\mathrm{R}}(\mathcal{C})$
when $j_1 \le j_2$. -/
theorem ravagnaniWeight_mono (C : TensorCode Fq dims) {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    ravagnaniWeight C j₁ ≤ ravagnaniWeight C j₂ := by
  induction hj with
  | refl => exact le_rfl
  | step _ ih =>
    exact ih.trans
      (by rw [ravagnaniWeight_def, ravagnaniWeight_def]; exact tensorWeight_mono_j _ C _)

/-- For $j \le \dim_{\mathbb{F}_q}(\mathcal{C})$, the Ravagnani weight is at most $n$. -/
theorem ravagnaniWeight_le_totalDim_of_le_finrank (hdims : IsTensorDims dims)
    (C : TensorCode Fq dims) {j : ℕ} (hj : j ≤ Module.finrank Fq ↥C) :
    ravagnaniWeight C j ≤ totalDim dims :=
  (ravagnaniWeight_le_of_mem (top_mem_ravagnaniAnticodes (Fq := Fq) hdims)
    (by rw [inf_top_eq]; exact hj)).trans_eq (by rw [finrank_top, finrank_tensorSpace])

/-- Convention $t_1^{\mathrm{R}}(\{0\}) = n + n / n_1$ for the zero tensor code. -/
theorem ravagnaniWeight_bot_one :
    ravagnaniWeight (⊥ : TensorCode Fq dims) 1 = totalDim dims + ravagnaniStep dims :=
  ravagnaniWeight_eq_fallback_of_not_exists fun ⟨B, _, hjB⟩ ↦ by
    have := Submodule.finrank_mono (inf_le_left : (⊥ : TensorCode Fq dims) ⊓ B ≤ ⊥)
    rw [finrank_bot] at this; omega

/-- Lower bound $j \le t_j^{\mathrm{R}}(\mathcal{C})$ (`prop:proptR`(3)). -/
theorem le_ravagnaniWeight (C : TensorCode Fq dims) {j : ℕ} (hj : j ≤ Module.finrank Fq ↥C) :
    j ≤ ravagnaniWeight C j := by
  by_cases hex : ∃ B ∈ ravagnaniAnticodes Fq dims, j ≤ Module.finrank Fq ↥(C ⊓ B)
  · rcases exists_mem_ravagnaniAnticodes_eq_ravagnaniWeight hex with ⟨B, -, hjB, hBd⟩
    exact hBd ▸ hjB.trans (Submodule.finrank_mono inf_le_right)
  · rw [ravagnaniWeight_eq_fallback_of_not_exists hex]
    exact hj.trans ((finrank_le_totalDim C).trans (Nat.le_add_right _ _))

/-- First Ravagnani weight of the ambient tensor space: $t_1^{\mathrm{R}}(\mathbb{F}) = n/n_1$. -/
theorem ravagnaniWeight_top_one (hdims : IsTensorDims dims) :
    ravagnaniWeight (⊤ : TensorCode Fq dims) 1 = ravagnaniStep dims := by
  have hr : 0 < r := by have := (isTensorDims_iff.mp hdims).1; omega
  let i0 : Fin r := ⟨0, hr⟩; have hpos0 := dims_pos_of_isTensorDims hdims i0
  let W : Submodule Fq (Fin (dims i0) → Fq) := Submodule.span Fq {Pi.single ⟨0, hpos0⟩ 1}
  have hBdim : Module.finrank Fq ↥(slotAnticode i0 W) = ravagnaniStep dims := by
    rw [finrank_slotAnticode_of_eq_firstDim hdims (firstDim_of_pos dims hr).symm,
      finrank_span_singleton fun h ↦ by simpa using congrFun h ⟨0, hpos0⟩, one_mul]
  apply le_antisymm ((ravagnaniWeight_le_of_mem (mem_ravagnaniAnticodes_iff.mpr
      ⟨i0, (firstDim_of_pos dims hr).symm, W, rfl⟩)
    (by rw [top_inf_eq, hBdim]; exact Nat.one_le_of_lt (ravagnaniStep_pos hdims))).trans_eq hBdim)
  obtain ⟨k, hk⟩ := ravagnaniStep_dvd_ravagnaniWeight hdims (⊤ : TensorCode Fq dims) 1
  have := le_ravagnaniWeight (⊤ : TensorCode Fq dims) (j := 1) (by
    have := (isTensorDims_iff.mp hdims).2.1; rw [finrank_top, finrank_tensorSpace,
      ← firstDim_mul_ravagnaniStep hdims]; exact Nat.mul_pos (by omega) (ravagnaniStep_pos hdims))
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · rw [mul_zero] at hk; omega
  · rw [hk]; exact Nat.le_mul_of_pos_right _ hkpos

/-- Step growth of Ravagnani tensor weights (`prop:proptR`(1)). -/
theorem ravagnaniWeight_add_step_le (hdims : IsTensorDims dims) (C : TensorCode Fq dims) {j : ℕ}
    (hj : j ≤ Module.finrank Fq ↥C) :
    ravagnaniWeight C j + ravagnaniStep dims ≤ ravagnaniWeight C (j + ravagnaniStep dims) := by
  have hm_pos := ravagnaniStep_pos hdims; by_cases hex : ∃ B ∈ ravagnaniAnticodes Fq dims,
      j + ravagnaniStep dims ≤ Module.finrank Fq ↥(C ⊓ B)
  · rcases exists_mem_ravagnaniAnticodes_eq_ravagnaniWeight hex with ⟨B, hBA, hjB, hBd⟩
    rw [← hBd]; rcases mem_ravagnaniAnticodes_iff.mp hBA with ⟨i, hi, W, rfl⟩
    have hBdim := finrank_slotAnticode_of_eq_firstDim hdims hi W
    have := Submodule.finrank_mono (inf_le_right : C ⊓ slotAnticode i W ≤ slotAnticode i W)
    have hW_pos : 1 ≤ Module.finrank Fq ↥W :=
      Nat.pos_of_ne_zero fun hW0 ↦ by rw [hW0, zero_mul] at hBdim; omega
    let bW := Module.finBasis Fq ↥W; let W' := (Submodule.span Fq
      (Set.range (bW ∘ Fin.castLE (Nat.sub_le _ 1)))).map W.subtype
    have hW'_dim : Module.finrank Fq ↥W' = Module.finrank Fq ↥W - 1 := by
      rw [Submodule.finrank_map_subtype_eq, finrank_span_eq_card
        (bW.linearIndependent.comp _ (Fin.castLE_injective _)), Fintype.card_fin]
    let B' := slotAnticode i W'; have hB'_le : B' ≤ slotAnticode i W :=
      (slotAnticode_le_slotAnticode_same_iff (dims_pos_of_isTensorDims hdims)).mpr
        (Submodule.map_subtype_le W _)
    have hB'_dim : Module.finrank Fq ↥B' + ravagnaniStep dims =
        Module.finrank Fq ↥(slotAnticode i W) := by
      rw [finrank_slotAnticode_of_eq_firstDim hdims hi W', hBdim, hW'_dim, ← add_one_mul,
        Nat.sub_add_cancel hW_pos]
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq (C ⊓ slotAnticode i W) B'
    rw [inf_assoc, inf_eq_right.mpr hB'_le] at hmod
    have := Submodule.finrank_mono (sup_le (inf_le_right : C ⊓ slotAnticode i W ≤ _) hB'_le)
    have := ravagnaniWeight_le_of_mem (C := C) (B := B')
      (mem_ravagnaniAnticodes_iff.mpr ⟨i, hi, W', rfl⟩) (j := j) (by omega); omega
  · rw [ravagnaniWeight_eq_fallback_of_not_exists hex]
    exact Nat.add_le_add_right (ravagnaniWeight_le_totalDim_of_le_finrank hdims C hj) _

private theorem ravagnaniWeight_add_mul_step_le (hdims : IsTensorDims dims)
    (C : TensorCode Fq dims) {j : ℕ} : ∀ s : ℕ, j + s * ravagnaniStep dims ≤ Module.finrank Fq ↥C →
      ravagnaniWeight C j + s * ravagnaniStep dims ≤
        ravagnaniWeight C (j + s * ravagnaniStep dims)
  | 0, _ => by simp
  | s + 1, hs => by
    have := add_one_mul s (ravagnaniStep dims)
    have hs' : j + s * ravagnaniStep dims ≤ Module.finrank Fq ↥C := by omega
    have h1 := ravagnaniWeight_add_mul_step_le hdims C s hs'
    have h2 := ravagnaniWeight_add_step_le hdims C hs'
    rw [show j + s * ravagnaniStep dims + ravagnaniStep dims = j + (s + 1) * ravagnaniStep dims
      by omega] at h2; omega

private theorem nat_sub_mul_singleton_bound (hdims : IsTensorDims dims) (C : TensorCode Fq dims)
    {j : ℕ} (hj : j ≤ Module.finrank Fq ↥C) : ravagnaniWeight C j ≤
      totalDim dims - ravagnaniStep dims * ((Module.finrank Fq ↥C - j) / ravagnaniStep dims) := by
  have hqm : j + ((Module.finrank Fq ↥C - j) / ravagnaniStep dims) * ravagnaniStep dims ≤
      Module.finrank Fq ↥C := by
    have := Nat.div_mul_le_self (Module.finrank Fq ↥C - j) (ravagnaniStep dims); omega
  have hb := (ravagnaniWeight_add_mul_step_le hdims C _ hqm).trans
    (ravagnaniWeight_le_totalDim_of_le_finrank hdims C hqm); rw [mul_comm] at hb; omega

private theorem ediv_nat_sub_eq {a b m : ℕ} (hba : b ≤ a) :
    Int.ediv ((a : ℤ) - (b : ℤ)) (m : ℤ) = (((a - b) / m : ℕ) : ℤ) := by
  change ((a : ℤ) - (b : ℤ)) / (m : ℤ) = _
  rw [show (a : ℤ) - (b : ℤ) = ((a - b : ℕ) : ℤ) by omega, Int.ofNat_ediv_ofNat]

/-- Singleton-type upper bound for Ravagnani tensor weights (`prop:proptR`(2)). -/
theorem ravagnaniWeight_singleton_bound (hdims : IsTensorDims dims) (C : TensorCode Fq dims)
    {j : ℕ} (hj : j ≤ Module.finrank Fq ↥C) : (ravagnaniWeight C j : ℤ) ≤ (totalDim dims : ℤ) -
      (ravagnaniStep dims : ℤ) *
        Int.ediv ((Module.finrank Fq ↥C : ℤ) - (j : ℤ)) (ravagnaniStep dims : ℤ) := by
  have := nat_sub_mul_singleton_bound hdims C hj
  have : ravagnaniStep dims * ((Module.finrank Fq ↥C - j) / ravagnaniStep dims) ≤
      totalDim dims := (Nat.mul_div_le _ _).trans ((Nat.sub_le _ _).trans (finrank_le_totalDim C))
  rw [ediv_nat_sub_eq hj]; omega

private theorem int_ediv_neg_one_of_two_le {m : ℤ} (hm : 2 ≤ m) : Int.ediv (-1) m = -1 := by
  have := (Int.le_ediv_iff_mul_le (by omega)).mpr (show -1 * m ≤ (-1 : ℤ) by linarith)
  have := (Int.ediv_lt_iff_lt_mul (by omega)).mpr (show (-1 : ℤ) < 0 * m by linarith)
  change (-1 : ℤ) / m = -1; omega

private theorem ravagnaniWeight_one_singleton_bound (hdims : IsTensorDims dims)
    (C : TensorCode Fq dims) : (ravagnaniWeight C 1 : ℤ) ≤ (totalDim dims : ℤ) -
      (ravagnaniStep dims : ℤ) *
        Int.ediv ((Module.finrank Fq ↥C : ℤ) - 1) (ravagnaniStep dims : ℤ) := by
  rcases Nat.eq_zero_or_pos (Module.finrank Fq ↥C) with hk0 | hkpos
  · obtain rfl : C = ⊥ := Submodule.finrank_eq_zero.mp hk0; rw [hk0, ravagnaniWeight_bot_one]
    push_cast; rw [int_ediv_neg_one_of_two_le (by exact_mod_cast two_le_ravagnaniStep hdims)]; omega
  · simpa using ravagnaniWeight_singleton_bound hdims C hkpos

private theorem isJTMRD_iff_nat {C : TensorCode Fq dims} {j : ℕ}
    (hj : j ≤ Module.finrank Fq ↥C) : IsJTMRD C j ↔ ravagnaniWeight C j =
      totalDim dims - ravagnaniStep dims * ((Module.finrank Fq ↥C - j) / ravagnaniStep dims) := by
  have : ravagnaniStep dims * ((Module.finrank Fq ↥C - j) / ravagnaniStep dims) ≤
      totalDim dims := (Nat.mul_div_le _ _).trans ((Nat.sub_le _ _).trans (finrank_le_totalDim C))
  rw [isJTMRD_iff, ediv_nat_sub_eq hj]; omega

private theorem isJTBMD_ravagnani_iff {C : TensorCode Fq dims} {j : ℕ} :
    IsJTBMD (ravagnaniAnticodes Fq dims) C j ↔
      totalDim dims < ravagnaniWeight (dualCode C) 1 + ravagnaniWeight C j := by
  rw [isJTBMD_iff, dualTensorWeight_ravagnani_eq, ← ravagnaniWeight_def]; omega

/-! ### Wei-Type Duality (`thm:weiduality`) and Literal Bound Counterexample -/

private theorem ravagnaniWeight_div_step_bounds (hdims : IsTensorDims dims)
    (D : TensorCode Fq dims) {a : ℕ} (ha1 : 1 ≤ a) (hak : a ≤ Module.finrank Fq ↥D) :
    1 ≤ ravagnaniWeight D a / ravagnaniStep dims ∧
      ravagnaniWeight D a / ravagnaniStep dims ≤ firstDim dims ∧
      (ravagnaniWeight D a / ravagnaniStep dims) * ravagnaniStep dims = ravagnaniWeight D a := by
  have hmul := Nat.div_mul_cancel (ravagnaniStep_dvd_ravagnaniWeight hdims D a)
  have hle_a := ha1.trans (le_ravagnaniWeight D hak)
  have hle_n := (ravagnaniWeight_le_totalDim_of_le_finrank hdims D hak).trans_eq
    (firstDim_mul_ravagnaniStep hdims).symm
  refine ⟨Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hmul; omega,
    Nat.le_of_mul_le_mul_right (hmul.trans_le hle_n) (ravagnaniStep_pos hdims), hmul⟩

private theorem ravagnaniWeight_div_lt_of_add_step_le (hdims : IsTensorDims dims)
    (D : TensorCode Fq dims) {a₁ a₂ : ℕ} (hstep : a₁ + ravagnaniStep dims ≤ a₂)
    (ha₂ : a₂ ≤ Module.finrank Fq ↥D) :
    ravagnaniWeight D a₁ / ravagnaniStep dims < ravagnaniWeight D a₂ / ravagnaniStep dims := by
  have hw := (ravagnaniWeight_add_step_le hdims D (by omega)).trans (ravagnaniWeight_mono D hstep)
  have hd₁ := Nat.div_mul_cancel (ravagnaniStep_dvd_ravagnaniWeight hdims D a₁)
  have hd₂ := Nat.div_mul_cancel (ravagnaniStep_dvd_ravagnaniWeight hdims D a₂)
  have hmul_le : (ravagnaniWeight D a₁ / ravagnaniStep dims + 1) * ravagnaniStep dims ≤
      (ravagnaniWeight D a₂ / ravagnaniStep dims) * ravagnaniStep dims := by
    rw [add_mul, one_mul, hd₁, hd₂]; exact hw
  have := Nat.le_of_mul_le_mul_right hmul_le (ravagnaniStep_pos hdims); omega

private theorem weiDualSet_subset_Icc (hdims : IsTensorDims dims) (C : TensorCode Fq dims)
    (p : ℤ) : weiDualSet C p ⊆ Set.Icc 1 (firstDim dims) := by
  rw [weiDualSet_def]; rintro s ⟨i, _, _, rfl⟩
  have hb := ravagnaniWeight_div_step_bounds hdims (dualCode C)
    (a := (p + i * (ravagnaniStep dims : ℤ)).toNat) (by omega) (by omega); exact ⟨hb.1, hb.2.1⟩

private theorem weiPrimalBarSet_subset_Icc (hdims : IsTensorDims dims) (C : TensorCode Fq dims)
    (qIdx : ℤ) : weiPrimalBarSet C qIdx ⊆ Set.Icc 1 (firstDim dims) := by
  rw [weiPrimalBarSet_def]; rintro s ⟨i, _, _, rfl⟩
  have := ravagnaniWeight_div_step_bounds hdims C
    (a := (qIdx + i * (ravagnaniStep dims : ℤ)).toNat) (by omega) (by omega)
  exact ⟨by omega, by omega⟩

private theorem wei_disjoint_contra (hdims : IsTensorDims dims)
    {X Y : TensorCode Fq dims} (hY : Y = dualCode X) {a b t : ℕ}
    (hb : b ≤ Module.finrank Fq ↥X) (hwb : ravagnaniWeight X b = t * ravagnaniStep dims)
    (hsum : a + Module.finrank Fq ↥X + t * ravagnaniStep dims ≤ b + totalDim dims)
    (hwa : ravagnaniWeight Y a < (firstDim dims - t + 1) * ravagnaniStep dims → False) : False := by
  have hm_pos := ravagnaniStep_pos hdims; have hn_eq := firstDim_mul_ravagnaniStep hdims
  obtain ⟨B, hBm, hbB, hBd⟩ := exists_mem_ravagnaniAnticodes_eq_ravagnaniWeight
    (C := X) (j := b) ⟨⊤, top_mem_ravagnaniAnticodes hdims, by rw [inf_top_eq]; exact hb⟩
  have hBdd : Module.finrank Fq ↥(dualCode B) = (firstDim dims - t) * ravagnaniStep dims := by
    rw [finrank_dualCode, hBd, hwb, ← hn_eq, ← Nat.sub_mul]
  have hid := finrank_inf_add_totalDim X B; rw [hBd, hwb, ← hY] at hid
  have hdm : dualCode B ∈ ravagnaniAnticodes Fq dims := by
    rw [← dualAnticodeFamily_ravagnani_eq, mem_dualAnticodeFamily_iff]; exact ⟨B, hBm, rfl⟩
  exact hwa (((ravagnaniWeight_le_of_mem hdm (by omega)).trans_eq hBdd).trans_lt
    ((Nat.mul_lt_mul_right hm_pos).mpr (Nat.lt_succ_self _)))

private theorem disjoint_weiDualSet_weiPrimalBarSet (hdims : IsTensorDims dims)
    (C : TensorCode Fq dims) (p : ℤ) :
    Disjoint (weiDualSet C p) (weiPrimalBarSet C (p + (Module.finrank Fq ↥C : ℤ))) := by
  rw [Set.disjoint_left, weiDualSet_def, weiPrimalBarSet_def]
  rintro s ⟨i, ha1Z, hakZ, hsa⟩ ⟨i', hb1Z, hbkZ, hsb⟩
  have hm_pos := ravagnaniStep_pos hdims; have hn_eq := firstDim_mul_ravagnaniStep hdims
  set a := (p + i * (ravagnaniStep dims : ℤ)).toNat
  set b := (p + (Module.finrank Fq ↥C : ℤ) + i' * (ravagnaniStep dims : ℤ)).toNat
  have ha_eq : (a : ℤ) = p + i * (ravagnaniStep dims : ℤ) := Int.toNat_of_nonneg (by omega)
  have hb_eq : (b : ℤ) = p + (Module.finrank Fq ↥C : ℤ) + i' * (ravagnaniStep dims : ℤ) :=
    Int.toNat_of_nonneg (by omega)
  have hba := ravagnaniWeight_div_step_bounds hdims (dualCode C) (a := a) (by omega) (by omega)
  have hbb := ravagnaniWeight_div_step_bounds hdims C (a := b) (by omega) (by omega)
  have hwa : ravagnaniWeight (dualCode C) a = s * ravagnaniStep dims := hsa ▸ hba.2.2.symm
  have hs_le : s ≤ firstDim dims := hsa ▸ hba.2.1; have hs_pos : 1 ≤ s := hsa ▸ hba.1
  have hwb : ravagnaniWeight C b = (firstDim dims + 1 - s) * ravagnaniStep dims :=
    (show ravagnaniWeight C b / ravagnaniStep dims = firstDim dims + 1 - s by
      have := hbb.1; have := hbb.2.1; omega) ▸ hbb.2.2.symm
  by_cases hi_cmp : i ≤ i' + (s : ℤ) - 1
  · have := mul_nonneg (show (0 : ℤ) ≤ i' + (s : ℤ) - 1 - i by omega)
      (Int.natCast_nonneg (ravagnaniStep dims))
    have hsumZ : (a : ℤ) + (Module.finrank Fq ↥C : ℤ) + ((firstDim dims : ℤ) + 1 - (s : ℤ)) *
        (ravagnaniStep dims : ℤ) ≤ (b : ℤ) + (firstDim dims : ℤ) * (ravagnaniStep dims : ℤ) := by
      rw [ha_eq, hb_eq]; linarith
    refine wei_disjoint_contra hdims rfl (by omega) hwb ?_ fun hlt ↦ by
      rw [hwa, show firstDim dims - (firstDim dims + 1 - s) + 1 = s by omega] at hlt; omega
    rw [← hn_eq]; zify
    rwa [show ((firstDim dims + 1 - s : ℕ) : ℤ) = (firstDim dims : ℤ) + 1 - (s : ℤ) by omega]
  · have hk_sum := finrank_add_finrank_dualCode C; rw [← hn_eq] at hk_sum
    have := mul_nonneg (show (0 : ℤ) ≤ i - (i' + (s : ℤ)) by omega)
      (Int.natCast_nonneg (ravagnaniStep dims))
    have hsumZ : (b : ℤ) + (Module.finrank Fq ↥(dualCode C) : ℤ) + (s : ℤ) *
        (ravagnaniStep dims : ℤ) ≤ (a : ℤ) + (firstDim dims : ℤ) * (ravagnaniStep dims : ℤ) := by
      zify at hk_sum; rw [ha_eq, hb_eq]; linarith
    exact wei_disjoint_contra hdims (dualCode_dualCode C).symm (by omega) hwa
      (by rw [← hn_eq]; exact_mod_cast hsumZ) fun hlt ↦ by
      rw [hwb, show firstDim dims - s + 1 = firstDim dims + 1 - s by omega] at hlt; omega

/-- Wei-type duality (`thm:weiduality`) for Ravagnani tensor weights:
$S_p(\mathcal{C}^\perp) = [n_1] \setminus \overline{S}_{p + k}(\mathcal{C})$ for every
$1 \le p \le \frac{n}{n_1}$. -/
theorem weiDualSet_eq_diff_weiPrimalBarSet (hdims : IsTensorDims dims) (C : TensorCode Fq dims)
    {p : ℤ} (hp1 : 1 ≤ p) (hpm : p ≤ (ravagnaniStep dims : ℤ)) : weiDualSet C p =
      Set.Icc 1 (firstDim dims) \ weiPrimalBarSet C (p + (Module.finrank Fq ↥C : ℤ)) := by
  classical
  let m := ravagnaniStep dims; let n₁ := firstDim dims
  let k := Module.finrank Fq ↥C; let kd := Module.finrank Fq ↥(dualCode C)
  have hm_pos := ravagnaniStep_pos hdims; have hnZ : (n₁ : ℤ) * m = (k : ℤ) + kd := by
    exact_mod_cast (firstDim_mul_ravagnaniStep hdims).trans (finrank_add_finrank_dualCode C).symm
  let F₁ : Finset ℕ := (Finset.range n₁).filter fun u ↦ p + (u : ℤ) * m ≤ kd
  let F₂ : Finset ℕ := (Finset.range n₁).filter fun u ↦ ¬(p + (u : ℤ) * m ≤ kd)
  let f₁ (u : ℕ) := ravagnaniWeight (dualCode C) (p + (u : ℤ) * m).toNat / m
  let f₂ (u : ℕ) := n₁ + 1 - ravagnaniWeight C (p + k + ((u : ℤ) - n₁) * m).toNat / m
  have hident (u : ℤ) : p + k + (u - n₁) * m = p + u * m - kd := by linarith
  have hS₁ : ((F₁.image f₁ : Finset ℕ) : Set ℕ) = weiDualSet C p := by
    ext s; simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, weiDualSet_def, f₁]
    refine ⟨fun ⟨u, hu, h⟩ ↦ ⟨u, by nlinarith [(Finset.mem_filter.mp hu).2],
      (Finset.mem_filter.mp hu).2, h⟩, fun ⟨i, h1, hle, h⟩ ↦ ?_⟩
    have hi0 : 0 ≤ i := by nlinarith
    have hi_lt : i < n₁ := by nlinarith
    have hiZ : ((i.toNat : ℕ) : ℤ) = i := Int.toNat_of_nonneg hi0
    exact ⟨i.toNat, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      by rwa [hiZ]⟩, by rwa [hiZ]⟩
  have hS₂ : ((F₂.image f₂ : Finset ℕ) : Set ℕ) = weiPrimalBarSet C (p + k) := by
    ext s; simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, weiPrimalBarSet_def, f₂]
    refine ⟨fun ⟨u, hu, h⟩ ↦ ?_, fun ⟨i', h1, hle, h⟩ ↦ ?_⟩
    · have hu_m := Finset.mem_filter.mp hu
      have := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.mem_range.mp hu_m.1 :
        (u : ℤ) + 1 ≤ n₁) (by omega : (0 : ℤ) ≤ m)
      have := hu_m.2; exact ⟨(u : ℤ) - n₁, by rw [hident]; omega, by rw [hident]; linarith, h⟩
    · set uZ : ℤ := i' + n₁; have hi'_eq : i' = uZ - n₁ := by omega
      rw [hi'_eq, hident] at h1 hle; have hu0 : 0 ≤ uZ := by nlinarith
      have hu_lt : uZ < n₁ := by nlinarith
      have huZ : ((uZ.toNat : ℕ) : ℤ) = uZ := Int.toNat_of_nonneg hu0
      exact ⟨uZ.toNat, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        by rw [huZ]; omega⟩, by rwa [huZ, ← hi'_eq]⟩
  have hmul_le : ∀ {x y : ℕ}, x < y → ((x : ℤ) + 1) * m ≤ (y : ℤ) * m := fun h ↦
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by omega)
  have hinj₁ : Set.InjOn f₁ F₁ := StrictMonoOn.injOn fun u₁ hu₁ u₂ hu₂ hlt ↦ by
    rw [Finset.mem_coe, Finset.mem_filter] at hu₁ hu₂
    have ha₁ := Int.toNat_of_nonneg (by positivity : 0 ≤ p + (u₁ : ℤ) * m)
    have ha₂ := Int.toNat_of_nonneg (by positivity : 0 ≤ p + (u₂ : ℤ) * m)
    have := hmul_le hlt; refine ravagnaniWeight_div_lt_of_add_step_le hdims (dualCode C) ?_
      (by omega)
    exact_mod_cast (by linarith : ((p + (u₁ : ℤ) * m).toNat : ℤ) + m ≤ (p + (u₂ : ℤ) * m).toNat)
  have hinj₂ : Set.InjOn f₂ F₂ := StrictAntiOn.injOn fun u₁ hu₁ u₂ hu₂ hlt ↦ by
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hu₁ hu₂
    set z₁ := p + k + ((u₁ : ℤ) - n₁) * m; set z₂ := p + k + ((u₂ : ℤ) - n₁) * m
    have hz₁_eq := hident u₁; have hz₂_eq := hident u₂
    have := hmul_le hu₂.1; have := hmul_le hlt
    have hz₁Z : (z₁.toNat : ℤ) = z₁ := Int.toNat_of_nonneg (by linarith [hu₁.2])
    have hz₂Z : (z₂.toNat : ℤ) = z₂ := Int.toNat_of_nonneg (by linarith [hu₂.2])
    have hz₂_leN : z₂.toNat ≤ k := by exact_mod_cast (by linarith : (z₂.toNat : ℤ) ≤ k)
    have hdiv_lt := ravagnaniWeight_div_lt_of_add_step_le hdims C
      (by exact_mod_cast (by linarith : (z₁.toNat : ℤ) + m ≤ z₂.toNat)) hz₂_leN
    have := (ravagnaniWeight_div_step_bounds hdims C (by omega) hz₂_leN).2.1
    change firstDim dims + 1 - ravagnaniWeight C z₂.toNat / ravagnaniStep dims <
      firstDim dims + 1 - ravagnaniWeight C z₁.toNat / ravagnaniStep dims; omega
  let S₁ := F₁.image f₁; let S₂ := F₂.image f₂; have hdisj : Disjoint S₁ S₂ :=
    Finset.disjoint_coe.mp (hS₁ ▸ hS₂ ▸ disjoint_weiDualSet_weiPrimalBarSet hdims C p)
  have hunion : S₁ ∪ S₂ = Finset.Icc 1 n₁ := Finset.eq_of_subset_of_card_le
    (by rw [← Finset.coe_subset, Finset.coe_union, Finset.coe_Icc, hS₁, hS₂]
        exact Set.union_subset (weiDualSet_subset_Icc hdims C p)
          (weiPrimalBarSet_subset_Icc hdims C _))
    (by rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj₁,
          Finset.card_image_of_injOn hinj₂, Finset.card_filter_add_card_filter_not,
          Finset.card_range]; simp)
  rw [← hS₁, ← hS₂, ← Finset.coe_Icc, ← Finset.coe_sdiff]; congr 1; ext x
  rw [← hunion, Finset.mem_sdiff, Finset.mem_union]
  exact ⟨fun hx ↦ ⟨Or.inl hx, Finset.disjoint_left.mp hdisj hx⟩, fun ⟨hx, h⟩ ↦ hx.resolve_right h⟩

private theorem le_of_mem_weiDualSet (C : TensorCode Fq dims) {p : ℤ} {x : ℕ}
    (hx : x ∈ weiDualSet C p) : ravagnaniWeight (dualCode C) 1 / ravagnaniStep dims ≤ x := by
  rw [weiDualSet_def] at hx; rcases hx with ⟨i, _, -, rfl⟩
  exact Nat.div_le_div_right (ravagnaniWeight_mono (dualCode C) (by omega))

private noncomputable def weiBarFn (C : TensorCode Fq dims) (p s : ℕ) : ℕ :=
  firstDim dims + 1 -
    ravagnaniWeight C (Module.finrank Fq ↥C + p - s * ravagnaniStep dims) / ravagnaniStep dims

private theorem weiPrimalBarSet_eq_image_Icc (hdims : IsTensorDims dims) (C : TensorCode Fq dims)
    {p : ℕ} (hp1 : 1 ≤ p) (hpm : p ≤ ravagnaniStep dims) :
    weiPrimalBarSet C ((p : ℤ) + (Module.finrank Fq ↥C : ℤ)) = ↑((Finset.Icc 1
      ((Module.finrank Fq ↥C + p - 1) / ravagnaniStep dims)).image (weiBarFn C p)) := by
  have hm_pos := ravagnaniStep_pos hdims; ext x
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_Icc, weiPrimalBarSet_def,
    weiBarFn]
  have hsmZ (s : ℕ) : (-(s : ℤ)) * (ravagnaniStep dims : ℤ) =
      -((s * ravagnaniStep dims : ℕ) : ℤ) := by push_cast; ring
  refine ⟨fun ⟨i, h1, hle, h⟩ ↦ ?_, fun ⟨s, ⟨hs1, hsN⟩, h⟩ ↦ ?_⟩
  · have hi_neg : i ≤ -1 := by nlinarith
    set s : ℕ := (-i).toNat; have hi_eq : i = -(s : ℤ) := by omega
    rw [hi_eq, hsmZ] at h1
    exact ⟨s, ⟨by omega, (Nat.le_div_iff_mul_le hm_pos).mpr (by omega)⟩, by
      rwa [hi_eq, hsmZ, show ((p : ℤ) + (Module.finrank Fq ↥C : ℤ) +
        -((s * ravagnaniStep dims : ℕ) : ℤ)).toNat =
        Module.finrank Fq ↥C + p - s * ravagnaniStep dims by omega] at h⟩
  · have hs_mul := (Nat.le_div_iff_mul_le hm_pos).mp hsN
    have hp_le := hpm.trans (Nat.le_mul_of_pos_left _ hs1)
    exact ⟨-(s : ℤ), by rw [hsmZ]; omega, by rw [hsmZ]; omega, by
      rwa [hsmZ, show ((p : ℤ) + (Module.finrank Fq ↥C : ℤ) +
        -((s * ravagnaniStep dims : ℕ) : ℤ)).toNat =
        Module.finrank Fq ↥C + p - s * ravagnaniStep dims by omega]⟩

private theorem strictMonoOn_weiBarFn (hdims : IsTensorDims dims) (C : TensorCode Fq dims)
    {p : ℕ} (hp1 : 1 ≤ p) (hpm : p ≤ ravagnaniStep dims) : StrictMonoOn (weiBarFn C p)
      ↑(Finset.Icc 1 ((Module.finrank Fq ↥C + p - 1) / ravagnaniStep dims)) := by
  intro s₁ hs₁ s₂ hs₂ hlt; rw [Finset.mem_coe, Finset.mem_Icc] at hs₁ hs₂
  have := (Nat.le_div_iff_mul_le (ravagnaniStep_pos hdims)).mp hs₂.2
  have := hpm.trans (Nat.le_mul_of_pos_left _ hs₁.1)
  have hstep_mul := Nat.mul_le_mul_right (ravagnaniStep dims) hlt
  rw [Nat.succ_eq_add_one, add_one_mul] at hstep_mul
  let a₁ := Module.finrank Fq ↥C + p - s₂ * ravagnaniStep dims
  let a₂ := Module.finrank Fq ↥C + p - s₁ * ravagnaniStep dims
  have := ravagnaniWeight_div_lt_of_add_step_le hdims C (a₁ := a₁) (a₂ := a₂) (by omega) (by omega)
  have := (ravagnaniWeight_div_step_bounds hdims C (a := a₂) (by omega) (by omega)).2.1
  change firstDim dims + 1 - ravagnaniWeight C a₂ / ravagnaniStep dims <
    firstDim dims + 1 - ravagnaniWeight C a₁ / ravagnaniStep dims; omega

/-! ### $j$-TMRD Periodicity, Characterizations, and Primal-Dual Bounds (`sec:TMRD`) -/

private theorem ravagnaniStep_fin_two {dims : Fin 2 → ℕ} (hdims : IsTensorDims dims) :
    ravagnaniStep dims = dims 1 := by
  have h := firstDim_mul_ravagnaniStep hdims
  rw [firstDim_of_pos dims (by decide), totalDim_def, Fin.prod_univ_two] at h
  exact Nat.eq_of_mul_eq_mul_left (dims_pos_of_isTensorDims hdims 0) h

/-- For $r = 2$ and $\mathcal{C} \ne \{0\}$, $t_1^{\mathrm{R}}(\mathcal{C}) = n_2 d(\mathcal{C})$
(`rem:MRD`). -/
theorem ravagnaniWeight_one_dim_two {dims : Fin 2 → ℕ} (hdims : IsTensorDims dims)
    (C : TensorCode Fq dims) (hC : C ≠ ⊥) : ravagnaniWeight C 1 = dims 1 * minRankDist C := by
  obtain ⟨c₀, hc₀C, hc₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  rcases (by rw [minRankDist_def]; exact Nat.sInf_mem ⟨_, c₀, hc₀C, hc₀0, rfl⟩ :
      minRankDist C ∈ { d : ℕ | ∃ c ∈ C, c ≠ 0 ∧
        PiTensorProduct.tensorRank Fq (fun i : Fin 2 ↦ Fin (dims i) → Fq) c = d }) with
    ⟨c, hcC, hc0, hcd⟩
  have hi0 : dims 0 = firstDim dims := (firstDim_of_pos dims (by decide)).symm; apply le_antisymm
  · classical
    obtain ⟨f, hf⟩ := PiTensorProduct.tensorRank_le_iff.mp hcd.le
    let W : Submodule Fq (Fin (dims 0) → Fq) :=
      Submodule.span Fq ↑(Finset.univ.image fun s : Fin (minRankDist C) ↦ f s 0)
    have hW_dim : Module.finrank Fq ↥W ≤ minRankDist C :=
      (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans (by simp))
    have hcW : c ∈ slotAnticode 0 W := by
      rw [← hf]; refine Submodule.sum_mem _ fun s _ ↦ ?_; rw [slotAnticode_def, closureSubspace_def]
      refine Submodule.subset_span ⟨f s, fun j ↦ ?_, rfl⟩; split_ifs with h
      · subst h; have hm : f s 0 ∈ (W : Submodule Fq (Fin (dims 0) → Fq)) :=
          Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ s)))
        simpa [finCongr] using hm
      · exact Submodule.mem_top
    have h1B : 1 ≤ Module.finrank Fq ↥(C ⊓ slotAnticode 0 W) := Nat.pos_of_ne_zero fun h0 ↦ hc0 (by
      simpa using (Submodule.finrank_eq_zero.mp h0 ▸ ⟨hcC, hcW⟩ : c ∈ (⊥ : TensorCode Fq dims)))
    have hle := ravagnaniWeight_le_of_mem (mem_ravagnaniAnticodes_iff.mpr ⟨0, hi0, W, rfl⟩) h1B
    rw [finrank_slotAnticode_of_eq_firstDim hdims hi0, ravagnaniStep_fin_two hdims, mul_comm] at hle
    exact hle.trans (Nat.mul_le_mul_left _ hW_dim)
  · have hC_pos := Nat.pos_of_ne_zero fun h0 ↦ hC (Submodule.finrank_eq_zero.mp h0)
    obtain ⟨B, hBA, h1B, hBd⟩ := exists_mem_ravagnaniAnticodes_eq_ravagnaniWeight
      (C := C) (j := 1) ⟨⊤, top_mem_ravagnaniAnticodes hdims, by rw [inf_top_eq]; exact hC_pos⟩
    rcases mem_ravagnaniAnticodes_iff.mp hBA with ⟨i, hi, W, rfl⟩
    have hne_bot : C ⊓ slotAnticode i W ≠ ⊥ := fun hb ↦ by rw [hb, finrank_bot] at h1B; omega
    obtain ⟨x, hxCB, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hd_le : minRankDist C ≤ Module.finrank Fq ↥W :=
      (by rw [minRankDist_def]; exact Nat.sInf_le ⟨x, hxCB.1, hx0, rfl⟩ : minRankDist C ≤ _).trans
        (tensorRank_le_finrank_of_mem_slotAnticode_fin_two hdims i W hxCB.2)
    rw [← hBd, finrank_slotAnticode_of_eq_firstDim hdims hi, ravagnaniStep_fin_two hdims,
      mul_comm (Module.finrank Fq ↥W)]; exact Nat.mul_le_mul_left _ hd_le

/-- For $r = 2$ and $\mathcal{C} \ne \{0\}$, $\mathcal{C}$ is $1$-TMRD iff
$d(\mathcal{C}) = n_1 - \lfloor (k - 1)/n_2 \rfloor$ (`rem:MRD`). -/
theorem isOneTMRD_dim_two_iff {dims : Fin 2 → ℕ} (hdims : IsTensorDims dims)
    (C : TensorCode Fq dims) (hC : C ≠ ⊥) : IsJTMRD C 1 ↔ (minRankDist C : ℤ) =
      (dims 0 : ℤ) - Int.ediv ((Module.finrank Fq ↥C : ℤ) - 1) (dims 1 : ℤ) := by
  rw [isJTMRD_iff, ravagnaniWeight_one_dim_two hdims C hC, ravagnaniStep_fin_two hdims,
    totalDim_def, Fin.prod_univ_two]
  have hd1 : (dims 1 : ℤ) ≠ 0 := by exact_mod_cast (dims_pos_of_isTensorDims hdims 1).ne'
  push_cast; rw [show (dims 0 : ℤ) * (dims 1 : ℤ) -
      (dims 1 : ℤ) * Int.ediv ((Module.finrank Fq ↥C : ℤ) - 1) (dims 1 : ℤ) =
    (dims 1 : ℤ) * ((dims 0 : ℤ) - Int.ediv ((Module.finrank Fq ↥C : ℤ) - 1) (dims 1 : ℤ)) by ring]
  exact mul_right_inj' hd1

/-- Periodicity of $j$-TMRD codes (`lem:j+mTBMD`). -/
theorem IsJTMRD.add_ravagnaniStep (hdims : IsTensorDims dims) {C : TensorCode Fq dims} {j : ℕ}
    (hj : j + ravagnaniStep dims ≤ Module.finrank Fq ↥C) (hC : IsJTMRD C j) :
    IsJTMRD C (j + ravagnaniStep dims) := by
  have hj_le : j ≤ Module.finrank Fq ↥C := by omega
  rw [isJTMRD_iff_nat hj]; rw [isJTMRD_iff_nat hj_le] at hC
  have hdiv : (Module.finrank Fq ↥C - j) / ravagnaniStep dims =
      (Module.finrank Fq ↥C - (j + ravagnaniStep dims)) / ravagnaniStep dims + 1 := by
    rw [show Module.finrank Fq ↥C - j =
      (Module.finrank Fq ↥C - (j + ravagnaniStep dims)) + ravagnaniStep dims by omega,
      Nat.add_div_right _ (ravagnaniStep_pos hdims)]
  have hmul_le : ravagnaniStep dims * ((Module.finrank Fq ↥C - j) / ravagnaniStep dims) ≤
      totalDim dims := (Nat.mul_div_le _ _).trans ((Nat.sub_le _ _).trans (finrank_le_totalDim C))
  have := ravagnaniWeight_add_step_le hdims C hj_le
  have := nat_sub_mul_singleton_bound hdims C hj; rw [hdiv, mul_add, mul_one] at hC hmul_le; omega

private theorem IsJTMRD.add_mul_ravagnaniStep (hdims : IsTensorDims dims) {C : TensorCode Fq dims}
    {j : ℕ} (hC : IsJTMRD C j) : ∀ u : ℕ, j + u * ravagnaniStep dims ≤ Module.finrank Fq ↥C →
      IsJTMRD C (j + u * ravagnaniStep dims)
  | 0, _ => by simpa using hC
  | u + 1, hu => by
    have hu' : j + u * ravagnaniStep dims + ravagnaniStep dims ≤ Module.finrank Fq ↥C := by
      simpa [Nat.succ_mul, add_assoc] using hu
    simpa [Nat.succ_mul, add_assoc] using
      (hC.add_mul_ravagnaniStep hdims u (by omega)).add_ravagnaniStep hdims hu'

/-- The zero tensor code $\{0\}$ is $1$-TMRD (`L719–721`). -/
theorem isJTMRD_bot_one (hdims : IsTensorDims dims) : IsJTMRD (⊥ : TensorCode Fq dims) 1 := by
  rw [isJTMRD_iff, ravagnaniWeight_bot_one, finrank_bot]; push_cast
  rw [int_ediv_neg_one_of_two_le (by exact_mod_cast two_le_ravagnaniStep hdims)]; omega

/-- The full ambient tensor space $\mathbb{F}$ is $1$-TMRD (`L719–721`). -/
theorem isJTMRD_top_one (hdims : IsTensorDims dims) : IsJTMRD (⊤ : TensorCode Fq dims) 1 := by
  have hdims' := hdims; rw [isTensorDims_iff] at hdims'
  have hm_pos := ravagnaniStep_pos hdims; have hn1_pos : 1 ≤ firstDim dims := by omega
  have htop_pos : 1 ≤ Module.finrank Fq ↥(⊤ : TensorCode Fq dims) := by
    rw [finrank_top, finrank_tensorSpace, ← ravagnaniStep_mul_firstDim hdims]
    exact Nat.mul_pos hm_pos hn1_pos
  rw [isJTMRD_iff_nat htop_pos, ravagnaniWeight_top_one hdims, finrank_top, finrank_tensorSpace,
    ← ravagnaniStep_mul_firstDim hdims]
  have hsub : ravagnaniStep dims * firstDim dims - 1 =
      (ravagnaniStep dims - 1) + ravagnaniStep dims * (firstDim dims - 1) := by
    zify [Nat.mul_pos hm_pos hn1_pos, hn1_pos, Nat.one_le_of_lt hm_pos]; ring
  rw [hsub, Nat.add_mul_div_left _ _ hm_pos, Nat.div_eq_of_lt (by omega), zero_add,
    ← Nat.mul_sub_left_distrib, show firstDim dims - (firstDim dims - 1) = 1 by omega, mul_one]

private theorem mod_add_div_ravagnaniStep {j m : ℕ} (hj1 : 1 ≤ j) :
    ((j - 1) % m + 1) + ((j - 1) / m) * m = j := by
  have := Nat.div_add_mod (j - 1) m; rw [mul_comm] at this; omega

private theorem sub_div_eq_div_of_le_mod {k x m : ℕ} (hm : 0 < m) (hx1 : 1 ≤ x)
    (hxm : x ≤ k % m) : (k - x) / m = k / m := by
  have hdm := Nat.div_add_mod k m; have hrm := Nat.mod_lt k hm
  refine nat_div_eq_of_bounds hm (by omega) ?_; rw [mul_add_one]; omega

private theorem forall_isJTMRD_of_dvd (hdims : IsTensorDims dims) {C : TensorCode Fq dims}
    (hC : 1 ≤ Module.finrank Fq ↥C) (h1 : IsJTMRD C 1)
    (hdvd : ravagnaniStep dims ∣ Module.finrank Fq ↥C) :
    ∀ j, 1 ≤ j → j ≤ Module.finrank Fq ↥C → IsJTMRD C j := by
  have hm_pos := ravagnaniStep_pos hdims; obtain ⟨α, hα_eq⟩ := hdvd
  have hα_pos : 1 ≤ α := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hα_eq; omega
  have hdiv_eq : ∀ x, 1 ≤ x → x ≤ ravagnaniStep dims →
      (Module.finrank Fq ↥C - x) / ravagnaniStep dims = α - 1 := fun x _ hxm ↦ by
    have : ravagnaniStep dims * (α - 1) + ravagnaniStep dims = ravagnaniStep dims * α := by
      rw [← mul_add_one, Nat.sub_add_cancel hα_pos]
    rw [show Module.finrank Fq ↥C - x = (ravagnaniStep dims - x) + ravagnaniStep dims * (α - 1)
      by omega, Nat.add_mul_div_left _ _ hm_pos, Nat.div_eq_of_lt (by omega), zero_add]
  intro j hj1 hjk; have hj_eq := mod_add_div_ravagnaniStep (m := ravagnaniStep dims) hj1
  have := Nat.mod_lt (j - 1) hm_pos; rw [← hj_eq]
  refine IsJTMRD.add_mul_ravagnaniStep hdims (j := (j - 1) % ravagnaniStep dims + 1) ?_ _ (by omega)
  have h1_eq := (isJTMRD_iff_nat hC).mp h1
  rw [hdiv_eq 1 le_rfl (Nat.one_le_of_lt hm_pos)] at h1_eq; rw [isJTMRD_iff_nat (by omega)]
  exact le_antisymm (nat_sub_mul_singleton_bound hdims C (by omega))
    (by rw [hdiv_eq _ (by omega) (by omega), ← h1_eq]; exact ravagnaniWeight_mono C (by omega))

private theorem dual_one_div_mem_weiDualSet (C : TensorCode Fq dims)
    (hkd : 1 ≤ Module.finrank Fq ↥(dualCode C)) :
    ravagnaniWeight (dualCode C) 1 / ravagnaniStep dims ∈ weiDualSet C 1 := by
  rw [weiDualSet_def]; exact ⟨0, by omega, by omega, by simp⟩

private theorem isOneTMRD_dualCode_of_forall_isJTMRD (hdims : IsTensorDims dims)
    {C : TensorCode Fq dims} (hkd : 1 ≤ Module.finrank Fq ↥(dualCode C))
    (hall : ∀ j, 1 ≤ j → j ≤ Module.finrank Fq ↥C → IsJTMRD C j) : IsJTMRD (dualCode C) 1 := by
  have hm_pos := ravagnaniStep_pos hdims; have hn_eq := ravagnaniStep_mul_firstDim hdims
  obtain ⟨_, htarget⟩ := dual_singleton_target_of_pos hdims hkd; rw [isJTMRD_iff_nat hkd]
  refine le_antisymm (nat_sub_mul_singleton_bound hdims (dualCode C) hkd) ?_; rw [htarget]
  have hd_dvd := Nat.div_mul_cancel (ravagnaniStep_dvd_ravagnaniWeight hdims (dualCode C) 1)
  have hd_mem := dual_one_div_mem_weiDualSet C hkd
  rw [weiDualSet_eq_diff_weiPrimalBarSet hdims C (p := 1) le_rfl (by omega)] at hd_mem
  have hd_gt : Module.finrank Fq ↥C / ravagnaniStep dims <
      ravagnaniWeight (dualCode C) 1 / ravagnaniStep dims := by
    by_contra hle; apply hd_mem.2
    have hbar := weiPrimalBarSet_eq_image_Icc hdims C (p := 1) le_rfl (by omega)
    rw [Nat.cast_one] at hbar; rw [hbar, Finset.mem_coe, Finset.mem_image]
    set t := ravagnaniWeight (dualCode C) 1 / ravagnaniStep dims
    have hd_mul := (Nat.le_div_iff_mul_le hm_pos).mp (show t ≤ Module.finrank Fq ↥C / _ by omega)
    have := Nat.mul_pos hd_mem.1.1 hm_pos
    refine ⟨t, Finset.mem_Icc.mpr ⟨hd_mem.1.1, by change _ ≤ Module.finrank Fq ↥C / _; omega⟩, ?_⟩
    have hjs_tmrd := (isJTMRD_iff_nat (j := Module.finrank Fq ↥C + 1 - t * ravagnaniStep dims)
      (by omega)).mp (hall _ (by omega) (by omega))
    have hjs_div : (Module.finrank Fq ↥C - (Module.finrank Fq ↥C + 1 - t * ravagnaniStep dims)) /
        ravagnaniStep dims = t - 1 := nat_div_eq_of_bounds hm_pos
      (by rw [Nat.mul_sub_left_distrib, mul_one, mul_comm _ t]; omega)
      (by rw [Nat.sub_add_cancel hd_mem.1.1, mul_comm _ t]; omega)
    have h1 : totalDim dims - ravagnaniStep dims * (t - 1) =
        (firstDim dims + 1 - t) * ravagnaniStep dims := by
      rw [← hn_eq, ← Nat.mul_sub_left_distrib, mul_comm]; congr 1
      have : 1 ≤ t := hd_mem.1.1; have : t ≤ firstDim dims := hd_mem.1.2; omega
    have : 1 ≤ t := hd_mem.1.1; have : t ≤ firstDim dims := hd_mem.1.2
    change weiBarFn C 1 t = t
    rw [weiBarFn, hjs_tmrd, hjs_div, h1, Nat.mul_div_cancel _ hm_pos]; omega
  rw [← hd_dvd]; exact Nat.mul_le_mul_right _ (by omega)

/-- Characterization of codes that are $j$-TMRD for all $j \in [k]$ (`prop:jTMRD`). -/
theorem forall_isJTMRD_iff (hdims : IsTensorDims dims) {C : TensorCode Fq dims}
    (hC : 1 ≤ Module.finrank Fq ↥C) : (∀ j, 1 ≤ j → j ≤ Module.finrank Fq ↥C → IsJTMRD C j) ↔
      IsJTMRD C 1 ∧ (ravagnaniStep dims ∣ Module.finrank Fq ↥C ∨
        (¬ravagnaniStep dims ∣ Module.finrank Fq ↥C ∧ IsJTMRD (dualCode C) 1)) := by
  have hm_pos := ravagnaniStep_pos hdims; have hn_eq := ravagnaniStep_mul_firstDim hdims
  have hk_sum := finrank_add_finrank_dualCode C
  have hk_div := Nat.div_add_mod (Module.finrank Fq ↥C) (ravagnaniStep dims)
  have hρ_lt := Nat.mod_lt (Module.finrank Fq ↥C) hm_pos; constructor
  · intro hall; refine ⟨hall 1 le_rfl hC, ?_⟩
    by_cases hdvd : ravagnaniStep dims ∣ Module.finrank Fq ↥C
    · exact Or.inl hdvd
    · exact Or.inr ⟨hdvd, isOneTMRD_dualCode_of_forall_isJTMRD hdims
        (Nat.pos_of_ne_zero fun h0 ↦ hdvd ⟨firstDim dims, by omega⟩) hall⟩
  · rintro ⟨h1, hdvd | ⟨hndvd, hdual⟩⟩
    · exact forall_isJTMRD_of_dvd hdims hC h1 hdvd
    · have hρ_pos : 1 ≤ Module.finrank Fq ↥C % ravagnaniStep dims :=
        Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
      have hkd_pos : 1 ≤ Module.finrank Fq ↥(dualCode C) :=
        Nat.pos_of_ne_zero fun h0 ↦ hndvd ⟨firstDim dims, by omega⟩
      obtain ⟨_, htarget⟩ := dual_singleton_target_of_pos hdims hkd_pos; intro j hj1 hjk
      have hj_eq := mod_add_div_ravagnaniStep (m := ravagnaniStep dims) hj1
      have := Nat.mod_lt (j - 1) hm_pos; rw [← hj_eq]
      refine IsJTMRD.add_mul_ravagnaniStep hdims (j := (j - 1) % ravagnaniStep dims + 1) ?_ _
        (by omega)
      set j₀ := (j - 1) % ravagnaniStep dims + 1; have hj₀k : j₀ ≤ Module.finrank Fq ↥C := by omega
      by_cases hj₀ρ : j₀ ≤ Module.finrank Fq ↥C % ravagnaniStep dims
      · have h1_eq := (isJTMRD_iff_nat hC).mp h1
        rw [sub_div_eq_div_of_le_mod hm_pos le_rfl hρ_pos] at h1_eq; rw [isJTMRD_iff_nat hj₀k]
        exact le_antisymm (nat_sub_mul_singleton_bound hdims C hj₀k)
          (by rw [sub_div_eq_div_of_le_mod hm_pos (by omega) hj₀ρ, ← h1_eq]
              exact ravagnaniWeight_mono C (by omega))
      · have hα_pos : 1 ≤ Module.finrank Fq ↥C / ravagnaniStep dims :=
          Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero, zero_add] at hk_div; omega
        have hdd_eq : ravagnaniWeight (dualCode C) 1 / ravagnaniStep dims =
            Module.finrank Fq ↥C / ravagnaniStep dims + 1 := by
          rw [(isJTMRD_iff_nat hkd_pos).mp hdual, htarget, Nat.mul_div_cancel _ hm_pos]
        have hbar := weiPrimalBarSet_eq_image_Icc hdims C (p := 1) le_rfl (by omega)
        rw [Nat.cast_one, Nat.add_sub_cancel] at hbar
        have hsub_img : Finset.Icc 1 (Module.finrank Fq ↥C / ravagnaniStep dims) ⊆
            (Finset.Icc 1 (Module.finrank Fq ↥C / ravagnaniStep dims)).image (weiBarFn C 1) := by
          intro x hx; rw [← Finset.mem_coe, ← hbar]; rw [Finset.mem_Icc] at hx
          have hwei := weiDualSet_eq_diff_weiPrimalBarSet hdims C (p := 1) le_rfl (by omega)
          by_contra hx_not; have := le_of_mem_weiDualSet C
            (by rw [hwei]; exact ⟨⟨hx.1, by omega⟩, hx_not⟩ : x ∈ weiDualSet C 1); omega
        have hgα_le : weiBarFn C 1 (Module.finrank Fq ↥C / ravagnaniStep dims) ≤
            Module.finrank Fq ↥C / ravagnaniStep dims :=
          (Finset.mem_Icc.mp ((Finset.eq_of_subset_of_card_le hsub_img Finset.card_image_le).symm ▸
            Finset.mem_image_of_mem (weiBarFn C 1) (Finset.mem_Icc.mpr ⟨hα_pos, le_rfl⟩))).2
        rw [weiBarFn, show Module.finrank Fq ↥C + 1 - (Module.finrank Fq ↥C / ravagnaniStep dims) *
            ravagnaniStep dims = Module.finrank Fq ↥C % ravagnaniStep dims + 1 by
          rw [mul_comm]; omega] at hgα_le
        have hw_ρ1 : totalDim dims -
            ravagnaniStep dims * (Module.finrank Fq ↥C / ravagnaniStep dims - 1) ≤
            ravagnaniWeight C (Module.finrank Fq ↥C % ravagnaniStep dims + 1) := by
          rw [show totalDim dims - ravagnaniStep dims *
              (Module.finrank Fq ↥C / ravagnaniStep dims - 1) =
            (firstDim dims + 1 - Module.finrank Fq ↥C / ravagnaniStep dims) * ravagnaniStep dims
            by rw [← hn_eq, ← Nat.mul_sub_left_distrib, mul_comm]; congr 1; omega,
            ← Nat.div_mul_cancel (ravagnaniStep_dvd_ravagnaniWeight hdims C _)]
          exact Nat.mul_le_mul_right _ (by omega)
        have hj₀_div : (Module.finrank Fq ↥C - j₀) / ravagnaniStep dims =
            Module.finrank Fq ↥C / ravagnaniStep dims - 1 := nat_div_eq_of_bounds hm_pos
          (by rw [Nat.mul_sub_left_distrib, mul_one]; omega)
          (by rw [Nat.sub_add_cancel hα_pos]; omega)
        rw [isJTMRD_iff_nat hj₀k]; exact le_antisymm (nat_sub_mul_singleton_bound hdims C hj₀k)
          (by rw [hj₀_div]; exact hw_ρ1.trans (ravagnaniWeight_mono C (by omega)))

/-- Duality of $1$-TMRD codes when $\frac{n}{n_1} \mid k$ (`lem:CCdual1TMRD`). -/
theorem IsJTMRD.dualCode_of_dvd (hdims : IsTensorDims dims) {C : TensorCode Fq dims}
    (hC : IsJTMRD C 1) (hdvd : ravagnaniStep dims ∣ Module.finrank Fq ↥C) :
    IsJTMRD (dualCode C) 1 := by
  rcases Nat.eq_zero_or_pos (Module.finrank Fq ↥C) with hk0 | hk_pos
  · rw [Submodule.finrank_eq_zero.mp hk0, dualCode_bot]; exact isJTMRD_top_one hdims
  rcases Nat.eq_zero_or_pos (Module.finrank Fq ↥(dualCode C)) with hkd0 | hkd_pos
  · rw [show C = ⊤ by rw [← dualCode_dualCode C, Submodule.finrank_eq_zero.mp hkd0, dualCode_bot],
      dualCode_top]; exact isJTMRD_bot_one hdims
  exact isOneTMRD_dualCode_of_forall_isJTMRD hdims hkd_pos
    (forall_isJTMRD_of_dvd hdims hk_pos hC hdvd)

private theorem int_ediv_mul_sub_one {m : ℤ} (hm : 2 ≤ m) (a : ℤ) :
    Int.ediv (m * a - 1) m = a - 1 := by
  have := (Int.le_ediv_iff_mul_le (by omega)).mpr (show (a - 1) * m ≤ m * a - 1 by linarith)
  have := (Int.ediv_lt_iff_lt_mul (by omega)).mpr (show m * a - 1 < a * m by linarith)
  change (m * a - 1) / m = a - 1; omega

/-- Primal-dual first Ravagnani weight sum dichotomy when $\frac{n}{n_1} \mid k$
(`prop:boundt1+t1perp`(1)). -/
theorem ravagnaniWeight_one_add_dual_of_dvd (hdims : IsTensorDims dims) {C : TensorCode Fq dims}
    (hdvd : ravagnaniStep dims ∣ Module.finrank Fq ↥C) :
    ravagnaniWeight C 1 + ravagnaniWeight (dualCode C) 1 ≤ totalDim dims ∨
      (ravagnaniWeight C 1 + ravagnaniWeight (dualCode C) 1 =
        totalDim dims + 2 * ravagnaniStep dims ∧ IsJTMRD C 1) := by
  have hm_pos := ravagnaniStep_pos hdims; have hn_eq := ravagnaniStep_mul_firstDim hdims
  have hm2 : (2 : ℤ) ≤ (ravagnaniStep dims : ℤ) := by exact_mod_cast two_le_ravagnaniStep hdims
  have hnZ : (ravagnaniStep dims : ℤ) * (firstDim dims : ℤ) = (totalDim dims : ℤ) := by
    exact_mod_cast hn_eq
  obtain ⟨α, hα_eq⟩ := hdvd; have hα_le : α ≤ firstDim dims :=
    Nat.le_of_mul_le_mul_left ((hα_eq ▸ finrank_le_totalDim C).trans_eq hn_eq.symm) hm_pos
  have hkd_eq : Module.finrank Fq ↥(dualCode C) = ravagnaniStep dims * (firstDim dims - α) := by
    rw [finrank_dualCode, ← hn_eq, hα_eq, ← Nat.mul_sub_left_distrib]
  have hediv₁ : Int.ediv ((Module.finrank Fq ↥C : ℤ) - 1) (ravagnaniStep dims : ℤ) = (α : ℤ) - 1
    := by rw [hα_eq, Nat.cast_mul, int_ediv_mul_sub_one hm2]
  have hediv₂ : Int.ediv ((Module.finrank Fq ↥(dualCode C) : ℤ) - 1) (ravagnaniStep dims : ℤ) =
      (firstDim dims : ℤ) - (α : ℤ) - 1 := by
    rw [hkd_eq, Nat.cast_mul, int_ediv_mul_sub_one hm2,
      show ((firstDim dims - α : ℕ) : ℤ) = (firstDim dims : ℤ) - (α : ℤ) by omega]
  by_cases hC : IsJTMRD C 1
  · right; have h1 := isJTMRD_iff.mp hC
    have h2 := isJTMRD_iff.mp (hC.dualCode_of_dvd hdims ⟨α, hα_eq⟩)
    rw [Nat.cast_one, hediv₁] at h1; rw [Nat.cast_one, hediv₂] at h2
    exact ⟨by exact_mod_cast (by rw [h1, h2, ← hnZ]; ring : (ravagnaniWeight C 1 : ℤ) +
      (ravagnaniWeight (dualCode C) 1 : ℤ) = (totalDim dims : ℤ) + 2 * (ravagnaniStep dims : ℤ)),
      hC⟩
  · left; have hdual_not : ¬IsJTMRD (dualCode C) 1 := fun hd ↦ hC
      (dualCode_dualCode C ▸ hd.dualCode_of_dvd hdims ⟨firstDim dims - α, hkd_eq⟩)
    have hlt_bound : ∀ (D : TensorCode Fq dims) (e : ℤ), ¬IsJTMRD D 1 →
        Int.ediv ((Module.finrank Fq ↥D : ℤ) - 1) (ravagnaniStep dims : ℤ) = e →
        ∀ q : ℕ, ravagnaniWeight D 1 = ravagnaniStep dims * q →
        (q : ℤ) < (firstDim dims : ℤ) - e := fun D e hnot he q hq ↦ by
      have hb := ravagnaniWeight_one_singleton_bound hdims D
      have hne : (ravagnaniWeight D 1 : ℤ) ≠ (totalDim dims : ℤ) - (ravagnaniStep dims : ℤ) * e
        := by rw [← he]; simpa only [isJTMRD_iff, Nat.cast_one] using hnot
      rw [he] at hb; exact lt_of_mul_lt_mul_left (show (ravagnaniStep dims : ℤ) * (q : ℤ) <
          (ravagnaniStep dims : ℤ) * ((firstDim dims : ℤ) - e) by
        have := lt_of_le_of_ne hb hne; rw [hq, Nat.cast_mul, ← hnZ] at this; linarith) (by omega)
    obtain ⟨q₁, hq₁⟩ := ravagnaniStep_dvd_ravagnaniWeight hdims C 1
    obtain ⟨q₂, hq₂⟩ := ravagnaniStep_dvd_ravagnaniWeight hdims (dualCode C) 1
    have := hlt_bound C ((α : ℤ) - 1) hC hediv₁ q₁ hq₁
    have := hlt_bound (dualCode C) ((firstDim dims : ℤ) - (α : ℤ) - 1) hdual_not hediv₂ q₂ hq₂
    rw [hq₁, hq₂, ← hn_eq]; simpa [mul_add] using Nat.mul_le_mul_left (ravagnaniStep dims)
      (show q₁ + q₂ ≤ firstDim dims by omega)

/-- Primal-dual first Ravagnani weight sum bound when $\frac{n}{n_1} \nmid k$
(`prop:boundt1+t1perp`(2)). -/
theorem ravagnaniWeight_one_add_dual_of_not_dvd (hdims : IsTensorDims dims)
    {C : TensorCode Fq dims} (hndvd : ¬ravagnaniStep dims ∣ Module.finrank Fq ↥C) :
    ravagnaniWeight C 1 + ravagnaniWeight (dualCode C) 1 ≤ totalDim dims + ravagnaniStep dims ∧
      (ravagnaniWeight C 1 + ravagnaniWeight (dualCode C) 1 =
          totalDim dims + ravagnaniStep dims ↔ IsJTMRD C 1 ∧ IsJTMRD (dualCode C) 1) := by
  have hm_pos := ravagnaniStep_pos hdims; have hn_eq := ravagnaniStep_mul_firstDim hdims
  have hk_sum := finrank_add_finrank_dualCode C
  have hk_div := Nat.div_add_mod (Module.finrank Fq ↥C) (ravagnaniStep dims)
  have hρ_pos : 1 ≤ Module.finrank Fq ↥C % ravagnaniStep dims :=
    Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
  have hρ_lt := Nat.mod_lt (Module.finrank Fq ↥C) hm_pos
  have hk_pos : 1 ≤ Module.finrank Fq ↥C := by omega
  have hkd_pos : 1 ≤ Module.finrank Fq ↥(dualCode C) :=
    Nat.pos_of_ne_zero fun h0 ↦ hndvd ⟨firstDim dims, by omega⟩
  obtain ⟨_, htarget⟩ := dual_singleton_target_of_pos hdims hkd_pos
  have hk_div1 := sub_div_eq_div_of_le_mod hm_pos le_rfl hρ_pos
  have hub₁ := nat_sub_mul_singleton_bound hdims C hk_pos
  have hub₂ := nat_sub_mul_singleton_bound hdims (dualCode C) hkd_pos
  rw [hk_div1] at hub₁; rw [htarget] at hub₂
  rw [isJTMRD_iff_nat hk_pos, isJTMRD_iff_nat hkd_pos, hk_div1, htarget]
  have : (totalDim dims - ravagnaniStep dims * (Module.finrank Fq ↥C / ravagnaniStep dims)) +
      (Module.finrank Fq ↥C / ravagnaniStep dims + 1) * ravagnaniStep dims =
      totalDim dims + ravagnaniStep dims := by
    rw [← hn_eq, ← Nat.mul_sub_left_distrib, mul_comm (_ + 1), ← mul_add,
      show firstDim dims - Module.finrank Fq ↥C / ravagnaniStep dims +
        (Module.finrank Fq ↥C / ravagnaniStep dims + 1) = firstDim dims + 1 by omega,
      mul_add, mul_one]
  omega

/-! ### $j$-TBMD vs. $j$-TMRD Theory (`lem:oldpaper1`, `lem:oldpaper2`, `lem:tkR`,
`thm:jTBMDjTMRD`) -/

private theorem eq_on_finset_of_strictMonoOn_image_eq {s : Finset ℕ} {f g : ℕ → ℕ}
    (hf : StrictMonoOn f ↑s) (hg : StrictMonoOn g ↑s) (himg : s.image f = s.image g) :
    ∀ x ∈ s, f x = g x := by
  let e_s := s.orderEmbOfFin rfl; have hcard := Finset.card_image_of_injOn hg.injOn
  have hmem := fun i ↦ Finset.mem_coe.mpr (s.orderEmbOfFin_mem rfl i)
  have heq := (Finset.orderEmbOfFin_unique hcard
    (fun i ↦ himg ▸ Finset.mem_image_of_mem f (s.orderEmbOfFin_mem rfl i))
    (fun _ _ h ↦ hf (hmem _) (hmem _) (e_s.strictMono h))).trans
    (Finset.orderEmbOfFin_unique hcard
      (fun i ↦ Finset.mem_image_of_mem g (s.orderEmbOfFin_mem rfl i))
      (fun _ _ h ↦ hg (hmem _) (hmem _) (e_s.strictMono h))).symm
  intro x hx; rcases (Finset.range_orderEmbOfFin s rfl ▸ hx : x ∈ Set.range e_s) with ⟨i, rfl⟩
  exact congrFun heq i

private theorem ravagnaniWeight_eq_of_weiBarFn (hdims : IsTensorDims dims)
    (C : TensorCode Fq dims) {p γ c : ℕ} (hp1 : 1 ≤ p) (hpm : p ≤ ravagnaniStep dims)
    (hγ1 : 1 ≤ γ) (hγ_ub : γ ≤ (Module.finrank Fq ↥C + p - 1) / ravagnaniStep dims)
    (hval : weiBarFn C p γ = c) (hc : 1 ≤ c) :
    ravagnaniWeight C (Module.finrank Fq ↥C + p - γ * ravagnaniStep dims) =
      totalDim dims - ravagnaniStep dims * (c - 1) := by
  have hm_pos := ravagnaniStep_pos hdims; have hn_eq := firstDim_mul_ravagnaniStep hdims
  have := (Nat.le_div_iff_mul_le hm_pos).mp hγ_ub
  have := hpm.trans (Nat.le_mul_of_pos_left _ hγ1)
  have hbd := ravagnaniWeight_div_step_bounds hdims C
    (a := Module.finrank Fq ↥C + p - γ * ravagnaniStep dims) (by omega) (by omega)
  rw [weiBarFn] at hval
  have hdiv : ravagnaniWeight C (Module.finrank Fq ↥C + p - γ * ravagnaniStep dims) /
      ravagnaniStep dims = firstDim dims - (c - 1) := by have := hbd.1; have := hbd.2.1; omega
  rw [← hbd.2.2, hdiv, Nat.sub_mul, hn_eq, mul_comm (c - 1)]

/-- Ravagnani progression formula for $j$-TBMD codes (`lem:oldpaper1`). -/
theorem ravagnaniWeight_of_isJTBMD_step (hdims : IsTensorDims dims) {C : TensorCode Fq dims}
    {j ρ α : ℕ} (hj2 : 2 ≤ j) (hjk : j + 1 ≤ Module.finrank Fq ↥C) (hρ1 : 1 ≤ ρ)
    (hρm : ρ ≤ ravagnaniStep dims) (hα1 : 1 ≤ α)
    (hα_ub : α ≤ (Module.finrank Fq ↥C + ρ - 1) / ravagnaniStep dims)
    (hj_eq : j + α * ravagnaniStep dims = Module.finrank Fq ↥C + ρ)
    (htbmd : IsJTBMD (ravagnaniAnticodes Fq dims) C j) : ∀ γ, 1 ≤ γ → γ ≤ α →
      ravagnaniWeight C (Module.finrank Fq ↥C + ρ - γ * ravagnaniStep dims) =
        totalDim dims - ravagnaniStep dims * (γ - 1) := by
  have hm_pos := ravagnaniStep_pos hdims; have hn_eq := firstDim_mul_ravagnaniStep hdims
  rw [isJTBMD_ravagnani_iff] at htbmd; set N := (Module.finrank Fq ↥C + ρ - 1) / ravagnaniStep dims
  have hmono := strictMonoOn_weiBarFn hdims C hρ1 hρm
  have hbar := weiPrimalBarSet_eq_image_Icc hdims C hρ1 hρm
  have hwei := weiDualSet_eq_diff_weiPrimalBarSet hdims C (p := (ρ : ℤ))
    (by omega) (by exact_mod_cast hρm)
  have hj_sub : Module.finrank Fq ↥C + ρ - α * ravagnaniStep dims = j := by omega
  have hbd_j := ravagnaniWeight_div_step_bounds hdims C (a := j) (by omega) (by omega)
  obtain ⟨q_d, hq_d⟩ := ravagnaniStep_dvd_ravagnaniWeight hdims (dualCode C) 1
  have hqd_div : ravagnaniWeight (dualCode C) 1 / ravagnaniStep dims = q_d := by
    rw [hq_d, Nat.mul_div_cancel_left _ hm_pos]
  have hsum_gt : firstDim dims < q_d + ravagnaniWeight C j / ravagnaniStep dims :=
    (Nat.mul_lt_mul_right hm_pos).mp
      (by rw [hn_eq, add_mul, mul_comm q_d, ← hq_d, hbd_j.2.2]; exact htbmd)
  have hgα_eq : weiBarFn C ρ α = firstDim dims + 1 - ravagnaniWeight C j / ravagnaniStep dims := by
    rw [weiBarFn, hj_sub]
  have hg_pos : ∀ s ∈ Finset.Icc 1 α, 1 ≤ weiBarFn C ρ s := fun s hs ↦ by
    rcases Finset.mem_Icc.mp hs with ⟨hs1, hsα⟩
    have := (Nat.le_div_iff_mul_le hm_pos).mp (hsα.trans hα_ub)
    have := hρm.trans (Nat.le_mul_of_pos_left _ hs1)
    have := (ravagnaniWeight_div_step_bounds hdims C
      (a := Module.finrank Fq ↥C + ρ - s * ravagnaniStep dims) (by omega) (by omega)).2.1
    rw [weiBarFn]; omega
  have hsub_bar : Finset.Icc 1 (weiBarFn C ρ α - 1) ⊆ (Finset.Icc 1 N).image (weiBarFn C ρ) := by
    intro x hx; rw [← Finset.mem_coe, ← hbar]; rcases Finset.mem_Icc.mp hx with ⟨hx1, hxgα⟩
    have hx_n1 : x ≤ firstDim dims := by have := hbd_j.1; rw [hgα_eq] at hxgα; omega
    by_contra hx_not; have := le_of_mem_weiDualSet C
      (by rw [hwei]; exact ⟨⟨hx1, hx_n1⟩, hx_not⟩ : x ∈ weiDualSet C (ρ : ℤ))
    rw [hqd_div] at this; rw [hgα_eq] at hxgα; have := hbd_j.2.1; omega
  have hgα_le_α : weiBarFn C ρ α ≤ α := by
    by_contra hgt; have hsub_α : Finset.Icc 1 (weiBarFn C ρ α - 1) ⊆
        (Finset.Icc 1 (α - 1)).image (weiBarFn C ρ) := fun x hx ↦ by
      rcases Finset.mem_image.mp (hsub_bar hx) with ⟨s, hsN, rfl⟩
      refine Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hsN).1, ?_⟩)
      by_contra hs_ge
      have hle_g : weiBarFn C ρ α ≤ weiBarFn C ρ s := (eq_or_lt_of_le (show α ≤ s by omega)).elim
        (fun h ↦ h ▸ le_rfl) fun hlt ↦ (hmono (Finset.mem_coe.mpr (Finset.mem_Icc.mpr
          ⟨hα1, hα_ub⟩)) (Finset.mem_coe.mpr hsN) hlt).le
      have := (Finset.mem_Icc.mp hx).2; omega
    have := (Finset.card_le_card hsub_α).trans Finset.card_image_le
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at this; omega
  have himg_eq_α : (Finset.Icc 1 α).image (weiBarFn C ρ) = Finset.Icc 1 α := by
    refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) (by rw [Finset.card_image_of_injOn
      (hmono.injOn.mono (Finset.coe_subset.mpr (Finset.Icc_subset_Icc_right hα_ub)))])
    rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩; refine Finset.mem_Icc.mpr ⟨hg_pos s hs, ?_⟩
    exact (eq_or_lt_of_le (Finset.mem_Icc.mp hs).2).elim (fun h ↦ h ▸ hgα_le_α) fun hlt ↦
      (hmono (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1,
        (Finset.mem_Icc.mp hs).2.trans hα_ub⟩))
        (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hα1, hα_ub⟩)) hlt).le.trans hgα_le_α
  have hg_eq := eq_on_finset_of_strictMonoOn_image_eq (hmono.mono (Finset.coe_subset.mpr
    (Finset.Icc_subset_Icc_right hα_ub))) (fun _ _ _ _ h ↦ h) (by simpa using himg_eq_α)
  intro γ hγ1 hγα; exact ravagnaniWeight_eq_of_weiBarFn hdims C hρ1 hρm hγ1 (hγα.trans hα_ub)
    (hg_eq γ (Finset.mem_Icc.mpr ⟨hγ1, hγα⟩)) hγ1

private theorem weiDualSet_one_singleton_of_le {C : TensorCode Fq dims}
    (hkd1 : 1 ≤ Module.finrank Fq ↥(dualCode C))
    (hkdm : Module.finrank Fq ↥(dualCode C) ≤ ravagnaniStep dims) :
    weiDualSet C 1 = {ravagnaniWeight (dualCode C) 1 / ravagnaniStep dims} := by
  ext x; rw [weiDualSet_def, Set.mem_singleton_iff]; exact ⟨fun ⟨i, _, _, hx⟩ ↦ by
    have : i = 0 := by nlinarith
    subst this; simpa using hx.symm, fun h ↦ ⟨0, by omega, by omega, by simpa using h.symm⟩⟩

private theorem ravagnaniWeight_piecewise_of_small_dual (hdims : IsTensorDims dims)
    {C : TensorCode Fq dims} (hkd1 : 1 ≤ Module.finrank Fq ↥(dualCode C))
    (hkdm : Module.finrank Fq ↥(dualCode C) ≤ ravagnaniStep dims) :
    let N := Module.finrank Fq ↥C / ravagnaniStep dims
    let s₀ := ravagnaniWeight (dualCode C) 1 / ravagnaniStep dims
    N = firstDim dims - 1 ∧ 1 ≤ s₀ ∧ s₀ ≤ firstDim dims ∧
      ravagnaniWeight (dualCode C) 1 = ravagnaniStep dims * s₀ ∧ ∀ γ, 1 ≤ γ → γ ≤ N →
        ravagnaniWeight C (Module.finrank Fq ↥C + 1 - γ * ravagnaniStep dims) =
          if γ < s₀ then totalDim dims - ravagnaniStep dims * (γ - 1)
          else totalDim dims - ravagnaniStep dims * γ := by
  have hm_pos := ravagnaniStep_pos hdims; have hk_sum := finrank_add_finrank_dualCode C
  set N := Module.finrank Fq ↥C / ravagnaniStep dims
  have hN_eq : N = firstDim dims - 1 := nat_div_eq_of_bounds hm_pos
    (by have := (isTensorDims_iff.mp hdims).2.1
        rw [Nat.mul_sub_left_distrib, mul_one, ravagnaniStep_mul_firstDim hdims]; omega)
    (by have := (isTensorDims_iff.mp hdims).2.1
        rw [Nat.sub_add_cancel (by omega), ravagnaniStep_mul_firstDim hdims]; omega)
  have hwei := weiDualSet_eq_diff_weiPrimalBarSet hdims C (p := 1) le_rfl (by omega)
  set s₀ := ravagnaniWeight (dualCode C) 1 / ravagnaniStep dims
  have hbd_d := ravagnaniWeight_div_step_bounds hdims (dualCode C) (a := 1) le_rfl hkd1
  have hbar := weiPrimalBarSet_eq_image_Icc hdims C (p := 1) le_rfl (by omega)
  rw [Nat.cast_one, Nat.add_sub_cancel] at hbar
  have hmono := strictMonoOn_weiBarFn hdims C (p := 1) le_rfl (by omega)
  rw [Nat.add_sub_cancel] at hmono
  have himg_eq : (Finset.Icc 1 N).image (weiBarFn C 1) =
      (Finset.Icc 1 (firstDim dims)).erase s₀ := by
    rw [← Finset.coe_inj, hbar.symm, Finset.coe_erase, Finset.coe_Icc]
    have hsub := weiPrimalBarSet_subset_Icc hdims C (1 + (Module.finrank Fq ↥C : ℤ))
    rw [weiDualSet_one_singleton_of_le hkd1 hkdm] at hwei
    ext x; refine ⟨fun hx ↦ ⟨hsub hx, fun hmem ↦ ?_⟩, fun ⟨hxI, hne⟩ ↦ ?_⟩
    · rw [Set.mem_singleton_iff] at hmem; subst hmem
      have hm : s₀ ∈ ({s₀} : Set ℕ) := rfl; rw [hwei] at hm; exact hm.2 hx
    · by_contra hnot; exact hne (by rw [hwei]; exact ⟨hxI, hnot⟩)
  let φ (γ : ℕ) : ℕ := if γ < s₀ then γ else γ + 1
  have hφ_img : (Finset.Icc 1 N).image φ = (Finset.Icc 1 (firstDim dims)).erase s₀ := by
    ext x; simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_erase, φ]; refine ⟨?_, ?_⟩
    · rintro ⟨γ, ⟨_, _⟩, rfl⟩; split_ifs <;> omega
    · rintro ⟨hne, hx1, hxn1⟩; rcases lt_or_gt_of_ne hne with hlt | _
      · exact ⟨x, ⟨hx1, by omega⟩, by simp [hlt]⟩
      · exact ⟨x - 1, ⟨by omega, by omega⟩, by split_ifs <;> omega⟩
  have hg_vals := eq_on_finset_of_strictMonoOn_image_eq hmono
    (fun _ _ _ _ _ ↦ by dsimp only [φ]; split_ifs <;> omega) (himg_eq.trans hφ_img.symm)
  refine ⟨hN_eq, hbd_d.1, hbd_d.2.1, by rw [mul_comm]; exact hbd_d.2.2.symm, fun γ hγ1 hγN ↦ ?_⟩
  have hgγ := hg_vals γ (Finset.mem_Icc.mpr ⟨hγ1, hγN⟩); dsimp only [φ] at hgγ; split_ifs at hgγ ⊢
  · exact ravagnaniWeight_eq_of_weiBarFn hdims C le_rfl (by omega) hγ1 hγN hgγ hγ1
  · simpa only [Nat.add_sub_cancel] using
      ravagnaniWeight_eq_of_weiBarFn hdims C le_rfl (by omega) hγ1 hγN hgγ (by omega)

/-- General $j$-TBMD Ravagnani weight dichotomy for small dual dimension (`lem:oldpaper2`,
repaired): either $t_1^{\mathrm{R}}(\mathcal{C}^\perp) = \frac{n}{n_1}$ with $j > k + 1 -
\frac{n}{n_1}$, or $t_1^{\mathrm{R}}(\mathcal{C}^\perp) = \frac{n}{n_1}(\alpha + 1)$ with
$j > k + 1 - (\alpha + 1)\frac{n}{n_1}$ and piecewise formula around $\alpha$. -/
theorem ravagnaniWeight_dichotomy_of_isJTBMD_small_dual (hdims : IsTensorDims dims)
    {C : TensorCode Fq dims} {j : ℕ} (hj2 : 2 ≤ j)
    (hkd1 : 1 ≤ Module.finrank Fq ↥(dualCode C))
    (hkdm : Module.finrank Fq ↥(dualCode C) ≤ ravagnaniStep dims)
    (htbmd : IsJTBMD (ravagnaniAnticodes Fq dims) C j) :
    (Module.finrank Fq ↥C + 1 < j + ravagnaniStep dims ∧
        ravagnaniWeight (dualCode C) 1 = ravagnaniStep dims ∧
        ∀ γ, 1 ≤ γ → γ ≤ Module.finrank Fq ↥C / ravagnaniStep dims →
          ravagnaniWeight C (Module.finrank Fq ↥C + 1 - γ * ravagnaniStep dims) =
            totalDim dims - ravagnaniStep dims * γ) ∨
      ∃ α, 1 ≤ α ∧ α ≤ Module.finrank Fq ↥C / ravagnaniStep dims ∧
        Module.finrank Fq ↥C + 1 < j + (α + 1) * ravagnaniStep dims ∧
        ravagnaniWeight (dualCode C) 1 = ravagnaniStep dims * (α + 1) ∧
        (∀ γ, 1 ≤ γ → γ ≤ α → ravagnaniWeight C (Module.finrank Fq ↥C + 1 - γ * ravagnaniStep dims)
          = totalDim dims - ravagnaniStep dims * (γ - 1)) ∧
        (∀ γ, α + 1 ≤ γ → γ ≤ Module.finrank Fq ↥C / ravagnaniStep dims →
          ravagnaniWeight C (Module.finrank Fq ↥C + 1 - γ * ravagnaniStep dims) =
            totalDim dims - ravagnaniStep dims * γ) := by
  have hm_pos := ravagnaniStep_pos hdims; have hn_eq := firstDim_mul_ravagnaniStep hdims
  rw [isJTBMD_ravagnani_iff] at htbmd; obtain ⟨hN_eq, hs₀_pos, hs₀_le, hwd_eq, hw_formula⟩ :=
    ravagnaniWeight_piecewise_of_small_dual hdims hkd1 hkdm
  set N := Module.finrank Fq ↥C / ravagnaniStep dims
  set s₀ := ravagnaniWeight (dualCode C) 1 / ravagnaniStep dims
  rcases eq_or_lt_of_le hs₀_pos with hs₀1 | hs₀2
  · left; have hs₀_eq : s₀ = 1 := hs₀1.symm
    refine ⟨?_, by rw [hwd_eq, hs₀_eq, mul_one], fun γ hγ1 hγN ↦ ?_⟩
    · by_contra hle; have h1N : 1 ≤ N :=
        Nat.pos_of_ne_zero fun hN0 ↦ by have := (Nat.div_eq_zero_iff_lt hm_pos).mp hN0; omega
      have hw1 := hw_formula 1 le_rfl h1N
      simp only [hs₀_eq, lt_self_iff_false, ↓reduceIte, mul_one] at hw1
      have := ravagnaniWeight_mono C
        (show j ≤ Module.finrank Fq ↥C + 1 - 1 * ravagnaniStep dims by omega)
      rw [hw1] at this; rw [hwd_eq, hs₀_eq, mul_one] at htbmd
      have := (isTensorDims_iff.mp hdims).2.1
      have : ravagnaniStep dims ≤ totalDim dims := by
        rw [← hn_eq]; exact Nat.le_mul_of_pos_left _ (by omega)
      omega
    · simpa [hs₀_eq, show ¬(γ < 1) by omega] using hw_formula γ hγ1 hγN
  · right; set α := s₀ - 1; have hs₀_eq : s₀ = α + 1 := by omega
    refine ⟨α, by omega, by omega, ?_, by rw [hwd_eq, hs₀_eq], fun γ hγ1 hγα ↦ ?_,
        fun γ hγα1 hγN ↦ ?_⟩
    · by_contra hle; by_cases hα1_le_N : α + 1 ≤ N
      · have hw_next := hw_formula (α + 1) (by omega) hα1_le_N
        simp only [hs₀_eq, lt_self_iff_false, ↓reduceIte] at hw_next
        have := ravagnaniWeight_mono C
          (show j ≤ Module.finrank Fq ↥C + 1 - (α + 1) * ravagnaniStep dims by omega)
        rw [hw_next] at this; rw [hwd_eq, hs₀_eq] at htbmd
        have : ravagnaniStep dims * (α + 1) ≤ totalDim dims := by
          rw [← hn_eq, mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
        omega
      · have hdm := Nat.div_add_mod (Module.finrank Fq ↥C) (ravagnaniStep dims)
        have hrm := Nat.mod_lt (Module.finrank Fq ↥C) hm_pos
        have : (α + 1) * ravagnaniStep dims = ravagnaniStep dims * N + ravagnaniStep dims := by
          rw [show α = N by omega, add_one_mul, mul_comm]
        change ravagnaniStep dims * N + Module.finrank Fq ↥C % ravagnaniStep dims = _ at hdm; omega
    · simpa [hs₀_eq, show γ < α + 1 by omega] using hw_formula γ hγ1 (by omega)
    · simpa [hs₀_eq, show ¬(γ < α + 1) by omega] using hw_formula γ (by omega) hγN

/-- Minimal $j$-TBMD specialization of `lem:oldpaper2`: under `IsMinimallyJTBMD`, the additional
upper bound $j \le k + 1 - \alpha \frac{n}{n_1}$ in branch (2) holds unconditionally. -/
theorem ravagnaniWeight_dichotomy_of_isMinimallyJTBMD_small_dual (hdims : IsTensorDims dims)
    {C : TensorCode Fq dims} {j : ℕ} (hj2 : 2 ≤ j)
    (hkd1 : 1 ≤ Module.finrank Fq ↥(dualCode C))
    (hkdm : Module.finrank Fq ↥(dualCode C) ≤ ravagnaniStep dims)
    (hmin : IsMinimallyJTBMD (ravagnaniAnticodes Fq dims) C j) :
    (Module.finrank Fq ↥C + 1 < j + ravagnaniStep dims ∧
        ravagnaniWeight (dualCode C) 1 = ravagnaniStep dims ∧
        ∀ γ, 1 ≤ γ → γ ≤ Module.finrank Fq ↥C / ravagnaniStep dims →
          ravagnaniWeight C (Module.finrank Fq ↥C + 1 - γ * ravagnaniStep dims) =
            totalDim dims - ravagnaniStep dims * γ) ∨
      ∃ α, 1 ≤ α ∧ α ≤ Module.finrank Fq ↥C / ravagnaniStep dims ∧
        Module.finrank Fq ↥C + 1 < j + (α + 1) * ravagnaniStep dims ∧
        j + α * ravagnaniStep dims ≤ Module.finrank Fq ↥C + 1 ∧
        ravagnaniWeight (dualCode C) 1 = ravagnaniStep dims * (α + 1) ∧
        (∀ γ, 1 ≤ γ → γ ≤ α → ravagnaniWeight C (Module.finrank Fq ↥C + 1 - γ * ravagnaniStep dims)
          = totalDim dims - ravagnaniStep dims * (γ - 1)) ∧
        (∀ γ, α + 1 ≤ γ → γ ≤ Module.finrank Fq ↥C / ravagnaniStep dims →
          ravagnaniWeight C (Module.finrank Fq ↥C + 1 - γ * ravagnaniStep dims) =
            totalDim dims - ravagnaniStep dims * γ) := by
  have hm_pos := ravagnaniStep_pos hdims; have hn_eq := firstDim_mul_ravagnaniStep hdims
  rcases isMinimallyJTBMD_iff.mp hmin with ⟨_, _, htbmd, hnot_lt⟩
  rcases ravagnaniWeight_dichotomy_of_isJTBMD_small_dual hdims hj2 hkd1 hkdm htbmd with
    h1 | ⟨α, hα1, hαN, hlt, hwd, hw1, hw2⟩
  · exact Or.inl h1
  · refine Or.inr ⟨α, hα1, hαN, hlt, ?_, hwd, hw1, hw2⟩
    by_contra hgt; set p := Module.finrank Fq ↥C + 1 - α * ravagnaniStep dims
    have hα_mul := (Nat.le_div_iff_mul_le hm_pos).mp hαN; have hwp := hw1 α hα1 le_rfl
    have hα_lt : α < firstDim dims := by
      by_contra hge; have hm := Nat.mul_le_mul_right (ravagnaniStep dims) (Nat.le_of_not_lt hge)
      have := finrank_add_finrank_dualCode C; rw [hn_eq] at hm; omega
    have : totalDim dims < ravagnaniWeight (dualCode C) 1 + ravagnaniWeight C p := by
      have h1 : ravagnaniStep dims * (α - 1) ≤ totalDim dims := by
        rw [← hn_eq, mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
      have h2 : ravagnaniStep dims * α = ravagnaniStep dims * (α - 1) + ravagnaniStep dims := by
        rw [← mul_add_one, Nat.sub_add_cancel hα1]
      rw [hwd, hwp, mul_add_one, h2]; omega
    exact hnot_lt p (by omega) (by omega) (isJTBMD_ravagnani_iff.mpr this)

/-- Top-index Ravagnani weight of a $k$-TBMD code (`lem:tkR`). -/
theorem ravagnaniWeight_finrank_of_isJTBMD (hdims : IsTensorDims dims) {C : TensorCode Fq dims}
    (htbmd : IsJTBMD (ravagnaniAnticodes Fq dims) C (Module.finrank Fq ↥C)) :
    ravagnaniWeight C (Module.finrank Fq ↥C) = totalDim dims := by
  have hm_pos := ravagnaniStep_pos hdims; rw [isJTBMD_ravagnani_iff] at htbmd
  apply le_antisymm (ravagnaniWeight_le_totalDim_of_le_finrank hdims C le_rfl)
  by_contra hlt; push Not at hlt
  rcases exists_mem_ravagnaniAnticodes_eq_ravagnaniWeight (C := C) (j := Module.finrank Fq ↥C)
    ⟨⊤, top_mem_ravagnaniAnticodes hdims, by rw [inf_top_eq]⟩ with ⟨A, hAm, hkA, hAd⟩
  have hC_le_A : C ≤ A := (Submodule.eq_of_le_of_finrank_le (inf_le_left : C ⊓ A ≤ C) hkA) ▸
    inf_le_right
  have hdualA_le : dualCode A ≤ dualCode C := fun _ hx ↦
    mem_dualCode_iff.mpr fun y hy ↦ mem_dualCode_iff.mp hx y (hC_le_A hy)
  have hdual_mem : dualCode A ∈ ravagnaniAnticodes Fq dims := by
    rw [← dualAnticodeFamily_ravagnani_eq, mem_dualAnticodeFamily_iff]; exact ⟨A, hAm, rfl⟩
  rcases mem_ravagnaniAnticodes_iff.mp hdual_mem with ⟨i, hi, U, hUeq⟩
  have hU_dim_mul : Module.finrank Fq ↥U * ravagnaniStep dims =
      totalDim dims - ravagnaniWeight C (Module.finrank Fq ↥C) := by
    rw [← finrank_slotAnticode_of_eq_firstDim hdims hi U, hUeq, finrank_dualCode, hAd]
  have hU_pos : 1 ≤ Module.finrank Fq ↥U :=
    Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hU_dim_mul; omega
  let bU := Module.finBasis Fq ↥U; let u₀ : (Fin (dims i) → Fq) := (bU ⟨0, hU_pos⟩).1
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ bU.ne_zero ⟨0, hU_pos⟩ (Subtype.ext h)
  let U₁ := Submodule.span Fq {u₀}; have hB_le_dualC : slotAnticode i U₁ ≤ dualCode C :=
    ((slotAnticode_le_slotAnticode_same_iff (dims_pos_of_isTensorDims hdims)).mpr
      (by rw [Submodule.span_singleton_le_iff_mem]; exact (bU ⟨0, hU_pos⟩).2)).trans
      (hUeq.le.trans hdualA_le)
  have hB_dim : Module.finrank Fq ↥(slotAnticode i U₁) = ravagnaniStep dims := by
    rw [finrank_slotAnticode_of_eq_firstDim hdims hi U₁, finrank_span_singleton hu₀_ne, one_mul]
  have hwd_le : ravagnaniWeight (dualCode C) 1 ≤ ravagnaniStep dims :=
    (ravagnaniWeight_le_of_mem (mem_ravagnaniAnticodes_iff.mpr ⟨i, hi, U₁, rfl⟩)
      (by rw [inf_eq_right.mpr hB_le_dualC, hB_dim]; exact hm_pos)).trans_eq hB_dim
  obtain ⟨q_k, hqk⟩ := ravagnaniStep_dvd_ravagnaniWeight hdims C (Module.finrank Fq ↥C)
  have hn_eq := ravagnaniStep_mul_firstDim hdims
  have hwk_le : ravagnaniWeight C (Module.finrank Fq ↥C) + ravagnaniStep dims ≤ totalDim dims := by
    rw [hqk, ← hn_eq, ← mul_add_one]
    exact Nat.mul_le_mul_left _ ((Nat.mul_lt_mul_left hm_pos).mp (hqk ▸ hlt.trans_eq hn_eq.symm))
  omega

/-- Every $j$-TBMD tensor code is $j$-TMRD with respect to $\mathcal{A}^{\mathrm{R}}$
(`thm:jTBMDjTMRD`). -/
theorem IsJTBMD.isJTMRD (hdims : IsTensorDims dims) {C : TensorCode Fq dims} {j : ℕ}
    (hj1 : 1 ≤ j) (hjk : j ≤ Module.finrank Fq ↥C ∨ (C = ⊥ ∧ j = 1))
    (htbmd : IsJTBMD (ravagnaniAnticodes Fq dims) C j) : IsJTMRD C j := by
  rcases hjk with hjk | ⟨rfl, rfl⟩
  · rcases eq_or_lt_of_le hj1 with rfl | hj2
    · rw [isJTBMD_ravagnani_iff] at htbmd
      by_cases hdvd : ravagnaniStep dims ∣ Module.finrank Fq ↥C
      · rcases ravagnaniWeight_one_add_dual_of_dvd hdims hdvd with _ | ⟨_, h1⟩ <;> [omega; exact h1]
      · obtain ⟨hub, hiff⟩ := ravagnaniWeight_one_add_dual_of_not_dvd hdims hdvd
        obtain ⟨q₁, hq₁⟩ := ravagnaniStep_dvd_ravagnaniWeight hdims C 1
        obtain ⟨q₂, hq₂⟩ := ravagnaniStep_dvd_ravagnaniWeight hdims (dualCode C) 1
        have hm_pos := ravagnaniStep_pos hdims; have hn_eq := ravagnaniStep_mul_firstDim hdims
        have := (Nat.mul_lt_mul_left hm_pos).mp (by rw [hn_eq, mul_add, ← hq₂, ← hq₁]; exact htbmd :
          ravagnaniStep dims * firstDim dims < ravagnaniStep dims * (q₂ + q₁))
        have := (Nat.mul_le_mul_left_iff hm_pos).mp
          (by rw [mul_add, mul_add, mul_one, ← hq₁, ← hq₂, hn_eq]; exact hub :
            ravagnaniStep dims * (q₁ + q₂) ≤ ravagnaniStep dims * (firstDim dims + 1))
        exact (hiff.mp (by rw [hq₁, hq₂, ← hn_eq, ← mul_add,
          show q₁ + q₂ = firstDim dims + 1 by omega, mul_add, mul_one])).1
    · rcases eq_or_lt_of_le hjk with rfl | hjk_lt
      · rw [isJTMRD_iff_nat le_rfl, Nat.sub_self, Nat.zero_div, mul_zero, Nat.sub_zero]
        exact ravagnaniWeight_finrank_of_isJTBMD hdims htbmd
      · have hm_pos := ravagnaniStep_pos hdims
        set q := (Module.finrank Fq ↥C - j) / ravagnaniStep dims
        set r_mod := (Module.finrank Fq ↥C - j) % ravagnaniStep dims
        have hdiv_mod : ravagnaniStep dims * q + r_mod = Module.finrank Fq ↥C - j :=
          Nat.div_add_mod _ _
        have := Nat.mod_lt (Module.finrank Fq ↥C - j) hm_pos
        have : (q + 1) * ravagnaniStep dims = ravagnaniStep dims * q + ravagnaniStep dims := by
          rw [add_one_mul, mul_comm q]
        have hw := ravagnaniWeight_of_isJTBMD_step hdims (j := j)
          (ρ := ravagnaniStep dims - r_mod) (α := q + 1) hj2 hjk_lt (by omega) (by omega)
          (Nat.succ_pos q) ((Nat.le_div_iff_mul_le hm_pos).mpr (by omega)) (by omega)
          htbmd (q + 1) (Nat.succ_pos q) le_rfl
        rw [show Module.finrank Fq ↥C + (ravagnaniStep dims - r_mod) -
            (q + 1) * ravagnaniStep dims = j by omega, Nat.succ_sub_one q] at hw
        exact (isJTMRD_iff_nat hjk).mpr hw
  · exact isJTMRD_bot_one hdims

/-- A minimally $j$-TBMD code ($2 \le j \le k$) is not $(j - 1)$-TMRD (`L856–858`). -/
theorem not_isJTMRD_pred_of_isMinimallyJTBMD (hdims : IsTensorDims dims) {C : TensorCode Fq dims}
    {j : ℕ} (hj2 : 2 ≤ j) (hmin : IsMinimallyJTBMD (ravagnaniAnticodes Fq dims) C j) :
    ¬IsJTMRD C (j - 1) := by
  have hm_pos := ravagnaniStep_pos hdims; have hn_eq := firstDim_mul_ravagnaniStep hdims
  rcases isMinimallyJTBMD_iff.mp hmin with ⟨_, hjk, htbmd, hnot_lt⟩
  have hj_tmrd := (isJTMRD_iff_nat hjk).mp (htbmd.isJTMRD hdims (by omega) (Or.inl hjk))
  have hnot_pred := hnot_lt (j - 1) (by omega) (by omega)
  rw [isJTBMD_ravagnani_iff] at htbmd hnot_pred
  have : ravagnaniWeight C (j - 1) < ravagnaniWeight C j := by omega
  intro hpred_tmrd; rw [isJTMRD_iff_nat (by omega)] at hpred_tmrd
  set q := (Module.finrank Fq ↥C - j) / ravagnaniStep dims
  set q' := (Module.finrank Fq ↥C - (j - 1)) / ravagnaniStep dims
  rcases eq_or_lt_of_le (Nat.div_le_div_right (by omega) : q ≤ q') with heq_q | _
  · change q = q' at heq_q; rw [heq_q] at hj_tmrd; omega
  · have hdm1 := Nat.div_add_mod (Module.finrank Fq ↥C - j) (ravagnaniStep dims)
    have := Nat.mod_lt (Module.finrank Fq ↥C - j) hm_pos
    have hdm2 := Nat.div_add_mod (Module.finrank Fq ↥C - (j - 1)) (ravagnaniStep dims)
    have := Nat.mod_lt (Module.finrank Fq ↥C - (j - 1)) hm_pos
    change ravagnaniStep dims * q + _ = _ at hdm1; change ravagnaniStep dims * q' + _ = _ at hdm2
    have := two_le_ravagnaniStep hdims
    have hq'_eq : q' = q + 1 := Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul
      hm_pos).mpr (by change Module.finrank Fq ↥C - (j - 1) < (q + 1 + 1) * ravagnaniStep dims
                      rw [add_one_mul, add_one_mul, mul_comm q]; omega))) (by omega)
    have hdm2' : (q + 1) * ravagnaniStep dims + (Module.finrank Fq ↥C - (j - 1)) %
        ravagnaniStep dims = Module.finrank Fq ↥C - (j - 1) := by
      rw [← hq'_eq, mul_comm]; exact hdm2
    have : (q + 1) * ravagnaniStep dims = q * ravagnaniStep dims + ravagnaniStep dims := by
      rw [add_one_mul]
    rw [mul_comm (ravagnaniStep dims) q] at hdm1
    have hmod2 : (Module.finrank Fq ↥C - (j - 1)) % ravagnaniStep dims = 0 := by omega
    have hdvd_step : Module.finrank Fq ↥C - (j - 1) = q' * ravagnaniStep dims := by
      rw [hmod2, add_zero, ← hq'_eq] at hdm2'; exact hdm2'.symm
    obtain ⟨q_d, hqd⟩ := ravagnaniStep_dvd_ravagnaniWeight hdims (dualCode C) 1
    have hq_lt_n1 : q < firstDim dims := by
      by_contra hge; have h1 := Nat.mul_le_mul_right (ravagnaniStep dims) (Nat.le_of_not_lt hge)
      have h2 := Nat.div_mul_le_self (Module.finrank Fq ↥C - j) (ravagnaniStep dims)
      have := finrank_le_totalDim C; rw [hn_eq] at h1
      change q * ravagnaniStep dims ≤ _ at h2; omega
    have hw_j_eq : ravagnaniWeight C j = (firstDim dims - q) * ravagnaniStep dims := by
      rw [hj_tmrd, ← hn_eq, mul_comm (ravagnaniStep dims) q, ← Nat.sub_mul]
    have hw_pred_eq : ravagnaniWeight C (j - 1) = (firstDim dims - q') * ravagnaniStep dims := by
      rw [hpred_tmrd, ← hn_eq, mul_comm (ravagnaniStep dims) q', ← Nat.sub_mul]
    have hqd_eq : q_d = q' := by
      have := (Nat.mul_lt_mul_right hm_pos).mp (show firstDim dims * ravagnaniStep dims <
          (q_d + (firstDim dims - q)) * ravagnaniStep dims by
        rw [hn_eq, add_mul, mul_comm q_d, ← hqd, ← hw_j_eq]; exact htbmd)
      have := (Nat.mul_le_mul_right_iff hm_pos).mp (show (q_d + (firstDim dims - q')) *
          ravagnaniStep dims ≤ firstDim dims * ravagnaniStep dims by
        rw [hn_eq, add_mul, mul_comm q_d, ← hqd, ← hw_pred_eq]; omega)
      omega
    rcases eq_or_lt_of_le (finrank_le_totalDim C) with hk_top | hk_lt_n
    · have hC_top : C = ⊤ := Submodule.eq_top_of_finrank_eq
        (hk_top.trans (finrank_tensorSpace Fq dims).symm)
      rw [hC_top, dualCode_top, ravagnaniWeight_bot_one, ← hn_eq, mul_comm (firstDim dims),
        ← mul_add_one] at hqd; have := Nat.mul_left_cancel hm_pos hqd; omega
    · have := finrank_add_finrank_dualCode C
      have hmem_dual : q' ∈ weiDualSet C 1 := by
        rw [weiDualSet_def]
        exact ⟨0, by omega, by omega, by simp [hqd, ← hqd_eq, Nat.mul_div_cancel_left _ hm_pos]⟩
      have hmem_bar : q' ∈ weiPrimalBarSet C (1 + (Module.finrank Fq ↥C : ℤ)) := by
        have hbar := weiPrimalBarSet_eq_image_Icc hdims C (p := 1) le_rfl (by omega)
        rw [Nat.cast_one] at hbar; rw [hbar, Finset.mem_coe, Finset.mem_image]
        have hq'm_le : q' * ravagnaniStep dims ≤ Module.finrank Fq ↥C := by
          rw [← hdvd_step]; omega
        refine ⟨q', Finset.mem_Icc.mpr
          ⟨hq'_eq ▸ Nat.succ_pos q, (Nat.le_div_iff_mul_le hm_pos).mpr hq'm_le⟩, ?_⟩
        rw [weiBarFn, show Module.finrank Fq ↥C + 1 - q' * ravagnaniStep dims = j by
          rw [← hdvd_step]; omega, hw_j_eq, Nat.mul_div_cancel _ hm_pos]; omega
      exact Set.disjoint_left.mp (disjoint_weiDualSet_weiPrimalBarSet hdims C 1) hmem_dual hmem_bar

end RavagnaniTheory

end Papers.arxiv_2212_06249
