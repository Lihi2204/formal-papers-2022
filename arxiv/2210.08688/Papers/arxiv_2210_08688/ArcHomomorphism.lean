module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
J. L. J. Fuentes-Maguiña and A. H. Tomita, "Comfort's question on powers in Q^(2^c) and a Wallace
semigroup whose cube is countably compact", arXiv:2210.08688 (v2),
https://arxiv.org/abs/2210.08688. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Order.Filter.SelectiveFamily
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Topology.Instances.AddCircle.Real
public import Papers.arxiv_2210_08688.Defs
public import Papers.arxiv_2210_08688.UltrapowerPLim

import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic
import Papers.arxiv_2210_08688.ArcSequences

/-!
# Partial Group Homomorphisms on Countable Coordinate Supports

This module proves Lemma 3.9: given a countable family of pairwise
Rudin–Keisler incomparable selective ultrafilters $(p_n)_{n \in \mathbb{N}}$, countable families
$\mathcal{F}^n \subseteq (\mathbb{Q}^{(\kappa)})^{\mathbb{N}}$ linearly independent together with
all constant coordinate sequences in $\mathrm{Ult}_{p_n}(\mathbb{Q}^{(\kappa)})$, a nonzero
vector $d \in \mathbb{Q}^{(\kappa)}$, and a countable coordinate set $C \subseteq \kappa$
containing $\mathrm{supp}(d)$, all $\mathrm{supp}(f(k))$, and assigned target coordinates
$\xi_{n, f} \in C$, there exists an additive group homomorphism
$\varphi : \mathbb{Q}^{(C)} \to \mathbb{T}$ with $\varphi(d) \neq 0$ such that
$$p_n\text{-}\lim_{k \to \infty} \varphi\!\left(\frac{1}{N} f(k)\right) =
  \varphi\!\left(\frac{1}{N} \chi_{\xi_{n, f}}\right)$$
for every $n \in \mathbb{N}$, $f \in \mathcal{F}^n$, and integer $N > 0$.

## Main declarations

- `Papers.arxiv_2210_08688.lemma_homoenume`: construction of the partial homomorphism
  `φ : suppSubmodule C →+ UnitAddCircle` via nested compact arc intersections along the factorial
  divisibility tower `lemma_stack_sequences`.

## Source correspondence

- `main.tex` (`arXiv:2210.08688v2`), Section 3:
  - Lemma 3.9 -> `Papers.arxiv_2210_08688.lemma_homoenume`

## Formalization Notes

None.
-/

public section

open Filter Topology
open scoped Pointwise

namespace Papers.arxiv_2210_08688

section HomomorphismHelpers

private lemma exists_monotone_finset_exhaustion {α : Type*} {s : Set α} (hs : s.Countable) :
    ∃ F : ℕ → Finset α, Monotone F ∧ (⋃ n : ℕ, (F n : Set α)) = s := by
  classical
  by_cases hne : s.Nonempty
  · obtain ⟨f, hf⟩ := hs.exists_eq_range hne
    refine ⟨fun n ↦ (Finset.range (n + 1)).image f, fun a b hab ↦ ?_, ?_⟩
    · exact Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hab 1))
    · ext x
      simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨n, k, -, rfl⟩
        rw [hf]
        exact ⟨k, rfl⟩
      · intro hx
        rw [hf] at hx
        rcases hx with ⟨k, rfl⟩
        exact ⟨k, k, Nat.lt_succ_self k, rfl⟩
  · have hemp : s = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    subst hemp
    refine ⟨fun _ ↦ ∅, fun _ _ _ ↦ Finset.Subset.rfl, by simp⟩

private lemma exists_stack_exhaustions {κ : Type*}
    (F_seq : ℕ → Set (ℕ → (κ →₀ ℚ))) (hF_cnt : ∀ n : ℕ, (F_seq n).Countable)
    (C : Set κ) (hC_cnt : C.Countable)
    (hF_suppC : ∀ n : ℕ, ∀ f ∈ F_seq n, ∀ k : ℕ, ((f k).support : Set κ) ⊆ C) :
    ∃ (F_exh : ℕ → ℕ → Finset (ℕ → (κ →₀ ℚ))) (C_exh : ℕ → Finset κ),
      (∀ n : ℕ, Monotone (fun k ↦ F_exh k n)) ∧
      (∀ n : ℕ, (⋃ k : ℕ, (F_exh k n : Set (ℕ → (κ →₀ ℚ)))) = F_seq n) ∧
      Monotone C_exh ∧
      (⋃ n : ℕ, (C_exh n : Set κ)) = C ∧
      (∀ (n i k : ℕ), i ≤ n + 1 → k ≤ n + 1 →
        ∀ f ∈ F_exh (n + 1) i, (f k).support ⊆ C_exh n) := by
  classical
  choose F_raw hF_raw_mono hF_raw_union using fun n : ℕ ↦
    exists_monotone_finset_exhaustion (hF_cnt n)
  let F_exh : ℕ → ℕ → Finset (ℕ → (κ →₀ ℚ)) := fun k n ↦ F_raw n k
  have hF_mono : ∀ n : ℕ, Monotone (fun k ↦ F_exh k n) := fun n ↦ hF_raw_mono n
  have hF_union : ∀ n : ℕ, (⋃ k : ℕ, (F_exh k n : Set (ℕ → (κ →₀ ℚ)))) = F_seq n :=
    fun n ↦ hF_raw_union n
  obtain ⟨C_raw, hC_raw_mono, hC_raw_union⟩ := exists_monotone_finset_exhaustion hC_cnt
  let C_exh : ℕ → Finset κ := fun n ↦
    C_raw n ∪ (Finset.range (n + 2)).biUnion fun i ↦
      (F_exh (n + 1) i).biUnion fun f ↦
        (Finset.range (n + 2)).biUnion fun k ↦ (f k).support
  have hC_mono : Monotone C_exh := by
    intro a b hab x hx
    rcases Finset.mem_union.mp hx with hx_raw | hx_f
    · exact Finset.mem_union_left _ (hC_raw_mono hab hx_raw)
    · rcases Finset.mem_biUnion.mp hx_f with ⟨i, hi, hx_fi⟩
      rcases Finset.mem_biUnion.mp hx_fi with ⟨f, hf, hx_fk⟩
      rcases Finset.mem_biUnion.mp hx_fk with ⟨k, hk, hx_supp⟩
      refine Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.range_mono (by omega) hi,
          Finset.mem_biUnion.mpr ⟨f, hF_mono i (by omega) hf,
            Finset.mem_biUnion.mpr ⟨k, Finset.range_mono (by omega) hk, hx_supp⟩⟩⟩)
  have hC_sub : ∀ n : ℕ, (C_exh n : Set κ) ⊆ C := by
    intro n x hx
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hx_raw | hx_f
    · rw [← hC_raw_union]
      exact Set.mem_iUnion.mpr ⟨n, hx_raw⟩
    · rcases Finset.mem_biUnion.mp hx_f with ⟨i, _, hx_fi⟩
      rcases Finset.mem_biUnion.mp hx_fi with ⟨f, hf, hx_fk⟩
      rcases Finset.mem_biUnion.mp hx_fk with ⟨k, _, hx_supp⟩
      have hf_seq : f ∈ F_seq i := by
        rw [← hF_union i]
        exact Set.mem_iUnion.mpr ⟨n + 1, hf⟩
      exact hF_suppC i f hf_seq k hx_supp
  have hC_union : (⋃ n : ℕ, (C_exh n : Set κ)) = C := by
    apply Set.Subset.antisymm
    · exact Set.iUnion_subset hC_sub
    · rw [← hC_raw_union]
      exact Set.iUnion_mono fun n ↦ Finset.coe_subset.mpr Finset.subset_union_left
  have hC_exh_supp : ∀ (n i k : ℕ), i ≤ n + 1 → k ≤ n + 1 →
      ∀ f ∈ F_exh (n + 1) i, (f k).support ⊆ C_exh n := by
    intro n i k hi hk f hf x hx
    exact Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega),
        Finset.mem_biUnion.mpr ⟨f, hf,
          Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega), hx⟩⟩⟩)
  exact ⟨F_exh, C_exh, hF_mono, hF_union, hC_mono, hC_union, hC_exh_supp⟩

private lemma nsmul_set_mono_circle (S : ℕ) {U V : Set UnitAddCircle} (h : U ⊆ V) :
    S • U ⊆ S • V := by
  induction S with
  | zero => exact Set.Subset.rfl
  | succ m ih =>
    rw [succ_nsmul, succ_nsmul]
    exact Set.add_subset_add ih h

private lemma dist_nsmul_unitAddCircle_le (c : ℕ) (x y : UnitAddCircle) :
    dist (c • x) (c • y) ≤ (c : ℝ) * dist x y := by
  induction c with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    calc dist (k • x + x) (k • y + y)
        ≤ dist (k • x + x) (k • y + x) + dist (k • y + x) (k • y + y) :=
          dist_triangle _ _ _
      _ = dist (k • x) (k • y) + dist x y := by
          rw [dist_add_right, dist_add_left]
      _ ≤ (k : ℝ) * dist x y + dist x y := add_le_add ih le_rfl

private lemma coe_rat_dvd_denom {r : ℚ} {Q : ℕ} {z : ℤ}
    (hz : (z : ℚ) = r * (Q : ℚ)) : r.den ∣ Q := by
  have hr : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
  have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hmul_q : (z : ℚ) * (r.den : ℚ) = (r.num : ℚ) * (Q : ℚ) := by
    calc (z : ℚ) * (r.den : ℚ)
        = (r * (Q : ℚ)) * (r.den : ℚ) := by rw [hz]
      _ = (((r.num : ℚ) / (r.den : ℚ)) * (Q : ℚ)) * (r.den : ℚ) := by
          nth_rw 1 [hr]
      _ = (r.num : ℚ) * (Q : ℚ) := by
          rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hden_ne]
  have hmul_z : z * (r.den : ℤ) = r.num * (Q : ℤ) := by exact_mod_cast hmul_q
  have hdvd_z : (r.den : ℤ) ∣ r.num * (Q : ℤ) := ⟨z, by linarith⟩
  have hcop_abs : IsCoprime (r.den : ℤ) (r.num.natAbs : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr r.reduced.symm
  have hcop : IsCoprime (r.den : ℤ) r.num := by
    rcases Int.natAbs_eq r.num with hpos | hneg
    · rwa [← hpos] at hcop_abs
    · have h := hcop_abs.neg_right
      rwa [← hneg] at h
  have hdvd_Q : (r.den : ℤ) ∣ (Q : ℤ) := hcop.dvd_of_dvd_mul_left hdvd_z
  exact Int.natCast_dvd_natCast.mp hdvd_Q

private lemma mul_rat_num_div_den {r : ℚ} {Q : ℕ} {z : ℤ}
    (hz : (z : ℚ) = r * (Q : ℚ)) :
    r.num * ((Q / r.den : ℕ) : ℤ) = z := by
  have hdvd : r.den ∣ Q := coe_rat_dvd_denom hz
  have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hdiv_q : ((Q / r.den : ℕ) : ℚ) = (Q : ℚ) / (r.den : ℚ) := by
    rw [eq_div_iff hden_ne]
    exact_mod_cast Nat.div_mul_cancel hdvd
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_mul, Int.cast_natCast, hdiv_q, hz]
  have hr : (r.num : ℚ) = r * (r.den : ℚ) := by
    calc (r.num : ℚ)
        = ((r.num : ℚ) / (r.den : ℚ)) * (r.den : ℚ) := (div_mul_cancel₀ _ hden_ne).symm
      _ = r * (r.den : ℚ) := by rw [Rat.num_div_den]
  calc (r.num : ℚ) * ((Q : ℚ) / (r.den : ℚ))
      = (r * (r.den : ℚ)) * ((Q : ℚ) / (r.den : ℚ)) := by rw [hr]
    _ = r * (Q : ℚ) * ((r.den : ℚ) / (r.den : ℚ)) := by ring
    _ = r * (Q : ℚ) := by rw [div_self hden_ne, mul_one]

private lemma nsmul_mem_set_circle (S : ℕ) {x : UnitAddCircle} {U : Set UnitAddCircle}
    (hx : x ∈ U) : S • x ∈ S • U := by
  induction S with
  | zero => simp [Set.mem_zero]
  | succ m ih =>
    rw [succ_nsmul, succ_nsmul]
    exact Set.add_mem_add ih hx

private lemma zsmul_mem_set_circle (k : ℤ) {x : UnitAddCircle} {U : Set UnitAddCircle}
    (hx : x ∈ U) : k • x ∈ k • U := by
  cases k with
  | ofNat n => exact nsmul_mem_set_circle n hx
  | negSucc n =>
    rw [Int.negSucc_eq, neg_zsmul, neg_zsmul, ← Nat.cast_succ, natCast_zsmul, natCast_zsmul]
    exact Set.neg_mem_neg.mpr (nsmul_mem_set_circle (n + 1) hx)

private lemma zsmul_mem_eval {κ : Type*} (ϱ : ArcFun κ) (a : κ →₀ ℤ)
    (v : κ → UnitAddCircle) (hv : ∀ α ∈ a.support, v α ∈ ϱ α) :
    (∑ α ∈ a.support, (a α) • v α) ∈ ϱ.eval a := by
  classical
  change (∑ α ∈ a.support, (a α) • v α) ∈ ∑ α ∈ a.support, (a α) • ϱ α
  have aux : ∀ s : Finset κ, (∀ α ∈ s, v α ∈ ϱ α) →
      (∑ α ∈ s, (a α) • v α) ∈ ∑ α ∈ s, (a α) • ϱ α := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert α t hα ih =>
      rw [Finset.sum_insert hα, Finset.sum_insert hα]
      exact Set.add_mem_add
        (zsmul_mem_set_circle (a α) (hs α (Finset.mem_insert_self α t)))
        (ih fun β hβ ↦ hs β (Finset.mem_insert_of_mem hβ))
  exact aux a.support hv

private lemma closure_nsmul_image_subset_circle (S : ℕ) (U : Set UnitAddCircle)
    {x : UnitAddCircle} (hx : x ∈ closure U) :
    S • x ∈ closure (S • U) := by
  have hcont : Continuous (fun y : UnitAddCircle ↦ S • y) := continuous_nsmul S
  have himg := image_closure_subset_closure_image hcont (Set.mem_image_of_mem _ hx)
  have hsub : ((fun y : UnitAddCircle ↦ S • y) '' U) ⊆ S • U := by
    rintro _ ⟨y, hy, rfl⟩
    exact nsmul_mem_set_circle S hy
  exact (closure_mono hsub) himg

private lemma nat_div_mul_cancel_div {a b c : ℕ} (ha : 0 < a) (_hb : 0 < b)
    (hab : a ∣ b) (hbc : b ∣ c) :
    (b / a) * (c / b) = c / a := by
  have hd1 : a * (b / a) = b := Nat.mul_div_cancel' hab
  have hd2 : b * (c / b) = c := Nat.mul_div_cancel' hbc
  have hd3 : a * (c / a) = c := Nat.mul_div_cancel' (dvd_trans hab hbc)
  have hmul : a * ((b / a) * (c / b)) = a * (c / a) := by
    calc a * ((b / a) * (c / b))
        = (a * (b / a)) * (c / b) := by ring
      _ = b * (c / b) := by rw [hd1]
      _ = c := hd2
      _ = a * (c / a) := hd3.symm
  exact Nat.mul_left_cancel ha hmul

end HomomorphismHelpers

section MainHomoEnume

/-- Lemma 3.9: given pairwise Rudin–Keisler incomparable selective
ultrafilters $(p_n)_{n \in \mathbb{N}}$, countable families
$\mathcal{F}^n \subseteq (\mathbb{Q}^{(\kappa)})^{\mathbb{N}}$ linearly independent together with
all constant coordinate sequences in $\mathrm{Ult}_{p_n}(\mathbb{Q}^{(\kappa)})$, a nonzero
vector $d \in \mathbb{Q}^{(\kappa)}$, and a countable set $C \subseteq \kappa$ containing
$\mathrm{supp}(d)$, all $\mathrm{supp}(f(k))$, and assigned target coordinates
$\xi_{n, f} \in C$, there exists an additive group homomorphism
$\varphi : \mathbb{Q}^{(C)} \to \mathbb{T}$ with $\varphi(d) \neq 0$ such that
$p_n\text{-}\lim_{k \to \infty} \varphi(N^{-1} f(k)) = \varphi(N^{-1} \chi_{\xi_{n, f}})$
for all $n \in \mathbb{N}$, $f \in \mathcal{F}^n$, and positive integers $N$. -/
theorem lemma_homoenume {κ : Type*}
    {p : ℕ → Ultrafilter ℕ}
    (hp_sel : ∀ n : ℕ, (p n).IsSelective)
    (hp_inc : Ultrafilter.PairwiseRKIncomparable p)
    (F_seq : ℕ → Set (ℕ → (κ →₀ ℚ)))
    (hF_cnt : ∀ n : ℕ, (F_seq n).Countable)
    (hF_LI : ∀ n : ℕ, LinearIndependent ℚ
      (Sum.elim (fun f : F_seq n ↦ (f.1 : Filter.Germ (p n : Filter ℕ) (κ →₀ ℚ)))
        (fun μ : κ ↦ (constSeq (chi μ) : Filter.Germ (p n : Filter ℕ) (κ →₀ ℚ)))))
    {d : κ →₀ ℚ} (hd : d ≠ 0)
    (C : Set κ) (hC_cnt : C.Countable)
    (hdC : (d.support : Set κ) ⊆ C)
    (hF_suppC : ∀ n : ℕ, ∀ f ∈ F_seq n, ∀ k : ℕ, ((f k).support : Set κ) ⊆ C)
    (ξ_target : ℕ → (ℕ → (κ →₀ ℚ)) → κ)
    (hξ_C : ∀ n : ℕ, ∀ f ∈ F_seq n, ξ_target n f ∈ C) :
    ∃ φ : suppSubmodule C →+ UnitAddCircle,
      φ ⟨d, mem_suppSubmodule_iff.mpr hdC⟩ ≠ 0 ∧
      ∀ (n : ℕ) (f : ℕ → (κ →₀ ℚ)) (hf : f ∈ F_seq n) (N : ℕ), 0 < N →
        Filter.Tendsto
          (fun k ↦ φ ⟨((N : ℚ)⁻¹) • f k,
            (suppSubmodule C).smul_mem _ (mem_suppSubmodule_iff.mpr (hF_suppC n f hf k))⟩)
          (p n : Filter ℕ)
          (𝓝 (φ ⟨((N : ℚ)⁻¹) • chi (ξ_target n f),
            (suppSubmodule C).smul_mem _ (chi_mem_suppSubmodule (hξ_C n f hf))⟩)) := by
  classical
  -- Step 1: Build monotone exhaustions `F_exh` and `C_exh` satisfying `lemma_stack_sequences`.
  obtain ⟨F_exh, C_exh, hF_mono, hF_union, hC_mono, hC_union, hC_exh_supp⟩ :=
    exists_stack_exhaustions F_seq hF_cnt C hC_cnt hF_suppC
  -- Step 2: Invoke `lemma_stack_sequences`.
  obtain ⟨i_seq, r_seq, b_seq, Q_ext, varrho, hi_mono, hi_pos, hb_mono, hb_pos,
      hb_preimage_mem, hQ0, hQ_pos, hQ_fac_dvd, hQ_dvd, hϱ₀_zero, hd_supp_ϱ₀, hC_sub_ϱ,
      hϱ_supp_step, hF_mem_supp, hvarrho_arc, hvarrho_step_eval, hvarrho_multi_eval⟩ :=
    lemma_stack_sequences hp_sel hp_inc F_seq hF_LI hd C ξ_target F_exh hF_mono hF_union
      C_exh hC_mono hC_union hC_exh_supp
  -- Divisibility and support monotonicity facts on `Q_ext` and `varrho`.
  have hQ_dvd_le : ∀ {m' m : ℕ}, m' ≤ m → Q_ext m' ∣ Q_ext m := by
    intro m' m hle
    obtain ⟨gap, rfl⟩ := Nat.exists_eq_add_of_le hle
    induction gap with
    | zero => exact dvd_rfl
    | succ k ih =>
      rw [← Nat.add_assoc]
      exact dvd_trans (ih (Nat.le_add_right m' k)) (hQ_dvd (m' + k))
  have hQ_quot_mul : ∀ {a b c : ℕ}, a ≤ b → b ≤ c →
      (Q_ext b / Q_ext a) * (Q_ext c / Q_ext b) = Q_ext c / Q_ext a :=
    fun hab hbc ↦ nat_div_mul_cancel_div (hQ_pos _) (hQ_pos _) (hQ_dvd_le hab) (hQ_dvd_le hbc)
  have hϱ_supp_mono : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → (varrho m₁).support ⊆ (varrho m₂).support := by
    intro m₁ m₂ hle
    obtain ⟨gap, rfl⟩ := Nat.exists_eq_add_of_le hle
    induction gap with
    | zero => exact Finset.Subset.rfl
    | succ k ih =>
      rw [← Nat.add_assoc]
      intro x hx
      exact hϱ_supp_step (m₁ + k) (by
        have hx' := ih (Nat.le_add_right m₁ k) hx
        exact Finset.mem_union_left _ hx')
  have hi_ge_succ : ∀ n : ℕ, n + 1 ≤ i_seq n := by
    intro n
    induction n with
    | zero => exact hi_pos 0
    | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hi_mono (Nat.lt_succ_self n)))
  -- Step 3: Define nested closed sets `K_box m α k` and extract the unique limit `x_Q m α`.
  let K_box : ℕ → κ → ℕ → Set UnitAddCircle := fun m α k ↦
    closure ((Q_ext (m + k + 1) / Q_ext m) • varrho (m + k + 1) α)
  have hK_box_anti : ∀ (m : ℕ) (α : κ), α ∈ (varrho m).support → Antitone (K_box m α) := by
    intro m α hα
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have hm_le : m ≤ m + k + 1 := by omega
    have hm_le2 : m + k + 1 ≤ m + (k + 1) + 1 := by omega
    have hα_next : α ∈ (varrho (m + k + 2)).support :=
      hϱ_supp_mono (by omega : m ≤ m + k + 2) hα
    obtain ⟨_, -, -, hstep⟩ := hvarrho_arc (le_refl (m + k + 1)) α hα_next
    have hsub_open : ((Q_ext (m + k + 2) / Q_ext (m + k + 1)) • varrho (m + k + 2) α) ⊆
        varrho (m + k + 1) α := subset_closure.trans hstep
    have hquot : Q_ext (m + (k + 1) + 1) / Q_ext m =
        (Q_ext (m + k + 1) / Q_ext m) * (Q_ext (m + k + 2) / Q_ext (m + k + 1)) := by
      have heq := (hQ_quot_mul hm_le hm_le2).symm
      simpa [Nat.add_assoc] using heq
    dsimp only [K_box]
    rw [hquot, mul_nsmul']
    exact closure_mono (nsmul_set_mono_circle _ hsub_open)
  have hK_box_exists_unique : ∀ (m : ℕ) (α : κ), α ∈ (varrho m).support →
      ∃! y : UnitAddCircle, ∀ k : ℕ, y ∈ K_box m α k := by
    intro m α hα
    have hnonempty : ∀ k : ℕ, (K_box m α k).Nonempty := fun k ↦ by
      rcases (varrho (m + k + 1)).nonempty α with ⟨z, hz⟩
      exact ⟨(Q_ext (m + k + 1) / Q_ext m) • z, subset_closure (nsmul_mem_set_circle _ hz)⟩
    have hcompact : ∀ k : ℕ, IsCompact (K_box m α k) := fun _ ↦ isClosed_closure.isCompact
    have hclosed : ∀ k : ℕ, IsClosed (K_box m α k) := fun _ ↦ isClosed_closure
    have hdir : Directed (· ⊇ ·) (K_box m α) := fun i j ↦
      ⟨max i j, hK_box_anti m α hα (le_max_left i j), hK_box_anti m α hα (le_max_right i j)⟩
    obtain ⟨y, hy⟩ :=
      IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        (K_box m α) hdir hnonempty hcompact hclosed
    refine ⟨y, Set.mem_iInter.mp hy, fun y' hy' ↦ ?_⟩
    by_contra hne
    have hdist_pos : 0 < dist y' y := dist_pos.mpr hne
    obtain ⟨k : ℕ, hk⟩ := exists_nat_one_div_lt hdist_pos
    have hα_k : α ∈ (varrho (m + k + 1)).support :=
      hϱ_supp_mono (by omega : m ≤ m + k + 1) hα
    obtain ⟨len, hlen_le, hlen_arc, -⟩ := hvarrho_arc (by omega : m ≤ m + k) α hα_k
    have hdiam : dist y' y ≤ len :=
      hlen_arc.diam_closure_le (hy' k) (Set.mem_iInter.mp hy k)
    have hpow_le : (k + 1 : ℝ) ≤ (2 : ℝ) ^ (i_seq (m + k)) := by
      have hki : k + 1 ≤ i_seq (m + k) := le_trans (by omega) (hi_ge_succ (m + k))
      have h2_le : 2 ^ (k + 1) ≤ 2 ^ (i_seq (m + k)) :=
        Nat.pow_le_pow_right (by norm_num) hki
      have hle_nat : k + 1 ≤ 2 ^ (i_seq (m + k)) := le_trans (Nat.lt_two_pow_self.le) h2_le
      exact_mod_cast hle_nat
    have hlen_lt : len < dist y' y := calc
      len ≤ 1 / (2 : ℝ) ^ (i_seq (m + k)) := hlen_le
      _ ≤ 1 / (k + 1 : ℝ) := one_div_le_one_div_of_le (by positivity) hpow_le
      _ < dist y' y := hk
    exact hlen_lt.not_ge hdiam
  let x_Q : ℕ → κ → UnitAddCircle := fun m α ↦
    if hα : α ∈ (varrho m).support then (hK_box_exists_unique m α hα).choose else 0
  have hx_Q_mem : ∀ {m : ℕ} {α : κ}, α ∈ (varrho m).support →
      ∀ k : ℕ, x_Q m α ∈ K_box m α k := by
    intro m α hα k
    simp only [x_Q, dite_eq_left hα]
    exact (hK_box_exists_unique m α hα).choose_spec.1 k
  have hx_Q_mem_varrho : ∀ {m : ℕ} {α : κ}, α ∈ (varrho m).support →
      x_Q m α ∈ varrho m α := by
    intro m α hα
    have hk0 := hx_Q_mem hα 0
    have hα_next : α ∈ (varrho (m + 1)).support :=
      hϱ_supp_mono (Nat.le_succ m) hα
    obtain ⟨_, -, -, hstep⟩ := hvarrho_arc (le_refl m) α hα_next
    exact hstep hk0
  have hx_Q_compat : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → ∀ {α : κ}, α ∈ (varrho m₁).support →
      (Q_ext m₂ / Q_ext m₁) • x_Q m₂ α = x_Q m₁ α := by
    intro m₁ m₂ hle α hα₁
    have hα₂ : α ∈ (varrho m₂).support := hϱ_supp_mono hle hα₁
    refine ((hK_box_exists_unique m₁ α hα₁).choose_spec.2
      ((Q_ext m₂ / Q_ext m₁) • x_Q m₂ α) ?_).trans ?_
    · intro k
      have hmem_m2 : x_Q m₂ α ∈ K_box m₂ α k := hx_Q_mem hα₂ k
      have hm2_le : m₂ ≤ m₂ + k + 1 := by omega
      have hquot : (Q_ext m₂ / Q_ext m₁) * (Q_ext (m₂ + k + 1) / Q_ext m₂) =
          Q_ext (m₂ + k + 1) / Q_ext m₁ := hQ_quot_mul hle hm2_le
      have hmem_scale : (Q_ext m₂ / Q_ext m₁) • x_Q m₂ α ∈
          K_box m₁ α (m₂ - m₁ + k) := by
        have heq_idx : m₁ + (m₂ - m₁ + k) + 1 = m₂ + k + 1 := by omega
        have himg := closure_nsmul_image_subset_circle (Q_ext m₂ / Q_ext m₁) _ hmem_m2
        rw [← mul_nsmul', hquot] at himg
        dsimp only [K_box]
        rwa [heq_idx]
      exact hK_box_anti m₁ α hα₁ (by omega : k ≤ m₂ - m₁ + k) hmem_scale
    · dsimp only [x_Q]
      rw [dite_eq_left hα₁]
  -- Step 4: Well-defined rational evaluation `evalChiDiv` and `evalChiRat`, and `φ`.
  have hex_stage : ∀ (α : κ), α ∈ C → ∀ (N : ℕ), 0 < N →
      ∃ m : ℕ, α ∈ (varrho m).support ∧ N ∣ Q_ext m := by
    intro α hα N hN
    obtain ⟨m₀, hm₀⟩ := Set.mem_iUnion.mp (hC_sub_ϱ hα)
    let m := max m₀ N + 1
    have hN_le : N ≤ max m₀ N := le_max_right m₀ N
    have hN_fac : N ∣ Nat.factorial (max m₀ N) := Nat.dvd_factorial hN hN_le
    exact ⟨m, hϱ_supp_mono (by omega : m₀ ≤ m) hm₀, dvd_trans hN_fac (hQ_fac_dvd (max m₀ N))⟩
  let evalChiDiv : κ → ℕ → UnitAddCircle := fun α N ↦
    if h : ∃ m : ℕ, α ∈ (varrho m).support ∧ N ∣ Q_ext m then
      (Q_ext h.choose / N) • x_Q h.choose α
    else 0
  have evalChiDiv_eq : ∀ {α : κ} {N m : ℕ}, 0 < N →
      α ∈ (varrho m).support → N ∣ Q_ext m →
      evalChiDiv α N = (Q_ext m / N) • x_Q m α := by
    intro α N m hN hα hN_dvd
    have hex : ∃ m' : ℕ, α ∈ (varrho m').support ∧ N ∣ Q_ext m' := ⟨m, hα, hN_dvd⟩
    simp only [evalChiDiv, dite_eq_left hex]
    set m₁ := hex.choose
    have hα₁ : α ∈ (varrho m₁).support := hex.choose_spec.1
    have hN₁ : N ∣ Q_ext m₁ := hex.choose_spec.2
    let M := max m₁ m
    have hL : (Q_ext m₁ / N) • x_Q m₁ α = (Q_ext M / N) • x_Q M α := by
      rw [← hx_Q_compat (le_max_left m₁ m) hα₁, ← mul_nsmul',
        nat_div_mul_cancel_div hN (hQ_pos m₁) hN₁ (hQ_dvd_le (le_max_left m₁ m))]
    have hR : (Q_ext m / N) • x_Q m α = (Q_ext M / N) • x_Q M α := by
      rw [← hx_Q_compat (le_max_right m₁ m) hα, ← mul_nsmul',
        nat_div_mul_cancel_div hN (hQ_pos m) hN_dvd (hQ_dvd_le (le_max_right m₁ m))]
    exact hL.trans hR.symm
  let evalChiRat : κ → ℚ → UnitAddCircle := fun α q ↦
    if α ∈ C then q.num • evalChiDiv α q.den else 0
  have evalChiRat_zero : ∀ α : κ, evalChiRat α 0 = 0 := fun α ↦ by
    simp [evalChiRat]
  have evalChiRat_eq_of_dvd : ∀ {α : κ} {q : ℚ} {m : ℕ} {z : ℤ},
      α ∈ C → α ∈ (varrho m).support → (z : ℚ) = q * (Q_ext m : ℚ) →
      evalChiRat α q = z • x_Q m α := by
    intro α q m z hαC hα hz
    have hm_pos : 0 < Q_ext m := hQ_pos m
    have hdvd : q.den ∣ Q_ext m := coe_rat_dvd_denom hz
    have hden_pos : 0 < q.den := Nat.pos_of_ne_zero q.den_nz
    have hdiv := evalChiDiv_eq hden_pos hα hdvd
    simp only [evalChiRat, hαC, ↓reduceIte, hdiv]
    change q.num • ((Q_ext m / q.den : ℕ) • x_Q m α) = z • x_Q m α
    rw [← natCast_zsmul, ← mul_zsmul, mul_rat_num_div_den hz]
  have evalChiRat_add : ∀ (α : κ) (q₁ q₂ : ℚ),
      evalChiRat α (q₁ + q₂) = evalChiRat α q₁ + evalChiRat α q₂ := by
    intro α q₁ q₂
    by_cases hαC : α ∈ C
    · let D_den := q₁.den * q₂.den * (q₁ + q₂).den
      have hD_pos : 0 < D_den := Nat.mul_pos (Nat.mul_pos q₁.pos q₂.pos) (q₁ + q₂).pos
      obtain ⟨m, hαm, hD_dvd⟩ := hex_stage α hαC D_den hD_pos
      have hdvd₁ : q₁.den ∣ Q_ext m :=
        dvd_trans (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)) hD_dvd
      have hdvd₂ : q₂.den ∣ Q_ext m :=
        dvd_trans (dvd_trans (dvd_mul_left _ _) (dvd_mul_right _ _)) hD_dvd
      let z₁ : ℤ := q₁.num * ((Q_ext m / q₁.den : ℕ) : ℤ)
      let z₂ : ℤ := q₂.num * ((Q_ext m / q₂.den : ℕ) : ℤ)
      have hz₁ : (z₁ : ℚ) = q₁ * (Q_ext m : ℚ) := by
        have hden_ne : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.den_nz
        have hdiv_q : ((Q_ext m / q₁.den : ℕ) : ℚ) = (Q_ext m : ℚ) / (q₁.den : ℚ) := by
          rw [eq_div_iff hden_ne]
          exact_mod_cast Nat.div_mul_cancel hdvd₁
        calc (z₁ : ℚ)
            = (q₁.num : ℚ) * ((Q_ext m / q₁.den : ℕ) : ℚ) := by
              simp only [z₁, Int.cast_mul, Int.cast_natCast]
          _ = (q₁.num : ℚ) * ((Q_ext m : ℚ) / (q₁.den : ℚ)) := by rw [hdiv_q]
          _ = ((q₁.num : ℚ) / (q₁.den : ℚ)) * (Q_ext m : ℚ) := by ring
          _ = q₁ * (Q_ext m : ℚ) := by rw [Rat.num_div_den]
      have hz₂ : (z₂ : ℚ) = q₂ * (Q_ext m : ℚ) := by
        have hden_ne : (q₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.den_nz
        have hdiv_q : ((Q_ext m / q₂.den : ℕ) : ℚ) = (Q_ext m : ℚ) / (q₂.den : ℚ) := by
          rw [eq_div_iff hden_ne]
          exact_mod_cast Nat.div_mul_cancel hdvd₂
        calc (z₂ : ℚ)
            = (q₂.num : ℚ) * ((Q_ext m / q₂.den : ℕ) : ℚ) := by
              simp only [z₂, Int.cast_mul, Int.cast_natCast]
          _ = (q₂.num : ℚ) * ((Q_ext m : ℚ) / (q₂.den : ℚ)) := by rw [hdiv_q]
          _ = ((q₂.num : ℚ) / (q₂.den : ℚ)) * (Q_ext m : ℚ) := by ring
          _ = q₂ * (Q_ext m : ℚ) := by rw [Rat.num_div_den]
      have hz₁₂ : ((z₁ + z₂ : ℤ) : ℚ) = (q₁ + q₂) * (Q_ext m : ℚ) := by
        push_cast
        rw [hz₁, hz₂, add_mul]
      rw [evalChiRat_eq_of_dvd hαC hαm hz₁₂, evalChiRat_eq_of_dvd hαC hαm hz₁,
        evalChiRat_eq_of_dvd hαC hαm hz₂, add_zsmul]
    · simp [evalChiRat, hαC]
  let φ : suppSubmodule C →+ UnitAddCircle :=
    { toFun := fun v ↦ v.1.sum evalChiRat
      map_zero' := by simp
      map_add' := fun v w ↦
        Finsupp.sum_add_index' evalChiRat_zero evalChiRat_add }
  refine ⟨φ, ?_, ?_⟩
  · -- Step 5: Verify `φ d ≠ 0` using `(0 : UnitAddCircle) ∉ closure ((varrho 0).eval d_int)`.
    intro hzero
    let D_d := ratCommonDenom d
    let d_int := ratClearDenom d
    have hD_pos : 0 < D_d := ratCommonDenom_pos d
    have hd_smul : (⟨intToRatFinsupp d_int, mem_suppSubmodule_iff.mpr (by
        rw [intToRatFinsupp_support, ratClearDenom_support]; exact hdC)⟩ : suppSubmodule C) =
        D_d • ⟨d, mem_suppSubmodule_iff.mpr hdC⟩ := by
      ext α
      have h1 := DFunLike.congr_fun (intToRatFinsupp_ratClearDenom d) α
      change (intToRatFinsupp d_int) α = (D_d • d) α
      rw [h1, Nat.cast_smul_eq_nsmul]
    have hφ_dint_zero : φ ⟨intToRatFinsupp d_int, mem_suppSubmodule_iff.mpr (by
        rw [intToRatFinsupp_support, ratClearDenom_support]; exact hdC)⟩ = 0 := by
      rw [hd_smul, map_nsmul, hzero, smul_zero]
    have hsupp_eq : (intToRatFinsupp d_int).support = d_int.support := intToRatFinsupp_support d_int
    have hφ_sum : φ ⟨intToRatFinsupp d_int, mem_suppSubmodule_iff.mpr (by
        rw [intToRatFinsupp_support, ratClearDenom_support]; exact hdC)⟩ =
        ∑ α ∈ d_int.support, (d_int α) • x_Q 0 α := by
      change (intToRatFinsupp d_int).sum evalChiRat = _
      rw [Finsupp.sum, hsupp_eq]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hα_d : α ∈ d.support := (ratClearDenom_support d) ▸ hα
      have hz0 : ((d_int α : ℤ) : ℚ) = (intToRatFinsupp d_int α) * (Q_ext 0 : ℚ) := by
        simp [intToRatFinsupp_apply, hQ0]
      exact evalChiRat_eq_of_dvd (hdC hα_d) (hd_supp_ϱ₀ hα_d) hz0
    have hmem_eval : ∑ α ∈ d_int.support, (d_int α) • x_Q 0 α ∈ (varrho 0).eval d_int :=
      zsmul_mem_eval (varrho 0) d_int (x_Q 0) fun α hα ↦
        hx_Q_mem_varrho (hd_supp_ϱ₀ ((ratClearDenom_support d) ▸ hα))
    rw [← hφ_sum, hφ_dint_zero] at hmem_eval
    exact hϱ₀_zero (subset_closure hmem_eval)
  · -- Step 6: Verify $p_n$-limit convergence along `{b_seq m | r_seq m = n ∧ M ≤ m}`.
    intro n f hf N hN
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp ((hF_union n).symm ▸ hf)
    obtain ⟨m_xi, hm_xi⟩ := Set.mem_iUnion.mp (hC_sub_ϱ (hξ_C n f hf))
    let m₀ := max k₀ (max m_xi (N + 1))
    have hf_Fm₀ : f ∈ F_exh (i_seq m₀) n :=
      hF_mono n (le_trans (le_max_left _ _) (hi_mono.id_le m₀)) hk₀
    have hxi_m₀ : ξ_target n f ∈ (varrho m₀).support :=
      hϱ_supp_mono (le_trans (le_max_left _ _) (le_max_right _ _)) hm_xi
    have hN_dvd_m₀ : N ∣ Q_ext m₀ := by
      have hm₀_gt : N + 1 ≤ m₀ := le_trans (le_max_right _ _) (le_max_right _ _)
      have hm₀_eq : m₀ - 1 + 1 = m₀ := by omega
      have hN_le : N ≤ m₀ - 1 := by omega
      have h1 : N ∣ Nat.factorial (m₀ - 1) := Nat.dvd_factorial hN hN_le
      exact dvd_trans h1 (hm₀_eq ▸ hQ_fac_dvd (m₀ - 1))
    let q₀ : ℕ := Q_ext m₀ / N
    have hq₀_pos : 0 < q₀ := Nat.div_pos (Nat.le_of_dvd (hQ_pos m₀) hN_dvd_m₀) hN
    have hq₀_real_pos : (0 : ℝ) < (q₀ : ℝ) := by positivity
    have hφ_chi : φ ⟨((N : ℚ)⁻¹) • chi (ξ_target n f),
        (suppSubmodule C).smul_mem _ (chi_mem_suppSubmodule (hξ_C n f hf))⟩ =
        q₀ • x_Q m₀ (ξ_target n f) := by
      let v_chi : κ →₀ ℚ := ((N : ℚ)⁻¹) • chi (ξ_target n f)
      have hv_supp : v_chi.support = {ξ_target n f} := by
        have hinv_ne : ((N : ℚ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
        change (((N : ℚ)⁻¹) • Finsupp.single (ξ_target n f) (1 : ℚ)).support = _
        rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.support_single _ hinv_ne]
      have hz_chi : ((q₀ : ℤ) : ℚ) = v_chi (ξ_target n f) * (Q_ext m₀ : ℚ) := by
        have hmul_q : (N : ℚ) * (q₀ : ℚ) = (Q_ext m₀ : ℚ) := by
          exact_mod_cast Nat.mul_div_cancel' hN_dvd_m₀
        have hN_ne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        simp only [v_chi, Finsupp.smul_apply, chi_apply_self, smul_eq_mul, mul_one]
        rw [← hmul_q, ← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]
        push_cast; rfl
      change v_chi.sum evalChiRat = q₀ • x_Q m₀ (ξ_target n f)
      rw [Finsupp.sum, hv_supp, Finset.sum_singleton]
      exact evalChiRat_eq_of_dvd (hξ_C n f hf) hxi_m₀ hz_chi
    obtain ⟨K_eps : ℕ, hK_eps⟩ := exists_nat_one_div_lt (div_pos hε hq₀_real_pos)
    let M := max (m₀ + 1) (K_eps + 2)
    let tailSet : Set ℕ := {k : ℕ | ∃ m : ℕ, M ≤ m ∧ r_seq m = n ∧ b_seq m = k}
    have htail_mem : tailSet ∈ (p n : Filter ℕ) := by
      have hfin : (b_seq '' (Set.Iio M)).Finite := (Set.finite_lt_nat M).image b_seq
      have hnot : (b_seq '' (Set.Iio M)) ∉ (p n : Ultrafilter ℕ) :=
        (Ultrafilter.isFree_iff_notMem_of_finite (p n)).mp (hp_sel n).isFree _ hfin
      have hc : (b_seq '' (Set.Iio M))ᶜ ∈ (p n : Ultrafilter ℕ) :=
        Ultrafilter.compl_mem_iff_notMem.mpr hnot
      refine Filter.mem_of_superset (Filter.inter_mem (hb_preimage_mem n) hc) ?_
      rintro k ⟨⟨m, hm_r, rfl⟩, hnot_lt⟩
      have hm_r' : r_seq m = n := hm_r
      have hMm : M ≤ m := by
        by_contra hlt
        exact hnot_lt ⟨m, not_le.mp hlt, rfl⟩
      exact ⟨m, hMm, hm_r', rfl⟩
    refine Filter.mem_of_superset htail_mem ?_
    rintro k ⟨m, hmM, hmr, rfl⟩
    have hm_gt : m₀ + 1 ≤ m := le_trans (le_max_left _ _) hmM
    let m₁ : ℕ := m - 1
    have hm_eq : m = m₁ + 1 := by omega
    have hm₀_m₁ : m₀ ≤ m₁ := by omega
    have hf_Fm : f ∈ F_exh (i_seq m) (r_seq m) := by
      rw [hmr]
      exact hF_mono n (hi_mono.monotone (by omega : m₀ ≤ m)) hf_Fm₀
    obtain ⟨g, hg_rat, hg_eval⟩ := hvarrho_step_eval m f hf_Fm
    have hsupp_g : g.support ⊆ (varrho (m + 1)).support := by
      have hstep_pos : 0 < Q_ext (m + 1) / Q_ext m :=
        Nat.div_pos (Nat.le_of_dvd (hQ_pos (m + 1)) (hQ_dvd m)) (hQ_pos m)
      have hg_eq_supp : g.support = (f (b_seq m)).support := by
        rw [← intToRatFinsupp_support, hg_rat]
        ext α
        simp [hstep_pos.ne']
      rw [hg_eq_supp]
      exact (hF_mem_supp m f hf_Fm).2
    let q_step : ℕ := Q_ext m / Q_ext m₀
    have hq_step_pos : 0 < q_step :=
      Nat.div_pos (Nat.le_of_dvd (hQ_pos m) (hQ_dvd_le (by omega : m₀ ≤ m))) (hQ_pos m₀)
    have hq_prod : q₀ * q_step = Q_ext m / N :=
      nat_div_mul_cancel_div hN (hQ_pos m₀) hN_dvd_m₀ (hQ_dvd_le (by omega : m₀ ≤ m))
    have hq_tot : (Q_ext m / N) * (Q_ext (m + 1) / Q_ext m) = Q_ext (m + 1) / N :=
      nat_div_mul_cancel_div hN (hQ_pos m) (dvd_trans hN_dvd_m₀ (hQ_dvd_le (by omega : m₀ ≤ m)))
        (hQ_dvd m)
    have hN_dvd_m1 : N ∣ Q_ext (m + 1) :=
      dvd_trans hN_dvd_m₀ (hQ_dvd_le (by omega : m₀ ≤ m + 1))
    let v_f : κ →₀ ℚ := ((N : ℚ)⁻¹) • f (b_seq m)
    have hv_f_supp : v_f.support = g.support := by
      have hinv_ne : ((N : ℚ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
      have hstep_pos : 0 < Q_ext (m + 1) / Q_ext m :=
        Nat.div_pos (Nat.le_of_dvd (hQ_pos (m + 1)) (hQ_dvd m)) (hQ_pos m)
      have h1 : v_f.support = (f (b_seq m)).support := by
        ext α; simp [v_f, hinv_ne]
      have h2 : g.support = (f (b_seq m)).support := by
        rw [← intToRatFinsupp_support, hg_rat]
        ext α; simp [hstep_pos.ne']
      rw [h1, h2]
    let w : UnitAddCircle := ∑ μ ∈ g.support, (g μ) • x_Q (m + 1) μ
    have hφ_vf : φ ⟨v_f,
        (suppSubmodule C).smul_mem _ (mem_suppSubmodule_iff.mpr (hF_suppC n f hf (b_seq m)))⟩ =
        q₀ • (q_step • w) := by
      have hsum_f : φ ⟨v_f,
          (suppSubmodule C).smul_mem _ (mem_suppSubmodule_iff.mpr (hF_suppC n f hf (b_seq m)))⟩ =
          ∑ μ ∈ g.support, ((q₀ * q_step : ℕ) * g μ : ℤ) • x_Q (m + 1) μ := by
        change v_f.sum evalChiRat = _
        rw [Finsupp.sum, hv_f_supp]
        refine Finset.sum_congr rfl fun μ hμ ↦ ?_
        have hμ_f : μ ∈ (f (b_seq m)).support := by
          rw [← hv_f_supp] at hμ
          exact Finsupp.support_smul hμ
        have hμC : μ ∈ C := hF_suppC n f hf (b_seq m) hμ_f
        have hz_μ : (((q₀ * q_step : ℕ) * g μ : ℤ) : ℚ) = v_f μ * (Q_ext (m + 1) : ℚ) := by
          have hg_μ := DFunLike.congr_fun hg_rat μ
          simp only [intToRatFinsupp_apply, Finsupp.smul_apply, smul_eq_mul] at hg_μ
          have hmul_N : (N : ℚ) * ((Q_ext (m + 1) / N : ℕ) : ℚ) = (Q_ext (m + 1) : ℚ) := by
            exact_mod_cast Nat.mul_div_cancel' hN_dvd_m1
          have hN_ne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
          calc (((q₀ * q_step : ℕ) * g μ : ℤ) : ℚ)
              = ((q₀ * q_step : ℕ) : ℚ) * (g μ : ℚ) := by push_cast; ring
            _ = ((Q_ext m / N : ℕ) : ℚ) * (((Q_ext (m + 1) / Q_ext m : ℕ) : ℚ) *
                  f (b_seq m) μ) := by rw [hq_prod, hg_μ]
            _ = (((Q_ext m / N) * (Q_ext (m + 1) / Q_ext m) : ℕ) : ℚ) * f (b_seq m) μ := by
                push_cast; ring
            _ = ((Q_ext (m + 1) / N : ℕ) : ℚ) * f (b_seq m) μ := by rw [hq_tot]
            _ = (N : ℚ)⁻¹ * ((N : ℚ) * ((Q_ext (m + 1) / N : ℕ) : ℚ)) * f (b_seq m) μ := by
                rw [← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]
            _ = ((N : ℚ)⁻¹ * f (b_seq m) μ) * (Q_ext (m + 1) : ℚ) := by rw [hmul_N]; ring
            _ = v_f μ * (Q_ext (m + 1) : ℚ) := rfl
        exact evalChiRat_eq_of_dvd hμC (hsupp_g hμ) hz_μ
      rw [hsum_f]
      simp only [w, Finset.smul_sum]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [mul_zsmul, natCast_zsmul, mul_nsmul']
    have hw_eval : w ∈ varrho m (ξ_target n f) :=
      hmr ▸ hg_eval (zsmul_mem_eval (varrho (m + 1)) g (x_Q (m + 1)) fun μ hμ ↦
        hx_Q_mem_varrho (hsupp_g hμ))
    have hqw_mem : q_step • w ∈ K_box m₀ (ξ_target n f) (m₁ - m₀) := by
      have hsub : q_step • w ∈ q_step • varrho m (ξ_target n f) :=
        nsmul_mem_set_circle q_step hw_eval
      have heq_idx : m₀ + (m₁ - m₀) + 1 = m := by omega
      dsimp only [K_box, q_step]
      rw [heq_idx]
      exact subset_closure hsub
    have hx_mem : x_Q m₀ (ξ_target n f) ∈ K_box m₀ (ξ_target n f) (m₁ - m₀) :=
      hx_Q_mem hxi_m₀ (m₁ - m₀)
    have hxi_m : ξ_target n f ∈ (varrho (m₁ + 1)).support :=
      hm_eq ▸ hϱ_supp_mono (by omega : m₀ ≤ m) hxi_m₀
    obtain ⟨len, hlen_le, hlen_arc, -⟩ := hvarrho_arc hm₀_m₁ (ξ_target n f) hxi_m
    have hK_eq_arc : K_box m₀ (ξ_target n f) (m₁ - m₀) =
        closure ((Q_ext (m₁ + 1) / Q_ext m₀) • varrho (m₁ + 1) (ξ_target n f)) := by
      have heq_idx : m₀ + (m₁ - m₀) + 1 = m₁ + 1 := by omega
      dsimp only [K_box]
      rw [heq_idx]
    have hdist_w : dist (q_step • w) (x_Q m₀ (ξ_target n f)) ≤ len :=
      hlen_arc.diam_closure_le (hK_eq_arc ▸ hqw_mem) (hK_eq_arc ▸ hx_mem)
    have hpow_m₁ : (K_eps + 1 : ℝ) ≤ (2 : ℝ) ^ (i_seq m₁) := by
      have hK_lt_m₁ : K_eps + 1 ≤ m₁ := by
        have hM_ge : K_eps + 2 ≤ M := le_max_right _ _
        omega
      have hK_le_i : K_eps + 1 ≤ i_seq m₁ := le_trans hK_lt_m₁ (hi_mono.id_le m₁)
      have hle_nat : K_eps + 1 ≤ 2 ^ (i_seq m₁) :=
        le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_right (by norm_num) hK_le_i)
      exact_mod_cast hle_nat
    have hlen_lt : len < ε / (q₀ : ℝ) := calc
      len ≤ 1 / (2 : ℝ) ^ (i_seq m₁) := hlen_le
      _ ≤ 1 / (K_eps + 1 : ℝ) := one_div_le_one_div_of_le (by positivity) hpow_m₁
      _ < ε / (q₀ : ℝ) := hK_eps
    have hdist_final : dist (φ ⟨v_f,
        (suppSubmodule C).smul_mem _ (mem_suppSubmodule_iff.mpr (hF_suppC n f hf (b_seq m)))⟩)
        (φ ⟨((N : ℚ)⁻¹) • chi (ξ_target n f),
          (suppSubmodule C).smul_mem _ (chi_mem_suppSubmodule (hξ_C n f hf))⟩) < ε := by
      rw [hφ_vf, hφ_chi]
      calc dist (q₀ • (q_step • w)) (q₀ • x_Q m₀ (ξ_target n f))
          ≤ (q₀ : ℝ) * dist (q_step • w) (x_Q m₀ (ξ_target n f)) :=
            dist_nsmul_unitAddCircle_le q₀ _ _
        _ ≤ (q₀ : ℝ) * len := mul_le_mul_of_nonneg_left hdist_w hq₀_real_pos.le
        _ < (q₀ : ℝ) * (ε / (q₀ : ℝ)) := mul_lt_mul_of_pos_left hlen_lt hq₀_real_pos
        _ = ε := mul_div_cancel₀ ε hq₀_real_pos.ne'
    simpa only [Set.mem_ofPred_eq, v_f] using hdist_final

end MainHomoEnume

end Papers.arxiv_2210_08688
