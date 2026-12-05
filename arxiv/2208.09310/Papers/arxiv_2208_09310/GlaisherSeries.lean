module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eve Vidalis, "A Combinatorial Proof of
   Buryak-Feigin-Nakajima", arXiv:2208.09310v2, https://arxiv.org/abs/2208.09310, DOI:
   https://doi.org/10.37236/11489. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Papers.arxiv_2208_09310.GlaisherMap

import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.PowerSeries.Expand
import TauCeti.RingTheory.PowerSeries.Geometric

/-!
# Base-Case Generating Series over $\mathrm{Par}$, $\mathrm{Par}^c_\mu$, and $K_c$

Formalizes the formal power-series identities of §2.3 of Eve Vidalis, *A Combinatorial Proof of
Buryak-Feigin-Nakajima* (`arXiv:2208.09310v2`): topological summability and multipliability guards
in `R⟦X⟧` under the coefficientwise product topology, generating functions for partitions and fixed
$c$-core classes $\mathrm{Par}^c_\mu$, the restricted generating series over
$K_c \cap \mathrm{Par}^c_\mu$, and Theorem 2.13 (`tsum_parCore_card_divCParts`) for the bivariate
series of $\lambda^{c*}_\square$.

## Main declarations

- `isUnit_one_sub_X_pow_mul_C`, `isUnit_one_sub_X_pow_pow`, `isUnit_one_sub_X_pow`: unit guards in
  `R⟦X⟧`.
- `hasSum_youngDiagram_card_mul_C`, `summable_youngDiagram_card_mul_C`,
  `summable_youngDiagram_card`, `hasSum_parCore_card_mul_C`, `summable_parCore_card_mul_C`,
  `summable_parCore_card`, `tsum_parCore_card_mul_C`, `hasSum_isCRestricted_parCore_card`,
  `summable_isCRestricted_parCore_card`: `HasSum`/`Summable` guards and `PowerSeries.mk` bridges.
- `hasProd_inverse_one_sub_X_pow_step_one_mul_C`, `hasProd_inverse_one_sub_X_pow_step_one`,
  `multipliable_inverse_one_sub_X_pow_mul_C`, `multipliable_inverse_one_sub_X_pow_step_one_mul_C`,
  `multipliable_inverse_one_sub_X_pow_step_one`, `multipliable_inverse_one_sub_X_pow_pow`: infinite
  product convergence guards.
- `tsum_youngDiagram_card_colLen`, `tsum_youngDiagram_card`, `tsum_parCore_card`,
  `tsum_isCRestricted_parCore_card`, `tsum_parCore_card_divCParts`: partition, $c$-core,
  $K_c \cap \mathrm{Par}^c_\mu$, and base-case $\lambda^{c*}_\square$ product formulas.

## Source correspondence (`A_Combinatorial_Proof_of_Buryak-Feigin-Nakajima.tex`, §2.3)

- Unlabelled Prop (905–913, eqs. `partitionswithparts`, `justpartitions`, `coresgen`):
  `tsum_youngDiagram_card_colLen`, `tsum_youngDiagram_card`, `tsum_parCore_card`.
- Unlabelled Prop (1021–1036, eq. `GenFunNots`): `tsum_isCRestricted_parCore_card`.
- Thm `basic partition step` (1039–1049, eq. `base case`): `tsum_parCore_card_divCParts`,
  `tsum_parCore_card_mul_C`.

## Formalization notes
None.
-/

public section
open PowerSeries
open scoped BigOperators Finset PowerSeries.WithPiTopology

namespace Papers.arxiv_2208_09310
open YoungDiagram

/-! ### Formal generating series, guards, and the base-case product theorem -/

private noncomputable def youngDiagramFinset (n : ℕ) : Finset YoungDiagram :=
  (Finset.univ : Finset n.Partition).map ⟨ofPartition, ofPartition_injective⟩

private theorem mem_youngDiagramFinset_iff {n : ℕ} {lam : YoungDiagram} :
    lam ∈ youngDiagramFinset n ↔ lam.card = n := by
  simp only [youngDiagramFinset, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨p, hp⟩ ↦ hp ▸ card_ofPartition p,
    fun h ↦ ⟨lam.toPartition h, ofPartition_toPartition h⟩⟩

private noncomputable def rescaledYoungFinset (c n : ℕ) : Finset YoungDiagram :=
  if c ∣ n then youngDiagramFinset (n / c) else ∅

private theorem mem_rescaledYoungFinset_iff {c : ℕ} (hc : 0 < c) {n : ℕ} {ξ : YoungDiagram} :
    ξ ∈ rescaledYoungFinset c n ↔ c * ξ.card = n := by
  rw [rescaledYoungFinset]
  split_ifs with hdvd
  · rw [mem_youngDiagramFinset_iff]
    exact ⟨fun h ↦ by rw [h, Nat.mul_div_cancel' hdvd],
      fun h ↦ by rw [← h, Nat.mul_div_cancel_left _ hc]⟩
  · simp only [Finset.notMem_empty, false_iff]
    exact fun h ↦ hdvd ⟨ξ.card, h.symm⟩

section UnitsGuards
variable {R : Type*} [CommRing R]

/-- For `0 < m` and any `t : R`, `1 - X ^ m * C t` is a unit in `R⟦X⟧`. -/
theorem isUnit_one_sub_X_pow_mul_C {m : ℕ} (hm : 0 < m) (t : R) :
    IsUnit (1 - (X : R⟦X⟧) ^ m * C t) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hm.ne'])

/-- For `0 < m`, `1 - X ^ m` is a unit in `R⟦X⟧`. -/
theorem isUnit_one_sub_X_pow {m : ℕ} (hm : 0 < m) : IsUnit (1 - (X : R⟦X⟧) ^ m) := by
  simpa using isUnit_one_sub_X_pow_mul_C hm (1 : R)

/-- For `0 < m` and any `k : ℕ`, `(1 - X ^ m) ^ k` is a unit in `R⟦X⟧`. -/
theorem isUnit_one_sub_X_pow_pow {m : ℕ} (hm : 0 < m) (k : ℕ) :
    IsUnit ((1 - (X : R⟦X⟧) ^ m) ^ k) :=
  (isUnit_one_sub_X_pow hm).pow k

private theorem inverse_one_sub_X_pow_mul_C {m : ℕ} (hm : 0 < m) (t : R) :
    Ring.inverse (1 - (X : R⟦X⟧) ^ m * C t) =
      expand m hm.ne' (PowerSeries.mk fun k ↦ t ^ k) := by
  have h0 := congrArg (expand m hm.ne') (TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one t)
  simp only [map_mul, map_sub, map_one, expand_C, expand_X, mul_comm (C t)] at h0
  have hu := isUnit_one_sub_X_pow_mul_C hm t
  exact hu.mul_right_cancel ((Ring.inverse_mul_cancel _ hu).trans h0.symm)

private theorem inverse_one_sub_X_pow_pow {m : ℕ} (hm : 0 < m) (k : ℕ) :
    Ring.inverse ((1 - (X : R⟦X⟧) ^ m) ^ k) =
      expand m hm.ne' ((PowerSeries.mk (1 : ℕ → R)) ^ k) := by
  have h1 : expand m hm.ne' (PowerSeries.mk (1 : ℕ → R)) * (1 - (X : R⟦X⟧) ^ m) = 1 := by
    have h0 := congrArg (expand m hm.ne')
      (TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (1 : R))
    simp only [one_pow, map_mul, map_sub, map_one, expand_X, one_mul] at h0
    exact h0
  have hmul :
      expand m hm.ne' ((PowerSeries.mk (1 : ℕ → R)) ^ k) * ((1 - (X : R⟦X⟧) ^ m) ^ k) = 1 := by
    rw [map_pow (expand m hm.ne') (PowerSeries.mk (1 : ℕ → R)) k, ← mul_pow, h1, one_pow]
  have hu := isUnit_one_sub_X_pow_pow (R := R) hm k
  exact hu.mul_right_cancel ((Ring.inverse_mul_cancel _ hu).trans hmul.symm)

private theorem ringInverse_pow {u : R⟦X⟧} (hu : IsUnit u) :
    ∀ k : ℕ, Ring.inverse (u ^ k) = (Ring.inverse u) ^ k
  | 0 => by simp
  | k + 1 => by rw [pow_succ, Ring.inverse_mul (Or.inr hu), ringInverse_pow hu k, pow_succ']

private theorem coeff_X_pow_mul_C (m n : ℕ) (r : R) :
    coeff n ((X : R⟦X⟧) ^ m * C r) = if m = n then r else 0 := by
  rw [mul_comm, coeff_C_mul, coeff_X_pow]
  by_cases hmn : m = n
  · subst hmn; simp
  · simp [hmn, Ne.symm hmn]

private theorem mk_rescaledYoungFinset_eq_expand {c : ℕ} (hc : 0 < c) (w : YoungDiagram → R) :
    (PowerSeries.mk fun n ↦ ∑ ξ ∈ rescaledYoungFinset c n, w ξ) =
      expand c hc.ne' (PowerSeries.mk fun n ↦ ∑ p : n.Partition, w (ofPartition p)) := by
  ext n; rw [coeff_mk, coeff_expand, rescaledYoungFinset]
  split_ifs with hdvd
  · rw [coeff_mk, youngDiagramFinset, Finset.sum_map]; rfl
  · simp

private theorem exists_fib_fin_tuple_rescaled_card {c : ℕ} (hc : 0 < c) :
    ∀ k : ℕ, ∃ fib : ℕ → Finset (Fin k → YoungDiagram),
      (∀ n q, q ∈ fib n ↔ (∑ i : Fin k, c * (q i).card) = n) ∧
        (PowerSeries.mk fun n ↦ ∑ _ ∈ fib n, (1 : R)) =
          (expand c hc.ne' (PowerSeries.mk fun n ↦ ∑ _ : n.Partition, (1 : R))) ^ k
  | 0 => by
    let fib0 (n : ℕ) : Finset (Fin 0 → YoungDiagram) := if n = 0 then {Fin.elim0} else ∅
    refine ⟨fib0, fun n q ↦ ?_, ?_⟩
    · have hq : q = Fin.elim0 := funext fun x ↦ Fin.elim0 x
      subst hq
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [fib0]
      · simp [fib0, hn.ne', hn.ne]
    · ext n; rw [coeff_mk, pow_zero, coeff_one]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [fib0]
      · simp [fib0, hn.ne']
  | k + 1 => by
    classical
    obtain ⟨fibk, hfibk, hmkk⟩ := exists_fib_fin_tuple_rescaled_card hc k
    let e : (Fin (k + 1) → YoungDiagram) ≃ YoungDiagram × (Fin k → YoungDiagram) :=
      { toFun := fun q ↦ (q 0, fun i ↦ q i.succ), invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun q ↦ Fin.cons_self_tail q, right_inv := fun ⟨_, _⟩ ↦ rfl }
    let fibProd (n : ℕ) : Finset (YoungDiagram × (Fin k → YoungDiagram)) :=
      (Finset.antidiagonal n).biUnion fun ij ↦ rescaledYoungFinset c ij.1 ×ˢ fibk ij.2
    refine ⟨fun n ↦ (fibProd n).map e.symm.toEmbedding, fun n q ↦ ?_, ?_⟩
    · rw [Finset.mem_map_equiv, Equiv.symm_symm, Fin.sum_univ_succ]
      change (q 0, fun i ↦ q i.succ) ∈ fibProd n ↔ _
      simp only [fibProd, Finset.mem_biUnion, Finset.mem_antidiagonal, Finset.mem_product,
        mem_rescaledYoungFinset_iff hc, hfibk]
      exact ⟨fun ⟨⟨i, j⟩, hij, h1, h2⟩ ↦ by omega,
        fun h ↦ ⟨(c * (q 0).card, ∑ i : Fin k, c * (q i.succ).card), h, rfl, rfl⟩⟩
    · rw [pow_succ', ← hmkk, ← mk_rescaledYoungFinset_eq_expand hc (fun _ ↦ (1 : R))]
      ext n; rw [coeff_mk, coeff_mul, Finset.sum_map]
      dsimp only [fibProd]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun ij _ ↦ ?_
        rw [coeff_mk, coeff_mk, Finset.sum_product, Finset.sum_mul_sum]; simp
      · intro ij₁ _ ij₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        rintro ⟨a, b⟩ h1 h2
        rw [Finset.mem_product, mem_rescaledYoungFinset_iff hc, hfibk] at h1 h2
        exact hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))

end UnitsGuards

section TopologicalGuards
variable {R : Type*} [CommRing R] [TopologicalSpace R]

private theorem hasSum_of_fibers {α : Type*} (deg : α → ℕ) (w : α → R) (fib : ℕ → Finset α)
    (hfib : ∀ n a, a ∈ fib n ↔ deg a = n) :
    HasSum (fun a : α ↦ (X : R⟦X⟧) ^ deg a * C (w a))
      (PowerSeries.mk fun n ↦ ∑ a ∈ fib n, w a) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n; rw [coeff_mk]; simp_rw [coeff_X_pow_mul_C]
  have hsum : (∑ a ∈ fib n, if deg a = n then w a else 0) = ∑ a ∈ fib n, w a :=
    Finset.sum_congr rfl fun a ha ↦ ite_eq_left ((hfib n a).mp ha)
  rw [← hsum]
  exact hasSum_sum_of_ne_finset_zero fun a ha ↦ ite_eq_right (mt (hfib n a).mpr ha)

private theorem hasSum_fibers_mul {α β : Type*}
    {deg₁ : α → ℕ} {w₁ : α → R} {fib₁ : ℕ → Finset α} (hfib₁ : ∀ n a, a ∈ fib₁ n ↔ deg₁ a = n)
    {deg₂ : β → ℕ} {w₂ : β → R} {fib₂ : ℕ → Finset β} (hfib₂ : ∀ n b, b ∈ fib₂ n ↔ deg₂ b = n) :
    HasSum (fun p : α × β ↦
        ((X : R⟦X⟧) ^ deg₁ p.1 * C (w₁ p.1)) * ((X : R⟦X⟧) ^ deg₂ p.2 * C (w₂ p.2)))
      ((PowerSeries.mk fun n ↦ ∑ a ∈ fib₁ n, w₁ a) *
        (PowerSeries.mk fun n ↦ ∑ b ∈ fib₂ n, w₂ b)) := by
  classical
  let fibProd (n : ℕ) : Finset (α × β) :=
    (Finset.antidiagonal n).biUnion fun ij ↦ fib₁ ij.1 ×ˢ fib₂ ij.2
  have hmem : ∀ n (p : α × β), p ∈ fibProd n ↔ deg₁ p.1 + deg₂ p.2 = n := fun n ⟨a, b⟩ ↦ by
    change (a, b) ∈ (Finset.antidiagonal n).biUnion _ ↔ _
    simp only [Finset.mem_biUnion, Finset.mem_antidiagonal, Finset.mem_product, hfib₁, hfib₂]
    exact ⟨fun ⟨⟨i, j⟩, hij, ha, hb⟩ ↦ by omega, fun h ↦ ⟨(deg₁ a, deg₂ b), h, rfl, rfl⟩⟩
  have hterm : ∀ p : α × β,
      ((X : R⟦X⟧) ^ deg₁ p.1 * C (w₁ p.1)) * ((X : R⟦X⟧) ^ deg₂ p.2 * C (w₂ p.2)) =
        (X : R⟦X⟧) ^ (deg₁ p.1 + deg₂ p.2) * C (w₁ p.1 * w₂ p.2) := fun p ↦ by
    rw [pow_add, map_mul]; ring
  have hmk : (PowerSeries.mk fun n ↦ ∑ p ∈ fibProd n, w₁ p.1 * w₂ p.2) =
      (PowerSeries.mk fun n ↦ ∑ a ∈ fib₁ n, w₁ a) *
        (PowerSeries.mk fun n ↦ ∑ b ∈ fib₂ n, w₂ b) := by
    ext n; rw [coeff_mk, coeff_mul]; dsimp only [fibProd]; rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun ij _ ↦ ?_
      rw [coeff_mk, coeff_mk, Finset.sum_product, Finset.sum_mul_sum]
    · intro ij₁ _ ij₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2; rw [Finset.mem_product, hfib₁, hfib₂] at h1 h2
      exact hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
  have hbase := hasSum_of_fibers (fun p ↦ deg₁ p.1 + deg₂ p.2) (fun p ↦ w₁ p.1 * w₂ p.2)
    fibProd hmem
  rw [hmk] at hbase
  exact hbase.congr_fun hterm

private theorem continuous_expand {p : ℕ} (hp : p ≠ 0) :
    Continuous (expand p hp : R⟦X⟧ → R⟦X⟧) := by
  rw [continuous_iff_continuousAt]; intro f
  rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]; intro d
  simp_rw [coeff_expand]
  by_cases hd : p ∣ d
  · simp_rw [ite_eq_left hd]; exact (WithPiTopology.continuous_coeff R (d / p)).continuousAt
  · simp_rw [ite_eq_right hd]; exact continuousAt_const

/-- Coefficientwise convergence in `R⟦X⟧` of $\sum_{\lambda \in \mathrm{Par}} X^{|\lambda|}
C(w(\lambda))$ to `PowerSeries.mk (fun n ↦ ∑ p : n.Partition, w (ofPartition p))`. -/
theorem hasSum_youngDiagram_card_mul_C (w : YoungDiagram → R) :
    HasSum (fun lam : YoungDiagram ↦ (X : R⟦X⟧) ^ lam.card * C (w lam))
      (PowerSeries.mk fun n ↦ ∑ p : n.Partition, w (ofPartition p)) := by
  have h := hasSum_of_fibers YoungDiagram.card w youngDiagramFinset fun _ _ ↦
    mem_youngDiagramFinset_iff
  have hmk : (PowerSeries.mk fun n ↦ ∑ lam ∈ youngDiagramFinset n, w lam) =
      PowerSeries.mk fun n ↦ ∑ p : n.Partition, w (ofPartition p) := by
    ext n; rw [coeff_mk, coeff_mk, youngDiagramFinset, Finset.sum_map]; rfl
  rwa [hmk] at h

/-- Summability of `lam ↦ (X : R⟦X⟧) ^ lam.card * C (w lam)` over `YoungDiagram`. -/
theorem summable_youngDiagram_card_mul_C (w : YoungDiagram → R) :
    Summable (fun lam : YoungDiagram ↦ (X : R⟦X⟧) ^ lam.card * C (w lam)) :=
  (hasSum_youngDiagram_card_mul_C w).summable

/-- Summability of `lam ↦ (X : R⟦X⟧) ^ lam.card` over `YoungDiagram`. -/
theorem summable_youngDiagram_card : Summable (fun lam : YoungDiagram ↦ (X : R⟦X⟧) ^ lam.card) := by
  simpa using summable_youngDiagram_card_mul_C (fun _ ↦ (1 : R))

/-- Coefficientwise convergence in `R⟦X⟧` of $\sum_{\lambda \in \mathrm{Par}^c_\mu}
X^{|\lambda|} C(w(\lambda))$ to `PowerSeries.mk (fun n ↦ ∑ lam ∈ parCoreFinset c μ n, w lam)`. -/
theorem hasSum_parCore_card_mul_C (c : ℕ) (μ : YoungDiagram) (w : YoungDiagram → R) :
    HasSum (fun lam : {lam : YoungDiagram // IsCCoreOf c lam μ} ↦
        (X : R⟦X⟧) ^ lam.1.card * C (w lam.1))
      (PowerSeries.mk fun n ↦ ∑ lam ∈ parCoreFinset c μ n, w lam) := by
  classical
  let fib (n : ℕ) : Finset {lam : YoungDiagram // IsCCoreOf c lam μ} :=
    (parCoreFinset c μ n).subtype fun lam ↦ IsCCoreOf c lam μ
  have h := hasSum_of_fibers (fun lam ↦ lam.1.card) (fun lam ↦ w lam.1) fib fun n lam ↦ by
    simp only [fib, Finset.mem_subtype, mem_parCoreFinset_iff]
    exact ⟨And.left, fun hc ↦ ⟨hc, lam.2⟩⟩
  have hmk : (PowerSeries.mk fun n ↦ ∑ lam ∈ fib n, w lam.1) =
      PowerSeries.mk fun n ↦ ∑ lam ∈ parCoreFinset c μ n, w lam := by
    ext n; rw [coeff_mk, coeff_mk]
    exact Finset.sum_subtype_of_mem w fun _ hmem ↦ (mem_parCoreFinset_iff.mp hmem).2
  rwa [hmk] at h

/-- Summability of `lam ↦ (X : R⟦X⟧) ^ lam.1.card * C (w lam.1)` over $\mathrm{Par}^c_\mu$. -/
theorem summable_parCore_card_mul_C (c : ℕ) (μ : YoungDiagram) (w : YoungDiagram → R) :
    Summable (fun lam : {lam : YoungDiagram // IsCCoreOf c lam μ} ↦
      (X : R⟦X⟧) ^ lam.1.card * C (w lam.1)) :=
  (hasSum_parCore_card_mul_C c μ w).summable

/-- Summability of `lam ↦ (X : R⟦X⟧) ^ lam.1.card` over $\mathrm{Par}^c_\mu$. -/
theorem summable_parCore_card (c : ℕ) (μ : YoungDiagram) :
    Summable (fun lam : {lam : YoungDiagram // IsCCoreOf c lam μ} ↦
      (X : R⟦X⟧) ^ lam.1.card) := by
  simpa using summable_parCore_card_mul_C c μ (fun _ ↦ (1 : R))

/-- Coefficientwise convergence in `R⟦X⟧` of $\sum_{\lambda \in K_c \cap \mathrm{Par}^c_\mu}
X^{|\lambda|}$. -/
theorem hasSum_isCRestricted_parCore_card (c : ℕ) (μ : YoungDiagram) :
    HasSum (fun lam : {lam : YoungDiagram // IsCRestricted c lam ∧ IsCCoreOf c lam μ} ↦
        (X : R⟦X⟧) ^ lam.1.card)
      (PowerSeries.mk fun n ↦ ∑ lam ∈ parCoreFinset c μ n with IsCRestricted c lam, (1 : R)) := by
  classical
  let fib (n : ℕ) : Finset {lam : YoungDiagram // IsCRestricted c lam ∧ IsCCoreOf c lam μ} :=
    ({lam ∈ parCoreFinset c μ n | IsCRestricted c lam}).subtype
      fun lam ↦ IsCRestricted c lam ∧ IsCCoreOf c lam μ
  have h := hasSum_of_fibers (fun lam ↦ lam.1.card) (fun _ ↦ (1 : R)) fib fun n lam ↦ by
    simp only [fib, Finset.mem_subtype, Finset.mem_filter, mem_parCoreFinset_iff]
    exact ⟨fun ⟨⟨hc, _⟩, _⟩ ↦ hc, fun hc ↦ ⟨⟨hc, lam.2.2⟩, lam.2.1⟩⟩
  have hmk : (PowerSeries.mk fun n ↦ ∑ _ ∈ fib n, (1 : R)) =
      PowerSeries.mk fun n ↦ ∑ lam ∈ parCoreFinset c μ n with IsCRestricted c lam, (1 : R) := by
    ext n; rw [coeff_mk, coeff_mk]
    exact Finset.sum_subtype_of_mem (fun _ ↦ (1 : R)) fun _ hmem ↦
      ⟨(Finset.mem_filter.mp hmem).2, (mem_parCoreFinset_iff.mp (Finset.mem_filter.mp hmem).1).2⟩
  rw [hmk] at h
  exact h.congr_fun fun _ ↦ by rw [map_one, mul_one]

/-- Summability of `lam ↦ (X : R⟦X⟧) ^ lam.1.card` over $K_c \cap \mathrm{Par}^c_\mu$. -/
theorem summable_isCRestricted_parCore_card (c : ℕ) (μ : YoungDiagram) :
    Summable (fun lam : {lam : YoungDiagram // IsCRestricted c lam ∧ IsCCoreOf c lam μ} ↦
      (X : R⟦X⟧) ^ lam.1.card) :=
  (hasSum_isCRestricted_parCore_card c μ).summable

private theorem finite_mul_step {c : ℕ} (hc : 0 < c) (n : ℕ) :
    {m : ℕ | (m + 1) * c ≤ n}.Finite :=
  (Finset.range n).finite_toSet.subset fun m hm ↦ by
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range] at hm ⊢; nlinarith

/-- Multipliability of `m ↦ Ring.inverse (1 - X ^ ((m + 1) * c) * C t)` in `R⟦X⟧` for `0 < c`. -/
theorem multipliable_inverse_one_sub_X_pow_mul_C {c : ℕ} (hc : 0 < c) (t : R) :
    Multipliable (fun m : ℕ ↦ Ring.inverse (1 - (X : R⟦X⟧) ^ ((m + 1) * c) * C t)) := by
  have heq : (fun m : ℕ ↦ Ring.inverse (1 - (X : R⟦X⟧) ^ ((m + 1) * c) * C t)) =
      fun m : ℕ ↦ expand ((m + 1) * c) (Nat.mul_pos m.succ_pos hc).ne'
        (PowerSeries.mk fun k ↦ t ^ k) :=
    funext fun m ↦ inverse_one_sub_X_pow_mul_C (Nat.mul_pos m.succ_pos hc) t
  rw [heq]
  exact PowerSeries.multipliable_expand
    (m := fun m : ℕ ↦ ⟨(m + 1) * c, Nat.mul_pos m.succ_pos hc⟩) (finite_mul_step hc)
    (fun _ ↦ by simp)

/-- Multipliability of `m ↦ Ring.inverse (1 - X ^ (m + 1) * C t)` in `R⟦X⟧`. -/
theorem multipliable_inverse_one_sub_X_pow_step_one_mul_C (t : R) :
    Multipliable (fun m : ℕ ↦ Ring.inverse (1 - (X : R⟦X⟧) ^ (m + 1) * C t)) := by
  simpa using multipliable_inverse_one_sub_X_pow_mul_C Nat.zero_lt_one t

/-- Multipliability of `m ↦ Ring.inverse (1 - X ^ (m + 1))` in `R⟦X⟧`. -/
theorem multipliable_inverse_one_sub_X_pow_step_one :
    Multipliable (fun m : ℕ ↦ Ring.inverse (1 - (X : R⟦X⟧) ^ (m + 1))) := by
  simpa using multipliable_inverse_one_sub_X_pow_step_one_mul_C (1 : R)

/-- Multipliability of `m ↦ Ring.inverse ((1 - X ^ ((m + 1) * c)) ^ k)` in `R⟦X⟧` for `0 < c`. -/
theorem multipliable_inverse_one_sub_X_pow_pow {c : ℕ} (hc : 0 < c) (k : ℕ) :
    Multipliable (fun m : ℕ ↦ Ring.inverse ((1 - (X : R⟦X⟧) ^ ((m + 1) * c)) ^ k)) := by
  have heq : (fun m : ℕ ↦ Ring.inverse ((1 - (X : R⟦X⟧) ^ ((m + 1) * c)) ^ k)) =
      fun m : ℕ ↦ expand ((m + 1) * c) (Nat.mul_pos m.succ_pos hc).ne'
        ((PowerSeries.mk 1 : R⟦X⟧) ^ k) :=
    funext fun m ↦ inverse_one_sub_X_pow_pow (Nat.mul_pos m.succ_pos hc) k
  rw [heq]
  exact PowerSeries.multipliable_expand
    (m := fun m : ℕ ↦ ⟨(m + 1) * c, Nat.mul_pos m.succ_pos hc⟩) (finite_mul_step hc)
    (fun _ ↦ by simp)

end TopologicalGuards

section T2Series
variable {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]

/-- Series bridge lifting finite degree-`n` sums over `parCoreFinset c μ n` to the infinite
partition sum over `{lam : YoungDiagram // lam.IsCCoreOf c μ}` in `R⟦X⟧`. -/
theorem tsum_parCore_card_mul_C (c : ℕ) (μ : YoungDiagram) (w : YoungDiagram → R) :
    (∑' lam : {lam : YoungDiagram // IsCCoreOf c lam μ},
        (X : R⟦X⟧) ^ lam.1.card * C (w lam.1)) =
      PowerSeries.mk fun n ↦ ∑ lam ∈ parCoreFinset c μ n, w lam :=
  (hasSum_parCore_card_mul_C c μ w).tsum_eq

/-- Infinite-product convergence (`HasProd`) of `m ↦ Ring.inverse (1 - X ^ (m + 1) * C t)` in
`R⟦X⟧` over any commutative ring `R` equipped with a Hausdorff topology. -/
theorem hasProd_inverse_one_sub_X_pow_step_one_mul_C (t : R) :
    HasProd (fun m : ℕ ↦ Ring.inverse (1 - (X : R⟦X⟧) ^ (m + 1) * C t))
      (PowerSeries.mk fun n ↦ ∑ p : n.Partition, t ^ (ofPartition p).colLen 0) := by
  have hgen := Nat.Partition.hasProd_genFun (fun _ k ↦ t ^ k)
  have hfac : (fun m : ℕ ↦ (1 : R⟦X⟧) + ∑' j : ℕ, t ^ (j + 1) • (X : R⟦X⟧) ^ ((m + 1) * (j + 1))) =
      fun m : ℕ ↦ Ring.inverse (1 - (X : R⟦X⟧) ^ (m + 1) * C t) := by
    funext m; rw [inverse_one_sub_X_pow_mul_C m.succ_pos t]; ext d
    rw [map_add, (Nat.Partition.summable_genFun_term (fun _ k ↦ t ^ k) m).map_tsum _
      (WithPiTopology.continuous_coeff R d), coeff_expand]
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · simp only [dvd_zero, ↓reduceIte, Nat.zero_div, coeff_mk, pow_zero, coeff_one]
      have h0 : (∑' j : ℕ, coeff 0 (t ^ (j + 1) • (X : R⟦X⟧) ^ ((m + 1) * (j + 1)))) = 0 := by
        have hz : ∀ j : ℕ, coeff 0 (t ^ (j + 1) • (X : R⟦X⟧) ^ ((m + 1) * (j + 1))) = 0 :=
          fun j ↦ by
            rw [coeff_smul, coeff_X_pow, ite_eq_right (Nat.mul_pos m.succ_pos j.succ_pos).ne,
              smul_zero]
        simp_rw [hz, tsum_zero]
      rw [h0, add_zero]
    · rw [coeff_one, ite_eq_right hd_pos.ne', zero_add]
      by_cases hdvd : m + 1 ∣ d
      · rw [ite_eq_left hdvd, coeff_mk]
        obtain ⟨q, rfl⟩ := hdvd
        have hq_pos : 0 < q := by nlinarith
        rw [Nat.mul_div_cancel_left _ m.succ_pos, tsum_eq_single (q - 1)]
        · rw [coeff_smul, coeff_X_pow, Nat.sub_add_cancel hq_pos, ite_eq_left rfl, smul_eq_mul,
            mul_one]
        · intro j hj
          have hne : (m + 1) * q ≠ (m + 1) * (j + 1) := fun h ↦ by
            have := Nat.mul_left_cancel m.succ_pos h; omega
          rw [coeff_smul, coeff_X_pow, ite_eq_right hne, smul_zero]
      · rw [ite_eq_right hdvd]
        have h0 : ∀ j : ℕ, coeff d (t ^ (j + 1) • (X : R⟦X⟧) ^ ((m + 1) * (j + 1))) = 0 :=
          fun j ↦ by
            rw [coeff_smul, coeff_X_pow, ite_eq_right (fun h ↦ hdvd ⟨j + 1, h⟩), smul_zero]
        simp_rw [h0, tsum_zero]
  have hval : Nat.Partition.genFun (fun _ k ↦ t ^ k) =
      PowerSeries.mk fun n ↦ ∑ p : n.Partition, t ^ (ofPartition p).colLen 0 := by
    ext n; rw [Nat.Partition.coeff_genFun, coeff_mk]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finsupp.prod, Multiset.toFinsupp_support]
    have hcnt : (∏ x ∈ p.parts.toFinset, t ^ p.parts.toFinsupp x) =
        ∏ x ∈ p.parts.toFinset, t ^ p.parts.count x := Finset.prod_congr rfl fun _ _ ↦ rfl
    rw [hcnt, Finset.prod_pow_eq_pow_sum, Multiset.toFinset_sum_count_eq, colLen_zero_ofPartition]
  rwa [hfac, hval] at hgen

/-- Infinite-product convergence (`HasProd`) of `m ↦ Ring.inverse (1 - X ^ (m + 1))` to the
partition generating series in `R⟦X⟧` over any commutative ring `R` equipped with a Hausdorff
topology. -/
theorem hasProd_inverse_one_sub_X_pow_step_one :
    HasProd (fun m : ℕ ↦ Ring.inverse (1 - (X : R⟦X⟧) ^ (m + 1)))
      (PowerSeries.mk fun n ↦ ∑ _ : n.Partition, (1 : R)) := by
  simpa using hasProd_inverse_one_sub_X_pow_step_one_mul_C (1 : R)

/-- **Bivariate partition generating function**: over any commutative ring `R` equipped with a
Hausdorff topology and for any `t : R`,
$$\sum_{\lambda \in \mathrm{Par}} q^{|\lambda|} t^{\ell(\lambda)} =
  \prod_{m \ge 1} \frac{1}{1 - q^m t}$$
in `R⟦X⟧` (`q = X`). -/
theorem tsum_youngDiagram_card_colLen (t : R) :
    (∑' lam : YoungDiagram, (X : R⟦X⟧) ^ lam.card * C (t ^ lam.colLen 0)) =
      ∏' m : ℕ, Ring.inverse (1 - (X : R⟦X⟧) ^ (m + 1) * C t) :=
  (hasSum_youngDiagram_card_mul_C (fun lam ↦ t ^ lam.colLen 0)).tsum_eq.trans
    (hasProd_inverse_one_sub_X_pow_step_one_mul_C t).tprod_eq.symm

/-- **Euler's partition generating function**: over any commutative ring `R` equipped with a
Hausdorff topology,
$$\sum_{\lambda \in \mathrm{Par}} q^{|\lambda|} = \prod_{m \ge 1} \frac{1}{1 - q^m}$$
in `R⟦X⟧` (`q = X`). -/
theorem tsum_youngDiagram_card :
    (∑' lam : YoungDiagram, (X : R⟦X⟧) ^ lam.card) =
      ∏' m : ℕ, Ring.inverse (1 - (X : R⟦X⟧) ^ (m + 1)) := by
  simpa using tsum_youngDiagram_card_colLen (1 : R)

private theorem hasProd_inverse_rescaled_mul_C {c : ℕ} (hc : 0 < c) (t : R) :
    HasProd (fun m : ℕ ↦ Ring.inverse (1 - (X : R⟦X⟧) ^ ((m + 1) * c) * C t))
      (expand c hc.ne'
        (PowerSeries.mk fun n ↦ ∑ p : n.Partition, t ^ (ofPartition p).colLen 0)) := by
  have hmap := (hasProd_inverse_one_sub_X_pow_step_one_mul_C t).map
    (expand c hc.ne').toMonoidHom (continuous_expand hc.ne')
  have hfac : (expand c hc.ne').toMonoidHom ∘
      (fun m : ℕ ↦ Ring.inverse (1 - (X : R⟦X⟧) ^ (m + 1) * C t)) =
      fun m : ℕ ↦ Ring.inverse (1 - (X : R⟦X⟧) ^ ((m + 1) * c) * C t) := by
    funext m
    change expand c hc.ne' (Ring.inverse (1 - (X : R⟦X⟧) ^ (m + 1) * C t)) = _
    have hu := isUnit_one_sub_X_pow_mul_C m.succ_pos t
    have h0 := congrArg (expand c hc.ne') (Ring.inverse_mul_cancel _ hu)
    simp only [map_mul, map_sub, map_one, map_pow, expand_X, expand_C, ← pow_mul, mul_comm c] at h0
    have hu' := isUnit_one_sub_X_pow_mul_C (Nat.mul_pos m.succ_pos hc) t
    exact (hu'.mul_right_cancel ((Ring.inverse_mul_cancel _ hu').trans h0.symm)).symm
  rwa [hfac] at hmap

end T2Series

section TopologicalRingSeries
variable {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] [IsTopologicalRing R]

private theorem hasProd_inverse_one_sub_X_pow_pow {c : ℕ} (hc : 0 < c) (k : ℕ) :
    HasProd (fun m : ℕ ↦ Ring.inverse ((1 - (X : R⟦X⟧) ^ ((m + 1) * c)) ^ k))
      ((expand c hc.ne' (PowerSeries.mk fun n ↦ ∑ _ : n.Partition, (1 : R))) ^ k) := by
  have h1 : HasProd (fun m : ℕ ↦ Ring.inverse (1 - (X : R⟦X⟧) ^ ((m + 1) * c)))
      (expand c hc.ne' (PowerSeries.mk fun n ↦ ∑ _ : n.Partition, (1 : R))) := by
    simpa using hasProd_inverse_rescaled_mul_C hc (1 : R)
  have hpow : HasProd (fun m : ℕ ↦ (Ring.inverse (1 - (X : R⟦X⟧) ^ ((m + 1) * c))) ^ k)
      ((expand c hc.ne' (PowerSeries.mk fun n ↦ ∑ _ : n.Partition, (1 : R))) ^ k) := by
    induction k with
    | zero => simp
    | succ r ihr => simpa [pow_succ] using ihr.mul h1
  have hfac : (fun m : ℕ ↦ (Ring.inverse (1 - (X : R⟦X⟧) ^ ((m + 1) * c))) ^ k) =
      fun m : ℕ ↦ Ring.inverse ((1 - (X : R⟦X⟧) ^ ((m + 1) * c)) ^ k) :=
    funext fun m ↦ (ringInverse_pow (isUnit_one_sub_X_pow (Nat.mul_pos m.succ_pos hc)) k).symm
  rwa [hfac] at hpow

/-- **Generating function for partitions with fixed $c$-core**: over any Hausdorff topological
commutative ring `R`, for `0 < c` and a $c$-core `μ`,
$$\sum_{\lambda \in \mathrm{Par}^c_\mu} q^{|\lambda|} =
  q^{|\mu|} \prod_{m \ge 1} \frac{1}{(1 - q^{m c})^c}$$
in `R⟦X⟧` (`q = X`). -/
theorem tsum_parCore_card {c : ℕ} (hc : 0 < c) {μ : YoungDiagram} (hμ : μ.IsCore c) :
    (∑' lam : {lam : YoungDiagram // IsCCoreOf c lam μ}, (X : R⟦X⟧) ^ lam.1.card) =
      (X : R⟦X⟧) ^ μ.card *
        ∏' m : ℕ, Ring.inverse ((1 - (X : R⟦X⟧) ^ ((m + 1) * c)) ^ c) := by
  obtain ⟨fibC, hfibC, hmkC⟩ := exists_fib_fin_tuple_rescaled_card (R := R) hc c
  have htuple := hasSum_of_fibers (fun q : Fin c → YoungDiagram ↦ ∑ i : Fin c, c * (q i).card)
    (fun _ ↦ (1 : R)) fibC hfibC
  rw [hmkC] at htuple
  have hshift := ((cQuotientEquiv hc μ hμ).hasSum_iff.mpr htuple).mul_left ((X : R⟦X⟧) ^ μ.card)
  have hshift' : HasSum (fun lam : {lam : YoungDiagram // IsCCoreOf c lam μ} ↦
        (X : R⟦X⟧) ^ lam.1.card)
      ((X : R⟦X⟧) ^ μ.card *
        (expand c hc.ne' (PowerSeries.mk fun n ↦ ∑ _ : n.Partition, (1 : R))) ^ c) :=
    hshift.congr_fun fun lam ↦ by
      dsimp only [Function.comp_apply]
      rw [map_one, mul_one, ← pow_add, cQuotientEquiv_apply, ← Finset.mul_sum,
        ← card_eq_card_core_add_mul_sum_cQuotient hc lam.2]
  rw [hshift'.tsum_eq, (hasProd_inverse_one_sub_X_pow_pow (R := R) hc c).tprod_eq]

/-- **Generating function for $c$-restricted partitions with fixed $c$-core**: over any Hausdorff
topological commutative ring `R`, for `0 < c` and a $c$-core `μ`,
$$\sum_{\lambda \in K_c \cap \mathrm{Par}^c_\mu} q^{|\lambda|} =
  q^{|\mu|} \prod_{m \ge 1} \frac{1}{(1 - q^{m c})^{c - 1}}$$
in `R⟦X⟧` (`q = X`). -/
theorem tsum_isCRestricted_parCore_card {c : ℕ} (hc : 0 < c) {μ : YoungDiagram}
    (hμ : μ.IsCore c) :
    (∑' lam : {lam : YoungDiagram // IsCRestricted c lam ∧ IsCCoreOf c lam μ},
        (X : R⟦X⟧) ^ lam.1.card) =
      (X : R⟦X⟧) ^ μ.card *
        ∏' m : ℕ, Ring.inverse ((1 - (X : R⟦X⟧) ^ ((m + 1) * c)) ^ (c - 1)) := by
  classical
  let fibK (n : ℕ) : Finset {ν : YoungDiagram // IsCRestricted c ν ∧ IsCCoreOf c ν μ} :=
    ({ν ∈ parCoreFinset c μ n | IsCRestricted c ν}).subtype
      fun ν ↦ IsCRestricted c ν ∧ IsCCoreOf c ν μ
  have hfibK : ∀ n ν, ν ∈ fibK n ↔ ν.1.card = n := fun n ν ↦ by
    simp only [fibK, Finset.mem_subtype, Finset.mem_filter, mem_parCoreFinset_iff]
    exact ⟨fun ⟨⟨hcard, _⟩, _⟩ ↦ hcard, fun hcard ↦ ⟨⟨hcard, ν.2.2⟩, ν.2.1⟩⟩
  have hprod := hasSum_fibers_mul (R := R)
    (w₁ := fun _ : YoungDiagram ↦ (1 : R)) (fun _ _ ↦ mem_rescaledYoungFinset_iff hc)
    (w₂ := fun _ ↦ (1 : R)) hfibK
  rw [mk_rescaledYoungFinset_eq_expand hc (fun _ ↦ (1 : R))] at hprod
  have hprod' : HasSum (fun lam : {lam : YoungDiagram // IsCCoreOf c lam μ} ↦
        (X : R⟦X⟧) ^ lam.1.card)
      (expand c hc.ne' (PowerSeries.mk fun n ↦ ∑ _ : n.Partition, (1 : R)) *
        PowerSeries.mk fun n ↦ ∑ _ ∈ fibK n, (1 : R)) :=
    ((glaisherMapGcCore hc μ).hasSum_iff.mpr hprod).congr_fun fun lam ↦ by
      dsimp only [Function.comp_apply]
      rw [map_one, mul_one, mul_one, ← pow_add, glaisherMapGcCore_apply_fst,
        glaisherMapGcCore_apply_snd_coe, ← card_eq_mul_card_glaisherMapGc_fst_add_snd hc lam.1]
  set P : R⟦X⟧ := expand c hc.ne' (PowerSeries.mk fun n ↦ ∑ _ : n.Partition, (1 : R))
  set K : R⟦X⟧ := PowerSeries.mk fun n ↦ ∑ _ ∈ fibK n, (1 : R)
  have hK_tsum : (∑' ν : {ν : YoungDiagram // IsCRestricted c ν ∧ IsCCoreOf c ν μ},
      (X : R⟦X⟧) ^ ν.1.card) = K := by
    have hsumK := (hasSum_of_fibers (fun ν ↦ ν.1.card) (fun _ ↦ (1 : R)) fibK hfibK).congr_fun
      fun _ ↦ by rw [map_one, mul_one]
    exact hsumK.tsum_eq
  have hP_unit : IsUnit P := by
    refine PowerSeries.isUnit_iff_constantCoeff.mpr ?_
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_expand, ite_eq_left (dvd_zero c), Nat.zero_div,
      coeff_mk]
    simp
  have hPc : P ^ c = P ^ (c - 1) * P := by
    rw [← pow_succ, Nat.sub_add_cancel hc]
  have heq_mul : P * K = P * ((X : R⟦X⟧) ^ μ.card * P ^ (c - 1)) := by
    rw [← hprod'.tsum_eq, tsum_parCore_card hc hμ,
      (hasProd_inverse_one_sub_X_pow_pow (R := R) hc c).tprod_eq,
      show expand c hc.ne' (PowerSeries.mk fun n ↦ ∑ _ : n.Partition, (1 : R)) = P from rfl, hPc]
    ring
  rw [hK_tsum, hP_unit.mul_left_cancel heq_mul,
    (hasProd_inverse_one_sub_X_pow_pow (R := R) hc (c - 1)).tprod_eq]

/-- **Base-case generating function for $\lambda^{c*}_\square$ over $\mathrm{Par}^c_\mu$**: over
any Hausdorff topological commutative ring `R`, for `0 < c`, a $c$-core `μ`, and any `t : R`,
$$\sum_{\lambda \in \mathrm{Par}^c_\mu} q^{|\lambda|} t^{\lambda^{c*}_\square} =
  q^{|\mu|} \prod_{i \ge 1} \frac{1}{(1 - q^{i c})^{c - 1}}
  \prod_{j \ge 1} \frac{1}{1 - q^{j c} t}$$
in `R⟦X⟧` (`q = X`). -/
theorem tsum_parCore_card_divCParts {c : ℕ} (hc : 0 < c) {μ : YoungDiagram} (hμ : μ.IsCore c)
    (t : R) :
    (∑' lam : {lam : YoungDiagram // IsCCoreOf c lam μ},
        (X : R⟦X⟧) ^ lam.1.card * C (t ^ (divCParts c lam.1))) =
      (X : R⟦X⟧) ^ μ.card *
        (∏' i : ℕ, Ring.inverse ((1 - (X : R⟦X⟧) ^ ((i + 1) * c)) ^ (c - 1))) *
        (∏' j : ℕ, Ring.inverse (1 - (X : R⟦X⟧) ^ ((j + 1) * c) * C t)) := by
  classical
  let fibK (n : ℕ) : Finset {ν : YoungDiagram // IsCRestricted c ν ∧ IsCCoreOf c ν μ} :=
    ({ν ∈ parCoreFinset c μ n | IsCRestricted c ν}).subtype
      fun ν ↦ IsCRestricted c ν ∧ IsCCoreOf c ν μ
  have hfibK : ∀ n ν, ν ∈ fibK n ↔ ν.1.card = n := fun n ν ↦ by
    simp only [fibK, Finset.mem_subtype, Finset.mem_filter, mem_parCoreFinset_iff]
    exact ⟨fun ⟨⟨hcard, _⟩, _⟩ ↦ hcard, fun hcard ↦ ⟨⟨hcard, ν.2.2⟩, ν.2.1⟩⟩
  have hprod := hasSum_fibers_mul (R := R)
    (w₁ := fun ξ : YoungDiagram ↦ t ^ ξ.colLen 0) (fun _ _ ↦ mem_rescaledYoungFinset_iff hc)
    (w₂ := fun _ ↦ (1 : R)) hfibK
  rw [mk_rescaledYoungFinset_eq_expand hc (fun ξ ↦ t ^ ξ.colLen 0)] at hprod
  have hprod' : HasSum (fun lam : {lam : YoungDiagram // IsCCoreOf c lam μ} ↦
        (X : R⟦X⟧) ^ lam.1.card * C (t ^ (divCParts c lam.1)))
      (expand c hc.ne' (PowerSeries.mk fun n ↦ ∑ p : n.Partition, t ^ (ofPartition p).colLen 0) *
        PowerSeries.mk fun n ↦ ∑ _ ∈ fibK n, (1 : R)) :=
    ((glaisherMapGcCore hc μ).hasSum_iff.mpr hprod).congr_fun fun lam ↦ by
      dsimp only [Function.comp_apply]
      rw [map_one, mul_one, mul_right_comm _ (C _), ← pow_add, glaisherMapGcCore_apply_fst,
        glaisherMapGcCore_apply_snd_coe, ← card_eq_mul_card_glaisherMapGc_fst_add_snd hc lam.1,
        ← divCParts_eq_colLen_glaisherMapGc_fst hc lam.1]
  have hK_eq : (PowerSeries.mk fun n ↦ ∑ _ ∈ fibK n, (1 : R)) =
      (X : R⟦X⟧) ^ μ.card *
        ∏' i : ℕ, Ring.inverse ((1 - (X : R⟦X⟧) ^ ((i + 1) * c)) ^ (c - 1)) := by
    have hsumK := (hasSum_of_fibers (fun ν ↦ ν.1.card) (fun _ ↦ (1 : R)) fibK hfibK).congr_fun
      fun _ ↦ by rw [map_one, mul_one]
    exact hsumK.tsum_eq.symm.trans (tsum_isCRestricted_parCore_card hc hμ)
  rw [hprod'.tsum_eq, hK_eq, ← (hasProd_inverse_rescaled_mul_C hc t).tprod_eq, mul_comm]

end TopologicalRingSeries

end Papers.arxiv_2208_09310
end
