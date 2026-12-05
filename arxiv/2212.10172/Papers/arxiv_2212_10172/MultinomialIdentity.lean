module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaul Zemel, "On Higher Partial Derivatives
   of Implicit Functions and their Combinatorics", arXiv:2212.10172,
   https://arxiv.org/abs/2212.10172. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_10172.PartitionIndex
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multinomial Identities, Algebraic Expansion, and Hardy's Collapsing Factorization

This module formalizes the Section 4 combinatorial and algebraic identities from Shaul Zemel's
paper "On Higher Partial Derivatives of Implicit Functions and their Combinatorics"
(`arXiv:2212.10172v1`):

- **Proposition 19** (`prop_sumZgamma`, `prop_sumZgamma_partMult`): the multinomial box-grouping
  sum over `ZSet s` evaluates to `multinomialMulti (g - 1) s1`.
- **Algebraic Lemma 18 & Theorem 17** (`formalDelta`, `lemma_expDeltaJfyr_alg`,
  `theorem_claselts_alg`): the formal multinomial expansion of the `Delta`-expression from
  Theorem 14 into `BgSet I g` and `ZSet γ`, together with the reduction to the classical
  coefficients `clasCoeff γ`.
- **Remark 20** (`fundamentalCombCoeff`, `collapsingFactor`, `rmk_hardy_combCoeff_factorization`,
  `rmk_hardy_clasCoeff_factorization`, `rmk_hardy_set_case`): Hardy's factorization of `C_α` and
  `D_γ` into their fundamental part and collapsing partition factor, and the reduction when `I` is
  a set.

All proofs use standard Lean axioms only.
-/

namespace Papers.arxiv_2212_10172

open scoped BigOperators
open Finset MultiIndex

public section

/-! ### Finsupp Sum and Histogram Fiber Counting Helpers -/

private theorem finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finsupp.add_apply, ih, Finset.sum_insert hi]

private theorem finsupp_sum_finset_sum {ι α M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (s : Finset ι) (f : ι → α →₀ M) (g : α → M → N)
    (hg0 : ∀ a, g a 0 = 0) (hgadd : ∀ a x y, g a (x + y) = g a x + g a y) :
    (∑ i ∈ s, f i).sum g = ∑ i ∈ s, (f i).sum g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finsupp.sum_add_index' hg0 hgadd, ih, Finset.sum_insert hi]

private noncomputable def tupleHist {α : Type*} {c : ℕ} (K : Fin c → α) : α →₀ ℕ :=
  ∑ r : Fin c, Finsupp.single (K r) 1

private theorem tupleHist_apply {α : Type*} {c : ℕ} (K : Fin c → α) (a : α) :
    tupleHist K a = ∑ r : Fin c, (Finsupp.single (K r) 1 : α →₀ ℕ) a :=
  finsupp_finset_sum_apply Finset.univ (fun r ↦ Finsupp.single (K r) 1) a

private theorem tupleHist_sum {α : Type*} {c : ℕ} (K : Fin c → α) :
    ((tupleHist K).sum fun _ v ↦ v) = c := by
  rw [tupleHist, finsupp_sum_finset_sum Finset.univ _ _ (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  simp

private theorem tupleHist_support_subset {α : Type*} {c : ℕ} {S : Finset α}
    {K : Fin c → α} (hK : ∀ r, K r ∈ S) : (tupleHist K).support ⊆ S := by
  intro a ha
  have hne : (tupleHist K) a ≠ 0 := Finsupp.mem_support_iff.mp ha
  rw [tupleHist_apply] at hne
  obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  by_cases har : K r = a
  · rw [← har]; exact hK r
  · exact absurd (Finsupp.single_eq_of_ne (Ne.symm har)) hr

private theorem mem_support_tupleHist {α : Type*} {c : ℕ} (K : Fin c → α) (r : Fin c) :
    K r ∈ (tupleHist K).support := by
  rw [Finsupp.mem_support_iff, tupleHist_apply]
  have h := Finset.single_le_sum
    (f := fun x : Fin c ↦ (Finsupp.single (K x) 1 : α →₀ ℕ) (K r))
    (fun _ _ ↦ Nat.zero_le _) (mem_univ r)
  simp only [Finsupp.single_eq_same] at h
  omega

private theorem tupleHist_prod_eq {α : Type*} {c : ℕ} (K : Fin c → α) (w : α → ℝ) :
    ∏ r : Fin c, w (K r) = ∏ a ∈ (tupleHist K).support, w a ^ (tupleHist K a) := by
  classical
  have h : ∀ (s : Finset (Fin c)),
      let q : α →₀ ℕ := ∑ r ∈ s, Finsupp.single (K r) 1
      ∏ r ∈ s, w (K r) = q.prod fun a v ↦ w a ^ v := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert r s hr ih =>
      dsimp only at ih ⊢
      set q₀ : α →₀ ℕ := ∑ x ∈ s, Finsupp.single (K x) 1
      rw [Finset.prod_insert hr, ih, Finset.sum_insert hr]
      have hprod := Finsupp.prod_add_index' (f := Finsupp.single (K r) 1) (g := q₀)
        (h := fun a v ↦ w a ^ v) (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)
      have hsingle : (Finsupp.single (K r) 1).prod (fun a v ↦ w a ^ v) = w (K r) := by
        rw [Finsupp.prod_single_index (h := fun a v ↦ w a ^ v) (pow_zero _), pow_one]
      rw [hprod, hsingle]
  simpa [tupleHist, Finsupp.prod] using h Finset.univ

private theorem tupleHist_succ {α : Type*} {c : ℕ} (K : Fin (c + 1) → α) :
    tupleHist K = tupleHist (Fin.init K) + Finsupp.single (K (Fin.last c)) 1 := by
  rw [tupleHist, Fin.sum_univ_castSucc]
  rfl

private theorem finite_hist_bounded {α : Type*} (S : Finset α) (c : ℕ) :
    Finite {q : α →₀ ℕ // q.support ⊆ S ∧ (q.sum fun _ v ↦ v) = c} := by
  let f : {q : α →₀ ℕ // q.support ⊆ S ∧ (q.sum fun _ v ↦ v) = c} → (S → Fin (c + 1)) :=
    fun q x ↦ ⟨q.1 x.1, by
      by_cases hx : x.1 ∈ q.1.support
      · have hle : q.1 x.1 ≤ q.1.sum fun _ v ↦ v := by
          rw [Finsupp.sum]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hx
        rw [q.2.2] at hle; omega
      · rw [Finsupp.notMem_support_iff.mp hx]; omega⟩
  exact Finite.of_injective f fun q₁ q₂ h ↦ Subtype.ext <| Finsupp.ext fun a ↦ by
    by_cases ha : a ∈ S
    · exact congrArg Fin.val (congrFun h ⟨a, ha⟩)
    · rw [Finsupp.notMem_support_iff.mp fun hm ↦ ha (q₁.2.1 hm),
          Finsupp.notMem_support_iff.mp fun hm ↦ ha (q₂.2.1 hm)]

private theorem finite_tuple_pred {α : Type*} (S : Finset α) (c : ℕ) (P : (Fin c → α) → Prop) :
    Finite {K : Fin c → α // (∀ r, K r ∈ S) ∧ P K} :=
  Finite.of_injective (fun K r ↦ (⟨K.1 r, K.2.1 r⟩ : S)) fun _ _ h ↦
    Subtype.ext (funext fun r ↦ congrArg (Subtype.val : S → α) (congrFun h r))

private theorem finite_hist_pred {α : Type*} (S : Finset α) (c : ℕ) (P : (α →₀ ℕ) → Prop) :
    Finite {q : α →₀ ℕ // q.support ⊆ S ∧ (q.sum fun _ v ↦ v) = c ∧ P q} :=
  have _ := finite_hist_bounded S c
  Finite.of_injective (fun q ↦ (⟨q.1, q.2.1, q.2.2.1⟩ :
    {q : α →₀ ℕ // q.support ⊆ S ∧ (q.sum fun _ v ↦ v) = c})) fun _ _ h ↦
    Subtype.ext (congrArg
      (Subtype.val : {q : α →₀ ℕ // q.support ⊆ S ∧ (q.sum fun _ v ↦ v) = c} → α →₀ ℕ) h)

private theorem finite_tupleHist_fiber {α : Type*} (c : ℕ) (q : α →₀ ℕ) :
    Finite {K : Fin c → α // tupleHist K = q} :=
  Finite.of_injective
    (fun K r ↦ (⟨K.1 r, by have h := mem_support_tupleHist K.1 r; rwa [K.2] at h⟩ : q.support))
    fun _ _ h ↦ Subtype.ext (funext fun r ↦ congrArg (Subtype.val : q.support → α) (congrFun h r))

private theorem card_tupleHist_fiber_mul {α : Type*} (c : ℕ) (q : α →₀ ℕ)
    (hq : (q.sum fun _ v ↦ v) = c) [Fintype {K : Fin c → α // tupleHist K = q}] :
    Fintype.card {K : Fin c → α // tupleHist K = q} * (∏ a ∈ q.support, (q a).factorial) =
      c.factorial := by
  classical
  induction c generalizing q with
  | zero =>
    have hq0 : q = 0 := Finsupp.ext fun a ↦ by
      by_contra ha
      have hne : q a ≠ 0 := by simpa using ha
      have hle : q a ≤ q.sum fun _ v ↦ v := by
        rw [Finsupp.sum]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hne)
      rw [hq] at hle; omega
    subst hq0
    have _ : Unique {K : Fin 0 → α // tupleHist K = 0} :=
      ⟨⟨⟨Fin.elim0, by simp [tupleHist]⟩⟩, fun K ↦ Subtype.ext (funext fun r ↦ Fin.elim0 r)⟩
    simp [Fintype.card_unique]
  | succ c ih =>
    have _ : ∀ a : q.support, Fintype {K' : Fin c → α // tupleHist K' = q - Finsupp.single a.1 1} :=
      fun a ↦ have _ := finite_tupleHist_fiber c (q - Finsupp.single a.1 1); Fintype.ofFinite _
    let dec : {K : Fin (c + 1) → α // tupleHist K = q} ≃
        Σ a : q.support, {K' : Fin c → α // tupleHist K' = q - Finsupp.single a.1 1} :=
      { toFun := fun K ↦
          ⟨⟨K.1 (Fin.last c), by have h := mem_support_tupleHist K.1 (Fin.last c); rwa [K.2] at h⟩,
           ⟨Fin.init K.1, Finsupp.ext fun x ↦ by
             have h := congrFun (congrArg DFunLike.coe K.2) x
             rw [tupleHist_succ, Finsupp.add_apply] at h
             simp only [Finsupp.tsub_apply]; omega⟩⟩
        invFun := fun p ↦
          ⟨Fin.snoc (α := fun _ ↦ α) p.2.1 p.1.1, by
            rw [tupleHist_succ, Fin.init_snoc, Fin.snoc_last, p.2.2]
            ext x
            by_cases hx : x = p.1.1
            · rw [hx]
              have hpos : 1 ≤ q p.1.1 :=
                Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp p.1.2)
              simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
            · simp [hx]⟩
        left_inv := fun K ↦ Subtype.ext (Fin.snoc_init_self K.1)
        right_inv := fun p ↦ by
          rcases p with ⟨⟨a, ha⟩, ⟨K', hK'⟩⟩
          have hlast : Fin.snoc (α := fun _ ↦ α) K' a (Fin.last c) = a :=
            Fin.snoc_last (α := fun _ ↦ α) a K'
          have hinit : Fin.init (Fin.snoc (α := fun _ ↦ α) K' a) = K' :=
            Fin.init_snoc (α := fun _ ↦ α) a K'
          refine Sigma.ext (Subtype.ext hlast) ?_
          exact (Subtype.heq_iff_coe_eq fun _ ↦ by dsimp only; rw [hlast]).mpr hinit }
    rw [Fintype.card_congr dec, Fintype.card_sigma, Finset.sum_mul]
    have hterm : ∀ a : q.support,
        Fintype.card {K' : Fin c → α // tupleHist K' = q - Finsupp.single a.1 1} *
            (∏ x ∈ q.support, (q x).factorial) =
          q a.1 * c.factorial := by
      intro a
      set q' : α →₀ ℕ := q - Finsupp.single a.1 1
      have hqa : 1 ≤ q a.1 := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp a.2)
      have hq_eq : q' + Finsupp.single a.1 1 = q := Finsupp.ext fun x ↦ by
        by_cases hx : x = a.1
        · rw [hx]; simp only [q', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        · simp [q', hx]
      have hq'_sum : (q'.sum fun _ v ↦ v) = c := by
        have := congrArg (fun m : α →₀ ℕ ↦ m.sum fun _ v ↦ v) hq_eq
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl, hq] at this
        omega
      have hfac_split :
          ∏ x ∈ q.support, (q x).factorial = q a.1 * ∏ x ∈ q'.support, (q' x).factorial := by
        have hsub : q'.support ⊆ q.support := fun x hx ↦ by
          have hx' : q' x ≠ 0 := Finsupp.mem_support_iff.mp hx
          have hle : q' x ≤ q x := by simp only [q', Finsupp.tsub_apply]; exact Nat.sub_le _ _
          exact Finsupp.mem_support_iff.mpr (by omega)
        have hprod_eq : ∏ x ∈ q'.support, (q' x).factorial = ∏ x ∈ q.support, (q' x).factorial :=
          Finset.prod_subset hsub fun x _ hx' ↦ by
            rw [Finsupp.notMem_support_iff.mp hx', Nat.factorial_zero]
        rw [hprod_eq, ← Finset.mul_prod_erase q.support _ a.2,
          ← Finset.mul_prod_erase q.support _ a.2, ← mul_assoc]
        congr 1
        · have hqa_sub : q' a.1 = q a.1 - 1 := by simp [q']
          rw [hqa_sub]; exact (Nat.mul_factorial_pred (by omega : q a.1 ≠ 0)).symm
        · refine Finset.prod_congr rfl fun x hx ↦ ?_
          simp [q', Finset.ne_of_mem_erase hx]
      rw [hfac_split, show Fintype.card {K' : Fin c → α // tupleHist K' = q'} *
          (q a.1 * ∏ x ∈ q'.support, (q' x).factorial) =
        q a.1 * (Fintype.card {K' : Fin c → α // tupleHist K' = q'} *
          ∏ x ∈ q'.support, (q' x).factorial) by ring, ih q' hq'_sum]
    rw [Finset.sum_congr rfl fun a _ ↦ hterm a, ← Finset.sum_mul, Finset.univ_eq_attach,
      Finset.sum_attach q.support (fun a ↦ q a)]
    have hq' : ∑ a ∈ q.support, q a = c + 1 := by simpa [Finsupp.sum] using hq
    rw [hq', Nat.factorial_succ]

private theorem sum_tuple_eq_sum_hist {α : Type*} (S : Finset α) (c : ℕ)
    (P : (α →₀ ℕ) → Prop) (w : α → ℝ)
    [Fintype {K : Fin c → α // (∀ r, K r ∈ S) ∧ P (tupleHist K)}]
    [Fintype {q : α →₀ ℕ // q.support ⊆ S ∧ (q.sum fun _ v ↦ v) = c ∧ P q}] :
    ∑ K : {K : Fin c → α // (∀ r, K r ∈ S) ∧ P (tupleHist K)}, ∏ r : Fin c, w (K.1 r) =
      ∑ q : {q : α →₀ ℕ // q.support ⊆ S ∧ (q.sum fun _ v ↦ v) = c ∧ P q},
        (c.factorial : ℝ) * ∏ a ∈ q.1.support, (w a ^ (q.1 a) / ((q.1 a).factorial : ℝ)) := by
  classical
  have _ : ∀ q : {q : α →₀ ℕ // q.support ⊆ S ∧ (q.sum fun _ v ↦ v) = c ∧ P q},
      Fintype {K : Fin c → α // tupleHist K = q.1} :=
    fun q ↦ have _ := finite_tupleHist_fiber c q.1; Fintype.ofFinite _
  let e : {K : Fin c → α // (∀ r, K r ∈ S) ∧ P (tupleHist K)} ≃
      Σ q : {q : α →₀ ℕ // q.support ⊆ S ∧ (q.sum fun _ v ↦ v) = c ∧ P q},
        {K : Fin c → α // tupleHist K = q.1} :=
    { toFun := fun K ↦
        ⟨⟨tupleHist K.1, tupleHist_support_subset K.2.1, tupleHist_sum K.1, K.2.2⟩, ⟨K.1, rfl⟩⟩
      invFun := fun p ↦
        ⟨p.2.1, ⟨fun r ↦ p.1.2.1 (by have h := mem_support_tupleHist p.2.1 r; rwa [p.2.2] at h),
          by rw [p.2.2]; exact p.1.2.2.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ by
        rcases p with ⟨⟨q, _, _, _⟩, ⟨K, hK⟩⟩; dsimp only at hK ⊢; subst hK; rfl }
  have h1 :
      (∑ K : {K : Fin c → α // (∀ r, K r ∈ S) ∧ P (tupleHist K)}, ∏ r : Fin c, w (K.1 r)) =
        ∑ p : Σ q : {q : α →₀ ℕ // q.support ⊆ S ∧ (q.sum fun _ v ↦ v) = c ∧ P q},
            {K : Fin c → α // tupleHist K = q.1}, ∏ r : Fin c, w (p.2.1 r) :=
    Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  rw [h1, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hconst : ∀ K : {K : Fin c → α // tupleHist K = q.1},
      ∏ r : Fin c, w (K.1 r) = ∏ a ∈ q.1.support, w a ^ (q.1 a) := fun K ↦ by
    rw [tupleHist_prod_eq, K.2]
  rw [Finset.sum_congr rfl fun K _ ↦ hconst K, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard :
      (Fintype.card {K : Fin c → α // tupleHist K = q.1} : ℝ) *
          (∏ a ∈ q.1.support, ((q.1 a).factorial : ℝ)) = (c.factorial : ℝ) := by
    exact_mod_cast card_tupleHist_fiber_mul c q.1 q.2.2.1
  have hden_ne : (∏ a ∈ q.1.support, ((q.1 a).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [Finset.prod_div_distrib, mul_div_assoc', eq_div_iff hden_ne]
  calc (Fintype.card {K : Fin c → α // tupleHist K = q.1} : ℝ) *
          (∏ a ∈ q.1.support, w a ^ q.1 a) * (∏ a ∈ q.1.support, ((q.1 a).factorial : ℝ))
      = ((Fintype.card {K : Fin c → α // tupleHist K = q.1} : ℝ) *
          (∏ a ∈ q.1.support, ((q.1 a).factorial : ℝ))) * (∏ a ∈ q.1.support, w a ^ q.1 a) := by
        ring
    _ = (c.factorial : ℝ) * ∏ a ∈ q.1.support, w a ^ q.1 a := by rw [hcard]

private theorem finset_sum_pow_eq_sum_hist {α : Type*} (S : Finset α) (c : ℕ) (w : α → ℝ)
    [Fintype {q : α →₀ ℕ // q.support ⊆ S ∧ (q.sum fun _ v ↦ v) = c}] :
    (∑ a ∈ S, w a) ^ c =
      ∑ q : {q : α →₀ ℕ // q.support ⊆ S ∧ (q.sum fun _ v ↦ v) = c},
        (c.factorial : ℝ) * ∏ a ∈ q.1.support, (w a ^ (q.1 a) / ((q.1 a).factorial : ℝ)) := by
  classical
  have _ : Fintype {K : Fin c → α // (∀ r, K r ∈ S) ∧ True} :=
    have _ := finite_tuple_pred S c (fun _ ↦ True); Fintype.ofFinite _
  have _ : Fintype {q : α →₀ ℕ // q.support ⊆ S ∧ (q.sum fun _ v ↦ v) = c ∧ True} :=
    have _ := finite_hist_pred S c (fun _ ↦ True); Fintype.ofFinite _
  have hpow : (∑ a ∈ S, w a) ^ c = ∑ f : Fin c → S, ∏ r : Fin c, w (f r).1 := by
    rw [← Finset.sum_attach S w, ← Finset.univ_eq_attach, Fintype.sum_pow]
  rw [hpow]
  let eL : (Fin c → S) ≃ {K : Fin c → α // (∀ r, K r ∈ S) ∧ True} :=
    ⟨fun f ↦ ⟨fun r ↦ (f r).1, fun r ↦ (f r).2, trivial⟩,
     fun K r ↦ ⟨K.1 r, K.2.1 r⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eR : {q : α →₀ ℕ // q.support ⊆ S ∧ (q.sum fun _ v ↦ v) = c ∧ True} ≃
      {q : α →₀ ℕ // q.support ⊆ S ∧ (q.sum fun _ v ↦ v) = c} :=
    ⟨fun q ↦ ⟨q.1, q.2.1, q.2.2.1⟩, fun q ↦ ⟨q.1, q.2.1, q.2.2, trivial⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  calc (∑ f : Fin c → S, ∏ r : Fin c, w (f r).1)
      = ∑ K : {K : Fin c → α // (∀ r, K r ∈ S) ∧ True}, ∏ r : Fin c, w (K.1 r) :=
          Fintype.sum_equiv eL _ _ (fun _ ↦ rfl)
    _ = ∑ q : {q : α →₀ ℕ // q.support ⊆ S ∧ (q.sum fun _ v ↦ v) = c ∧ True},
          (c.factorial : ℝ) * ∏ a ∈ q.1.support, (w a ^ (q.1 a) / ((q.1 a).factorial : ℝ)) :=
          sum_tuple_eq_sum_hist S c (fun _ ↦ True) w
    _ = ∑ q : {q : α →₀ ℕ // q.support ⊆ S ∧ (q.sum fun _ v ↦ v) = c},
          (c.factorial : ℝ) * ∏ a ∈ q.1.support, (w a ^ (q.1 a) / ((q.1 a).factorial : ℝ)) :=
          Fintype.sum_equiv eR _ _ (fun _ ↦ rfl)

/-! ### Proposition 19 (`sumZgamma`) -/

private theorem multinomialMulti_succ {N : ℕ} (t : ℕ) (K : MultiIndex N) :
    multinomialMulti (t + 1) K =
      multinomialMulti t K +
        ∑ j : Fin N, if 1 ≤ K j then multinomialMulti t (K - Pi.single j 1) else 0 := by
  by_cases hle : K.degree ≤ t + 1
  · have hDpos : 0 < K.factorial * (t + 1 - K.degree).factorial :=
      Nat.mul_pos (MultiIndex.factorial_pos K) (Nat.factorial_pos _)
    refine Nat.eq_of_mul_eq_mul_right hDpos ?_
    rw [multinomialMulti_mul_denom hle, Nat.add_mul, Finset.sum_mul]
    have hfirst :
        multinomialMulti t K * (K.factorial * (t + 1 - K.degree).factorial) =
          t.factorial * (t + 1 - K.degree) := by
      by_cases hlet : K.degree ≤ t
      · have hsub : t + 1 - K.degree = (t - K.degree) + 1 := by omega
        rw [hsub, Nat.factorial_succ]
        calc multinomialMulti t K * (K.factorial * ((t - K.degree + 1) * (t - K.degree).factorial))
            = (multinomialMulti t K * (K.factorial * (t - K.degree).factorial)) *
                (t - K.degree + 1) := by ring
          _ = t.factorial * (t - K.degree + 1) := by rw [multinomialMulti_mul_denom hlet]
      · have heq : K.degree = t + 1 := by omega
        rw [multinomialMulti_eq_zero_of_lt (by omega), zero_mul, heq, Nat.sub_self, mul_zero]
    have hsec : ∀ j : Fin N,
        (if 1 ≤ K j then multinomialMulti t (K - Pi.single j 1) else 0) *
            (K.factorial * (t + 1 - K.degree).factorial) =
          t.factorial * K j := by
      intro j
      split_ifs with hj
      · set K' : MultiIndex N := K - Pi.single j 1
        have hKeq : Pi.single j 1 + K' = K := funext fun i ↦ by
          by_cases hi : i = j
          · subst hi; simp only [K', Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
          · simp [K', hi]
        have hdeg : K'.degree + 1 = K.degree := by
          have := congrArg MultiIndex.degree hKeq
          rw [MultiIndex.degree_add, MultiIndex.degree_single] at this; omega
        have hfac : K.factorial = K j * K'.factorial := by
          have h1 : K.factorial = (K' j + 1) * K'.factorial := by
            rw [← hKeq, MultiIndex.factorial_single_one_add]
          have hKj : K' j + 1 = K j := by
            have := congrFun hKeq j; simp only [Pi.add_apply, Pi.single_eq_same] at this; omega
          rw [h1, hKj]
        rw [hfac, show t + 1 - K.degree = t - K'.degree by omega]
        calc multinomialMulti t K' * (K j * K'.factorial * (t - K'.degree).factorial)
            = (multinomialMulti t K' * (K'.factorial * (t - K'.degree).factorial)) * K j := by ring
          _ = t.factorial * K j := by rw [multinomialMulti_mul_denom (by omega)]
      · rw [zero_mul, show K j = 0 by omega, mul_zero]
    rw [hfirst, Finset.sum_congr rfl fun j _ ↦ hsec j, ← Finset.mul_sum,
      ← MultiIndex.degree_def, ← Nat.mul_add, Nat.sub_add_cancel hle, Nat.mul_comm,
      Nat.factorial_succ]
  · rw [multinomialMulti_eq_zero_of_lt (by omega), multinomialMulti_eq_zero_of_lt (by omega),
      zero_add]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hj
    · have hle1 : (Pi.single j 1 : MultiIndex N) ≤ K := fun i ↦ by
        by_cases hi : i = j
        · subst hi; simp [hj]
        · simp [hi]
      have hdeg : (K - Pi.single j 1).degree = K.degree - 1 := by
        rw [MultiIndex.degree_sub hle1, MultiIndex.degree_single]
      exact multinomialMulti_eq_zero_of_lt (by omega)
    · rfl

private theorem multinomialMulti_vandermonde {N : ℕ} (t₁ t₂ : ℕ) (S : MultiIndex N) :
    ∑ K ∈ MultiIndex.iicFinset S, multinomialMulti t₁ K * multinomialMulti t₂ (S - K) =
      multinomialMulti (t₁ + t₂) S := by
  induction t₂ generalizing S with
  | zero =>
    rw [Nat.add_zero, Finset.sum_eq_single S]
    · rw [show S - S = 0 by ext i; simp, multinomialMulti_zero, mul_one]
    · intro K hK hKS
      have hne : S - K ≠ 0 := fun h0 ↦ hKS <| by
        have := MultiIndex.sub_add_cancel (MultiIndex.mem_iicFinset_iff.mp hK)
        rwa [h0, zero_add] at this
      have hpos : 0 < (S - K).degree :=
        Nat.pos_of_ne_zero fun hd ↦ hne (MultiIndex.eq_zero_of_degree_eq_zero hd)
      rw [multinomialMulti_eq_zero_of_lt hpos, mul_zero]
    · intro hS; exact absurd (MultiIndex.self_mem_iicFinset S) hS
  | succ t₂ ih =>
    simp_rw [multinomialMulti_succ, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [ih S, Finset.sum_comm]
    have hinner : ∀ j : Fin N,
        (∑ K ∈ MultiIndex.iicFinset S,
            multinomialMulti t₁ K *
              if 1 ≤ (S - K) j then multinomialMulti t₂ ((S - K) - Pi.single j 1) else 0) =
          if 1 ≤ S j then multinomialMulti (t₁ + t₂) (S - Pi.single j 1) else 0 := by
      intro j
      split_ifs with hSj
      · set S' : MultiIndex N := S - Pi.single j 1
        have hsub : MultiIndex.iicFinset S' ⊆ MultiIndex.iicFinset S := fun K hK ↦
          MultiIndex.mem_iicFinset_iff.mpr
            ((MultiIndex.mem_iicFinset_iff.mp hK).trans fun i ↦ Nat.sub_le (S i) _)
        rw [← ih S']
        symm
        refine Finset.sum_subset_zero_on_sdiff hsub ?_ ?_
        · intro K hK
          rw [Finset.mem_sdiff, MultiIndex.mem_iicFinset_iff, MultiIndex.mem_iicFinset_iff] at hK
          have hnot : ¬ (1 ≤ (S - K) j) := fun h1 ↦ hK.2 fun i ↦ by
            by_cases hi : i = j
            · subst hi; simp only [S', Pi.sub_apply, Pi.single_eq_same] at h1 ⊢; omega
            · simp only [S', Pi.sub_apply, Pi.single_eq_of_ne hi, Nat.sub_zero]; exact hK.1 i
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mul_zero]
        · intro K hK
          have hle : K ≤ S' := MultiIndex.mem_iicFinset_iff.mp hK
          have h1 : 1 ≤ (S - K) j := by
            have := hle j; simp only [S', Pi.sub_apply, Pi.single_eq_same] at this ⊢; omega
          rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
          congr 2; ext i
          by_cases hi : i = j
          · subst hi; simp only [S', Pi.sub_apply, Pi.single_eq_same]; omega
          · simp [S', hi]
      · refine Finset.sum_eq_zero fun K _ ↦ ?_
        rw [ite_eq_right_iff.mpr fun h ↦ by simp only [Pi.sub_apply] at h; omega, mul_zero]
    rw [Finset.sum_congr rfl fun j _ ↦ hinner j, ← Nat.add_assoc, multinomialMulti_succ]

private theorem multinomialMulti_mul_eq_sum_tuples {N : ℕ} (c t : ℕ) (S : MultiIndex N)
    [Fintype {K : Fin c → MultiIndex N // (∀ r, K r ∈ MultiIndex.iicFinset S) ∧
      (∑ r : Fin c, K r) = S}] :
    ∑ K : {K : Fin c → MultiIndex N // (∀ r, K r ∈ MultiIndex.iicFinset S) ∧
        (∑ r : Fin c, K r) = S},
      ∏ r : Fin c, multinomialMulti t (K.1 r) = multinomialMulti (c * t) S := by
  classical
  induction c generalizing S with
  | zero =>
    by_cases hS : S = 0
    · subst hS
      have _ : Unique {K : Fin 0 → MultiIndex N // (∀ r, K r ∈ MultiIndex.iicFinset 0) ∧
          (∑ r : Fin 0, K r) = 0} :=
        ⟨⟨⟨Fin.elim0, fun r ↦ Fin.elim0 r, by simp⟩⟩,
         fun K ↦ Subtype.ext (funext fun r ↦ Fin.elim0 r)⟩
      simp
    · have _ : IsEmpty {K : Fin 0 → MultiIndex N // (∀ r, K r ∈ MultiIndex.iicFinset S) ∧
          (∑ r : Fin 0, K r) = S} :=
        ⟨fun K ↦ hS (by simpa using K.2.2.symm)⟩
      have hpos : 0 < S.degree :=
        Nat.pos_of_ne_zero fun hd ↦ hS (MultiIndex.eq_zero_of_degree_eq_zero hd)
      simp [multinomialMulti_eq_zero_of_lt hpos]
  | succ c ih =>
    have _ : ∀ L : MultiIndex.iicFinset S,
        Fintype {K : Fin c → MultiIndex N // (∀ r, K r ∈ MultiIndex.iicFinset (S - L.1)) ∧
          (∑ r : Fin c, K r) = S - L.1} := fun L ↦
      have _ := finite_tuple_pred (MultiIndex.iicFinset (S - L.1)) c (fun K ↦ (∑ r, K r) = S - L.1)
      Fintype.ofFinite _
    let e : {K : Fin (c + 1) → MultiIndex N // (∀ r, K r ∈ MultiIndex.iicFinset S) ∧
          (∑ r : Fin (c + 1), K r) = S} ≃
        Σ L : MultiIndex.iicFinset S,
          {K : Fin c → MultiIndex N // (∀ r, K r ∈ MultiIndex.iicFinset (S - L.1)) ∧
            (∑ r : Fin c, K r) = S - L.1} :=
      { toFun := fun K ↦
          have hsum : (∑ r : Fin c, Fin.init K.1 r) + K.1 (Fin.last c) = S := by
            simpa [Fin.init] using (Fin.sum_univ_castSucc K.1).symm.trans K.2.2
          have hsub : ∑ r : Fin c, Fin.init K.1 r = S - K.1 (Fin.last c) := funext fun i ↦ by
            have hi := congrFun hsum i; simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢; omega
          ⟨⟨K.1 (Fin.last c), K.2.1 (Fin.last c)⟩,
            ⟨Fin.init K.1, fun r ↦ MultiIndex.mem_iicFinset_iff.mpr fun i ↦ by
              rw [← hsub]
              simpa [Finset.sum_apply] using Finset.single_le_sum
                (f := fun x : Fin c ↦ Fin.init K.1 x i) (fun _ _ ↦ Nat.zero_le _) (mem_univ r),
              hsub⟩⟩
        invFun := fun p ↦
          ⟨Fin.snoc (α := fun _ ↦ MultiIndex N) p.2.1 p.1.1,
            ⟨fun r ↦ Fin.lastCases
                (motive := fun r ↦
                  Fin.snoc (α := fun _ ↦ MultiIndex N) p.2.1 p.1.1 r ∈ MultiIndex.iicFinset S)
                (by rw [Fin.snoc_last]; exact p.1.2) (fun j ↦ by
                  rw [Fin.snoc_castSucc]
                  have hle : p.2.1 j ≤ S - p.1.1 := MultiIndex.mem_iicFinset_iff.mp (p.2.2.1 j)
                  exact MultiIndex.mem_iicFinset_iff.mpr (hle.trans fun i ↦ Nat.sub_le _ _)) r,
             by
               rw [Fin.sum_univ_castSucc, Fin.snoc_last]
               have hinit :
                   (∑ x : Fin c, Fin.snoc (α := fun _ ↦ MultiIndex N) p.2.1 p.1.1 x.castSucc) =
                     S - p.1.1 := by simpa [Fin.snoc_castSucc] using p.2.2.2
               rw [hinit]
               exact MultiIndex.sub_add_cancel (MultiIndex.mem_iicFinset_iff.mp p.1.2)⟩⟩
        left_inv := fun K ↦ Subtype.ext (Fin.snoc_init_self K.1)
        right_inv := fun p ↦ by
          rcases p with ⟨⟨L, hL⟩, ⟨K', hK'1, hK'2⟩⟩
          have hlast : Fin.snoc (α := fun _ ↦ MultiIndex N) K' L (Fin.last c) = L :=
            Fin.snoc_last (α := fun _ ↦ MultiIndex N) L K'
          have hinit : Fin.init (Fin.snoc (α := fun _ ↦ MultiIndex N) K' L) = K' :=
            Fin.init_snoc (α := fun _ ↦ MultiIndex N) L K'
          refine Sigma.ext (Subtype.ext hlast) ?_
          exact (Subtype.heq_iff_coe_eq fun _ ↦ by dsimp only; rw [hlast]).mpr hinit }
    rw [Fintype.sum_equiv e _
      (fun p ↦ (∏ r : Fin c, multinomialMulti t (p.2.1 r)) * multinomialMulti t p.1.1)
      (fun K ↦ by rw [Fin.prod_univ_castSucc]; rfl),
      Fintype.sum_sigma]
    have hinner : ∀ L : MultiIndex.iicFinset S,
        (∑ K : {K : Fin c → MultiIndex N // (∀ r, K r ∈ MultiIndex.iicFinset (S - L.1)) ∧
            (∑ r : Fin c, K r) = S - L.1},
          (∏ r : Fin c, multinomialMulti t (K.1 r)) * multinomialMulti t L.1) =
          multinomialMulti (c * t) (S - L.1) * multinomialMulti t L.1 := fun L ↦ by
      rw [← Finset.sum_mul, ih (S - L.1)]
    rw [Finset.sum_congr rfl fun L _ ↦ hinner L, Finset.univ_eq_attach,
      Finset.sum_attach (MultiIndex.iicFinset S)
        (fun L ↦ multinomialMulti (c * t) (S - L) * multinomialMulti t L),
      Finset.sum_congr rfl fun _ _ ↦ Nat.mul_comm _ _,
      multinomialMulti_vandermonde t (c * t) S, show t + c * t = (c + 1) * t by ring]

private def IsBoxSlice {N : ℕ} (c t : ℕ) (S : MultiIndex N) (q : MultiIndex N →₀ ℕ) : Prop :=
  (∀ K, q K ≠ 0 → K.degree ≤ t) ∧
    (q.sum fun _ v ↦ v) = c ∧
    (∀ i : Fin N, (q.sum fun K v ↦ K i * v) = S i)

private theorem boxSlice_support_subset {N : ℕ} {c t : ℕ} {S : MultiIndex N}
    {q : MultiIndex N →₀ ℕ} (hq : IsBoxSlice c t S q) :
    q.support ⊆ MultiIndex.iicFinset S := fun K hK ↦
  MultiIndex.mem_iicFinset_iff.mpr fun i ↦ by
    have hqK : 1 ≤ q K := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hK)
    have hle : K i * q K ≤ S i := by
      rw [← hq.2.2 i, Finsupp.sum]
      exact Finset.single_le_sum (f := fun x ↦ x i * q x) (fun _ _ ↦ Nat.zero_le _) hK
    exact (Nat.le_mul_of_pos_right (K i) hqK).trans hle

private theorem finite_boxSlice {N : ℕ} (c t : ℕ) (S : MultiIndex N) :
    Finite {q : MultiIndex N →₀ ℕ // IsBoxSlice c t S q} :=
  have _ := finite_hist_bounded (MultiIndex.iicFinset S) c
  Finite.of_injective (fun q ↦ (⟨q.1, boxSlice_support_subset q.2, q.2.2.1⟩ :
    {q : MultiIndex N →₀ ℕ // q.support ⊆ MultiIndex.iicFinset S ∧ (q.sum fun _ v ↦ v) = c}))
    fun _ _ h ↦ Subtype.ext (congrArg
      (Subtype.val : {q : MultiIndex N →₀ ℕ //
        q.support ⊆ MultiIndex.iicFinset S ∧ (q.sum fun _ v ↦ v) = c} → MultiIndex N →₀ ℕ) h)

private theorem tupleHist_coord_sum {N c : ℕ} (K : Fin c → MultiIndex N) (i : Fin N) :
    ((tupleHist K).sum fun L v ↦ L i * v) = ∑ r : Fin c, K r i := by
  rw [tupleHist, finsupp_sum_finset_sum Finset.univ _ _ (fun _ ↦ Nat.mul_zero _)
    (fun _ _ _ ↦ Nat.mul_add _ _ _)]
  exact Finset.sum_congr rfl fun r _ ↦ by simp

private theorem box_grouping_identity {N : ℕ} (c t : ℕ) (S : MultiIndex N)
    [Fintype {q : MultiIndex N →₀ ℕ // IsBoxSlice c t S q}] :
    ∑ q : {q : MultiIndex N →₀ ℕ // IsBoxSlice c t S q},
      (c.factorial : ℝ) *
        ∏ K ∈ q.1.support, ((multinomialMulti t K : ℝ) ^ (q.1 K) / ((q.1 K).factorial : ℝ)) =
      (multinomialMulti (c * t) S : ℝ) := by
  classical
  let P : (MultiIndex N →₀ ℕ) → Prop := fun q ↦ ∀ i : Fin N, (q.sum fun K v ↦ K i * v) = S i
  have hP_iff : ∀ K : Fin c → MultiIndex N, P (tupleHist K) ↔ (∑ r : Fin c, K r) = S := fun K ↦
    ⟨fun h ↦ funext fun i ↦ by rw [Finset.sum_apply, ← tupleHist_coord_sum, h i],
     fun h i ↦ by rw [tupleHist_coord_sum, ← Finset.sum_apply, h]⟩
  have _ : Fintype {K : Fin c → MultiIndex N //
      (∀ r, K r ∈ MultiIndex.iicFinset S) ∧ P (tupleHist K)} :=
    have _ := finite_tuple_pred (MultiIndex.iicFinset S) c (fun K ↦ P (tupleHist K))
    Fintype.ofFinite _
  have _ : Fintype {q : MultiIndex N →₀ ℕ //
      q.support ⊆ MultiIndex.iicFinset S ∧ (q.sum fun _ v ↦ v) = c ∧ P q} :=
    have _ := finite_hist_pred (MultiIndex.iicFinset S) c P; Fintype.ofFinite _
  have _ : Fintype {K : Fin c → MultiIndex N //
      (∀ r, K r ∈ MultiIndex.iicFinset S) ∧ (∑ r : Fin c, K r) = S} :=
    have _ := finite_tuple_pred (MultiIndex.iicFinset S) c (fun K ↦ (∑ r : Fin c, K r) = S)
    Fintype.ofFinite _
  have hLHS :
      (∑ K : {K : Fin c → MultiIndex N // (∀ r, K r ∈ MultiIndex.iicFinset S) ∧ P (tupleHist K)},
        ∏ r : Fin c, (multinomialMulti t (K.1 r) : ℝ)) = (multinomialMulti (c * t) S : ℝ) := by
    let eK : {K : Fin c → MultiIndex N // (∀ r, K r ∈ MultiIndex.iicFinset S) ∧ P (tupleHist K)} ≃
        {K : Fin c → MultiIndex N //
          (∀ r, K r ∈ MultiIndex.iicFinset S) ∧ (∑ r : Fin c, K r) = S} :=
      ⟨fun K ↦ ⟨K.1, K.2.1, (hP_iff K.1).mp K.2.2⟩, fun K ↦ ⟨K.1, K.2.1, (hP_iff K.1).mpr K.2.2⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    calc (∑ K : {K : Fin c → MultiIndex N //
            (∀ r, K r ∈ MultiIndex.iicFinset S) ∧ P (tupleHist K)},
            ∏ r : Fin c, (multinomialMulti t (K.1 r) : ℝ))
        = ∑ K : {K : Fin c → MultiIndex N //
            (∀ r, K r ∈ MultiIndex.iicFinset S) ∧ (∑ r : Fin c, K r) = S},
            ∏ r : Fin c, (multinomialMulti t (K.1 r) : ℝ) :=
            Fintype.sum_equiv eK _ _ (fun _ ↦ rfl)
      _ = (multinomialMulti (c * t) S : ℝ) := by
            exact_mod_cast multinomialMulti_mul_eq_sum_tuples c t S
  rw [← hLHS,
    sum_tuple_eq_sum_hist (MultiIndex.iicFinset S) c P (fun K ↦ (multinomialMulti t K : ℝ))]
  let QAll := {q : MultiIndex N →₀ ℕ //
    q.support ⊆ MultiIndex.iicFinset S ∧ (q.sum fun _ v ↦ v) = c ∧ P q}
  let g : (MultiIndex N →₀ ℕ) → ℝ := fun q ↦
    (c.factorial : ℝ) *
      ∏ K ∈ q.support, ((multinomialMulti t K : ℝ) ^ (q K) / ((q K).factorial : ℝ))
  let F : Finset QAll := Finset.univ.filter (fun q : QAll ↦ ∀ K, q.1 K ≠ 0 → K.degree ≤ t)
  have hfilter : (∑ q : QAll, g q.1) = ∑ q ∈ F, g q.1 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun q _ hnot ↦ ?_
    rw [Finset.mem_filter] at hnot
    push Not at hnot
    obtain ⟨K, hqK, hKgt⟩ := hnot (mem_univ q)
    have hterm0 : (multinomialMulti t K : ℝ) ^ (q.1 K) / ((q.1 K).factorial : ℝ) = 0 := by
      rw [multinomialMulti_eq_zero_of_lt hKgt, Nat.cast_zero, zero_pow hqK, zero_div]
    have hprod0 :
        ∏ K ∈ q.1.support, ((multinomialMulti t K : ℝ) ^ (q.1 K) / ((q.1 K).factorial : ℝ)) = 0 :=
      Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hqK) hterm0
    simp only [g, hprod0, mul_zero]
  change (∑ q : {q : MultiIndex N →₀ ℕ // IsBoxSlice c t S q}, g q.1) = ∑ q : QAll, g q.1
  rw [hfilter, ← Finset.sum_coe_sort F (fun q ↦ g q.1)]
  let eB : {q : MultiIndex N →₀ ℕ // IsBoxSlice c t S q} ≃ ↥F :=
    ⟨fun q ↦ ⟨⟨q.1, boxSlice_support_subset q.2, q.2.2.1, q.2.2.2⟩,
       Finset.mem_filter.mpr ⟨mem_univ _, q.2.1⟩⟩,
     fun q ↦ ⟨q.1.1, (Finset.mem_filter.mp q.2).2, q.1.2.2.1, q.1.2.2.2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact Fintype.sum_equiv eB _ _ (fun _ ↦ rfl)

private def IsZSlice {N : ℕ} (U : Finset (PartPair N)) (m : PartPair N → ℕ)
    (S : MultiIndex N) (f : PartPair N → (MultiIndex N →₀ ℕ)) : Prop :=
  (∀ p, p ∉ U → f p = 0) ∧
    (∀ p ∈ U, ∀ K, f p K ≠ 0 → K.degree ≤ p.2) ∧
    (∀ p ∈ U, ((f p).sum fun _ v ↦ v) = m p) ∧
    (∀ i : Fin N, (∑ p ∈ U, (f p).sum fun K v ↦ K i * v) = S i)

private theorem finite_zSlice {N : ℕ} (U : Finset (PartPair N)) (m : PartPair N → ℕ)
    (S : MultiIndex N) : Finite {f : PartPair N → (MultiIndex N →₀ ℕ) // IsZSlice U m S f} :=
  have hsub : ∀ f : {f : PartPair N → (MultiIndex N →₀ ℕ) // IsZSlice U m S f},
      ∀ p : U, (f.1 p.1).support ⊆ MultiIndex.iicFinset S := fun f p K hK ↦
    MultiIndex.mem_iicFinset_iff.mpr fun i ↦ by
      have hpos : 1 ≤ f.1 p.1 K := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hK)
      have h1 : K i * f.1 p.1 K ≤ (f.1 p.1).sum fun L v ↦ L i * v := by
        rw [Finsupp.sum]
        exact Finset.single_le_sum (f := fun L ↦ L i * f.1 p.1 L) (fun _ _ ↦ Nat.zero_le _) hK
      have h2 : ((f.1 p.1).sum fun L v ↦ L i * v) ≤ S i := by
        rw [← f.2.2.2.2 i]
        exact Finset.single_le_sum (f := fun q ↦ (f.1 q).sum fun L v ↦ L i * v)
          (fun _ _ ↦ Nat.zero_le _) p.2
      exact ((Nat.le_mul_of_pos_right (K i) hpos).trans h1).trans h2
  have _ : ∀ p : U, Finite {q : MultiIndex N →₀ ℕ //
      q.support ⊆ MultiIndex.iicFinset S ∧ (q.sum fun _ v ↦ v) = m p.1} :=
    fun p ↦ finite_hist_bounded (MultiIndex.iicFinset S) (m p.1)
  Finite.of_injective
    (fun f (p : U) ↦ (⟨f.1 p.1, hsub f p, f.2.2.2.1 p.1 p.2⟩ :
      {q : MultiIndex N →₀ ℕ //
        q.support ⊆ MultiIndex.iicFinset S ∧ (q.sum fun _ v ↦ v) = m p.1}))
    fun f₁ f₂ h ↦ Subtype.ext <| funext fun p ↦ by
      by_cases hp : p ∈ U
      · exact congrArg
          (Subtype.val : {q : MultiIndex N →₀ ℕ //
            q.support ⊆ MultiIndex.iicFinset S ∧ (q.sum fun _ v ↦ v) = m p} → MultiIndex N →₀ ℕ)
          (congrFun h ⟨p, hp⟩)
      · rw [f₁.2.1 p hp, f₂.2.1 p hp]

private theorem sum_zSlice_eq {N : ℕ} (U : Finset (PartPair N)) (m : PartPair N → ℕ)
    (S : MultiIndex N) [Fintype {f : PartPair N → (MultiIndex N →₀ ℕ) // IsZSlice U m S f}] :
    ∑ f : {f : PartPair N → (MultiIndex N →₀ ℕ) // IsZSlice U m S f},
      ∏ p ∈ U, ((m p).factorial : ℝ) *
        ∏ K ∈ (f.1 p).support,
          ((multinomialMulti p.2 K : ℝ) ^ (f.1 p K) / ((f.1 p K).factorial : ℝ)) =
      (multinomialMulti (∑ p ∈ U, p.2 * m p) S : ℝ) := by
  classical
  induction U using Finset.induction_on generalizing S with
  | empty =>
    rw [Finset.sum_empty]
    by_cases hS : S = 0
    · subst hS
      have _ : Unique {f : PartPair N → (MultiIndex N →₀ ℕ) // IsZSlice ∅ m 0 f} :=
        ⟨⟨⟨fun _ ↦ 0, fun _ _ ↦ rfl, fun _ h ↦ absurd h (Finset.notMem_empty _),
          fun _ h ↦ absurd h (Finset.notMem_empty _), fun _ ↦ by simp⟩⟩,
         fun f ↦ Subtype.ext (funext fun p ↦ f.2.1 p (Finset.notMem_empty _))⟩
      simp
    · have _ : IsEmpty {f : PartPair N → (MultiIndex N →₀ ℕ) // IsZSlice ∅ m S f} :=
        ⟨fun f ↦ hS (funext fun i ↦ by simpa using (f.2.2.2.2 i).symm)⟩
      have hpos : 0 < S.degree :=
        Nat.pos_of_ne_zero fun hd ↦ hS (MultiIndex.eq_zero_of_degree_eq_zero hd)
      simp [multinomialMulti_eq_zero_of_lt hpos]
  | insert a U ha ih =>
    have _ : ∀ K : MultiIndex.iicFinset S,
        Fintype {q : MultiIndex N →₀ ℕ // IsBoxSlice (m a) a.2 K.1 q} :=
      fun K ↦ have _ := finite_boxSlice (m a) a.2 K.1; Fintype.ofFinite _
    have _ : ∀ K : MultiIndex.iicFinset S,
        Fintype {f : PartPair N → (MultiIndex N →₀ ℕ) // IsZSlice U m (S - K.1) f} :=
      fun K ↦ have _ := finite_zSlice U m (S - K.1); Fintype.ofFinite _
    let e : {f : PartPair N → (MultiIndex N →₀ ℕ) // IsZSlice (insert a U) m S f} ≃
        Σ K : MultiIndex.iicFinset S,
          {q : MultiIndex N →₀ ℕ // IsBoxSlice (m a) a.2 K.1 q} ×
            {f : PartPair N → (MultiIndex N →₀ ℕ) // IsZSlice U m (S - K.1) f} :=
      { toFun := fun f ↦
          let Ka : MultiIndex N := fun i ↦ (f.1 a).sum fun L v ↦ L i * v
          have hsum_split : ∀ i : Fin N,
              Ka i + (∑ p ∈ U, (f.1 p).sum fun L v ↦ L i * v) = S i := fun i ↦ by
            have h := f.2.2.2.2 i; rwa [Finset.sum_insert ha] at h
          have hKa_mem : Ka ∈ MultiIndex.iicFinset S :=
            MultiIndex.mem_iicFinset_iff.mpr fun i ↦ by
              have := hsum_split i; dsimp only [Ka] at this ⊢; omega
          ⟨⟨Ka, hKa_mem⟩,
            ⟨⟨f.1 a, f.2.2.1 a (Finset.mem_insert_self a U),
              f.2.2.2.1 a (Finset.mem_insert_self a U), fun _ ↦ rfl⟩,
             ⟨Function.update f.1 a 0,
              fun p hp ↦ by
                by_cases hpa : p = a
                · subst hpa; simp
                · rw [Function.update_of_ne hpa]; exact f.2.1 p (by simp [hpa, hp]),
              fun p hp ↦ by
                have hne : p ≠ a := fun h ↦ ha (by rwa [← h])
                rw [Function.update_of_ne hne]; exact f.2.2.1 p (Finset.mem_insert_of_mem hp),
              fun p hp ↦ by
                have hne : p ≠ a := fun h ↦ ha (by rwa [← h])
                rw [Function.update_of_ne hne]; exact f.2.2.2.1 p (Finset.mem_insert_of_mem hp),
              fun i ↦ by
                have hcongr : ∑ p ∈ U, (Function.update f.1 a 0 p).sum (fun L v ↦ L i * v) =
                    ∑ p ∈ U, (f.1 p).sum (fun L v ↦ L i * v) :=
                  Finset.sum_congr rfl fun p hp ↦ by
                    rw [Function.update_of_ne fun h ↦ ha (by rwa [← h])]
                rw [hcongr]
                have := hsum_split i
                simp only [Pi.sub_apply]
                dsimp only [Ka] at this ⊢; omega⟩⟩⟩
        invFun := fun x ↦
          ⟨Function.update x.2.2.1 a x.2.1.1,
            fun p hp ↦ by
              have hne : p ≠ a := fun h ↦ hp (by rw [h]; exact Finset.mem_insert_self a U)
              have hpU : p ∉ U := fun h ↦ hp (Finset.mem_insert_of_mem h)
              rw [Function.update_of_ne hne]; exact x.2.2.2.1 p hpU,
            fun p hp ↦ by
              rcases Finset.mem_insert.mp hp with rfl | hpU
              · rw [Function.update_self]; exact x.2.1.2.1
              · rw [Function.update_of_ne fun h ↦ ha (by rwa [← h])]
                exact x.2.2.2.2.1 p hpU,
            fun p hp ↦ by
              rcases Finset.mem_insert.mp hp with rfl | hpU
              · rw [Function.update_self]; exact x.2.1.2.2.1
              · rw [Function.update_of_ne fun h ↦ ha (by rwa [← h])]
                exact x.2.2.2.2.2.1 p hpU,
            fun i ↦ by
              rw [Finset.sum_insert ha, Function.update_self, x.2.1.2.2.2 i]
              have hcongr : ∑ p ∈ U, (Function.update x.2.2.1 a x.2.1.1 p).sum (fun L v ↦ L i * v) =
                  ∑ p ∈ U, (x.2.2.1 p).sum (fun L v ↦ L i * v) :=
                Finset.sum_congr rfl fun p hp ↦ by
                  rw [Function.update_of_ne fun h ↦ ha (by rwa [← h])]
              rw [hcongr, x.2.2.2.2.2.2 i]
              have hle : x.1.1 i ≤ S i := (MultiIndex.mem_iicFinset_iff.mp x.1.2) i
              simp only [Pi.sub_apply]; omega⟩
        left_inv := fun f ↦ Subtype.ext <| funext fun p ↦ by
          by_cases hpa : p = a
          · subst hpa; simp
          · simp [hpa]
        right_inv := fun x ↦ by
          rcases x with ⟨⟨K, hK⟩, ⟨⟨qa, hqa⟩, ⟨fU, hfU⟩⟩⟩
          have hKa : (fun i ↦ (Function.update fU a qa a).sum fun L v ↦ L i * v) = K :=
            funext fun i ↦ by rw [Function.update_self]; exact hqa.2.2 i
          refine Sigma.ext (Subtype.ext hKa) ?_
          dsimp only
          generalize_proofs p1 p2
          revert p1 p2
          rw [hKa]
          intro p1 p2
          rw [heq_eq_eq]
          refine Prod.ext (Subtype.ext (Function.update_self a qa fU))
            (Subtype.ext <| funext fun p ↦ ?_)
          dsimp only
          by_cases hpa : p = a
          · rw [hpa, Function.update_self]; exact (hfU.1 a ha).symm
          · simp [hpa] }
    have hsplit_sum :
        (∑ f : {f : PartPair N → (MultiIndex N →₀ ℕ) // IsZSlice (insert a U) m S f},
          ∏ p ∈ insert a U, ((m p).factorial : ℝ) *
            ∏ K ∈ (f.1 p).support,
              ((multinomialMulti p.2 K : ℝ) ^ (f.1 p K) / ((f.1 p K).factorial : ℝ))) =
        ∑ x : Σ K : MultiIndex.iicFinset S,
          {q : MultiIndex N →₀ ℕ // IsBoxSlice (m a) a.2 K.1 q} ×
            {f : PartPair N → (MultiIndex N →₀ ℕ) // IsZSlice U m (S - K.1) f},
          (((m a).factorial : ℝ) *
            ∏ K ∈ x.2.1.1.support,
              ((multinomialMulti a.2 K : ℝ) ^ (x.2.1.1 K) / ((x.2.1.1 K).factorial : ℝ))) *
          (∏ p ∈ U, ((m p).factorial : ℝ) *
            ∏ K ∈ (x.2.2.1 p).support,
              ((multinomialMulti p.2 K : ℝ) ^ (x.2.2.1 p K) / ((x.2.2.1 p K).factorial : ℝ))) :=
      Fintype.sum_equiv e _ _ fun f ↦ by
        rw [Finset.prod_insert ha]
        congr 1
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hne : p ≠ a := fun h ↦ ha (by rwa [← h])
        have hupd : (e f).2.2.1 p = f.1 p := Function.update_of_ne hne 0 f.1
        rw [hupd]
    rw [hsplit_sum, Fintype.sum_sigma]
    have hinner : ∀ K : MultiIndex.iicFinset S,
        (∑ y : {q : MultiIndex N →₀ ℕ // IsBoxSlice (m a) a.2 K.1 q} ×
            {f : PartPair N → (MultiIndex N →₀ ℕ) // IsZSlice U m (S - K.1) f},
          (((m a).factorial : ℝ) *
            ∏ L ∈ y.1.1.support,
              ((multinomialMulti a.2 L : ℝ) ^ (y.1.1 L) / ((y.1.1 L).factorial : ℝ))) *
          (∏ p ∈ U, ((m p).factorial : ℝ) *
            ∏ L ∈ (y.2.1 p).support,
              ((multinomialMulti p.2 L : ℝ) ^ (y.2.1 p L) / ((y.2.1 p L).factorial : ℝ)))) =
        (multinomialMulti (m a * a.2) K.1 : ℝ) *
          (multinomialMulti (∑ p ∈ U, p.2 * m p) (S - K.1) : ℝ) := fun K ↦ by
      rw [Fintype.sum_prod_type]
      dsimp only
      rw [← Finset.sum_mul_sum, box_grouping_identity (m a) a.2 K.1, ih (S - K.1)]
    rw [Finset.sum_congr rfl fun K _ ↦ hinner K, Finset.univ_eq_attach,
      Finset.sum_attach (MultiIndex.iicFinset S)
        (fun K ↦ (multinomialMulti (m a * a.2) K : ℝ) *
          (multinomialMulti (∑ p ∈ U, p.2 * m p) (S - K) : ℝ))]
    have hnat :
        ∑ K ∈ MultiIndex.iicFinset S,
          multinomialMulti (m a * a.2) K * multinomialMulti (∑ p ∈ U, p.2 * m p) (S - K) =
        multinomialMulti (∑ p ∈ insert a U, p.2 * m p) S := by
      rw [multinomialMulti_vandermonde, Finset.sum_insert ha, Nat.mul_comm (m a) a.2]
    exact_mod_cast hnat

private theorem partPair_ne_single_of_ge_two {N : ℕ} {p : PartPair N}
    (hp : 2 ≤ p.1.degree + p.2) (i : Fin N) : p ≠ (Pi.single i 1, 0) := fun h ↦ by
  rw [h, MultiIndex.degree_single] at hp; omega

private theorem single_pair_inj {N : ℕ} :
    Function.Injective (fun i : Fin N ↦ ((Pi.single i 1 : MultiIndex N), (0 : ℕ))) :=
  fun i j hij ↦ by
  have h1 := congrArg (fun p : PartPair N ↦ p.1 i) hij
  by_contra hne
  simp [Pi.single_eq_of_ne hne] at h1

private theorem sum_single_pair_apply_single {N : ℕ} (s1 : MultiIndex N) (i : Fin N) :
    (∑ j : Fin N, Finsupp.single ((Pi.single j 1 : MultiIndex N), (0 : ℕ)) (s1 j))
      (Pi.single i 1, 0) = s1 i := by
  rw [finsupp_finset_sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; exact Finsupp.single_eq_of_ne fun h ↦ hji (single_pair_inj h.symm)
  · intro hi; exact absurd (mem_univ i) hi

private theorem sum_single_pair_apply_ge_two {N : ℕ} (s1 : MultiIndex N) {p : PartPair N}
    (hp : 2 ≤ p.1.degree + p.2) :
    (∑ j : Fin N, Finsupp.single ((Pi.single j 1 : MultiIndex N), (0 : ℕ)) (s1 j)) p = 0 := by
  rw [finsupp_finset_sum_apply]
  exact Finset.sum_eq_zero fun j _ ↦
    Finsupp.single_eq_of_ne (partPair_ne_single_of_ge_two hp j)

/-- **Proposition 19 (`sumZgamma`)**: for any finitely supported multiplicity vector `s_ge2`
supported on pairs `(H, t)` with `|H| + t ≥ 2`, `s1 : MultiIndex N`, and `g = totalYOrder s_ge2 + 1`
with `|s1| ≤ g - 1`, summing over `q ∈ ZSet s` yields the multinomial coefficient
`multinomialMulti (g - 1) s1`. -/
theorem prop_sumZgamma {N : ℕ} (s_ge2 : PartMult N)
    (hs_ge2 : ∀ p, s_ge2 p ≠ 0 → 2 ≤ p.1.degree + p.2)
    (s1 : MultiIndex N) (g : ℕ) (hg : totalYOrder s_ge2 + 1 = g) (_hs1 : s1.degree ≤ g - 1) :
    let s : PartMult N := s_ge2 + ∑ i : Fin N, Finsupp.single (Pi.single i 1, 0) (s1 i)
    ∑ q : ZSet s,
      (∏ p ∈ s_ge2.support, ((s_ge2 p).factorial : ℝ)) *
        (∏ t ∈ q.1.support,
          ((multinomialMulti t.2.1 t.2.2 : ℝ) ^ (q.1 t)) / ((q.1 t).factorial : ℝ)) =
      (multinomialMulti (g - 1) s1 : ℝ) := by
  classical
  intro s
  have hs_ge2_eq : ∀ H t, 2 ≤ H.degree + t → s (H, t) = s_ge2 (H, t) := fun H t hge ↦ by
    simp only [s, Finsupp.add_apply, sum_single_pair_apply_ge_two s1 (p := (H, t)) hge, add_zero]
  have hs_single_eq : ∀ i : Fin N, s (Pi.single i 1, 0) = s1 i := fun i ↦ by
    have h0 : s_ge2 (Pi.single i 1, 0) = 0 := by
      by_contra hne; have := hs_ge2 (Pi.single i 1, 0) hne; simp at this
    simp only [s, Finsupp.add_apply, h0, zero_add, sum_single_pair_apply_single]
  have _ : Fintype {f : PartPair N → (MultiIndex N →₀ ℕ) // IsZSlice s_ge2.support s_ge2 s1 f} :=
    have _ := finite_zSlice s_ge2.support s_ge2 s1; Fintype.ofFinite _
  let sliceOf : ZMult N → PartPair N → (MultiIndex N →₀ ℕ) := fun q p ↦
    if p ∈ s_ge2.support then
      Finsupp.onFinset (q.support.image fun x ↦ x.2.2) (fun K ↦ q (p.1, p.2, K))
        (fun K hK ↦ Finset.mem_image.mpr ⟨(p.1, p.2, K), Finsupp.mem_support_iff.mpr hK, rfl⟩)
    else 0
  have hslice_apply : ∀ q p K, sliceOf q p K = if p ∈ s_ge2.support then q (p.1, p.2, K) else 0 :=
    fun q p K ↦ by dsimp only [sliceOf]; split_ifs <;> simp
  let mergeOf : (PartPair N → (MultiIndex N →₀ ℕ)) → ZMult N := fun f ↦
    ∑ p ∈ s_ge2.support, (f p).mapDomain (fun K ↦ (p.1, p.2, K))
  have hinjK : ∀ p : PartPair N, Function.Injective (fun K : MultiIndex N ↦ (p.1, p.2, K)) :=
    fun _ _ _ h ↦ congrArg (fun z : ZTriple N ↦ z.2.2) h
  have hmerge_apply : ∀ f (x : ZTriple N),
      mergeOf f x = if (x.1, x.2.1) ∈ s_ge2.support then f (x.1, x.2.1) x.2.2 else 0 := by
    intro f x
    rw [show mergeOf f x = ∑ p ∈ s_ge2.support, ((f p).mapDomain (fun K ↦ (p.1, p.2, K))) x from
      finsupp_finset_sum_apply _ _ x]
    by_cases hmem : (x.1, x.2.1) ∈ s_ge2.support
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h, Finset.sum_eq_single (x.1, x.2.1)]
      · exact Finsupp.mapDomain_apply_of_injective (hinjK (x.1, x.2.1)) (f (x.1, x.2.1)) x.2.2
      · intro p _ hpne
        refine Finsupp.mapDomain_of_notMem_range (f p) x ?_
        rintro ⟨K, hK⟩
        have h1 : p.1 = x.1 := congrArg Prod.fst hK
        have h2 : p.2 = x.2.1 := congrArg (fun z : ZTriple N ↦ z.2.1) hK
        exact hpne (Prod.ext h1 h2)
      · intro hnot; exact absurd hmem hnot
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem]
      refine Finset.sum_eq_zero fun p hp ↦ Finsupp.mapDomain_of_notMem_range (f p) x ?_
      rintro ⟨K, hK⟩
      have h1 : p.1 = x.1 := congrArg Prod.fst hK
      have h2 : p.2 = x.2.1 := congrArg (fun z : ZTriple N ↦ z.2.1) hK
      exact hmem ((Prod.ext h1 h2 : p = (x.1, x.2.1)) ▸ hp)
  have hq_pair_mem : ∀ (q : ZSet s) (x : ZTriple N), q.1 x ≠ 0 → (x.1, x.2.1) ∈ s_ge2.support := by
    intro q x hqx
    have hq := (isZGamma_iff s q.1).mp q.2
    have hge2 := (hq.1 x hqx).1
    have hsum := hq.2.1 x.1 x.2.1 hge2
    rw [hs_ge2_eq x.1 x.2.1 hge2] at hsum
    have hle : q.1 x ≤ s_ge2 (x.1, x.2.1) := by
      rw [← hsum, Finsupp.sum]
      simpa using Finset.single_le_sum
        (f := fun y ↦ if y.1 = x.1 ∧ y.2.1 = x.2.1 then q.1 y else 0)
        (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hqx)
    exact Finsupp.mem_support_iff.mpr (by omega)
  have hmerge_sum_all : ∀ (f : PartPair N → (MultiIndex N →₀ ℕ)) (gfun : ZTriple N → ℕ → ℕ),
      (∀ x, gfun x 0 = 0) → (∀ x a b, gfun x (a + b) = gfun x a + gfun x b) →
      (mergeOf f).sum gfun = ∑ p ∈ s_ge2.support, (f p).sum fun K v ↦ gfun (p.1, p.2, K) v := by
    intro f gfun hg0 hgadd
    rw [finsupp_sum_finset_sum s_ge2.support _ _ hg0 hgadd]
    exact Finset.sum_congr rfl fun p _ ↦ Finsupp.sum_mapDomain_index hg0 hgadd
  have hslice_sum : ∀ (q : ZSet s) (p : PartPair N), p ∈ s_ge2.support →
      ((sliceOf q.1 p).sum fun _ v ↦ v) = s_ge2 p := by
    intro q p hp
    have hq := (isZGamma_iff s q.1).mp q.2
    have hge2 := hs_ge2 p (Finsupp.mem_support_iff.mp hp)
    have hsum := hq.2.1 p.1 p.2 hge2
    rw [hs_ge2_eq p.1 p.2 hge2] at hsum
    rw [← hsum, Finsupp.sum, Finsupp.sum, ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun K ↦ (p.1, p.2, K)) (fun y ↦ y.2.2) ?_ ?_ ?_ ?_ ?_
    · intro K hK
      have hne := Finsupp.mem_support_iff.mp hK
      rw [hslice_apply, ite_eq_left_iff.mpr fun h ↦ absurd hp h] at hne
      exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne, rfl, rfl⟩
    · intro y hy
      rw [Finset.mem_filter] at hy
      have hyeq : y = (p.1, p.2, y.2.2) := Prod.ext hy.2.1 (Prod.ext hy.2.2 rfl)
      rw [Finsupp.mem_support_iff, hslice_apply, ite_eq_left_iff.mpr fun h ↦ absurd hp h, ← hyeq]
      exact Finsupp.mem_support_iff.mp hy.1
    · intro _ _; rfl
    · intro y hy
      rw [Finset.mem_filter] at hy
      exact (Prod.ext hy.2.1 (Prod.ext hy.2.2 rfl) : y = (p.1, p.2, y.2.2)).symm
    · intro K _; rw [hslice_apply, ite_eq_left_iff.mpr fun h ↦ absurd hp h]
  have hmerge_slice : ∀ q : ZSet s, mergeOf (sliceOf q.1) = q.1 := fun q ↦ Finsupp.ext fun x ↦ by
    rw [hmerge_apply]
    by_cases hmem : (x.1, x.2.1) ∈ s_ge2.support
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h, hslice_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem]
      by_contra hne; exact hmem (hq_pair_mem q x (Ne.symm hne))
  let eZ : ZSet s ≃ {f : PartPair N → (MultiIndex N →₀ ℕ) // IsZSlice s_ge2.support s_ge2 s1 f} :=
    { toFun := fun q ↦
        ⟨sliceOf q.1,
          fun p hp ↦ Finsupp.ext fun K ↦ by
            rw [hslice_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hp]; rfl,
          fun p hp K hK ↦ by
            rw [hslice_apply, ite_eq_left_iff.mpr fun h ↦ absurd hp h] at hK
            exact (((isZGamma_iff s q.1).mp q.2).1 (p.1, p.2, K) hK).2,
          fun p hp ↦ hslice_sum q p hp,
          fun i ↦ by
            have hi := ((isZGamma_iff s q.1).mp q.2).2.2 i
            rw [hs_single_eq i] at hi
            rw [← hi]
            conv_rhs => rw [← hmerge_slice q]
            rw [hmerge_sum_all _ (fun x c ↦ x.2.2 i * c)
              (fun _ ↦ Nat.mul_zero _) (fun _ _ _ ↦ Nat.mul_add _ _ _)]⟩
      invFun := fun f ↦
        ⟨mergeOf f.1, (isZGamma_iff s (mergeOf f.1)).mpr
          ⟨fun x hqx ↦ by
            rw [hmerge_apply] at hqx
            split_ifs at hqx with hmem
            · exact ⟨hs_ge2 _ (Finsupp.mem_support_iff.mp hmem), f.2.2.1 _ hmem x.2.2 hqx⟩
            · exact absurd rfl hqx,
           fun H t hge ↦ by
            rw [hs_ge2_eq H t hge, hmerge_sum_all _
              (fun x c ↦ if x.1 = H ∧ x.2.1 = t then c else 0)
              (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> simp)]
            by_cases hmem : (H, t) ∈ s_ge2.support
            · rw [Finset.sum_eq_single (H, t)]
              · simpa using f.2.2.2.1 (H, t) hmem
              · intro p _ hpne
                have hnot : ¬ (p.1 = H ∧ p.2 = t) := fun ⟨h1, h2⟩ ↦ hpne (Prod.ext h1 h2)
                simp [hnot]
              · intro hnot; exact absurd hmem hnot
            · rw [Finsupp.notMem_support_iff.mp hmem]
              refine Finset.sum_eq_zero fun p hp ↦ ?_
              have hnot : ¬ (p.1 = H ∧ p.2 = t) :=
                fun ⟨h1, h2⟩ ↦ hmem ((Prod.ext h1 h2 : p = (H, t)) ▸ hp)
              simp [hnot],
           fun i ↦ by
            rw [hs_single_eq i, hmerge_sum_all _ (fun x c ↦ x.2.2 i * c)
              (fun _ ↦ Nat.mul_zero _) (fun _ _ _ ↦ Nat.mul_add _ _ _)]
            exact f.2.2.2.2 i⟩⟩
      left_inv := fun q ↦ Subtype.ext (hmerge_slice q)
      right_inv := fun f ↦ Subtype.ext <| funext fun p ↦ Finsupp.ext fun K ↦ by
        rw [hslice_apply]
        by_cases hmem : p ∈ s_ge2.support
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h, hmerge_apply,
            ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem, f.2.1 p hmem, Finsupp.zero_apply] }
  have hprod_eq : ∀ q : ZSet s,
      (∏ p ∈ s_ge2.support, ((s_ge2 p).factorial : ℝ)) *
        (∏ t ∈ q.1.support,
          ((multinomialMulti t.2.1 t.2.2 : ℝ) ^ (q.1 t)) / ((q.1 t).factorial : ℝ)) =
      ∏ p ∈ s_ge2.support, ((s_ge2 p).factorial : ℝ) *
        ∏ K ∈ ((eZ q).1 p).support,
          ((multinomialMulti p.2 K : ℝ) ^ ((eZ q).1 p K) / (((eZ q).1 p K).factorial : ℝ)) := by
    intro q
    rw [Finset.prod_mul_distrib]
    congr 1
    have hsupp : q.1.support =
        s_ge2.support.biUnion fun p ↦ ((eZ q).1 p).support.image fun K ↦ (p.1, p.2, K) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_image]
      constructor
      · intro hx
        have hne : q.1 x ≠ 0 := Finsupp.mem_support_iff.mp hx
        have hmem := hq_pair_mem q x hne
        refine ⟨(x.1, x.2.1), hmem, x.2.2, ?_, rfl⟩
        rw [Finsupp.mem_support_iff]
        change sliceOf q.1 (x.1, x.2.1) x.2.2 ≠ 0
        rwa [hslice_apply, ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
      · rintro ⟨p, hp, K, hK, rfl⟩
        rw [Finsupp.mem_support_iff] at hK ⊢
        change sliceOf q.1 p K ≠ 0 at hK
        rwa [hslice_apply, ite_eq_left_iff.mpr fun h ↦ absurd hp h] at hK
    have hdisj : Set.PairwiseDisjoint (s_ge2.support : Set (PartPair N))
        (fun p ↦ ((eZ q).1 p).support.image fun K ↦ (p.1, p.2, K)) := by
      intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨K₁, _, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨K₂, _, h2⟩ := Finset.mem_image.mp hx₂
      have h1 : p₂.1 = p₁.1 := congrArg (fun z : ZTriple N ↦ z.1) h2
      have h2' : p₂.2 = p₁.2 := congrArg (fun z : ZTriple N ↦ z.2.1) h2
      exact hne (Prod.ext h1.symm h2'.symm)
    rw [hsupp, Finset.prod_biUnion hdisj]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [Finset.prod_image (fun _ _ _ _ h ↦ hinjK p h)]
    refine Finset.prod_congr rfl fun K _ ↦ ?_
    change ((multinomialMulti p.2 K : ℝ) ^ (q.1 (p.1, p.2, K))) /
        ((q.1 (p.1, p.2, K)).factorial : ℝ) =
      ((multinomialMulti p.2 K : ℝ) ^ (sliceOf q.1 p K)) / ((sliceOf q.1 p K).factorial : ℝ)
    rw [hslice_apply, ite_eq_left_iff.mpr fun h ↦ absurd hp h]
  rw [Fintype.sum_equiv eZ _
      (fun f ↦ ∏ p ∈ s_ge2.support, ((s_ge2 p).factorial : ℝ) *
        ∏ K ∈ (f.1 p).support,
          ((multinomialMulti p.2 K : ℝ) ^ (f.1 p K) / ((f.1 p K).factorial : ℝ)))
      hprod_eq,
    sum_zSlice_eq s_ge2.support s_ge2 s1]
  have hy : ∑ p ∈ s_ge2.support, p.2 * s_ge2 p = g - 1 := by
    rw [totalYOrder_def, Finsupp.sum] at hg; omega
  rw [hy]

/-- **Proposition 19 (`sumZgamma`), direct `PartMult` form**: takes `s : PartMult N` directly with
`s (0, 0) = 0`, `s (0, 1) = 0`, `totalYOrder s + 1 = g`, and `∑ s_{i,0} ≤ g - 1`. -/
theorem prop_sumZgamma_partMult {N : ℕ} (s : PartMult N)
    (hs00 : s (0, 0) = 0) (hs01 : s (0, 1) = 0) (g : ℕ)
    (hg : totalYOrder s + 1 = g) (hs1 : (∑ i : Fin N, s (Pi.single i 1, 0)) ≤ g - 1) :
    ∑ q : ZSet s,
      (∏ p ∈ s.support.filter (fun p ↦ 2 ≤ p.1.degree + p.2), ((s p).factorial : ℝ)) *
        (∏ t ∈ q.1.support,
          ((multinomialMulti t.2.1 t.2.2 : ℝ) ^ (q.1 t)) / ((q.1 t).factorial : ℝ)) =
      (multinomialMulti (g - 1) (fun i ↦ s (Pi.single i 1, 0)) : ℝ) := by
  classical
  let s_ge2 : PartMult N := s.filter (fun p ↦ 2 ≤ p.1.degree + p.2)
  let s1 : MultiIndex N := fun i ↦ s (Pi.single i 1, 0)
  have hs_ge2_supp : s_ge2.support = s.support.filter (fun p ↦ 2 ≤ p.1.degree + p.2) := by
    ext p; simp [s_ge2, Finsupp.mem_support_iff]
  have hs_ge2_valid : ∀ p, s_ge2 p ≠ 0 → 2 ≤ p.1.degree + p.2 := fun p hp ↦ by
    have hmem : p ∈ s.support.filter (fun p ↦ 2 ≤ p.1.degree + p.2) := by
      rw [← hs_ge2_supp]; exact Finsupp.mem_support_iff.mpr hp
    exact (Finset.mem_filter.mp hmem).2
  have hs_eq : s = s_ge2 + ∑ i : Fin N, Finsupp.single (Pi.single i 1, 0) (s1 i) :=
    Finsupp.ext fun p ↦ by
      rw [Finsupp.add_apply]
      by_cases hge : 2 ≤ p.1.degree + p.2
      · rw [sum_single_pair_apply_ge_two s1 hge, add_zero]; simp [s_ge2, hge]
      · rw [show s_ge2 p = 0 by simp [s_ge2, hge], zero_add]
        by_cases hsp : s p = 0
        · rw [hsp, finsupp_finset_sum_apply]
          symm
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hpj : p = (Pi.single j 1, 0)
          · subst hpj; simp [s1, hsp]
          · exact Finsupp.single_eq_of_ne hpj
        · have hvalid : isValidBEntry p :=
            (isValidBEntry_iff p).mpr ⟨fun h ↦ hsp (h ▸ hs00), fun h ↦ hsp (h ▸ hs01)⟩
          rcases (isValidBEntry_iff_degree p).mp hvalid with h2 | ⟨h1, h0⟩
          · exact absurd h2 hge
          · obtain ⟨i, hi⟩ := degree_eq_one_iff.mp h1
            rw [show p = (Pi.single i 1, 0) from Prod.ext hi h0, sum_single_pair_apply_single]
  have hy_eq : totalYOrder s_ge2 = totalYOrder s := by
    have h := congrArg totalYOrder hs_eq
    have hy_sing : totalYOrder (∑ i : Fin N, Finsupp.single (Pi.single i 1, 0) (s1 i)) = 0 := by
      have h' : ∀ U : Finset (Fin N),
          totalYOrder (∑ i ∈ U, Finsupp.single (Pi.single i 1, 0) (s1 i)) = 0 := fun U ↦ by
        induction U using Finset.induction_on with
        | empty => simp
        | insert a U ha ih =>
          rw [Finset.sum_insert ha, totalYOrder_add, totalYOrder_single, ih]; simp
      exact h' Finset.univ
    rw [totalYOrder_add, hy_sing, add_zero] at h
    exact h.symm
  have hs1_deg : s1.degree ≤ g - 1 := by rw [MultiIndex.degree_def]; exact hs1
  have hmain := prop_sumZgamma s_ge2 hs_ge2_valid s1 g (by omega) hs1_deg
  dsimp only at hmain
  rw [← hs_eq] at hmain
  have hprod_eq :
      (∏ p ∈ s.support.filter (fun p ↦ 2 ≤ p.1.degree + p.2), ((s p).factorial : ℝ)) =
        ∏ p ∈ s_ge2.support, ((s_ge2 p).factorial : ℝ) := by
    rw [hs_ge2_supp]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    simp [s_ge2, (Finset.mem_filter.mp hp).2]
  simpa [hprod_eq] using hmain

/-! ### Remark 20 (`Hardy`) -/

/-- The fundamental part of `C_α` or `D_γ` (Remark 20):
`(∑ r m_{J,r})! / ((∏_{J=0} m_{0,r}!) * (∏ r!^{m_{J,r}}))`. -/
noncomputable def fundamentalCombCoeff {N : ℕ} (m : PartMult N) : ℝ :=
  ((totalYOrder m).factorial : ℝ) /
    ((∏ p ∈ m.support.filter (fun p ↦ p.1 = 0), ((m p).factorial : ℝ)) *
      (∏ p ∈ m.support, ((p.2.factorial : ℝ) ^ (m p))))

/-- Unfolded definition of `fundamentalCombCoeff`. -/
theorem fundamentalCombCoeff_def {N : ℕ} (m : PartMult N) :
    fundamentalCombCoeff m =
      ((totalYOrder m).factorial : ℝ) /
        ((∏ p ∈ m.support.filter (fun p ↦ p.1 = 0), ((m p).factorial : ℝ)) *
          (∏ p ∈ m.support, ((p.2.factorial : ℝ) ^ (m p)))) := by
  rfl

/-- The collapsing partition factor of `C_α` or `D_γ` (Remark 20):
`I! / ∏_{J ≠ 0} (m_{J,r}! * J!^{m_{J,r}})`. -/
noncomputable def collapsingFactor {N : ℕ} (m : PartMult N) : ℝ :=
  ((totalMultiIndex m).factorial : ℝ) /
    (∏ p ∈ m.support.filter (fun p ↦ p.1 ≠ 0),
      ((m p).factorial : ℝ) * ((p.1.factorial : ℝ) ^ (m p)))

/-- Unfolded definition of `collapsingFactor`. -/
theorem collapsingFactor_def {N : ℕ} (m : PartMult N) :
    collapsingFactor m =
      ((totalMultiIndex m).factorial : ℝ) /
        (∏ p ∈ m.support.filter (fun p ↦ p.1 ≠ 0),
          ((m p).factorial : ℝ) * ((p.1.factorial : ℝ) ^ (m p))) := by
  rfl

/-- Factorization of `C_α` into its fundamental part and collapsing partition factor (Remark 20). -/
theorem rmk_hardy_combCoeff_factorization {N : ℕ} (m : PartMult N) :
    combCoeff m = fundamentalCombCoeff m * collapsingFactor m := by
  rw [combCoeff_def, fundamentalCombCoeff_def, collapsingFactor_def, div_mul_div_comm]
  congr 1
  rw [combCoeffDenom_def, Finsupp.prod, Nat.cast_prod]
  simp only [Nat.cast_mul, Nat.cast_pow, Finset.prod_mul_distrib]
  have hfac_split :
      (∏ p ∈ m.support, ((m p).factorial : ℝ)) =
        (∏ p ∈ m.support.filter (fun p ↦ p.1 = 0), ((m p).factorial : ℝ)) *
          (∏ p ∈ m.support.filter (fun p ↦ p.1 ≠ 0), ((m p).factorial : ℝ)) :=
    (Finset.prod_filter_mul_prod_filter_not m.support (fun p ↦ p.1 = 0)
      (fun p ↦ ((m p).factorial : ℝ))).symm
  have hJ_split :
      (∏ p ∈ m.support, ((p.1.factorial : ℝ) ^ (m p))) =
        ∏ p ∈ m.support.filter (fun p ↦ p.1 ≠ 0), ((p.1.factorial : ℝ) ^ (m p)) := by
    have h0 : ∏ p ∈ m.support.filter (fun p ↦ p.1 = 0), ((p.1.factorial : ℝ) ^ (m p)) = 1 :=
      Finset.prod_eq_one fun p hp ↦ by simp [(Finset.mem_filter.mp hp).2]
    rw [(Finset.prod_filter_mul_prod_filter_not m.support (fun p ↦ p.1 = 0)
      (fun p ↦ ((p.1.factorial : ℝ) ^ (m p)))).symm, h0, one_mul]
  rw [hfac_split, hJ_split]
  ring

/-- Factorization of `D_γ` into its fundamental part and collapsing partition factor (Remark 20). -/
theorem rmk_hardy_clasCoeff_factorization {N : ℕ} (s : PartMult N) :
    clasCoeff s = fundamentalCombCoeff s * collapsingFactor s := by
  rw [clasCoeff_eq_combCoeff]
  exact rmk_hardy_combCoeff_factorization s

/-- Remark 20 (set case): when `I` is a set (`∀ i, I i ≤ 1`) and `m ∈ B_I` (in particular for
`m ∈ A_I`), `I! = 1`, every part with `J ≠ 0` is a set occurring with multiplicity `1`, the
collapsing factor equals `1`, and `C_m = D_m` reduces to its fundamental part. -/
theorem rmk_hardy_set_case {N : ℕ} {I : MultiIndex N} (hIset : ∀ i : Fin N, I i ≤ 1)
    {m : PartMult N} (hm : IsB I m) :
    I.factorial = 1 ∧
      (∀ p ∈ m.support, p.1 ≠ 0 → (∀ i : Fin N, p.1 i ≤ 1) ∧ p.1.factorial = 1 ∧ m p = 1) ∧
      collapsingFactor m = 1 ∧
      combCoeff m = fundamentalCombCoeff m ∧
      clasCoeff m = fundamentalCombCoeff m := by
  rw [isB_iff] at hm
  have hIfac : I.factorial = 1 := by
    rw [MultiIndex.factorial_def]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hIset i) with h | h <;> simp [h]
  have hparts : ∀ p ∈ m.support, p.1 ≠ 0 →
      (∀ i : Fin N, p.1 i ≤ 1) ∧ p.1.factorial = 1 ∧ m p = 1 := by
    intro p hp hp1
    have hmp : 1 ≤ m p := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp)
    have hle_coord : ∀ i : Fin N, m p * p.1 i ≤ 1 := fun i ↦ by
      have h1 : m p * p.1 i ≤ totalMultiIndex m i := by
        rw [totalMultiIndex_apply, Finsupp.sum]
        exact Finset.single_le_sum (f := fun x ↦ m x * x.1 i) (fun _ _ ↦ Nat.zero_le _) hp
      rw [hm.2.2.1] at h1
      exact h1.trans (hIset i)
    have hpset : ∀ i : Fin N, p.1 i ≤ 1 := fun i ↦
      (Nat.le_mul_of_pos_left (p.1 i) hmp).trans (hle_coord i)
    have hpfac : p.1.factorial = 1 := by
      rw [MultiIndex.factorial_def]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hpset i) with h | h <;> simp [h]
    have hmp1 : m p = 1 := by
      have hex : ∃ i : Fin N, p.1 i ≠ 0 := by
        by_contra h; push Not at h; exact hp1 (funext h)
      obtain ⟨i, hi⟩ := hex
      have h1 : 1 ≤ p.1 i := Nat.one_le_iff_ne_zero.mpr hi
      have h2 := hle_coord i
      have h3 : m p ≤ m p * p.1 i := Nat.le_mul_of_pos_right (m p) h1
      omega
    exact ⟨hpset, hpfac, hmp1⟩
  have hcol : collapsingFactor m = 1 := by
    rw [collapsingFactor_def, hm.2.2.1, hIfac, Nat.cast_one]
    have hden : ∏ p ∈ m.support.filter (fun p ↦ p.1 ≠ 0),
        ((m p).factorial : ℝ) * ((p.1.factorial : ℝ) ^ (m p)) = 1 := by
      refine Finset.prod_eq_one fun p hp ↦ ?_
      rw [Finset.mem_filter] at hp
      have ⟨_, hpfac, hmp1⟩ := hparts p hp.1 hp.2
      simp [hpfac, hmp1]
    rw [hden, div_one]
  have hcomb : combCoeff m = fundamentalCombCoeff m := by
    rw [rmk_hardy_combCoeff_factorization, hcol, mul_one]
  refine ⟨hIfac, hparts, hcol, hcomb, ?_⟩
  rw [clasCoeff_eq_combCoeff]
  exact hcomb

end

end Papers.arxiv_2212_10172
