module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Chopin, Mathieu Gerber,
   "Higher-order stochastic integration through cubic stratification", arXiv:2210.01554 (v1),
   https://arxiv.org/abs/2210.01554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Finset.MultiIndex
public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.WalshBasis
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Order.DenselyOrdered
import TauCeti.Probability.Moments.Variance

/-!
# Foundations for Higher-Order Stochastic Integration via Cubic Stratification

Foundational definitions and analytic/probabilistic lemmas for Chopin & Gerber (2022),
*Higher-order stochastic integration through cubic stratification* (`arXiv:2210.01554v1`), under
standard Lean axioms:

- Multi-index support cardinality `|\alpha|_0`, partial derivatives `D^\alpha g` on sets with
  unique differentiability and on the closed unit cube `[0, 1]^s` via `iteratedFDerivWithin`,
  higher-order permutation symmetry of `iteratedFDerivWithin`, the $\mathcal{C}^r([0,1]^s)$
  seminorm `\|g\|_r`, and the multivariate Lagrange Taylor formula (`eq:Taylor`, `eq:Taylor2`).
- Vanishing boundary class $\mathcal{C}^r_0([0, 1]^s)$.

## Main declarations

- `Papers.«arxiv-2210.01554».supportCard`, `Papers.«arxiv-2210.01554».partialDerivWithin`,
  `Papers.«arxiv-2210.01554».partialDerivCube`, `Papers.«arxiv-2210.01554».partialDeriv`,
  `Papers.«arxiv-2210.01554».crNorm`, `Papers.«arxiv-2210.01554».taylor_cube`,
  `Papers.«arxiv-2210.01554».IsVanishingCr`.

## Source correspondence

- `paper.tex:442-490` (`\label{sub:notTaylor}`, `\label{eq:Taylor}`, `\label{eq:Taylor2}`).
- `paper.tex:1172-1176` ($\mathcal{C}^r_0([0,1]^s)$).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff Topology Nat Pointwise

namespace Papers.arxiv_2210_01554

/-! ### Multi-indices and Support Cardinality -/

section MultiIndexSupport

variable {s : ℕ}

/-- The number of nonzero coordinates $|\alpha|_0$ of a multi-index $\alpha \in \mathbb{N}_0^s$. -/
def supportCard (α : MultiIndex s) : ℕ :=
  (Finset.univ.filter fun i : Fin s ↦ α i ≠ 0).card

/-- Defining formula of `supportCard`. -/
theorem supportCard_def (α : MultiIndex s) :
    supportCard α = (Finset.univ.filter fun i : Fin s ↦ α i ≠ 0).card := by
  rw [supportCard]

@[simp, grind =]
theorem supportCard_zero : supportCard (0 : MultiIndex s) = 0 := by
  simp [supportCard]

@[simp, grind =]
theorem supportCard_single {i : Fin s} {a : ℕ} (ha : a ≠ 0) :
    supportCard (Pi.single i a : MultiIndex s) = 1 := by
  rw [supportCard]
  have hfilt :
      (Finset.univ.filter fun j : Fin s ↦ (Pi.single i a : MultiIndex s) j ≠ 0) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hij : j = i
    · subst hij; simp [ha]
    · simp [hij]
  rw [hfilt, Finset.card_singleton]

/-- The support cardinality $|\alpha|_0$ of $\alpha \in \mathbb{N}_0^s$ is at most $s$. -/
theorem supportCard_le (α : MultiIndex s) : supportCard α ≤ s :=
  (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin s)

/-- The support cardinality $|\alpha|_0$ is bounded by the total degree $|\alpha|$. -/
theorem supportCard_le_degree (α : MultiIndex s) : supportCard α ≤ α.degree := by
  classical
  calc
    supportCard α = ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ α i ≠ 0), 1 := by
      simp [supportCard]
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ α i ≠ 0), α i :=
      Finset.sum_le_sum fun i hi ↦ Nat.pos_of_ne_zero (Finset.mem_filter.mp hi).2
    _ ≤ ∑ i : Fin s, α i :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ = α.degree := (MultiIndex.degree_def α).symm

/-- Canonical list of coordinate indices representing a multi-index `α`, repeating each
coordinate `i : Fin s` in increasing order `α i` times. -/
def dirList (α : MultiIndex s) : List (Fin s) :=
  (List.finRange s).flatMap fun i ↦ List.replicate (α i) i

/-- Defining formula of `dirList`. -/
theorem dirList_def (α : MultiIndex s) :
    dirList α = (List.finRange s).flatMap fun i ↦ List.replicate (α i) i := by
  rw [dirList]

private lemma sum_map_finRange {M : Type*} [AddCommMonoid M] (f : Fin s → M) :
    ((List.finRange s).map f).sum = ∑ i : Fin s, f i := by
  rw [Fin.sum_univ_def]

/-- The length of `dirList α` equals `α.degree`. -/
theorem length_dirList (α : MultiIndex s) : (dirList α).length = α.degree := by
  rw [dirList, List.length_flatMap, MultiIndex.degree_def]
  have hmap : List.map (fun a : Fin s ↦ (List.replicate (α a) a).length) (List.finRange s) =
      (List.finRange s).map α := by
    refine List.map_congr_left fun a _ ↦ ?_
    simp
  change (List.map (fun a : Fin s ↦ (List.replicate (α a) a).length) (List.finRange s)).sum = _
  rw [hmap, sum_map_finRange]

/-- Count of occurrences of each coordinate index in a map `f : Fin k → Fin s`. -/
def countFun {k : ℕ} (f : Fin k → Fin s) : MultiIndex s :=
  fun i ↦ (Finset.univ.filter fun j : Fin k ↦ f j = i).card

@[simp, grind =]
theorem countFun_apply {k : ℕ} (f : Fin k → Fin s) (i : Fin s) :
    countFun f i = (Finset.univ.filter fun j : Fin k ↦ f j = i).card := by
  rw [countFun]

/-- The total degree of `countFun f` for `f : Fin k → Fin s` equals `k`. -/
theorem degree_countFun {k : ℕ} (f : Fin k → Fin s) : (countFun f).degree = k := by
  rw [MultiIndex.degree_def]
  simp only [countFun_apply]
  rw [← Finset.card_biUnion]
  · have hun : (Finset.univ.biUnion fun i : Fin s ↦
        Finset.univ.filter fun j : Fin k ↦ f j = i) = Finset.univ := by
      ext j; simp
    rw [hun, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun x hxi hxj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxi hxj
      exact hij (hxi.symm.trans hxj)

private lemma count_dirList (α : MultiIndex s) (i : Fin s) :
    (dirList α).count i = α i := by
  rw [dirList, List.count_flatMap]
  have hmap : List.map (fun a : Fin s ↦ List.count i (List.replicate (α a) a)) (List.finRange s) =
      (List.finRange s).map (fun a : Fin s ↦ if a = i then α a else 0) := by
    refine List.map_congr_left fun a _ ↦ ?_
    by_cases hai : a = i
    · subst hai; simp
    · simp [List.count_replicate, hai]
  change (List.map (fun a : Fin s ↦ List.count i (List.replicate (α a) a))
    (List.finRange s)).sum = _
  rw [hmap, sum_map_finRange]
  simp

/-- Canonical index sequence `Fin α.degree → Fin s` listing coordinate `i` with
multiplicity `α i`. -/
def dirIndex (α : MultiIndex s) (k : Fin α.degree) : Fin s :=
  (dirList α)[k.1]'(by rw [length_dirList]; exact k.2)

/-- Canonical direction tuple `Fin α.degree → (Fin s → ℝ)` for multi-index `α`. -/
def dirTuple (α : MultiIndex s) : Fin α.degree → (Fin s → ℝ) :=
  fun k ↦ Pi.single (dirIndex α k) (1 : ℝ)

@[simp]
theorem dirTuple_apply (α : MultiIndex s) (k : Fin α.degree) :
    dirTuple α k = Pi.single (dirIndex α k) (1 : ℝ) := by
  rw [dirTuple]

@[simp]
theorem countFun_dirIndex (α : MultiIndex s) : countFun (dirIndex α) = α := by
  ext i
  rw [countFun_apply, ← count_dirList α i]
  let l := dirList α
  have hl : l = List.ofFn (fun k : Fin l.length ↦ l[k.1]) := (List.ofFn_getElem (xs := l)).symm
  have h1 : l.count i =
      ((List.finRange l.length).filter fun k : Fin l.length ↦ l[k.1] = i).length := by
    conv_lhs => rw [hl, List.ofFn_eq_map]
    rw [List.count_eq_length_filter, List.filter_map, List.length_map]
    rfl
  rw [h1]
  let e : Fin α.degree ≃ Fin l.length := finCongr (length_dirList α).symm
  have hcard : (Finset.univ.filter fun j : Fin α.degree ↦ dirIndex α j = i).card =
      (Finset.univ.filter fun k : Fin l.length ↦ l[k.1] = i).card := by
    refine Finset.card_bij (fun j _ ↦ e j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
      (fun k hk ↦ ⟨e.symm k, ?_, e.apply_symm_apply k⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hk
  rw [hcard]
  have hlist : ((List.finRange l.length).filter
      fun k : Fin l.length ↦ l[k.1] = i).toFinset =
      Finset.univ.filter fun k : Fin l.length ↦ l[k.1] = i := by
    ext k; simp
  rw [← hlist, List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]

/-- Two index maps `f, g : Fin k → Fin s` with equal coordinate counts differ by a
permutation of `Fin k`. -/
theorem exists_perm_of_countFun_eq {k : ℕ} {f g : Fin k → Fin s}
    (h : countFun f = countFun g) : ∃ σ : Equiv.Perm (Fin k), f ∘ σ = g := by
  classical
  have hcard : ∀ i : Fin s,
      (Finset.univ.filter fun j : Fin k ↦ f j = i).card =
      (Finset.univ.filter fun j : Fin k ↦ g j = i).card := fun i ↦ by
    have := congrFun h i
    simpa only [countFun_apply] using this
  let ef (i : Fin s) :
      {j : Fin k // f j = i} ≃ {j : Fin k // g j = i} :=
    Fintype.equivOfCardEq (by simpa [Fintype.card_subtype] using hcard i)
  let sf : Fin k ≃ Σ i : Fin s, {j : Fin k // f j = i} :=
    { toFun := fun j ↦ ⟨f j, j, rfl⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _, rfl⟩ ↦ rfl }
  let sg : Fin k ≃ Σ i : Fin s, {j : Fin k // g j = i} :=
    { toFun := fun j ↦ ⟨g j, j, rfl⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _, rfl⟩ ↦ rfl }
  let σ : Equiv.Perm (Fin k) :=
    sg.trans ((Equiv.sigmaCongrRight fun i ↦ (ef i).symm).trans sf.symm)
  refine ⟨σ, funext fun j ↦ ?_⟩
  simp only [σ, Function.comp_apply, Equiv.trans_apply, Equiv.sigmaCongrRight_apply]
  exact ((ef (g j)).symm ⟨j, rfl⟩).2

private lemma card_filter_restrict {k : ℕ} (S : Finset (Fin s)) (α : Fin s → ℕ)
    (hdeg : ∑ i ∈ S, α i = k) :
    (Finset.univ.filter fun f : Fin k → Fin s ↦
      (∀ j, f j ∈ S) ∧ ∀ i ∈ S, (Finset.univ.filter fun j : Fin k ↦ f j = i).card = α i).card =
      Nat.multinomial S α := by
  classical
  induction S using Finset.cons_induction generalizing k with
  | empty =>
    have hk : k = 0 := by simpa using hdeg.symm
    subst hk
    simp
  | cons a T haT ih =>
    rw [Finset.sum_cons] at hdeg
    rw [Nat.multinomial_cons haT]
    let P := (Finset.univ : Finset (Fin k)).powersetCard (α a)
    have hbij : (Finset.univ.filter fun f : Fin k → Fin s ↦
        (∀ j, f j ∈ Finset.cons a T haT) ∧
          ∀ i ∈ Finset.cons a T haT, (Finset.univ.filter fun j ↦ f j = i).card = α i).card =
        ∑ _A ∈ P, (Finset.univ.filter fun g : Fin (k - α a) → Fin s ↦
          (∀ j, g j ∈ T) ∧
            ∀ i ∈ T, (Finset.univ.filter fun j ↦ g j = i).card = α i).card := by
      rw [← Finset.card_sigma]
      let cEquiv (A : Finset (Fin k)) (hA : A ∈ P) :
          Fin (k - α a) ≃ {j : Fin k // j ∉ A} := by
        have hc : (Aᶜ : Finset (Fin k)).card = k - α a := by
          rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp hA).2]
        exact (Aᶜ.orderIsoOfFin hc).toEquiv.trans
          { toFun := fun x ↦ ⟨x.1, Finset.mem_compl.mp x.2⟩
            invFun := fun x ↦ ⟨x.1, Finset.mem_compl.mpr x.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      have hcVal : ∀ (A₁ A₂ : Finset (Fin k)) (h : A₁ = A₂) (hA₁ : A₁ ∈ P) (hA₂ : A₂ ∈ P)
          (r : Fin (k - α a)), (cEquiv A₁ hA₁ r).1 = (cEquiv A₂ hA₂ r).1 := by
        intro A₁ A₂ h _ _; subst h; intro _; rfl
      refine Finset.card_bij
        (fun f hf ↦
          let A := Finset.univ.filter fun j : Fin k ↦ f j = a
          have hA : A ∈ P := by
            rw [Finset.mem_powersetCard]
            exact ⟨Finset.subset_univ _,
              (Finset.mem_filter.mp hf).2.2 a (Finset.mem_cons_self a T)⟩
          ⟨A, fun r ↦ f ((cEquiv A hA r).1)⟩)
        (fun f hf ↦ ?_)
        (fun f₁ hf₁ f₂ _ heq ↦ ?_)
        (fun ⟨A, g⟩ hAg ↦ ?_)
      · rcases Finset.mem_filter.mp hf with ⟨_, hmem, hcnt⟩
        set A := Finset.univ.filter fun j : Fin k ↦ f j = a
        have hA : A ∈ P := Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, hcnt a (Finset.mem_cons_self a T)⟩
        rw [Finset.mem_sigma]
        refine ⟨hA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
        · intro r
          have hj := hmem (cEquiv A hA r).1
          have hne : f (cEquiv A hA r).1 ≠ a := fun he ↦
            (cEquiv A hA r).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
          exact (Finset.mem_cons.mp hj).resolve_left hne
        · intro i hiT
          have hia : i ≠ a := fun h ↦ haT (h ▸ hiT)
          rw [← hcnt i (Finset.mem_cons.mpr (Or.inr hiT))]
          refine Finset.card_bij (fun r _ ↦ (cEquiv A hA r).1)
            (fun r hr ↦ ?_)
            (fun r₁ _ r₂ _ h ↦ (cEquiv A hA).injective (Subtype.ext h))
            (fun j hj ↦ ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
            exact hr
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have hjA : j ∉ A := by
              simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
              rw [hj]; exact hia
            refine ⟨(cEquiv A hA).symm ⟨j, hjA⟩, ?_, by simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hsub : (cEquiv A hA ((cEquiv A hA).symm ⟨j, hjA⟩)).1 = j := by simp
            rwa [hcVal _ A rfl _ hA, hsub]
      · rcases Sigma.mk.inj_iff.mp heq with ⟨hAeq, hgeq⟩
        have hA1 : (Finset.univ.filter fun j : Fin k ↦ f₁ j = a) ∈ P :=
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
            (Finset.mem_filter.mp hf₁).2.2 a (Finset.mem_cons_self a T)⟩
        funext j
        by_cases hj : f₁ j = a
        · have hj2 : j ∈ Finset.univ.filter (fun x : Fin k ↦ f₂ x = a) := by
            rw [← hAeq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
          rw [hj, (Finset.mem_filter.mp hj2).2]
        · have hjA1 : j ∉ Finset.univ.filter (fun x : Fin k ↦ f₁ x = a) := by simp [hj]
          have hA2 : (Finset.univ.filter fun x : Fin k ↦ f₂ x = a) ∈ P := hAeq ▸ hA1
          have hfun : (fun r ↦ f₁ (cEquiv _ hA1 r).1) = (fun r ↦ f₂ (cEquiv _ hA2 r).1) :=
            eq_of_heq hgeq
          let r := (cEquiv _ hA1).symm ⟨j, hjA1⟩
          have hr1 : (cEquiv _ hA1 r).1 = j := by simp [r]
          have hr2 : (cEquiv _ hA2 r).1 = j := (hcVal _ _ hAeq.symm hA2 hA1 r).trans hr1
          have := congrFun hfun r
          simpa [hr1, hr2] using this
      · rcases Finset.mem_sigma.mp hAg with ⟨hA, hg⟩
        rcases Finset.mem_filter.mp hg with ⟨_, hgmem, hgcnt⟩
        let f : Fin k → Fin s := fun j ↦
          if hj : j ∈ A then a else g ((cEquiv A hA).symm ⟨j, hj⟩)
        have hfA : (Finset.univ.filter fun j : Fin k ↦ f j = a) = A := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
          by_cases hj : j ∈ A
          · simp [hj]
          · simp only [hj, ↓reduceDIte, iff_false]
            intro heq
            exact haT (heq ▸ hgmem _)
        refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · intro j
          dsimp only [f]
          split_ifs with hj
          · exact Finset.mem_cons_self a T
          · exact Finset.mem_cons.mpr (Or.inr (hgmem _))
        · intro i hi
          rcases Finset.mem_cons.mp hi with rfl | hiT
          · rw [hfA, (Finset.mem_powersetCard.mp hA).2]
          · have hia : i ≠ a := fun h ↦ haT (h ▸ hiT)
            rw [← hgcnt i hiT]
            refine Finset.card_bij
              (fun j hj ↦ (cEquiv A hA).symm ⟨j, fun hjA ↦ ?_⟩)
              (fun j hj ↦ ?_)
              (fun j₁ _ j₂ _ h ↦ ?_)
              (fun r hr ↦ ?_)
            · have hfj : f j = a := by simp [f, hjA]
              have hfi : f j = i := (Finset.mem_filter.mp hj).2
              exact hia (hfi.symm.trans hfj)
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              have hjA : j ∉ A := fun hjA ↦ hia (hj.symm.trans (by simp [f, hjA]))
              simpa [f, hjA] using hj
            · have := congrArg (cEquiv A hA) h
              simpa using congrArg Subtype.val this
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
              refine ⟨(cEquiv A hA r).1, ?_, by simp⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, (cEquiv A hA r).2,
                ↓reduceDIte]
              have hsub : (cEquiv A hA).symm ⟨(cEquiv A hA r).1, (cEquiv A hA r).2⟩ = r := by
                simp
              rwa [hsub]
        · refine Sigma.ext hfA (heq_of_eq ?_)
          funext r
          have hfP : (Finset.univ.filter fun j : Fin k ↦ f j = a) ∈ P := hfA ▸ hA
          change f (cEquiv _ hfP r).1 = g r
          rw [hcVal _ A hfA hfP hA]
          simp [f, (cEquiv A hA r).2]
    rw [hbij, Finset.sum_const, smul_eq_mul]
    have hP : P.card = (α a + ∑ i ∈ T, α i).choose (α a) := by
      simp [P, hdeg]
    rw [hP, ih (by omega)]

/-- The number of coordinate-index maps `f : Fin k → Fin s` with multiplicity vector `α`
(`|\alpha| = k`) equals the multinomial coefficient `k! / α!`. -/
theorem card_filter_countFun_eq {k : ℕ} (α : MultiIndex s) (hdeg : α.degree = k) :
    (Finset.univ.filter fun f : Fin k → Fin s ↦ countFun f = α).card =
      Nat.multinomial Finset.univ α := by
  rw [← card_filter_restrict Finset.univ α (by simpa [MultiIndex.degree_def] using hdeg)]
  congr 1
  ext f
  simp [funext_iff]

end MultiIndexSupport

/-! ### Higher-Order Symmetry of `iteratedFDerivWithin` -/

section IteratedSymmetry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma iteratedFDeriv_swap_zero_one {n : ℕ} {g : E → F} {x : E}
    (hg : ContDiffAt ℝ (n + 2 : ℕ) g x) (v : Fin (n + 2) → E) :
    iteratedFDeriv ℝ (n + 2) g x (v ∘ Equiv.swap 0 1) = iteratedFDeriv ℝ (n + 2) g x v := by
  let H : E → E [×n]→L[ℝ] F := iteratedFDeriv ℝ n g
  have hH : ContDiffAt ℝ (2 : ℕ) H x :=
    hg.iteratedFDeriv_right (m := (2 : ℕ)) (i := n) (by norm_cast; omega)
  have hsym := (hH.isSymmSndFDerivAt (by simp)).eq (v 0) (v 1)
  have htail : Fin.tail (Fin.tail (v ∘ Equiv.swap 0 1)) = Fin.tail (Fin.tail v) := by
    ext j
    simp only [Fin.tail, Function.comp_apply]
    have hne0 : j.succ.succ ≠ 0 := Fin.succ_ne_zero _
    have hne1 : j.succ.succ ≠ 1 := by
      intro h
      exact Fin.succ_ne_zero j (Fin.succ_inj.mp h)
    rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
  have hexpand : ∀ w : Fin (n + 2) → E,
      iteratedFDeriv ℝ (n + 2) g x w =
        fderiv ℝ (fderiv ℝ H) x (w 0) (w 1) (Fin.tail (Fin.tail w)) := by
    intro w
    let u := Fin.tail (Fin.tail w)
    have h1 : ∀ y : E, iteratedFDeriv ℝ (n + 1) g y (Fin.tail w) =
        fderiv ℝ H y (w 1) u := fun _ ↦ rfl
    have hdH1 : DifferentiableAt ℝ (fderiv ℝ H) x :=
      (hH.fderiv_right (m := (1 : ℕ)) (by norm_cast)).differentiableAt one_ne_zero
    have hd_eval : DifferentiableAt ℝ (fun y ↦ fderiv ℝ H y (w 1)) x :=
      hdH1.clm_apply (differentiableAt_const (w 1))
    have hd1 : DifferentiableAt ℝ (iteratedFDeriv ℝ (n + 1) g) x :=
      hg.differentiableAt_iteratedFDeriv (by norm_cast; omega)
    rw [hd1.iteratedFDeriv_succ_apply_left']
    have hfun : (fun y ↦ iteratedFDeriv ℝ (n + 1) g y (Fin.tail w)) =
        fun y ↦ (fderiv ℝ H y (w 1)) u := funext h1
    rw [hfun, fderiv_continuousMultilinear_apply_const_apply hd_eval u (w 0)]
    rw [fderiv_clm_apply hdH1 (differentiableAt_const (w 1))]
    simp [u]
  rw [hexpand (v ∘ Equiv.swap 0 1), hexpand v, htail]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  exact DFunLike.congr_fun hsym.symm _

/-- Any `C^n` map over `ℝ` has a permutation-symmetric `n`-th iterated Fréchet derivative at `x`. -/
theorem iteratedFDeriv_perm {n : ℕ} {g : E → F} {x : E}
    (hg : ContDiffAt ℝ n g x) (σ : Equiv.Perm (Fin n)) (v : Fin n → E) :
    iteratedFDeriv ℝ n g x (v ∘ σ) = iteratedFDeriv ℝ n g x v := by
  induction n generalizing x with
  | zero =>
    have hsub : v ∘ σ = v := Subsingleton.elim _ _
    rw [hsub]
  | succ m ih =>
    have hfix : ∀ (τ : Equiv.Perm (Fin (m + 1))) (_ : τ 0 = 0) (w : Fin (m + 1) → E),
        iteratedFDeriv ℝ (m + 1) g x (w ∘ τ) = iteratedFDeriv ℝ (m + 1) g x w := by
      intro τ hτ0 w
      let τ' : Equiv.Perm (Fin m) :=
        { toFun := fun j ↦ Fin.pred (τ j.succ) (by
            intro h
            exact Fin.succ_ne_zero j (τ.injective (h.trans hτ0.symm)))
          invFun := fun j ↦ Fin.pred (τ.symm j.succ) (by
            intro h
            have := congrArg τ h
            simp only [Equiv.apply_symm_apply, hτ0] at this
            exact Fin.succ_ne_zero j this)
          left_inv := fun j ↦ by simp
          right_inv := fun j ↦ by simp }
      have htail : Fin.tail (w ∘ τ) = Fin.tail w ∘ τ' := by
        ext j
        simp [Fin.tail, τ']
      obtain ⟨U, hU, hgU⟩ := hg.contDiffOn (m := (m + 1 : ℕ)) le_rfl (by simp)
      rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVopen, hxV⟩
      have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ m g) x :=
        hg.differentiableAt_iteratedFDeriv (by norm_cast; omega)
      rw [hd.iteratedFDeriv_succ_apply_left', hd.iteratedFDeriv_succ_apply_left']
      simp only [Function.comp_apply, hτ0, htail]
      have hev : (fun y ↦ iteratedFDeriv ℝ m g y (Fin.tail w ∘ τ')) =ᶠ[𝓝 x]
          (fun y ↦ iteratedFDeriv ℝ m g y (Fin.tail w)) := by
        filter_upwards [hVopen.mem_nhds hxV] with y hy
        have hgy : ContDiffAt ℝ (m : ℕ) g y :=
          ((hgU.mono hVU).contDiffAt (hVopen.mem_nhds hy)).of_le (by norm_cast; omega)
        exact ih hgy τ' (Fin.tail w)
      rw [hev.fderiv_eq]
    by_cases h0 : σ 0 = 0
    · exact hfix σ h0 v
    · cases m with
      | zero =>
        exact absurd (Fin.eq_zero (σ 0)) h0
      | succ p =>
        let k : Fin (p + 2) := σ 0
        let τ : Equiv.Perm (Fin (p + 2)) := Equiv.swap 0 k * σ
        have hτ0 : τ 0 = 0 := by simp [τ, k]
        have hσ : σ = Equiv.swap 0 k * τ := by
          ext j; simp [τ]
        have hswap : ∀ w : Fin (p + 2) → E,
            iteratedFDeriv ℝ (p + 2) g x (w ∘ Equiv.swap 0 k) =
              iteratedFDeriv ℝ (p + 2) g x w := by
          intro w
          by_cases hk1 : k = 1
          · rw [hk1]; exact iteratedFDeriv_swap_zero_one hg w
          · have h10 : (1 : Fin (p + 2)) ≠ 0 := by simp
            have hk0 : k ≠ 0 := h0
            have h1k : (1 : Fin (p + 2)) ≠ k := fun h ↦ hk1 h.symm
            have hdecomp : Equiv.swap (0 : Fin (p + 2)) k =
                Equiv.swap 1 k * (Equiv.swap 0 1 * Equiv.swap 1 k) := by
              ext j
              simp only [Equiv.Perm.coe_mul, Function.comp_apply]
              by_cases hj0 : j = 0
              · subst hj0
                rw [Equiv.swap_apply_left,
                  Equiv.swap_apply_of_ne_of_ne h10.symm hk0.symm,
                  Equiv.swap_apply_left, Equiv.swap_apply_left]
              · by_cases hj1 : j = 1
                · subst hj1
                  rw [Equiv.swap_apply_of_ne_of_ne h10 h1k,
                    Equiv.swap_apply_left,
                    Equiv.swap_apply_of_ne_of_ne hk0 hk1,
                    Equiv.swap_apply_right]
                · by_cases hjk : j = k
                  · subst hjk
                    rw [Equiv.swap_apply_right, Equiv.swap_apply_right,
                      Equiv.swap_apply_right,
                      Equiv.swap_apply_of_ne_of_ne h10.symm hk0.symm]
                  · rw [Equiv.swap_apply_of_ne_of_ne hj0 hjk,
                      Equiv.swap_apply_of_ne_of_ne hj1 hjk,
                      Equiv.swap_apply_of_ne_of_ne hj0 hj1,
                      Equiv.swap_apply_of_ne_of_ne hj1 hjk]
            have hfix1 : (Equiv.swap (1 : Fin (p + 2)) k) 0 = 0 :=
              Equiv.swap_apply_of_ne_of_ne h10.symm hk0.symm
            have hcomp : w ∘ Equiv.swap 0 k =
                ((w ∘ Equiv.swap 1 k) ∘ Equiv.swap 0 1) ∘ Equiv.swap 1 k := by
              rw [hdecomp]; rfl
            rw [hcomp, hfix (Equiv.swap 1 k) hfix1,
              iteratedFDeriv_swap_zero_one hg, hfix (Equiv.swap 1 k) hfix1]
        have hvσ : v ∘ σ = (v ∘ Equiv.swap 0 k) ∘ τ := by rw [hσ]; rfl
        rw [hvσ, hfix τ hτ0, hswap]

/-- On a domain `S` with `UniqueDiffOn ℝ S` and `x ∈ closure (interior S)`, the `n`-th iterated
Fréchet derivative within `S` of a `C^n` map `g` is symmetric under all permutations of `Fin n`. -/
theorem iteratedFDerivWithin_perm {n : ℕ} {g : E → F} {S : Set E} {x : E}
    (hg : ContDiffOn ℝ n g S) (hS : UniqueDiffOn ℝ S)
    (hcl : x ∈ closure (interior S)) (hx : x ∈ S)
    (σ : Equiv.Perm (Fin n)) (v : Fin n → E) :
    iteratedFDerivWithin ℝ n g S x (v ∘ σ) = iteratedFDerivWithin ℝ n g S x v := by
  obtain ⟨y, hy, y_lim⟩ := mem_closure_iff_seq_limit.mp hcl
  have hcont : ContinuousOn (iteratedFDerivWithin ℝ n g S) S :=
    hg.continuousOn_iteratedFDerivWithin le_rfl hS
  have hyS : ∀ k, y k ∈ S := fun k ↦ interior_subset (hy k)
  have htend : Tendsto (fun k ↦ iteratedFDerivWithin ℝ n g S (y k)) atTop
      (𝓝 (iteratedFDerivWithin ℝ n g S x)) :=
    (hcont x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨y_lim, Eventually.of_forall hyS⟩)
  have heval (w : Fin n → E) :
      Tendsto (fun k ↦ iteratedFDerivWithin ℝ n g S (y k) w) atTop
        (𝓝 (iteratedFDerivWithin ℝ n g S x w)) :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ E) F w).continuous.tendsto _).comp htend
  have heq : ∀ k,
      iteratedFDerivWithin ℝ n g S (y k) (v ∘ σ) = iteratedFDerivWithin ℝ n g S (y k) v := by
    intro k
    have hmem : S ∈ 𝓝 (y k) :=
      mem_of_superset (isOpen_interior.mem_nhds (hy k)) interior_subset
    have hgy : ContDiffAt ℝ n g (y k) := hg.contDiffAt hmem
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hS hgy (hyS k)]
    exact iteratedFDeriv_perm hgy σ v
  exact tendsto_nhds_unique (heval (v ∘ σ)) ((heval v).congr fun k ↦ (heq k).symm)

end IteratedSymmetry

/-! ### Unit Cube Geometry, Partial Derivatives, `‖g‖_r`, Taylor's Theorem, and `\mathcal{C}^r_0` -/

section PartialDerivativesAndTaylor

variable {s : ℕ}

/-- The closed unit cube `[0, 1]^s` has unique differentiability at every point. -/
theorem uniqueDiffOn_unitCube : UniqueDiffOn ℝ (QMC.unitCube s) := by
  rw [QMC.unitCube_def]
  exact UniqueDiffOn.univ_pi fun _ ↦ uniqueDiffOn_Icc_zero_one

/-- The closed unit cube `[0, 1]^s` is compact. -/
theorem isCompact_unitCube : IsCompact (QMC.unitCube s) := by
  rw [QMC.unitCube_def]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- The closed unit cube `[0, 1]^s` is convex. -/
theorem convex_unitCube : Convex ℝ (QMC.unitCube s) := by
  rw [QMC.unitCube_def]
  exact convex_pi fun _ _ ↦ convex_Icc (0 : ℝ) 1

/-- The closed unit cube `[0, 1]^s` contains `0`. -/
theorem zero_mem_unitCube : (0 : Fin s → ℝ) ∈ QMC.unitCube s := by
  rw [QMC.unitCube_def]
  intro _ _
  exact ⟨le_rfl, zero_le_one⟩

/-- The closure of the interior of `[0, 1]^s` equals `[0, 1]^s`. -/
theorem closure_interior_unitCube : closure (interior (QMC.unitCube s)) = QMC.unitCube s := by
  rw [QMC.unitCube_def, interior_pi_set finite_univ, closure_pi_set]
  ext x
  simp [interior_Icc, closure_Ioo (zero_ne_one' ℝ)]

/-- Membership in the topological boundary `∂([0, 1]^s)` (`frontier (QMC.unitCube s)`). -/
theorem mem_frontier_unitCube_iff {u : Fin s → ℝ} (hu : u ∈ QMC.unitCube s) :
    u ∈ frontier (QMC.unitCube s) ↔ ∃ i : Fin s, u i = 0 ∨ u i = 1 := by
  have hcl : closure (QMC.unitCube s) = QMC.unitCube s := isCompact_unitCube.isClosed.closure_eq
  rw [frontier, hcl, Set.mem_sdiff, and_iff_right hu]
  rw [QMC.unitCube_def, interior_pi_set finite_univ]
  simp only [Set.mem_pi, mem_univ, interior_Icc, mem_Ioo, forall_const, not_forall, not_and_or,
    not_lt]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨i, ?_⟩, fun ⟨i, hi⟩ ↦ ⟨i, ?_⟩⟩
  · have hui : u i ∈ Icc (0 : ℝ) 1 := by
      rw [QMC.unitCube_def] at hu
      exact hu i (mem_univ i)
    rcases hi with hi0 | hi1
    · exact Or.inl (le_antisymm hi0 hui.1)
    · exact Or.inr (le_antisymm hui.2 hi1)
  · rcases hi with hi0 | hi1
    · exact Or.inl hi0.le
    · exact Or.inr hi1.ge

/-- Partial derivative $D^\alpha g(u)$ within a set $S \subseteq \mathbb{R}^s$, defined via the
iterated Fréchet derivative `iteratedFDerivWithin` evaluated along `dirTuple α`. -/
def partialDerivWithin (α : MultiIndex s) (g : (Fin s → ℝ) → ℝ)
    (S : Set (Fin s → ℝ)) (u : Fin s → ℝ) : ℝ :=
  iteratedFDerivWithin ℝ α.degree g S u (dirTuple α)

/-- Partial derivative $D^\alpha g(u)$ on the closed unit cube $[0, 1]^s$ (`paper.tex:450-455`). -/
def partialDerivCube (α : MultiIndex s) (g : (Fin s → ℝ) → ℝ) (u : Fin s → ℝ) : ℝ :=
  partialDerivWithin α g (QMC.unitCube s) u

/-- Global partial derivative $D^\alpha g(x)$ on $\mathbb{R}^s$ (`paper.tex:1803`). -/
def partialDeriv (α : MultiIndex s) (g : (Fin s → ℝ) → ℝ) (x : Fin s → ℝ) : ℝ :=
  iteratedFDeriv ℝ α.degree g x (dirTuple α)

theorem partialDerivWithin_def (α : MultiIndex s) (g : (Fin s → ℝ) → ℝ)
    (S : Set (Fin s → ℝ)) (u : Fin s → ℝ) :
    partialDerivWithin α g S u = iteratedFDerivWithin ℝ α.degree g S u (dirTuple α) := by
  rw [partialDerivWithin]

theorem partialDerivCube_def (α : MultiIndex s) (g : (Fin s → ℝ) → ℝ) (u : Fin s → ℝ) :
    partialDerivCube α g u = partialDerivWithin α g (QMC.unitCube s) u := by
  rw [partialDerivCube]

theorem partialDeriv_def (α : MultiIndex s) (g : (Fin s → ℝ) → ℝ) (x : Fin s → ℝ) :
    partialDeriv α g x = iteratedFDeriv ℝ α.degree g x (dirTuple α) := by
  rw [partialDeriv]

private lemma iteratedFDerivWithin_of_eq_zero {d : ℕ} (hd : d = 0)
    (g : (Fin s → ℝ) → ℝ) (S : Set (Fin s → ℝ)) (u : Fin s → ℝ)
    (v : Fin d → Fin s → ℝ) :
    iteratedFDerivWithin ℝ d g S u v = g u := by
  subst hd; rfl

private lemma iteratedFDeriv_of_eq_zero {d : ℕ} (hd : d = 0)
    (g : (Fin s → ℝ) → ℝ) (x : Fin s → ℝ) (v : Fin d → Fin s → ℝ) :
    iteratedFDeriv ℝ d g x v = g x := by
  subst hd; rfl

@[simp, grind =]
theorem partialDerivWithin_zero (g : (Fin s → ℝ) → ℝ) (S : Set (Fin s → ℝ)) (u : Fin s → ℝ) :
    partialDerivWithin 0 g S u = g u :=
  iteratedFDerivWithin_of_eq_zero MultiIndex.degree_zero g S u (dirTuple 0)

@[simp, grind =]
theorem partialDerivCube_zero (g : (Fin s → ℝ) → ℝ) (u : Fin s → ℝ) :
    partialDerivCube 0 g u = g u := by
  simp [partialDerivCube]

@[simp, grind =]
theorem partialDeriv_zero (g : (Fin s → ℝ) → ℝ) (x : Fin s → ℝ) :
    partialDeriv 0 g x = g x :=
  iteratedFDeriv_of_eq_zero MultiIndex.degree_zero g x (dirTuple 0)

theorem partialDerivWithin_univ (α : MultiIndex s) (g : (Fin s → ℝ) → ℝ) (x : Fin s → ℝ) :
    partialDerivWithin α g univ x = partialDeriv α g x := by
  simp [partialDerivWithin, partialDeriv, iteratedFDerivWithin_univ]

private lemma iteratedFDerivWithin_unitCube_eq_of_deg {k : ℕ} {α : MultiIndex s}
    (hdeg : α.degree = k) {g : (Fin s → ℝ) → ℝ} {u : Fin s → ℝ}
    (hg : ContDiffOn ℝ k g (QMC.unitCube s)) (hu : u ∈ QMC.unitCube s)
    (f : Fin k → Fin s) (hcnt : countFun f = α) :
    iteratedFDerivWithin ℝ k g (QMC.unitCube s) u (fun j ↦ Pi.single (f j) (1 : ℝ)) =
      partialDerivCube α g u := by
  subst hdeg
  rw [partialDerivCube, partialDerivWithin]
  have hcnt' : countFun (dirIndex α) = countFun f := (countFun_dirIndex α).trans hcnt.symm
  obtain ⟨σ, hσ⟩ := exists_perm_of_countFun_eq hcnt'
  have hcl : u ∈ closure (interior (QMC.unitCube s)) := by
    rwa [closure_interior_unitCube]
  have hv : (fun j ↦ Pi.single (f j) (1 : ℝ)) = dirTuple α ∘ σ := by
    funext j
    simp only [Function.comp_apply, dirTuple_apply, ← hσ]
  rw [hv]
  exact iteratedFDerivWithin_perm hg uniqueDiffOn_unitCube hcl hu σ (dirTuple α)

/-- Any direction tuple `(j ↦ e_{f(j)})` whose coordinate counts equal `α` evaluates the same
symmetric iterated derivative on `[0, 1]^s` as `partialDerivCube α g u`. -/
theorem iteratedFDerivWithin_unitCube_eq_partialDerivCube {k : ℕ} {g : (Fin s → ℝ) → ℝ}
    {u : Fin s → ℝ} (hg : ContDiffOn ℝ k g (QMC.unitCube s)) (hu : u ∈ QMC.unitCube s)
    (f : Fin k → Fin s) :
    iteratedFDerivWithin ℝ k g (QMC.unitCube s) u (fun j ↦ Pi.single (f j) (1 : ℝ)) =
      partialDerivCube (countFun f) g u :=
  iteratedFDerivWithin_unitCube_eq_of_deg (degree_countFun f) hg hu f rfl

/-- Continuity of $D^\alpha g$ on $[0, 1]^s$ whenever $g \in \mathcal{C}^r([0, 1]^s)$ and
$|\alpha| \le r$. -/
theorem continuousOn_partialDerivCube {r : ℕ} {α : MultiIndex s} {g : (Fin s → ℝ) → ℝ}
    (hg : ContDiffOn ℝ r g (QMC.unitCube s)) (hα : α.degree ≤ r) :
    ContinuousOn (partialDerivCube α g) (QMC.unitCube s) := by
  have hcont : ContinuousOn (iteratedFDerivWithin ℝ α.degree g (QMC.unitCube s))
      (QMC.unitCube s) :=
    hg.continuousOn_iteratedFDerivWithin (by norm_cast) uniqueDiffOn_unitCube
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin α.degree ↦ Fin s → ℝ) ℝ
    (dirTuple α)).continuous.comp_continuousOn hcont

/-- Supremum norm $\sup_{u \in [0, 1]^s} |h(u)|$ on the closed unit cube $[0, 1]^s$. -/
def cubeSupNorm (h : (Fin s → ℝ) → ℝ) : ℝ :=
  sSup ((fun u ↦ |h u|) '' QMC.unitCube s)

theorem cubeSupNorm_def (h : (Fin s → ℝ) → ℝ) :
    cubeSupNorm h = sSup ((fun u ↦ |h u|) '' QMC.unitCube s) := by
  rw [cubeSupNorm]

theorem cubeSupNorm_nonneg (h : (Fin s → ℝ) → ℝ) : 0 ≤ cubeSupNorm h := by
  rw [cubeSupNorm]
  exact Real.sSup_nonneg fun y ⟨u, _, hy⟩ ↦ hy ▸ abs_nonneg (h u)

theorem abs_le_cubeSupNorm {h : (Fin s → ℝ) → ℝ} (hh : ContinuousOn h (QMC.unitCube s))
    {u : Fin s → ℝ} (hu : u ∈ QMC.unitCube s) :
    |h u| ≤ cubeSupNorm h := by
  rw [cubeSupNorm]
  exact le_csSup (isCompact_unitCube.image_of_continuousOn hh.abs).bddAbove ⟨u, hu, rfl⟩

theorem cubeSupNorm_le_iff {h : (Fin s → ℝ) → ℝ} (hh : ContinuousOn h (QMC.unitCube s))
    {B : ℝ} :
    cubeSupNorm h ≤ B ↔ ∀ u ∈ QMC.unitCube s, |h u| ≤ B := by
  rw [cubeSupNorm, csSup_le_iff (isCompact_unitCube.image_of_continuousOn hh.abs).bddAbove
    ⟨|h 0|, 0, zero_mem_unitCube, rfl⟩]
  constructor
  · intro hle u hu
    exact hle |h u| ⟨u, hu, rfl⟩
  · rintro hle _ ⟨u, hu, rfl⟩
    exact hle u hu

/-- The $\mathcal{C}^r([0, 1]^s)$ highest-order partial-derivative seminorm
$\|g\|_r := \max_{|\alpha| = r} \sup_{u \in [0, 1]^s} |D^\alpha g(u)|$ (`paper.tex:456`). -/
def crNorm (r : ℕ) (g : (Fin s → ℝ) → ℝ) : ℝ :=
  (Finset.piAntidiag Finset.univ r).fold max 0 fun α ↦ cubeSupNorm (partialDerivCube α g)

theorem crNorm_def (r : ℕ) (g : (Fin s → ℝ) → ℝ) :
    crNorm r g =
      (Finset.piAntidiag Finset.univ r).fold max 0 fun α ↦ cubeSupNorm (partialDerivCube α g) := by
  rw [crNorm]

theorem crNorm_nonneg (r : ℕ) (g : (Fin s → ℝ) → ℝ) : 0 ≤ crNorm r g := by
  rw [crNorm, Finset.le_fold_max]
  exact Or.inl le_rfl

/-- Pointwise bound $|D^\alpha g(u)| \le \|g\|_r$ for $|\alpha| = r$ and $u \in [0, 1]^s$. -/
theorem abs_partialDerivCube_le_crNorm {r : ℕ} {g : (Fin s → ℝ) → ℝ}
    (hg : ContDiffOn ℝ r g (QMC.unitCube s)) {α : MultiIndex s} (hα : α.degree = r)
    {u : Fin s → ℝ} (hu : u ∈ QMC.unitCube s) :
    |partialDerivCube α g u| ≤ crNorm r g := by
  have hmem : α ∈ Finset.piAntidiag Finset.univ r := by
    rw [Finset.mem_piAntidiag]
    exact ⟨by simpa [MultiIndex.degree_def] using hα, fun _ _ ↦ Finset.mem_univ _⟩
  have hsup : |partialDerivCube α g u| ≤ cubeSupNorm (partialDerivCube α g) :=
    abs_le_cubeSupNorm (continuousOn_partialDerivCube hg hα.le) hu
  refine hsup.trans ?_
  rw [crNorm, Finset.le_fold_max]
  exact Or.inr ⟨α, hmem, le_rfl⟩

/-- Upper bound criterion for $\|g\|_r$. -/
theorem crNorm_le_of_forall {r : ℕ} {g : (Fin s → ℝ) → ℝ}
    (hg : ContDiffOn ℝ r g (QMC.unitCube s)) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ α : MultiIndex s, α.degree = r → ∀ u ∈ QMC.unitCube s, |partialDerivCube α g u| ≤ B) :
    crNorm r g ≤ B := by
  rw [crNorm, Finset.fold_max_le]
  refine ⟨hB, fun α hα ↦ ?_⟩
  have hdeg : α.degree = r := by
    rw [MultiIndex.degree_def]
    exact (Finset.mem_piAntidiag.mp hα).1
  exact (cubeSupNorm_le_iff (continuousOn_partialDerivCube hg hdeg.le)).mpr (h α hdeg)

private lemma vec_eq_sum_pi_single (w : Fin s → ℝ) :
    w = ∑ i : Fin s, w i • Pi.single i (1 : ℝ) := by
  ext j
  simp [Pi.single_apply]

private lemma multilinear_apply_const_eq_sum_piAntidiag {k : ℕ} {g : (Fin s → ℝ) → ℝ}
    {y : Fin s → ℝ} (hg : ContDiffOn ℝ k g (QMC.unitCube s)) (hy : y ∈ QMC.unitCube s)
    (w : Fin s → ℝ) :
    iteratedFDerivWithin ℝ k g (QMC.unitCube s) y (fun _ : Fin k ↦ w) =
      (k ! : ℝ) * ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) k,
        (MultiIndex.factorial α : ℝ)⁻¹ * partialDerivCube α g y * MultiIndex.monomial w α := by
  classical
  let M := iteratedFDerivWithin ℝ k g (QMC.unitCube s) y
  have hw : (fun _ : Fin k ↦ w) = fun _ : Fin k ↦ ∑ i : Fin s, w i • Pi.single i (1 : ℝ) := by
    funext _; exact vec_eq_sum_pi_single w
  change M (fun _ : Fin k ↦ w) = _
  rw [hw, M.map_sum]
  have hterm : ∀ f : Fin k → Fin s,
      M (fun j ↦ w (f j) • Pi.single (f j) (1 : ℝ)) =
        MultiIndex.monomial w (countFun f) * partialDerivCube (countFun f) g y := by
    intro f
    rw [M.map_smul_univ, smul_eq_mul]
    congr 1
    · rw [MultiIndex.monomial_def]
      have huniv : (Finset.univ : Finset (Fin k)) =
          Finset.univ.biUnion fun i : Fin s ↦ Finset.univ.filter fun j : Fin k ↦ f j = i := by
        ext j; simp
      conv_lhs => rw [huniv]
      rw [Finset.prod_biUnion]
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hcongr : ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ f j = i), w (f j) =
            ∏ _j ∈ Finset.univ.filter (fun j : Fin k ↦ f j = i), w i :=
          Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
        rw [hcongr, Finset.prod_const, countFun_apply]
      · intro i _ i' _ hii'
        exact Finset.disjoint_left.mpr fun j hji hji' ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hji hji'
          exact hii' (hji.symm.trans hji')
    · exact iteratedFDerivWithin_unitCube_eq_partialDerivCube hg hy f
  simp_rw [hterm]
  have hmem : ∀ f ∈ (Finset.univ : Finset (Fin k → Fin s)),
      countFun f ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) k := fun f _ ↦ by
    rw [Finset.mem_piAntidiag]
    exact ⟨by simpa [MultiIndex.degree_def] using degree_countFun f, fun _ _ ↦ Finset.mem_univ _⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmem]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hdeg : MultiIndex.degree α = k := by
    rw [MultiIndex.degree_def]
    exact (Finset.mem_piAntidiag.mp hα).1
  have hcongr : ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin s ↦ countFun f = α),
      MultiIndex.monomial w (countFun f) * partialDerivCube (countFun f) g y =
      ∑ _f ∈ Finset.univ.filter (fun f : Fin k → Fin s ↦ countFun f = α),
        MultiIndex.monomial w α * partialDerivCube α g y :=
    Finset.sum_congr rfl fun f hf ↦ by rw [(Finset.mem_filter.mp hf).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_filter_countFun_eq α hdeg]
  have hspec : (MultiIndex.factorial α : ℝ) * (Nat.multinomial Finset.univ α : ℝ) = (k ! : ℝ) := by
    have hnat := Nat.multinomial_spec Finset.univ α
    rw [← MultiIndex.factorial_def, ← MultiIndex.degree_def, hdeg] at hnat
    exact_mod_cast hnat
  have hfac_ne : (MultiIndex.factorial α : ℝ) ≠ 0 := MultiIndex.cast_factorial_ne_zero α
  calc
    (Nat.multinomial Finset.univ α : ℝ) * (MultiIndex.monomial w α * partialDerivCube α g y)
      = ((MultiIndex.factorial α : ℝ) * (Nat.multinomial Finset.univ α : ℝ)) *
          ((MultiIndex.factorial α : ℝ)⁻¹ * partialDerivCube α g y * MultiIndex.monomial w α) := by
        field_simp [hfac_ne]
    _ = (k ! : ℝ) * ((MultiIndex.factorial α : ℝ)⁻¹ * partialDerivCube α g y *
          MultiIndex.monomial w α) := by
        rw [hspec]

private lemma iteratedDerivWithin_line_unitCube {r k : ℕ} {g : (Fin s → ℝ) → ℝ}
    {u v : Fin s → ℝ} (hg : ContDiffOn ℝ r g (QMC.unitCube s)) (hk : k ≤ r)
    (hu : u ∈ QMC.unitCube s) (hv : v ∈ QMC.unitCube s) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin k (fun τ : ℝ ↦ g (u + τ • (v - u))) (Icc (0 : ℝ) 1) t =
      (k ! : ℝ) * ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) k,
        (MultiIndex.factorial α : ℝ)⁻¹ * partialDerivCube α g (u + t • (v - u)) *
          MultiIndex.monomial (v - u) α := by
  let γ : ℝ →ᴬ[ℝ] (Fin s → ℝ) := ContinuousAffineMap.lineMap u v
  have hγ_apply : ∀ τ : ℝ, γ τ = u + τ • (v - u) := fun τ ↦ by
    simp [γ, ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_module', add_comm]
  have hγ_mem : ∀ τ ∈ Icc (0 : ℝ) 1, u + τ • (v - u) ∈ QMC.unitCube s := fun τ hτ ↦ by
    have hseg : u + τ • (v - u) = (1 - τ) • u + τ • v := by
      ext i; simp; ring
    rw [hseg]
    exact convex_unitCube hu hv (sub_nonneg.mpr hτ.2) hτ.1 (by ring)
  have hsub : Icc (0 : ℝ) 1 ⊆ γ ⁻¹' QMC.unitCube s := fun τ hτ ↦ by
    change γ τ ∈ QMC.unitCube s
    rw [hγ_apply]
    exact hγ_mem τ hτ
  have hp : HasFTaylorSeriesUpToOn r (g ∘ γ)
      (fun τ m ↦ (ftaylorSeriesWithin ℝ g (QMC.unitCube s) (γ τ) m).compContinuousLinearMap
        fun _ ↦ γ.contLinear)
      (Icc (0 : ℝ) 1) :=
    ((hg.ftaylorSeriesWithin uniqueDiffOn_unitCube).comp_continuousAffineMap γ).mono hsub
  have heq := hp.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := k) (by norm_cast)
    uniqueDiffOn_Icc_zero_one ht
  have hfun : (fun τ : ℝ ↦ g (u + τ • (v - u))) = g ∘ γ := by
    funext τ; simp [hγ_apply]
  rw [hfun, iteratedDerivWithin_eq_iteratedFDerivWithin, ← heq]
  have hlin : ∀ c : ℝ, γ.contLinear c = c • (v - u) := fun c ↦ by
    simp [γ]
  have hdir : (fun _ : Fin k ↦ γ.contLinear (1 : ℝ)) = fun _ : Fin k ↦ v - u := by
    funext _; simp [hlin]
  change iteratedFDerivWithin ℝ k g (QMC.unitCube s) (γ t) (fun _ ↦ γ.contLinear 1) = _
  rw [hdir, hγ_apply]
  exact multilinear_apply_const_eq_sum_piAntidiag (hg.of_le (by norm_cast)) (hγ_mem t ht) (v - u)

/-- **Multivariate Lagrange Taylor Formula on `[0, 1]^s`** (`eq:Taylor`–`eq:Taylor2`,
`paper.tex:462-469`): for any $r \ge 1$, $g \in \mathcal{C}^r([0, 1]^s)$, and $u, v \in [0, 1]^s$,
there exists $\tau \in [0, 1]$ such that
$$g(v) = \sum_{l=0}^{r-1} \sum_{|\alpha|=l} (v - u)^\alpha \frac{D^\alpha g(u)}{\alpha!}
  + \sum_{|\alpha|=r} \frac{D^\alpha g(u + \tau (v - u))}{\alpha!} (v - u)^\alpha.$$ -/
theorem taylor_cube {r : ℕ} (hr : 1 ≤ r) {g : (Fin s → ℝ) → ℝ}
    (hg : ContDiffOn ℝ r g (QMC.unitCube s)) {u v : Fin s → ℝ}
    (hu : u ∈ QMC.unitCube s) (hv : v ∈ QMC.unitCube s) :
    ∃ τ ∈ Icc (0 : ℝ) 1,
      g v =
        (∑ l ∈ Finset.range r, ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) l,
          MultiIndex.monomial (v - u) α *
            (partialDerivCube α g u / (MultiIndex.factorial α : ℝ))) +
        ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) r,
          (partialDerivCube α g (u + τ • (v - u)) / (MultiIndex.factorial α : ℝ)) *
            MultiIndex.monomial (v - u) α := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨m, rfl⟩
  let lineFn : ℝ → ℝ := fun t ↦ g (u + t • (v - u))
  have hlineFn : ContDiffOn ℝ (m + 1 : ℕ) lineFn (Icc (0 : ℝ) 1) := by
    have hline : ContDiff ℝ (m + 1 : ℕ) (fun t : ℝ ↦ u + t • (v - u)) :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    refine hg.comp hline.contDiffOn fun t ht ↦ ?_
    have hseg : (u + t • (v - u)) = (1 - t) • u + t • v := by
      ext i; simp; ring
    rw [hseg]
    exact convex_unitCube hu hv (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have huIcc : uIcc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := uIcc_of_le zero_le_one
  have huIoo : uIoo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := uIoo_of_lt zero_lt_one
  have hd :
      DifferentiableOn ℝ (iteratedDerivWithin m lineFn (uIcc (0 : ℝ) 1)) (uIoo (0 : ℝ) 1) := by
    rw [huIcc, huIoo]
    exact (hlineFn.differentiableOn_iteratedDerivWithin (by norm_cast; omega)
      uniqueDiffOn_Icc_zero_one).mono Ioo_subset_Icc_self
  obtain ⟨τ, hτ_open, hlag⟩ := taylor_mean_remainder_lagrange (x₀ := (0 : ℝ)) (x := 1)
    zero_ne_one (by rw [huIcc]; exact hlineFn.of_succ) hd
  rw [huIcc] at hlag
  rw [huIoo] at hτ_open
  have hτ : τ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hτ_open
  refine ⟨τ, hτ, ?_⟩
  have hlineFn1 : lineFn 1 = g v := by simp [lineFn]
  have heval : taylorWithinEval lineFn m (Icc (0 : ℝ) 1) 0 1 =
      ∑ l ∈ Finset.range (m + 1), ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) l,
        MultiIndex.monomial (v - u) α *
          (partialDerivCube α g u / (MultiIndex.factorial α : ℝ)) := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl_le : l ≤ m + 1 := Nat.le_of_lt (Finset.mem_range.mp hl)
    rw [iteratedDerivWithin_line_unitCube hg hl_le hu hv ⟨le_rfl, zero_le_one⟩]
    have hlfac : (l ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    simp only [sub_zero, one_pow, mul_one, zero_smul, add_zero, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hlfac, one_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    ring
  have hrem : iteratedDerivWithin (m + 1) lineFn (Icc (0 : ℝ) 1) τ * (1 - 0 : ℝ) ^ (m + 1) /
      ((m + 1)! : ℝ) =
      ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) (m + 1),
        (partialDerivCube α g (u + τ • (v - u)) / (MultiIndex.factorial α : ℝ)) *
          MultiIndex.monomial (v - u) α := by
    rw [iteratedDerivWithin_line_unitCube hg le_rfl hu hv hτ]
    have hmfac : ((m + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp only [sub_zero, one_pow, mul_one]
    rw [mul_div_right_comm, div_self hmfac, one_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    ring
  linarith [hlag, hlineFn1, heval, hrem]

/-- Vanishing boundary smoothness class $\mathcal{C}^r_0([0, 1]^s)$ (`paper.tex:1172-1176`):
functions $f \in \mathcal{C}^r([0, 1]^s)$ whose partial derivatives $D^\alpha f(u)$ of all orders
$|\alpha| \le r$ vanish at every boundary point $u \in \partial [0, 1]^s$. -/
def IsVanishingCr (r : ℕ) (f : (Fin s → ℝ) → ℝ) : Prop :=
  ContDiffOn ℝ r f (QMC.unitCube s) ∧
    ∀ α : MultiIndex s, α.degree ≤ r →
      ∀ u ∈ frontier (QMC.unitCube s), partialDerivCube α f u = 0

@[simp, grind =]
theorem isVanishingCr_iff {r : ℕ} {f : (Fin s → ℝ) → ℝ} :
    IsVanishingCr r f ↔
      ContDiffOn ℝ r f (QMC.unitCube s) ∧
        ∀ α : MultiIndex s, α.degree ≤ r →
          ∀ u ∈ frontier (QMC.unitCube s), partialDerivCube α f u = 0 := by
  rw [IsVanishingCr]

end PartialDerivativesAndTaylor

end Papers.arxiv_2210_01554
