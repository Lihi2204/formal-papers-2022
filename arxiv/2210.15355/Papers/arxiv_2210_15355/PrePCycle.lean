module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheryl E. Praeger, Enoch Suleiman, "On the
   proportion of elements of prime order in finite symmetric groups", arXiv:2210.15355,
   https://arxiv.org/abs/2210.15355. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15355.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $p$-Regular, $p$-Singular, and Pre-$p$-Cycle Sets and Proportions in $S_n$

This module formalizes the $p$-regular, $p$-singular, and pre-$p$-cycle sets and proportions from
Section 1.2 of the paper, proves the cycle-length characterization of
$p$-regularity, establishes the Niemeyer–Popiel–Praeger pre-$p$-cycle identity
$\mathrm{pre}_p(n) = s_{\neg p}(n - p) / p$ (`[NPP10, Lemma 3.1(ii)]`), and proves the direct
containment and proportion inequalities comparing $p$-cycles to pre-$p$-cycles and prime-order
elements to $p$-singular elements.

## Main declarations

- `Papers.arxiv_2210_15355.pRegularSet`, `Papers.arxiv_2210_15355.pRegularProp`,
  `Papers.arxiv_2210_15355.mem_pRegularSet_iff_cycleType`:
  $p$-regular permutations (order coprime to $p$, equivalently no cycle length divisible by $p$)
  and their proportion $s_{\neg p}(n)$.
- `Papers.arxiv_2210_15355.pSingularSet`, `Papers.arxiv_2210_15355.pSingularProp`,
  `Papers.arxiv_2210_15355.pSingularProp_eq_one_sub_pRegularProp`,
  `Papers.arxiv_2210_15355.primeOrderProp_le_pSingularProp`:
  $p$-singular permutations (order divisible by $p$), proportion $1 - s_{\neg p}(n)$, and the
  inequality $\rho_p(n) \le 1 - s_{\neg p}(n)$.
- `Papers.arxiv_2210_15355.prePCycleSet`, `Papers.arxiv_2210_15355.prePCycleProp`,
  `Papers.arxiv_2210_15355.card_prePCycleSet`, `Papers.arxiv_2210_15355.prePCycleProp_eq`,
  `Papers.arxiv_2210_15355.pCycleSet_subset_prePCycleSet`,
  `Papers.arxiv_2210_15355.pCycleProp_le_prePCycleProp`:
  pre-$p$-cycles (one $p$-cycle and all other cycle lengths coprime to $p$), their exact
  proportion $s_{\neg p}(n - p) / p$, and comparison with $p$-cycles.

## Source correspondence

All references are to `main.tex` (`arXiv:2210.15355v1`),
Section 1.2 (`\label{sec:algs}`, lines 100–116):
- Line 108 (`s_{\neg p}(n)` equivalence and `[NPP10, Lemma 3.1(ii)]`):
  `mem_pRegularSet_iff_cycleType`, `prePCycleSet`, `prePCycleProp`, `card_prePCycleSet`,
  `prePCycleProp_eq`.
- Line 112 (comparison with $p$-cycles):
  `pCycleSet_subset_prePCycleSet`, `pCycleProp_le_prePCycleProp`.
- Lines 114–115 ($p$-singular proportion $1 - s_{\neg p}(n)$ and comparison with $\rho_p(n)$):
  `pSingularProp_eq_one_sub_pRegularProp`, `primeOrderProp_le_pSingularProp`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2210_15355

open Equiv (Perm)

section RegularAndSingularDefs

variable (α : Type*) [Fintype α] [DecidableEq α]

/-- The finset of $p$-regular permutations in $\mathrm{Sym}(\alpha)$, i.e., permutations whose
order is coprime to $p$. -/
noncomputable def pRegularSet (p : ℕ) : Finset (Perm α) :=
  Finset.univ.filter fun g : Perm α ↦ Nat.Coprime (orderOf g) p

/-- Definitional expansion of `pRegularSet`. -/
lemma pRegularSet_def (p : ℕ) :
    pRegularSet α p = Finset.univ.filter fun g : Perm α ↦ Nat.Coprime (orderOf g) p := by rfl

variable {α}

/-- Membership in `pRegularSet α p` holds iff `Nat.Coprime (orderOf g) p`. -/
@[simp, grind =]
lemma mem_pRegularSet {p : ℕ} {g : Perm α} :
    g ∈ pRegularSet α p ↔ Nat.Coprime (orderOf g) p := by
  simp [pRegularSet_def]

/-- For prime $p$, a permutation is $p$-regular iff no cycle length in `g.cycleType` is divisible
by $p$ (`main.tex`, line 108). -/
theorem mem_pRegularSet_iff_cycleType {p : ℕ} (hp : p.Prime) {g : Perm α} :
    g ∈ pRegularSet α p ↔ ∀ c ∈ g.cycleType, ¬ p ∣ c := by
  rw [mem_pRegularSet, Nat.coprime_comm, hp.coprime_iff_not_dvd]
  constructor
  · intro hndvd c hc hdvd
    exact hndvd (hdvd.trans (Equiv.Perm.dvd_of_mem_cycleType hc))
  · intro hndvd hdvd
    rw [← Equiv.Perm.lcm_cycleType] at hdvd
    have hlcm_dvd_prod : g.cycleType.lcm ∣ g.cycleType.prod :=
      Multiset.lcm_dvd.mpr fun c hc ↦ Multiset.dvd_prod hc
    have hprod_dvd : p ∣ g.cycleType.prod := hdvd.trans hlcm_dvd_prod
    obtain ⟨l, hl⟩ := Quotient.exists_rep g.cycleType
    have hlprod : p ∣ l.prod := by simpa [← hl] using hprod_dvd
    obtain ⟨c, hc, hdc⟩ := hp.prime.dvd_prod_iff.mp hlprod
    exact hndvd c (hl ▸ hc) hdc

/-- Every equivalence `e : α ≃ β` preserves the number of $p$-regular permutations. -/
theorem card_pRegularSet_permCongr {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ≃ β) (p : ℕ) :
    (pRegularSet α p).card = (pRegularSet β p).card := by
  refine Finset.card_bij (fun g _ ↦ e.permCongrHom g) (fun g hg ↦ ?_) ?_ fun h hh ↦ ?_
  · rw [mem_pRegularSet] at hg ⊢
    rwa [e.permCongrHom.orderOf_eq]
  · intro g₁ _ g₂ _ h
    exact e.permCongrHom.injective h
  · refine ⟨e.permCongrHom.symm h, mem_pRegularSet.mpr ?_, by ext x; simp⟩
    rw [e.permCongrHom.symm.orderOf_eq]
    exact mem_pRegularSet.mp hh

/-- The proportion $s_{\neg p}(n)$ of $p$-regular permutations in $S_n$. -/
noncomputable def pRegularProp (p n : ℕ) : ℚ :=
  ((pRegularSet (Fin n) p).card : ℚ) / (n.factorial : ℚ)

/-- Definitional expansion of `pRegularProp`. -/
lemma pRegularProp_def (p n : ℕ) :
    pRegularProp p n = ((pRegularSet (Fin n) p).card : ℚ) / (n.factorial : ℚ) := by rfl

/-- $s_{\neg p}(n) \ge 0$. -/
lemma pRegularProp_nonneg (p n : ℕ) : 0 ≤ pRegularProp p n := by
  rw [pRegularProp_def]
  positivity

/-- $s_{\neg p}(n) \le 1$. -/
lemma pRegularProp_le_one (p n : ℕ) : pRegularProp p n ≤ 1 := by
  rw [pRegularProp_def]
  have hfac_pos : (0 : ℚ) < (n.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [div_le_one hfac_pos]
  exact_mod_cast (Finset.card_le_univ (pRegularSet (Fin n) p)).trans_eq
    (by simp [Fintype.card_perm])

/-- On any finite type `α` of cardinality `n`, `|(pRegularSet α p)| / n! = pRegularProp p n`. -/
theorem pRegularProp_eq_div_of_card_eq {n : ℕ} (hα : Fintype.card α = n) (p : ℕ) :
    ((pRegularSet α p).card : ℚ) / (n.factorial : ℚ) = pRegularProp p n := by
  rw [pRegularProp_def, card_pRegularSet_permCongr (Fintype.equivFinOfCardEq hα) p]

/-- At $n = 0$, $s_{\neg p}(0) = 1$. -/
@[simp]
lemma pRegularProp_zero (p : ℕ) : pRegularProp p 0 = 1 := by
  have heq : pRegularSet (Fin 0) p = Finset.univ := by
    ext g
    have hg1 : g = 1 := Subsingleton.elim g 1
    simp [hg1]
  rw [pRegularProp_def, heq, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  simp

/-- At $n = 1$, $s_{\neg p}(1) = 1$. -/
@[simp]
lemma pRegularProp_one (p : ℕ) : pRegularProp p 1 = 1 := by
  have heq : pRegularSet (Fin 1) p = Finset.univ := by
    ext g
    have hg1 : g = 1 := Subsingleton.elim g 1
    simp [hg1]
  rw [pRegularProp_def, heq, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  simp

variable (α)

/-- The finset of $p$-singular permutations in $\mathrm{Sym}(\alpha)$, i.e., permutations whose
order is a multiple of $p$. -/
noncomputable def pSingularSet (p : ℕ) : Finset (Perm α) :=
  Finset.univ.filter fun g : Perm α ↦ p ∣ orderOf g

/-- Definitional expansion of `pSingularSet`. -/
lemma pSingularSet_def (p : ℕ) :
    pSingularSet α p = Finset.univ.filter fun g : Perm α ↦ p ∣ orderOf g := by rfl

variable {α}

/-- Membership in `pSingularSet α p` holds iff `p ∣ orderOf g`. -/
@[simp, grind =]
lemma mem_pSingularSet {p : ℕ} {g : Perm α} : g ∈ pSingularSet α p ↔ p ∣ orderOf g := by
  simp [pSingularSet_def]

/-- For prime $p$, a permutation is $p$-singular iff it is not $p$-regular. -/
lemma mem_pSingularSet_iff_notMem_pRegularSet {p : ℕ} (hp : p.Prime) {g : Perm α} :
    g ∈ pSingularSet α p ↔ g ∉ pRegularSet α p := by
  rw [mem_pSingularSet, mem_pRegularSet, Nat.coprime_comm, hp.coprime_iff_not_dvd, not_not]

/-- The proportion of $p$-singular permutations in $S_n$. -/
noncomputable def pSingularProp (p n : ℕ) : ℚ :=
  ((pSingularSet (Fin n) p).card : ℚ) / (n.factorial : ℚ)

/-- Definitional expansion of `pSingularProp`. -/
lemma pSingularProp_def (p n : ℕ) :
    pSingularProp p n = ((pSingularSet (Fin n) p).card : ℚ) / (n.factorial : ℚ) := by rfl

/-- For prime $p$, the proportion of $p$-singular elements in $S_n$ equals $1 - s_{\neg p}(n)$
(`main.tex`, line 114). -/
theorem pSingularProp_eq_one_sub_pRegularProp {p : ℕ} (hp : p.Prime) (n : ℕ) :
    pSingularProp p n = 1 - pRegularProp p n := by
  have hpart : (pSingularSet (Fin n) p).card + (pRegularSet (Fin n) p).card = n.factorial := by
    have h1 : pSingularSet (Fin n) p =
        Finset.univ.filter fun g : Perm (Fin n) ↦ ¬ Nat.Coprime (orderOf g) p := by
      ext g
      simp only [mem_pSingularSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Nat.coprime_comm, hp.coprime_iff_not_dvd, not_not]
    rw [h1, pRegularSet_def]
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Perm (Fin n)))) (p := fun g ↦ Nat.Coprime (orderOf g) p)
    rw [add_comm] at hsum
    simpa [Fintype.card_perm] using hsum
  have hq : ((pSingularSet (Fin n) p).card : ℚ) + ((pRegularSet (Fin n) p).card : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast hpart
  have hnf0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [pSingularProp_def, pRegularProp_def]
  field_simp [hnf0]
  linarith

/-- Every element of prime order $p$ is $p$-singular, so $\rho_p(n) \le 1 - s_{\neg p}(n)$. -/
theorem primeOrderProp_le_pSingularProp (p n : ℕ) :
    primeOrderProp p n ≤ pSingularProp p n := by
  rw [primeOrderProp_def, pSingularProp_def]
  gcongr
  intro g hg
  rw [mem_primeOrderSet] at hg
  rw [mem_pSingularSet, hg]

end RegularAndSingularDefs

section PrePCycles

section

variable (α : Type*) [Fintype α] [DecidableEq α]

/-- The finset of pre-$p$-cycles in $\mathrm{Sym}(\alpha)$, i.e., permutations having a unique cycle
of length $p$ and all other cycle lengths coprime to $p$
(`main.tex`, line 108). -/
def prePCycleSet (p : ℕ) : Finset (Perm α) :=
  Finset.univ.filter fun g : Perm α ↦
    g.cycleType.count p = 1 ∧ ∀ c ∈ g.cycleType, c = p ∨ Nat.Coprime c p

/-- Definitional expansion of `prePCycleSet`. -/
lemma prePCycleSet_def (p : ℕ) :
    prePCycleSet α p = Finset.univ.filter fun g : Perm α ↦
      g.cycleType.count p = 1 ∧ ∀ c ∈ g.cycleType, c = p ∨ Nat.Coprime c p := by rfl

variable {α}

/-- Membership in `prePCycleSet α p`. -/
@[simp, grind =]
lemma mem_prePCycleSet {p : ℕ} {g : Perm α} :
    g ∈ prePCycleSet α p ↔
      g.cycleType.count p = 1 ∧ ∀ c ∈ g.cycleType, c = p ∨ Nat.Coprime c p := by
  simp [prePCycleSet_def]

end

/-- The proportion of pre-$p$-cycles in $S_n$. -/
def prePCycleProp (p n : ℕ) : ℚ :=
  ((prePCycleSet (Fin n) p).card : ℚ) / (n.factorial : ℚ)

/-- Definitional expansion of `prePCycleProp`. -/
lemma prePCycleProp_def (p n : ℕ) :
    prePCycleProp p n = ((prePCycleSet (Fin n) p).card : ℚ) / (n.factorial : ℚ) := by rfl

/-- `prePCycleProp p n ≥ 0`. -/
lemma prePCycleProp_nonneg (p n : ℕ) : 0 ≤ prePCycleProp p n := by
  rw [prePCycleProp_def]
  positivity

private noncomputable def complPRegular (n p : ℕ) (c : Perm (Fin n)) : Finset (Perm (Fin n)) :=
  (pRegularSet (Fin n) p).filter fun g' ↦ ∀ x ∈ c.support, g' x = x

private lemma mem_complPRegular {n p : ℕ} {c g' : Perm (Fin n)} :
    g' ∈ complPRegular n p c ↔ g' ∈ pRegularSet (Fin n) p ∧ ∀ x ∈ c.support, g' x = x := by
  simp [complPRegular]

private lemma inv_complPRegular {n : ℕ} {c g' : Perm (Fin n)}
    (hfix : ∀ y ∈ c.support, g' y = y) (x : Fin n) :
    g' x ∉ c.support ↔ x ∉ c.support := by
  refine ⟨fun hx hxs ↦ hx (by rwa [hfix x hxs]), fun hx hgx ↦ ?_⟩
  exact hx (g'.injective (hfix (g' x) hgx) ▸ hgx)

private lemma card_complPRegular {n p : ℕ} {c : Perm (Fin n)} (hc : c.support.card = p) :
    (complPRegular n p c).card = (pRegularSet (Fin (n - p)) p).card := by
  have hsubcard : Fintype.card {x : Fin n // x ∉ c.support} = n - p := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hc]
  rw [← card_pRegularSet_permCongr (Fintype.equivFinOfCardEq hsubcard) p]
  refine Finset.card_bij (fun g' hg' ↦
      Equiv.Perm.subtypePerm g' (fun x ↦ inv_complPRegular (mem_complPRegular.mp hg').2 x))
    ?_ ?_ ?_
  · intro g' hg'
    rw [mem_pRegularSet]
    have hreg := (mem_pRegularSet.mp (mem_complPRegular.mp hg').1)
    have hdvd : orderOf (Equiv.Perm.subtypePerm g' (p := fun x ↦ x ∉ c.support)
        (fun x ↦ inv_complPRegular (mem_complPRegular.mp hg').2 x)) ∣ orderOf g' := by
      rw [orderOf_dvd_iff_pow_eq_one]
      ext ⟨x, hx⟩
      simp only [Equiv.Perm.subtypePerm_pow, Equiv.Perm.subtypePerm_apply, Equiv.Perm.one_apply]
      rw [pow_orderOf_eq_one, Equiv.Perm.one_apply]
    exact hreg.coprime_dvd_left hdvd
  · intro g₁ hg₁ g₂ hg₂ heq
    ext x
    by_cases hx : x ∈ c.support
    · rw [(mem_complPRegular.mp hg₁).2 x hx, (mem_complPRegular.mp hg₂).2 x hx]
    · exact congrArg Fin.val (Subtype.ext_iff.mp (congrArg (fun u ↦ u ⟨x, hx⟩) heq))
  · intro u hu
    rw [mem_pRegularSet] at hu
    have hfix : ∀ y ∈ c.support, (Equiv.Perm.ofSubtype u) y = y := fun y hy ↦
      Equiv.Perm.ofSubtype_apply_of_not_mem u (not_not.mpr hy)
    refine ⟨Equiv.Perm.ofSubtype u, mem_complPRegular.mpr ⟨mem_pRegularSet.mpr ?_, hfix⟩, ?_⟩
    · have hord : orderOf (Equiv.Perm.ofSubtype u) = orderOf u :=
        orderOf_injective (Equiv.Perm.ofSubtype : Perm {x : Fin n // x ∉ c.support} →* Perm (Fin n))
          Equiv.Perm.ofSubtype_injective u
      rwa [hord]
    · ext ⟨x, hx⟩
      simp

/-- Exact count of pre-$p$-cycles in $S_n$:
$$|\mathrm{Pre}_p(S_n)| = \binom{n}{p} (p - 1)!\, |\mathrm{Reg}_p(S_{n - p})|.$$ -/
theorem card_prePCycleSet {p : ℕ} (hp : p.Prime) {n : ℕ} (hpn : p ≤ n) :
    (prePCycleSet (Fin n) p).card =
      Nat.choose n p * (p - 1).factorial * (pRegularSet (Fin (n - p)) p).card := by
  let S := (pCycleSet (Fin n) p).sigma (complPRegular n p)
  have hS_card : S.card =
      Nat.choose n p * (p - 1).factorial * (pRegularSet (Fin (n - p)) p).card := by
    rw [Finset.card_sigma]
    have hterm : ∀ c ∈ pCycleSet (Fin n) p,
        (complPRegular n p c).card = (pRegularSet (Fin (n - p)) p).card := by
      intro c hc
      rw [mem_pCycleSet] at hc
      have hsupp : c.support.card = p := by
        rw [← Equiv.Perm.sum_cycleType, hc, Multiset.sum_singleton]
      exact card_complPRegular hsupp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
      card_pCycleSet hp (by simpa using hpn), Fintype.card_fin]
  rw [← hS_card]
  refine (Finset.card_bij (fun x _ ↦ x.1 * x.2) ?_ ?_ ?_).symm
  · rintro ⟨c, g'⟩ hmem
    rw [Finset.mem_sigma, mem_pCycleSet, mem_complPRegular] at hmem
    rcases hmem with ⟨hc_ct, ⟨hg'_reg, hfix⟩⟩
    have hdisj : Equiv.Perm.Disjoint c g' := fun x ↦ by
      by_cases hx : x ∈ c.support
      · exact Or.inr (hfix x hx)
      · exact Or.inl (Equiv.Perm.notMem_support.mp hx)
    have hct_mul : (c * g').cycleType = p ::ₘ g'.cycleType := by
      rw [hdisj.cycleType_mul, hc_ct, Multiset.singleton_add]
    have hp_notMem : p ∉ g'.cycleType := fun hpm ↦
      (mem_pRegularSet_iff_cycleType hp).mp hg'_reg p hpm dvd_rfl
    rw [mem_prePCycleSet, hct_mul]
    refine ⟨?_, ?_⟩
    · rw [Multiset.count_cons_self, Multiset.count_eq_zero.mpr hp_notMem]
    · intro d hd
      rcases Multiset.mem_cons.mp hd with rfl | hdg
      · exact Or.inl rfl
      · right
        have hndvd := (mem_pRegularSet_iff_cycleType hp).mp hg'_reg d hdg
        exact (hp.coprime_iff_not_dvd.mpr hndvd).symm
  · rintro ⟨c₁, g₁⟩ h₁ ⟨c₂, g₂⟩ h₂ heq
    rw [Finset.mem_sigma, mem_pCycleSet, mem_complPRegular] at h₁ h₂
    rcases h₁ with ⟨hc₁_ct, ⟨hg₁_reg, hfix₁⟩⟩
    rcases h₂ with ⟨hc₂_ct, ⟨hg₂_reg, hfix₂⟩⟩
    have hcyc₁ : c₁.IsCycle :=
      Equiv.Perm.card_cycleType_eq_one.mp (by rw [hc₁_ct, Multiset.card_singleton])
    have hcyc₂ : c₂.IsCycle :=
      Equiv.Perm.card_cycleType_eq_one.mp (by rw [hc₂_ct, Multiset.card_singleton])
    have hsupp₁_pos : 0 < c₁.support.card := by
      rw [← Equiv.Perm.sum_cycleType, hc₁_ct, Multiset.sum_singleton]
      exact hp.pos
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hsupp₁_pos
    have hdisj₁ : Equiv.Perm.Disjoint c₁ g₁ := fun y ↦ by
      by_cases hy : y ∈ c₁.support
      · exact Or.inr (hfix₁ y hy)
      · exact Or.inl (Equiv.Perm.notMem_support.mp hy)
    have hdisj₂ : Equiv.Perm.Disjoint c₂ g₂ := fun y ↦ by
      by_cases hy : y ∈ c₂.support
      · exact Or.inr (hfix₂ y hy)
      · exact Or.inl (Equiv.Perm.notMem_support.mp hy)
    have hcx₁ : (c₁ * g₁).cycleOf x = c₁ := by
      rw [hdisj₁.cycleOf_mul_distrib, hcyc₁.cycleOf_eq (Equiv.Perm.mem_support.mp hx),
        (Equiv.Perm.cycleOf_eq_one_iff g₁).mpr (hfix₁ x hx), mul_one]
    have hg₂x : g₂ x = x := by
      by_contra hne
      have hc₂x : c₂ x = x := by
        rcases hdisj₂ x with h | h
        · exact h
        · exact (hne h).elim
      have hcycx : (c₂ * g₂).cycleOf x = g₂.cycleOf x := by
        rw [hdisj₂.cycleOf_mul_distrib, (Equiv.Perm.cycleOf_eq_one_iff c₂).mpr hc₂x, one_mul]
      have hord_c₁ : orderOf c₁ = p := by
        rw [← Equiv.Perm.lcm_cycleType, hc₁_ct, Multiset.lcm_singleton, normalize_eq]
      have hdvd_p : p ∣ orderOf g₂ := by
        calc p = orderOf c₁ := hord_c₁.symm
          _ = orderOf ((c₁ * g₁).cycleOf x) := by rw [hcx₁]
          _ = orderOf (g₂.cycleOf x) := by rw [heq, hcycx]
          _ ∣ orderOf g₂ := Equiv.Perm.orderOf_cycleOf_dvd_orderOf g₂ x
      exact (hp.coprime_iff_not_dvd.mp (mem_pRegularSet.mp hg₂_reg).symm) hdvd_p
    have hc₂x_ne : c₂ x ≠ x := by
      intro hc₂x
      have hcycx : (c₂ * g₂).cycleOf x = 1 := by
        rw [hdisj₂.cycleOf_mul_distrib, (Equiv.Perm.cycleOf_eq_one_iff c₂).mpr hc₂x,
          (Equiv.Perm.cycleOf_eq_one_iff g₂).mpr hg₂x, mul_one]
      have h1 : c₁ = 1 := by rw [← hcx₁, heq, hcycx]
      exact hcyc₁.ne_one h1
    have hcx₂ : (c₂ * g₂).cycleOf x = c₂ := by
      rw [hdisj₂.cycleOf_mul_distrib, hcyc₂.cycleOf_eq hc₂x_ne,
        (Equiv.Perm.cycleOf_eq_one_iff g₂).mpr hg₂x, mul_one]
    have hce : c₁ = c₂ :=
      hcx₁.symm.trans ((congrArg (fun σ : Perm (Fin n) ↦ σ.cycleOf x) heq).trans hcx₂)
    subst hce
    exact Sigma.ext rfl (heq_of_eq (mul_left_cancel heq))
  · intro g hg
    rw [mem_prePCycleSet] at hg
    have hp_mem : p ∈ g.cycleType := Multiset.count_pos.mp (by omega)
    obtain ⟨c, g', rfl, hdisj, hcyc, hcard⟩ := Equiv.Perm.mem_cycleType_iff.mp hp_mem
    have hc_ct : c.cycleType = {p} := by rw [hcyc.cycleType, hcard]
    have hfix : ∀ x ∈ c.support, g' x = x := fun x hx ↦ by
      rcases hdisj x with hcx | hgx
      · exact ((Equiv.Perm.mem_support.mp hx) hcx).elim
      · exact hgx
    have hct_mul : (c * g').cycleType = p ::ₘ g'.cycleType := by
      rw [hdisj.cycleType_mul, hc_ct, Multiset.singleton_add]
    have hp_notMem : p ∉ g'.cycleType := by
      have hcnt := hg.1
      rw [hct_mul, Multiset.count_cons_self] at hcnt
      exact Multiset.count_eq_zero.mp (by omega)
    have hg'_reg : g' ∈ pRegularSet (Fin n) p := by
      rw [mem_pRegularSet_iff_cycleType hp]
      intro d hd hpd
      have hd_mem : d ∈ (c * g').cycleType := by
        rw [hct_mul]
        exact Multiset.mem_cons_of_mem hd
      rcases hg.2 d hd_mem with rfl | hcop
      · exact hp_notMem hd
      · exact (hp.coprime_iff_not_dvd.mp hcop.symm) hpd
    refine ⟨⟨c, g'⟩, ?_, rfl⟩
    rw [Finset.mem_sigma, mem_pCycleSet, mem_complPRegular]
    exact ⟨hc_ct, ⟨hg'_reg, hfix⟩⟩

/-- **Niemeyer–Popiel–Praeger pre-$p$-cycle proportion identity** (`[NPP10, Lemma 3.1(ii)]`,
`main.tex`, line 108): for prime $p$ and $p \le n$, the proportion
of pre-$p$-cycles in $S_n$ equals $s_{\neg p}(n - p) / p$. -/
theorem prePCycleProp_eq {p n : ℕ} (hp : p.Prime) (hpn : p ≤ n) :
    prePCycleProp p n = pRegularProp p (n - p) / p := by
  rw [prePCycleProp_def, pRegularProp_def, card_prePCycleSet hp hpn]
  have h1 : (p : ℚ) * ((p - 1).factorial : ℚ) = (p.factorial : ℚ) := by
    exact_mod_cast Nat.mul_factorial_pred hp.ne_zero
  have h2 : (Nat.choose n p : ℚ) * (p.factorial : ℚ) * ((n - p).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hpn
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hnpf0 : ((n - p).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - p))
  have hnf0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  push_cast
  field_simp [hp0, hnpf0, hnf0]
  rw [← h2, ← h1]
  ring

/-- Every $p$-cycle is a pre-$p$-cycle. -/
theorem pCycleSet_subset_prePCycleSet (α : Type*) [Fintype α] [DecidableEq α] (p : ℕ) :
    pCycleSet α p ⊆ prePCycleSet α p := by
  intro g hg
  rw [mem_pCycleSet] at hg
  rw [mem_prePCycleSet, hg]
  exact ⟨Multiset.count_singleton_self p, fun c hc ↦ Or.inl (Multiset.mem_singleton.mp hc)⟩

/-- For every $p, n \in \mathbb{N}$, the proportion of $p$-cycles in $S_n$ is at most the
proportion of pre-$p$-cycles (`main.tex`, line 112). -/
theorem pCycleProp_le_prePCycleProp (p n : ℕ) : pCycleProp p n ≤ prePCycleProp p n := by
  rw [pCycleProp_def, prePCycleProp_def]
  gcongr
  exact pCycleSet_subset_prePCycleSet (Fin n) p

end PrePCycles

end Papers.arxiv_2210_15355
