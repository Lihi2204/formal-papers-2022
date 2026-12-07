module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Alexandrov, "On W-operators and
   superintegrability for dessins d'enfant", arXiv:2212.10952 (v2),
   https://arxiv.org/abs/2212.10952, DOI: https://doi.org/10.1140/epjc/s10052-023-11308-1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_10952.WOperators

import Mathlib.Dynamics.PeriodicPts.Lemmas
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Permutation Power Sums and Cut-and-Join Cycle Splitting/Joining

Establishes the permutation-indexed power-sum symmetric polynomial $p_\sigma({\bf t}) =
\prod_{c \in \sigma} p_{|c|}({\bf t})$, expresses it as a product over cycle orbits
`PermOrbit σ`, and proves the cycle-joining (two distinct cycles merged by `(u, v)`) and
cycle-splitting (one cycle cut by `(u, v)`) formulas in `MvPolynomial ℕ+ ℚ`.

## Main declarations

* `Papers.arxiv_2212_10952.permTimePsum`: permutation-indexed power sum $p_\sigma({\bf t})$.
* `Papers.arxiv_2212_10952.PermOrbit`, `Papers.arxiv_2212_10952.orbitFinset`,
  `Papers.arxiv_2212_10952.orbitLen`: cycle orbits and orbit lengths of `σ : Equiv.Perm (Fin d)`.
* `Papers.arxiv_2212_10952.permTimePsum_eq_prod_orbitLen`: product expansion over orbits.
* `Papers.arxiv_2212_10952.permTimePsum_mul_swap_of_not_sameCycle_rat`,
  `Papers.arxiv_2212_10952.permTimePsum_mul_swap_of_sameCycle_rat`:
  cycle-joining and cycle-splitting identities for $\sigma \cdot (u, v)$.

## Source correspondence

`MM.tex` (`arXiv:2212.10952v2`), Section 2 (around Eq. (1)).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_10952

open Finset MvPolynomial TauCeti.SymmetricFunction

section PermCutJoin

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Power-sum symmetric polynomial $p_\sigma({\bf t}) = \prod_{c \in \sigma} p_{|c|}({\bf t})$
associated to a permutation $\sigma \in \mathfrak{S}_d$. -/
def permTimePsum {d : ℕ} (σ : Equiv.Perm (Fin d)) : MvPolynomial ℕ+ R :=
  timePsumPart R ((TauCeti.partitionEquivConjClasses d).symm (ConjClasses.mk σ))

lemma permTimePsum_def {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    permTimePsum R σ =
      timePsumPart R ((TauCeti.partitionEquivConjClasses d).symm (ConjClasses.mk σ)) := by
  rfl

private lemma count_map_pnatVal (s : Multiset ℕ+) (k : ℕ+) :
    (s.map PNat.val).count (k : ℕ) = s.count k := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.map_cons, Multiset.count_cons, PNat.coe_inj, ih]

omit [Algebra ℚ R] in
private lemma prod_map_eq_prod_toFinset_count (s : Multiset ℕ+)
    (g : ℕ+ → MvPolynomial ℕ+ R) :
    (s.map g).prod = ∏ k ∈ s.toFinset, g k ^ s.count k := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.toFinset_cons]
    by_cases ha : a ∈ s.toFinset
    · rw [Finset.insert_eq_of_mem ha,
        ← Finset.mul_prod_erase s.toFinset (fun k ↦ g k ^ s.count k) ha,
        ← Finset.mul_prod_erase s.toFinset (fun k ↦ g k ^ (a ::ₘ s).count k) ha,
        Multiset.count_cons_self, pow_succ', mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hk).1]
    · have hzero : s.count a = 0 := Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr ha)
      rw [Finset.prod_insert ha, Multiset.count_cons_self, hzero, zero_add, pow_one]
      congr 1
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hne : k ≠ a := fun heq ↦ ha (heq ▸ hk)
      rw [Multiset.count_cons_of_ne hne]

private def fullCycleTimePsum {α : Type*} [Fintype α] [DecidableEq α] (π : Equiv.Perm α) :
    MvPolynomial ℕ+ R :=
  ((π.fullCycleType.map fun m ↦ Nat.succPNat (m - 1)).map (timePsum R)).prod

omit [Algebra ℚ R] in
private lemma fullCycleTimePsum_def {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) :
    fullCycleTimePsum R π =
      ((π.fullCycleType.map fun m ↦ Nat.succPNat (m - 1)).map (timePsum R)).prod := by
  rfl

private lemma permTimePsum_eq_fullCycleTimePsum {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    permTimePsum R σ = fullCycleTimePsum R σ := by
  let ρ := (TauCeti.partitionEquivConjClasses d).symm (ConjClasses.mk σ)
  let s : Multiset ℕ+ := σ.fullCycleType.map fun m ↦ Nat.succPNat (m - 1)
  have hs_val : s.map PNat.val = ρ.parts := by
    have hmap : s.map PNat.val = σ.fullCycleType := by
      dsimp only [s]
      rw [Multiset.map_map]
      have hid : ∀ m ∈ σ.fullCycleType, (PNat.val ∘ fun n ↦ Nat.succPNat (n - 1)) m = m :=
        fun m hm ↦ by
          have hpos := Equiv.Perm.pos_of_mem_fullCycleType hm
          simp [Nat.succPNat_coe]; omega
      exact Multiset.map_congr rfl hid |>.trans (Multiset.map_id' _)
    rw [hmap, Equiv.Perm.fullCycleType_def, TauCeti.parts_partitionEquivConjClasses_symm_mk]
  rw [permTimePsum, timePsumPart_eq_monomial, MvPolynomial.aeval_monomial, map_one, one_mul,
    Finsupp.prod]
  have hL : (∏ k ∈ (partitionToFinsupp ρ).support,
      (((k : ℕ) : R) • (MvPolynomial.X k : MvPolynomial ℕ+ R)) ^
        (partitionToFinsupp ρ) k) =
      ∏ k ∈ (partitionToFinsupp ρ).support, timePsum R k ^ (partitionToFinsupp ρ) k := by
    refine Finset.prod_congr rfl fun k _ ↦ by rw [timePsum_def]
  rw [hL, fullCycleTimePsum_def]
  change ∏ k ∈ (partitionToFinsupp ρ).support, timePsum R k ^ (partitionToFinsupp ρ) k =
    (s.map (timePsum R)).prod
  rw [prod_map_eq_prod_toFinset_count]
  have hcount : ∀ k : ℕ+, (partitionToFinsupp ρ) k = s.count k := fun k ↦ by
    rw [partitionToFinsupp_apply, ← hs_val, count_map_pnatVal]
  have hsupp : (partitionToFinsupp ρ).support = s.toFinset := by
    ext k
    rw [Finsupp.mem_support_iff, hcount k, Multiset.mem_toFinset, ← Multiset.count_pos,
      Nat.pos_iff_ne_zero]
  rw [hsupp]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [hcount k]

omit [Algebra ℚ R] in
private lemma fullCycleTimePsum_eq_mul_subtypePerm {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) (p : α → Prop) [DecidablePred p] (h : ∀ x, p (π x) ↔ p x) :
    fullCycleTimePsum R π =
      fullCycleTimePsum R (π.subtypePerm h) *
        fullCycleTimePsum R (π.subtypePerm (p := fun x ↦ ¬ p x) fun x ↦ not_congr (h x)) := by
  simp only [fullCycleTimePsum]
  rw [Equiv.Perm.fullCycleType_eq_add_subtypePerm π p h, Multiset.map_add, Multiset.map_add,
    Multiset.prod_add]

omit [Algebra ℚ R] in
private lemma fullCycleTimePsum_of_orbitCount_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] {π : Equiv.Perm α} (h1 : TauCeti.orbitCount π = 1) :
    fullCycleTimePsum R π = timePsum R ⟨Fintype.card α, Fintype.card_pos⟩ := by
  have hcard : π.fullCycleType.card = 1 := by
    rw [Equiv.Perm.fullCycleType_def, ← Equiv.Perm.orbitCount_eq_card_parts_partition, h1]
  obtain ⟨m, hm⟩ := Multiset.card_eq_one.mp hcard
  have hsum := Equiv.Perm.sum_fullCycleType π
  rw [hm, Multiset.sum_singleton] at hsum
  have hmpos : 0 < m := hsum ▸ Fintype.card_pos
  subst hsum
  simp only [fullCycleTimePsum, hm, Multiset.map_singleton, Multiset.prod_singleton]
  congr 1
  exact PNat.coe_injective (by simp [Nat.succPNat_coe]; omega)

omit [Algebra ℚ R] in
private lemma fullCycleTimePsum_congr_subtype {α : Type*} [Fintype α] [DecidableEq α]
    (π₁ π₂ : Equiv.Perm α) (p : α → Prop) [DecidablePred p]
    (h₁ : ∀ x, p (π₁ x) ↔ p x) (h₂ : ∀ x, p (π₂ x) ↔ p x)
    (heq : ∀ x, p x → π₁ x = π₂ x) :
    fullCycleTimePsum R (π₁.subtypePerm h₁) = fullCycleTimePsum R (π₂.subtypePerm h₂) := by
  have hperm : π₁.subtypePerm h₁ = π₂.subtypePerm h₂ :=
    Equiv.ext fun x ↦ Subtype.ext (heq x.1 x.2)
  rw [hperm]

/-- Quotient wrapper for cycle orbits of a permutation `σ : Equiv.Perm (Fin d)`. -/
@[ext] structure PermOrbit {d : ℕ} (σ : Equiv.Perm (Fin d)) where
  /-- Underlying cycle equivalence class of `x : Fin d` under `σ`. -/
  toQuot : Quotient (Equiv.Perm.SameCycle.setoid σ)

instance {d : ℕ} (σ : Equiv.Perm (Fin d)) : Finite (PermOrbit σ) :=
  Finite.of_equiv (Quotient (Equiv.Perm.SameCycle.setoid σ))
    ⟨PermOrbit.mk, PermOrbit.toQuot, fun _ ↦ rfl, fun _ ↦ rfl⟩

noncomputable instance {d : ℕ} (σ : Equiv.Perm (Fin d)) : Fintype (PermOrbit σ) :=
  Fintype.ofFinite _

noncomputable instance {d : ℕ} (σ : Equiv.Perm (Fin d)) : DecidableEq (PermOrbit σ) :=
  Classical.decEq _

/-- Cycle orbit of `x : Fin d` under `σ`. -/
def permOrbitMk {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : Fin d) : PermOrbit σ :=
  ⟨Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x⟩

lemma permOrbitMk_eq_iff {d : ℕ} {σ : Equiv.Perm (Fin d)} {x y : Fin d} :
    permOrbitMk σ x = permOrbitMk σ y ↔ σ.SameCycle x y := by
  simp only [permOrbitMk, PermOrbit.ext_iff, Quotient.eq (r := Equiv.Perm.SameCycle.setoid σ)]
  rfl

lemma exists_permOrbitMk {d : ℕ} (σ : Equiv.Perm (Fin d)) (ω : PermOrbit σ) :
    ∃ x : Fin d, permOrbitMk σ x = ω :=
  ⟨ω.toQuot.out, PermOrbit.ext (Quotient.out_eq ω.toQuot)⟩

/-- Finset of elements of `Fin d` belonging to cycle orbit `ω`. -/
def orbitFinset {d : ℕ} (σ : Equiv.Perm (Fin d)) (ω : PermOrbit σ) : Finset (Fin d) :=
  Finset.univ.filter fun x ↦ permOrbitMk σ x = ω

lemma filter_permOrbitMk_eq_orbitFinset {d : ℕ} (σ : Equiv.Perm (Fin d)) (ω : PermOrbit σ) :
    (Finset.univ.filter fun x ↦ permOrbitMk σ x = ω) = orbitFinset σ ω := by rfl

lemma mem_orbitFinset_iff {d : ℕ} (σ : Equiv.Perm (Fin d)) (ω : PermOrbit σ)
    (x : Fin d) :
    x ∈ orbitFinset σ ω ↔ permOrbitMk σ x = ω := by
  simp [orbitFinset]

lemma orbitFinset_nonempty {d : ℕ} (σ : Equiv.Perm (Fin d)) (ω : PermOrbit σ) :
    (orbitFinset σ ω).Nonempty := by
  obtain ⟨x, hx⟩ := exists_permOrbitMk σ ω
  exact ⟨x, (mem_orbitFinset_iff σ ω x).mpr hx⟩

/-- Positive cycle length $|c|$ of an orbit `ω : PermOrbit σ`. -/
def orbitLen {d : ℕ} (σ : Equiv.Perm (Fin d)) (ω : PermOrbit σ) : ℕ+ :=
  ⟨(orbitFinset σ ω).card, Finset.card_pos.mpr (orbitFinset_nonempty σ ω)⟩

lemma orbitLen_coe {d : ℕ} (σ : Equiv.Perm (Fin d)) (ω : PermOrbit σ) :
    (orbitLen σ ω : ℕ) = (orbitFinset σ ω).card := by rfl

theorem permTimePsum_eq_prod_orbitLen {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    permTimePsum R σ = ∏ ω : PermOrbit σ, timePsum R (orbitLen σ ω) := by
  rw [permTimePsum_eq_fullCycleTimePsum]
  have hm : ∀ x y : Fin d, σ.SameCycle x y ↔ permOrbitMk σ x = permOrbitMk σ y := fun x y ↦
    permOrbitMk_eq_iff.symm
  have hfct := Equiv.Perm.fullCycleType_eq_map_card_filter σ (permOrbitMk σ) hm
  have himg : Finset.univ.image (permOrbitMk σ) = (Finset.univ : Finset (PermOrbit σ)) := by
    ext ω
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact exists_permOrbitMk σ ω
  rw [himg] at hfct
  simp only [fullCycleTimePsum, hfct, Multiset.map_map, Function.comp_def]
  have hcongr : (Finset.univ : Finset (PermOrbit σ)).val.map
      (fun ω ↦ timePsum R (Nat.succPNat
        ((Finset.univ.filter fun x ↦ permOrbitMk σ x = ω).card - 1))) =
      (Finset.univ : Finset (PermOrbit σ)).val.map (fun ω ↦ timePsum R (orbitLen σ ω)) := by
    refine Multiset.map_congr rfl fun ω _ ↦ ?_
    congr 1
    exact PNat.coe_injective (by
      have hpos : 0 < (orbitFinset σ ω).card := Finset.card_pos.mpr (orbitFinset_nonempty σ ω)
      change (Nat.succPNat ((Finset.univ.filter fun x ↦ permOrbitMk σ x = ω).card - 1) : ℕ) =
        (orbitFinset σ ω).card
      have heqf : (Finset.univ.filter fun x ↦ permOrbitMk σ x = ω) = orbitFinset σ ω := by
        ext x; rw [Finset.mem_filter, mem_orbitFinset_iff]; simp
      rw [heqf, Nat.succPNat_coe]; omega)
  rw [hcongr]
  change ((Finset.univ : Finset (PermOrbit σ)).val.map fun ω ↦ timePsum R (orbitLen σ ω)).prod =
    ∏ ω : PermOrbit σ, timePsum R (orbitLen σ ω)
  rw [Finset.prod_eq_multiset_prod]

private lemma sameCycle_apply_iff {d : ℕ} (σ : Equiv.Perm (Fin d)) (u x : Fin d) :
    σ.SameCycle u (σ x) ↔ σ.SameCycle u x :=
  ⟨fun h ↦ h.trans ⟨-1, by simp⟩, fun h ↦ h.trans ⟨1, by simp⟩⟩

private lemma orbitCount_subtype_add {α : Type*} [Finite α]
    (π : Equiv.Perm α) (p : α → Prop) (h : ∀ x, p (π x) ↔ p x) :
    TauCeti.orbitCount π =
      TauCeti.orbitCount (π.subtypePerm h) +
        TauCeti.orbitCount (π.subtypePerm (p := fun x ↦ ¬ p x) fun x ↦ not_congr (h x)) := by
  have : Fintype α := Fintype.ofFinite α
  classical
  rw [Equiv.Perm.orbitCount_eq_card_parts_partition,
    Equiv.Perm.orbitCount_eq_card_parts_partition,
    Equiv.Perm.orbitCount_eq_card_parts_partition,
    ← Equiv.Perm.fullCycleType_def, ← Equiv.Perm.fullCycleType_def, ← Equiv.Perm.fullCycleType_def,
    Equiv.Perm.fullCycleType_eq_add_subtypePerm π p h, Multiset.card_add]

private lemma orbitCount_subtype_congr {α : Type*}
    (π₁ π₂ : Equiv.Perm α) (p : α → Prop)
    (h₁ : ∀ x, p (π₁ x) ↔ p x) (h₂ : ∀ x, p (π₂ x) ↔ p x)
    (heq : ∀ x, p x → π₁ x = π₂ x) :
    TauCeti.orbitCount (π₁.subtypePerm h₁) = TauCeti.orbitCount (π₂.subtypePerm h₂) := by
  have hperm : π₁.subtypePerm h₁ = π₂.subtypePerm h₂ :=
    Equiv.ext fun x ↦ Subtype.ext (heq x.1 x.2)
  rw [hperm]

private lemma subtypePerm_zpow_val {α : Type*} (σ : Equiv.Perm α) (p : α → Prop)
    (h : ∀ x, p (σ x) ↔ p x) (z : ℤ) (a : {x : α // p x}) :
    (((σ.subtypePerm h) ^ z) a).1 = (σ ^ z) a.1 := by
  have hnat : ∀ (n : ℕ) (b : {x : α // p x}), (((σ.subtypePerm h) ^ n) b).1 = (σ ^ n) b.1 := by
    intro n b
    induction n generalizing b with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, Equiv.Perm.mul_apply, ih, pow_succ, Equiv.Perm.mul_apply]
      rfl
  cases z with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact hnat n a
  | negSucc n =>
    have hinv : ∀ (m : ℕ) (b : {x : α // p x}),
        (((σ.subtypePerm h) ^ m)⁻¹ b).1 = (σ ^ m)⁻¹ b.1 := fun m b ↦ by
      have heq : ((σ.subtypePerm h) ^ m) (((σ.subtypePerm h) ^ m)⁻¹ b) = b := by simp
      have h1 := (hnat m (((σ.subtypePerm h) ^ m)⁻¹ b)).symm.trans (congrArg Subtype.val heq)
      exact Equiv.Perm.eq_inv_iff_eq.mpr h1
    rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
      zpow_neg, zpow_natCast]
    exact hinv (n + 1) a

private lemma orbitCount_subtype_sameCycle {d : ℕ} (σ : Equiv.Perm (Fin d)) (u : Fin d)
    (p : Fin d → Prop) [DecidablePred p] (hp : ∀ x, p x ↔ σ.SameCycle u x)
    (h : ∀ x, p (σ x) ↔ p x) :
    TauCeti.orbitCount (σ.subtypePerm h) = 1 ∧
      Fintype.card {x : Fin d // p x} = (orbitLen σ (permOrbitMk σ u) : ℕ) := by
  have : Nonempty {x : Fin d // p x} := ⟨⟨u, (hp u).mpr (Equiv.Perm.SameCycle.refl σ u)⟩⟩
  refine ⟨TauCeti.orbitCount_eq_one_of_forall_sameCycle fun x y ↦ ?_, ?_⟩
  · have hxy : σ.SameCycle x.1 y.1 := ((hp x.1).mp x.2).symm.trans ((hp y.1).mp y.2)
    rcases hxy with ⟨z, hz⟩
    exact ⟨z, Subtype.ext ((subtypePerm_zpow_val σ p h z x).trans hz)⟩
  · change Fintype.card {x : Fin d // p x} = (orbitFinset σ (permOrbitMk σ u)).card
    rw [← Fintype.card_coe (orbitFinset σ (permOrbitMk σ u))]
    let e : {x : Fin d // p x} ≃ ↥(orbitFinset σ (permOrbitMk σ u)) :=
      ⟨fun x ↦ ⟨x.1, (mem_orbitFinset_iff σ _ x.1).mpr
          (permOrbitMk_eq_iff.mpr ((hp x.1).mp x.2).symm)⟩,
        fun x ↦ ⟨x.1, (hp x.1).mpr
          (permOrbitMk_eq_iff.mp ((mem_orbitFinset_iff σ _ x.1).mp x.2)).symm⟩,
        fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    exact Fintype.card_congr e

private lemma timePsum_rat_ne_zero (k : ℕ+) : timePsum ℚ k ≠ 0 := by
  rw [timePsum_def]
  refine smul_ne_zero (Nat.cast_ne_zero.mpr k.ne_zero) (MvPolynomial.X_ne_zero k)

/-- Cycle joining: if `u` and `v` lie in distinct cycles of `σ`, then
$p_{\sigma \cdot (u, v)}$ replaces $p_{|c_u|} p_{|c_v|}$ by $p_{|c_u| + |c_v|}$. -/
theorem permTimePsum_mul_swap_of_not_sameCycle_rat {d : ℕ} (σ : Equiv.Perm (Fin d))
    {u v : Fin d} (huv : ¬ σ.SameCycle u v) :
    permTimePsum ℚ (σ * Equiv.swap u v) =
      timePsum ℚ (orbitLen σ (permOrbitMk σ u) + orbitLen σ (permOrbitMk σ v)) *
        ∏ η ∈ (Finset.univ.erase (permOrbitMk σ u)).erase (permOrbitMk σ v),
          timePsum ℚ (orbitLen σ η) := by
  classical
  let τ := σ * Equiv.swap u v
  let ωu : PermOrbit σ := permOrbitMk σ u
  let ωv : PermOrbit σ := permOrbitMk σ v
  have hωne : ωv ≠ ωu := fun h ↦ huv (permOrbitMk_eq_iff.mp h.symm)
  let p : Fin d → Prop := fun x ↦ σ.SameCycle u x ∨ σ.SameCycle v x
  have hσp : ∀ x, p (σ x) ↔ p x := fun x ↦ by simp only [p, sameCycle_apply_iff]
  have hτp : ∀ x, p (τ x) ↔ p x := fun x ↦ by
    simp only [p, τ, Equiv.Perm.mul_apply, sameCycle_apply_iff]
    by_cases hxu : x = u
    · subst hxu; simp [Equiv.Perm.SameCycle.refl]
    · by_cases hxv : x = v
      · subst hxv; simp [Equiv.Perm.SameCycle.refl]
      · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv]
  have hout : ∀ x, ¬ p x → τ x = σ x := fun x hx ↦ by
    have hxu : x ≠ u := fun h ↦ hx (Or.inl (h ▸ Equiv.Perm.SameCycle.refl σ u))
    have hxv : x ≠ v := fun h ↦ hx (Or.inr (h ▸ Equiv.Perm.SameCycle.refl σ v))
    simp [τ, Equiv.swap_apply_of_ne_of_ne hxu hxv]
  let A := {x : Fin d // p x}
  let q : A → Prop := fun x ↦ σ.SameCycle u x.1
  have hq : ∀ x, q ((σ.subtypePerm hσp) x) ↔ q x := fun x ↦ sameCycle_apply_iff σ u x.1
  let e_u : {x : A // q x} ≃ {x : Fin d // σ.SameCycle u x} :=
    ⟨fun x ↦ ⟨x.1.1, x.2⟩, fun x ↦ ⟨⟨x.1, Or.inl x.2⟩, x.2⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let e_v : {x : A // ¬ q x} ≃ {x : Fin d // σ.SameCycle v x} :=
    ⟨fun x ↦ ⟨x.1.1, x.1.2.resolve_left x.2⟩,
      fun x ↦ ⟨⟨x.1, Or.inr x.2⟩, fun hc ↦ huv (hc.trans x.2.symm)⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  have hσ_u_conj : ((σ.subtypePerm hσp).subtypePerm hq) =
      e_u.symm.permCongr (σ.subtypePerm fun x ↦ sameCycle_apply_iff σ u x) := by
    ext ⟨⟨x, _⟩, _⟩; rfl
  have hσ_v_conj : ((σ.subtypePerm hσp).subtypePerm (p := fun x ↦ ¬ q x)
      fun x ↦ not_congr (hq x)) =
      e_v.symm.permCongr (σ.subtypePerm fun x ↦ sameCycle_apply_iff σ v x) := by
    ext ⟨⟨x, _⟩, _⟩; rfl
  have hu_info := orbitCount_subtype_sameCycle σ u (fun x ↦ σ.SameCycle u x)
    (fun _ ↦ Iff.rfl) (fun x ↦ sameCycle_apply_iff σ u x)
  have hv_info := orbitCount_subtype_sameCycle σ v (fun x ↦ σ.SameCycle v x)
    (fun _ ↦ Iff.rfl) (fun x ↦ sameCycle_apply_iff σ v x)
  have horb_σA : TauCeti.orbitCount (σ.subtypePerm hσp) = 2 := by
    rw [orbitCount_subtype_add (σ.subtypePerm hσp) q hq, hσ_u_conj, hσ_v_conj,
      Equiv.orbitCount_permCongr, Equiv.orbitCount_permCongr, hu_info.1, hv_info.1]
  have horb_τ_σ := TauCeti.orbitCount_mul_swap_add_one_of_not_sameCycle huv
  have horb_rest : TauCeti.orbitCount (τ.subtypePerm (p := fun x ↦ ¬ p x)
      fun x ↦ not_congr (hτp x)) =
      TauCeti.orbitCount (σ.subtypePerm (p := fun x ↦ ¬ p x)
        fun x ↦ not_congr (hσp x)) :=
    orbitCount_subtype_congr τ σ (fun x ↦ ¬ p x) _ _ hout
  have horb_τA : TauCeti.orbitCount (τ.subtypePerm hτp) = 1 := by
    have h1 := orbitCount_subtype_add σ p hσp
    have h2 := orbitCount_subtype_add τ p hτp
    change TauCeti.orbitCount τ + 1 = TauCeti.orbitCount σ at horb_τ_σ
    rw [h1, h2, horb_rest, horb_σA] at horb_τ_σ
    omega
  have : Nonempty A := ⟨⟨u, Or.inl (Equiv.Perm.SameCycle.refl σ u)⟩⟩
  have hcard_A : Fintype.card A = (orbitLen σ ωu : ℕ) + (orbitLen σ ωv : ℕ) := by
    have hsum := (Fintype.card_congr (Equiv.sumCompl q).symm).trans Fintype.card_sum
    rw [Fintype.card_congr e_u, Fintype.card_congr e_v, hu_info.2, hv_info.2] at hsum
    exact hsum
  have hτA_val : fullCycleTimePsum ℚ (τ.subtypePerm hτp) =
      timePsum ℚ (orbitLen σ ωu + orbitLen σ ωv) := by
    rw [fullCycleTimePsum_of_orbitCount_eq_one ℚ horb_τA]
    congr 1
    exact PNat.coe_injective (by simpa [PNat.add_coe] using hcard_A)
  have hσ_u_fct : fullCycleTimePsum ℚ ((σ.subtypePerm hσp).subtypePerm hq) =
      timePsum ℚ (orbitLen σ ωu) := by
    have : Nonempty {x : Fin d // σ.SameCycle u x} := ⟨⟨u, Equiv.Perm.SameCycle.refl σ u⟩⟩
    have hcongr_u : fullCycleTimePsum ℚ (e_u.symm.permCongr
        (σ.subtypePerm fun x ↦ sameCycle_apply_iff σ u x)) =
        fullCycleTimePsum ℚ (σ.subtypePerm fun x ↦ sameCycle_apply_iff σ u x) := by
      simp only [fullCycleTimePsum, Equiv.Perm.fullCycleType_def,
        Equiv.Perm.parts_partition_permCongr]
    rw [hσ_u_conj, hcongr_u, fullCycleTimePsum_of_orbitCount_eq_one ℚ hu_info.1]
    congr 1
    exact PNat.coe_injective (by simpa using hu_info.2)
  have hσ_v_fct : fullCycleTimePsum ℚ ((σ.subtypePerm hσp).subtypePerm (p := fun x ↦ ¬ q x)
      fun x ↦ not_congr (hq x)) = timePsum ℚ (orbitLen σ ωv) := by
    have : Nonempty {x : Fin d // σ.SameCycle v x} := ⟨⟨v, Equiv.Perm.SameCycle.refl σ v⟩⟩
    have hcongr_v : fullCycleTimePsum ℚ (e_v.symm.permCongr
        (σ.subtypePerm fun x ↦ sameCycle_apply_iff σ v x)) =
        fullCycleTimePsum ℚ (σ.subtypePerm fun x ↦ sameCycle_apply_iff σ v x) := by
      simp only [fullCycleTimePsum, Equiv.Perm.fullCycleType_def,
        Equiv.Perm.parts_partition_permCongr]
    rw [hσ_v_conj, hcongr_v, fullCycleTimePsum_of_orbitCount_eq_one ℚ hv_info.1]
    congr 1
    exact PNat.coe_injective (by simpa using hv_info.2)
  have hσA_val : fullCycleTimePsum ℚ (σ.subtypePerm hσp) =
      timePsum ℚ (orbitLen σ ωu) * timePsum ℚ (orbitLen σ ωv) := by
    rw [fullCycleTimePsum_eq_mul_subtypePerm ℚ (σ.subtypePerm hσp) q hq, hσ_u_fct, hσ_v_fct]
  have hσ_prod := permTimePsum_eq_prod_orbitLen ℚ σ
  rw [permTimePsum_eq_fullCycleTimePsum, fullCycleTimePsum_eq_mul_subtypePerm ℚ σ p hσp,
    hσA_val] at hσ_prod
  have hsplit_prod : ∏ ω : PermOrbit σ, timePsum ℚ (orbitLen σ ω) =
      (timePsum ℚ (orbitLen σ ωu) * timePsum ℚ (orbitLen σ ωv)) *
        ∏ η ∈ (Finset.univ.erase ωu).erase ωv, timePsum ℚ (orbitLen σ η) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun ω ↦ timePsum ℚ (orbitLen σ ω))
      (Finset.mem_univ ωu),
      ← Finset.mul_prod_erase (Finset.univ.erase ωu) (fun ω ↦ timePsum ℚ (orbitLen σ ω))
        (Finset.mem_erase.mpr ⟨hωne, Finset.mem_univ ωv⟩)]
    ring
  rw [hsplit_prod] at hσ_prod
  have hσ_rest_eq : fullCycleTimePsum ℚ (σ.subtypePerm (p := fun x ↦ ¬ p x)
      fun x ↦ not_congr (hσp x)) =
      ∏ η ∈ (Finset.univ.erase ωu).erase ωv, timePsum ℚ (orbitLen σ η) :=
    mul_left_cancel₀ (mul_ne_zero (timePsum_rat_ne_zero _) (timePsum_rat_ne_zero _)) hσ_prod
  have hτ_rest_eq : fullCycleTimePsum ℚ (τ.subtypePerm (p := fun x ↦ ¬ p x)
      fun x ↦ not_congr (hτp x)) =
      ∏ η ∈ (Finset.univ.erase ωu).erase ωv, timePsum ℚ (orbitLen σ η) :=
    (fullCycleTimePsum_congr_subtype ℚ τ σ (fun x ↦ ¬ p x) _ _ hout).trans hσ_rest_eq
  rw [show permTimePsum ℚ (σ * Equiv.swap u v) = permTimePsum ℚ τ from rfl,
    permTimePsum_eq_fullCycleTimePsum, fullCycleTimePsum_eq_mul_subtypePerm ℚ τ p hτp,
    hτA_val, hτ_rest_eq]

lemma perm_pow_apply {α : Type*} (σ : Equiv.Perm α) (k : ℕ) (x : α) :
    (σ ^ k) x = σ^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [pow_succ, Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply]

lemma minimalPeriod_eq_orbitLen {d : ℕ} (σ : Equiv.Perm (Fin d)) (u : Fin d) :
    Function.minimalPeriod σ u = (orbitLen σ (permOrbitMk σ u) : ℕ) := by
  let M : ℕ := Function.minimalPeriod σ u
  have hmem : u ∈ Function.periodicPts (σ : Fin d → Fin d) := σ.injective.mem_periodicPts u
  have hMpos : 0 < M := Function.minimalPeriod_pos_of_mem_periodicPts hmem
  have hper : σ^[M] u = u := Function.isPeriodicPt_minimalPeriod σ u
  have hpowM : ∀ n : ℕ, (σ ^ (n * M)) u = u := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.add_mul, Nat.one_mul, pow_add, Equiv.Perm.mul_apply, perm_pow_apply σ M u, hper, ih]
  have hzpowM : ∀ q : ℤ, (σ ^ (q * (M : ℤ))) u = u := fun q ↦ by
    cases q with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, ← Int.natCast_mul, zpow_natCast]
      exact hpowM n
    | negSucc n =>
      have hneg : Int.negSucc n * (M : ℤ) = -(((n + 1) * M : ℕ) : ℤ) := by
        push_cast [Int.negSucc_eq]; ring
      have hinv : (σ ^ ((n + 1) * M))⁻¹ u = u :=
        Equiv.Perm.inv_eq_iff_eq.mpr (hpowM (n + 1)).symm
      rw [hneg, zpow_neg, zpow_natCast, hinv]
  have heq : (Finset.range M).image (fun k : ℕ ↦ σ^[k] u) =
      orbitFinset σ (permOrbitMk σ u) := by
    ext x
    rw [Finset.mem_image, mem_orbitFinset_iff, eq_comm, permOrbitMk_eq_iff]
    constructor
    · rintro ⟨k, _, rfl⟩
      exact ⟨(k : ℤ), by rw [zpow_natCast, perm_pow_apply]⟩
    · rintro ⟨z, rfl⟩
      let r : ℕ := (z % (M : ℤ)).toNat
      have hr_nn : 0 ≤ z % (M : ℤ) := Int.emod_nonneg z (Int.natCast_ne_zero.mpr hMpos.ne')
      have hr_lt : r < M := by
        have hlt := Int.emod_lt_of_pos z (Int.natCast_pos.mpr hMpos)
        omega
      have hdiv : z = z % (M : ℤ) + (z / (M : ℤ)) * (M : ℤ) := by
        rw [Int.emod_def]; ring
      refine ⟨r, Finset.mem_range.mpr hr_lt, ?_⟩
      conv_rhs => rw [hdiv, zpow_add, Equiv.Perm.mul_apply, hzpowM,
        ← Int.toNat_of_nonneg hr_nn, zpow_natCast, perm_pow_apply]
  have hcard : (Finset.range M).card = (orbitFinset σ (permOrbitMk σ u)).card := by
    rw [← heq, Finset.card_image_of_injOn]
    intro a ha b hb hab
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
      (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)).mp hab
  rw [Finset.card_range] at hcard
  exact hcard

lemma sameCycle_exists_unique_iterate {d : ℕ} (σ : Equiv.Perm (Fin d))
    {u v : Fin d} (huv : u ≠ v) (hcyc : σ.SameCycle u v) :
    ∃! k : ℕ, k ∈ Finset.Ico 1 (orbitLen σ (permOrbitMk σ u) : ℕ) ∧ σ^[k] u = v := by
  let L : ℕ := (orbitLen σ (permOrbitMk σ u) : ℕ)
  have hL : Function.minimalPeriod σ u = L := minimalPeriod_eq_orbitLen σ u
  have hLpos : 0 < L := (orbitLen σ _).pos
  have hper : σ^[L] u = u := by
    rw [← hL]
    exact Function.isPeriodicPt_minimalPeriod σ u
  have hpowL : ∀ n : ℕ, (σ ^ (n * L)) u = u := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.add_mul, Nat.one_mul, pow_add, Equiv.Perm.mul_apply, perm_pow_apply σ L u, hper, ih]
  have hzpow : ∀ q : ℤ, (σ ^ (q * (L : ℤ))) u = u := fun q ↦ by
    cases q with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, ← Int.natCast_mul, zpow_natCast]
      exact hpowL n
    | negSucc n =>
      have hneg : Int.negSucc n * (L : ℤ) = -(((n + 1) * L : ℕ) : ℤ) := by
        push_cast [Int.negSucc_eq]; ring
      have hinv : (σ ^ ((n + 1) * L))⁻¹ u = u :=
        Equiv.Perm.inv_eq_iff_eq.mpr (hpowL (n + 1)).symm
      rw [hneg, zpow_neg, zpow_natCast, hinv]
  rcases hcyc with ⟨z, hz⟩
  let r : ℕ := (z % (L : ℤ)).toNat
  have hr_lt : r < L := by
    have hmod := Int.emod_lt_of_pos z (Int.natCast_pos.mpr hLpos)
    have hnn := Int.emod_nonneg z (Int.natCast_ne_zero.mpr hLpos.ne')
    omega
  have hr_eq : σ^[r] u = v := by
    have hmod_nn : 0 ≤ z % (L : ℤ) := Int.emod_nonneg z (Int.natCast_ne_zero.mpr hLpos.ne')
    have hdiv : z = z % (L : ℤ) + (z / (L : ℤ)) * (L : ℤ) := by
      rw [Int.emod_def]; ring
    rw [← hz]
    conv_rhs => rw [hdiv, zpow_add, Equiv.Perm.mul_apply, hzpow, ← Int.toNat_of_nonneg hmod_nn,
      zpow_natCast, perm_pow_apply]
  have hr_pos : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with hr0 | hrp
    · exfalso; apply huv; rw [← hr_eq, hr0]; rfl
    · exact hrp
  refine ⟨r, ⟨Finset.mem_Ico.mpr ⟨hr_pos, hr_lt⟩, hr_eq⟩, fun k ⟨hk, hkeq⟩ ↦ ?_⟩
  rw [Finset.mem_Ico] at hk
  have hk2 : k < Function.minimalPeriod σ u := by omega
  have hr2 : r < Function.minimalPeriod σ u := by omega
  exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hk2 hr2).mp (hkeq.trans hr_eq.symm)

/-- Cycle splitting: if `u ≠ v` lie in the same cycle of `σ` at forward step distance `k`, then
$p_{\sigma \cdot (u, v)}$ splits $p_{|c|}$ into $p_k p_{|c| - k}$. -/
theorem permTimePsum_mul_swap_of_sameCycle_rat {d : ℕ} (σ : Equiv.Perm (Fin d))
    {u v : Fin d} (hne : u ≠ v) (hcyc : σ.SameCycle u v) :
    ∃ k : ℕ, ∃ hk : 0 < k ∧ k < (orbitLen σ (permOrbitMk σ u) : ℕ),
      σ^[k] u = v ∧
      permTimePsum ℚ (σ * Equiv.swap u v) =
        timePsum ℚ ⟨k, hk.1⟩ *
          timePsum ℚ ⟨(orbitLen σ (permOrbitMk σ u) : ℕ) - k, Nat.sub_pos_of_lt hk.2⟩ *
          ∏ η ∈ Finset.univ.erase (permOrbitMk σ u), timePsum ℚ (orbitLen σ η) := by
  classical
  let ω : PermOrbit σ := permOrbitMk σ u
  let L := orbitLen σ ω
  obtain ⟨k, ⟨hkmem, hkeq⟩, _⟩ := sameCycle_exists_unique_iterate σ hne hcyc
  rw [Finset.mem_Ico] at hkmem
  have hk1 : 1 ≤ k := hkmem.1
  have hkltL : k < (L : ℕ) := hkmem.2
  refine ⟨k, ⟨hk1, hkltL⟩, hkeq, ?_⟩
  let τ := σ * Equiv.swap u v
  let p : Fin d → Prop := fun x ↦ σ.SameCycle u x
  have hσp : ∀ x, p (σ x) ↔ p x := fun x ↦ sameCycle_apply_iff σ u x
  have hτp : ∀ x, p (τ x) ↔ p x := fun x ↦ by
    simp only [p, τ, Equiv.Perm.mul_apply, sameCycle_apply_iff]
    by_cases hxu : x = u
    · rw [hxu, Equiv.swap_apply_left]; simp [Equiv.Perm.SameCycle.refl, hcyc]
    · by_cases hxv : x = v
      · rw [hxv, Equiv.swap_apply_right]; simp [Equiv.Perm.SameCycle.refl, hcyc]
      · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv]
  have hout : ∀ x, ¬ p x → τ x = σ x := fun x hx ↦ by
    have hxu : x ≠ u := fun h ↦ hx (h ▸ Equiv.Perm.SameCycle.refl σ u)
    have hxv : x ≠ v := fun h ↦ hx (h ▸ hcyc)
    simp [τ, Equiv.swap_apply_of_ne_of_ne hxu hxv]
  let A := {x : Fin d // p x}
  let S₁ : Finset (Fin d) := (Finset.Icc 1 k).image fun j ↦ σ^[j] u
  have hmin : Function.minimalPeriod σ u = (L : ℕ) := minimalPeriod_eq_orbitLen σ u
  have hinj_on : ∀ j₁ j₂ : ℕ, j₁ < (L : ℕ) → j₂ < (L : ℕ) → σ^[j₁] u = σ^[j₂] u → j₁ = j₂ := by
    intro j₁ j₂ h1 h2 heq
    rw [← hmin] at h1 h2
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod h1 h2).mp heq
  have hS₁_card : S₁.card = k := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro a ha b hb heq
      rw [Finset.coe_Icc, Set.mem_Icc] at ha hb
      exact hinj_on a b (by omega) (by omega) heq
  have hS₁_sub : ∀ x ∈ S₁, p x := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    exact ⟨j, perm_pow_apply σ j u⟩
  have hv_mem : v ∈ S₁ := Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, le_rfl⟩, hkeq⟩
  have hu_notMem : u ∉ S₁ := by
    intro hu
    rcases Finset.mem_image.mp hu with ⟨j, hj, hj_eq⟩
    rw [Finset.mem_Icc] at hj
    have heq0 : σ^[j] u = σ^[0] u := hj_eq
    have h0j := hinj_on j 0 (by omega) (by omega) heq0
    omega
  have hτ_pres : ∀ x ∈ S₁, τ x ∈ S₁ := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    rw [Finset.mem_Icc] at hj
    by_cases hjk : j = k
    · subst hjk
      rw [hkeq]
      change σ (Equiv.swap u v v) ∈ S₁
      rw [Equiv.swap_apply_right]
      exact Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk1⟩, rfl⟩
    · have hxu : σ^[j] u ≠ u := fun h ↦ by
        have := hinj_on j 0 (by omega) (by omega) h; omega
      have hxv : σ^[j] u ≠ v := fun h ↦ hjk (hinj_on j k (by omega) hkltL (h.trans hkeq.symm))
      change σ (Equiv.swap u v (σ^[j] u)) ∈ S₁
      rw [Equiv.swap_apply_of_ne_of_ne hxu hxv, ← Function.iterate_succ_apply' σ j u]
      exact Finset.mem_image.mpr ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
  let q : A → Prop := fun x ↦ x.1 ∈ S₁
  have hq : ∀ x : A, q ((τ.subtypePerm hτp) x) ↔ q x := fun x ↦ by
    constructor
    · intro hqx
      by_contra hnq
      let f : Finset.univ.filter (fun y : A ↦ y.1 ∈ S₁) →
          Finset.univ.filter (fun y : A ↦ y.1 ∈ S₁) :=
        fun y ↦ ⟨(τ.subtypePerm hτp) y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hτ_pres y.1.1 (Finset.mem_filter.mp y.2).2⟩⟩
      have hinj : Function.Injective f := fun a b hab ↦
        Subtype.ext ((τ.subtypePerm hτp).injective (congrArg Subtype.val hab))
      have hsurj := Finite.injective_iff_surjective.mp hinj
      obtain ⟨y, hy⟩ := hsurj ⟨(τ.subtypePerm hτp) x,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqx⟩⟩
      have hy_eq : (τ.subtypePerm hτp) y.1 = (τ.subtypePerm hτp) x := congrArg Subtype.val hy
      have hyx := (τ.subtypePerm hτp).injective hy_eq
      exact hnq (hyx ▸ (Finset.mem_filter.mp y.2).2)
    · exact fun hx ↦ hτ_pres x.1 hx
  have hσ_info := orbitCount_subtype_sameCycle σ u p (fun _ ↦ Iff.rfl) hσp
  have horb_τ_σ := TauCeti.orbitCount_mul_swap_of_sameCycle hne hcyc
  have horb_rest : TauCeti.orbitCount (τ.subtypePerm (p := fun x ↦ ¬ p x)
      fun x ↦ not_congr (hτp x)) =
      TauCeti.orbitCount (σ.subtypePerm (p := fun x ↦ ¬ p x)
        fun x ↦ not_congr (hσp x)) :=
    orbitCount_subtype_congr τ σ (fun x ↦ ¬ p x) _ _ hout
  have horb_τA : TauCeti.orbitCount (τ.subtypePerm hτp) = 2 := by
    have h1 := orbitCount_subtype_add σ p hσp
    have h2 := orbitCount_subtype_add τ p hτp
    rw [h1, h2, horb_rest, hσ_info.1] at horb_τ_σ
    omega
  have : Nonempty {x : A // q x} := ⟨⟨⟨v, hcyc⟩, hv_mem⟩⟩
  have : Nonempty {x : A // ¬ q x} :=
    ⟨⟨⟨u, Equiv.Perm.SameCycle.refl σ u⟩, hu_notMem⟩⟩
  have horb_1pos : 0 < TauCeti.orbitCount ((τ.subtypePerm hτp).subtypePerm hq) :=
    Equiv.Perm.orbitCount_pos _
  have horb_2pos : 0 < TauCeti.orbitCount ((τ.subtypePerm hτp).subtypePerm
      (p := fun x ↦ ¬ q x) fun x ↦ not_congr (hq x)) :=
    Equiv.Perm.orbitCount_pos _
  have horb_split := orbitCount_subtype_add (τ.subtypePerm hτp) q hq
  have horb_1 : TauCeti.orbitCount ((τ.subtypePerm hτp).subtypePerm hq) = 1 := by omega
  have horb_2 : TauCeti.orbitCount ((τ.subtypePerm hτp).subtypePerm (p := fun x ↦ ¬ q x)
      fun x ↦ not_congr (hq x)) = 1 := by omega
  have hcard_1 : Fintype.card {x : A // q x} = k := by
    let e₁ : {x : A // q x} ≃ S₁ :=
      ⟨fun x ↦ ⟨x.1.1, x.2⟩, fun x ↦ ⟨⟨x.1, hS₁_sub x.1 x.2⟩, x.2⟩,
        fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    rw [Fintype.card_congr e₁, Fintype.card_coe, hS₁_card]
  have hcard_2 : Fintype.card {x : A // ¬ q x} = (L : ℕ) - k := by
    have h1 : Nat.card {x : A // q x} = k := by
      simpa [Nat.card_eq_fintype_card] using hcard_1
    have hA : Nat.card A = (L : ℕ) := by
      simpa [Nat.card_eq_fintype_card, L] using hσ_info.2
    have hsum := Nat.card_congr (Equiv.sumCompl q)
    rw [Nat.card_sum, h1, hA] at hsum
    rw [← Nat.card_eq_fintype_card]
    omega
  have hτA_val : fullCycleTimePsum ℚ (τ.subtypePerm hτp) =
      timePsum ℚ ⟨k, hk1⟩ * timePsum ℚ ⟨(L : ℕ) - k, Nat.sub_pos_of_lt hkltL⟩ := by
    rw [fullCycleTimePsum_eq_mul_subtypePerm ℚ (τ.subtypePerm hτp) q hq,
      fullCycleTimePsum_of_orbitCount_eq_one ℚ horb_1,
      fullCycleTimePsum_of_orbitCount_eq_one ℚ horb_2]
    congr 2
    · exact PNat.coe_injective (by simpa using hcard_1)
    · exact PNat.coe_injective (by simpa using hcard_2)
  have hσ_prod := permTimePsum_eq_prod_orbitLen ℚ σ
  have : Nonempty {x : Fin d // p x} := ⟨⟨u, Equiv.Perm.SameCycle.refl σ u⟩⟩
  rw [permTimePsum_eq_fullCycleTimePsum, fullCycleTimePsum_eq_mul_subtypePerm ℚ σ p hσp,
    fullCycleTimePsum_of_orbitCount_eq_one ℚ hσ_info.1] at hσ_prod
  have hσA_coe : (⟨Fintype.card A, Fintype.card_pos⟩ : ℕ+) = L :=
    PNat.coe_injective (by simpa [L] using hσ_info.2)
  rw [hσA_coe, ← Finset.mul_prod_erase Finset.univ (fun η ↦ timePsum ℚ (orbitLen σ η))
    (Finset.mem_univ ω)] at hσ_prod
  have hσ_rest_eq : fullCycleTimePsum ℚ (σ.subtypePerm (p := fun x ↦ ¬ p x)
      fun x ↦ not_congr (hσp x)) =
      ∏ η ∈ Finset.univ.erase ω, timePsum ℚ (orbitLen σ η) :=
    mul_left_cancel₀ (timePsum_rat_ne_zero L) hσ_prod
  have hτ_rest_eq : fullCycleTimePsum ℚ (τ.subtypePerm (p := fun x ↦ ¬ p x)
      fun x ↦ not_congr (hτp x)) =
      ∏ η ∈ Finset.univ.erase ω, timePsum ℚ (orbitLen σ η) :=
    (fullCycleTimePsum_congr_subtype ℚ τ σ (fun x ↦ ¬ p x) _ _ hout).trans hσ_rest_eq
  rw [show permTimePsum ℚ (σ * Equiv.swap u v) = permTimePsum ℚ τ from rfl,
    permTimePsum_eq_fullCycleTimePsum, fullCycleTimePsum_eq_mul_subtypePerm ℚ τ p hτp,
    hτA_val, hτ_rest_eq]

end PermCutJoin

end Papers.arxiv_2212_10952
