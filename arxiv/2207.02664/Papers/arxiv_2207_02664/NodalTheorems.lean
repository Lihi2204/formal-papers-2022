module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lei Zhang, Yaoping Hou, "Nodal domain theorems of signed hypergraphs", arXiv:2207.02664 (v1),
https://arxiv.org/abs/2207.02664. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2207_02664.UniqueContinuation

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Courant Nodal Domain Upper Bounds for Signed Hypergraphs

This module formalizes Courant's strong and weak nodal domain upper bounds (Theorem 4.1 of
Zhang–Hou, `arXiv:2207.02664v1`) for the normalized Laplacian `normLaplacian = I - D⁻¹ A`, together
with an explicit `Fin 3` counterexample showing that Theorem 4.1 fails for `jostMulasLaplacian` on
`3`-edges.

## Main declarations

- `SignedHypergraph.strongDomainCount_le_eigenvalue_upper`,
  `SignedHypergraph.strongDomainCount_le_add_mult`: strong nodal domain bound `S(f_k) ≤ k + r - 1`
  (Theorem 4.1, first part).
- `SignedHypergraph.weakDomainCount_le_of_isConnected`,
  `SignedHypergraph.weakDomainCount_le_add_componentCount`: unconditional weak nodal domain bounds
  `W(f_k) ≤ k` and `W(f_k) ≤ k + c - 1` (Theorem 4.1, second part).
- `SignedHypergraph.singleThreeEdgePos_jostMulas_weakDomainCount_gt`: counterexample to the
  weak nodal domain bound of Theorem 4.1 for `jostMulasLaplacian` on `singleThreeEdgePos`.

## Source correspondence

- `111.tex` (`arXiv:2207.02664v1`):
  - Theorem 4.1: `SignedHypergraph.strongDomainCount_le_eigenvalue_upper`,
    `SignedHypergraph.strongDomainCount_le_add_mult`,
    `SignedHypergraph.weakDomainCount_le_of_isConnected`,
    `SignedHypergraph.weakDomainCount_le_add_componentCount`.

## Formalization Notes

Theorem 4.1 holds unconditionally for `normLaplacian = I - D⁻¹ A` across all finite simple signed
hypergraphs of positive vertex degree (even though Proposition 3.8 and Corollary 3.9 fail in
rank `≥ 3`), whereas it fails for `jostMulasLaplacian` on rank-`3` hyperedges
(`singleThreeEdgePos_jostMulas_weakDomainCount_gt`). See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2207_02664

open scoped BigOperators Finset Matrix

namespace SignedHypergraph

section LinearCombHelper

private lemma exists_linear_comb_orthog {V : Type*} {m : ℕ} (basis : Fin m → (V → ℝ))
    {k : ℕ} (hk : k < m) (vecs : Fin k → (V → ℝ)) (inner : (V → ℝ) → (V → ℝ) → ℝ)
    (hadd : ∀ u v w, inner (u + v) w = inner u w + inner v w)
    (hsmul : ∀ c u w, inner (c • u) w = c * inner u w) :
    ∃ a : Fin m → ℝ, a ≠ 0 ∧
      ∀ j : Fin k, inner (∑ i : Fin m, a i • basis i) (vecs j) = 0 := by
  let L : (Fin m → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun a j ↦ ∑ i : Fin m, a i * inner (basis i) (vecs j)
      map_add' := fun a b ↦ by
        ext j; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by
        ext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring }
  have hker : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_pi, Fintype.card_fin] at hle
    omega
  obtain ⟨a, ha_ker, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨a, ha_ne, fun j ↦ ?_⟩
  have hadd_sum : ∀ (s : Finset (Fin m)) (c : Fin m → ℝ) (w : V → ℝ),
      inner (∑ i ∈ s, c i • basis i) w = ∑ i ∈ s, c i * inner (basis i) w := by
    intro s c w
    induction s using Finset.induction_on with
    | empty =>
      have h0 : inner 0 w = 0 := by
        have := hsmul 0 (0 : V → ℝ) w
        simpa using this
      exact h0
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, hadd, hsmul, ih, Finset.sum_insert hx]
  rw [hadd_sum]
  have hLj := congrFun (LinearMap.mem_ker.mp ha_ker) j
  simpa [L] using hLj

end LinearCombHelper

section CourantUpper

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Theorem 4.1 (Strong nodal domain upper bound)**: If `k : Fin |V|` has eigenvalue `λ_k`
repeated `r` times (`λ_k = λ_{k + r - 1} < λ_{k + r}`, or `k + r = |V|`), then for any
eigenfunction `f` with `L f = λ_k f`, `\mathfrak{S}(f) ≤ k + r`. (In `0`-indexed `Fin |V|`,
`k` corresponds to `1`-indexed `k + 1`, so `1`-indexed `k_1 + r - 1` equals `k + r`.) -/
theorem strongDomainCount_le_eigenvalue_upper (Γ : SignedHypergraph V)
    (hdeg : ∀ v : V, 0 < Γ.degree v) (k : Fin (Fintype.card V))
    {f : V → ℝ} (hf : Γ.normLaplacian *ᵥ f = Γ.eigenvalues k • f) :
    ∀ m : Fin (Fintype.card V), Γ.strongDomainCount f = (m : ℕ) + 1 →
      Γ.eigenvalues m ≤ Γ.eigenvalues k := by
  classical
  intro m hm
  have hfin : (Γ.strongDomains f).Finite := Set.toFinite _
  let doms : Finset (Set V) := hfin.toFinset
  have hcard : doms.card = (m : ℕ) + 1 := by
    rw [← Set.ncard_eq_toFinset_card _ hfin, ← strongDomainCount_def, hm]
  let eDom : Fin ((m : ℕ) + 1) ≃ doms := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  let basis : Fin ((m : ℕ) + 1) → (V → ℝ) := fun i v ↦
    if v ∈ (eDom i).1 then f v else 0
  obtain ⟨φ, heig, horth⟩ := Γ.exists_orthonormal_eigenbasis hdeg
  let vecs : Fin (m : ℕ) → (V → ℝ) := fun j ↦ φ ⟨j.1, Nat.lt_trans j.2 m.2⟩
  obtain ⟨a, ha_ne, ha_orth⟩ := exists_linear_comb_orthog basis (Nat.lt_succ_self (m : ℕ)) vecs
    Γ.weightedInner (Γ.weightedInner_add_left) (Γ.weightedInner_smul_left)
  set g : V → ℝ := ∑ i : Fin ((m : ℕ) + 1), a i • basis i
  have hg_orth : ∀ i : Fin (Fintype.card V), i < m → Γ.weightedInner g (φ i) = 0 := by
    intro i hi
    exact ha_orth ⟨i.1, hi⟩
  have hg_ne : g ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ha_ne
    have hS_mem : (eDom i₀).1 ∈ Γ.strongDomains f :=
      (Set.Finite.mem_toFinset hfin).mp (eDom i₀).2
    obtain ⟨u₀, hu₀, huS⟩ := hS_mem
    have hgu₀ : g u₀ = a i₀ * f u₀ := by
      simp only [g, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i₀]
      · have hu_in : u₀ ∈ (eDom i₀).1 := huS ▸ SPath.refl hu₀
        simp [basis, hu_in]
      · intro i _ hi
        have hdisj : Disjoint (eDom i).1 (eDom i₀).1 := by
          obtain ⟨u₁, -, huS₁⟩ := (Set.Finite.mem_toFinset hfin).mp (eDom i).2
          have hne_set : (eDom i).1 ≠ (eDom i₀).1 := fun h ↦
            hi (eDom.injective (Subtype.ext h))
          rw [← huS₁, ← huS] at hne_set ⊢
          exact (disjoint_or_eq_strongDomainOf u₁ u₀).resolve_right hne_set
        have hu_in : u₀ ∈ (eDom i₀).1 := huS ▸ SPath.refl hu₀
        have hu_not : u₀ ∉ (eDom i).1 := Set.disjoint_right.mp hdisj hu_in
        simp [basis, hu_not]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    intro hg0
    rw [hg0] at hgu₀
    exact (mul_ne_zero hi₀ hu₀) hgu₀.symm
  have hcf := Γ.courantFischer_le_of_orthog hdeg heig horth m hg_orth
  let af : V → ℝ := fun v ↦
    if h : ∃ i : Fin ((m : ℕ) + 1), v ∈ (eDom i).1 then a h.choose else 0
  have hg_eq : g = fun v ↦ af v * f v := by
    ext v
    by_cases hv : ∃ i : Fin ((m : ℕ) + 1), v ∈ (eDom i).1
    · simp only [af, hv, ↓reduceDIte]
      simp only [g, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single hv.choose]
      · simp [basis, hv.choose_spec]
      · intro i _ hi
        have hdisj : Disjoint (eDom i).1 (eDom hv.choose).1 := by
          obtain ⟨u₁, -, huS₁⟩ := (Set.Finite.mem_toFinset hfin).mp (eDom i).2
          obtain ⟨u₂, -, huS₂⟩ := (Set.Finite.mem_toFinset hfin).mp (eDom hv.choose).2
          have hne_set : (eDom i).1 ≠ (eDom hv.choose).1 := fun h ↦
            hi (eDom.injective (Subtype.ext h))
          rw [← huS₁, ← huS₂] at hne_set ⊢
          exact (disjoint_or_eq_strongDomainOf u₁ u₂).resolve_right hne_set
        have hv_not : v ∉ (eDom i).1 := Set.disjoint_right.mp hdisj hv.choose_spec
        simp [basis, hv_not]
      · intro h; exact absurd (Finset.mem_univ _) h
    · push Not at hv
      have haf0 : af v = 0 := by
        simp only [af, dite_eq_right_iff]
        rintro ⟨i, hi⟩
        exact (hv i hi).elim
      rw [haf0, zero_mul]
      simp only [g, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hvi : v ∉ (eDom i).1 := hv i
      simp [basis, hvi]
  have hquad := Γ.weightedInner_mul_normLaplacian_mul_eq_sum_edges hdeg af f
  rw [← hg_eq, hf] at hquad
  have hfg : Γ.weightedInner g (fun v ↦ af v * (Γ.eigenvalues k • f) v) =
      Γ.eigenvalues k * Γ.weightedInner g g := by
    rw [hg_eq]
    simp only [weightedInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  have hnonpos : ∑ e ∈ Γ.edges, ∑ x ∈ e, ∑ y ∈ e,
      Γ.edgeSign e * f x * f y * (af x - af y) ^ 2 ≤ 0 := by
    refine Finset.sum_nonpos fun e he ↦ Finset.sum_nonpos fun x hx ↦ Finset.sum_nonpos fun y hy ↦ ?_
    by_cases hpos : 0 < Γ.edgeSign e * f x * f y
    · have hfx : f x ≠ 0 := fun h0 ↦ by simp [h0] at hpos
      have hfy : f y ≠ 0 := fun h0 ↦ by simp [h0] at hpos
      have hx_dom : Γ.strongDomainOf f x ∈ Γ.strongDomains f :=
        Γ.strongDomainOf_mem_strongDomains hfx
      have hy_dom : y ∈ Γ.strongDomainOf f x :=
        SPath.of_sAdj ⟨e, he, hx, hy, by linarith⟩
      let ix : Fin ((m : ℕ) + 1) :=
        eDom.symm ⟨Γ.strongDomainOf f x, (Set.Finite.mem_toFinset hfin).mpr hx_dom⟩
      have hx_in : x ∈ (eDom ix).1 := by
        have heq : (eDom ix).1 = Γ.strongDomainOf f x := by simp [ix]
        rw [heq]; exact SPath.refl hfx
      have hy_in : y ∈ (eDom ix).1 := by
        have heq : (eDom ix).1 = Γ.strongDomainOf f x := by simp [ix]
        rw [heq]; exact hy_dom
      have huniq : ∀ {v : V} {i : Fin ((m : ℕ) + 1)}, v ∈ (eDom i).1 →
          af v = a i := by
        intro v i hv
        have hex : ∃ j : Fin ((m : ℕ) + 1), v ∈ (eDom j).1 := ⟨i, hv⟩
        simp only [af, hex, ↓reduceDIte]
        have hchoose_eq : hex.choose = i := by
          by_contra hne
          obtain ⟨u₁, -, huS₁⟩ := (Set.Finite.mem_toFinset hfin).mp (eDom hex.choose).2
          obtain ⟨u₂, -, huS₂⟩ := (Set.Finite.mem_toFinset hfin).mp (eDom i).2
          have hne_set : (eDom hex.choose).1 ≠ (eDom i).1 := fun h ↦
            hne (eDom.injective (Subtype.ext h))
          rw [← huS₁, ← huS₂] at hne_set
          have hdisj := (disjoint_or_eq_strongDomainOf u₁ u₂).resolve_right hne_set
          rw [huS₁, huS₂] at hdisj
          exact Set.disjoint_left.mp hdisj hex.choose_spec hv
        rw [hchoose_eq]
      rw [huniq hx_in, huniq hy_in, sub_self, zero_pow two_ne_zero, mul_zero]
    · push Not at hpos
      exact mul_nonpos_of_nonpos_of_nonneg hpos (sq_nonneg _)
  have hgg_pos : 0 < Γ.weightedInner g g := Γ.weightedInner_self_pos hdeg hg_ne
  have hray_le : Γ.weightedInner g (Γ.normLaplacian *ᵥ g) ≤
      Γ.eigenvalues k * Γ.weightedInner g g := by
    rw [hquad, hfg]
    linarith
  have hmul_le : Γ.eigenvalues m * Γ.weightedInner g g ≤ Γ.eigenvalues k * Γ.weightedInner g g :=
    hcf.trans hray_le
  exact le_of_mul_le_mul_right hmul_le hgg_pos

/-- **Theorem 4.1 (Strong nodal domain bound, explicit multiplicity form)**: if
`k + r = Fintype.card V` or `Γ.eigenvalues k < Γ.eigenvalues ⟨k + r, _⟩`, then
`Γ.strongDomainCount f ≤ k.1 + r`. (For `1`-indexed `k₁ = k.1 + 1`, this is `S(f) ≤ k₁ + r - 1`.) -/
theorem strongDomainCount_le_add_mult (Γ : SignedHypergraph V)
    (hdeg : ∀ v : V, 0 < Γ.degree v) (k : Fin (Fintype.card V)) {r : ℕ}
    (hr : ∀ hlt : k.1 + r < Fintype.card V,
      Γ.eigenvalues k < Γ.eigenvalues ⟨k.1 + r, hlt⟩)
    {f : V → ℝ} (hf : Γ.normLaplacian *ᵥ f = Γ.eigenvalues k • f) :
    Γ.strongDomainCount f ≤ k.1 + r := by
  by_contra hgt
  push Not at hgt
  have hne_zero : 0 < Γ.strongDomainCount f := by omega
  have hle_card : Γ.strongDomainCount f ≤ Fintype.card V := by
    classical
    have hfin : (Γ.strongDomains f).Finite := Set.toFinite _
    rw [strongDomainCount_def, Set.ncard_eq_toFinset_card _ hfin]
    let pick : hfin.toFinset → V := fun S ↦ ((Set.Finite.mem_toFinset hfin).mp S.2).choose
    have hpick_inj : Function.Injective pick := by
      rintro ⟨S₁, hS₁⟩ ⟨S₂, hS₂⟩ heq
      have hp₁ := ((Set.Finite.mem_toFinset hfin).mp hS₁).choose_spec
      have hp₂ := ((Set.Finite.mem_toFinset hfin).mp hS₂).choose_spec
      have heq' : ((Set.Finite.mem_toFinset hfin).mp hS₁).choose =
          ((Set.Finite.mem_toFinset hfin).mp hS₂).choose := heq
      exact Subtype.ext (hp₁.2.symm.trans (congrArg (Γ.strongDomainOf f) heq' |>.trans hp₂.2))
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective pick hpick_inj
  have hlt : k.1 + r < Fintype.card V := lt_of_lt_of_le hgt hle_card
  let m : Fin (Fintype.card V) := ⟨Γ.strongDomainCount f - 1, by omega⟩
  have hm : Γ.strongDomainCount f = (m : ℕ) + 1 := by simp [m]; omega
  have hle := Γ.strongDomainCount_le_eigenvalue_upper hdeg k hf m hm
  have hkr_le_m : (⟨k.1 + r, hlt⟩ : Fin (Fintype.card V)) ≤ m := by
    simp [Fin.le_def, m]
    omega
  have hstrict := hr hlt
  have hmono := Γ.eigenvalues_mono hkr_le_m
  linarith

private lemma weakDomain_trial_isEigenvector (Γ : SignedHypergraph V)
    (hdeg : ∀ v : V, 0 < Γ.degree v) (k : Fin (Fintype.card V))
    {f : V → ℝ} (hf : Γ.normLaplacian *ᵥ f = Γ.eigenvalues k • f)
    {φ : Fin (Fintype.card V) → (V → ℝ)}
    (heig : ∀ i, Γ.normLaplacian *ᵥ φ i = Γ.eigenvalues i • φ i)
    (horth : ∀ i j, Γ.weightedInner (φ i) (φ j) = if i = j then 1 else 0)
    (hfin : (Γ.weakDomains f).Finite)
    (eDom : Fin hfin.toFinset.card ≃ hfin.toFinset)
    (a : Fin hfin.toFinset.card → ℝ) (ha_ne : a ≠ 0)
    (basis : Fin hfin.toFinset.card → (V → ℝ))
    (hbasis_mem : ∀ i v, v ∈ (eDom i).1 → f v ≠ 0 → basis i v = f v)
    (hbasis_notMem : ∀ i v, ¬ (v ∈ (eDom i).1 ∧ f v ≠ 0) → basis i v = 0)
    (hg_orth : ∀ i : Fin (Fintype.card V), i < k →
      Γ.weightedInner (∑ j : Fin hfin.toFinset.card, a j • basis j) (φ i) = 0) :
    let coeff : Γ.weakDomains f → ℝ := fun D ↦
      a (eDom.symm ⟨D.1, (Set.Finite.mem_toFinset hfin).mpr D.2⟩)
    let g : V → ℝ := ∑ j : Fin hfin.toFinset.card, a j • basis j
    g ≠ 0 ∧
      (∀ v : V, f v = 0 → g v = 0) ∧
      (∀ (D : Γ.weakDomains f) {v : V}, v ∈ D.1 → f v ≠ 0 → g v = coeff D * f v) ∧
      Γ.normLaplacian *ᵥ g = Γ.eigenvalues k • g := by
  classical
  intro coeff g
  have hnonzero_disj : ∀ (i j : Fin hfin.toFinset.card) (v : V),
      v ∈ (eDom i).1 → v ∈ (eDom j).1 → f v ≠ 0 → i = j := by
    intro i j v hvi hvj hfv
    obtain ⟨u₁, hu₁, huD₁⟩ := (Set.Finite.mem_toFinset hfin).mp (eDom i).2
    obtain ⟨u₂, -, huD₂⟩ := (Set.Finite.mem_toFinset hfin).mp (eDom j).2
    have h1 : v ∈ Γ.weakCoreOf f u₁ := (mem_weakDomainOf_of_ne_zero hfv).mp (huD₁ ▸ hvi)
    have h2 : v ∈ Γ.weakCoreOf f u₂ := (mem_weakDomainOf_of_ne_zero hfv).mp (huD₂ ▸ hvj)
    have hset : (eDom i).1 = (eDom j).1 :=
      huD₁.symm.trans (((weakDomainOf_eq_iff hu₁).mpr (h1.trans h2.symm)).trans huD₂)
    exact eDom.injective (Subtype.ext hset)
  have hg_ne : g ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ha_ne
    obtain ⟨u₀, hu₀, huD⟩ := (Set.Finite.mem_toFinset hfin).mp (eDom i₀).2
    have hgu₀ : g u₀ = a i₀ * f u₀ := by
      simp only [g, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i₀]
      · have hu_in : u₀ ∈ (eDom i₀).1 := huD ▸ ⟨u₀, WPath.refl hu₀, Or.inl ⟨rfl, hu₀⟩⟩
        rw [hbasis_mem i₀ u₀ hu_in hu₀]
      · intro i _ hi
        have hu_not : ¬ (u₀ ∈ (eDom i).1 ∧ f u₀ ≠ 0) := by
          rintro ⟨hu_in, _⟩
          have hu_in0 : u₀ ∈ (eDom i₀).1 := huD ▸ ⟨u₀, WPath.refl hu₀, Or.inl ⟨rfl, hu₀⟩⟩
          exact hi (hnonzero_disj i i₀ u₀ hu_in hu_in0 hu₀)
        rw [hbasis_notMem i u₀ hu_not, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    intro hg0
    rw [hg0] at hgu₀
    exact (mul_ne_zero hi₀ hu₀) hgu₀.symm
  let af : V → ℝ := fun v ↦
    if h : ∃ i : Fin hfin.toFinset.card, v ∈ (eDom i).1 ∧ f v ≠ 0 then a h.choose else 0
  have hg_eq_af : g = fun v ↦ af v * f v := by
    ext v
    by_cases hv : ∃ i : Fin hfin.toFinset.card, v ∈ (eDom i).1 ∧ f v ≠ 0
    · simp only [af, hv, ↓reduceDIte, g, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single hv.choose]
      · rw [hbasis_mem hv.choose v hv.choose_spec.1 hv.choose_spec.2]
      · intro i _ hi
        have hnot : ¬ (v ∈ (eDom i).1 ∧ f v ≠ 0) := by
          rintro ⟨hvi, hfv⟩
          exact hi (hnonzero_disj i hv.choose v hvi hv.choose_spec.1 hfv)
        rw [hbasis_notMem i v hnot, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hv' : ∀ i : Fin hfin.toFinset.card, ¬ (v ∈ (eDom i).1 ∧ f v ≠ 0) :=
        fun i hi ↦ hv ⟨i, hi⟩
      have haf0 : af v = 0 := by
        simp only [af, dite_eq_right_iff]
        rintro ⟨i, hi⟩
        exact (hv' i hi).elim
      rw [haf0, zero_mul]
      simp only [g, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hbasis_notMem i v (hv' i), mul_zero]
  have hcf_ge : Γ.eigenvalues k * Γ.weightedInner g g ≤
      Γ.weightedInner g (Γ.normLaplacian *ᵥ g) :=
    Γ.courantFischer_le_of_orthog hdeg heig horth k hg_orth
  have hquad := Γ.weightedInner_mul_normLaplacian_mul_eq_sum_edges hdeg af f
  rw [← hg_eq_af, hf] at hquad
  have hfg : Γ.weightedInner g (fun v ↦ af v * (Γ.eigenvalues k • f) v) =
      Γ.eigenvalues k * Γ.weightedInner g g := by
    rw [hg_eq_af]
    simp only [weightedInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  have hnonpos : ∑ e ∈ Γ.edges, ∑ x ∈ e, ∑ y ∈ e,
      Γ.edgeSign e * f x * f y * (af x - af y) ^ 2 ≤ 0 := by
    refine Finset.sum_nonpos fun e he ↦ Finset.sum_nonpos fun x hx ↦ Finset.sum_nonpos fun y hy ↦ ?_
    by_cases hpos : 0 < Γ.edgeSign e * f x * f y
    · have hfx : f x ≠ 0 := fun h0 ↦ by simp [h0] at hpos
      have hfy : f y ≠ 0 := fun h0 ↦ by simp [h0] at hpos
      have hx_dom : Γ.weakDomainOf f x ∈ Γ.weakDomains f := Γ.weakDomainOf_mem_weakDomains hfx
      have hy_dom : y ∈ Γ.weakDomainOf f x :=
        ⟨y, (SPath.of_sAdj ⟨e, he, hx, hy, by linarith⟩).wPath, Or.inl ⟨rfl, hfy⟩⟩
      let ix : Fin hfin.toFinset.card :=
        eDom.symm ⟨Γ.weakDomainOf f x, (Set.Finite.mem_toFinset hfin).mpr hx_dom⟩
      have hx_in : x ∈ (eDom ix).1 := by
        have heq : (eDom ix).1 = Γ.weakDomainOf f x := by simp [ix]
        rw [heq]
        exact ⟨x, WPath.refl hfx, Or.inl ⟨rfl, hfx⟩⟩
      have hy_in : y ∈ (eDom ix).1 := by
        have heq : (eDom ix).1 = Γ.weakDomainOf f x := by simp [ix]
        rw [heq]
        exact hy_dom
      have huniq : ∀ {v : V} (hv : f v ≠ 0) (hv_in : v ∈ (eDom ix).1), af v = a ix := by
        intro v hv hv_in
        have hex : ∃ j : Fin hfin.toFinset.card, v ∈ (eDom j).1 ∧ f v ≠ 0 := ⟨ix, hv_in, hv⟩
        simp only [af, hex, ↓reduceDIte]
        rw [hnonzero_disj hex.choose ix v hex.choose_spec.1 hv_in hv]
      rw [huniq hfx hx_in, huniq hfy hy_in, sub_self, zero_pow two_ne_zero, mul_zero]
    · push Not at hpos
      exact mul_nonpos_of_nonpos_of_nonneg hpos (sq_nonneg _)
  have hcf_le : Γ.weightedInner g (Γ.normLaplacian *ᵥ g) ≤
      Γ.eigenvalues k * Γ.weightedInner g g := by
    rw [hquad, hfg]
    linarith
  have hcf_eq : Γ.weightedInner g (Γ.normLaplacian *ᵥ g) =
      Γ.eigenvalues k * Γ.weightedInner g g := le_antisymm hcf_le hcf_ge
  have hg_eig := Γ.isEigenvector_of_courantFischer_eq hdeg heig horth k hg_orth hcf_eq
  refine ⟨hg_ne, fun v hfv ↦ ?_, ?_, hg_eig⟩
  · rw [hg_eq_af]
    simp [hfv]
  · intro D v hvD hfv
    have hex_i : ∃ i : Fin hfin.toFinset.card, v ∈ (eDom i).1 ∧ f v ≠ 0 :=
      ⟨eDom.symm ⟨D.1, (Set.Finite.mem_toFinset hfin).mpr D.2⟩, by simpa using hvD, hfv⟩
    rw [hg_eq_af]
    simp only [af, hex_i, ↓reduceDIte]
    have hid : hex_i.choose = eDom.symm ⟨D.1, (Set.Finite.mem_toFinset hfin).mpr D.2⟩ :=
      hnonzero_disj _ _ v hex_i.choose_spec.1 (by simpa using hvD) hfv
    rw [hid]

/-- **Theorem 4.1 (Weak nodal domain bound, general disconnected case)**: on a signed hypergraph
`Γ` with `c = Γ.componentCount` connected components and positive vertex degrees, for any
function `f` satisfying `L f = λ_k f`, `Γ.weakDomainCount f ≤ k.1 + Γ.componentCount`
(i.e. `\mathfrak{W}(f_k) ≤ k + c - 1` in `1`-based indexing). -/
theorem weakDomainCount_le_add_componentCount (Γ : SignedHypergraph V)
    (hdeg : ∀ v : V, 0 < Γ.degree v) (k : Fin (Fintype.card V)) {f : V → ℝ}
    (hf : Γ.normLaplacian *ᵥ f = Γ.eigenvalues k • f) :
    Γ.weakDomainCount f ≤ k.1 + Γ.componentCount := by
  classical
  by_contra hgt
  push Not at hgt
  have hfinD : (Γ.weakDomains f).Finite := Set.toFinite _
  let doms : Finset (Set V) := hfinD.toFinset
  have hcardD : doms.card = Γ.weakDomainCount f := by
    rw [← Set.ncard_eq_toFinset_card _ hfinD, weakDomainCount_def]
  have hfinC : Γ.toHypergraph.components.Finite := Set.toFinite _
  let comps : Finset (Set V) := hfinC.toFinset
  have hcardC : comps.card = Γ.componentCount := by
    rw [← Set.ncard_eq_toFinset_card _ hfinC, componentCount_def, Hypergraph.componentCount_def]
  let actComps : Finset (Set V) := comps.filter fun C ↦ ∃ v ∈ C, f v ≠ 0
  have hact_le_c : actComps.card ≤ Γ.componentCount :=
    (Finset.card_filter_le _ _).trans_eq hcardC
  have hk_lt_m : k.1 + actComps.card < doms.card := by omega
  let eDom : Fin doms.card ≃ doms := (Fintype.equivFinOfCardEq (Fintype.card_coe doms)).symm
  let eComp : Fin actComps.card ≃ actComps :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe actComps)).symm
  let basis : Fin doms.card → (V → ℝ) := fun i v ↦
    if v ∈ (eDom i).1 ∧ f v ≠ 0 then f v else 0
  let compPiece : Fin actComps.card → (V → ℝ) := fun j v ↦
    if v ∈ (eComp j).1 then f v else 0
  obtain ⟨φ, heig, horth⟩ := Γ.exists_orthonormal_eigenbasis hdeg
  let nvecs : ℕ := k.1 + actComps.card
  let vecs : Fin nvecs → (V → ℝ) := fun j ↦
    if hj : j.1 < k.1 then φ ⟨j.1, lt_trans hj k.2⟩
    else compPiece ⟨j.1 - k.1, by omega⟩
  obtain ⟨a, ha_ne, ha_orth⟩ := exists_linear_comb_orthog basis hk_lt_m vecs
    Γ.weightedInner (Γ.weightedInner_add_left) (Γ.weightedInner_smul_left)
  have hg_orth_lt_k : ∀ i : Fin (Fintype.card V), i < k →
      Γ.weightedInner (∑ j : Fin doms.card, a j • basis j) (φ i) = 0 := by
    intro i hi
    have hj : (⟨i.1, Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)⟩ : Fin nvecs).1 < k.1 := hi
    simpa [vecs, hj] using ha_orth ⟨i.1, Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)⟩
  obtain ⟨hg_ne, hg0, hg_val, hg_eig⟩ :=
    weakDomain_trial_isEigenvector Γ hdeg k hf heig horth hfinD eDom a ha_ne basis
      (fun i v h1 h2 ↦ ite_eq_left_iff.mpr fun h ↦ (h ⟨h1, h2⟩).elim)
      (fun i v h ↦ ite_eq_right_iff.mpr fun h' ↦ (h h').elim)
      hg_orth_lt_k
  let coeff : Γ.weakDomains f → ℝ := fun D ↦
    a (eDom.symm ⟨D.1, (Set.Finite.mem_toFinset hfinD).mpr D.2⟩)
  have hconst_reach : ∀ {D₁ D₂ : Γ.weakDomains f} {x y : V},
      x ∈ D₁.1 → y ∈ D₂.1 → Γ.toHypergraph.VertReachable x y → coeff D₁ = coeff D₂ :=
    Γ.weakDomain_const_of_vertReachable hdeg hf coeff hg0 hg_val hg_eig
  set g : V → ℝ := ∑ j : Fin doms.card, a j • basis j
  have hg_zero : g = 0 := by
    ext v
    by_cases hfv : f v = 0
    · exact hg0 v hfv
    · have hv_comp : Γ.toHypergraph.componentOf v ∈ Γ.toHypergraph.components :=
        Γ.toHypergraph.componentOf_mem_components (by simp)
      have hv_act : Γ.toHypergraph.componentOf v ∈ actComps := by
        rw [Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨hv_comp, v, Γ.toHypergraph.mem_componentOf_self (by simp), hfv⟩
      let j : Fin actComps.card := eComp.symm ⟨Γ.toHypergraph.componentOf v, hv_act⟩
      have hj_eq : (eComp j).1 = Γ.toHypergraph.componentOf v := by simp [j]
      let Dv : Γ.weakDomains f :=
        ⟨Γ.weakDomainOf f v, Γ.weakDomainOf_mem_weakDomains hfv⟩
      have hv_Dv : v ∈ Dv.1 := ⟨v, WPath.refl hfv, Or.inl ⟨rfl, hfv⟩⟩
      have horth_j : Γ.weightedInner g (compPiece j) = 0 := by
        have hidx : k.1 + j.1 < nvecs := by omega
        have h := ha_orth ⟨k.1 + j.1, hidx⟩
        have hnot : ¬ (k.1 + j.1 < k.1) := by omega
        simpa [vecs, hnot, Nat.add_sub_cancel_left] using h
      have hinner_eq : Γ.weightedInner g (compPiece j) =
          coeff Dv * Γ.weightedInner (compPiece j) (compPiece j) := by
        simp only [weightedInner_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hxC : x ∈ (eComp j).1
        · simp only [compPiece, hxC, ↓reduceIte]
          by_cases hfx : f x = 0
          · rw [hg0 x hfx, hfx]; ring
          · have hx_reach : Γ.toHypergraph.VertReachable v x := by
              rw [hj_eq, Hypergraph.mem_componentOf_iff] at hxC
              exact hxC
            let Dx : Γ.weakDomains f :=
              ⟨Γ.weakDomainOf f x, Γ.weakDomainOf_mem_weakDomains hfx⟩
            have hx_Dx : x ∈ Dx.1 := ⟨x, WPath.refl hfx, Or.inl ⟨rfl, hfx⟩⟩
            have hc_eq : a (eDom.symm ⟨Dx.1, (Set.Finite.mem_toFinset hfinD).mpr Dx.2⟩) =
                coeff Dv := hconst_reach hx_Dx hv_Dv hx_reach.symm
            rw [hg_val Dx hx_Dx hfx]
            dsimp only
            rw [hc_eq]
            ring
        · simp only [compPiece, hxC, ↓reduceIte, mul_zero]
      rw [hinner_eq] at horth_j
      have hcomp_ne : compPiece j ≠ 0 := by
        intro hc0
        have hv_in : v ∈ (eComp j).1 := by
          rw [hj_eq]; exact Γ.toHypergraph.mem_componentOf_self (by simp)
        have hv0 := congrFun hc0 v
        simp only [compPiece, hv_in, ↓reduceIte, Pi.zero_apply] at hv0
        exact hfv hv0
      have hpos_j : 0 < Γ.weightedInner (compPiece j) (compPiece j) :=
        Γ.weightedInner_self_pos hdeg hcomp_ne
      have hc0 : a (eDom.symm ⟨Dv.1, (Set.Finite.mem_toFinset hfinD).mpr Dv.2⟩) = 0 :=
        (mul_eq_zero.mp horth_j).resolve_right hpos_j.ne'
      rw [hg_val Dv hv_Dv hfv]
      dsimp only
      rw [hc0, zero_mul, Pi.zero_apply]
  exact hg_ne hg_zero

/-- **Theorem 4.1 (Weak nodal domain bound, connected case)**: if `Γ` is connected with positive
vertex degrees and `f` satisfies `L f = λ_k f`, then `Γ.weakDomainCount f ≤ k.1 + 1`
(i.e., `\mathfrak{W}(f_k) ≤ k` in `1`-based indexing). -/
theorem weakDomainCount_le_of_isConnected (Γ : SignedHypergraph V)
    (hconn : Γ.IsConnected) (hdeg : ∀ v : V, 0 < Γ.degree v)
    (k : Fin (Fintype.card V)) {f : V → ℝ}
    (hf : Γ.normLaplacian *ᵥ f = Γ.eigenvalues k • f) :
    Γ.weakDomainCount f ≤ k.1 + 1 := by
  have hc : Γ.componentCount = 1 :=
    (Hypergraph.isConnected_iff_componentCount_eq_one Γ.toHypergraph).mp hconn
  simpa [hc] using Γ.weakDomainCount_le_add_componentCount hdeg k hf

/-- Counterexample showing that the weak nodal domain bound of Theorem 4.1 fails for the
Jost–Mulas normalized Laplacian `jostMulasLaplacian` already on the single `3`-edge
`singleThreeEdgePos`: `0` is the first eigenvalue (`k = 0`, so `1`-indexed `k = 1`) with
eigenfunction `f = (1, -1, 0)`, yet `singleThreeEdgePos.weakDomainCount f = 2 > 1`. -/
theorem singleThreeEdgePos_jostMulas_weakDomainCount_gt :
    ∃ f : Fin 3 → ℝ, f ≠ 0 ∧ singleThreeEdgePos.jostMulasLaplacian *ᵥ f = (0 : ℝ) • f ∧
      1 < singleThreeEdgePos.weakDomainCount f := by
  let f : Fin 3 → ℝ := ![1, -1, 0]
  refine ⟨f, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp [f] at h0
  · ext i
    fin_cases i <;>
      simp [f, jostMulasLaplacian_mulVec_apply, Finset.filter_singleton, Fin.sum_univ_three]
  · have h0 : f 0 ≠ 0 := by simp [f]
    have h1 : f 1 ≠ 0 := by simp [f]
    have hne : singleThreeEdgePos.weakDomainOf f 0 ≠ singleThreeEdgePos.weakDomainOf f 1 := by
      intro heq
      have hw : singleThreeEdgePos.WPath f 0 1 := (weakDomainOf_eq_iff h0).mp heq
      have hconst : ∀ {s : ℝ} {a b : Fin 3}, singleThreeEdgePos.SimpleZeroPath f s a b → s = 1 := by
        rintro s a b ⟨q, _, _, edges, _, _, _, _, hedges, _, rfl⟩
        refine Finset.prod_eq_one fun i _ ↦ ?_
        have he' : edges i = Finset.univ := Finset.mem_singleton.mp (by simpa using (hedges i).1)
        rw [he', singleThreeEdgePos_edgeSign_univ]
      have hwj : ∀ {a b : Fin 3}, singleThreeEdgePos.WJump f a b → 0 < f a * f b := by
        rintro a b ⟨s, hc, hpos⟩
        rw [hconst hc, mul_one] at hpos
        exact hpos
      have hpos : 0 < f 0 * f 1 := by
        have htrans : ∀ {a b : Fin 3}, Relation.ReflTransGen (singleThreeEdgePos.WJump f) a b →
            f a ≠ 0 → 0 < f a * f b := by
          intro a b hrt ha
          induction hrt with
          | refl => exact mul_self_pos.mpr ha
          | @tail c d _ hcd ih =>
            have hc0 : f c ≠ 0 := hcd.ne_zero_left
            have h1 := ih
            have h2 := hwj hcd
            have hmul : 0 < (f a * f c) * (f c * f d) := mul_pos h1 h2
            have hsq : 0 < f c * f c := mul_self_pos.mpr hc0
            have hfac : (f a * f c) * (f c * f d) = (f c * f c) * (f a * f d) := by ring
            rw [hfac] at hmul
            exact pos_of_mul_pos_right hmul hsq.le
        exact htrans hw.2.2 h0
      simp [f] at hpos
      norm_num at hpos
    have hfin : (singleThreeEdgePos.weakDomains f).Finite := Set.toFinite _
    have hsub : ({singleThreeEdgePos.weakDomainOf f 0, singleThreeEdgePos.weakDomainOf f 1} :
        Finset (Set (Fin 3))) ⊆ hfin.toFinset := by
      intro D hD
      simp only [Finset.mem_insert, Finset.mem_singleton, Set.Finite.mem_toFinset] at hD ⊢
      rcases hD with rfl | rfl
      · exact singleThreeEdgePos.weakDomainOf_mem_weakDomains h0
      · exact singleThreeEdgePos.weakDomainOf_mem_weakDomains h1
    have hcard : 2 ≤ singleThreeEdgePos.weakDomainCount f := by
      rw [weakDomainCount_def, Set.ncard_eq_toFinset_card _ hfin]
      simpa [Finset.card_pair hne] using Finset.card_le_card hsub
    omega

end CourantUpper

end SignedHypergraph

end Papers.arxiv_2207_02664
