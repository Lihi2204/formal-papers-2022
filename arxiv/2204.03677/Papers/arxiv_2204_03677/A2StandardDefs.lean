module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha Feigin, Martin Vrabec, "Bispectrality
   of $AG_2$ Calogero-Moser-Sutherland system", arXiv:2204.03677 (v1),
   https://arxiv.org/abs/2204.03677, DOI: https://doi.org/10.1007/s11040-022-09440-7. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03677.Defs
public import Papers.arxiv_2204_03677.MacdonaldRuijsenaars
public import Papers.arxiv_2204_03677.RatListHelpers
import Mathlib.Tactic.FinCases

/-!
# Standard $A_2$ Root Configuration, Shift Sets, and Limit Operator $\widetilde{D}_0$

Formalizes, under standard Lean axioms, the foundational definitions and basic structural
properties for Section 7.2 of Feigin and Vrabec on the standard three-variable $A_2$ realization
$A_2 = \{e_i - e_j : 1 \le i \neq j \le 3\} \subset \mathbb{C}^3$ of the $m = 0$ dual
difference operator $\widetilde{D}_0$.

## Main declarations

* `stdBasis3`, `perm3Equiv`, `a2StdPosRoots`, `a2StdRoots`, `a2StdConfig`,
  `mem_weylGroup_a2StdConfig_iff`, `isWeylInvariantConfig_a2StdConfig`: standard $A_2$ root
  configuration in $\mathbb{C}^3$ and its $S_3$ Weyl group.
* `a2StdQuasiInvariantSubring`, `a2StdQuasiInvariantSubring_eq`, `a2StdS1`, `a2StdS2`, `a2StdS`,
  `disjoint_a2StdS1_a2StdS2`, `mem_a2StdS_cases`, `isWeylInvariantShifts_a2StdS`: quasi-invariant
  entire subring and shift support $S = S_1 \cup S_2$.
* `a2StdCoeff`, `a2StdOp`, `a2StdTildeD0`, `satisfiesSymmetryCond_a2StdCoeff`,
  `satisfiesDegreeZeroCond_a2StdCoeff`: rational coefficients $a_\tau(z)$, operators $D$ and
  $\widetilde{D}_0$, $S_3$-equivariance $(D_3)$, and degree-zero condition $(D_1)$.

## Source correspondence

In `AG2RationalBispectrality.tex` (`arXiv:2204.03677v1`),
Section 7 (, lines 1282–1301):

* Lines 1282–1288: `stdBasis3`, `a2StdPosRoots`, `a2StdRoots`, `a2StdConfig`, `a2StdS1`,
  `a2StdS2`, `a2StdS`, `a2StdS1_eq`, `a2StdS2_eq`, `disjoint_a2StdS1_a2StdS2`,
  `a2StdQuasiInvariantSubring`, `a2StdQuasiInvariantSubring_eq`.
* Equation `(7.2)` (, lines 1289–1297): `a2StdCoeff`,
  `a2StdOp`, `a2StdTildeD0`, `satisfiesSymmetryCond_a2StdCoeff`,
  `satisfiesDegreeZeroCond_a2StdCoeff`.
* Lines 1300–1301: `a2StdS1_eq_filter`, `a2StdS2_eq_filter`, `a2StdS1_eq_filter_int`,
  `a2StdS2_eq_filter_int`.

## Formalization notes

None.
-/

public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2204_03677

/-! ### 1. Standard $A_2$ Root System and $S_3$ Weyl Group in $\mathbb{C}^3$ -/

section StandardA2RootSystem

/-- Standard basis vector $e_i \in \mathbb{C}^3$ (`i : Fin 3`). -/
def stdBasis3 (i : Fin 3) : Fin 3 → ℂ := Pi.single i 1

theorem stdBasis3_def (i : Fin 3) : stdBasis3 i = Pi.single i 1 := by rfl

@[simp] theorem stdBasis3_apply (i k : Fin 3) :
    stdBasis3 i k = if k = i then 1 else 0 := by
  simp [stdBasis3, Pi.single_apply]

@[simp] theorem bilinPair_stdBasis3_left (i : Fin 3) (z : Fin 3 → ℂ) :
    bilinPair (stdBasis3 i) z = z i := by
  simp [stdBasis3]

@[simp] theorem bilinPair_stdBasis3_right (z : Fin 3 → ℂ) (i : Fin 3) :
    bilinPair z (stdBasis3 i) = z i := by
  simp [stdBasis3]

theorem bilinPair_stdBasis3_sub_self {i j : Fin 3} (hij : i ≠ j) :
    bilinPair (stdBasis3 i - stdBasis3 j) (stdBasis3 i - stdBasis3 j) = 2 := by
  simp only [bilinPair_sub_left, bilinPair_sub_right, bilinPair_stdBasis3_left, stdBasis3_apply]
  simp [hij, hij.symm]; norm_num

theorem stdBasis3_sub_ne_zero {i j : Fin 3} (hij : i ≠ j) : stdBasis3 i - stdBasis3 j ≠ 0 :=
  ne_zero_of_bilinPair_self_ne_zero (by rw [bilinPair_stdBasis3_sub_self hij]; norm_num)

/-- Linear automorphism of `Fin 3 → ℂ` permuting coordinates via `z ↦ z ∘ σ⁻¹`. -/
def perm3Equiv (σ : Equiv.Perm (Fin 3)) : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun z := z ∘ ⇑σ⁻¹
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun z := z ∘ ⇑σ
  left_inv z := by ext i; simp
  right_inv z := by ext i; simp

@[simp] theorem perm3Equiv_apply (σ : Equiv.Perm (Fin 3)) (z : Fin 3 → ℂ) (i : Fin 3) :
    perm3Equiv σ z i = z (σ⁻¹ i) := by rfl

theorem perm3Equiv_one : perm3Equiv 1 = 1 := by ext z i; simp

theorem perm3Equiv_mul (σ τ : Equiv.Perm (Fin 3)) :
    perm3Equiv (σ * τ) = perm3Equiv σ * perm3Equiv τ := by
  ext z i; simp [mul_inv_rev]

@[simp] theorem perm3Equiv_symm (σ : Equiv.Perm (Fin 3)) :
    (perm3Equiv σ).symm = perm3Equiv σ⁻¹ := by
  ext z i; simp [perm3Equiv]

theorem bilinPair_perm3Equiv (σ : Equiv.Perm (Fin 3)) (u v : Fin 3 → ℂ) :
    bilinPair (perm3Equiv σ u) (perm3Equiv σ v) = bilinPair u v := by
  simp only [bilinPair_def, perm3Equiv_apply]
  exact Equiv.sum_comp σ⁻¹ fun k ↦ u k * v k

@[simp] theorem perm3Equiv_stdBasis3 (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    perm3Equiv σ (stdBasis3 i) = stdBasis3 (σ i) := by
  ext k; simp [Equiv.symm_apply_eq]

/-- Orthogonal reflection across the hyperplane $z_i = z_j$ coincides with coordinate swap
`perm3Equiv (Equiv.swap i j)`. -/
theorem orthoReflectEquiv_stdBasis3_sub {i j : Fin 3} (hij : i ≠ j) :
    orthoReflectEquiv (stdBasis3 i - stdBasis3 j)
        (by rw [bilinPair_stdBasis3_sub_self hij]; norm_num) =
      perm3Equiv (Equiv.swap i j) := by
  ext z k
  rw [orthoReflectEquiv_apply, orthoReflect_apply_eq, bilinPair_stdBasis3_sub_self hij,
    bilinPair_sub_left, bilinPair_stdBasis3_left, bilinPair_stdBasis3_left, perm3Equiv_apply]
  have h2 : 2 * (z i - z j) / 2 = z i - z j := by ring
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h2, stdBasis3_apply, Equiv.swap_inv]
  by_cases hki : k = i <;> by_cases hkj : k = j
  · exact absurd (hki.symm.trans hkj) hij
  · simp [hki, hij]
  · simp [hkj, hij.symm]
  · simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne]

/-- Positive roots $A_{2,+} = \{e_i - e_j : 1 \le i < j \le 3\}$ in $\mathbb{C}^3$. -/
noncomputable def a2StdPosRoots : Finset (Fin 3 → ℂ) := by
  classical exact {![1, -1, 0], ![1, 0, -1], ![0, 1, -1]}

theorem a2StdPosRoots_def :
    a2StdPosRoots = by classical exact {![1, -1, 0], ![1, 0, -1], ![0, 1, -1]} := by rfl

private lemma stdBasis3_01 : stdBasis3 0 - stdBasis3 1 = ![1, -1, 0] := by
  ext k; fin_cases k <;> simp

private lemma stdBasis3_02 : stdBasis3 0 - stdBasis3 2 = ![1, 0, -1] := by
  ext k; fin_cases k <;> simp

private lemma stdBasis3_12 : stdBasis3 1 - stdBasis3 2 = ![0, 1, -1] := by
  ext k; fin_cases k <;> simp

@[simp] theorem mem_a2StdPosRoots {v : Fin 3 → ℂ} :
    v ∈ a2StdPosRoots ↔
      v = stdBasis3 0 - stdBasis3 1 ∨ v = stdBasis3 0 - stdBasis3 2 ∨
        v = stdBasis3 1 - stdBasis3 2 := by
  classical
  rw [a2StdPosRoots_def, stdBasis3_01, stdBasis3_02, stdBasis3_12]
  simp only [Finset.mem_insert, Finset.mem_singleton]

theorem mem_a2StdPosRoots_iff_lt {v : Fin 3 → ℂ} :
    v ∈ a2StdPosRoots ↔ ∃ i j : Fin 3, i < j ∧ v = stdBasis3 i - stdBasis3 j := by
  rw [mem_a2StdPosRoots]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, 1, by decide, rfl⟩
    · exact ⟨0, 2, by decide, rfl⟩
    · exact ⟨1, 2, by decide, rfl⟩
  · rintro ⟨i, j, hij, rfl⟩
    fin_cases i <;> fin_cases j <;> simp_all

/-- Set-comprehension equality for `a2StdPosRoots`. -/
theorem a2StdPosRoots_eq :
    a2StdPosRoots = by
      classical
      exact Finset.image (fun p : Fin 3 × Fin 3 ↦ stdBasis3 p.1 - stdBasis3 p.2)
        (Finset.univ.filter fun p ↦ p.1 < p.2) := by
  classical
  ext v; rw [mem_a2StdPosRoots_iff_lt]; simp [eq_comm]

/-- Full standard $A_2$ root system $A_2 = \{e_i - e_j : 1 \le i \neq j \le 3\}$ in
$\mathbb{C}^3$. -/
noncomputable def a2StdRoots : Finset (Fin 3 → ℂ) := by
  classical exact a2StdPosRoots ∪ a2StdPosRoots.image Neg.neg

theorem a2StdRoots_def :
    a2StdRoots = by classical exact a2StdPosRoots ∪ a2StdPosRoots.image Neg.neg := by rfl

theorem mem_a2StdRoots {v : Fin 3 → ℂ} :
    v ∈ a2StdRoots ↔ ∃ i j : Fin 3, i ≠ j ∧ v = stdBasis3 i - stdBasis3 j := by
  classical
  rw [a2StdRoots_def, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (h | ⟨α, hα, rfl⟩)
    · obtain ⟨i, j, hij, rfl⟩ := mem_a2StdPosRoots_iff_lt.mp h
      exact ⟨i, j, ne_of_lt hij, rfl⟩
    · obtain ⟨i, j, hij, rfl⟩ := mem_a2StdPosRoots_iff_lt.mp hα
      exact ⟨j, i, ne_of_gt hij, by simp⟩
  · rintro ⟨i, j, hij, rfl⟩
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact Or.inl (mem_a2StdPosRoots_iff_lt.mpr ⟨i, j, hlt, rfl⟩)
    · exact absurd heq hij
    · exact Or.inr ⟨stdBasis3 j - stdBasis3 i, mem_a2StdPosRoots_iff_lt.mpr ⟨j, i, hgt, rfl⟩,
        by simp⟩

theorem bilinPair_self_of_mem_a2StdRoots {v : Fin 3 → ℂ} (hv : v ∈ a2StdRoots) :
    bilinPair v v = 2 := by
  obtain ⟨i, j, hij, rfl⟩ := mem_a2StdRoots.mp hv
  exact bilinPair_stdBasis3_sub_self hij

private lemma disjoint_a2StdPosRoots_neg :
    Disjoint a2StdPosRoots (by classical exact a2StdPosRoots.image Neg.neg) := by
  classical
  have hpos : ∀ v ∈ a2StdPosRoots, v 0 = 1 ∨ (v 0 = 0 ∧ v 1 = 1) := by
    intro v hv; rw [mem_a2StdPosRoots] at hv
    rcases hv with rfl | rfl | rfl <;> simp
  rw [Finset.disjoint_left]
  intro α hα hneg
  obtain ⟨β, hβ, hβα⟩ := Finset.mem_image.mp hneg
  rcases hpos α hα with ha0 | ⟨ha0, ha1⟩ <;> rcases hpos β hβ with hb0 | ⟨hb0, hb1⟩
  · have h := congrFun hβα 0; simp [ha0, hb0] at h; norm_num at h
  · have h := congrFun hβα 0; simp [ha0, hb0] at h
  · have h := congrFun hβα 0; simp [ha0, hb0] at h
  · have h := congrFun hβα 1; simp [ha1, hb1] at h; norm_num at h

theorem neg_notMem_a2StdPosRoots {α : Fin 3 → ℂ} (hα : α ∈ a2StdPosRoots) :
    -α ∉ a2StdPosRoots := fun hm ↦
  Finset.disjoint_left.mp disjoint_a2StdPosRoots_neg hm
    (by classical exact Finset.mem_image.mpr ⟨α, hα, rfl⟩)

/-- Standard $A_2$ root configuration $(A_2, A_{2,+}, 1)$ in `Fin 3 → ℂ`. -/
noncomputable def a2StdConfig : RootConfig 3 where
  roots := a2StdRoots
  posRoots := a2StdPosRoots
  mult := by classical exact fun v ↦ if v ∈ a2StdRoots then 1 else 0
  nonisotropic α hα := by rw [bilinPair_self_of_mem_a2StdRoots hα]; norm_num
  roots_eq_union := by
    classical ext v; simp only [a2StdRoots_def, Finset.mem_union, Finset.mem_image]
  disjoint_pos_neg := by
    classical simpa only [] using disjoint_a2StdPosRoots_neg
  collinear_pos α hα β hβ hne := by
    rintro ⟨c, rfl⟩
    have ha2 := bilinPair_self_of_mem_a2StdRoots
      (by rw [a2StdRoots_def]; exact Finset.mem_union_left _ hα)
    have hb2 := bilinPair_self_of_mem_a2StdRoots
      (by rw [a2StdRoots_def]; exact Finset.mem_union_left _ hβ)
    rw [bilinPair_smul_left, bilinPair_smul_right, ha2] at hb2
    rcases sq_eq_one_iff.mp (by linear_combination hb2 / 2 : c ^ 2 = 1) with rfl | rfl
    · exact (hne (by simp)).elim
    · exact (neg_notMem_a2StdPosRoots hα (by simpa using hβ)).elim
  mult_eq_zero_of_notMem _ hv := by classical exact ite_eq_right_iff.mpr fun h ↦ absurd h hv
  one_le_mult_reduced α hα _ := by
    classical exact le_of_eq (ite_eq_left_iff.mpr fun h ↦ absurd hα h).symm

@[simp] theorem a2StdConfig_roots : a2StdConfig.roots = a2StdRoots := by rfl

@[simp] theorem a2StdConfig_posRoots : a2StdConfig.posRoots = a2StdPosRoots := by rfl

theorem a2StdConfig_mult_of_mem {γ : Fin 3 → ℂ} (hγ : γ ∈ a2StdRoots) :
    a2StdConfig.mult γ = 1 := by
  classical exact ite_eq_left_iff.mpr fun h ↦ absurd hγ h

theorem a2StdConfig_mult_of_notMem {γ : Fin 3 → ℂ} (hγ : γ ∉ a2StdRoots) :
    a2StdConfig.mult γ = 0 := by
  classical exact ite_eq_right_iff.mpr fun h ↦ absurd h hγ

/-- The reduced positive roots of `a2StdConfig` coincide with `a2StdPosRoots`. -/
theorem a2StdConfig_reducedPosRoots : a2StdConfig.reducedPosRoots = a2StdPosRoots := by
  ext α; rw [RootConfig.mem_reducedPosRoots, a2StdConfig_posRoots, a2StdConfig_roots]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hm ↦ ?_⟩⟩
  have h1 := bilinPair_self_of_mem_a2StdRoots
    (by rw [a2StdRoots_def]; exact Finset.mem_union_left _ h)
  have h2 := bilinPair_self_of_mem_a2StdRoots hm
  rw [bilinPair_smul_left, bilinPair_smul_right, h1] at h2
  norm_num at h2

/-- Each root $\alpha \in A_{2,+}$ has quasi-invariance shift set `{1}`. -/
theorem a2StdConfig_axiomShifts {α : Fin 3 → ℂ} (hα : α ∈ a2StdPosRoots) :
    a2StdConfig.axiomShifts α = {1} := by
  have hm1 := a2StdConfig_mult_of_mem (by rw [a2StdRoots_def]; exact Finset.mem_union_left _ hα)
  have hm2 : a2StdConfig.mult ((2 : ℂ) • α) = 0 := by
    refine a2StdConfig_mult_of_notMem fun hm ↦ ?_
    have h1 := bilinPair_self_of_mem_a2StdRoots
      (by rw [a2StdRoots_def]; exact Finset.mem_union_left _ hα)
    have h2 := bilinPair_self_of_mem_a2StdRoots hm
    rw [bilinPair_smul_left, bilinPair_smul_right, h1] at h2
    norm_num at h2
  ext s; rw [RootConfig.mem_axiomShifts, hm1, hm2, Finset.mem_singleton]
  exact ⟨by rintro (⟨_, _⟩ | ⟨t, _, _, _⟩) <;> omega, fun h ↦ Or.inl ⟨by omega, by omega⟩⟩

/-- Every element of `weylGroup a2StdConfig` is a coordinate permutation `perm3Equiv σ`, and
conversely. -/
theorem mem_weylGroup_a2StdConfig_iff {w : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)} :
    w ∈ weylGroup a2StdConfig ↔ ∃ σ : Equiv.Perm (Fin 3), w = perm3Equiv σ := by
  constructor
  · intro hw
    let permSub : Subgroup ((Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) :=
      { carrier := {u | ∃ σ : Equiv.Perm (Fin 3), u = perm3Equiv σ}
        mul_mem' := by rintro _ _ ⟨σ, rfl⟩ ⟨τ, rfl⟩; exact ⟨σ * τ, (perm3Equiv_mul σ τ).symm⟩
        one_mem' := ⟨1, perm3Equiv_one.symm⟩
        inv_mem' := by rintro _ ⟨σ, rfl⟩; exact ⟨σ⁻¹, perm3Equiv_symm σ⟩ }
    have hle : weylGroup a2StdConfig ≤ permSub := by
      rw [weylGroup_def, Subgroup.closure_le]
      rintro _ ⟨α, hα, hα_ni, rfl⟩
      rw [a2StdConfig_roots, mem_a2StdRoots] at hα
      obtain ⟨i, j, hij, rfl⟩ := hα
      exact ⟨Equiv.swap i j, orthoReflectEquiv_stdBasis3_sub hij⟩
    exact hle hw
  · rintro ⟨σ, rfl⟩
    have hmem_swap : ∀ i j : Fin 3, perm3Equiv (Equiv.swap i j) ∈ weylGroup a2StdConfig := by
      intro i j; by_cases hij : i = j
      · subst hij
        have h1 : perm3Equiv (Equiv.swap i i) = 1 := by ext z k; simp
        rw [h1]; exact one_mem _
      · rw [← orthoReflectEquiv_stdBasis3_sub hij]
        exact orthoReflectEquiv_mem_weylGroup (mem_a2StdRoots.mpr ⟨i, j, hij, rfl⟩)
    let π : Equiv.Perm (Fin 3) := Equiv.swap (σ 0) 0 * σ
    have hσ_eq : σ = Equiv.swap (σ 0) 0 * π := by
      rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
    have hπ0 : π 0 = 0 := by simp [π]
    have hπ_mem : π = 1 ∨ π = Equiv.swap 1 2 := by
      have h10 := Fin.val_ne_of_ne (hπ0 ▸ π.injective.ne (by decide : (1 : Fin 3) ≠ 0))
      have h20 := Fin.val_ne_of_ne (hπ0 ▸ π.injective.ne (by decide : (2 : Fin 3) ≠ 0))
      have h12 := Fin.val_ne_of_ne (π.injective.ne (by decide : (1 : Fin 3) ≠ 2))
      rcases (by omega : (π 1).1 = 1 ∧ (π 2).1 = 2 ∨ (π 1).1 = 2 ∧ (π 2).1 = 1) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; ext k; fin_cases k <;> simp [hπ0, h1, h2]
      · right; ext k; fin_cases k <;> simp [hπ0, h1, h2, Equiv.swap_apply_def]
    rw [hσ_eq, perm3Equiv_mul]
    refine mul_mem (hmem_swap _ _) ?_
    rcases hπ_mem with hπ1 | hπ1
    · rw [hπ1, perm3Equiv_one]; exact one_mem _
    · rw [hπ1]; exact hmem_swap 1 2

theorem perm3Equiv_mem_weylGroup_a2StdConfig (σ : Equiv.Perm (Fin 3)) :
    perm3Equiv σ ∈ weylGroup a2StdConfig :=
  mem_weylGroup_a2StdConfig_iff.mpr ⟨σ, rfl⟩

/-- `a2StdConfig` is invariant under its Weyl group $S_3$. -/
theorem isWeylInvariantConfig_a2StdConfig : IsWeylInvariantConfig a2StdConfig := by
  have hmem : ∀ (σ : Equiv.Perm (Fin 3)) {α : Fin 3 → ℂ},
      α ∈ a2StdRoots → perm3Equiv σ α ∈ a2StdRoots := by
    intro σ α hα
    obtain ⟨i, j, hij, rfl⟩ := mem_a2StdRoots.mp hα
    rw [map_sub, perm3Equiv_stdBasis3, perm3Equiv_stdBasis3]
    exact mem_a2StdRoots.mpr ⟨σ i, σ j, σ.injective.ne hij, rfl⟩
  refine ⟨fun w hw α hα ↦ ?_, fun w hw α hα ↦ ?_⟩
  · obtain ⟨σ, rfl⟩ := mem_weylGroup_a2StdConfig_iff.mp hw
    exact hmem σ hα
  · obtain ⟨σ, rfl⟩ := mem_weylGroup_a2StdConfig_iff.mp hw
    rw [a2StdConfig_roots] at hα
    rw [a2StdConfig_mult_of_mem (hmem σ hα), a2StdConfig_mult_of_mem hα]

/-- `a2StdConfig.axiomShifts` satisfies `IsWeylInvariantAxiomatics`. -/
theorem isWeylInvariantAxiomatics_a2StdConfig :
    IsWeylInvariantAxiomatics a2StdConfig a2StdConfig.axiomShifts :=
  isWeylInvariantAxiomatics_axiomShifts isWeylInvariantConfig_a2StdConfig

theorem a2StdConfig_axiomShifts_absRoot {w : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)}
    (hw : w ∈ weylGroup a2StdConfig) {β : Fin 3 → ℂ} (hβ : β ∈ a2StdConfig.reducedPosRoots) :
    a2StdConfig.axiomShifts (absRoot a2StdConfig (w β)) = a2StdConfig.axiomShifts β :=
  isWeylInvariantAxiomatics_a2StdConfig.2 w hw β hβ

theorem exists_weylGroup_a2StdConfig_pos {i j : Fin 3} (hij : i ≠ j) :
    ∃ w ∈ weylGroup a2StdConfig, w (stdBasis3 0 - stdBasis3 1) = stdBasis3 i - stdBasis3 j := by
  have exσ : ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 1 = j := by
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    · exact ⟨1, rfl, rfl⟩
    · exact ⟨Equiv.swap 1 2, rfl, rfl⟩
    · exact ⟨Equiv.swap 0 1, rfl, rfl⟩
    · exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by decide, by decide⟩
    · exact ⟨Equiv.swap 0 1 * Equiv.swap 0 2, by decide, by decide⟩
    · exact ⟨Equiv.swap 0 2, rfl, rfl⟩
  obtain ⟨σ, h0, h1⟩ := exσ
  refine ⟨perm3Equiv σ, perm3Equiv_mem_weylGroup_a2StdConfig σ, ?_⟩
  rw [map_sub, perm3Equiv_stdBasis3, perm3Equiv_stdBasis3, h0, h1]

end StandardA2RootSystem

/-! ### 2. Quasi-Invariant Ring and Shift Sets $S_1, S_2, S$ -/

section QuasiInvariantAndShiftSets

/-- Quasi-invariant analytic ring of the standard $A_2$ system in $\mathbb{C}^3$: entire
functions $p$ satisfying $p(z + e_i - e_j) = p(z - e_i + e_j)$ whenever $z_i = z_j$. -/
def a2StdQuasiInvariantSubring : Subring ((Fin 3 → ℂ) → ℂ) where
  carrier := {p | AnalyticOnNhd ℂ p Set.univ ∧ ∀ i j : Fin 3, ∀ z : Fin 3 → ℂ,
    z i = z j → p (z + stdBasis3 i - stdBasis3 j) = p (z - stdBasis3 i + stdBasis3 j)}
  mul_mem' hp hq := ⟨hp.1.mul hq.1, fun i j z hz ↦ by simp [hp.2 i j z hz, hq.2 i j z hz]⟩
  one_mem' := ⟨fun _ _ ↦ analyticAt_const, fun _ _ _ _ ↦ rfl⟩
  add_mem' hp hq := ⟨hp.1.add hq.1, fun i j z hz ↦ by simp [hp.2 i j z hz, hq.2 i j z hz]⟩
  zero_mem' := ⟨fun _ _ ↦ analyticAt_const, fun _ _ _ _ ↦ rfl⟩
  neg_mem' hp := ⟨hp.1.neg, fun i j z hz ↦ by simp [hp.2 i j z hz]⟩

@[simp] theorem mem_a2StdQuasiInvariantSubring {p : (Fin 3 → ℂ) → ℂ} :
    p ∈ a2StdQuasiInvariantSubring ↔ AnalyticOnNhd ℂ p Set.univ ∧
      ∀ i j : Fin 3, ∀ z : Fin 3 → ℂ,
        z i = z j → p (z + stdBasis3 i - stdBasis3 j) = p (z - stdBasis3 i + stdBasis3 j) := by
  rfl

/-- `a2StdQuasiInvariantSubring` coincides with `quasiInvariantAnalyticSubring` of
`a2StdConfig`. -/
theorem a2StdQuasiInvariantSubring_eq :
    a2StdQuasiInvariantSubring =
      quasiInvariantAnalyticSubring a2StdConfig.reducedPosRoots a2StdConfig.axiomShifts := by
  ext p; rw [mem_a2StdQuasiInvariantSubring, mem_quasiInvariantAnalyticSubring,
    isQuasiInvariant_iff, a2StdConfig_reducedPosRoots]
  refine and_congr_right fun _ ↦ ⟨fun h α hα s hs z hz ↦ ?_, fun h i j z hz ↦ ?_⟩
  · obtain ⟨i, j, _, rfl⟩ := mem_a2StdPosRoots_iff_lt.mp hα
    rw [a2StdConfig_axiomShifts hα, Finset.mem_singleton] at hs; subst hs
    have h1 := h i j z (sub_eq_zero.mp (by simpa [bilinPair_sub_left] using hz))
    rwa [Nat.cast_one, one_smul,
      show z + (stdBasis3 i - stdBasis3 j) = z + stdBasis3 i - stdBasis3 j by abel,
      show z - (stdBasis3 i - stdBasis3 j) = z - stdBasis3 i + stdBasis3 j by abel]
  · rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hα : stdBasis3 i - stdBasis3 j ∈ a2StdPosRoots :=
        mem_a2StdPosRoots_iff_lt.mpr ⟨i, j, hlt, rfl⟩
      have h1 := h (stdBasis3 i - stdBasis3 j) hα 1
        (by rw [a2StdConfig_axiomShifts hα]; exact Finset.mem_singleton_self 1)
        z (by simp [bilinPair_sub_left, hz])
      rwa [Nat.cast_one, one_smul,
        show z + (stdBasis3 i - stdBasis3 j) = z + stdBasis3 i - stdBasis3 j by abel,
        show z - (stdBasis3 i - stdBasis3 j) = z - stdBasis3 i + stdBasis3 j by abel] at h1
    · simp [add_sub_cancel_right]
    · have hα : stdBasis3 j - stdBasis3 i ∈ a2StdPosRoots :=
        mem_a2StdPosRoots_iff_lt.mpr ⟨j, i, hgt, rfl⟩
      have h1 := h (stdBasis3 j - stdBasis3 i) hα 1
        (by rw [a2StdConfig_axiomShifts hα]; exact Finset.mem_singleton_self 1)
        z (by simp [bilinPair_sub_left, hz])
      rw [Nat.cast_one, one_smul,
        show z + (stdBasis3 j - stdBasis3 i) = z - stdBasis3 i + stdBasis3 j by abel,
        show z - (stdBasis3 j - stdBasis3 i) = z + stdBasis3 i - stdBasis3 j by abel] at h1
      exact h1.symm

/-- First shift subset $S_1 \subset \mathbb{C}^3$ of $\widetilde{D}_0$. -/
noncomputable def a2StdS1 : Finset (Fin 3 → ℂ) := by
  classical
  exact {![3, 0, 0], ![0, 3, 0], ![0, 0, 3], ![2, 2, -1], ![2, -1, 2], ![-1, 2, 2]}

/-- Second shift subset $S_2 \subset \mathbb{C}^3$ of $\widetilde{D}_0$. -/
noncomputable def a2StdS2 : Finset (Fin 3 → ℂ) := by
  classical
  exact {![2, 1, 0], ![2, 0, 1], ![1, 2, 0], ![0, 2, 1], ![1, 0, 2], ![0, 1, 2]}

/-- Total shift support $S = S_1 \cup S_2 \subset \mathbb{C}^3$ of $\widetilde{D}_0$. -/
noncomputable def a2StdS : Finset (Fin 3 → ℂ) := by
  classical exact a2StdS1 ∪ a2StdS2

theorem a2StdS1_def : a2StdS1 = by
    classical exact {![3, 0, 0], ![0, 3, 0], ![0, 0, 3], ![2, 2, -1], ![2, -1, 2], ![-1, 2, 2]} :=
  by rfl

theorem a2StdS2_def : a2StdS2 = by
    classical exact {![2, 1, 0], ![2, 0, 1], ![1, 2, 0], ![0, 2, 1], ![1, 0, 2], ![0, 1, 2]} :=
  by rfl

theorem a2StdS_def : a2StdS = by classical exact a2StdS1 ∪ a2StdS2 := by rfl

/-- Explicit 12-element disjunction for membership `τ ∈ a2StdS`. -/
theorem mem_a2StdS_cases {τ : Fin 3 → ℂ} (hτ : τ ∈ a2StdS) :
    (τ = ![3, 0, 0] ∨ τ = ![0, 3, 0] ∨ τ = ![0, 0, 3] ∨
      τ = ![2, 2, -1] ∨ τ = ![2, -1, 2] ∨ τ = ![-1, 2, 2]) ∨
    (τ = ![2, 1, 0] ∨ τ = ![2, 0, 1] ∨ τ = ![1, 2, 0] ∨
      τ = ![0, 2, 1] ∨ τ = ![1, 0, 2] ∨ τ = ![0, 1, 2]) := by
  classical
  rw [a2StdS_def, a2StdS1_def, a2StdS2_def] at hτ
  simpa only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] using hτ

/-- Set-comprehension equality for `a2StdS1` matching the presentation in Section 7. -/
theorem a2StdS1_eq :
    a2StdS1 = by
      classical
      exact (Finset.univ.image fun i : Fin 3 ↦ (3 : ℂ) • stdBasis3 i) ∪
        ((Finset.univ.filter fun t : Fin 3 × Fin 3 × Fin 3 ↦
            t.1 < t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2).image
          fun t ↦ (2 : ℂ) • stdBasis3 t.1 + (2 : ℂ) • stdBasis3 t.2.1 - stdBasis3 t.2.2) := by
  classical
  have h1 : (3 : ℂ) • stdBasis3 0 = ![3, 0, 0] := by ext k; fin_cases k <;> simp
  have h2 : (3 : ℂ) • stdBasis3 1 = ![0, 3, 0] := by ext k; fin_cases k <;> simp
  have h3 : (3 : ℂ) • stdBasis3 2 = ![0, 0, 3] := by ext k; fin_cases k <;> simp
  have h4 : (2 : ℂ) • stdBasis3 0 + (2 : ℂ) • stdBasis3 1 - stdBasis3 2 = ![2, 2, -1] := by
    ext k; fin_cases k <;> simp
  have h5 : (2 : ℂ) • stdBasis3 0 + (2 : ℂ) • stdBasis3 2 - stdBasis3 1 = ![2, -1, 2] := by
    ext k; fin_cases k <;> simp
  have h6 : (2 : ℂ) • stdBasis3 1 + (2 : ℂ) • stdBasis3 2 - stdBasis3 0 = ![-1, 2, 2] := by
    ext k; fin_cases k <;> simp
  ext v
  simp only [a2StdS1_def, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl ⟨0, h1⟩
    · exact Or.inl ⟨1, h2⟩
    · exact Or.inl ⟨2, h3⟩
    · exact Or.inr ⟨(0, 1, 2), by decide, h4⟩
    · exact Or.inr ⟨(0, 2, 1), by decide, h5⟩
    · exact Or.inr ⟨(1, 2, 0), by decide, h6⟩
  · rintro (⟨i, rfl⟩ | ⟨⟨i, j, k⟩, hflt, rfl⟩)
    · fin_cases i
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

/-- Set-comprehension equality for `a2StdS2` matching the presentation in Section 7. -/
theorem a2StdS2_eq :
    a2StdS2 = by
      classical
      exact (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ p.1 ≠ p.2).image
        fun p ↦ (2 : ℂ) • stdBasis3 p.1 + stdBasis3 p.2 := by
  classical
  have h01 : (2 : ℂ) • stdBasis3 0 + stdBasis3 1 = ![2, 1, 0] := by ext k; fin_cases k <;> simp
  have h02 : (2 : ℂ) • stdBasis3 0 + stdBasis3 2 = ![2, 0, 1] := by ext k; fin_cases k <;> simp
  have h10 : (2 : ℂ) • stdBasis3 1 + stdBasis3 0 = ![1, 2, 0] := by ext k; fin_cases k <;> simp
  have h12 : (2 : ℂ) • stdBasis3 1 + stdBasis3 2 = ![0, 2, 1] := by ext k; fin_cases k <;> simp
  have h20 : (2 : ℂ) • stdBasis3 2 + stdBasis3 0 = ![1, 0, 2] := by ext k; fin_cases k <;> simp
  have h21 : (2 : ℂ) • stdBasis3 2 + stdBasis3 1 = ![0, 1, 2] := by ext k; fin_cases k <;> simp
  ext v
  simp only [a2StdS2_def, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨(0, 1), by decide, h01⟩
    · exact ⟨(0, 2), by decide, h02⟩
    · exact ⟨(1, 0), by decide, h10⟩
    · exact ⟨(1, 2), by decide, h12⟩
    · exact ⟨(2, 0), by decide, h20⟩
    · exact ⟨(2, 1), by decide, h21⟩
  · rintro ⟨⟨i, j⟩, hij, rfl⟩
    fin_cases i <;> fin_cases j <;> simp_all

/-- The shift subsets `a2StdS1` and `a2StdS2` are disjoint. -/
theorem disjoint_a2StdS1_a2StdS2 : Disjoint a2StdS1 a2StdS2 := by
  classical
  have h1 : ∀ τ ∈ a2StdS1, (τ 0 - τ 1) * ((τ 0 - τ 1) ^ 2 - 9) = 0 := by
    intro τ hτ; rw [a2StdS1_def] at hτ
    rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hτ :
      τ = ![3, 0, 0] ∨ τ = ![0, 3, 0] ∨ τ = ![0, 0, 3] ∨
      τ = ![2, 2, -1] ∨ τ = ![2, -1, 2] ∨ τ = ![-1, 2, 2]) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> norm_num
  have h2 : ∀ τ ∈ a2StdS2, (τ 0 - τ 1) * ((τ 0 - τ 1) ^ 2 - 9) ≠ 0 := by
    intro τ hτ; rw [a2StdS2_def] at hτ
    rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hτ :
      τ = ![2, 1, 0] ∨ τ = ![2, 0, 1] ∨ τ = ![1, 2, 0] ∨
      τ = ![0, 2, 1] ∨ τ = ![1, 0, 2] ∨ τ = ![0, 1, 2]) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> norm_num
  rw [Finset.disjoint_left]
  intro τ hτ1 hτ2
  exact h2 τ hτ2 (h1 τ hτ1)

private def vec3T (p : ℤ × ℤ × ℤ) : Fin 3 → ℂ := ![(p.1 : ℂ), (p.2.1 : ℂ), (p.2.2 : ℂ)]

private lemma vec3T_inj : Function.Injective vec3T := by
  rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
  have h0 : a₁ = a₂ := by simpa [vec3T] using congrFun h 0
  have h1 : b₁ = b₂ := by simpa [vec3T] using congrFun h 1
  have h2 : c₁ = c₂ := by simpa [vec3T] using congrFun h 2
  exact Prod.ext h0 (Prod.ext h1 h2)

private def s1T : Finset (ℤ × ℤ × ℤ) :=
  {(3, 0, 0), (0, 3, 0), (0, 0, 3), (2, 2, -1), (2, -1, 2), (-1, 2, 2)}

private def s2T : Finset (ℤ × ℤ × ℤ) :=
  {(2, 1, 0), (2, 0, 1), (1, 2, 0), (0, 2, 1), (1, 0, 2), (0, 1, 2)}

private lemma a2StdS1_eq_image_T : a2StdS1 = by classical exact s1T.image vec3T := by
  classical
  ext τ; rw [a2StdS1_def, s1T]
  simp only [Finset.image_insert, Finset.image_singleton, vec3T, Int.cast_ofNat, Int.cast_zero,
    Int.cast_neg, Int.cast_one]

private lemma a2StdS2_eq_image_T : a2StdS2 = by classical exact s2T.image vec3T := by
  classical
  ext τ; rw [a2StdS2_def, s2T]
  simp only [Finset.image_insert, Finset.image_singleton, vec3T, Int.cast_ofNat, Int.cast_zero,
    Int.cast_one]

theorem card_a2StdS1 : a2StdS1.card = 6 := by
  classical
  rw [a2StdS1_eq_image_T, Finset.card_image_of_injective _ vec3T_inj]
  decide

theorem card_a2StdS2 : a2StdS2.card = 6 := by
  classical
  rw [a2StdS2_eq_image_T, Finset.card_image_of_injective _ vec3T_inj]
  decide

private lemma s1T_filter_dec : ∀ p ∈ s1T ∪ s2T,
    (p ∈ s1T ↔ ∀ i j : Fin 3,
      (([p.1, p.2.1, p.2.2].getD i.1 0 - [p.1, p.2.1, p.2.2].getD j.1 0).natAbs ∈
        ({0, 3} : Finset ℕ))) := by
  decide

private lemma s2T_filter_dec : ∀ p ∈ s1T ∪ s2T,
    (p ∈ s2T ↔ ∀ i j : Fin 3,
      (([p.1, p.2.1, p.2.2].getD i.1 0 - [p.1, p.2.1, p.2.2].getD j.1 0).natAbs ∈
        ({0, 1, 2} : Finset ℕ))) := by
  decide

private lemma vec3T_sub_eq (p : ℤ × ℤ × ℤ) (i j : Fin 3) :
    bilinPair (vec3T p) (stdBasis3 i - stdBasis3 j) =
      (([p.1, p.2.1, p.2.2].getD i.1 0 - [p.1, p.2.1, p.2.2].getD j.1 0 : ℤ) : ℂ) := by
  rw [bilinPair_sub_right, bilinPair_stdBasis3_right, bilinPair_stdBasis3_right]
  fin_cases i <;> fin_cases j <;> simp [vec3T]

/-- Integer characterization of `a2StdS1` within `a2StdS` via $|\langle \tau, e_i - e_j \rangle|
\in \{0, 3\}$. -/
theorem a2StdS1_eq_filter_int :
    a2StdS1 = by
      classical
      exact a2StdS.filter fun τ ↦ ∀ i j : Fin 3,
        ∃ k : ℤ, k.natAbs ∈ ({0, 3} : Finset ℕ) ∧
          bilinPair τ (stdBasis3 i - stdBasis3 j) = (k : ℂ) := by
  classical
  ext τ
  rw [Finset.mem_filter, a2StdS_def, a2StdS1_eq_image_T, a2StdS2_eq_image_T,
    ← Finset.image_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨p, hp1, rfl⟩
    have hps : p ∈ s1T ∪ s2T := Finset.mem_union_left _ hp1
    refine ⟨⟨p, hps, rfl⟩, fun i j ↦ ⟨_, (s1T_filter_dec p hps).mp hp1 i j, vec3T_sub_eq p i j⟩⟩
  · rintro ⟨⟨p, hps, rfl⟩, hall⟩
    refine ⟨p, (s1T_filter_dec p hps).mpr fun i j ↦ ?_, rfl⟩
    obtain ⟨k, hk, heq⟩ := hall i j
    rw [vec3T_sub_eq] at heq
    rwa [Int.cast_injective heq]

/-- Filter characterization $S_1 = \{\tau \in S : |\langle \tau, e_i - e_j \rangle| \in
\{0, 3\}\}$. -/
theorem a2StdS1_eq_filter :
    a2StdS1 = by
      classical
      exact a2StdS.filter fun τ ↦ ∀ i j : Fin 3,
        ‖bilinPair τ (stdBasis3 i - stdBasis3 j)‖ ∈ ({0, 3} : Set ℝ) := by
  classical
  have hnorm : ∀ k : ℤ, ‖(k : ℂ)‖ ∈ ({0, 3} : Set ℝ) ↔ k.natAbs ∈ ({0, 3} : Finset ℕ) := by
    intro k
    have h : ‖(k : ℂ)‖ = (k.natAbs : ℝ) := by
      rw [Complex.norm_intCast, ← Int.cast_abs, Nat.cast_natAbs]
    rw [h]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert,
      Finset.mem_singleton]
    norm_cast
  rw [a2StdS1_eq_filter_int]
  ext τ
  simp only [Finset.mem_filter]
  refine and_congr_right fun hτ ↦ ?_
  rw [a2StdS_def, a2StdS1_eq_image_T, a2StdS2_eq_image_T,
    ← Finset.image_union, Finset.mem_image] at hτ
  obtain ⟨p, _, rfl⟩ := hτ
  refine forall₂_congr fun i j ↦ ?_
  rw [vec3T_sub_eq, hnorm]
  exact ⟨fun ⟨k, hk, heq⟩ ↦ Int.cast_injective heq ▸ hk, fun h ↦ ⟨_, h, rfl⟩⟩

/-- Integer characterization of `a2StdS2` within `a2StdS` via $|\langle \tau, e_i - e_j \rangle|
\in \{0, 1, 2\}$. -/
theorem a2StdS2_eq_filter_int :
    a2StdS2 = by
      classical
      exact a2StdS.filter fun τ ↦ ∀ i j : Fin 3,
        ∃ k : ℤ, k.natAbs ∈ ({0, 1, 2} : Finset ℕ) ∧
          bilinPair τ (stdBasis3 i - stdBasis3 j) = (k : ℂ) := by
  classical
  ext τ
  rw [Finset.mem_filter, a2StdS_def, a2StdS1_eq_image_T, a2StdS2_eq_image_T,
    ← Finset.image_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨p, hp2, rfl⟩
    have hps : p ∈ s1T ∪ s2T := Finset.mem_union_right _ hp2
    refine ⟨⟨p, hps, rfl⟩, fun i j ↦ ⟨_, (s2T_filter_dec p hps).mp hp2 i j, vec3T_sub_eq p i j⟩⟩
  · rintro ⟨⟨p, hps, rfl⟩, hall⟩
    refine ⟨p, (s2T_filter_dec p hps).mpr fun i j ↦ ?_, rfl⟩
    obtain ⟨k, hk, heq⟩ := hall i j
    rw [vec3T_sub_eq] at heq
    rwa [Int.cast_injective heq]

/-- Filter characterization $S_2 = \{\tau \in S : |\langle \tau, e_i - e_j \rangle| \in
\{0, 1, 2\}\}$. -/
theorem a2StdS2_eq_filter :
    a2StdS2 = by
      classical
      exact a2StdS.filter fun τ ↦ ∀ i j : Fin 3,
        ‖bilinPair τ (stdBasis3 i - stdBasis3 j)‖ ∈ ({0, 1, 2} : Set ℝ) := by
  classical
  have hnorm : ∀ k : ℤ,
      ‖(k : ℂ)‖ ∈ ({0, 1, 2} : Set ℝ) ↔ k.natAbs ∈ ({0, 1, 2} : Finset ℕ) := by
    intro k
    have h : ‖(k : ℂ)‖ = (k.natAbs : ℝ) := by
      rw [Complex.norm_intCast, ← Int.cast_abs, Nat.cast_natAbs]
    rw [h]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert,
      Finset.mem_singleton]
    norm_cast
  rw [a2StdS2_eq_filter_int]
  ext τ
  simp only [Finset.mem_filter]
  refine and_congr_right fun hτ ↦ ?_
  rw [a2StdS_def, a2StdS1_eq_image_T, a2StdS2_eq_image_T,
    ← Finset.image_union, Finset.mem_image] at hτ
  obtain ⟨p, _, rfl⟩ := hτ
  refine forall₂_congr fun i j ↦ ?_
  rw [vec3T_sub_eq, hnorm]
  exact ⟨fun ⟨k, hk, heq⟩ ↦ Int.cast_injective heq ▸ hk, fun h ↦ ⟨_, h, rfl⟩⟩

private lemma perm3Equiv_mem_a2StdS1 (σ : Equiv.Perm (Fin 3)) {τ : Fin 3 → ℂ} :
    perm3Equiv σ τ ∈ a2StdS1 ↔ τ ∈ a2StdS1 := by
  have hfwd : ∀ (π : Equiv.Perm (Fin 3)) {u : Fin 3 → ℂ},
      u ∈ a2StdS1 → perm3Equiv π u ∈ a2StdS1 := by
    intro π u hu
    rw [a2StdS1_eq, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hu ⊢
    rcases hu with ⟨i, _, rfl⟩ | ⟨⟨i, j, k⟩, hflt, rfl⟩
    · exact Or.inl ⟨π i, Finset.mem_univ _, by simp⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hflt ⊢
      simp only [map_sub, map_add, map_smul, perm3Equiv_stdBasis3]
      rcases lt_trichotomy (π i) (π j) with hlt | heq | hgt
      · exact Or.inr ⟨(π i, π j, π k), ⟨hlt, π.injective.ne hflt.2.1,
          π.injective.ne hflt.2.2⟩, rfl⟩
      · exact absurd (π.injective heq) (ne_of_lt hflt.1)
      · exact Or.inr ⟨(π j, π i, π k), ⟨hgt, π.injective.ne hflt.2.2,
          π.injective.ne hflt.2.1⟩, by abel⟩
  have hcancel : perm3Equiv σ⁻¹ (perm3Equiv σ τ) = τ := by
    rw [← mul_apply_eq_comp, ← perm3Equiv_mul, inv_mul_cancel, perm3Equiv_one]
    rfl
  exact ⟨fun h ↦ hcancel ▸ hfwd σ⁻¹ h, hfwd σ⟩

private lemma perm3Equiv_mem_a2StdS2 (σ : Equiv.Perm (Fin 3)) {τ : Fin 3 → ℂ} :
    perm3Equiv σ τ ∈ a2StdS2 ↔ τ ∈ a2StdS2 := by
  have hfwd : ∀ (π : Equiv.Perm (Fin 3)) {u : Fin 3 → ℂ},
      u ∈ a2StdS2 → perm3Equiv π u ∈ a2StdS2 := by
    intro π u hu
    rw [a2StdS2_eq, Finset.mem_image] at hu ⊢
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
    exact ⟨(π i, π j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, π.injective.ne hij⟩, by
      simp [map_add, map_smul]⟩
  have hcancel : perm3Equiv σ⁻¹ (perm3Equiv σ τ) = τ := by
    rw [← mul_apply_eq_comp, ← perm3Equiv_mul, inv_mul_cancel, perm3Equiv_one]
    rfl
  exact ⟨fun h ↦ hcancel ▸ hfwd σ⁻¹ h, hfwd σ⟩

theorem coordSum_eq_three_of_mem_a2StdS {τ : Fin 3 → ℂ} (hτ : τ ∈ a2StdS) :
    τ 0 + τ 1 + τ 2 = 3 := by
  rcases mem_a2StdS_cases hτ with
    (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl) <;>
    simp <;> norm_num

theorem re_bounds_of_mem_a2StdS {τ : Fin 3 → ℂ} (hτ : τ ∈ a2StdS) (k : Fin 3) :
    -1 ≤ (τ k).re ∧ (τ k).re ≤ 3 := by
  rcases mem_a2StdS_cases hτ with
    (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl) <;>
    fin_cases k <;> simp <;> norm_num

/-- `a2StdS` is $S_3$-invariant and excludes `0`. -/
theorem isWeylInvariantShifts_a2StdS : IsWeylInvariantShifts a2StdConfig a2StdS := by
  refine ⟨fun h0 ↦ ?_, fun w hw τ hτ ↦ ?_⟩
  · have h3 := coordSum_eq_three_of_mem_a2StdS h0; simp at h3
  · obtain ⟨σ, rfl⟩ := mem_weylGroup_a2StdConfig_iff.mp hw
    classical
    rw [a2StdS_def, Finset.mem_union] at hτ ⊢
    exact hτ.elim (fun h ↦ Or.inl ((perm3Equiv_mem_a2StdS1 σ).mpr h))
      (fun h ↦ Or.inr ((perm3Equiv_mem_a2StdS2 σ).mpr h))

end QuasiInvariantAndShiftSets

/-! ### 3. Operator $\widetilde{D}_0$, Symmetry, and Degree Zero -/

section TildeD0OperatorDefs

/-- Rational shift coefficient $a_\tau(z) \in \mathrm{RatFuncn}\, 3$ of $\widetilde{D}_0$
for $\tau \in S = S_1 \cup S_2$ (and `0` outside $S$). -/
noncomputable def a2StdCoeff (τ : Fin 3 → ℂ) : RatFuncn 3 := by
  classical
  let pairs := Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ p.1 ≠ p.2
  exact if τ ∈ a2StdS2 then
    algebraMap ℂ (RatFuncn 3) 3 *
      (∏ p ∈ pairs.filter (fun p ↦ bilinPair τ (stdBasis3 p.1 - stdBasis3 p.2) = 1),
        ratLinFactor (stdBasis3 p.1 - stdBasis3 p.2) 1 1) *
      (∏ p ∈ pairs.filter (fun p ↦ bilinPair τ (stdBasis3 p.1 - stdBasis3 p.2) = 2),
        ratLinFactor (stdBasis3 p.1 - stdBasis3 p.2) 2 0)
  else if τ ∈ a2StdS1 then
    ∏ p ∈ pairs.filter (fun p ↦ bilinPair τ (stdBasis3 p.1 - stdBasis3 p.2) = 3),
      ratLinFactor (stdBasis3 p.1 - stdBasis3 p.2) 3 (-1)
  else 0

/-- Difference operator $D = \sum_{\tau \in S} a_\tau(z) (T_\tau - 1)$ for the standard $A_2$
system. -/
noncomputable def a2StdOp : RationalShiftOp 3 := diffOp a2StdS a2StdCoeff

theorem a2StdOp_def : a2StdOp = diffOp a2StdS a2StdCoeff := by rfl

/-- Standard $A_2$ limit operator $\widetilde{D}_0 = \sum_{\tau \in S} a_\tau(z) T_\tau$. -/
noncomputable def a2StdTildeD0 : RationalShiftOp 3 := by
  classical exact ∑ τ ∈ a2StdS, singleShift τ (a2StdCoeff τ)

theorem a2StdTildeD0_def :
    a2StdTildeD0 = by classical exact ∑ τ ∈ a2StdS, singleShift τ (a2StdCoeff τ) := by rfl

theorem a2StdCoeff_of_mem_a2StdS2 {τ : Fin 3 → ℂ} (hτ : τ ∈ a2StdS2) :
    a2StdCoeff τ = by
      classical
      let pairs := Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ p.1 ≠ p.2
      exact algebraMap ℂ (RatFuncn 3) 3 *
        (∏ p ∈ pairs.filter (fun p ↦ bilinPair τ (stdBasis3 p.1 - stdBasis3 p.2) = 1),
          ratLinFactor (stdBasis3 p.1 - stdBasis3 p.2) 1 1) *
        (∏ p ∈ pairs.filter (fun p ↦ bilinPair τ (stdBasis3 p.1 - stdBasis3 p.2) = 2),
          ratLinFactor (stdBasis3 p.1 - stdBasis3 p.2) 2 0) := by
  classical unfold a2StdCoeff; simp only [hτ, ↓reduceIte]

theorem a2StdCoeff_of_mem_a2StdS1 {τ : Fin 3 → ℂ} (hτ : τ ∈ a2StdS1) :
    a2StdCoeff τ = by
      classical
      let pairs := Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ p.1 ≠ p.2
      exact ∏ p ∈ pairs.filter (fun p ↦ bilinPair τ (stdBasis3 p.1 - stdBasis3 p.2) = 3),
        ratLinFactor (stdBasis3 p.1 - stdBasis3 p.2) 3 (-1) := by
  have hnot2 : τ ∉ a2StdS2 := Finset.disjoint_left.mp disjoint_a2StdS1_a2StdS2 hτ
  classical unfold a2StdCoeff; simp only [hnot2, hτ, ↓reduceIte]

theorem a2StdCoeff_of_notMem {τ : Fin 3 → ℂ} (hτ : τ ∉ a2StdS) : a2StdCoeff τ = 0 := by
  classical
  rw [a2StdS_def, Finset.mem_union, not_or] at hτ
  unfold a2StdCoeff; simp only [hτ.2, hτ.1, ↓reduceIte]

/-- $S_3$-equivariance of `a2StdCoeff` under coordinate permutations `perm3Equiv σ`. -/
theorem ratMapLinearEquiv_perm3Equiv_a2StdCoeff (σ : Equiv.Perm (Fin 3)) (τ : Fin 3 → ℂ) :
    ratMapLinearEquiv (perm3Equiv σ) (a2StdCoeff τ) = a2StdCoeff (perm3Equiv σ τ) := by
  classical
  have hbil := bilinPair_perm3Equiv σ
  have hS1 := perm3Equiv_mem_a2StdS1 σ (τ := τ)
  have hS2 := perm3Equiv_mem_a2StdS2 σ (τ := τ)
  let pairs := Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ p.1 ≠ p.2
  have hpair : ∀ (p : Fin 3 × Fin 3),
      bilinPair (perm3Equiv σ τ) (stdBasis3 (σ p.1) - stdBasis3 (σ p.2)) =
        bilinPair τ (stdBasis3 p.1 - stdBasis3 p.2) := fun p ↦ by
    rw [← perm3Equiv_stdBasis3, ← perm3Equiv_stdBasis3, ← map_sub, hbil]
  have hprod : ∀ (c num pole : ℂ),
      ratMapLinearEquiv (perm3Equiv σ)
        (∏ p ∈ pairs.filter (fun p ↦ bilinPair τ (stdBasis3 p.1 - stdBasis3 p.2) = c),
          ratLinFactor (stdBasis3 p.1 - stdBasis3 p.2) num pole) =
      ∏ p ∈ pairs.filter
          (fun p ↦ bilinPair (perm3Equiv σ τ) (stdBasis3 p.1 - stdBasis3 p.2) = c),
        ratLinFactor (stdBasis3 p.1 - stdBasis3 p.2) num pole := fun c num pole ↦ by
    rw [map_prod]
    refine Finset.prod_nbij' (fun p ↦ (σ p.1, σ p.2)) (fun p ↦ (σ⁻¹ p.1, σ⁻¹ p.2))
      (fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, pairs] at hp ⊢
        exact ⟨σ.injective.ne hp.1, by rw [hpair]; exact hp.2⟩)
      (fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, pairs] at hp ⊢
        refine ⟨σ⁻¹.injective.ne hp.1, ?_⟩
        have h := hpair (σ⁻¹ p.1, σ⁻¹ p.2)
        rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
        exact h.symm.trans hp.2)
      (fun p _ ↦ by simp) (fun p _ ↦ by simp)
      (fun p _ ↦ by
        rw [ratMapLinearEquiv_ratLinFactor hbil, map_sub, perm3Equiv_stdBasis3,
          perm3Equiv_stdBasis3])
  by_cases c2 : τ ∈ a2StdS2
  · rw [a2StdCoeff_of_mem_a2StdS2 c2, a2StdCoeff_of_mem_a2StdS2 (hS2.mpr c2),
      map_mul, map_mul, AlgEquiv.commutes, hprod 1 1 1, hprod 2 2 0]
  · by_cases c1 : τ ∈ a2StdS1
    · rw [a2StdCoeff_of_mem_a2StdS1 c1, a2StdCoeff_of_mem_a2StdS1 (hS1.mpr c1), hprod 3 3 (-1)]
    · have hnot : τ ∉ a2StdS := by rw [a2StdS_def, Finset.mem_union, not_or]; exact ⟨c1, c2⟩
      have hnot' : perm3Equiv σ τ ∉ a2StdS := by
        rw [a2StdS_def, Finset.mem_union, not_or]; exact ⟨mt hS1.mp c1, mt hS2.mp c2⟩
      rw [a2StdCoeff_of_notMem hnot, map_zero, a2StdCoeff_of_notMem hnot']

/-- Condition $(D_3)$ (`SatisfiesSymmetryCond`) for `a2StdCoeff` under `a2StdConfig`. -/
theorem satisfiesSymmetryCond_a2StdCoeff :
    SatisfiesSymmetryCond a2StdConfig a2StdS a2StdCoeff := by
  intro w hw τ _
  obtain ⟨σ, rfl⟩ := mem_weylGroup_a2StdConfig_iff.mp hw
  exact ratMapLinearEquiv_perm3Equiv_a2StdCoeff σ τ

/-- Every coefficient `a2StdCoeff τ` (`τ ∈ a2StdS`) has total degree `0`. -/
theorem ratFuncDeg_a2StdCoeff {τ : Fin 3 → ℂ} (hτ : τ ∈ a2StdS) :
    ratFuncDeg (a2StdCoeff τ) = 0 := by
  classical
  have hdeg_f : ∀ (p : Fin 3 × Fin 3), p ∈ (Finset.univ.filter fun q : Fin 3 × Fin 3 ↦ q.1 ≠ q.2) →
      ∀ num pole : ℂ, ratFuncDeg (ratLinFactor (stdBasis3 p.1 - stdBasis3 p.2) num pole) = 0 :=
    fun p hp num pole ↦
      ratFuncDeg_ratLinFactor (stdBasis3_sub_ne_zero (Finset.mem_filter.mp hp).2) num pole
  rw [a2StdS_def, Finset.mem_union] at hτ
  rcases hτ with h1 | h2
  · rw [a2StdCoeff_of_mem_a2StdS1 h1]
    exact ratFuncDeg_prod_of_eq_zero _ _ fun p hp ↦
      hdeg_f p (Finset.mem_filter.mp hp).1 3 (-1)
  · rw [a2StdCoeff_of_mem_a2StdS2 h2, ratFuncDeg_mul, ratFuncDeg_mul,
      ratFuncDeg_algebraMap_C_of_ne_zero (by norm_num : (3 : ℂ) ≠ 0),
      ratFuncDeg_prod_of_eq_zero _ _ fun p hp ↦ hdeg_f p (Finset.mem_filter.mp hp).1 1 1,
      ratFuncDeg_prod_of_eq_zero _ _ fun p hp ↦ hdeg_f p (Finset.mem_filter.mp hp).1 2 0,
      zero_add, zero_add]

/-- Condition $(D_1)$ (`SatisfiesDegreeZeroCond`) for `a2StdCoeff`. -/
theorem satisfiesDegreeZeroCond_a2StdCoeff :
    SatisfiesDegreeZeroCond a2StdS a2StdCoeff := fun _ hτ ↦ ratFuncDeg_a2StdCoeff hτ

end TildeD0OperatorDefs

end Papers.arxiv_2204_03677
