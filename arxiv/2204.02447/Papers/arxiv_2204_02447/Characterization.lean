module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Barbieri,
   "Aperiodic subshifts of finite type on groups which are not finitely generated",
   arXiv:2204.02447 (v2; Proc. Amer. Math. Soc. 151 (2023), 3539-3543,
   https://doi.org/10.1090/proc/16379), https://arxiv.org/abs/2204.02447.
   Original paper copyright (c) 2022 Sebastián Barbieri, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2204_02447.Defs
public import Mathlib.GroupTheory.Finiteness

import Mathlib.Data.Nat.Find
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Characterization of Groups Admitting Strongly Aperiodic SFTs (`arXiv:2204.02447`, Part 2)

This module formalizes the free part $\mathrm{Free}(X)$, root set $R_G(M)$, conjugacy class
$\mathrm{Cl}(g)$, Proposition 3, Theorem 4, Corollary 5, and the
subgroup inclusion remark (line 331) of Sebastián Barbieri, *Aperiodic subshifts of finite type on
groups which are not finitely generated* (`arXiv:2204.02447v3`, *Proc. Amer. Math. Soc.* 151
(2023), 3539–3543).

## Main declarations

- `Papers.arxiv_2204_02447.freePart`:
  $\mathrm{Free}(X) = \{g \in G \mid \forall x \in X,\; g x \neq x\}$.
- `Papers.arxiv_2204_02447.isStronglyAperiodic_iff_freePart_eq`: for a nonempty SFT `X`,
  `IsStronglyAperiodic X` holds iff `freePart X = Set.univ \ {1}` (line 263).
- `Papers.arxiv_2204_02447.rootSet`:
  $R_G(M) = \{g \in G \mid \exists n > 0,\; g^n \in M\}$ (line 263).
- `Papers.arxiv_2204_02447.conjClass`: $\mathrm{Cl}(g) = \{t g t^{-1} \mid t \in G\}$ (line 264).
- `Papers.arxiv_2204_02447.mem_freePart_iff_conjClass_inter_rootSet_nonempty`: **Proposition 3**
  characterizing `g ∈ freePart X` via
  `(conjClass g ∩ rootSet ((Subtype.val : H → G) '' freePart Y)).Nonempty`.
- `Papers.arxiv_2204_02447.admitsNonemptyStronglyAperiodicSFT_iff_exists_fg_subgroup`:
  **Theorem 4** characterizing groups admitting a nonempty strongly aperiodic SFT in terms of
  finitely generated subgroups and conjugacy-class roots.
- `Papers.arxiv_2204_02447.admitsNonemptyStronglyAperiodicSFT_of_fg_subgroup`:
  **Corollary 5** (lines 327–329).
- `Papers.arxiv_2204_02447.conjClass_inter_rootSet_diff_one_nonempty`: remark (line 331) that
  `freePart Y ⊆ H \ {1}` for nonempty `Y`, so the condition of Theorem 4 implies the root condition
  of Corollary 5.

## Source correspondence

All references are to `CountableAperiodic.tex`
(`arXiv:2204.02447v3`):
- Lines 261–264 (`\mathrm{Free}(X)`, $R_G(M)$, $\mathrm{Cl}(g)$, SA equivalence):
  `freePart`, `isStronglyAperiodic_iff_freePart_eq`, `rootSet`, `conjClass`.
- Lines 270–301 (Proposition 3):
  `mem_freePart_iff_conjClass_inter_rootSet_nonempty`.
- Lines 318–325 (Theorem 4):
  `admitsNonemptyStronglyAperiodicSFT_iff_exists_fg_subgroup`.
- Lines 327–329 (Corollary 5): `admitsNonemptyStronglyAperiodicSFT_of_fg_subgroup`.
- Line 331 (remark on $\mathrm{Free}(Y) \subseteq H \setminus \{1\}$):
  `freePart_subset_compl_one`, `conjClass_inter_rootSet_diff_one_nonempty`.

## Formalization Notes

None.
-/

public section

open Set

namespace Papers.arxiv_2204_02447

/-! ### 1. Free Part, Roots, and Conjugacy Classes (Lines 261–264) -/

section Invariants

variable {G A : Type*} [Group G]

/-- The **free part** of a configuration set `X : Set (G → A)`:
`freePart X = {g : G | ∀ x ∈ X, leftShift g x ≠ x}`. -/
@[expose] def freePart (X : Set (G → A)) : Set G :=
  {g : G | ∀ x ∈ X, leftShift g x ≠ x}

/-- Definitional expansion of `Papers.arxiv_2204_02447.freePart`. -/
theorem freePart_def (X : Set (G → A)) :
    freePart X = {g : G | ∀ x ∈ X, leftShift g x ≠ x} := rfl

@[simp, grind =]
theorem mem_freePart_iff {X : Set (G → A)} {g : G} :
    g ∈ freePart X ↔ ∀ x ∈ X, leftShift g x ≠ x := Iff.rfl

/-- When `X` is nonempty, `1 ∉ freePart X` and hence `freePart X ⊆ univ \ {1}`. -/
theorem freePart_subset_compl_one {X : Set (G → A)} (hne : X.Nonempty) :
    freePart X ⊆ univ \ ({1} : Set G) := by
  intro g hg
  refine ⟨mem_univ g, ?_⟩
  rintro rfl
  rcases hne with ⟨x, hx⟩
  exact hg x hx (leftShift_one x)

/-- A nonempty configuration set `X : Set (G → A)` is strongly aperiodic if and only if
`freePart X = Set.univ \ {1}`. -/
theorem isStronglyAperiodic_iff_freePart_eq {X : Set (G → A)} (hne : X.Nonempty) :
    IsStronglyAperiodic X ↔ freePart X = univ \ ({1} : Set G) := by
  constructor
  · intro hSA
    refine Subset.antisymm (freePart_subset_compl_one hne) ?_
    rintro g ⟨_, hg1⟩ x hx hfix
    exact hg1 (hSA x hx g hfix)
  · intro heq x hx g hfix
    by_contra hg1
    have hmem : g ∈ freePart X := heq ▸ ⟨mem_univ g, hg1⟩
    exact hmem x hx hfix

/-- The set of **roots** in `G` of a subset `M : Set G`:
`rootSet M = {g : G | ∃ n : ℕ, 0 < n ∧ g ^ n ∈ M}`. -/
@[expose] def rootSet (M : Set G) : Set G :=
  {g : G | ∃ n : ℕ, 0 < n ∧ g ^ n ∈ M}

/-- Definitional expansion of `Papers.arxiv_2204_02447.rootSet`. -/
theorem rootSet_def (M : Set G) :
    rootSet M = {g : G | ∃ n : ℕ, 0 < n ∧ g ^ n ∈ M} := rfl

@[simp, grind =]
theorem mem_rootSet_iff {M : Set G} {g : G} :
    g ∈ rootSet M ↔ ∃ n : ℕ, 0 < n ∧ g ^ n ∈ M := Iff.rfl

/-- `rootSet` is monotone with respect to subset inclusion. -/
theorem rootSet_mono {M₁ M₂ : Set G} (h : M₁ ⊆ M₂) : rootSet M₁ ⊆ rootSet M₂ :=
  fun _ ⟨n, hn, hmem⟩ ↦ ⟨n, hn, h hmem⟩

/-- Every subset `M` is contained in `rootSet M` (taking `n = 1`). -/
theorem subset_rootSet (M : Set G) : M ⊆ rootSet M :=
  fun g hg ↦ ⟨1, Nat.one_pos, by simpa using hg⟩

/-- The **conjugacy class** of `g : G`:
`conjClass g = {u : G | ∃ t : G, u = t * g * t⁻¹}`. -/
@[expose] def conjClass (g : G) : Set G :=
  {u : G | ∃ t : G, u = t * g * t⁻¹}

/-- Definitional expansion of `Papers.arxiv_2204_02447.conjClass`. -/
theorem conjClass_def (g : G) :
    conjClass g = {u : G | ∃ t : G, u = t * g * t⁻¹} := rfl

@[simp, grind =]
theorem mem_conjClass_iff {g u : G} :
    u ∈ conjClass g ↔ ∃ t : G, u = t * g * t⁻¹ := Iff.rfl

/-- `g` belongs to its own conjugacy class `conjClass g`. -/
theorem self_mem_conjClass (g : G) : g ∈ conjClass g :=
  ⟨1, by group⟩

/-- Bridge to Mathlib's `IsConj`: `u ∈ conjClass g ↔ IsConj g u`. -/
theorem mem_conjClass_iff_isConj {g u : G} : u ∈ conjClass g ↔ IsConj g u := by
  rw [mem_conjClass_iff, isConj_iff]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, ht.symm⟩, fun ⟨t, ht⟩ ↦ ⟨t, ht.symm⟩⟩

end Invariants

/-! ### 2. Proposition 3: Free Part and Conjugacy-Class Roots -/

section Proposition3

variable {G A : Type*} [Group G]

/-- Induced permutation `φ` of the coset index type `I` defined by left multiplication by `g`:
for each `i : I`, `g * ℓ i` lies in a unique coset `ℓ (φ i) * H`. -/
private noncomputable def cosetPerm {H : Subgroup G} {I : Type*} {ℓ : I → G}
    (hℓ : IsExactLeftCosetTransversal H ℓ) (g : G) : Equiv.Perm I where
  toFun i := Classical.choose (hℓ.1 (g * ℓ i))
  invFun i := Classical.choose (hℓ.1 (g⁻¹ * ℓ i))
  left_inv i := by
    set j := Classical.choose (hℓ.1 (g * ℓ i))
    rcases Classical.choose_spec (hℓ.1 (g * ℓ i)) with ⟨v, hv⟩
    set k := Classical.choose (hℓ.1 (g⁻¹ * ℓ j))
    rcases Classical.choose_spec (hℓ.1 (g⁻¹ * ℓ j)) with ⟨w, hw⟩
    have heq : ℓ k * (w * v).1 = ℓ i * (1 : H).1 := by
      calc
        ℓ k * (w.1 * v.1) = (ℓ k * w.1) * v.1 := by group
        _ = (g⁻¹ * ℓ j) * v.1 := by rw [← hw]
        _ = g⁻¹ * (ℓ j * v.1) := by group
        _ = g⁻¹ * (g * ℓ i) := by rw [← hv]
        _ = ℓ i * 1 := by group
    exact hℓ.2 k i (w * v) 1 heq
  right_inv i := by
    set j := Classical.choose (hℓ.1 (g⁻¹ * ℓ i))
    rcases Classical.choose_spec (hℓ.1 (g⁻¹ * ℓ i)) with ⟨v, hv⟩
    set k := Classical.choose (hℓ.1 (g * ℓ j))
    rcases Classical.choose_spec (hℓ.1 (g * ℓ j)) with ⟨w, hw⟩
    have heq : ℓ k * (w * v).1 = ℓ i * (1 : H).1 := by
      calc
        ℓ k * (w.1 * v.1) = (ℓ k * w.1) * v.1 := by group
        _ = (g * ℓ j) * v.1 := by rw [← hw]
        _ = g * (ℓ j * v.1) := by group
        _ = g * (g⁻¹ * ℓ i) := by rw [← hv]
        _ = ℓ i * 1 := by group
    exact hℓ.2 k i (w * v) 1 heq

private theorem cosetPerm_zpow_mem {H : Subgroup G} {I : Type*} {ℓ : I → G}
    (hℓ : IsExactLeftCosetTransversal H ℓ) (g : G) (n : ℤ) (i : I) :
    (ℓ ((cosetPerm hℓ g ^ n) i))⁻¹ * g ^ n * ℓ i ∈ H := by
  have hstep : ∀ k : I, (ℓ (cosetPerm hℓ g k))⁻¹ * g * ℓ k ∈ H := by
    intro k
    change (ℓ (Classical.choose (hℓ.1 (g * ℓ k))))⁻¹ * g * ℓ k ∈ H
    rcases Classical.choose_spec (hℓ.1 (g * ℓ k)) with ⟨v, hv⟩
    set j := Classical.choose (hℓ.1 (g * ℓ k))
    have hv' : g * ℓ k = ℓ j * v.1 := hv
    have heq : (ℓ j)⁻¹ * g * ℓ k = v.1 := by
      calc
        (ℓ j)⁻¹ * g * ℓ k = (ℓ j)⁻¹ * (g * ℓ k) := by group
        _ = (ℓ j)⁻¹ * (ℓ j * v.1) := by rw [hv']
        _ = v.1 := by group
    rw [heq]
    exact v.2
  have hnat : ∀ (m : ℕ) (k : I), (ℓ ((cosetPerm hℓ g ^ m) k))⁻¹ * g ^ m * ℓ k ∈ H := by
    intro m
    induction m with
    | zero =>
      intro k
      simp [H.one_mem]
    | succ m ih =>
      intro k
      have hm := ih k
      have h1 := hstep ((cosetPerm hℓ g ^ m) k)
      have hprod :
          (ℓ ((cosetPerm hℓ g ^ (m + 1)) k))⁻¹ * g ^ (m + 1) * ℓ k =
            ((ℓ (cosetPerm hℓ g ((cosetPerm hℓ g ^ m) k)))⁻¹ * g *
              ℓ ((cosetPerm hℓ g ^ m) k)) *
              ((ℓ ((cosetPerm hℓ g ^ m) k))⁻¹ * g ^ m * ℓ k) := by
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply]
        group
      rw [hprod]
      exact H.mul_mem h1 hm
  cases n with
  | ofNat m =>
    simpa using hnat m i
  | negSucc m =>
    let k := (cosetPerm hℓ g ^ Int.negSucc m) i
    have hk : (cosetPerm hℓ g ^ (m + 1)) k = i := by
      change ((cosetPerm hℓ g ^ ((m + 1 : ℕ) : ℤ)) * (cosetPerm hℓ g ^ Int.negSucc m)) i = i
      rw [← zpow_add]
      have h0 : ((m + 1 : ℕ) : ℤ) + Int.negSucc m = 0 := by omega
      rw [h0, zpow_zero, Equiv.Perm.one_apply]
    have hm := hnat (m + 1) k
    rw [hk] at hm
    have hinv := H.inv_mem hm
    have heq : ((ℓ i)⁻¹ * g ^ (m + 1) * ℓ k)⁻¹ = (ℓ k)⁻¹ * g ^ Int.negSucc m * ℓ i := by
      rw [zpow_negSucc]
      group
    rwa [heq] at hinv

/-- Coset-shift cocycle `h_{m, j} = (ℓ ((φ ^ m) j))⁻¹ * g ^ m * ℓ j ∈ H`. -/
private noncomputable def hCocycle {H : Subgroup G} {I : Type*} {ℓ : I → G}
    (hℓ : IsExactLeftCosetTransversal H ℓ) (g : G) (m : ℤ) (j : I) : H :=
  ⟨(ℓ ((cosetPerm hℓ g ^ m) j))⁻¹ * g ^ m * ℓ j, cosetPerm_zpow_mem hℓ g m j⟩

private theorem hCocycle_add {H : Subgroup G} {I : Type*} {ℓ : I → G}
    (hℓ : IsExactLeftCosetTransversal H ℓ) (g : G) (a b : ℤ) (j : I) :
    hCocycle hℓ g (a + b) j =
      hCocycle hℓ g a ((cosetPerm hℓ g ^ b) j) * hCocycle hℓ g b j := by
  apply Subtype.ext
  change (ℓ ((cosetPerm hℓ g ^ (a + b)) j))⁻¹ * g ^ (a + b) * ℓ j =
    ((ℓ ((cosetPerm hℓ g ^ a) ((cosetPerm hℓ g ^ b) j)))⁻¹ * g ^ a *
      ℓ ((cosetPerm hℓ g ^ b) j)) *
    ((ℓ ((cosetPerm hℓ g ^ b) j))⁻¹ * g ^ b * ℓ j)
  rw [zpow_add, zpow_add, Equiv.Perm.mul_apply]
  group

private theorem hCocycle_period_pow {H : Subgroup G} {I : Type*} {ℓ : I → G}
    (hℓ : IsExactLeftCosetTransversal H ℓ) (g : G) {n : ℕ} {j : I}
    (hper : (cosetPerm hℓ g ^ n) j = j) (q : ℤ) :
    hCocycle hℓ g (q * (n : ℤ)) j = (hCocycle hℓ g (n : ℤ) j) ^ q := by
  have hzpow_fix : ∀ r : ℤ, (cosetPerm hℓ g ^ (r * (n : ℤ))) j = j := by
    intro r
    rw [mul_comm, zpow_mul]
    have h1 : cosetPerm hℓ g ^ (n : ℤ) = cosetPerm hℓ g ^ n := zpow_natCast _ _
    rw [h1]
    clear h1
    cases r with
    | ofNat k =>
      change ((cosetPerm hℓ g ^ n) ^ k) j = j
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hper]
    | negSucc k =>
      have hk : ((cosetPerm hℓ g ^ n) ^ (k + 1)) j = j := by
        induction k with
        | zero => simpa using hper
        | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hper]
      change (((cosetPerm hℓ g ^ n) ^ (k + 1))⁻¹) j = j
      exact (Equiv.Perm.inv_eq_iff_eq).mpr hk.symm
  have hnat_pow : ∀ k : ℕ, hCocycle hℓ g ((k : ℤ) * (n : ℤ)) j =
      (hCocycle hℓ g (n : ℤ) j) ^ k := by
    intro k
    induction k with
    | zero =>
      apply Subtype.ext
      simp [hCocycle]
    | succ k ih =>
      have hsplit : (((k + 1 : ℕ) : ℤ) * (n : ℤ)) = (n : ℤ) + (k : ℤ) * (n : ℤ) := by
        push_cast; ring
      rw [hsplit, hCocycle_add, hzpow_fix (k : ℤ), ih, pow_succ']
  cases q with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact hnat_pow k
  | negSucc k =>
    have hpos := hnat_pow (k + 1)
    have hsum : Int.negSucc k * (n : ℤ) + ((k + 1 : ℕ) : ℤ) * (n : ℤ) = 0 := by
      change (-(k + 1 : ℤ)) * (n : ℤ) + ((k + 1 : ℕ) : ℤ) * (n : ℤ) = 0
      push_cast; ring
    have hmul_one :
        hCocycle hℓ g (Int.negSucc k * (n : ℤ)) j *
          hCocycle hℓ g (((k + 1 : ℕ) : ℤ) * (n : ℤ)) j = 1 := by
      have h := hCocycle_add hℓ g (Int.negSucc k * (n : ℤ)) (((k + 1 : ℕ) : ℤ) * (n : ℤ)) j
      rw [hzpow_fix (((k + 1 : ℕ) : ℤ)), hsum] at h
      have h0 : hCocycle hℓ g 0 j = 1 := by apply Subtype.ext; simp [hCocycle]
      rw [h0] at h
      exact h.symm
    rw [hpos] at hmul_one
    rw [zpow_negSucc]
    exact mul_eq_one_iff_eq_inv.mp hmul_one

private theorem conj_pow_eq {u x : G} (n : ℕ) : (u⁻¹ * x * u) ^ n = u⁻¹ * x ^ n * u := by
  induction n with
  | zero => group
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    group

private theorem exists_fixed_in_Y_of_period {H : Subgroup G} {F : Finset H} {L : Set (F → A)}
    {I : Type*} {ℓ : I → G} (hℓ : IsExactLeftCosetTransversal H ℓ) {g : G}
    (hempty : conjClass g ∩ rootSet ((Subtype.val : H → G) '' freePart (sftOfRules F L)) = ∅)
    {j : I} {n : ℕ} (hn_pos : 0 < n) (hn_per : (cosetPerm hℓ g ^ n) j = j) :
    ∃ y ∈ sftOfRules F L, leftShift (hCocycle hℓ g (n : ℤ) j) y = y := by
  have hnot_free : hCocycle hℓ g (n : ℤ) j ∉ freePart (sftOfRules F L) := by
    intro hfreeY
    let u : G := (ℓ j)⁻¹ * g * ℓ j
    have hu_conj : u ∈ conjClass g := ⟨(ℓ j)⁻¹, by simp [u, mul_assoc]⟩
    have hu_pow : u ^ n = (hCocycle hℓ g (n : ℤ) j).1 := by
      dsimp only [u, hCocycle]
      rw [conj_pow_eq n, zpow_natCast, zpow_natCast, hn_per]
    have hu_root : u ∈ rootSet ((Subtype.val : H → G) '' freePart (sftOfRules F L)) :=
      ⟨n, hn_pos, hu_pow ▸ ⟨hCocycle hℓ g (n : ℤ) j, hfreeY, rfl⟩⟩
    have hmem : u ∈ conjClass g ∩ rootSet ((Subtype.val : H → G) '' freePart (sftOfRules F L)) :=
      ⟨hu_conj, hu_root⟩
    rw [hempty] at hmem
    exact hmem
  rw [mem_freePart_iff] at hnot_free
  push Not at hnot_free
  exact hnot_free

/-- Equivalence relation on `I` identifying points in the same `ℤ`-orbit of `φ : Equiv.Perm I`. -/
private def permOrbitSetoid {I : Type*} (φ : Equiv.Perm I) : Setoid I where
  r i₁ i₂ := ∃ m : ℤ, (φ ^ m) i₁ = i₂
  iseqv :=
    { refl := fun i ↦ ⟨0, rfl⟩
      symm := fun ⟨m, hm⟩ ↦ ⟨-m, by rw [← hm]; change ((φ ^ (-m)) * (φ ^ m)) _ = _; simp⟩
      trans := fun ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ ↦
        ⟨m₂ + m₁, by rw [← hm₂, ← hm₁, zpow_add]; rfl⟩ }

/-- If `(φ ^ m) j = j` and `n > 0` is a minimal positive period
(`∀ k, 0 < k → k < n → (φ ^ k) j ≠ j`), then `(n : ℤ) ∣ m`. -/
private theorem dvd_of_zpow_eq_self_of_min_period {I : Type*} {φ : Equiv.Perm I} {j : I}
    {n : ℕ} (hn_pos : 0 < n) (hn_per : (φ ^ n) j = j)
    (hn_min : ∀ k : ℕ, 0 < k → k < n → (φ ^ k) j ≠ j) {m : ℤ} (hm : (φ ^ m) j = j) :
    (n : ℤ) ∣ m := by
  have hn_pos_z : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn_pos
  let r : ℤ := m % (n : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg m (ne_of_gt hn_pos_z)
  have hr_lt : r < (n : ℤ) := Int.emod_lt_of_pos m hn_pos_z
  have hdiv : (m / (n : ℤ)) * (n : ℤ) + r = m := by
    have h := Int.emod_add_mul_ediv m (n : ℤ)
    dsimp only [r]
    linarith
  have hqn_fix : (φ ^ ((m / (n : ℤ)) * (n : ℤ))) j = j := by
    rw [mul_comm, zpow_mul]
    have h1 : φ ^ (n : ℤ) = φ ^ n := zpow_natCast _ _
    rw [h1]
    set q := m / (n : ℤ)
    cases q with
    | ofNat k =>
      change ((φ ^ n) ^ k) j = j
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hn_per]
    | negSucc k =>
      have hk : ((φ ^ n) ^ (k + 1)) j = j := by
        induction k with
        | zero => simpa using hn_per
        | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hn_per]
      change (((φ ^ n) ^ (k + 1))⁻¹) j = j
      exact (Equiv.Perm.inv_eq_iff_eq).mpr hk.symm
  have hr_fix : (φ ^ r) j = j := by
    have h1 : (φ ^ (r + (m / (n : ℤ)) * (n : ℤ))) j = j := by
      have heq : r + (m / (n : ℤ)) * (n : ℤ) = m := by linarith
      rwa [heq]
    rw [zpow_add, Equiv.Perm.mul_apply, hqn_fix] at h1
    exact h1
  by_cases hr_zero : r = 0
  · exact Int.dvd_of_emod_eq_zero hr_zero
  · exfalso
    let rNat : ℕ := r.toNat
    have hrNat_pos : 0 < rNat := by omega
    have hrNat_lt : rNat < n := by omega
    have hrNat_fix : (φ ^ rNat) j = j := by
      have hcast : (rNat : ℤ) = r := Int.toNat_of_nonneg hr0
      rw [← zpow_natCast, hcast]
      exact hr_fix
    exact hn_min rNat hrNat_pos hrNat_lt hrNat_fix

/-- Conjugacy-class root characterization of the free part for subgroup-window SFTs: let `H ≤ G`,
`F : Finset H`, and `L : Set (F → A)` be such that `Y = sftOfRules F L` is nonempty (equivalently
`X = sftOfRules (embedWindow H F) (embedLocalRules H F L)` is nonempty). Then for every `g : G`,
`g ∈ freePart X` if and only if
`(conjClass g ∩ rootSet ((Subtype.val : H → G) '' freePart Y)).Nonempty`. -/
theorem mem_freePart_iff_conjClass_inter_rootSet_nonempty (H : Subgroup G) (F : Finset H)
    (L : Set (F → A)) (hYne : (sftOfRules F L).Nonempty) (g : G) :
    g ∈ freePart (sftOfRules (embedWindow H F) (embedLocalRules H F L)) ↔
      (conjClass g ∩ rootSet ((Subtype.val : H → G) '' freePart (sftOfRules F L))).Nonempty := by
  constructor
  · intro hg_free
    by_contra hinter_empty
    rw [Set.not_nonempty_iff_eq_empty] at hinter_empty
    let ℓ : G ⧸ H → G := Quotient.out
    have hℓ : IsExactLeftCosetTransversal H ℓ := isExactLeftCosetTransversal_quotientOut H
    let φ : Equiv.Perm (G ⧸ H) := cosetPerm hℓ g
    let O := Quotient (permOrbitSetoid φ)
    let rep : O → G ⧸ H := Quotient.out
    rcases hYne with ⟨yStar, hyStar⟩
    classical
    let yOrbit : O → (H → A) := fun q ↦
      if hper : ∃ n : ℕ, 0 < n ∧ (φ ^ n) (rep q) = rep q then
        Classical.choose
          (exists_fixed_in_Y_of_period hℓ hinter_empty (Nat.find_spec hper).1
            (Nat.find_spec hper).2)
      else
        yStar
    have hyOrbit_mem : ∀ q : O, yOrbit q ∈ sftOfRules F L := by
      intro q
      dsimp only [yOrbit]
      split_ifs with hper
      · exact (Classical.choose_spec
          (exists_fixed_in_Y_of_period hℓ hinter_empty (Nat.find_spec hper).1
            (Nat.find_spec hper).2)).1
      · exact hyStar
    have hyOrbit_shift_eq : ∀ (q : O) (m₁ m₂ : ℤ),
        (φ ^ m₁) (rep q) = (φ ^ m₂) (rep q) →
          leftShift (hCocycle hℓ g m₁ (rep q)) (yOrbit q) =
            leftShift (hCocycle hℓ g m₂ (rep q)) (yOrbit q) := by
      intro q m₁ m₂ hm_eq
      have hdiff_fix : (φ ^ ((-m₂) + m₁)) (rep q) = rep q := by
        rw [zpow_add, Equiv.Perm.mul_apply, hm_eq]
        change ((φ ^ (-m₂)) * (φ ^ m₂)) (rep q) = rep q
        simp
      by_cases hper : ∃ n : ℕ, 0 < n ∧ (φ ^ n) (rep q) = rep q
      · have hfix_n : leftShift (hCocycle hℓ g (Nat.find hper : ℤ) (rep q)) (yOrbit q) =
            yOrbit q := by
          dsimp only [yOrbit]
          simp only [hper, ↓reduceDIte]
          exact (Classical.choose_spec
            (exists_fixed_in_Y_of_period hℓ hinter_empty (Nat.find_spec hper).1
              (Nat.find_spec hper).2)).2
        have hn_min : ∀ k : ℕ, 0 < k → k < Nat.find hper → (φ ^ k) (rep q) ≠ rep q :=
          fun k hkpos hklt hkfix ↦ Nat.find_min hper hklt ⟨hkpos, hkfix⟩
        obtain ⟨d, hd⟩ := dvd_of_zpow_eq_self_of_min_period (Nat.find_spec hper).1
          (Nat.find_spec hper).2 hn_min hdiff_fix
        have hmul_comm : (Nat.find hper : ℤ) * d = d * (Nat.find hper : ℤ) := mul_comm _ _
        have hcoc_eq : hCocycle hℓ g (d * (Nat.find hper : ℤ)) (rep q) =
            (hCocycle hℓ g (Nat.find hper : ℤ) (rep q)) ^ d :=
          hCocycle_period_pow hℓ g (Nat.find_spec hper).2 d
        have hfix_diff :
            leftShift (hCocycle hℓ g ((-m₂) + m₁) (rep q)) (yOrbit q) = yOrbit q := by
          rw [hd, hmul_comm, hcoc_eq]
          exact leftShift_zpow_eq_of_eq hfix_n d
        have hm1_decomp : m₁ = m₂ + ((-m₂) + m₁) := by omega
        have hcoc_m1 : hCocycle hℓ g m₁ (rep q) =
            hCocycle hℓ g m₂ (rep q) * hCocycle hℓ g ((-m₂) + m₁) (rep q) := by
          conv_lhs => rw [hm1_decomp]
          rw [hCocycle_add, hdiff_fix]
        rw [hcoc_m1, leftShift_mul, hfix_diff]
      · have hzero : (-m₂) + m₁ = 0 := by
          by_contra hne0
          let k : ℕ := ((-m₂) + m₁).natAbs
          have hk_pos : 0 < k := Int.natAbs_pos.mpr hne0
          have hk_fix : (φ ^ k) (rep q) = rep q := by
            rcases Int.natAbs_eq ((-m₂) + m₁) with hpos | hneg
            · have hc : ((-m₂) + m₁) = (k : ℤ) := hpos
              rw [← zpow_natCast, ← hc]
              exact hdiff_fix
            · have hc : ((-m₂) + m₁) = -(k : ℤ) := hneg
              rw [hc, zpow_neg, zpow_natCast] at hdiff_fix
              exact ((Equiv.Perm.inv_eq_iff_eq).mp hdiff_fix).symm
          exact hper ⟨k, hk_pos, hk_fix⟩
        have hm12 : m₁ = m₂ := by omega
        rw [hm12]
    have horb : ∀ i : G ⧸ H, ∃ m : ℤ, (φ ^ m) (rep (Quotient.mk (permOrbitSetoid φ) i)) = i := by
      intro i
      exact Quotient.exact (Quotient.out_eq (Quotient.mk (permOrbitSetoid φ) i))
    let mOf : G ⧸ H → ℤ := fun i ↦ Classical.choose (horb i)
    have hmOf_spec : ∀ i : G ⧸ H,
        (φ ^ mOf i) (rep (Quotient.mk (permOrbitSetoid φ) i)) = i :=
      fun i ↦ Classical.choose_spec (horb i)
    let yCoset : G ⧸ H → (H → A) := fun i ↦
      leftShift (hCocycle hℓ g (mOf i) (rep (Quotient.mk (permOrbitSetoid φ) i)))
        (yOrbit (Quotient.mk (permOrbitSetoid φ) i))
    have hyCoset_mem : ∀ i : G ⧸ H, yCoset i ∈ sftOfRules F L := fun i ↦
      leftShift_mem_sftOfRules (hyOrbit_mem _) _
    have hyCoset_formula : ∀ (q : O) (m : ℤ),
        yCoset ((φ ^ m) (rep q)) = leftShift (hCocycle hℓ g m (rep q)) (yOrbit q) := by
      intro q m
      let i := (φ ^ m) (rep q)
      have hq_eq : Quotient.mk (permOrbitSetoid φ) i = q := by
        rcases Quotient.exists_rep q with ⟨i₀, rfl⟩
        apply Quotient.sound
        change ∃ k : ℤ, (φ ^ k) i = i₀
        have hrep : ∃ r : ℤ, (φ ^ r) (rep (Quotient.mk (permOrbitSetoid φ) i₀)) = i₀ :=
          Quotient.exact (Quotient.out_eq (Quotient.mk (permOrbitSetoid φ) i₀))
        rcases hrep with ⟨r, hr⟩
        refine ⟨r - m, ?_⟩
        dsimp only [i]
        rw [sub_eq_add_neg, zpow_add, Equiv.Perm.mul_apply]
        have hcancel : (φ ^ (-m)) ((φ ^ m) (rep (Quotient.mk (permOrbitSetoid φ) i₀))) =
            rep (Quotient.mk (permOrbitSetoid φ) i₀) := by
          change ((φ ^ (-m)) * (φ ^ m)) _ = _
          simp
        rw [hcancel, hr]
      dsimp only [yCoset]
      have hm_spec := hmOf_spec i
      generalize mOf i = m' at hm_spec ⊢
      rw [hq_eq] at hm_spec ⊢
      exact hyOrbit_shift_eq q m' m hm_spec
    let x : G → A := glueCosetConfigs hℓ yCoset
    have hx_mem : x ∈ sftOfRules (embedWindow H F) (embedLocalRules H F L) := by
      rw [mem_sftOfRules_iff_forall_coset H F L hℓ.isLeftCosetTransversal]
      intro i
      have heq : (fun h : H ↦ x (ℓ i * h.1)) = yCoset i := by
        funext h
        exact glueCosetConfigs_apply hℓ yCoset i h
      rw [heq]
      exact hyCoset_mem i
    have hx_fix : leftShift g x = x := by
      funext u
      rcases hℓ.1 u with ⟨i, s, rfl⟩
      let q : O := Quotient.mk (permOrbitSetoid φ) i
      let n : ℤ := mOf i
      have hi_eq : (φ ^ n) (rep q) = i := hmOf_spec i
      rw [← hi_eq]
      have hrhs : x (ℓ ((φ ^ n) (rep q)) * s.1) =
          (yOrbit q) ((hCocycle hℓ g n (rep q))⁻¹ * s) := by
        change glueCosetConfigs hℓ yCoset (ℓ ((φ ^ n) (rep q)) * s.1) = _
        rw [glueCosetConfigs_apply, hyCoset_formula, leftShift_apply]
      have hstep_H : (ℓ ((φ ^ (n - 1)) (rep q)))⁻¹ * g⁻¹ * ℓ ((φ ^ n) (rep q)) ∈ H := by
        have h1 := cosetPerm_zpow_mem hℓ g 1 ((φ ^ (n - 1)) (rep q))
        have hphi : (cosetPerm hℓ g ^ (1 : ℤ)) ((φ ^ (n - 1)) (rep q)) = (φ ^ n) (rep q) := by
          change ((φ ^ (1 : ℤ)) * (φ ^ (n - 1))) (rep q) = (φ ^ n) (rep q)
          rw [← zpow_add]
          have hadd : (1 : ℤ) + (n - 1) = n := by ring
          rw [hadd]
        rw [hphi, zpow_one] at h1
        have hinv := H.inv_mem h1
        have hgrp : ((ℓ ((φ ^ n) (rep q)))⁻¹ * g * ℓ ((φ ^ (n - 1)) (rep q)))⁻¹ =
            (ℓ ((φ ^ (n - 1)) (rep q)))⁻¹ * g⁻¹ * ℓ ((φ ^ n) (rep q)) := by group
        rwa [hgrp] at hinv
      let hStep : H := ⟨(ℓ ((φ ^ (n - 1)) (rep q)))⁻¹ * g⁻¹ * ℓ ((φ ^ n) (rep q)), hstep_H⟩
      have hlhs_arg :
          g⁻¹ * (ℓ ((φ ^ n) (rep q)) * s.1) =
            ℓ ((φ ^ (n - 1)) (rep q)) * (hStep * s).1 := by
        change g⁻¹ * (ℓ ((φ ^ n) (rep q)) * s.1) =
          ℓ ((φ ^ (n - 1)) (rep q)) *
            (((ℓ ((φ ^ (n - 1)) (rep q)))⁻¹ * g⁻¹ * ℓ ((φ ^ n) (rep q))) * s.1)
        group
      have hlhs : leftShift g x (ℓ ((φ ^ n) (rep q)) * s.1) =
          (yOrbit q) ((hCocycle hℓ g (n - 1) (rep q))⁻¹ * (hStep * s)) := by
        rw [leftShift_apply, hlhs_arg]
        change glueCosetConfigs hℓ yCoset (ℓ ((φ ^ (n - 1)) (rep q)) * (hStep * s).1) = _
        rw [glueCosetConfigs_apply, hyCoset_formula, leftShift_apply]
      rw [hlhs, hrhs]
      congr 1
      apply Subtype.ext
      change ((ℓ ((φ ^ (n - 1)) (rep q)))⁻¹ * g ^ (n - 1) * ℓ (rep q))⁻¹ *
          (((ℓ ((φ ^ (n - 1)) (rep q)))⁻¹ * g⁻¹ * ℓ ((φ ^ n) (rep q))) * s.1) =
        ((ℓ ((φ ^ n) (rep q)))⁻¹ * g ^ n * ℓ (rep q))⁻¹ * s.1
      have hpow_sub : g ^ (n - 1) = g⁻¹ * g ^ n := by
        rw [sub_eq_neg_add, zpow_add, zpow_neg, zpow_one]
      rw [hpow_sub]
      group
    exact hg_free x hx_mem hx_fix
  · rintro ⟨u, ⟨t₀, rfl⟩, ⟨n, _, h, hh_free, hpow_eq⟩⟩ x hx hgx
    let z : G → A := leftShift t₀ x
    have hz_mem : z ∈ sftOfRules (embedWindow H F) (embedLocalRules H F L) :=
      leftShift_mem_sftOfRules hx t₀
    have hz_fix : leftShift h.1 z = z := by
      have hconj_n : (t₀ * g * t₀⁻¹) ^ n = t₀ * g ^ n * t₀⁻¹ := by
        have h := conj_pow_eq (u := t₀⁻¹) (x := g) n
        rw [inv_inv] at h
        exact h
      have hh_eq : h.1 = t₀ * g ^ n * t₀⁻¹ := hpow_eq.trans hconj_n
      dsimp only [z]
      rw [hh_eq, leftShift_mul, leftShift_mul, leftShift_inv_cancel,
        leftShift_pow_eq_of_eq hgx n]
    let y : H → A := fun s ↦ z s.1
    have hy_mem : y ∈ sftOfRules F L := by
      rw [mem_sftOfRules_iff]
      intro v
      exact (mem_sftOfRules_embedLocalRules_iff.mp hz_mem) v.1
    have hy_fix : leftShift h y = y := by
      funext s
      change z ((h⁻¹ * s).1) = z s.1
      have hval : (h⁻¹ * s).1 = h.1⁻¹ * s.1 := rfl
      rw [hval, ← leftShift_apply h.1 z s.1, hz_fix]
    exact hh_free y hy_mem hy_fix

end Proposition3

/-! ### 3. Theorem 4, Corollary 5, and Subgroup Root Remark (Lines 318–331) -/

section MainTheorem

variable {G : Type*} [Group G]

/-- Characterization of groups admitting a nonempty strongly aperiodic SFT: a group `G` admits a
nonempty strongly aperiodic subshift of finite type if and only if there exist a finitely generated
subgroup `H ≤ G`, a finite alphabet `A`, and a nonempty subshift of finite type `Y ⊆ H → A` such
that for every `g ∈ G` with `g ≠ 1`,
`(conjClass g ∩ rootSet ((Subtype.val : H → G) '' freePart Y)).Nonempty`. -/
theorem admitsNonemptyStronglyAperiodicSFT_iff_exists_fg_subgroup :
    AdmitsNonemptyStronglyAperiodicSFT G ↔
      ∃ H : Subgroup G, Group.FG H ∧
        ∃ (A : Type) (_ : Finite A) (Y : Set (H → A)),
          Y.Nonempty ∧ IsSFT Y ∧
            ∀ g : G, g ≠ 1 →
              (conjClass g ∩ rootSet ((Subtype.val : H → G) '' freePart Y)).Nonempty := by
  constructor
  · rintro ⟨A, hAfin, X, hXne, ⟨F, L, rfl⟩, hXSA⟩
    let H : Subgroup G := Subgroup.closure (F : Set G)
    have hFH : (F : Set G) ⊆ H := Subgroup.subset_closure
    let FH : Finset H := restrictWindowToSubgroup H F hFH
    have hFG : Group.FG H := by
      rw [Group.fg_iff]
      refine ⟨(FH : Set H), eq_top_iff.mpr ?_, FH.finite_toSet⟩
      intro x _
      have hx : x.1 ∈ Subgroup.closure (F : Set G) := x.2
      have hmap : Subgroup.closure (F : Set G) ≤ (Subgroup.closure (FH : Set H)).map H.subtype := by
        rw [Subgroup.closure_le]
        intro f hf
        refine ⟨⟨f, hFH hf⟩, Subgroup.subset_closure ?_, rfl⟩
        exact mem_restrictWindowToSubgroup_iff.mpr hf
      rcases hmap hx with ⟨y, hy, hyx⟩
      have hy_eq : y = x := Subtype.ext hyx
      exact hy_eq ▸ hy
    let LH : Set (FH → A) := restrictLocalRulesToSubgroup H F hFH L
    have hX_eq : sftOfRules (embedWindow H FH) (embedLocalRules H FH LH) = sftOfRules F L :=
      sftOfRules_embed_restrictLocalRulesToSubgroup H F hFH L
    have hXne' : (sftOfRules (embedWindow H FH) (embedLocalRules H FH LH)).Nonempty :=
      hX_eq.symm ▸ hXne
    have hYne : (sftOfRules FH LH).Nonempty :=
      (nonempty_sftOfRules_subgroup_iff H FH LH).mp hXne'
    refine ⟨H, hFG, A, hAfin, sftOfRules FH LH, hYne, ⟨FH, LH, rfl⟩, fun g hg1 ↦ ?_⟩
    have hg_free : g ∈ freePart (sftOfRules (embedWindow H FH) (embedLocalRules H FH LH)) := by
      rw [hX_eq]
      have hfree_eq := (isStronglyAperiodic_iff_freePart_eq hXne).mp hXSA
      rw [hfree_eq]
      exact ⟨mem_univ g, hg1⟩
    exact (mem_freePart_iff_conjClass_inter_rootSet_nonempty H FH LH hYne g).mp hg_free
  · rintro ⟨H, _, A, hAfin, Y, hYne, ⟨F, L, rfl⟩, hcond⟩
    let X : Set (G → A) := sftOfRules (embedWindow H F) (embedLocalRules H F L)
    have hXne : X.Nonempty := (nonempty_sftOfRules_subgroup_iff H F L).mpr hYne
    refine ⟨A, hAfin, X, hXne, ⟨embedWindow H F, embedLocalRules H F L, rfl⟩, ?_⟩
    rw [isStronglyAperiodic_iff_freePart_eq hXne]
    refine Subset.antisymm (freePart_subset_compl_one hXne) ?_
    rintro g ⟨_, hg1⟩
    exact (mem_freePart_iff_conjClass_inter_rootSet_nonempty H F L hYne g).mpr (hcond g hg1)

/-- Sufficient subgroup criterion: if `G` has a finitely generated subgroup `H ≤ G` that admits
a nonempty strongly aperiodic SFT and satisfies
`(conjClass g ∩ rootSet ((H : Set G) \ {1})).Nonempty` for every `g ∈ G` with `g ≠ 1`, then `G`
admits a nonempty strongly aperiodic SFT. -/
theorem admitsNonemptyStronglyAperiodicSFT_of_fg_subgroup (H : Subgroup G) [hFG : Group.FG H]
    (hHSA : AdmitsNonemptyStronglyAperiodicSFT H)
    (hroots : ∀ g : G, g ≠ 1 → (conjClass g ∩ rootSet ((H : Set G) \ {1})).Nonempty) :
    AdmitsNonemptyStronglyAperiodicSFT G := by
  rcases hHSA with ⟨A, hAfin, Y, hYne, hYSFT, hYSA⟩
  rw [admitsNonemptyStronglyAperiodicSFT_iff_exists_fg_subgroup]
  refine ⟨H, hFG, A, hAfin, Y, hYne, hYSFT, fun g hg1 ↦ ?_⟩
  have hfreeY : freePart Y = univ \ ({1} : Set H) :=
    (isStronglyAperiodic_iff_freePart_eq hYne).mp hYSA
  have himg : (Subtype.val : H → G) '' freePart Y = (H : Set G) \ {1} := by
    rw [hfreeY]
    ext u
    simp only [mem_image, mem_sdiff, mem_univ, mem_singleton_iff, true_and, Subtype.exists,
      SetLike.mem_coe]
    constructor
    · rintro ⟨u, huH, hne1, rfl⟩
      exact ⟨huH, fun hu1 ↦ hne1 (Subtype.ext hu1)⟩
    · rintro ⟨huH, hu1⟩
      exact ⟨u, huH, fun h ↦ hu1 (congrArg Subtype.val h), rfl⟩
  rw [himg]
  exact hroots g hg1

/-- Monotonicity of conjugacy-class root coverage: for any nonempty subset `Y ⊆ H → A`,
`freePart Y ⊆ H \ {1}`, so
`(conjClass g ∩ rootSet ((Subtype.val : H → G) '' freePart Y)).Nonempty` implies
`(conjClass g ∩ rootSet ((H : Set G) \ {1})).Nonempty`. -/
theorem conjClass_inter_rootSet_diff_one_nonempty {H : Subgroup G} {A : Type*}
    {Y : Set (H → A)} (hYne : Y.Nonempty) {g : G}
    (h : (conjClass g ∩ rootSet ((Subtype.val : H → G) '' freePart Y)).Nonempty) :
    (conjClass g ∩ rootSet ((H : Set G) \ {1})).Nonempty := by
  have hsub : (Subtype.val : H → G) '' freePart Y ⊆ (H : Set G) \ {1} := by
    rintro _ ⟨h₀, hh₀, rfl⟩
    have hne1 : h₀ ≠ 1 := (freePart_subset_compl_one hYne hh₀).2
    exact ⟨h₀.2, fun hval ↦ hne1 (Subtype.ext hval)⟩
  exact h.mono (inter_subset_inter_right _ (rootSet_mono hsub))

end MainTheorem

end Papers.arxiv_2204_02447
