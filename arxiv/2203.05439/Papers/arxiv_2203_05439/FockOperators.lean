module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dibyendu Roy, Divij Mishra, Tomaž Prosen,
   "Spectral form factor in a minimal bosonic model of many-body quantum chaos",
   arXiv:2203.05439 (v2), https://arxiv.org/abs/2203.05439, DOI:
   https://doi.org/10.1103/PhysRevE.106.024208. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt

/-!
# Bosonic Fock Space and Creation/Annihilation Operators

This module formalizes the $L$-site spinless bosonic Fock space $|\underline{n}\rangle =
|n_0, n_1, \dots, n_{L-1}\rangle$, fixed-particle-number sectors $\mathcal{H}_N$ of dimension
$\binom{N + L - 1}{N}$, truncated Fock spaces of dimension $\sum_{N=0}^{N_{\max}} \binom{N + L -
1}{N}$, and the bosonic creation, annihilation, number, and square-root number operators
$\hat{a}_i^\dagger, \hat{a}_i, \hat{n}_i, \sqrt{\hat{n}_i}$ together with their canonical
commutation relations.

## Main declarations

* `FockConfig`, `totalNumber`, `FockSector`, `TruncatedFock`, `FockSpace`, `fockKet`,
  `fockInner`.
* `card_fockSector`, `card_truncatedFock`: exact Fock subspace dimensions.
* `siteAdd`, `siteSub`: single-site occupation increment and decrement on `FockConfig L`.
* `annihilOp`, `createOp`, `numberOp`, `totalNumberOp`, `sqrtNumberOp`, `sqrtNumberSuccOp`:
  bosonic Fock-space operators as `ℂ`-linear endomorphisms.
* `numberOp_eq_createOp_mul_annihilOp`, `annihilOp_mul_createOp_sub`, `commute_annihilOp`,
  `commute_createOp`, `commute_numberOp`: canonical commutation relations.

## Source correspondence

`ChaosJClat12.tex` (`arXiv:2203.05439v2`, Sec. II):
Fock basis $|\underline{n}\rangle$, number operators $\hat{n}_i = \hat{a}_i^\dagger \hat{a}_i$,
total boson number $\hat{N} = \sum_{i=1}^L \hat{n}_i$, fixed-$N$ subspace dimension
$\mathcal{N} = \frac{(N+L-1)!}{N!(L-1)!}$, and truncated Hilbert space dimension
$\mathcal{N} = \sum_{N=0}^{N_{\max}} \frac{(N+L-1)!}{N!(L-1)!}$.
-/

public section

namespace Papers.arxiv_2203_05439

open scoped BigOperators

/-! ### Fock configurations, sectors, and Fock space -/

/-- A bosonic occupation configuration $\underline{n} = (n_0, \dots, n_{L-1})$ on an $L$-site
lattice. -/
abbrev FockConfig (L : ℕ) : Type := Fin L → ℕ

/-- Total boson number $N(\underline{n}) = \sum_{i=0}^{L-1} n_i$ of a Fock configuration. -/
@[expose] def totalNumber {L : ℕ} (n : FockConfig L) : ℕ := ∑ i : Fin L, n i

theorem totalNumber_def {L : ℕ} (n : FockConfig L) :
    totalNumber n = ∑ i : Fin L, n i := rfl

@[simp]
theorem totalNumber_zero (L : ℕ) : totalNumber (0 : FockConfig L) = 0 := by
  simp [totalNumber]

@[simp]
theorem totalNumber_single {L : ℕ} (i : Fin L) (k : ℕ) :
    totalNumber (Pi.single i k) = k := by
  simp [totalNumber]

/-- The fixed-particle-number Fock sector $\{ \underline{n} : \sum_i n_i = N \}$ on $L$ sites. -/
abbrev FockSector (L N : ℕ) : Type := {n : FockConfig L // totalNumber n = N}

/-- The truncated Fock basis $\{ \underline{n} : \sum_i n_i \le N_{\max} \}$ on $L$ sites. -/
abbrev TruncatedFock (L Nmax : ℕ) : Type := {n : FockConfig L // totalNumber n ≤ Nmax}

/-- Coordinate box `Fin L → Finset.range (N + 1)` bounding `FockSector L N`. -/
def fockBoxFinset (L N : ℕ) : Finset (FockConfig L) :=
  Fintype.piFinset fun _ : Fin L ↦ Finset.range (N + 1)

private lemma mem_fockBoxFinset_of_totalNumber_le {L N : ℕ} {n : FockConfig L}
    (hn : totalNumber n ≤ N) : n ∈ fockBoxFinset L N := by
  rw [fockBoxFinset, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_range]
  have hle : n i ≤ totalNumber n :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Finite enumeration instance for `FockSector L N`. -/
noncomputable instance instFintypeFockSector (L N : ℕ) : Fintype (FockSector L N) :=
  Fintype.ofFinset (p := ({n | totalNumber n = N} : Set (FockConfig L)))
    ((fockBoxFinset L N).filter fun n ↦ totalNumber n = N) fun n ↦ by
      simp only [Finset.mem_filter, Set.mem_ofPred_eq, and_iff_right_iff_imp]
      intro h
      exact mem_fockBoxFinset_of_totalNumber_le (le_of_eq h)

/-- Finite enumeration instance for `TruncatedFock L Nmax`. -/
noncomputable instance instFintypeTruncatedFock (L Nmax : ℕ) : Fintype (TruncatedFock L Nmax) :=
  Fintype.ofFinset (p := ({n | totalNumber n ≤ Nmax} : Set (FockConfig L)))
    ((fockBoxFinset L Nmax).filter fun n ↦ totalNumber n ≤ Nmax) fun n ↦ by
      simp only [Finset.mem_filter, Set.mem_ofPred_eq, and_iff_right_iff_imp]
      exact mem_fockBoxFinset_of_totalNumber_le

/-- The full spinless bosonic Fock space $\mathcal{F}_L = \bigoplus_{\underline{n}} \mathbb{C}
|\underline{n}\rangle$ modeled as finitely supported complex functions on `FockConfig L`. -/
abbrev FockSpace (L : ℕ) : Type := FockConfig L →₀ ℂ

/-- The Fock basis ket $|\underline{n}\rangle$ corresponding to configuration `n`. -/
@[expose] noncomputable def fockKet {L : ℕ} (n : FockConfig L) : FockSpace L :=
  Finsupp.single n 1

theorem fockKet_def {L : ℕ} (n : FockConfig L) :
    fockKet n = Finsupp.single n 1 := rfl

@[simp]
theorem fockKet_apply {L : ℕ} (n m : FockConfig L) :
    fockKet n m = if n = m then 1 else 0 :=
  Finsupp.single_apply

/-- Standard Hermitian inner product $\langle \psi | \phi \rangle = \sum_{\underline{n}}
\overline{\psi(\underline{n})} \phi(\underline{n})$ on `FockSpace L`. -/
@[expose] noncomputable def fockInner {L : ℕ} (ψ φ : FockSpace L) : ℂ :=
  ψ.sum fun n c ↦ star c * φ n

theorem fockInner_def {L : ℕ} (ψ φ : FockSpace L) :
    fockInner ψ φ = ψ.sum fun n c ↦ star c * φ n := rfl

@[simp]
theorem fockInner_fockKet {L : ℕ} (n m : FockConfig L) :
    fockInner (fockKet n) (fockKet m) = if n = m then 1 else 0 := by
  rw [fockInner_def, fockKet_def, Finsupp.sum_single_index (by simp)]
  by_cases h : n = m <;> simp [h, eq_comm]

/-! ### Exact Fock sector dimensions -/

private def fockSectorZeroEquiv (N : ℕ) : FockSector 0 N ≃ {_u : Unit // 0 = N} where
  toFun x := ⟨(), by simpa [totalNumber] using x.2⟩
  invFun y := ⟨fun i ↦ Fin.elim0 i, by simpa [totalNumber] using y.2⟩
  left_inv x := Subtype.ext (funext fun i ↦ Fin.elim0 i)
  right_inv y := by cases y; rfl

private def fockSectorSuccEquiv (L N : ℕ) :
    FockSector (L + 1) N ≃ Σ k : Fin (N + 1), FockSector L (N - k.1) where
  toFun x :=
    have hk : x.1 0 < N + 1 := Nat.lt_succ_of_le <| by
      have hsum : x.1 0 + ∑ i : Fin L, x.1 i.succ = N := by
        simpa [totalNumber, Fin.sum_univ_succ] using x.2
      omega
    ⟨⟨x.1 0, hk⟩, ⟨fun i ↦ x.1 i.succ, by
      have hsum : x.1 0 + ∑ i : Fin L, x.1 i.succ = N := by
        simpa [totalNumber, Fin.sum_univ_succ] using x.2
      simp only [totalNumber]
      omega⟩⟩
  invFun p :=
    ⟨Fin.cons p.1.1 p.2.1, by
      have h1 : p.1.1 ≤ N := Nat.lt_succ_iff.mp p.1.2
      have h2 : ∑ i : Fin L, p.2.1 i = N - p.1.1 := p.2.2
      simp only [totalNumber, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      omega⟩
  left_inv x := Subtype.ext (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)
  right_inv p := by
    rcases p with ⟨⟨k, hk⟩, ⟨f, hf⟩⟩
    ext
    · rfl
    · simp only [Fin.cons_succ]

private lemma card_fockSector_succ_eq_sum (L N : ℕ) :
    Fintype.card (FockSector (L + 1) N) =
      ∑ k ∈ Finset.range (N + 1), Fintype.card (FockSector L (N - k)) := by
  rw [Fintype.card_congr (fockSectorSuccEquiv L N), Fintype.card_sigma,
    Fin.sum_univ_eq_sum_range (fun k ↦ Fintype.card (FockSector L (N - k)))]

private lemma card_fockSector_one (N : ℕ) : Fintype.card (FockSector 1 N) = 1 := by
  rw [card_fockSector_succ_eq_sum]
  have h0 : ∀ k ∈ Finset.range (N + 1),
      Fintype.card (FockSector 0 (N - k)) = if k = N then 1 else 0 := by
    intro k hk
    rw [Fintype.card_congr (fockSectorZeroEquiv (N - k))]
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases h : k = N
    · subst h; simp
    · have hne : 0 ≠ N - k := by omega
      simp [h, hne]
  rw [Finset.sum_congr rfl h0, Finset.sum_ite_eq' (Finset.range (N + 1)) N]
  simp

private lemma card_fockSector_pos :
    ∀ (m N : ℕ), Fintype.card (FockSector (m + 1) N) = Nat.choose (N + m) N
  | 0, N => by simp [card_fockSector_one]
  | m + 1, 0 => by
    rw [card_fockSector_succ_eq_sum]
    simp [card_fockSector_pos m 0]
  | m + 1, N + 1 => by
    rw [card_fockSector_succ_eq_sum, Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    rw [← card_fockSector_succ_eq_sum, card_fockSector_pos m (N + 1),
      card_fockSector_pos (m + 1) N]
    have h1 : N + 1 + m = N + m + 1 := by omega
    have h2 : N + (m + 1) = N + m + 1 := by omega
    have h3 : N + 1 + (m + 1) = (N + m + 1) + 1 := by omega
    rw [h1, h2, h3, Nat.choose_succ_succ (N + m + 1) N, add_comm]

/-- Dimension of the $N$-boson Fock subspace on $L \ge 1$ sites:
$\mathcal{N} = \binom{N + L - 1}{N}$. -/
theorem card_fockSector (L N : ℕ) [NeZero L] :
    Fintype.card (FockSector L N) = Nat.choose (N + L - 1) N := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  rw [card_fockSector_pos]
  congr 1

private def truncatedFockEquiv (L Nmax : ℕ) :
    TruncatedFock L Nmax ≃ Σ k : Fin (Nmax + 1), FockSector L k.1 where
  toFun x := ⟨⟨totalNumber x.1, Nat.lt_succ_of_le x.2⟩, ⟨x.1, rfl⟩⟩
  invFun p := ⟨p.2.1, p.2.2.trans_le (Nat.lt_succ_iff.mp p.1.2)⟩
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨⟨k, hk⟩, ⟨n, hn⟩⟩
    dsimp only at hn
    subst hn
    rfl

/-- Dimension of the truncated bosonic Fock space with total boson number $N \le N_{\max}$ on
$L \ge 1$ sites: $\mathcal{N} = \sum_{N=0}^{N_{\max}} \binom{N + L - 1}{N}$. -/
theorem card_truncatedFock (L Nmax : ℕ) [NeZero L] :
    Fintype.card (TruncatedFock L Nmax) =
      ∑ N ∈ Finset.range (Nmax + 1), Nat.choose (N + L - 1) N := by
  rw [Fintype.card_congr (truncatedFockEquiv L Nmax), Fintype.card_sigma,
    Fin.sum_univ_eq_sum_range (fun N ↦ Fintype.card (FockSector L N))]
  refine Finset.sum_congr rfl fun N _ ↦ ?_
  exact card_fockSector L N

/-! ### Site occupation increment and decrement -/

/-- Increment the boson occupation at site `i` by `1`. -/
@[expose] def siteAdd {L : ℕ} (n : FockConfig L) (i : Fin L) : FockConfig L :=
  Function.update n i (n i + 1)

/-- Decrement the boson occupation at site `i` by `1` (truncated at `0`). -/
@[expose] def siteSub {L : ℕ} (n : FockConfig L) (i : Fin L) : FockConfig L :=
  Function.update n i (n i - 1)

section SiteOps

variable {L : ℕ} (n : FockConfig L) (i j : Fin L)

theorem siteAdd_def : siteAdd n i = Function.update n i (n i + 1) := rfl

theorem siteSub_def : siteSub n i = Function.update n i (n i - 1) := rfl

@[simp]
theorem siteAdd_apply_self : siteAdd n i i = n i + 1 := by
  simp [siteAdd]

@[simp]
theorem siteAdd_apply_of_ne (h : j ≠ i) : siteAdd n i j = n j := by
  simp [siteAdd, h]

@[simp]
theorem siteSub_apply_self : siteSub n i i = n i - 1 := by
  simp [siteSub]

@[simp]
theorem siteSub_apply_of_ne (h : j ≠ i) : siteSub n i j = n j := by
  simp [siteSub, h]

@[simp]
theorem siteSub_siteAdd_self : siteSub (siteAdd n i) i = n := by
  ext k
  by_cases h : k = i
  · subst h; simp
  · simp [h]

@[simp]
theorem siteAdd_siteSub_self (hi : 1 ≤ n i) : siteAdd (siteSub n i) i = n := by
  ext k
  by_cases h : k = i
  · subst h; simp; omega
  · simp [h]

theorem siteAdd_comm : siteAdd (siteAdd n i) j = siteAdd (siteAdd n j) i := by
  ext k
  by_cases hki : k = i <;> by_cases hkj : k = j
  · subst hki; subst hkj; rfl
  · subst hki; simp [hkj]
  · subst hkj; simp [hki]
  · simp [hki, hkj]

theorem siteSub_comm : siteSub (siteSub n i) j = siteSub (siteSub n j) i := by
  ext k
  by_cases hki : k = i <;> by_cases hkj : k = j
  · subst hki; subst hkj; rfl
  · subst hki; simp [hkj]
  · subst hkj; simp [hki]
  · simp [hki, hkj]

theorem siteAdd_siteSub_comm (hij : i ≠ j) :
    siteAdd (siteSub n j) i = siteSub (siteAdd n i) j := by
  ext k
  by_cases hki : k = i <;> by_cases hkj : k = j
  · exact absurd (hki.symm.trans hkj) hij
  · subst hki; simp [hkj]
  · subst hkj; simp [hki]
  · simp [hki, hkj]

@[simp]
theorem totalNumber_siteAdd : totalNumber (siteAdd n i) = totalNumber n + 1 := by
  simp only [totalNumber, siteAdd]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  have hrest : ∑ k ∈ Finset.univ.erase i, Function.update n i (n i + 1) k =
      ∑ k ∈ Finset.univ.erase i, n k :=
    Finset.sum_congr rfl fun k hk ↦ Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
  rw [hrest]
  omega

theorem totalNumber_siteSub (hi : 1 ≤ n i) : totalNumber (siteSub n i) + 1 = totalNumber n := by
  have h := totalNumber_siteAdd (siteSub n i) i
  rw [siteAdd_siteSub_self n i hi] at h
  exact h.symm

theorem siteAdd_injective : Function.Injective (fun m : FockConfig L ↦ siteAdd m i) := by
  intro m₁ m₂ h
  have h' := congrArg (fun m ↦ siteSub m i) h
  simpa using h'

end SiteOps

/-! ### Creation, annihilation, and number operators -/

/-- Bosonic annihilation operator $\hat{a}_i$ acting on Fock basis states by
$\hat{a}_i |\underline{n}\rangle = \sqrt{n_i} |\underline{n} - e_i\rangle$. -/
noncomputable def annihilOp (L : ℕ) (i : Fin L) : Module.End ℂ (FockSpace L) :=
  Finsupp.linearCombination ℂ fun n : FockConfig L ↦
    if n i = 0 then 0 else ((Real.sqrt (n i) : ℝ) : ℂ) • fockKet (siteSub n i)

/-- Bosonic creation operator $\hat{a}_i^\dagger$ acting on Fock basis states by
$\hat{a}_i^\dagger |\underline{n}\rangle = \sqrt{n_i + 1} |\underline{n} + e_i\rangle$. -/
noncomputable def createOp (L : ℕ) (i : Fin L) : Module.End ℂ (FockSpace L) :=
  Finsupp.linearCombination ℂ fun n : FockConfig L ↦
    ((Real.sqrt (n i + 1) : ℝ) : ℂ) • fockKet (siteAdd n i)

/-- Local boson number operator $\hat{n}_i$ acting by $\hat{n}_i |\underline{n}\rangle =
n_i |\underline{n}\rangle$. -/
noncomputable def numberOp (L : ℕ) (i : Fin L) : Module.End ℂ (FockSpace L) :=
  Finsupp.linearCombination ℂ fun n : FockConfig L ↦ (n i : ℂ) • fockKet n

/-- Total boson number operator $\hat{N} = \sum_{i=0}^{L-1} \hat{n}_i$. -/
noncomputable def totalNumberOp (L : ℕ) : Module.End ℂ (FockSpace L) :=
  ∑ i : Fin L, numberOp L i

/-- Local square-root occupation operator $\sqrt{\hat{n}_i}$ acting by
$\sqrt{\hat{n}_i} |\underline{n}\rangle = \sqrt{n_i} |\underline{n}\rangle$. -/
noncomputable def sqrtNumberOp (L : ℕ) (i : Fin L) : Module.End ℂ (FockSpace L) :=
  Finsupp.linearCombination ℂ fun n : FockConfig L ↦
    ((Real.sqrt (n i) : ℝ) : ℂ) • fockKet n

/-- Local shifted square-root occupation operator $\sqrt{\hat{n}_i + 1}$ acting by
$\sqrt{\hat{n}_i + 1} |\underline{n}\rangle = \sqrt{n_i + 1} |\underline{n}\rangle$. -/
noncomputable def sqrtNumberSuccOp (L : ℕ) (i : Fin L) : Module.End ℂ (FockSpace L) :=
  Finsupp.linearCombination ℂ fun n : FockConfig L ↦
    ((Real.sqrt (n i + 1) : ℝ) : ℂ) • fockKet n

section BasisAction

variable {L : ℕ} (i j : Fin L) (n : FockConfig L)

@[simp]
theorem annihilOp_fockKet :
    annihilOp L i (fockKet n) =
      if n i = 0 then 0 else ((Real.sqrt (n i) : ℝ) : ℂ) • fockKet (siteSub n i) := by
  simp [annihilOp, fockKet]

@[simp]
theorem createOp_fockKet :
    createOp L i (fockKet n) = ((Real.sqrt (n i + 1) : ℝ) : ℂ) • fockKet (siteAdd n i) := by
  simp [createOp, fockKet]

@[simp]
theorem numberOp_fockKet :
    numberOp L i (fockKet n) = (n i : ℂ) • fockKet n := by
  simp [numberOp, fockKet]

@[simp]
theorem totalNumberOp_fockKet :
    totalNumberOp L (fockKet n) = (totalNumber n : ℂ) • fockKet n := by
  simp [totalNumberOp, LinearMap.sum_apply, totalNumber, Finset.sum_smul]

@[simp]
theorem sqrtNumberOp_fockKet :
    sqrtNumberOp L i (fockKet n) = ((Real.sqrt (n i) : ℝ) : ℂ) • fockKet n := by
  simp [sqrtNumberOp, fockKet]

@[simp]
theorem sqrtNumberSuccOp_fockKet :
    sqrtNumberSuccOp L i (fockKet n) = ((Real.sqrt (n i + 1) : ℝ) : ℂ) • fockKet n := by
  simp [sqrtNumberSuccOp, fockKet]

/-- Extensionality for `ℂ`-linear endomorphisms of `FockSpace L` on Fock basis kets. -/
theorem fockEnd_ext {A B : Module.End ℂ (FockSpace L)}
    (h : ∀ n : FockConfig L, A (fockKet n) = B (fockKet n)) : A = B := by
  refine Finsupp.lhom_ext' fun m ↦ LinearMap.ext_ring ?_
  simpa [fockKet] using h m

/-- Exact identity $\hat{n}_i = \hat{a}_i^\dagger \hat{a}_i$. -/
theorem numberOp_eq_createOp_mul_annihilOp :
    numberOp L i = createOp L i * annihilOp L i := by
  apply fockEnd_ext
  intro n
  simp only [mul_apply_eq_comp, numberOp_fockKet, annihilOp_fockKet]
  by_cases h0 : n i = 0
  · simp [h0]
  · have h1 : 1 ≤ n i := Nat.one_le_iff_ne_zero.mpr h0
    simp only [h0, ↓reduceIte, map_smul, createOp_fockKet, siteSub_apply_self,
      siteAdd_siteSub_self n i h1, smul_smul]
    congr 1
    have hsub : ((n i - 1 : ℕ) : ℝ) + 1 = (n i : ℝ) := by
      rw [Nat.cast_sub h1]; push_cast; ring
    rw [hsub, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

/-- Canonical commutation relation $[\hat{a}_i, \hat{a}_j^\dagger] = \delta_{ij} \mathbf{1}$. -/
theorem annihilOp_mul_createOp_sub :
    annihilOp L i * createOp L j - createOp L j * annihilOp L i =
      if i = j then 1 else 0 := by
  apply fockEnd_ext
  intro n
  simp only [LinearMap.sub_apply, mul_apply_eq_comp]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, one_apply_eq_self, createOp_fockKet, map_smul, annihilOp_fockKet,
      siteAdd_apply_self, Nat.add_eq_zero_iff, one_ne_zero, and_false, siteSub_siteAdd_self,
      smul_smul]
    by_cases h0 : n i = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, map_smul, createOp_fockKet, siteSub_apply_self, smul_smul]
      have h1 : 1 ≤ n i := Nat.one_le_iff_ne_zero.mpr h0
      have hsub : ((n i - 1 : ℕ) : ℝ) + 1 = (n i : ℝ) := by
        rw [Nat.cast_sub h1]; push_cast; ring
      have hcast : ((n i + 1 : ℕ) : ℝ) = (n i : ℝ) + 1 := by push_cast; ring
      rw [siteAdd_siteSub_self n i h1, hsub, ← hcast, ← sub_smul, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
        Real.mul_self_sqrt (Nat.cast_nonneg _), ← Complex.ofReal_sub, hcast]
      norm_num
  · simp only [hij, ↓reduceIte, LinearMap.zero_apply, createOp_fockKet, map_smul,
      annihilOp_fockKet, siteAdd_apply_of_ne n j i hij]
    by_cases h0 : n i = 0
    · simp [h0]
    · have hne : j ≠ i := Ne.symm hij
      simp only [h0, ↓reduceIte, map_smul, createOp_fockKet, siteSub_apply_of_ne n i j hne,
        smul_smul, siteAdd_siteSub_comm n j i hne, mul_comm]
      exact sub_self _

/-- Annihilation operators at distinct (or equal) sites commute: $[\hat{a}_i, \hat{a}_j] = 0$. -/
theorem commute_annihilOp : Commute (annihilOp L i) (annihilOp L j) := by
  rw [commute_iff_eq]
  apply fockEnd_ext
  intro n
  simp only [mul_apply_eq_comp, annihilOp_fockKet]
  by_cases hij : i = j
  · subst hij; rfl
  · have hne : j ≠ i := Ne.symm hij
    by_cases hni : n i = 0 <;> by_cases hnj : n j = 0
    · simp [hni, hnj]
    · simp [hni, hnj, hij]
    · simp [hni, hnj, hne]
    · simp only [hni, hnj, ↓reduceIte, map_smul, annihilOp_fockKet,
        siteSub_apply_of_ne n j i hij, siteSub_apply_of_ne n i j hne, smul_smul,
        siteSub_comm n j i, mul_comm]

/-- Creation operators at all sites commute: $[\hat{a}_i^\dagger, \hat{a}_j^\dagger] = 0$. -/
theorem commute_createOp : Commute (createOp L i) (createOp L j) := by
  rw [commute_iff_eq]
  apply fockEnd_ext
  intro n
  simp only [mul_apply_eq_comp, createOp_fockKet]
  by_cases hij : i = j
  · subst hij; rfl
  · have hne : j ≠ i := Ne.symm hij
    simp only [map_smul, createOp_fockKet, siteAdd_apply_of_ne n j i hij,
      siteAdd_apply_of_ne n i j hne, smul_smul, siteAdd_comm n j i, mul_comm]

/-- Number operators commute with one another: $[\hat{n}_i, \hat{n}_j] = 0$. -/
theorem commute_numberOp : Commute (numberOp L i) (numberOp L j) := by
  rw [commute_iff_eq]
  apply fockEnd_ext
  intro n
  simp only [mul_apply_eq_comp, numberOp_fockKet, map_smul, smul_smul, mul_comm]

/-- Fock-basis matrix element $\langle \underline{m} | A | \underline{n} \rangle$. -/
@[expose] noncomputable def fockMatrixElem (A : Module.End ℂ (FockSpace L))
    (m n : FockConfig L) : ℂ :=
  A (fockKet n) m

theorem fockMatrixElem_def (A : Module.End ℂ (FockSpace L)) (m n : FockConfig L) :
    fockMatrixElem A m n = A (fockKet n) m := rfl

@[simp]
theorem fockMatrixElem_one (m n : FockConfig L) :
    fockMatrixElem (1 : Module.End ℂ (FockSpace L)) m n = if n = m then 1 else 0 := by
  simp [fockMatrixElem]

/-- Adjoint symmetry $\langle \underline{m} | \hat{a}_i^\dagger | \underline{n} \rangle =
\langle \underline{n} | \hat{a}_i | \underline{m} \rangle$ in the Fock basis. -/
theorem fockMatrixElem_createOp_eq_annihilOp (m n : FockConfig L) :
    fockMatrixElem (createOp L i) m n = fockMatrixElem (annihilOp L i) n m := by
  simp only [fockMatrixElem, createOp_fockKet, annihilOp_fockKet, Finsupp.smul_apply,
    fockKet_apply, smul_eq_mul]
  by_cases hm0 : m i = 0
  · simp only [hm0, ↓reduceIte, Finsupp.zero_apply]
    have hne : siteAdd n i ≠ m := by
      intro h
      have := congrFun h i
      simp [hm0] at this
    simp [hne]
  · simp only [hm0, ↓reduceIte]
    by_cases h : siteAdd n i = m
    · subst h
      simp
    · have h' : siteSub m i ≠ n := by
        intro hsub
        apply h
        rw [← hsub, siteAdd_siteSub_self m i (Nat.one_le_iff_ne_zero.mpr hm0)]
      simp [h, h']

end BasisAction

end Papers.arxiv_2203_05439
