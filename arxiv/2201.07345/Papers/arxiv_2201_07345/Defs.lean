module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Trombetti, "A note on the series' of
   ordinal numbers", arXiv:2201.07345v1, https://arxiv.org/abs/2201.07345. Original paper
   copyright (c) 2022 Marco Trombetti, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Ordinal.RearrangementSums
public import Mathlib.SetTheory.Cardinal.Aleph

import Mathlib.Data.Finset.Max
import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# Ordinal Series Remainders and Rearrangement Sum Sets

This module formalizes the core definitions and foundational lemmas from Section 2 of
Marco Trombetti, *A note on the series' of ordinal numbers* (`arXiv:2201.07345v1`):

* `seriesRemainder S` ($\psi(\mathcal{S})$): the smallest tail sum
  $\sum_{\gamma \le i < \lambda} \alpha_i$ for $\gamma < \lambda$.
* `bijectiveSums S` ($T(\mathcal{S})$): sums $\sum_{i < \lambda} \alpha_{\varphi(i)}$ over
  bijections $\varphi : \lambda \to \lambda$.
* `injectiveSums S` ($T'(\mathcal{S})$): sums $\sum_{i < \lambda} \alpha_{\varphi(i)}$ over
  injections $\varphi : \lambda \to \lambda$.
* `arbitrarySums S` ($T''(\mathcal{S})$): sums $\sum_{i < \lambda} \alpha_{\varphi(i)}$ over
  arbitrary maps $\varphi : \lambda \to \lambda$.
* `bijectiveRemainders S` ($M(\mathcal{S})$) and `injectiveRemainders S` ($M'(\mathcal{S})$):
  remainders $\psi(\{\alpha_{\varphi(i)}\}_{i < \lambda})$ over bijections and injections.

## Main declarations

* `Papers.arxiv_2201_07345.seriesRemainder`,
  `Papers.arxiv_2201_07345.bijectiveSums`,
  `Papers.arxiv_2201_07345.injectiveSums`,
  `Papers.arxiv_2201_07345.arbitrarySums`,
  `Papers.arxiv_2201_07345.bijectiveRemainders`,
  `Papers.arxiv_2201_07345.injectiveRemainders`: the six series invariants of Section 2.
* `Papers.arxiv_2201_07345.bijectiveSums_subset_injectiveSums`,
  `Papers.arxiv_2201_07345.injectiveSums_subset_arbitrarySums`: the inclusion chain
  $T(\mathcal{S}) \subseteq T'(\mathcal{S}) \subseteq T''(\mathcal{S})$.
* `Papers.arxiv_2201_07345.finite_bijectiveSums_omega0`: Sierpiński's finiteness of
  $T(\mathcal{S})$ when $\lambda = \omega$.
* `Papers.arxiv_2201_07345.natRemainder`,
  `Papers.arxiv_2201_07345.seriesRemainder_omega0_eq`,
  `Papers.arxiv_2201_07345.seriesRemainder_omega0_mul_two_eq`,
  `Papers.arxiv_2201_07345.natRemainder_mem_sSup_mul_omega0`,
  `Papers.arxiv_2201_07345.countable_finSums_of_countable`: $\omega$-remainder bridges and
  subset-supremum characterization.

## Source correspondence

* `main.tex` (`arXiv:2201.07345v1`), Section 2, line 170:
  definitions of $\psi(\mathcal{S})$, $T(\mathcal{S})$, $T'(\mathcal{S})$, $T''(\mathcal{S})$,
  $M(\mathcal{S})$, $M'(\mathcal{S})$, finiteness of $T(\mathcal{S})$ for $\lambda = \omega$, and
  inclusions $T''(\mathcal{S}) \supseteq T'(\mathcal{S}) \supseteq T(\mathcal{S})$.

## Formalization Notes

None in the Section 2 definitions or inclusions (see `README.md#formalization-notes` for
intermediate proof steps in Section 2).
-/

public noncomputable section

namespace Papers.arxiv_2201_07345

open Function Order Set
open scoped Cardinal Ordinal

universe u

section CoreDefinitions

/-- The remainder $\psi(\mathcal{S})$ of a $\lambda$-indexed ordinal series
$\mathcal{S} = \{\alpha_i\}_{i < \lambda}$, defined as the least ordinal of the form
$\sum_{\gamma \le i < \lambda} \alpha_i$ for $\gamma < \lambda$. -/
def seriesRemainder {lam : Ordinal.{u}} (S : Set.Iio lam → Ordinal.{u}) : Ordinal.{u} :=
  sInf (Set.range fun γ : Set.Iio lam ↦ Ordinal.sumIco γ.1 lam S)

/-- Unfolding identity for `seriesRemainder`. -/
theorem seriesRemainder_def {lam : Ordinal.{u}} (S : Set.Iio lam → Ordinal.{u}) :
    seriesRemainder S = sInf (Set.range fun γ : Set.Iio lam ↦ Ordinal.sumIco γ.1 lam S) := by
  rfl

/-- The set $T(\mathcal{S})$ of all ordinal sums $\sum_{i < \lambda} \alpha_{\varphi(i)}$ as
$\varphi : \lambda \to \lambda$ ranges over bijections. -/
def bijectiveSums {lam : Ordinal.{u}} (S : Set.Iio lam → Ordinal.{u}) : Set Ordinal.{u} :=
  { x : Ordinal.{u} |
    ∃ φ : Set.Iio lam → Set.Iio lam, Function.Bijective φ ∧ x = Ordinal.sumIio lam (S ∘ φ) }

/-- Unfolding identity for `bijectiveSums`. -/
theorem bijectiveSums_def {lam : Ordinal.{u}} (S : Set.Iio lam → Ordinal.{u}) :
    bijectiveSums S =
      { x : Ordinal.{u} |
        ∃ φ : Set.Iio lam → Set.Iio lam,
          Function.Bijective φ ∧ x = Ordinal.sumIio lam (S ∘ φ) } := by
  rfl

@[simp]
theorem mem_bijectiveSums_iff {lam : Ordinal.{u}} {S : Set.Iio lam → Ordinal.{u}}
    {x : Ordinal.{u}} :
    x ∈ bijectiveSums S ↔
      ∃ φ : Set.Iio lam → Set.Iio lam, Function.Bijective φ ∧ x = Ordinal.sumIio lam (S ∘ φ) := by
  rfl

/-- The set $T'(\mathcal{S})$ of all ordinal sums $\sum_{i < \lambda} \alpha_{\varphi(i)}$ as
$\varphi : \lambda \to \lambda$ ranges over injections. -/
def injectiveSums {lam : Ordinal.{u}} (S : Set.Iio lam → Ordinal.{u}) : Set Ordinal.{u} :=
  { x : Ordinal.{u} |
    ∃ φ : Set.Iio lam → Set.Iio lam, Function.Injective φ ∧ x = Ordinal.sumIio lam (S ∘ φ) }

/-- Unfolding identity for `injectiveSums`. -/
theorem injectiveSums_def {lam : Ordinal.{u}} (S : Set.Iio lam → Ordinal.{u}) :
    injectiveSums S =
      { x : Ordinal.{u} |
        ∃ φ : Set.Iio lam → Set.Iio lam,
          Function.Injective φ ∧ x = Ordinal.sumIio lam (S ∘ φ) } := by
  rfl

@[simp]
theorem mem_injectiveSums_iff {lam : Ordinal.{u}} {S : Set.Iio lam → Ordinal.{u}}
    {x : Ordinal.{u}} :
    x ∈ injectiveSums S ↔
      ∃ φ : Set.Iio lam → Set.Iio lam, Function.Injective φ ∧ x = Ordinal.sumIio lam (S ∘ φ) := by
  rfl

/-- The set $T''(\mathcal{S})$ of all ordinal sums $\sum_{i < \lambda} \alpha_{\varphi(i)}$ as
$\varphi : \lambda \to \lambda$ ranges over arbitrary maps. -/
def arbitrarySums {lam : Ordinal.{u}} (S : Set.Iio lam → Ordinal.{u}) : Set Ordinal.{u} :=
  { x : Ordinal.{u} | ∃ φ : Set.Iio lam → Set.Iio lam, x = Ordinal.sumIio lam (S ∘ φ) }

/-- Unfolding identity for `arbitrarySums`. -/
theorem arbitrarySums_def {lam : Ordinal.{u}} (S : Set.Iio lam → Ordinal.{u}) :
    arbitrarySums S =
      { x : Ordinal.{u} | ∃ φ : Set.Iio lam → Set.Iio lam, x = Ordinal.sumIio lam (S ∘ φ) } := by
  rfl

@[simp]
theorem mem_arbitrarySums_iff {lam : Ordinal.{u}} {S : Set.Iio lam → Ordinal.{u}}
    {x : Ordinal.{u}} :
    x ∈ arbitrarySums S ↔ ∃ φ : Set.Iio lam → Set.Iio lam, x = Ordinal.sumIio lam (S ∘ φ) := by
  rfl

/-- The set $M(\mathcal{S})$ of remainders $\psi(\{\alpha_{\varphi(i)}\}_{i < \lambda})$ as
$\varphi : \lambda \to \lambda$ ranges over bijections. -/
def bijectiveRemainders {lam : Ordinal.{u}} (S : Set.Iio lam → Ordinal.{u}) : Set Ordinal.{u} :=
  { x : Ordinal.{u} |
    ∃ φ : Set.Iio lam → Set.Iio lam, Function.Bijective φ ∧ x = seriesRemainder (S ∘ φ) }

/-- Unfolding identity for `bijectiveRemainders`. -/
theorem bijectiveRemainders_def {lam : Ordinal.{u}} (S : Set.Iio lam → Ordinal.{u}) :
    bijectiveRemainders S =
      { x : Ordinal.{u} |
        ∃ φ : Set.Iio lam → Set.Iio lam,
          Function.Bijective φ ∧ x = seriesRemainder (S ∘ φ) } := by
  rfl

@[simp]
theorem mem_bijectiveRemainders_iff {lam : Ordinal.{u}} {S : Set.Iio lam → Ordinal.{u}}
    {x : Ordinal.{u}} :
    x ∈ bijectiveRemainders S ↔
      ∃ φ : Set.Iio lam → Set.Iio lam, Function.Bijective φ ∧ x = seriesRemainder (S ∘ φ) := by
  rfl

/-- The set $M'(\mathcal{S})$ of remainders $\psi(\{\alpha_{\varphi(i)}\}_{i < \lambda})$ as
$\varphi : \lambda \to \lambda$ ranges over injections. -/
def injectiveRemainders {lam : Ordinal.{u}} (S : Set.Iio lam → Ordinal.{u}) : Set Ordinal.{u} :=
  { x : Ordinal.{u} |
    ∃ φ : Set.Iio lam → Set.Iio lam, Function.Injective φ ∧ x = seriesRemainder (S ∘ φ) }

/-- Unfolding identity for `injectiveRemainders`. -/
theorem injectiveRemainders_def {lam : Ordinal.{u}} (S : Set.Iio lam → Ordinal.{u}) :
    injectiveRemainders S =
      { x : Ordinal.{u} |
        ∃ φ : Set.Iio lam → Set.Iio lam,
          Function.Injective φ ∧ x = seriesRemainder (S ∘ φ) } := by
  rfl

@[simp]
theorem mem_injectiveRemainders_iff {lam : Ordinal.{u}} {S : Set.Iio lam → Ordinal.{u}}
    {x : Ordinal.{u}} :
    x ∈ injectiveRemainders S ↔
      ∃ φ : Set.Iio lam → Set.Iio lam, Function.Injective φ ∧ x = seriesRemainder (S ∘ φ) := by
  rfl

end CoreDefinitions

section BasicProperties

/-- Inclusion $T(\mathcal{S}) \subseteq T'(\mathcal{S})$. -/
theorem bijectiveSums_subset_injectiveSums {lam : Ordinal.{u}} (S : Set.Iio lam → Ordinal.{u}) :
    bijectiveSums S ⊆ injectiveSums S := by
  rintro _ ⟨φ, hφ, rfl⟩
  exact ⟨φ, hφ.injective, rfl⟩

/-- Inclusion $T'(\mathcal{S}) \subseteq T''(\mathcal{S})$. -/
theorem injectiveSums_subset_arbitrarySums {lam : Ordinal.{u}} (S : Set.Iio lam → Ordinal.{u}) :
    injectiveSums S ⊆ arbitrarySums S := by
  rintro _ ⟨φ, _, rfl⟩
  exact ⟨φ, rfl⟩

/-- Inclusion $T(\mathcal{S}) \subseteq T''(\mathcal{S})$. -/
theorem bijectiveSums_subset_arbitrarySums {lam : Ordinal.{u}} (S : Set.Iio lam → Ordinal.{u}) :
    bijectiveSums S ⊆ arbitrarySums S :=
  (bijectiveSums_subset_injectiveSums S).trans (injectiveSums_subset_arbitrarySums S)

/-- Inclusion $M(\mathcal{S}) \subseteq M'(\mathcal{S})$. -/
theorem bijectiveRemainders_subset_injectiveRemainders {lam : Ordinal.{u}}
    (S : Set.Iio lam → Ordinal.{u}) :
    bijectiveRemainders S ⊆ injectiveRemainders S := by
  rintro _ ⟨φ, hφ, rfl⟩
  exact ⟨φ, hφ.injective, rfl⟩

/-- The unpermuted sum $\sum_{i < \lambda} \alpha_i$ belongs to $T(\mathcal{S})$. -/
theorem sumIio_mem_bijectiveSums {lam : Ordinal.{u}} (S : Set.Iio lam → Ordinal.{u}) :
    Ordinal.sumIio lam S ∈ bijectiveSums S :=
  ⟨id, Function.bijective_id, rfl⟩

/-- The unpermuted remainder $\psi(\mathcal{S})$ belongs to $M(\mathcal{S})$. -/
theorem seriesRemainder_mem_bijectiveRemainders {lam : Ordinal.{u}}
    (S : Set.Iio lam → Ordinal.{u}) :
    seriesRemainder S ∈ bijectiveRemainders S :=
  ⟨id, Function.bijective_id, rfl⟩

/-- Pointwise congruence for `seriesRemainder`. -/
theorem seriesRemainder_congr {lam : Ordinal.{u}} {S₁ S₂ : Set.Iio lam → Ordinal.{u}}
    (h : ∀ i, S₁ i = S₂ i) : seriesRemainder S₁ = seriesRemainder S₂ := by
  have heq : S₁ = S₂ := funext h
  rw [heq]

/-- Every tail sum $\sum_{\gamma \le i < \lambda} \alpha_i$ ($\gamma < \lambda$) bounds
`seriesRemainder S` from above. -/
theorem seriesRemainder_le_sumIco {lam : Ordinal.{u}} (S : Set.Iio lam → Ordinal.{u})
    (γ : Set.Iio lam) :
    seriesRemainder S ≤ Ordinal.sumIco γ.1 lam S :=
  csInf_le (OrderBot.bddBelow _) ⟨γ, rfl⟩

/-- For any positive ordinal `0 < lam`, `seriesRemainder S` is attained at some cutoff
`γ < lam`. -/
theorem exists_sumIco_eq_seriesRemainder {lam : Ordinal.{u}} (hpos : 0 < lam)
    (S : Set.Iio lam → Ordinal.{u}) :
    ∃ γ : Set.Iio lam, Ordinal.sumIco γ.1 lam S = seriesRemainder S := by
  have _ : Nonempty (Set.Iio lam) := ⟨⟨0, Set.mem_Iio.mpr hpos⟩⟩
  exact csInf_mem (Set.range_nonempty _)

/-- Once `Ordinal.sumIco γ₀.1 lam S = seriesRemainder S`, every larger cutoff `γ` with
`γ₀.1 ≤ γ.1 < lam` also satisfies `Ordinal.sumIco γ.1 lam S = seriesRemainder S`. -/
theorem sumIco_eq_seriesRemainder_of_ge {lam : Ordinal.{u}} (S : Set.Iio lam → Ordinal.{u})
    {γ₀ γ : Set.Iio lam} (hγ₀ : Ordinal.sumIco γ₀.1 lam S = seriesRemainder S)
    (hle : γ₀.1 ≤ γ.1) :
    Ordinal.sumIco γ.1 lam S = seriesRemainder S :=
  le_antisymm ((Ordinal.sumIco_antitone hle S).trans_eq hγ₀) (seriesRemainder_le_sumIco S γ)

/-- Sierpiński's rearrangement theorem in the Section 2 notation: $T(\mathcal{S})$ is finite
whenever $\lambda = \omega$. -/
theorem finite_bijectiveSums_omega0 (S : Set.Iio (ω : Ordinal.{u}) → Ordinal.{u}) :
    (bijectiveSums S).Finite :=
  PaperLib.Ordinal.finite_sumIio_omega0_bijective S

end BasicProperties

section OmegaRemainders

/-- The remainder $\inf_{m \in \mathbb{N}} \sum_{n \in \mathbb{N}} \alpha(m + n)$ of an
$\mathbb{N}$-indexed ordinal series $\alpha : \mathbb{N} \to \mathrm{Ordinal}$. -/
def natRemainder (α : ℕ → Ordinal.{u}) : Ordinal.{u} :=
  sInf (Set.range fun m : ℕ ↦ Ordinal.iSum fun n : ℕ ↦ α (m + n))

/-- Unfolding identity for `natRemainder`. -/
theorem natRemainder_def (α : ℕ → Ordinal.{u}) :
    natRemainder α = sInf (Set.range fun m : ℕ ↦ Ordinal.iSum fun n : ℕ ↦ α (m + n)) := by
  rfl

/-- Pointwise congruence for `natRemainder`. -/
theorem natRemainder_congr {α₁ α₂ : ℕ → Ordinal.{u}} (h : ∀ n, α₁ n = α₂ n) :
    natRemainder α₁ = natRemainder α₂ := by
  rw [funext h]

/-- Every tail sum $\sum_{n \in \mathbb{N}} \alpha(m + n)$ bounds `natRemainder α` from above. -/
theorem natRemainder_le_tail (α : ℕ → Ordinal.{u}) (m : ℕ) :
    natRemainder α ≤ Ordinal.iSum fun n : ℕ ↦ α (m + n) :=
  csInf_le (OrderBot.bddBelow _) ⟨m, rfl⟩

/-- `natRemainder α` is attained at some finite cutoff `m : ℕ`. -/
theorem exists_tail_eq_natRemainder (α : ℕ → Ordinal.{u}) :
    ∃ m : ℕ, (Ordinal.iSum fun n : ℕ ↦ α (m + n)) = natRemainder α :=
  csInf_mem (Set.range_nonempty _)

/-- Once a tail sum equals `natRemainder α` at `m₀`, it equals `natRemainder α` for all
`m ≥ m₀`. -/
theorem tail_eq_natRemainder_of_ge (α : ℕ → Ordinal.{u}) {m₀ m : ℕ}
    (hm₀ : (Ordinal.iSum fun n : ℕ ↦ α (m₀ + n)) = natRemainder α) (hle : m₀ ≤ m) :
    (Ordinal.iSum fun n : ℕ ↦ α (m + n)) = natRemainder α :=
  le_antisymm ((PaperLib.Ordinal.iSum_nat_tail_antitone α hle).trans_eq hm₀)
    (natRemainder_le_tail α m)

/-- Every $\mathbb{N}$-indexed ordinal sum decomposes as a finite prefix sum plus `natRemainder`. -/
theorem exists_finPrefix_add_natRemainder (α : ℕ → Ordinal.{u}) :
    ∃ m : ℕ, Ordinal.iSum α = Ordinal.iSum (fun k : Fin m ↦ α k.1) + natRemainder α := by
  obtain ⟨m, hm⟩ := exists_tail_eq_natRemainder α
  exact ⟨m, by rw [PaperLib.Ordinal.iSum_nat_split α m, hm]⟩

/-- Shifting an $\mathbb{N}$-indexed series by any finite offset `k : ℕ` preserves
`natRemainder`. -/
@[simp]
theorem natRemainder_shift (α : ℕ → Ordinal.{u}) (k : ℕ) :
    natRemainder (fun n : ℕ ↦ α (k + n)) = natRemainder α := by
  apply le_antisymm
  · obtain ⟨m₀, hm₀⟩ := exists_tail_eq_natRemainder α
    have h1 : natRemainder (fun n : ℕ ↦ α (k + n)) ≤
        Ordinal.iSum (fun n : ℕ ↦ α (k + (m₀ + n))) :=
      natRemainder_le_tail (fun n : ℕ ↦ α (k + n)) m₀
    have h2 : (Ordinal.iSum fun n : ℕ ↦ α (k + (m₀ + n))) =
        Ordinal.iSum (fun n : ℕ ↦ α ((k + m₀) + n)) :=
      Ordinal.iSum_congr_fun fun n ↦ congrArg α (Nat.add_assoc k m₀ n).symm
    have h3 : (Ordinal.iSum fun n : ℕ ↦ α ((k + m₀) + n)) ≤
        Ordinal.iSum (fun n : ℕ ↦ α (m₀ + n)) :=
      PaperLib.Ordinal.iSum_nat_tail_antitone α (Nat.le_add_left m₀ k)
    exact h1.trans (h2.trans_le (h3.trans_eq hm₀))
  · obtain ⟨m, hm⟩ := exists_tail_eq_natRemainder (fun n : ℕ ↦ α (k + n))
    have h1 : natRemainder α ≤ Ordinal.iSum (fun n : ℕ ↦ α ((k + m) + n)) :=
      natRemainder_le_tail α (k + m)
    have h2 : (Ordinal.iSum fun n : ℕ ↦ α ((k + m) + n)) =
        Ordinal.iSum (fun n : ℕ ↦ α (k + (m + n))) :=
      Ordinal.iSum_congr_fun fun n ↦ congrArg α (Nat.add_assoc k m n)
    exact h1.trans_eq (h2.trans hm)

private lemma sumIco_natCast_omega0 (S : Set.Iio (ω : Ordinal.{u}) → Ordinal.{u}) (m : ℕ) :
    Ordinal.sumIco (m : Ordinal.{u}) ω S =
      Ordinal.iSum fun n : ℕ ↦
        S ⟨(m + n : ℕ), Set.mem_Iio.mpr (Ordinal.natCast_lt_omega0 _)⟩ := by
  rw [Ordinal.sumIco_eq_sumIio_sub]
  have hsub : (ω : Ordinal.{u}) - m = ω :=
    Ordinal.sub_eq_of_add_eq (Ordinal.add_of_omega0_le (Ordinal.natCast_lt_omega0 m) le_rfl)
  rw [Ordinal.sumIio_congr hsub
      (f₂ := fun j ↦ S ⟨(m : Ordinal.{u}) + j.1, Set.mem_Iio.mpr (by
        have hj : j.1 < ω := Set.mem_Iio.mp j.2
        have hlt := (add_lt_add_iff_left (m : Ordinal.{u})).mpr hj
        rwa [Ordinal.add_of_omega0_le (Ordinal.natCast_lt_omega0 m) le_rfl] at hlt)⟩)
      (fun _ _ _ ↦ rfl),
    Ordinal.sumIio_omega0]
  refine Ordinal.iSum_congr_fun fun n ↦ congrArg S (Subtype.ext ?_)
  exact (Nat.cast_add m n).symm

/-- Bridge from `seriesRemainder` at $\lambda = \omega$ to `natRemainder`. -/
theorem seriesRemainder_omega0_eq (S : Set.Iio (ω : Ordinal.{u}) → Ordinal.{u}) :
    seriesRemainder S =
      natRemainder fun n : ℕ ↦ S ⟨n, Set.mem_Iio.mpr (Ordinal.natCast_lt_omega0 n)⟩ := by
  rw [seriesRemainder_def, natRemainder_def]
  congr 1
  ext x
  constructor
  · rintro ⟨γ, rfl⟩
    obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp (Set.mem_Iio.mp γ.2)
    refine ⟨m, ?_⟩
    dsimp only
    rw [hm, sumIco_natCast_omega0]
  · rintro ⟨m, rfl⟩
    exact ⟨⟨m, Set.mem_Iio.mpr (Ordinal.natCast_lt_omega0 m)⟩, sumIco_natCast_omega0 S m⟩

/-- Every natural number `n` is strictly less than `ω * 2`. -/
theorem natCast_lt_omega0_mul_two (n : ℕ) :
    (n : Ordinal.{u}) < ω * 2 :=
  (Ordinal.natCast_lt_omega0 n).trans_le (Ordinal.mul_two ω ▸ le_self_add)

/-- For every natural number `n`, `ω + n < ω * 2`. -/
theorem add_natCast_lt_omega0_mul_two (n : ℕ) :
    (ω : Ordinal.{u}) + n < ω * 2 := by
  rw [Ordinal.mul_two]
  exact (add_lt_add_iff_left ω).mpr (Ordinal.natCast_lt_omega0 n)

private lemma sumIco_omega0_add_natCast (S : Set.Iio (ω * 2 : Ordinal.{u}) → Ordinal.{u})
    (m : ℕ) :
    Ordinal.sumIco (ω + m) (ω * 2) S =
      Ordinal.iSum fun n : ℕ ↦
        S ⟨ω + (m + n : ℕ), Set.mem_Iio.mpr (add_natCast_lt_omega0_mul_two (m + n))⟩ := by
  rw [Ordinal.sumIco_eq_sumIio_sub]
  have hsub : (ω * 2 : Ordinal.{u}) - (ω + m) = ω := by
    apply Ordinal.sub_eq_of_add_eq
    rw [add_assoc, Ordinal.add_of_omega0_le (Ordinal.natCast_lt_omega0 m) le_rfl,
      ← Ordinal.mul_two]
  rw [Ordinal.sumIio_congr hsub
      (f₂ := fun j ↦ S ⟨(ω + m) + j.1, Set.mem_Iio.mpr (by
        have hj : j.1 < (ω * 2 : Ordinal.{u}) - (ω + m) := by
          rw [hsub]; exact Set.mem_Iio.mp j.2
        exact Ordinal.lt_sub.mp hj)⟩)
      (fun _ _ _ ↦ rfl),
    Ordinal.sumIio_omega0]
  refine Ordinal.iSum_congr_fun fun n ↦ congrArg S (Subtype.ext ?_)
  change (ω + (m : Ordinal.{u})) + (n : Ordinal.{u}) = ω + ((m + n : ℕ) : Ordinal.{u})
  rw [add_assoc, Nat.cast_add]

/-- Bridge from `seriesRemainder` at $\lambda = \omega \cdot 2$ to `natRemainder` on the upper
$\omega$-half $[\omega, \omega \cdot 2)$. -/
theorem seriesRemainder_omega0_mul_two_eq
    (S : Set.Iio (ω * 2 : Ordinal.{u}) → Ordinal.{u}) :
    seriesRemainder S =
      natRemainder fun n : ℕ ↦
        S ⟨ω + n, Set.mem_Iio.mpr (add_natCast_lt_omega0_mul_two n)⟩ := by
  apply le_antisymm
  · obtain ⟨m, hm⟩ := exists_tail_eq_natRemainder fun n : ℕ ↦
      S ⟨ω + n, Set.mem_Iio.mpr (add_natCast_lt_omega0_mul_two n)⟩
    have h1 := seriesRemainder_le_sumIco S
      ⟨ω + m, Set.mem_Iio.mpr (add_natCast_lt_omega0_mul_two m)⟩
    exact h1.trans_eq ((sumIco_omega0_add_natCast S m).trans hm)
  · obtain ⟨γ, hγ⟩ := exists_sumIco_eq_seriesRemainder
      (lt_of_lt_of_le Ordinal.omega0_pos (Ordinal.mul_two ω ▸ le_self_add)) S
    by_cases hlt : γ.1 < ω
    · have h1 : natRemainder (fun n : ℕ ↦
          S ⟨ω + n, Set.mem_Iio.mpr (add_natCast_lt_omega0_mul_two n)⟩) ≤
          Ordinal.sumIco (ω + (0 : ℕ)) (ω * 2) S := by
        rw [sumIco_omega0_add_natCast]
        exact natRemainder_le_tail _ 0
      have h2 : Ordinal.sumIco (ω + (0 : ℕ)) (ω * 2) S ≤ Ordinal.sumIco γ.1 (ω * 2) S :=
        Ordinal.sumIco_antitone (by simpa using hlt.le) S
      exact (h1.trans h2).trans_eq hγ
    · have hge : ω ≤ γ.1 := not_lt.mp hlt
      have hsub_lt : γ.1 - ω < ω := by
        have hlt2 : ω + (γ.1 - ω) < ω + ω := by
          rw [Ordinal.add_sub_cancel_of_le hge, ← Ordinal.mul_two]
          exact Set.mem_Iio.mp γ.2
        exact (add_lt_add_iff_left ω).mp hlt2
      obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp hsub_lt
      have hγeq : γ.1 = ω + m := by
        rw [← hm, Ordinal.add_sub_cancel_of_le hge]
      have h1 : natRemainder (fun n : ℕ ↦
          S ⟨ω + n, Set.mem_Iio.mpr (add_natCast_lt_omega0_mul_two n)⟩) ≤
          Ordinal.sumIco (ω + m) (ω * 2) S := by
        rw [sumIco_omega0_add_natCast]
        exact natRemainder_le_tail _ m
      rwa [← hγeq, hγ] at h1

/-- Exact subset-supremum characterization of `natRemainder`: if every term of
$\alpha : \mathbb{N} \to \mathrm{Ordinal}$ belongs to `C`, then `natRemainder α` equals `sSup X`
for a subset `X ⊆ (· * ω) '' C`. -/
theorem natRemainder_mem_sSup_mul_omega0 {C : Set Ordinal.{u}} {α : ℕ → Ordinal.{u}}
    (hα : ∀ n : ℕ, α n ∈ C) :
    natRemainder α ∈ { θ : Ordinal.{u} | ∃ X ⊆ (· * ω) '' C, θ = sSup X } := by
  obtain ⟨m₀, hm₀⟩ := exists_tail_eq_natRemainder α
  let β : ℕ → Ordinal.{u} := fun n ↦ α (m₀ + n)
  have hβ_tail : ∀ k : ℕ, (Ordinal.iSum fun n : ℕ ↦ β (k + n)) = natRemainder α := fun k ↦ by
    have hshift : (Ordinal.iSum fun n : ℕ ↦ β (k + n)) =
        Ordinal.iSum (fun n : ℕ ↦ α ((m₀ + k) + n)) :=
      Ordinal.iSum_congr_fun fun n ↦ congrArg α (Nat.add_assoc m₀ k n).symm
    rw [hshift]
    exact tail_eq_natRemainder_of_ge α hm₀ (Nat.le_add_right m₀ k)
  let D : Set ℕ := { i : ℕ | { j : ℕ | β i ≤ β j }.Finite }
  have hD : D.Finite := by
    by_cases hne : D.Nonempty
    · obtain ⟨i₀, hi₀D, hi₀Eq⟩ := csInf_mem (hne.image β)
      refine hi₀D.subset fun j hjD ↦ ?_
      have hjmem : β j ∈ β '' D := ⟨j, hjD, rfl⟩
      rw [hi₀Eq]
      exact csInf_le (OrderBot.bddBelow _) hjmem
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact Set.finite_empty
  classical
  let k₀ : ℕ := (hD.toFinset.sup id) + 1
  have hk₀ : ∀ i ∈ D, i < k₀ := fun i hi ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (hD.mem_toFinset.mpr hi))
  let γ : ℕ → Ordinal.{u} := fun n ↦ β (k₀ + n)
  have hγ_sum : Ordinal.iSum γ = natRemainder α := hβ_tail k₀
  let X : Set Ordinal.{u} := Set.range fun n : ℕ ↦ γ n * ω
  have hX_sub : X ⊆ (· * ω) '' C := by
    rintro _ ⟨n, rfl⟩
    exact ⟨γ n, hα (m₀ + (k₀ + n)), rfl⟩
  have _ : Small.{u} X := small_range _
  have hbddX : BddAbove X := Ordinal.bddAbove_of_small
  refine ⟨X, hX_sub, le_antisymm ?_ ?_⟩
  · rw [← hγ_sum]
    by_cases hsup0 : sSup X = 0
    · rw [hsup0, le_zero_iff, Ordinal.iSum_eq_zero_iff]
      intro n
      have hle0 : γ n * ω ≤ 0 := (le_csSup hbddX ⟨n, rfl⟩).trans_eq hsup0
      exact (mul_eq_zero.mp (le_antisymm hle0 zero_le)).resolve_right Ordinal.omega0_ne_zero
    · have hpos : 0 < sSup X := pos_iff_ne_zero.mpr hsup0
      have hP : Ordinal.IsPrincipal (· + ·) (sSup X) := by
        refine Ordinal.IsPrincipal.sSup ?_
        rintro _ ⟨n, rfl⟩
        exact Ordinal.isPrincipal_add_mul_of_isPrincipal_add (γ n)
          (ne_of_gt Ordinal.one_lt_omega0) Ordinal.isPrincipal_add_omega0
      refine PaperLib.Ordinal.iSum_nat_le_of_isPrincipal_add hP fun n ↦ ?_
      by_cases hγ0 : γ n = 0
      · rwa [hγ0]
      · have hγpos : 0 < γ n := pos_iff_ne_zero.mpr hγ0
        have hlt : γ n < γ n * ω := by
          simpa using (Ordinal.isNormal_mul_right hγpos).strictMono Ordinal.one_lt_omega0
        exact lt_of_lt_of_le hlt (le_csSup hbddX ⟨n, rfl⟩)
  · apply csSup_le'
    rintro _ ⟨n, rfl⟩
    rw [← hγ_sum]
    refine PaperLib.Ordinal.mul_omega0_le_iSum_nat fun m ↦ ?_
    have hnot : k₀ + n ∉ D := fun hmem ↦ Nat.not_lt.mpr (Nat.le_add_right k₀ n) (hk₀ _ hmem)
    have hinf : { j : ℕ | γ n ≤ β j }.Infinite := hnot
    obtain ⟨j, hjle, hjnot⟩ := (hinf.sdiff (Set.finite_lt_nat (k₀ + m))).nonempty
    have hjm : k₀ + m ≤ j := Nat.not_lt.mp hjnot
    refine ⟨j - k₀, by omega, ?_⟩
    have hadd : k₀ + (j - k₀) = j := by omega
    change γ n ≤ β (k₀ + (j - k₀))
    rwa [hadd]

/-- For any countable set `C : Set Ordinal.{u}`, the set of finite sums of elements of `C`
is countable. -/
theorem countable_finSums_of_countable {C : Set Ordinal.{u}} (hC : C.Countable) :
    { β : Ordinal.{u} |
      ∃ (m : ℕ) (g : Fin m → Ordinal.{u}), (∀ k, g k ∈ C) ∧ β = Ordinal.iSum g }.Countable := by
  have _ : Countable C := hC.to_subtype
  let S : ℕ → Set Ordinal.{u} :=
    fun m ↦ Set.range fun g : Fin m → C ↦ Ordinal.iSum fun k ↦ (g k).1
  have hS : (⋃ m : ℕ, S m).Countable :=
    Set.countable_iUnion fun m ↦ Set.countable_range _
  refine hS.mono ?_
  rintro _ ⟨m, g, hg, rfl⟩
  exact Set.mem_iUnion.mpr ⟨m, fun k ↦ ⟨g k, hg k⟩, rfl⟩

end OmegaRemainders

end Papers.arxiv_2201_07345
