module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipak K. Bhunia, Cristina
   Fernández-Córdoba, Mercè Villanueva, "Construction and Linearity of Z_pZ_{p^2}-Linear
   Generalized Hadamard Codes", arXiv:2203.15657 (v1), https://arxiv.org/abs/2203.15657.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_15657.Examples
public import Papers.arxiv_2203_15657.TernaryRank
public import Papers.arxiv_2203_15657.ZpSqTernaryRank

import Mathlib.Tactic.NormNum

/-!
# Complete Table 1 Verification for $p = 3$ and $2 \le t \le 8$ (`arXiv:2203.15657v1`)

This module completes the formal verification of Section 6 and Table 1 of `arXiv:2203.15657v1`
(`main.tex:580-633`) for all generalized Hadamard codes over $\mathbb{Z}_3$ of length $3^t$
with $2 \le t \le 8$:

1. **All 16 non-linear $\mathbb{Z}_3\mathbb{Z}_9$-linear GH codes $H_3^{t_1, t_2}$**
   (`table1_ternary_ranks`): type $(\alpha_1, \alpha_2; t_1, t_2)$, GH property, non-linearity,
   and exact $(r, k)$ pairs for $2 \le t \le 8$.
2. **All 7 Sylvester $\mathbb{Z}_3$-linear GH codes** (`table1_sylvester_linear_codes`):
   type $(3^t, 0; 0, t + 1)$, GH property, $\mathbb{F}_3$-linearity, and $(r, k) = (t + 1, t + 1)$.
3. **All 19 $\mathbb{Z}_9$-linear GH codes** (`table1_z9_codes`):
   type $(0, 3^{t - 1}; t_1, t_2)$, GH property, and exact $(r, k)$ pairs for $2 \le t \le 8$.
4. **Full Table 1 non-equivalence** (`table1_non_equiv_all`): permutation and monomial
   non-equivalence between every non-linear $H_3^{t_1, t_2}$ and every Sylvester or
   $\mathbb{Z}_9$-linear GH code of the same length $3^t$ ($2 \le t \le 8$), complementing the
   pairwise non-equivalence of the non-linear codes (`ghLinearCode_not_permEquiv_of_ne`,
   `ghLinearCode_not_monomialEquiv_of_ne`).
-/

public section

namespace Papers.arxiv_2203_15657

section Table1Verification

private lemma table1_gh_entry (t₁ t₂ a₁ a₂ r k : ℕ)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (ha₁ : 3 ^ (t₁ + t₂ - 1) = a₁)
    (ha₂ : 3 ^ (2 * t₁ + t₂ - 2) - 3 ^ (t₁ + t₂ - 2) = a₂)
    (hr : t₁ + t₂ + Nat.choose (t₁ + 1) 2 + Nat.choose (t₁ + 2) 3 = r)
    (hk : t₁ + t₂ = k) :
    alpha1 3 t₁ t₂ = a₁ ∧ alpha2 3 t₁ t₂ = a₂ ∧
      IsZpZp2AdditiveGHCodeOfType 3 (alpha1 3 t₁ t₂) (alpha2 3 t₁ t₂) t₁ t₂
        (ghAdditiveCode 3 t₁ t₂) ∧
      ¬ Coding.IsLinearCode (ZMod 3) (ghLinearCode 3 t₁ t₂) ∧
      Coding.codeRank (ZMod 3) (ghLinearCode 3 t₁ t₂) = r ∧
      Coding.codeKernelDim 3 (ghLinearCode 3 t₁ t₂) = k :=
  ⟨(alpha1_def 3 t₁ t₂).trans ha₁,
    (alpha2_eq_sub 3 t₁ t₂ (by decide) ht₁ ht₂).trans ha₂,
    isZpZp2AdditiveGHCodeOfType_ghAdditiveCode t₁ t₂ ht₁ ht₂,
    not_isLinearCode_ghLinearCode 3 (by decide) t₁ t₂ ht₁ ht₂,
    (codeRank_ghLinearCode_ternary t₁ t₂ ht₁ ht₂).trans hr,
    (codeKernelDim_ghLinearCode 3 (by decide) t₁ t₂ ht₁ ht₂).trans hk⟩

private lemma table1_sylvester_entry (t : ℕ) (ht : 1 ≤ t) :
    IsZpZp2AdditiveGHCodeOfType 3 (3 ^ t) 0 0 (t + 1) (sylvesterAdditiveCode 3 t) ∧
      Coding.IsLinearCode (ZMod 3) (sylvesterLinearCode 3 t) ∧
      Coding.codeRank (ZMod 3) (sylvesterLinearCode 3 t) = t + 1 ∧
      Coding.codeKernelDim 3 (sylvesterLinearCode 3 t) = t + 1 :=
  ⟨isZpZp2AdditiveGHCodeOfType_sylvesterAdditiveCode 3 t ht,
    isLinearCode_sylvesterLinearCode 3 t,
    codeRank_sylvesterLinearCode 3 t,
    codeKernelDim_sylvesterLinearCode 3 t⟩

private lemma table1_z9_entry_one (t₂ a₂ r k : ℕ)
    (ha₂ : 3 ^ (2 * 1 + t₂ - 2) = a₂) (hr : t₂ + 2 = r) (hk : t₂ + 2 = k) :
    zpSqAlpha2 3 1 t₂ = a₂ ∧
      IsZpZp2AdditiveGHCodeOfType 3 0 (zpSqAlpha2 3 1 t₂) 1 t₂
        (zpSqAdditiveGHCode 3 1 t₂ le_rfl) ∧
      Coding.IsLinearCode (ZMod 3) (zpSqLinearGHCode 3 1 t₂ le_rfl) ∧
      Coding.codeRank (ZMod 3) (zpSqLinearGHCode 3 1 t₂ le_rfl) = r ∧
      Coding.codeKernelDim 3 (zpSqLinearGHCode 3 1 t₂ le_rfl) = k :=
  ⟨(zpSqAlpha2_def 3 1 t₂).trans ha₂,
    isZpZp2AdditiveGHCodeOfType_zpSqAdditiveGHCode 3 1 t₂ le_rfl,
    isLinearCode_zpSqLinearGHCode_one 3 t₂,
    (codeRank_zpSqLinearGHCode_one 3 t₂).trans hr,
    (codeKernelDim_zpSqLinearGHCode_one 3 t₂).trans hk⟩

private lemma table1_z9_entry_ge_two (t₁ t₂ a₂ r k : ℕ) (ht₁ : 2 ≤ t₁)
    (ha₂ : 3 ^ (2 * t₁ + t₂ - 2) = a₂)
    (hr : t₁ + t₂ + 1 + Nat.choose t₁ 2 + Nat.choose (t₁ + 1) 3 = r)
    (hk : t₁ + t₂ = k) :
    zpSqAlpha2 3 t₁ t₂ = a₂ ∧
      IsZpZp2AdditiveGHCodeOfType 3 0 (zpSqAlpha2 3 t₁ t₂) t₁ t₂
        (zpSqAdditiveGHCode 3 t₁ t₂ (by omega)) ∧
      Coding.codeRank (ZMod 3) (zpSqLinearGHCode 3 t₁ t₂ (by omega)) = r ∧
      Coding.codeKernelDim 3 (zpSqLinearGHCode 3 t₁ t₂ (by omega)) = k :=
  ⟨(zpSqAlpha2_def 3 t₁ t₂).trans ha₂,
    isZpZp2AdditiveGHCodeOfType_zpSqAdditiveGHCode 3 t₁ t₂ (by omega),
    (codeRank_zpSqLinearGHCode_ternary t₁ t₂ ht₁).trans hr,
    (codeKernelDim_zpSqLinearGHCode 3 (by decide) t₁ t₂ ht₁).trans hk⟩

/-- If two codes have distinct $\mathbb{F}_p$-ranks, no monomial equivalence can map one to the
other. -/
theorem ne_monomialEquiv_of_codeRank_ne {p m n : ℕ} [Fact p.Prime]
    {C₁ : Set (Fin m → ZMod p)} {C₂ : Set (Fin n → ZMod p)}
    (hrank : Coding.codeRank (ZMod p) C₁ ≠ Coding.codeRank (ZMod p) C₂)
    (u : Fin m → (ZMod p)ˣ) (σ : Fin m ≃ Fin n) :
    TauCeti.monomialEquiv u σ '' C₁ ≠ C₂ := by
  intro h
  have := congrArg (Coding.codeRank (ZMod p)) h
  rw [Coding.codeRank_image_monomialEquiv] at this
  exact hrank this

private lemma ne_both_of_kernelDim_ne {m n : ℕ}
    {C₁ : Set (Fin m → ZMod 3)} {C₂ : Set (Fin n → ZMod 3)}
    (hdim : Coding.codeKernelDim 3 C₁ ≠ Coding.codeKernelDim 3 C₂) :
    (∀ σ : Fin m ≃ Fin n, LinearEquiv.funCongrLeft (ZMod 3) (ZMod 3) σ.symm '' C₁ ≠ C₂) ∧
      (∀ (u : Fin m → (ZMod 3)ˣ) (σ : Fin m ≃ Fin n), TauCeti.monomialEquiv u σ '' C₁ ≠ C₂) :=
  ⟨fun σ ↦ ne_perm_of_codeKernelDim_ne hdim σ,
    fun u σ ↦ ne_monomialEquiv_of_codeKernelDim_ne hdim u σ⟩

private lemma ne_both_of_rank_ne {m n : ℕ}
    {C₁ : Set (Fin m → ZMod 3)} {C₂ : Set (Fin n → ZMod 3)}
    (hrank : Coding.codeRank (ZMod 3) C₁ ≠ Coding.codeRank (ZMod 3) C₂) :
    (∀ σ : Fin m ≃ Fin n, LinearEquiv.funCongrLeft (ZMod 3) (ZMod 3) σ.symm '' C₁ ≠ C₂) ∧
      (∀ (u : Fin m → (ZMod 3)ˣ) (σ : Fin m ≃ Fin n), TauCeti.monomialEquiv u σ '' C₁ ≠ C₂) :=
  ⟨fun σ ↦ ne_perm_of_codeRank_ne hrank σ,
    fun u σ ↦ ne_monomialEquiv_of_codeRank_ne hrank u σ⟩

/-- Complete Table 1 verification for all 16 non-linear $\mathbb{Z}_3\mathbb{Z}_9$-linear GH
codes $H_3^{t_1, t_2}$ (`2 ≤ t ≤ 8`, `arXiv:2203.15657v1`, Section 6, `main.tex:588-633`): exact
parameters $(\alpha_1, \alpha_2)$, generalized Hadamard type, non-linearity, exact
$\mathbb{F}_3$-rank $r$, and kernel dimension $k$. -/
theorem table1_ternary_ranks :
    -- t = 2: (3, 2; 1, 1), (r, k) = (4, 2)
    (alpha1 3 1 1 = 3 ∧ alpha2 3 1 1 = 2 ∧
      IsZpZp2AdditiveGHCodeOfType 3 (alpha1 3 1 1) (alpha2 3 1 1) 1 1 (ghAdditiveCode 3 1 1) ∧
      ¬ Coding.IsLinearCode (ZMod 3) (ghLinearCode 3 1 1) ∧
      Coding.codeRank (ZMod 3) (ghLinearCode 3 1 1) = 4 ∧
      Coding.codeKernelDim 3 (ghLinearCode 3 1 1) = 2) ∧
    -- t = 3: (9, 6; 1, 2), (r, k) = (5, 3)
    (alpha1 3 1 2 = 9 ∧ alpha2 3 1 2 = 6 ∧
      IsZpZp2AdditiveGHCodeOfType 3 (alpha1 3 1 2) (alpha2 3 1 2) 1 2 (ghAdditiveCode 3 1 2) ∧
      ¬ Coding.IsLinearCode (ZMod 3) (ghLinearCode 3 1 2) ∧
      Coding.codeRank (ZMod 3) (ghLinearCode 3 1 2) = 5 ∧
      Coding.codeKernelDim 3 (ghLinearCode 3 1 2) = 3) ∧
    -- t = 4: (27, 18; 1, 3), (r, k) = (6, 4) and (9, 24; 2, 1), (r, k) = (10, 3)
    (alpha1 3 1 3 = 27 ∧ alpha2 3 1 3 = 18 ∧
      IsZpZp2AdditiveGHCodeOfType 3 (alpha1 3 1 3) (alpha2 3 1 3) 1 3 (ghAdditiveCode 3 1 3) ∧
      ¬ Coding.IsLinearCode (ZMod 3) (ghLinearCode 3 1 3) ∧
      Coding.codeRank (ZMod 3) (ghLinearCode 3 1 3) = 6 ∧
      Coding.codeKernelDim 3 (ghLinearCode 3 1 3) = 4) ∧
    (alpha1 3 2 1 = 9 ∧ alpha2 3 2 1 = 24 ∧
      IsZpZp2AdditiveGHCodeOfType 3 (alpha1 3 2 1) (alpha2 3 2 1) 2 1 (ghAdditiveCode 3 2 1) ∧
      ¬ Coding.IsLinearCode (ZMod 3) (ghLinearCode 3 2 1) ∧
      Coding.codeRank (ZMod 3) (ghLinearCode 3 2 1) = 10 ∧
      Coding.codeKernelDim 3 (ghLinearCode 3 2 1) = 3) ∧
    -- t = 5: (81, 54; 1, 4), (r, k) = (7, 5) and (27, 72; 2, 2), (r, k) = (11, 4)
    (alpha1 3 1 4 = 81 ∧ alpha2 3 1 4 = 54 ∧
      IsZpZp2AdditiveGHCodeOfType 3 (alpha1 3 1 4) (alpha2 3 1 4) 1 4 (ghAdditiveCode 3 1 4) ∧
      ¬ Coding.IsLinearCode (ZMod 3) (ghLinearCode 3 1 4) ∧
      Coding.codeRank (ZMod 3) (ghLinearCode 3 1 4) = 7 ∧
      Coding.codeKernelDim 3 (ghLinearCode 3 1 4) = 5) ∧
    (alpha1 3 2 2 = 27 ∧ alpha2 3 2 2 = 72 ∧
      IsZpZp2AdditiveGHCodeOfType 3 (alpha1 3 2 2) (alpha2 3 2 2) 2 2 (ghAdditiveCode 3 2 2) ∧
      ¬ Coding.IsLinearCode (ZMod 3) (ghLinearCode 3 2 2) ∧
      Coding.codeRank (ZMod 3) (ghLinearCode 3 2 2) = 11 ∧
      Coding.codeKernelDim 3 (ghLinearCode 3 2 2) = 4) ∧
    -- t = 6: (243, 162; 1, 5), (8, 6); (81, 216; 2, 3), (12, 5); (27, 234; 3, 1), (20, 4)
    (alpha1 3 1 5 = 243 ∧ alpha2 3 1 5 = 162 ∧
      IsZpZp2AdditiveGHCodeOfType 3 (alpha1 3 1 5) (alpha2 3 1 5) 1 5 (ghAdditiveCode 3 1 5) ∧
      ¬ Coding.IsLinearCode (ZMod 3) (ghLinearCode 3 1 5) ∧
      Coding.codeRank (ZMod 3) (ghLinearCode 3 1 5) = 8 ∧
      Coding.codeKernelDim 3 (ghLinearCode 3 1 5) = 6) ∧
    (alpha1 3 2 3 = 81 ∧ alpha2 3 2 3 = 216 ∧
      IsZpZp2AdditiveGHCodeOfType 3 (alpha1 3 2 3) (alpha2 3 2 3) 2 3 (ghAdditiveCode 3 2 3) ∧
      ¬ Coding.IsLinearCode (ZMod 3) (ghLinearCode 3 2 3) ∧
      Coding.codeRank (ZMod 3) (ghLinearCode 3 2 3) = 12 ∧
      Coding.codeKernelDim 3 (ghLinearCode 3 2 3) = 5) ∧
    (alpha1 3 3 1 = 27 ∧ alpha2 3 3 1 = 234 ∧
      IsZpZp2AdditiveGHCodeOfType 3 (alpha1 3 3 1) (alpha2 3 3 1) 3 1 (ghAdditiveCode 3 3 1) ∧
      ¬ Coding.IsLinearCode (ZMod 3) (ghLinearCode 3 3 1) ∧
      Coding.codeRank (ZMod 3) (ghLinearCode 3 3 1) = 20 ∧
      Coding.codeKernelDim 3 (ghLinearCode 3 3 1) = 4) ∧
    -- t = 7: (729, 486; 1, 6), (9, 7); (243, 648; 2, 4), (13, 6); (81, 702; 3, 2), (21, 5)
    (alpha1 3 1 6 = 729 ∧ alpha2 3 1 6 = 486 ∧
      IsZpZp2AdditiveGHCodeOfType 3 (alpha1 3 1 6) (alpha2 3 1 6) 1 6 (ghAdditiveCode 3 1 6) ∧
      ¬ Coding.IsLinearCode (ZMod 3) (ghLinearCode 3 1 6) ∧
      Coding.codeRank (ZMod 3) (ghLinearCode 3 1 6) = 9 ∧
      Coding.codeKernelDim 3 (ghLinearCode 3 1 6) = 7) ∧
    (alpha1 3 2 4 = 243 ∧ alpha2 3 2 4 = 648 ∧
      IsZpZp2AdditiveGHCodeOfType 3 (alpha1 3 2 4) (alpha2 3 2 4) 2 4 (ghAdditiveCode 3 2 4) ∧
      ¬ Coding.IsLinearCode (ZMod 3) (ghLinearCode 3 2 4) ∧
      Coding.codeRank (ZMod 3) (ghLinearCode 3 2 4) = 13 ∧
      Coding.codeKernelDim 3 (ghLinearCode 3 2 4) = 6) ∧
    (alpha1 3 3 2 = 81 ∧ alpha2 3 3 2 = 702 ∧
      IsZpZp2AdditiveGHCodeOfType 3 (alpha1 3 3 2) (alpha2 3 3 2) 3 2 (ghAdditiveCode 3 3 2) ∧
      ¬ Coding.IsLinearCode (ZMod 3) (ghLinearCode 3 3 2) ∧
      Coding.codeRank (ZMod 3) (ghLinearCode 3 3 2) = 21 ∧
      Coding.codeKernelDim 3 (ghLinearCode 3 3 2) = 5) ∧
    -- t = 8: (2187, 1458; 1, 7), (10, 8); (729, 1944; 2, 5), (14, 7);
    --        (243, 2106; 3, 3), (22, 6); (81, 2160; 4, 1), (35, 5)
    (alpha1 3 1 7 = 2187 ∧ alpha2 3 1 7 = 1458 ∧
      IsZpZp2AdditiveGHCodeOfType 3 (alpha1 3 1 7) (alpha2 3 1 7) 1 7 (ghAdditiveCode 3 1 7) ∧
      ¬ Coding.IsLinearCode (ZMod 3) (ghLinearCode 3 1 7) ∧
      Coding.codeRank (ZMod 3) (ghLinearCode 3 1 7) = 10 ∧
      Coding.codeKernelDim 3 (ghLinearCode 3 1 7) = 8) ∧
    (alpha1 3 2 5 = 729 ∧ alpha2 3 2 5 = 1944 ∧
      IsZpZp2AdditiveGHCodeOfType 3 (alpha1 3 2 5) (alpha2 3 2 5) 2 5 (ghAdditiveCode 3 2 5) ∧
      ¬ Coding.IsLinearCode (ZMod 3) (ghLinearCode 3 2 5) ∧
      Coding.codeRank (ZMod 3) (ghLinearCode 3 2 5) = 14 ∧
      Coding.codeKernelDim 3 (ghLinearCode 3 2 5) = 7) ∧
    (alpha1 3 3 3 = 243 ∧ alpha2 3 3 3 = 2106 ∧
      IsZpZp2AdditiveGHCodeOfType 3 (alpha1 3 3 3) (alpha2 3 3 3) 3 3 (ghAdditiveCode 3 3 3) ∧
      ¬ Coding.IsLinearCode (ZMod 3) (ghLinearCode 3 3 3) ∧
      Coding.codeRank (ZMod 3) (ghLinearCode 3 3 3) = 22 ∧
      Coding.codeKernelDim 3 (ghLinearCode 3 3 3) = 6) ∧
    (alpha1 3 4 1 = 81 ∧ alpha2 3 4 1 = 2160 ∧
      IsZpZp2AdditiveGHCodeOfType 3 (alpha1 3 4 1) (alpha2 3 4 1) 4 1 (ghAdditiveCode 3 4 1) ∧
      ¬ Coding.IsLinearCode (ZMod 3) (ghLinearCode 3 4 1) ∧
      Coding.codeRank (ZMod 3) (ghLinearCode 3 4 1) = 35 ∧
      Coding.codeKernelDim 3 (ghLinearCode 3 4 1) = 5) :=
  ⟨table1_gh_entry 1 1 3 2 4 2 le_rfl le_rfl (by decide) (by decide) (by decide) (by decide),
   table1_gh_entry 1 2 9 6 5 3 le_rfl (by decide) (by decide) (by decide) (by decide) (by decide),
   table1_gh_entry 1 3 27 18 6 4 le_rfl (by decide) (by decide) (by decide) (by decide) (by decide),
   table1_gh_entry 2 1 9 24 10 3 (by decide) le_rfl (by decide) (by decide) (by decide) (by decide),
   table1_gh_entry 1 4 81 54 7 5 le_rfl (by decide) (by decide) (by decide) (by decide) (by decide),
   table1_gh_entry 2 2 27 72 11 4 (by decide) (by decide) (by decide) (by decide) (by decide)
     (by decide),
   table1_gh_entry 1 5 243 162 8 6 le_rfl (by decide) (by decide) (by decide) (by decide)
     (by decide),
   table1_gh_entry 2 3 81 216 12 5 (by decide) (by decide) (by decide) (by decide) (by decide)
     (by decide),
   table1_gh_entry 3 1 27 234 20 4 (by decide) le_rfl (by decide) (by decide) (by decide)
     (by decide),
   table1_gh_entry 1 6 729 486 9 7 le_rfl (by decide) (by decide) (by decide) (by decide)
     (by decide),
   table1_gh_entry 2 4 243 648 13 6 (by decide) (by decide) (by decide) (by decide) (by decide)
     (by decide),
   table1_gh_entry 3 2 81 702 21 5 (by decide) (by decide) (by decide) (by decide) (by decide)
     (by decide),
   table1_gh_entry 1 7 2187 1458 10 8 le_rfl (by decide) (by decide) (by decide) (by decide)
     (by decide),
   table1_gh_entry 2 5 729 1944 14 7 (by decide) (by decide) (by decide) (by decide) (by decide)
     (by decide),
   table1_gh_entry 3 3 243 2106 22 6 (by decide) (by decide) (by decide) (by decide) (by decide)
     (by decide),
   table1_gh_entry 4 1 81 2160 35 5 (by decide) le_rfl (by decide) (by decide) (by decide)
     (by decide)⟩

/-- Table 1 verification for all 7 Sylvester linear generalized Hadamard codes of type
$(3^t, 0; 0, t + 1)$ (`2 ≤ t ≤ 8`, `arXiv:2203.15657v1`, Section 6, `main.tex:588-633`). -/
theorem table1_sylvester_linear_codes :
    (IsZpZp2AdditiveGHCodeOfType 3 9 0 0 3 (sylvesterAdditiveCode 3 2) ∧
      Coding.IsLinearCode (ZMod 3) (sylvesterLinearCode 3 2) ∧
      Coding.codeRank (ZMod 3) (sylvesterLinearCode 3 2) = 3 ∧
      Coding.codeKernelDim 3 (sylvesterLinearCode 3 2) = 3) ∧
    (IsZpZp2AdditiveGHCodeOfType 3 27 0 0 4 (sylvesterAdditiveCode 3 3) ∧
      Coding.IsLinearCode (ZMod 3) (sylvesterLinearCode 3 3) ∧
      Coding.codeRank (ZMod 3) (sylvesterLinearCode 3 3) = 4 ∧
      Coding.codeKernelDim 3 (sylvesterLinearCode 3 3) = 4) ∧
    (IsZpZp2AdditiveGHCodeOfType 3 81 0 0 5 (sylvesterAdditiveCode 3 4) ∧
      Coding.IsLinearCode (ZMod 3) (sylvesterLinearCode 3 4) ∧
      Coding.codeRank (ZMod 3) (sylvesterLinearCode 3 4) = 5 ∧
      Coding.codeKernelDim 3 (sylvesterLinearCode 3 4) = 5) ∧
    (IsZpZp2AdditiveGHCodeOfType 3 243 0 0 6 (sylvesterAdditiveCode 3 5) ∧
      Coding.IsLinearCode (ZMod 3) (sylvesterLinearCode 3 5) ∧
      Coding.codeRank (ZMod 3) (sylvesterLinearCode 3 5) = 6 ∧
      Coding.codeKernelDim 3 (sylvesterLinearCode 3 5) = 6) ∧
    (IsZpZp2AdditiveGHCodeOfType 3 729 0 0 7 (sylvesterAdditiveCode 3 6) ∧
      Coding.IsLinearCode (ZMod 3) (sylvesterLinearCode 3 6) ∧
      Coding.codeRank (ZMod 3) (sylvesterLinearCode 3 6) = 7 ∧
      Coding.codeKernelDim 3 (sylvesterLinearCode 3 6) = 7) ∧
    (IsZpZp2AdditiveGHCodeOfType 3 2187 0 0 8 (sylvesterAdditiveCode 3 7) ∧
      Coding.IsLinearCode (ZMod 3) (sylvesterLinearCode 3 7) ∧
      Coding.codeRank (ZMod 3) (sylvesterLinearCode 3 7) = 8 ∧
      Coding.codeKernelDim 3 (sylvesterLinearCode 3 7) = 8) ∧
    (IsZpZp2AdditiveGHCodeOfType 3 6561 0 0 9 (sylvesterAdditiveCode 3 8) ∧
      Coding.IsLinearCode (ZMod 3) (sylvesterLinearCode 3 8) ∧
      Coding.codeRank (ZMod 3) (sylvesterLinearCode 3 8) = 9 ∧
      Coding.codeKernelDim 3 (sylvesterLinearCode 3 8) = 9) :=
  ⟨by simpa using table1_sylvester_entry 2 (by decide),
   by simpa using table1_sylvester_entry 3 (by decide),
   by simpa using table1_sylvester_entry 4 (by decide),
   by simpa using table1_sylvester_entry 5 (by decide),
   by simpa using table1_sylvester_entry 6 (by decide),
   by simpa using table1_sylvester_entry 7 (by decide),
   by simpa using table1_sylvester_entry 8 (by decide)⟩

/-- Table 1 verification for all 19 $\mathbb{Z}_9$-linear generalized Hadamard codes of type
$(0, 3^{t - 1}; t_1, t_2)$ (`2 ≤ t ≤ 8`, `arXiv:2203.15657v1`, Section 6, `main.tex:588-633`). -/
theorem table1_z9_codes :
    -- t = 2: (0, 3; 1, 1), (r, k) = (3, 3)
    (zpSqAlpha2 3 1 1 = 3 ∧
      IsZpZp2AdditiveGHCodeOfType 3 0 (zpSqAlpha2 3 1 1) 1 1 (zpSqAdditiveGHCode 3 1 1 le_rfl) ∧
      Coding.IsLinearCode (ZMod 3) (zpSqLinearGHCode 3 1 1 le_rfl) ∧
      Coding.codeRank (ZMod 3) (zpSqLinearGHCode 3 1 1 le_rfl) = 3 ∧
      Coding.codeKernelDim 3 (zpSqLinearGHCode 3 1 1 le_rfl) = 3) ∧
    -- t = 3: (0, 9; 1, 2), (4, 4); (0, 9; 2, 0), (5, 2)
    (zpSqAlpha2 3 1 2 = 9 ∧
      IsZpZp2AdditiveGHCodeOfType 3 0 (zpSqAlpha2 3 1 2) 1 2 (zpSqAdditiveGHCode 3 1 2 le_rfl) ∧
      Coding.IsLinearCode (ZMod 3) (zpSqLinearGHCode 3 1 2 le_rfl) ∧
      Coding.codeRank (ZMod 3) (zpSqLinearGHCode 3 1 2 le_rfl) = 4 ∧
      Coding.codeKernelDim 3 (zpSqLinearGHCode 3 1 2 le_rfl) = 4) ∧
    (zpSqAlpha2 3 2 0 = 9 ∧
      IsZpZp2AdditiveGHCodeOfType 3 0 (zpSqAlpha2 3 2 0) 2 0
        (zpSqAdditiveGHCode 3 2 0 (by omega)) ∧
      Coding.codeRank (ZMod 3) (zpSqLinearGHCode 3 2 0 (by omega)) = 5 ∧
      Coding.codeKernelDim 3 (zpSqLinearGHCode 3 2 0 (by omega)) = 2) ∧
    -- t = 4: (0, 27; 1, 3), (5, 5); (0, 27; 2, 1), (6, 3)
    (zpSqAlpha2 3 1 3 = 27 ∧
      IsZpZp2AdditiveGHCodeOfType 3 0 (zpSqAlpha2 3 1 3) 1 3 (zpSqAdditiveGHCode 3 1 3 le_rfl) ∧
      Coding.IsLinearCode (ZMod 3) (zpSqLinearGHCode 3 1 3 le_rfl) ∧
      Coding.codeRank (ZMod 3) (zpSqLinearGHCode 3 1 3 le_rfl) = 5 ∧
      Coding.codeKernelDim 3 (zpSqLinearGHCode 3 1 3 le_rfl) = 5) ∧
    (zpSqAlpha2 3 2 1 = 27 ∧
      IsZpZp2AdditiveGHCodeOfType 3 0 (zpSqAlpha2 3 2 1) 2 1
        (zpSqAdditiveGHCode 3 2 1 (by omega)) ∧
      Coding.codeRank (ZMod 3) (zpSqLinearGHCode 3 2 1 (by omega)) = 6 ∧
      Coding.codeKernelDim 3 (zpSqLinearGHCode 3 2 1 (by omega)) = 3) ∧
    -- t = 5: (0, 81; 1, 4), (6, 6); (0, 81; 2, 2), (7, 4); (0, 81; 3, 0), (11, 3)
    (zpSqAlpha2 3 1 4 = 81 ∧
      IsZpZp2AdditiveGHCodeOfType 3 0 (zpSqAlpha2 3 1 4) 1 4 (zpSqAdditiveGHCode 3 1 4 le_rfl) ∧
      Coding.IsLinearCode (ZMod 3) (zpSqLinearGHCode 3 1 4 le_rfl) ∧
      Coding.codeRank (ZMod 3) (zpSqLinearGHCode 3 1 4 le_rfl) = 6 ∧
      Coding.codeKernelDim 3 (zpSqLinearGHCode 3 1 4 le_rfl) = 6) ∧
    (zpSqAlpha2 3 2 2 = 81 ∧
      IsZpZp2AdditiveGHCodeOfType 3 0 (zpSqAlpha2 3 2 2) 2 2
        (zpSqAdditiveGHCode 3 2 2 (by omega)) ∧
      Coding.codeRank (ZMod 3) (zpSqLinearGHCode 3 2 2 (by omega)) = 7 ∧
      Coding.codeKernelDim 3 (zpSqLinearGHCode 3 2 2 (by omega)) = 4) ∧
    (zpSqAlpha2 3 3 0 = 81 ∧
      IsZpZp2AdditiveGHCodeOfType 3 0 (zpSqAlpha2 3 3 0) 3 0
        (zpSqAdditiveGHCode 3 3 0 (by omega)) ∧
      Coding.codeRank (ZMod 3) (zpSqLinearGHCode 3 3 0 (by omega)) = 11 ∧
      Coding.codeKernelDim 3 (zpSqLinearGHCode 3 3 0 (by omega)) = 3) ∧
    -- t = 6: (0, 243; 1, 5), (7, 7); (0, 243; 2, 3), (8, 5); (0, 243; 3, 1), (12, 4)
    (zpSqAlpha2 3 1 5 = 243 ∧
      IsZpZp2AdditiveGHCodeOfType 3 0 (zpSqAlpha2 3 1 5) 1 5 (zpSqAdditiveGHCode 3 1 5 le_rfl) ∧
      Coding.IsLinearCode (ZMod 3) (zpSqLinearGHCode 3 1 5 le_rfl) ∧
      Coding.codeRank (ZMod 3) (zpSqLinearGHCode 3 1 5 le_rfl) = 7 ∧
      Coding.codeKernelDim 3 (zpSqLinearGHCode 3 1 5 le_rfl) = 7) ∧
    (zpSqAlpha2 3 2 3 = 243 ∧
      IsZpZp2AdditiveGHCodeOfType 3 0 (zpSqAlpha2 3 2 3) 2 3
        (zpSqAdditiveGHCode 3 2 3 (by omega)) ∧
      Coding.codeRank (ZMod 3) (zpSqLinearGHCode 3 2 3 (by omega)) = 8 ∧
      Coding.codeKernelDim 3 (zpSqLinearGHCode 3 2 3 (by omega)) = 5) ∧
    (zpSqAlpha2 3 3 1 = 243 ∧
      IsZpZp2AdditiveGHCodeOfType 3 0 (zpSqAlpha2 3 3 1) 3 1
        (zpSqAdditiveGHCode 3 3 1 (by omega)) ∧
      Coding.codeRank (ZMod 3) (zpSqLinearGHCode 3 3 1 (by omega)) = 12 ∧
      Coding.codeKernelDim 3 (zpSqLinearGHCode 3 3 1 (by omega)) = 4) ∧
    -- t = 7: (0, 729; 1, 6), (8, 8); (0, 729; 2, 4), (9, 6);
    --        (0, 729; 3, 2), (13, 5); (0, 729; 4, 0), (21, 4)
    (zpSqAlpha2 3 1 6 = 729 ∧
      IsZpZp2AdditiveGHCodeOfType 3 0 (zpSqAlpha2 3 1 6) 1 6 (zpSqAdditiveGHCode 3 1 6 le_rfl) ∧
      Coding.IsLinearCode (ZMod 3) (zpSqLinearGHCode 3 1 6 le_rfl) ∧
      Coding.codeRank (ZMod 3) (zpSqLinearGHCode 3 1 6 le_rfl) = 8 ∧
      Coding.codeKernelDim 3 (zpSqLinearGHCode 3 1 6 le_rfl) = 8) ∧
    (zpSqAlpha2 3 2 4 = 729 ∧
      IsZpZp2AdditiveGHCodeOfType 3 0 (zpSqAlpha2 3 2 4) 2 4
        (zpSqAdditiveGHCode 3 2 4 (by omega)) ∧
      Coding.codeRank (ZMod 3) (zpSqLinearGHCode 3 2 4 (by omega)) = 9 ∧
      Coding.codeKernelDim 3 (zpSqLinearGHCode 3 2 4 (by omega)) = 6) ∧
    (zpSqAlpha2 3 3 2 = 729 ∧
      IsZpZp2AdditiveGHCodeOfType 3 0 (zpSqAlpha2 3 3 2) 3 2
        (zpSqAdditiveGHCode 3 3 2 (by omega)) ∧
      Coding.codeRank (ZMod 3) (zpSqLinearGHCode 3 3 2 (by omega)) = 13 ∧
      Coding.codeKernelDim 3 (zpSqLinearGHCode 3 3 2 (by omega)) = 5) ∧
    (zpSqAlpha2 3 4 0 = 729 ∧
      IsZpZp2AdditiveGHCodeOfType 3 0 (zpSqAlpha2 3 4 0) 4 0
        (zpSqAdditiveGHCode 3 4 0 (by omega)) ∧
      Coding.codeRank (ZMod 3) (zpSqLinearGHCode 3 4 0 (by omega)) = 21 ∧
      Coding.codeKernelDim 3 (zpSqLinearGHCode 3 4 0 (by omega)) = 4) ∧
    -- t = 8: (0, 2187; 1, 7), (9, 9); (0, 2187; 2, 5), (10, 7);
    --        (0, 2187; 3, 3), (14, 6); (0, 2187; 4, 1), (22, 5)
    (zpSqAlpha2 3 1 7 = 2187 ∧
      IsZpZp2AdditiveGHCodeOfType 3 0 (zpSqAlpha2 3 1 7) 1 7 (zpSqAdditiveGHCode 3 1 7 le_rfl) ∧
      Coding.IsLinearCode (ZMod 3) (zpSqLinearGHCode 3 1 7 le_rfl) ∧
      Coding.codeRank (ZMod 3) (zpSqLinearGHCode 3 1 7 le_rfl) = 9 ∧
      Coding.codeKernelDim 3 (zpSqLinearGHCode 3 1 7 le_rfl) = 9) ∧
    (zpSqAlpha2 3 2 5 = 2187 ∧
      IsZpZp2AdditiveGHCodeOfType 3 0 (zpSqAlpha2 3 2 5) 2 5
        (zpSqAdditiveGHCode 3 2 5 (by omega)) ∧
      Coding.codeRank (ZMod 3) (zpSqLinearGHCode 3 2 5 (by omega)) = 10 ∧
      Coding.codeKernelDim 3 (zpSqLinearGHCode 3 2 5 (by omega)) = 7) ∧
    (zpSqAlpha2 3 3 3 = 2187 ∧
      IsZpZp2AdditiveGHCodeOfType 3 0 (zpSqAlpha2 3 3 3) 3 3
        (zpSqAdditiveGHCode 3 3 3 (by omega)) ∧
      Coding.codeRank (ZMod 3) (zpSqLinearGHCode 3 3 3 (by omega)) = 14 ∧
      Coding.codeKernelDim 3 (zpSqLinearGHCode 3 3 3 (by omega)) = 6) ∧
    (zpSqAlpha2 3 4 1 = 2187 ∧
      IsZpZp2AdditiveGHCodeOfType 3 0 (zpSqAlpha2 3 4 1) 4 1
        (zpSqAdditiveGHCode 3 4 1 (by omega)) ∧
      Coding.codeRank (ZMod 3) (zpSqLinearGHCode 3 4 1 (by omega)) = 22 ∧
      Coding.codeKernelDim 3 (zpSqLinearGHCode 3 4 1 (by omega)) = 5) :=
  ⟨table1_z9_entry_one 1 3 3 3 (by decide) (by decide) (by decide),
   table1_z9_entry_one 2 9 4 4 (by decide) (by decide) (by decide),
   table1_z9_entry_ge_two 2 0 9 5 2 le_rfl (by decide) (by decide) (by decide),
   table1_z9_entry_one 3 27 5 5 (by decide) (by decide) (by decide),
   table1_z9_entry_ge_two 2 1 27 6 3 le_rfl (by decide) (by decide) (by decide),
   table1_z9_entry_one 4 81 6 6 (by decide) (by decide) (by decide),
   table1_z9_entry_ge_two 2 2 81 7 4 le_rfl (by decide) (by decide) (by decide),
   table1_z9_entry_ge_two 3 0 81 11 3 (by decide) (by decide) (by decide) (by decide),
   table1_z9_entry_one 5 243 7 7 (by decide) (by decide) (by decide),
   table1_z9_entry_ge_two 2 3 243 8 5 le_rfl (by decide) (by decide) (by decide),
   table1_z9_entry_ge_two 3 1 243 12 4 (by decide) (by decide) (by decide) (by decide),
   table1_z9_entry_one 6 729 8 8 (by decide) (by decide) (by decide),
   table1_z9_entry_ge_two 2 4 729 9 6 le_rfl (by decide) (by decide) (by decide),
   table1_z9_entry_ge_two 3 2 729 13 5 (by decide) (by decide) (by decide) (by decide),
   table1_z9_entry_ge_two 4 0 729 21 4 (by decide) (by decide) (by decide) (by decide),
   table1_z9_entry_one 7 2187 9 9 (by decide) (by decide) (by decide),
   table1_z9_entry_ge_two 2 5 2187 10 7 le_rfl (by decide) (by decide) (by decide),
   table1_z9_entry_ge_two 3 3 2187 14 6 (by decide) (by decide) (by decide) (by decide),
   table1_z9_entry_ge_two 4 1 2187 22 5 (by decide) (by decide) (by decide) (by decide)⟩

/-- Combined permutation and monomial non-equivalence of two ternary codes over `ZMod 3`. -/
abbrev AreNonEquivCodes {m n : ℕ} (C₁ : Set (Fin m → ZMod 3)) (C₂ : Set (Fin n → ZMod 3)) :
    Prop :=
  (∀ σ : Fin m ≃ Fin n, LinearEquiv.funCongrLeft (ZMod 3) (ZMod 3) σ.symm '' C₁ ≠ C₂) ∧
    (∀ (u : Fin m → (ZMod 3)ˣ) (σ : Fin m ≃ Fin n), TauCeti.monomialEquiv u σ '' C₁ ≠ C₂)

/-- Definitional expansion of `AreNonEquivCodes`. -/
theorem areNonEquivCodes_def {m n : ℕ} (C₁ : Set (Fin m → ZMod 3)) (C₂ : Set (Fin n → ZMod 3)) :
    AreNonEquivCodes C₁ C₂ =
      ((∀ σ : Fin m ≃ Fin n, LinearEquiv.funCongrLeft (ZMod 3) (ZMod 3) σ.symm '' C₁ ≠ C₂) ∧
        (∀ (u : Fin m → (ZMod 3)ˣ) (σ : Fin m ≃ Fin n),
          TauCeti.monomialEquiv u σ '' C₁ ≠ C₂)) :=
  (rfl)

private lemma z9_one_gh_ne (s₂ t₁ t₂ : ℕ) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (hk : s₂ + 2 ≠ t₁ + t₂) :
    AreNonEquivCodes (zpSqLinearGHCode 3 1 s₂ le_rfl) (ghLinearCode 3 t₁ t₂) := by
  have hk₁ : Coding.codeKernelDim 3 (zpSqLinearGHCode 3 1 s₂ le_rfl) = s₂ + 2 :=
    codeKernelDim_zpSqLinearGHCode_one 3 s₂
  have hk₂ := codeKernelDim_ghLinearCode 3 (by decide) t₁ t₂ ht₁ ht₂
  exact ne_both_of_kernelDim_ne (by omega)

private lemma z9_gh_ne_k (s₁ s₂ t₁ t₂ : ℕ) (hs₁ : 2 ≤ s₁) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (hk : s₁ + s₂ ≠ t₁ + t₂) :
    AreNonEquivCodes (zpSqLinearGHCode 3 s₁ s₂ (by omega)) (ghLinearCode 3 t₁ t₂) := by
  have hk₁ := codeKernelDim_zpSqLinearGHCode 3 (by decide) s₁ s₂ hs₁
  have hk₂ := codeKernelDim_ghLinearCode 3 (by decide) t₁ t₂ ht₁ ht₂
  exact ne_both_of_kernelDim_ne (by omega)

private lemma z9_gh_ne_r (s₁ s₂ t₁ t₂ : ℕ) (hs₁ : 2 ≤ s₁) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (hr : s₁ + s₂ + 1 + Nat.choose s₁ 2 + Nat.choose (s₁ + 1) 3 ≠
      t₁ + t₂ + Nat.choose (t₁ + 1) 2 + Nat.choose (t₁ + 2) 3) :
    AreNonEquivCodes (zpSqLinearGHCode 3 s₁ s₂ (by omega)) (ghLinearCode 3 t₁ t₂) := by
  have hr₁ := codeRank_zpSqLinearGHCode_ternary s₁ s₂ hs₁
  have hr₂ := codeRank_ghLinearCode_ternary t₁ t₂ ht₁ ht₂
  exact ne_both_of_rank_ne (by omega)

private lemma sylv_gh_ne (t t₁ t₂ : ℕ) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (hk : t + 1 ≠ t₁ + t₂) :
    AreNonEquivCodes (sylvesterLinearCode 3 t) (ghLinearCode 3 t₁ t₂) :=
  ne_both_of_kernelDim_ne (by
    rw [codeKernelDim_sylvesterLinearCode, codeKernelDim_ghLinearCode 3 (by decide) t₁ t₂ ht₁ ht₂]
    exact hk)

/-- Full Table 1 non-equivalence (`arXiv:2203.15657v1`, Section 6, `main.tex:585-633`): every
non-linear $\mathbb{Z}_3\mathbb{Z}_9$-linear GH code $H_3^{t_1, t_2}$ (`2 ≤ t ≤ 8`) is neither
permutation-equivalent nor monomially equivalent to any Sylvester linear code or any
$\mathbb{Z}_9$-linear GH code of the same length $3^t$. -/
theorem table1_non_equiv_all :
    -- t = 2: H_3^{1,1} vs Sylv(2), Z9(1,1)
    (AreNonEquivCodes (sylvesterLinearCode 3 2) (ghLinearCode 3 1 1) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 1 1 le_rfl) (ghLinearCode 3 1 1)) ∧
    -- t = 3: H_3^{1,2} vs Sylv(3), Z9(1,2), Z9(2,0)
    (AreNonEquivCodes (sylvesterLinearCode 3 3) (ghLinearCode 3 1 2) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 1 2 le_rfl) (ghLinearCode 3 1 2) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 2 0 (by omega)) (ghLinearCode 3 1 2)) ∧
    -- t = 4: H_3^{1,3}, H_3^{2,1} vs Sylv(4), Z9(1,3), Z9(2,1)
    (AreNonEquivCodes (sylvesterLinearCode 3 4) (ghLinearCode 3 1 3) ∧
      AreNonEquivCodes (sylvesterLinearCode 3 4) (ghLinearCode 3 2 1) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 1 3 le_rfl) (ghLinearCode 3 1 3) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 2 1 (by omega)) (ghLinearCode 3 1 3) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 1 3 le_rfl) (ghLinearCode 3 2 1) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 2 1 (by omega)) (ghLinearCode 3 2 1)) ∧
    -- t = 5: H_3^{1,4}, H_3^{2,2} vs Sylv(5), Z9(1,4), Z9(2,2), Z9(3,0)
    (AreNonEquivCodes (sylvesterLinearCode 3 5) (ghLinearCode 3 1 4) ∧
      AreNonEquivCodes (sylvesterLinearCode 3 5) (ghLinearCode 3 2 2) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 1 4 le_rfl) (ghLinearCode 3 1 4) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 2 2 (by omega)) (ghLinearCode 3 1 4) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 3 0 (by omega)) (ghLinearCode 3 1 4) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 1 4 le_rfl) (ghLinearCode 3 2 2) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 2 2 (by omega)) (ghLinearCode 3 2 2) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 3 0 (by omega)) (ghLinearCode 3 2 2)) ∧
    -- t = 6: H_3^{1,5}, H_3^{2,3}, H_3^{3,1} vs Sylv(6), Z9(1,5), Z9(2,3), Z9(3,1)
    (AreNonEquivCodes (sylvesterLinearCode 3 6) (ghLinearCode 3 1 5) ∧
      AreNonEquivCodes (sylvesterLinearCode 3 6) (ghLinearCode 3 2 3) ∧
      AreNonEquivCodes (sylvesterLinearCode 3 6) (ghLinearCode 3 3 1) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 1 5 le_rfl) (ghLinearCode 3 1 5) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 2 3 (by omega)) (ghLinearCode 3 1 5) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 3 1 (by omega)) (ghLinearCode 3 1 5) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 1 5 le_rfl) (ghLinearCode 3 2 3) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 2 3 (by omega)) (ghLinearCode 3 2 3) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 3 1 (by omega)) (ghLinearCode 3 2 3) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 1 5 le_rfl) (ghLinearCode 3 3 1) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 2 3 (by omega)) (ghLinearCode 3 3 1) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 3 1 (by omega)) (ghLinearCode 3 3 1)) ∧
    -- t = 7: H_3^{1,6}, H_3^{2,4}, H_3^{3,2} vs Sylv(7), Z9(1,6), Z9(2,4), Z9(3,2), Z9(4,0)
    (AreNonEquivCodes (sylvesterLinearCode 3 7) (ghLinearCode 3 1 6) ∧
      AreNonEquivCodes (sylvesterLinearCode 3 7) (ghLinearCode 3 2 4) ∧
      AreNonEquivCodes (sylvesterLinearCode 3 7) (ghLinearCode 3 3 2) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 1 6 le_rfl) (ghLinearCode 3 1 6) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 2 4 (by omega)) (ghLinearCode 3 1 6) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 3 2 (by omega)) (ghLinearCode 3 1 6) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 4 0 (by omega)) (ghLinearCode 3 1 6) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 1 6 le_rfl) (ghLinearCode 3 2 4) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 2 4 (by omega)) (ghLinearCode 3 2 4) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 3 2 (by omega)) (ghLinearCode 3 2 4) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 4 0 (by omega)) (ghLinearCode 3 2 4) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 1 6 le_rfl) (ghLinearCode 3 3 2) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 2 4 (by omega)) (ghLinearCode 3 3 2) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 3 2 (by omega)) (ghLinearCode 3 3 2) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 4 0 (by omega)) (ghLinearCode 3 3 2)) ∧
    -- t = 8: H_3^{1,7}, H_3^{2,5}, H_3^{3,3}, H_3^{4,1}
    --        vs Sylv(8), Z9(1,7), Z9(2,5), Z9(3,3), Z9(4,1)
    (AreNonEquivCodes (sylvesterLinearCode 3 8) (ghLinearCode 3 1 7) ∧
      AreNonEquivCodes (sylvesterLinearCode 3 8) (ghLinearCode 3 2 5) ∧
      AreNonEquivCodes (sylvesterLinearCode 3 8) (ghLinearCode 3 3 3) ∧
      AreNonEquivCodes (sylvesterLinearCode 3 8) (ghLinearCode 3 4 1) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 1 7 le_rfl) (ghLinearCode 3 1 7) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 2 5 (by omega)) (ghLinearCode 3 1 7) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 3 3 (by omega)) (ghLinearCode 3 1 7) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 4 1 (by omega)) (ghLinearCode 3 1 7) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 1 7 le_rfl) (ghLinearCode 3 2 5) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 2 5 (by omega)) (ghLinearCode 3 2 5) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 3 3 (by omega)) (ghLinearCode 3 2 5) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 4 1 (by omega)) (ghLinearCode 3 2 5) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 1 7 le_rfl) (ghLinearCode 3 3 3) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 2 5 (by omega)) (ghLinearCode 3 3 3) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 3 3 (by omega)) (ghLinearCode 3 3 3) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 4 1 (by omega)) (ghLinearCode 3 3 3) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 1 7 le_rfl) (ghLinearCode 3 4 1) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 2 5 (by omega)) (ghLinearCode 3 4 1) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 3 3 (by omega)) (ghLinearCode 3 4 1) ∧
      AreNonEquivCodes (zpSqLinearGHCode 3 4 1 (by omega)) (ghLinearCode 3 4 1)) := by
  refine ⟨⟨sylv_gh_ne 2 1 1 le_rfl le_rfl (by decide),
      z9_one_gh_ne 1 1 1 le_rfl le_rfl (by decide)⟩, ?_⟩
  refine ⟨⟨sylv_gh_ne 3 1 2 le_rfl (by decide) (by decide),
      z9_one_gh_ne 2 1 2 le_rfl (by decide) (by decide),
      z9_gh_ne_k 2 0 1 2 le_rfl le_rfl (by decide) (by decide)⟩, ?_⟩
  refine ⟨⟨sylv_gh_ne 4 1 3 le_rfl (by decide) (by decide),
      sylv_gh_ne 4 2 1 (by decide) le_rfl (by decide),
      z9_one_gh_ne 3 1 3 le_rfl (by decide) (by decide),
      z9_gh_ne_k 2 1 1 3 le_rfl le_rfl (by decide) (by decide),
      z9_one_gh_ne 3 2 1 (by decide) le_rfl (by decide),
      z9_gh_ne_r 2 1 2 1 le_rfl (by decide) le_rfl (by decide)⟩, ?_⟩
  refine ⟨⟨sylv_gh_ne 5 1 4 le_rfl (by decide) (by decide),
      sylv_gh_ne 5 2 2 (by decide) (by decide) (by decide),
      z9_one_gh_ne 4 1 4 le_rfl (by decide) (by decide),
      z9_gh_ne_k 2 2 1 4 le_rfl le_rfl (by decide) (by decide),
      z9_gh_ne_k 3 0 1 4 (by decide) le_rfl (by decide) (by decide),
      z9_one_gh_ne 4 2 2 (by decide) (by decide) (by decide),
      z9_gh_ne_r 2 2 2 2 le_rfl (by decide) (by decide) (by decide),
      z9_gh_ne_k 3 0 2 2 (by decide) (by decide) (by decide) (by decide)⟩, ?_⟩
  refine ⟨⟨sylv_gh_ne 6 1 5 le_rfl (by decide) (by decide),
      sylv_gh_ne 6 2 3 (by decide) (by decide) (by decide),
      sylv_gh_ne 6 3 1 (by decide) le_rfl (by decide),
      z9_one_gh_ne 5 1 5 le_rfl (by decide) (by decide),
      z9_gh_ne_k 2 3 1 5 le_rfl le_rfl (by decide) (by decide),
      z9_gh_ne_k 3 1 1 5 (by decide) le_rfl (by decide) (by decide),
      z9_one_gh_ne 5 2 3 (by decide) (by decide) (by decide),
      z9_gh_ne_r 2 3 2 3 le_rfl (by decide) (by decide) (by decide),
      z9_gh_ne_k 3 1 2 3 (by decide) (by decide) (by decide) (by decide),
      z9_one_gh_ne 5 3 1 (by decide) le_rfl (by decide),
      z9_gh_ne_k 2 3 3 1 le_rfl (by decide) le_rfl (by decide),
      z9_gh_ne_r 3 1 3 1 (by decide) (by decide) le_rfl (by decide)⟩, ?_⟩
  refine ⟨⟨sylv_gh_ne 7 1 6 le_rfl (by decide) (by decide),
      sylv_gh_ne 7 2 4 (by decide) (by decide) (by decide),
      sylv_gh_ne 7 3 2 (by decide) (by decide) (by decide),
      z9_one_gh_ne 6 1 6 le_rfl (by decide) (by decide),
      z9_gh_ne_k 2 4 1 6 le_rfl le_rfl (by decide) (by decide),
      z9_gh_ne_k 3 2 1 6 (by decide) le_rfl (by decide) (by decide),
      z9_gh_ne_k 4 0 1 6 (by decide) le_rfl (by decide) (by decide),
      z9_one_gh_ne 6 2 4 (by decide) (by decide) (by decide),
      z9_gh_ne_r 2 4 2 4 le_rfl (by decide) (by decide) (by decide),
      z9_gh_ne_k 3 2 2 4 (by decide) (by decide) (by decide) (by decide),
      z9_gh_ne_k 4 0 2 4 (by decide) (by decide) (by decide) (by decide),
      z9_one_gh_ne 6 3 2 (by decide) (by decide) (by decide),
      z9_gh_ne_k 2 4 3 2 le_rfl (by decide) (by decide) (by decide),
      z9_gh_ne_r 3 2 3 2 (by decide) (by decide) (by decide) (by decide),
      z9_gh_ne_k 4 0 3 2 (by decide) (by decide) (by decide) (by decide)⟩, ?_⟩
  exact ⟨sylv_gh_ne 8 1 7 le_rfl (by decide) (by decide),
    sylv_gh_ne 8 2 5 (by decide) (by decide) (by decide),
    sylv_gh_ne 8 3 3 (by decide) (by decide) (by decide),
    sylv_gh_ne 8 4 1 (by decide) le_rfl (by decide),
    z9_one_gh_ne 7 1 7 le_rfl (by decide) (by decide),
    z9_gh_ne_k 2 5 1 7 le_rfl le_rfl (by decide) (by decide),
    z9_gh_ne_k 3 3 1 7 (by decide) le_rfl (by decide) (by decide),
    z9_gh_ne_k 4 1 1 7 (by decide) le_rfl (by decide) (by decide),
    z9_one_gh_ne 7 2 5 (by decide) (by decide) (by decide),
    z9_gh_ne_r 2 5 2 5 le_rfl (by decide) (by decide) (by decide),
    z9_gh_ne_k 3 3 2 5 (by decide) (by decide) (by decide) (by decide),
    z9_gh_ne_k 4 1 2 5 (by decide) (by decide) (by decide) (by decide),
    z9_one_gh_ne 7 3 3 (by decide) (by decide) (by decide),
    z9_gh_ne_k 2 5 3 3 le_rfl (by decide) (by decide) (by decide),
    z9_gh_ne_r 3 3 3 3 (by decide) (by decide) (by decide) (by decide),
    z9_gh_ne_k 4 1 3 3 (by decide) (by decide) (by decide) (by decide),
    z9_one_gh_ne 7 4 1 (by decide) le_rfl (by decide),
    z9_gh_ne_k 2 5 4 1 le_rfl (by decide) le_rfl (by decide),
    z9_gh_ne_k 3 3 4 1 (by decide) (by decide) le_rfl (by decide),
    z9_gh_ne_r 4 1 4 1 (by decide) (by decide) le_rfl (by decide)⟩

end Table1Verification

end Papers.arxiv_2203_15657
