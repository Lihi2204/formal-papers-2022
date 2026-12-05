module

public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2203_06268.Assignment
public import Papers.arxiv_2203_06268.BucketSizes
public import Papers.arxiv_2203_06268.Defs

import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin Sah, Mehtaab Sawhney, "Enumerating
   coprime permutations", arXiv:2203.06268, https://arxiv.org/abs/2203.06268, DOI:
   https://doi.org/10.1112/mtk.12159. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Randomized Template Matching Procedure and Reconstruction Bound

This module formalizes the randomized template matching procedure $(\sigma, R_B, R_C)$ and the
reconstruction upper bound  of Section 3.2 (lines 435–449) of
Ashwin Sah and Mehtaab Sawhney, *Enumerating coprime permutations* (arXiv:2203.06268):

- **Balanced template predicate and bucket-preserving permutations**:
  `Papers.arxiv_2203_06268.smallOddSubsets`, `Papers.arxiv_2203_06268.disjSmallOddPairs`,
  `Papers.arxiv_2203_06268.IsBalancedTemplate`, `Papers.arxiv_2203_06268.LeftPerm`,
  `Papers.arxiv_2203_06268.RightPerm`, `Papers.arxiv_2203_06268.liftLeftPerm`, and
  `Papers.arxiv_2203_06268.liftRightPerm`.
- **Template buckets, reserve sets, and valid runs**:
  `Papers.arxiv_2203_06268.leftBucket`, `Papers.arxiv_2203_06268.rightBucket`,
  `Papers.arxiv_2203_06268.remLeft`, `Papers.arxiv_2203_06268.remRight`,
  `Papers.arxiv_2203_06268.partLeft`, `Papers.arxiv_2203_06268.partRight`,
  `Papers.arxiv_2203_06268.ValidMatching`, and `Papers.arxiv_2203_06268.ProcedureRun`.
- **Reconstruction upper bound**:
  `Papers.arxiv_2203_06268.card_procedureRun_le_reconstruction`, bounding the number $Y$ of
  valid procedure runs in terms of $C_0(n)$, $n^{\beta_\ast^1 + \beta_\ast^2}$, and
  $\prod_{|S_1|, |S_2| < k,\, S_1 \cap S_2 = \emptyset} \beta(S_1, S_2)!^2$.

## Source correspondence

Formalizes Section 3.2 (lines 435–449) of `main.tex`
(arXiv:2203.06268):
- Procedure generating $(\sigma, R_B, R_C)$ (lines 435–443): `LeftPerm`, `RightPerm`,
  `leftBucket`, `rightBucket`, `remLeft`, `remRight`, `partLeft`, `partRight`, `ProcedureRun`.
- Reconstruction inequality (, lines 444–449):
  `card_procedureRun_le_reconstruction`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2203_06268

open Filter Finset

attribute [local irreducible] oddPrimesW primesW paramW paramK paramAlpha classB classC

@[expose] public section

/-! ### Balanced Template Predicate and Small-Subset Collections -/

/-- The collection $\binom{\mathcal{P}_W'(n)}{< k(n)}$ of small odd-prime divisor sets. -/
noncomputable def smallOddSubsets (n : ℕ) : Finset (Finset ℕ) :=
  (oddPrimesW n).powerset.filter (fun S ↦ S.card < paramK n)

lemma smallOddSubsets_def (n : ℕ) :
    smallOddSubsets n = (oddPrimesW n).powerset.filter (fun S ↦ S.card < paramK n) := rfl

lemma mem_smallOddSubsets {n : ℕ} {S : Finset ℕ} :
    S ∈ smallOddSubsets n ↔ S ⊆ oddPrimesW n ∧ S.card < paramK n := by
  simp [smallOddSubsets]

/-- The collection of disjoint pairs $(S_1, S_2)$ of small odd-prime divisor sets. -/
noncomputable def disjSmallOddPairs (n : ℕ) : Finset (Finset ℕ × Finset ℕ) :=
  (smallOddSubsets n ×ˢ smallOddSubsets n).filter (fun p ↦ Disjoint p.1 p.2)

lemma mem_disjSmallOddPairs {n : ℕ} {p : Finset ℕ × Finset ℕ} :
    p ∈ disjSmallOddPairs n ↔
      (p.1 ⊆ oddPrimesW n ∧ p.1.card < paramK n) ∧
      (p.2 ⊆ oddPrimesW n ∧ p.2.card < paramK n) ∧
      Disjoint p.1 p.2 := by
  simp [disjSmallOddPairs, mem_smallOddSubsets, and_assoc]

lemma empty_pair_mem_disjSmallOddPairs {n : ℕ} (hk : 0 < paramK n) :
    ((∅ : Finset ℕ), (∅ : Finset ℕ)) ∈ disjSmallOddPairs n := by
  rw [mem_disjSmallOddPairs]
  simp [hk]

/-- Property bundling all template guarantees of  for `A`. -/
def IsBalancedTemplate (n : ℕ) (A : BalancedAssignment n) : Prop :=
  (∀ m₁ : Finset.Icc 1 n, (m₁ : ℕ) ∈ classBGe n → A.φ₁ m₁ = none) ∧
  (∀ m₂ : oddIntervalSet n, (m₂ : ℕ) ∈ classCGe n → A.φ₂ m₂ = none) ∧
  (∀ (m₁ : Finset.Icc 1 n) (T : Finset ℕ),
    A.φ₁ m₁ = some T → T ⊆ oddPrimesW n ∧ T.card < paramK n) ∧
  (∀ (m₂ : oddIntervalSet n) (S : Finset ℕ),
    A.φ₂ m₂ = some S → S ⊆ oddPrimesW n ∧ S.card < paramK n) ∧
  (∀ (S T : Finset ℕ), ¬ Disjoint S T →
    (∀ m₁ : Finset.Icc 1 n, (m₁ : ℕ) ∈ classB n S → A.φ₁ m₁ ≠ some T) ∧
    (∀ m₂ : oddIntervalSet n, (m₂ : ℕ) ∈ classC n T → A.φ₂ m₂ ≠ some S)) ∧
  (∀ (S₁ S₂ : Finset ℕ), S₁ ⊆ oddPrimesW n → S₂ ⊆ oddPrimesW n →
    S₁.card < paramK n → S₂.card < paramK n →
      A.β S₁ S₂ = (Finset.univ.filter (fun m₁ : Finset.Icc 1 n ↦
        (m₁ : ℕ) ∈ classB n S₁ ∧ A.φ₁ m₁ = some S₂)).card ∧
      A.β S₁ S₂ = (Finset.univ.filter (fun m₂ : oddIntervalSet n ↦
        (m₂ : ℕ) ∈ classC n S₂ ∧ A.φ₂ m₂ = some S₁)).card ∧
      (¬ Disjoint S₁ S₂ → A.β S₁ S₂ = 0)) ∧
  (∀ (S₁ S₂ : Finset ℕ), S₁ ⊆ oddPrimesW n → S₂ ⊆ oddPrimesW n →
    S₁.card < paramK n → S₂.card < paramK n → Disjoint S₁ S₂ →
      |(A.β S₁ S₂ : ℝ) - (n : ℝ) * jointOddWeight n S₁ S₂| ≤
        2 * (paramAlpha n) ^ 2 * ((n : ℝ) * jointOddWeight n S₁ S₂)) ∧
  ((A.betaStar₁ : ℝ) ≤ 2 * (paramAlpha n) ^ (1 / 2 : ℝ) * (n : ℝ)) ∧
  ((A.betaStar₂ : ℝ) ≤ 2 * (paramAlpha n) ^ (1 / 2 : ℝ) * (n : ℝ))

theorem eventually_exists_isBalancedTemplate :
    ∀ᶠ n : ℕ in atTop, ∃ A : BalancedAssignment n, IsBalancedTemplate n A :=
  exists_balancedAssignment

/-! ### Bucket-Preserving Permutations and Randomized Procedure State -/

/-- Family of permutations $\sigma_1$ preserving each small bucket $B_S$ ($|S| < k$). -/
abbrev LeftPerm (n : ℕ) := (S : smallOddSubsets n) → Equiv.Perm (classB n S.1)

/-- Family of permutations $\sigma_2$ preserving each small bucket $C_S$ ($|S| < k$). -/
abbrev RightPerm (n : ℕ) := (S : smallOddSubsets n) → Equiv.Perm (classC n S.1)

/-- Action of $\sigma_1 : \mathrm{LeftPerm}(n)$ on $\mathbb{N}$, permuting each small bucket
$B_S$ ($|S| < k$) and fixing all other integers. -/
noncomputable def applyLeftPermVal (n : ℕ) (σ₁ : LeftPerm n) (m₁ : ℕ) : ℕ :=
  let S := smallOddPrimeDivisors n m₁
  if h : m₁ ∈ Finset.Icc 1 n ∧ S ∈ smallOddSubsets n then
    have hmB : m₁ ∈ classB n S :=
      (mem_classB_iff_smallOddPrimeDivisors (mem_smallOddSubsets.mp h.2).1).mpr ⟨h.1, rfl⟩
    (σ₁ ⟨S, h.2⟩ ⟨m₁, hmB⟩ : ℕ)
  else m₁

/-- Action of $\sigma_2 : \mathrm{RightPerm}(n)$ on $\mathbb{N}$, permuting each small bucket
$C_S$ ($|S| < k$) and fixing all other integers. -/
noncomputable def applyRightPermVal (n : ℕ) (σ₂ : RightPerm n) (m₂ : ℕ) : ℕ :=
  let S := smallOddPrimeDivisors n m₂
  if h : m₂ ∈ oddIntervalSet n ∧ S ∈ smallOddSubsets n then
    have hmC : m₂ ∈ classC n S :=
      (mem_classC_iff_smallOddPrimeDivisors (mem_smallOddSubsets.mp h.2).1).mpr ⟨h.1, rfl⟩
    (σ₂ ⟨S, h.2⟩ ⟨m₂, hmC⟩ : ℕ)
  else m₂

end

section PermHelpers

private lemma applyLeftPermVal_mem_Icc (n : ℕ) (σ₁ : LeftPerm n) {m₁ : ℕ}
    (hm₁ : m₁ ∈ Finset.Icc 1 n) : applyLeftPermVal n σ₁ m₁ ∈ Finset.Icc 1 n := by
  dsimp only [applyLeftPermVal]
  split_ifs with h
  · exact classB_subset_Icc n _ (σ₁ _ _).2
  · exact hm₁

private lemma smallOddPrimeDivisors_applyLeftPermVal (n : ℕ) (σ₁ : LeftPerm n) (m₁ : ℕ) :
    smallOddPrimeDivisors n (applyLeftPermVal n σ₁ m₁) = smallOddPrimeDivisors n m₁ := by
  dsimp only [applyLeftPermVal]
  split_ifs with h
  · exact ((mem_classB_iff_smallOddPrimeDivisors (mem_smallOddSubsets.mp h.2).1).mp (σ₁ _ _).2).2
  · rfl

private lemma applyLeftPermVal_of_mem {n : ℕ} (σ₁ : LeftPerm n) {S : Finset ℕ}
    (hS : S ∈ smallOddSubsets n) {m₁ : ℕ} (hm₁ : m₁ ∈ classB n S) :
    applyLeftPermVal n σ₁ m₁ = (σ₁ ⟨S, hS⟩ ⟨m₁, hm₁⟩ : ℕ) := by
  have hdiv : smallOddPrimeDivisors n m₁ = S :=
    ((mem_classB_iff_smallOddPrimeDivisors (mem_smallOddSubsets.mp hS).1).mp hm₁).2
  dsimp only [applyLeftPermVal]
  split_ifs with h_if
  · subst hdiv; rfl
  · exact False.elim (h_if ⟨classB_subset_Icc n S hm₁, by rwa [hdiv]⟩)

private lemma applyLeftPermVal_symm_apply (n : ℕ) (σ₁ : LeftPerm n) (m₁ : ℕ) :
    applyLeftPermVal n (fun S ↦ (σ₁ S).symm) (applyLeftPermVal n σ₁ m₁) = m₁ := by
  by_cases h : m₁ ∈ Finset.Icc 1 n ∧ smallOddPrimeDivisors n m₁ ∈ smallOddSubsets n
  · set S := smallOddPrimeDivisors n m₁
    have hmB : m₁ ∈ classB n S :=
      (mem_classB_iff_smallOddPrimeDivisors (mem_smallOddSubsets.mp h.2).1).mpr ⟨h.1, rfl⟩
    rw [applyLeftPermVal_of_mem σ₁ h.2 hmB,
      applyLeftPermVal_of_mem (fun S ↦ (σ₁ S).symm) h.2 (σ₁ ⟨S, h.2⟩ ⟨m₁, hmB⟩).2]
    exact congrArg Subtype.val ((σ₁ ⟨S, h.2⟩).symm_apply_apply ⟨m₁, hmB⟩)
  · have h1 : applyLeftPermVal n σ₁ m₁ = m₁ := by
      dsimp only [applyLeftPermVal]; split_ifs; rfl
    rw [h1]
    dsimp only [applyLeftPermVal]; split_ifs; rfl

private lemma applyRightPermVal_mem_oddIntervalSet (n : ℕ) (σ₂ : RightPerm n) {m₂ : ℕ}
    (hm₂ : m₂ ∈ oddIntervalSet n) : applyRightPermVal n σ₂ m₂ ∈ oddIntervalSet n := by
  dsimp only [applyRightPermVal]
  split_ifs with h
  · exact classC_subset_oddIntervalSet n _ (σ₂ _ _).2
  · exact hm₂

private lemma smallOddPrimeDivisors_applyRightPermVal (n : ℕ) (σ₂ : RightPerm n) (m₂ : ℕ) :
    smallOddPrimeDivisors n (applyRightPermVal n σ₂ m₂) = smallOddPrimeDivisors n m₂ := by
  dsimp only [applyRightPermVal]
  split_ifs with h
  · exact ((mem_classC_iff_smallOddPrimeDivisors (mem_smallOddSubsets.mp h.2).1).mp (σ₂ _ _).2).2
  · rfl

private lemma applyRightPermVal_of_mem {n : ℕ} (σ₂ : RightPerm n) {S : Finset ℕ}
    (hS : S ∈ smallOddSubsets n) {m₂ : ℕ} (hm₂ : m₂ ∈ classC n S) :
    applyRightPermVal n σ₂ m₂ = (σ₂ ⟨S, hS⟩ ⟨m₂, hm₂⟩ : ℕ) := by
  have hdiv : smallOddPrimeDivisors n m₂ = S :=
    ((mem_classC_iff_smallOddPrimeDivisors (mem_smallOddSubsets.mp hS).1).mp hm₂).2
  dsimp only [applyRightPermVal]
  split_ifs with h_if
  · subst hdiv; rfl
  · exact False.elim (h_if ⟨classC_subset_oddIntervalSet n S hm₂, by rwa [hdiv]⟩)

private lemma applyRightPermVal_symm_apply (n : ℕ) (σ₂ : RightPerm n) (m₂ : ℕ) :
    applyRightPermVal n (fun S ↦ (σ₂ S).symm) (applyRightPermVal n σ₂ m₂) = m₂ := by
  by_cases h : m₂ ∈ oddIntervalSet n ∧ smallOddPrimeDivisors n m₂ ∈ smallOddSubsets n
  · set S := smallOddPrimeDivisors n m₂
    have hmC : m₂ ∈ classC n S :=
      (mem_classC_iff_smallOddPrimeDivisors (mem_smallOddSubsets.mp h.2).1).mpr ⟨h.1, rfl⟩
    rw [applyRightPermVal_of_mem σ₂ h.2 hmC,
      applyRightPermVal_of_mem (fun S ↦ (σ₂ S).symm) h.2 (σ₂ ⟨S, h.2⟩ ⟨m₂, hmC⟩).2]
    exact congrArg Subtype.val ((σ₂ ⟨S, h.2⟩).symm_apply_apply ⟨m₂, hmC⟩)
  · have h1 : applyRightPermVal n σ₂ m₂ = m₂ := by
      dsimp only [applyRightPermVal]; split_ifs; rfl
    rw [h1]
    dsimp only [applyRightPermVal]; split_ifs; rfl

end PermHelpers

public section

/-- `applyLeftPermVal n σ₁` as an explicit permutation of `Finset.Icc 1 n`. -/
noncomputable def liftLeftPerm (n : ℕ) (σ₁ : LeftPerm n) : Equiv.Perm (Finset.Icc 1 n) where
  toFun m₁ := ⟨applyLeftPermVal n σ₁ m₁.1, applyLeftPermVal_mem_Icc n σ₁ m₁.2⟩
  invFun m₁ := ⟨applyLeftPermVal n (fun S ↦ (σ₁ S).symm) m₁.1,
    applyLeftPermVal_mem_Icc n (fun S ↦ (σ₁ S).symm) m₁.2⟩
  left_inv m₁ := Subtype.ext (applyLeftPermVal_symm_apply n σ₁ m₁.1)
  right_inv m₁ := Subtype.ext (applyLeftPermVal_symm_apply n (fun S ↦ (σ₁ S).symm) m₁.1)

/-- `applyRightPermVal n σ₂` as an explicit permutation of `oddIntervalSet n`. -/
noncomputable def liftRightPerm (n : ℕ) (σ₂ : RightPerm n) : Equiv.Perm (oddIntervalSet n) where
  toFun m₂ := ⟨applyRightPermVal n σ₂ m₂.1, applyRightPermVal_mem_oddIntervalSet n σ₂ m₂.2⟩
  invFun m₂ := ⟨applyRightPermVal n (fun S ↦ (σ₂ S).symm) m₂.1,
    applyRightPermVal_mem_oddIntervalSet n (fun S ↦ (σ₂ S).symm) m₂.2⟩
  left_inv m₂ := Subtype.ext (applyRightPermVal_symm_apply n σ₂ m₂.1)
  right_inv m₂ := Subtype.ext (applyRightPermVal_symm_apply n (fun S ↦ (σ₂ S).symm) m₂.1)

lemma liftLeftPerm_coe_bucket {n : ℕ} (σ₁ : LeftPerm n) {S : Finset ℕ}
    (hS : S ∈ smallOddSubsets n) (x : classB n S) :
    (liftLeftPerm n σ₁ ⟨(x : ℕ), classB_subset_Icc n S x.2⟩ : ℕ) = (σ₁ ⟨S, hS⟩ x : ℕ) :=
  applyLeftPermVal_of_mem σ₁ hS x.2

lemma liftRightPerm_coe_bucket {n : ℕ} (σ₂ : RightPerm n) {S : Finset ℕ}
    (hS : S ∈ smallOddSubsets n) (x : classC n S) :
    (liftRightPerm n σ₂ ⟨(x : ℕ), classC_subset_oddIntervalSet n S x.2⟩ : ℕ) =
      (σ₂ ⟨S, hS⟩ x : ℕ) :=
  applyRightPermVal_of_mem σ₂ hS x.2

/-- The template bucket $B_{S_1, S_2} = \{m_1 \in B_{S_1} \colon \varphi_1(\sigma_1(m_1)) = S_2\}$.
-/
@[expose] noncomputable def leftBucket (n : ℕ) (A : BalancedAssignment n) (σ₁ : LeftPerm n)
    (S₁ S₂ : Finset ℕ) : Finset ℕ :=
  (classB n S₁).filter (fun m₁ ↦
    ∃ hm : m₁ ∈ Finset.Icc 1 n, A.φ₁ (liftLeftPerm n σ₁ ⟨m₁, hm⟩) = some S₂)

lemma leftBucket_def (n : ℕ) (A : BalancedAssignment n) (σ₁ : LeftPerm n) (S₁ S₂ : Finset ℕ) :
    leftBucket n A σ₁ S₁ S₂ =
      (classB n S₁).filter (fun m₁ ↦
        ∃ hm : m₁ ∈ Finset.Icc 1 n, A.φ₁ (liftLeftPerm n σ₁ ⟨m₁, hm⟩) = some S₂) := rfl

/-- The template bucket $C_{S_1, S_2} = \{m_2 \in C_{S_2} \colon \varphi_2(\sigma_2(m_2)) = S_1\}$.
-/
@[expose] noncomputable def rightBucket (n : ℕ) (A : BalancedAssignment n) (σ₂ : RightPerm n)
    (S₁ S₂ : Finset ℕ) : Finset ℕ :=
  (classC n S₂).filter (fun m₂ ↦
    ∃ hm : m₂ ∈ oddIntervalSet n, A.φ₂ (liftRightPerm n σ₂ ⟨m₂, hm⟩) = some S₁)

lemma rightBucket_def (n : ℕ) (A : BalancedAssignment n) (σ₂ : RightPerm n) (S₁ S₂ : Finset ℕ) :
    rightBucket n A σ₂ S₁ S₂ =
      (classC n S₂).filter (fun m₂ ↦
        ∃ hm : m₂ ∈ oddIntervalSet n, A.φ₂ (liftRightPerm n σ₂ ⟨m₂, hm⟩) = some S₁) := rfl

/-- The absorbed reserve set $R_B = \{m_1 \in [n] \colon \varphi_1(\sigma_1(m_1)) = \ast\}$. -/
noncomputable def remLeft (n : ℕ) (A : BalancedAssignment n) (σ₁ : LeftPerm n) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun m₁ ↦
    ∃ hm : m₁ ∈ Finset.Icc 1 n, A.φ₁ (liftLeftPerm n σ₁ ⟨m₁, hm⟩) = none)

/-- The absorbed reserve set
$R_C = \{m_2 \in [n]_{\mathrm{o}} \colon \varphi_2(\sigma_2(m_2)) = \ast\}$. -/
noncomputable def remRight (n : ℕ) (A : BalancedAssignment n) (σ₂ : RightPerm n) : Finset ℕ :=
  (oddIntervalSet n).filter (fun m₂ ↦
    ∃ hm : m₂ ∈ oddIntervalSet n, A.φ₂ (liftRightPerm n σ₂ ⟨m₂, hm⟩) = none)

/-- Left partition piece indexed by $p = (S_1, S_2)$: $B_{\emptyset, \emptyset} \cup R_B$ for
$p = (\emptyset, \emptyset)$, and $B_{S_1, S_2}$ otherwise. -/
@[expose] noncomputable def partLeft (n : ℕ) (A : BalancedAssignment n) (σ₁ : LeftPerm n)
    (p : Finset ℕ × Finset ℕ) : Finset ℕ :=
  if p = (∅, ∅) then leftBucket n A σ₁ ∅ ∅ ∪ remLeft n A σ₁ else leftBucket n A σ₁ p.1 p.2

lemma partLeft_def (n : ℕ) (A : BalancedAssignment n) (σ₁ : LeftPerm n)
    (p : Finset ℕ × Finset ℕ) :
    partLeft n A σ₁ p =
      if p = (∅, ∅) then leftBucket n A σ₁ ∅ ∅ ∪ remLeft n A σ₁
      else leftBucket n A σ₁ p.1 p.2 := rfl

/-- Right partition piece indexed by $p = (S_1, S_2)$: $C_{\emptyset, \emptyset} \cup R_C$ for
$p = (\emptyset, \emptyset)$, and $C_{S_1, S_2}$ otherwise. -/
@[expose] noncomputable def partRight (n : ℕ) (A : BalancedAssignment n) (σ₂ : RightPerm n)
    (p : Finset ℕ × Finset ℕ) : Finset ℕ :=
  if p = (∅, ∅) then rightBucket n A σ₂ ∅ ∅ ∪ remRight n A σ₂ else rightBucket n A σ₂ p.1 p.2

lemma partRight_def (n : ℕ) (A : BalancedAssignment n) (σ₂ : RightPerm n)
    (p : Finset ℕ × Finset ℕ) :
    partRight n A σ₂ p =
      if p = (∅, ∅) then rightBucket n A σ₂ ∅ ∅ ∪ remRight n A σ₂
      else rightBucket n A σ₂ p.1 p.2 := rfl

/-- A valid coprime matching family across all disjoint small bucket pairs $(S_1, S_2)$. -/
abbrev ValidMatching (n : ℕ) (A : BalancedAssignment n) (σ₁ : LeftPerm n) (σ₂ : RightPerm n) :
    Type :=
  (p : disjSmallOddPairs n) →
    {π : partLeft n A σ₁ p.1 ≃ partRight n A σ₂ p.1 //
      ∀ x : partLeft n A σ₁ p.1, Nat.Coprime (x : ℕ) (π x : ℕ)}

/-- Complete procedure execution state $(\sigma_1, \sigma_2, \pi)$ producing $(\sigma, R_B, R_C)$.
-/
abbrev ProcedureRun (n : ℕ) (A : BalancedAssignment n) : Type :=
  (σ₁ : LeftPerm n) × (σ₂ : RightPerm n) × ValidMatching n A σ₁ σ₂

end

/-! ### Partition, Cardinality, and Reconstruction Lemmas -/

section PartitionAndReconstruction

private lemma liftLeftPerm_mem_classB_iff {n : ℕ} (σ₁ : LeftPerm n) {S : Finset ℕ}
    (hS : S ⊆ oddPrimesW n) (m₁ : Finset.Icc 1 n) :
    (liftLeftPerm n σ₁ m₁ : ℕ) ∈ classB n S ↔ (m₁ : ℕ) ∈ classB n S := by
  rw [mem_classB_iff_smallOddPrimeDivisors hS, mem_classB_iff_smallOddPrimeDivisors hS]
  change applyLeftPermVal n σ₁ m₁.1 ∈ Finset.Icc 1 n ∧
    smallOddPrimeDivisors n (applyLeftPermVal n σ₁ m₁.1) = S ↔
    m₁.1 ∈ Finset.Icc 1 n ∧ smallOddPrimeDivisors n m₁.1 = S
  simp only [applyLeftPermVal_mem_Icc n σ₁ m₁.2, m₁.2, smallOddPrimeDivisors_applyLeftPermVal]

private lemma liftRightPerm_mem_classC_iff {n : ℕ} (σ₂ : RightPerm n) {S : Finset ℕ}
    (hS : S ⊆ oddPrimesW n) (m₂ : oddIntervalSet n) :
    (liftRightPerm n σ₂ m₂ : ℕ) ∈ classC n S ↔ (m₂ : ℕ) ∈ classC n S := by
  rw [mem_classC_iff_smallOddPrimeDivisors hS, mem_classC_iff_smallOddPrimeDivisors hS]
  change applyRightPermVal n σ₂ m₂.1 ∈ oddIntervalSet n ∧
    smallOddPrimeDivisors n (applyRightPermVal n σ₂ m₂.1) = S ↔
    m₂.1 ∈ oddIntervalSet n ∧ smallOddPrimeDivisors n m₂.1 = S
  simp only [applyRightPermVal_mem_oddIntervalSet n σ₂ m₂.2, m₂.2,
    smallOddPrimeDivisors_applyRightPermVal]

public section

lemma card_leftBucket_eq_beta {n : ℕ} {A : BalancedAssignment n}
    (hA : IsBalancedTemplate n A) (σ₁ : LeftPerm n) {S₁ S₂ : Finset ℕ}
    (hS₁sub : S₁ ⊆ oddPrimesW n) (hS₂sub : S₂ ⊆ oddPrimesW n)
    (hS₁card : S₁.card < paramK n) (hS₂card : S₂.card < paramK n) :
    (leftBucket n A σ₁ S₁ S₂).card = A.β S₁ S₂ := by
  rw [(hA.2.2.2.2.2.1 S₁ S₂ hS₁sub hS₂sub hS₁card hS₂card).1]
  refine Finset.card_bij
    (fun m₁ hm₁ ↦ liftLeftPerm n σ₁ ⟨m₁, classB_subset_Icc n S₁ (Finset.mem_filter.mp hm₁).1⟩)
    (fun m₁ hm₁ ↦ ?_)
    (fun m₁ _ m₁' _ heq ↦ congrArg Subtype.val ((liftLeftPerm n σ₁).injective heq))
    (fun y hy ↦ ?_)
  · obtain ⟨hmB, hm, hφ⟩ := Finset.mem_filter.mp hm₁
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hφ⟩
    exact (liftLeftPerm_mem_classB_iff σ₁ hS₁sub ⟨m₁, hm⟩).mpr hmB
  · obtain ⟨_, hyB, hyφ⟩ := Finset.mem_filter.mp hy
    let x := (liftLeftPerm n σ₁).symm y
    have hxB : (x : ℕ) ∈ classB n S₁ := by
      have hy' : (liftLeftPerm n σ₁ x : ℕ) ∈ classB n S₁ := by simpa [x] using hyB
      exact (liftLeftPerm_mem_classB_iff σ₁ hS₁sub x).mp hy'
    refine ⟨(x : ℕ), Finset.mem_filter.mpr ⟨hxB, x.2, ?_⟩, ?_⟩
    · simpa [x] using hyφ
    · exact (liftLeftPerm n σ₁).apply_symm_apply y

lemma card_rightBucket_eq_beta {n : ℕ} {A : BalancedAssignment n}
    (hA : IsBalancedTemplate n A) (σ₂ : RightPerm n) {S₁ S₂ : Finset ℕ}
    (hS₁sub : S₁ ⊆ oddPrimesW n) (hS₂sub : S₂ ⊆ oddPrimesW n)
    (hS₁card : S₁.card < paramK n) (hS₂card : S₂.card < paramK n) :
    (rightBucket n A σ₂ S₁ S₂).card = A.β S₁ S₂ := by
  rw [(hA.2.2.2.2.2.1 S₁ S₂ hS₁sub hS₂sub hS₁card hS₂card).2.1]
  refine Finset.card_bij
    (fun m₂ hm₂ ↦
      liftRightPerm n σ₂ ⟨m₂, classC_subset_oddIntervalSet n S₂ (Finset.mem_filter.mp hm₂).1⟩)
    (fun m₂ hm₂ ↦ ?_)
    (fun m₂ _ m₂' _ heq ↦ congrArg Subtype.val ((liftRightPerm n σ₂).injective heq))
    (fun y hy ↦ ?_)
  · obtain ⟨hmC, hm, hφ⟩ := Finset.mem_filter.mp hm₂
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hφ⟩
    exact (liftRightPerm_mem_classC_iff σ₂ hS₂sub ⟨m₂, hm⟩).mpr hmC
  · obtain ⟨_, hyC, hyφ⟩ := Finset.mem_filter.mp hy
    let x := (liftRightPerm n σ₂).symm y
    have hxC : (x : ℕ) ∈ classC n S₂ := by
      have hy' : (liftRightPerm n σ₂ x : ℕ) ∈ classC n S₂ := by simpa [x] using hyC
      exact (liftRightPerm_mem_classC_iff σ₂ hS₂sub x).mp hy'
    refine ⟨(x : ℕ), Finset.mem_filter.mpr ⟨hxC, x.2, ?_⟩, ?_⟩
    · simpa [x] using hyφ
    · exact (liftRightPerm n σ₂).apply_symm_apply y

lemma card_remLeft_eq {n : ℕ} (A : BalancedAssignment n) (σ₁ : LeftPerm n) :
    (remLeft n A σ₁).card = A.betaStar₁ := by
  have hβ : A.betaStar₁ = (Finset.univ.filter (fun y : Finset.Icc 1 n ↦ A.φ₁ y = none)).card := rfl
  rw [remLeft, hβ]
  refine Finset.card_bij
    (fun m₁ hm₁ ↦ liftLeftPerm n σ₁ ⟨m₁, (Finset.mem_filter.mp hm₁).1⟩)
    (fun m₁ hm₁ ↦ by
      obtain ⟨_, _, hφ⟩ := Finset.mem_filter.mp hm₁
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ⟩)
    (fun m₁ _ m₁' _ heq ↦ congrArg Subtype.val ((liftLeftPerm n σ₁).injective heq))
    (fun y hy ↦ by
      obtain ⟨_, hyφ⟩ := Finset.mem_filter.mp hy
      exact ⟨((liftLeftPerm n σ₁).symm y : ℕ),
        Finset.mem_filter.mpr ⟨((liftLeftPerm n σ₁).symm y).2,
          ((liftLeftPerm n σ₁).symm y).2, by simpa using hyφ⟩,
        (liftLeftPerm n σ₁).apply_symm_apply y⟩)

lemma card_remRight_eq {n : ℕ} (A : BalancedAssignment n) (σ₂ : RightPerm n) :
    (remRight n A σ₂).card = A.betaStar₂ := by
  have hβ : A.betaStar₂ =
      (Finset.univ.filter (fun y : oddIntervalSet n ↦ A.φ₂ y = none)).card := rfl
  rw [remRight, hβ]
  refine Finset.card_bij
    (fun m₂ hm₂ ↦ liftRightPerm n σ₂ ⟨m₂, (Finset.mem_filter.mp hm₂).1⟩)
    (fun m₂ hm₂ ↦ by
      obtain ⟨_, _, hφ⟩ := Finset.mem_filter.mp hm₂
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ⟩)
    (fun m₂ _ m₂' _ heq ↦ congrArg Subtype.val ((liftRightPerm n σ₂).injective heq))
    (fun y hy ↦ by
      obtain ⟨_, hyφ⟩ := Finset.mem_filter.mp hy
      exact ⟨((liftRightPerm n σ₂).symm y : ℕ),
        Finset.mem_filter.mpr ⟨((liftRightPerm n σ₂).symm y).2,
          ((liftRightPerm n σ₂).symm y).2, by simpa using hyφ⟩,
        (liftRightPerm n σ₂).apply_symm_apply y⟩)

lemma disjoint_partLeft {n : ℕ} (A : BalancedAssignment n) (σ₁ : LeftPerm n)
    {p q : Finset ℕ × Finset ℕ} (hp : p ∈ disjSmallOddPairs n) (hq : q ∈ disjSmallOddPairs n)
    (hpq : p ≠ q) : Disjoint (partLeft n A σ₁ p) (partLeft n A σ₁ q) := by
  rw [mem_disjSmallOddPairs] at hp hq
  refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
  have h1 : x ∈ leftBucket n A σ₁ p.1 p.2 ∨ (p = (∅, ∅) ∧ x ∈ remLeft n A σ₁) := by
    dsimp only [partLeft] at hx1; split_ifs at hx1 with hp0
    · exact (Finset.mem_union.mp hx1).imp (fun h ↦ hp0 ▸ h) (fun h ↦ ⟨hp0, h⟩)
    · exact Or.inl hx1
  have h2 : x ∈ leftBucket n A σ₁ q.1 q.2 ∨ (q = (∅, ∅) ∧ x ∈ remLeft n A σ₁) := by
    dsimp only [partLeft] at hx2; split_ifs at hx2 with hq0
    · exact (Finset.mem_union.mp hx2).imp (fun h ↦ hq0 ▸ h) (fun h ↦ ⟨hq0, h⟩)
    · exact Or.inl hx2
  rcases h1 with hb1 | ⟨rfl, hr1⟩ <;> rcases h2 with hb2 | ⟨rfl, hr2⟩
  · obtain ⟨hxB1, _, hφ1⟩ := Finset.mem_filter.mp hb1
    obtain ⟨hxB2, _, hφ2⟩ := Finset.mem_filter.mp hb2
    have hS1 : p.1 = q.1 := by
      by_contra hne
      exact Finset.disjoint_left.mp (disjoint_classB hp.1.1 hq.1.1 hne) hxB1 hxB2
    have hS2 : p.2 = q.2 := Option.some.inj (hφ1.symm.trans hφ2)
    exact hpq (Prod.ext hS1 hS2)
  · obtain ⟨_, _, hφ1⟩ := Finset.mem_filter.mp hb1
    obtain ⟨_, hφ2⟩ := (Finset.mem_filter.mp hr2).2
    rw [hφ1] at hφ2; cases hφ2
  · obtain ⟨_, hφ1⟩ := (Finset.mem_filter.mp hr1).2
    obtain ⟨_, _, hφ2⟩ := Finset.mem_filter.mp hb2
    rw [hφ1] at hφ2; cases hφ2
  · exact hpq rfl

lemma biUnion_partLeft_eq {n : ℕ} {A : BalancedAssignment n}
    (hA : IsBalancedTemplate n A) (hk : 0 < paramK n) (σ₁ : LeftPerm n) :
    (disjSmallOddPairs n).biUnion (partLeft n A σ₁) = Finset.Icc 1 n := by
  ext m₁
  simp only [Finset.mem_biUnion]
  refine ⟨fun ⟨p, _, hm⟩ ↦ ?_, fun hm ↦ ?_⟩
  · dsimp only [partLeft] at hm; split_ifs at hm
    · rcases Finset.mem_union.mp hm with hb | hr
      · exact classB_subset_Icc n _ (Finset.mem_filter.mp hb).1
      · exact (Finset.mem_filter.mp hr).1
    · exact classB_subset_Icc n _ (Finset.mem_filter.mp hm).1
  · set S₁ := smallOddPrimeDivisors n m₁
    cases hφ : A.φ₁ (liftLeftPerm n σ₁ ⟨m₁, hm⟩) with
    | none =>
      refine ⟨(∅, ∅), empty_pair_mem_disjSmallOddPairs hk, ?_⟩
      simp only [partLeft, ↓reduceIte, Finset.mem_union, remLeft, Finset.mem_filter]
      exact Or.inr ⟨hm, hm, hφ⟩
    | some S₂ =>
      have hS₂ := hA.2.2.1 (liftLeftPerm n σ₁ ⟨m₁, hm⟩) S₂ hφ
      have hS₁card : S₁.card < paramK n := by
        by_contra hge
        have hGe : (liftLeftPerm n σ₁ ⟨m₁, hm⟩ : ℕ) ∈ classBGe n := by
          rw [mem_classBGe_iff]
          refine ⟨(liftLeftPerm n σ₁ ⟨m₁, hm⟩).2, ?_⟩
          change paramK n ≤ (smallOddPrimeDivisors n (applyLeftPermVal n σ₁ m₁)).card
          rw [smallOddPrimeDivisors_applyLeftPermVal]
          exact Nat.not_lt.mp hge
        rw [hA.1 _ hGe] at hφ; cases hφ
      have hS₁sub : S₁ ⊆ oddPrimesW n := smallOddPrimeDivisors_subset_oddPrimesW n m₁
      have hmB : m₁ ∈ classB n S₁ := (mem_classB_iff_smallOddPrimeDivisors hS₁sub).mpr ⟨hm, rfl⟩
      have hdisj : Disjoint S₁ S₂ := by
        by_contra hnd
        have hmB' : (liftLeftPerm n σ₁ ⟨m₁, hm⟩ : ℕ) ∈ classB n S₁ :=
          (liftLeftPerm_mem_classB_iff σ₁ hS₁sub ⟨m₁, hm⟩).mpr hmB
        exact (hA.2.2.2.2.1 S₁ S₂ hnd).1 _ hmB' hφ
      refine ⟨(S₁, S₂), mem_disjSmallOddPairs.mpr ⟨⟨hS₁sub, hS₁card⟩, hS₂, hdisj⟩, ?_⟩
      have hmem : m₁ ∈ leftBucket n A σ₁ S₁ S₂ := Finset.mem_filter.mpr ⟨hmB, hm, hφ⟩
      dsimp only [partLeft]; split_ifs with h0
      · rcases Prod.mk.inj h0 with ⟨h1, h2⟩; rw [h1, h2] at hmem; exact Finset.mem_union_left _ hmem
      · exact hmem

lemma disjoint_partRight {n : ℕ} (A : BalancedAssignment n) (σ₂ : RightPerm n)
    {p q : Finset ℕ × Finset ℕ} (hp : p ∈ disjSmallOddPairs n) (hq : q ∈ disjSmallOddPairs n)
    (hpq : p ≠ q) : Disjoint (partRight n A σ₂ p) (partRight n A σ₂ q) := by
  rw [mem_disjSmallOddPairs] at hp hq
  refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
  have h1 : x ∈ rightBucket n A σ₂ p.1 p.2 ∨ (p = (∅, ∅) ∧ x ∈ remRight n A σ₂) := by
    dsimp only [partRight] at hx1; split_ifs at hx1 with hp0
    · exact (Finset.mem_union.mp hx1).imp (fun h ↦ hp0 ▸ h) (fun h ↦ ⟨hp0, h⟩)
    · exact Or.inl hx1
  have h2 : x ∈ rightBucket n A σ₂ q.1 q.2 ∨ (q = (∅, ∅) ∧ x ∈ remRight n A σ₂) := by
    dsimp only [partRight] at hx2; split_ifs at hx2 with hq0
    · exact (Finset.mem_union.mp hx2).imp (fun h ↦ hq0 ▸ h) (fun h ↦ ⟨hq0, h⟩)
    · exact Or.inl hx2
  rcases h1 with hb1 | ⟨rfl, hr1⟩ <;> rcases h2 with hb2 | ⟨rfl, hr2⟩
  · obtain ⟨hxC1, _, hφ1⟩ := Finset.mem_filter.mp hb1
    obtain ⟨hxC2, _, hφ2⟩ := Finset.mem_filter.mp hb2
    have hS2 : p.2 = q.2 := by
      by_contra hne
      exact Finset.disjoint_left.mp (disjoint_classC hp.2.1.1 hq.2.1.1 hne) hxC1 hxC2
    have hS1 : p.1 = q.1 := Option.some.inj (hφ1.symm.trans hφ2)
    exact hpq (Prod.ext hS1 hS2)
  · obtain ⟨_, _, hφ1⟩ := Finset.mem_filter.mp hb1
    obtain ⟨_, hφ2⟩ := (Finset.mem_filter.mp hr2).2
    rw [hφ1] at hφ2; cases hφ2
  · obtain ⟨_, hφ1⟩ := (Finset.mem_filter.mp hr1).2
    obtain ⟨_, _, hφ2⟩ := Finset.mem_filter.mp hb2
    rw [hφ1] at hφ2; cases hφ2
  · exact hpq rfl

lemma biUnion_partRight_eq {n : ℕ} {A : BalancedAssignment n}
    (hA : IsBalancedTemplate n A) (hk : 0 < paramK n) (σ₂ : RightPerm n) :
    (disjSmallOddPairs n).biUnion (partRight n A σ₂) = oddIntervalSet n := by
  ext m₂
  simp only [Finset.mem_biUnion]
  refine ⟨fun ⟨p, _, hm⟩ ↦ ?_, fun hm ↦ ?_⟩
  · dsimp only [partRight] at hm; split_ifs at hm
    · rcases Finset.mem_union.mp hm with hb | hr
      · exact classC_subset_oddIntervalSet n _ (Finset.mem_filter.mp hb).1
      · exact (Finset.mem_filter.mp hr).1
    · exact classC_subset_oddIntervalSet n _ (Finset.mem_filter.mp hm).1
  · set S₂ := smallOddPrimeDivisors n m₂
    cases hφ : A.φ₂ (liftRightPerm n σ₂ ⟨m₂, hm⟩) with
    | none =>
      refine ⟨(∅, ∅), empty_pair_mem_disjSmallOddPairs hk, ?_⟩
      simp only [partRight, ↓reduceIte, Finset.mem_union, remRight, Finset.mem_filter]
      exact Or.inr ⟨hm, hm, hφ⟩
    | some S₁ =>
      have hS₁ := hA.2.2.2.1 (liftRightPerm n σ₂ ⟨m₂, hm⟩) S₁ hφ
      have hS₂card : S₂.card < paramK n := by
        by_contra hge
        have hGe : (liftRightPerm n σ₂ ⟨m₂, hm⟩ : ℕ) ∈ classCGe n := by
          rw [mem_classCGe_iff]
          refine ⟨(liftRightPerm n σ₂ ⟨m₂, hm⟩).2, ?_⟩
          change paramK n ≤ (smallOddPrimeDivisors n (applyRightPermVal n σ₂ m₂)).card
          rw [smallOddPrimeDivisors_applyRightPermVal]
          exact Nat.not_lt.mp hge
        rw [hA.2.1 _ hGe] at hφ; cases hφ
      have hS₂sub : S₂ ⊆ oddPrimesW n := smallOddPrimeDivisors_subset_oddPrimesW n m₂
      have hmC : m₂ ∈ classC n S₂ := (mem_classC_iff_smallOddPrimeDivisors hS₂sub).mpr ⟨hm, rfl⟩
      have hdisj : Disjoint S₁ S₂ := by
        by_contra hnd
        have hmC' : (liftRightPerm n σ₂ ⟨m₂, hm⟩ : ℕ) ∈ classC n S₂ :=
          (liftRightPerm_mem_classC_iff σ₂ hS₂sub ⟨m₂, hm⟩).mpr hmC
        exact (hA.2.2.2.2.1 S₁ S₂ hnd).2 _ hmC' hφ
      refine ⟨(S₁, S₂), mem_disjSmallOddPairs.mpr ⟨hS₁, ⟨hS₂sub, hS₂card⟩, hdisj⟩, ?_⟩
      have hmem : m₂ ∈ rightBucket n A σ₂ S₁ S₂ := Finset.mem_filter.mpr ⟨hmC, hm, hφ⟩
      dsimp only [partRight]; split_ifs with h0
      · rcases Prod.mk.inj h0 with ⟨h1, h2⟩; rw [h1, h2] at hmem; exact Finset.mem_union_left _ hmem
      · exact hmem

lemma disjoint_leftBucket_remLeft {n : ℕ} (A : BalancedAssignment n) (σ₁ : LeftPerm n)
    (S₁ S₂ : Finset ℕ) : Disjoint (leftBucket n A σ₁ S₁ S₂) (remLeft n A σ₁) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    obtain ⟨_, _, hφ1⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, hφ2⟩ := (Finset.mem_filter.mp h2).2
    rw [hφ1] at hφ2; cases hφ2

lemma disjoint_rightBucket_remRight {n : ℕ} (A : BalancedAssignment n) (σ₂ : RightPerm n)
    (S₁ S₂ : Finset ℕ) : Disjoint (rightBucket n A σ₂ S₁ S₂) (remRight n A σ₂) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    obtain ⟨_, _, hφ1⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, hφ2⟩ := (Finset.mem_filter.mp h2).2
    rw [hφ1] at hφ2; cases hφ2

lemma betaStar₁_eq_betaStar₂ {n : ℕ} {A : BalancedAssignment n}
    (hA : IsBalancedTemplate n A) (hk : 0 < paramK n) :
    A.betaStar₁ = A.betaStar₂ := by
  classical
  let σ₁ : LeftPerm n := fun _ ↦ Equiv.refl _
  let σ₂ : RightPerm n := fun _ ↦ Equiv.refl _
  have hsumL : ∑ p ∈ disjSmallOddPairs n, (partLeft n A σ₁ p).card = n := by
    rw [← Finset.card_biUnion (fun _ hp _ hq hpq ↦ disjoint_partLeft A σ₁ hp hq hpq),
      biUnion_partLeft_eq hA hk σ₁, Nat.card_Icc]
    omega
  have hsumR : ∑ p ∈ disjSmallOddPairs n, (partRight n A σ₂ p).card = n := by
    rw [← Finset.card_biUnion (fun _ hp _ hq hpq ↦ disjoint_partRight A σ₂ hp hq hpq),
      biUnion_partRight_eq hA hk σ₂, card_oddIntervalSet]
  have hdiff : ∑ p ∈ disjSmallOddPairs n, (partLeft n A σ₁ p).card =
      ∑ p ∈ disjSmallOddPairs n, (partRight n A σ₂ p).card := hsumL.trans hsumR.symm
  have hterm : ∀ p ∈ disjSmallOddPairs n, p ≠ ((∅ : Finset ℕ), (∅ : Finset ℕ)) →
      (partLeft n A σ₁ p).card = (partRight n A σ₂ p).card := fun p hp hne ↦ by
    rw [mem_disjSmallOddPairs] at hp
    simp only [partLeft, partRight, ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))]
    rw [card_leftBucket_eq_beta hA σ₁ hp.1.1 hp.2.1.1 hp.1.2 hp.2.1.2,
      card_rightBucket_eq_beta hA σ₂ hp.1.1 hp.2.1.1 hp.1.2 hp.2.1.2]
  have h0 := empty_pair_mem_disjSmallOddPairs hk
  rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h0] at hdiff
  have hrest : ∑ p ∈ (disjSmallOddPairs n).erase (∅, ∅), (partLeft n A σ₁ p).card =
      ∑ p ∈ (disjSmallOddPairs n).erase (∅, ∅), (partRight n A σ₂ p).card :=
    Finset.sum_congr rfl fun p hp ↦
      hterm p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp)
  rw [hrest] at hdiff
  have heq0 : (partLeft n A σ₁ (∅, ∅)).card = (partRight n A σ₂ (∅, ∅)).card := by omega
  simp only [partLeft, partRight, ↓reduceIte] at heq0
  rw [Finset.card_union_of_disjoint (disjoint_leftBucket_remLeft A σ₁ ∅ ∅),
    Finset.card_union_of_disjoint (disjoint_rightBucket_remRight A σ₂ ∅ ∅),
    card_leftBucket_eq_beta hA σ₁ (Finset.empty_subset _) (Finset.empty_subset _) hk hk,
    card_rightBucket_eq_beta hA σ₂ (Finset.empty_subset _) (Finset.empty_subset _) hk hk,
    card_remLeft_eq, card_remRight_eq] at heq0
  omega

lemma card_partLeft_eq_card_partRight {n : ℕ} {A : BalancedAssignment n}
    (hA : IsBalancedTemplate n A) (hk : 0 < paramK n)
    (σ₁ : LeftPerm n) (σ₂ : RightPerm n) {p : Finset ℕ × Finset ℕ}
    (hp : p ∈ disjSmallOddPairs n) :
    (partLeft n A σ₁ p).card = (partRight n A σ₂ p).card := by
  rw [mem_disjSmallOddPairs] at hp
  dsimp only [partLeft, partRight]
  split_ifs with hp0
  · subst hp0
    rw [Finset.card_union_of_disjoint (disjoint_leftBucket_remLeft A σ₁ ∅ ∅),
      Finset.card_union_of_disjoint (disjoint_rightBucket_remRight A σ₂ ∅ ∅),
      card_leftBucket_eq_beta hA σ₁ (Finset.empty_subset _) (Finset.empty_subset _) hk hk,
      card_rightBucket_eq_beta hA σ₂ (Finset.empty_subset _) (Finset.empty_subset _) hk hk,
      card_remLeft_eq, card_remRight_eq, betaStar₁_eq_betaStar₂ hA hk]
  · rw [card_leftBucket_eq_beta hA σ₁ hp.1.1 hp.2.1.1 hp.1.2 hp.2.1.2,
      card_rightBucket_eq_beta hA σ₂ hp.1.1 hp.2.1.1 hp.1.2 hp.2.1.2]

end

private noncomputable def sigmaPartitionEquiv {α : Type*} [DecidableEq α]
    (s : Finset α) (P : α → Finset ℕ)
    (hdisj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (P a) (P b))
    (U : Finset ℕ) (hunion : s.biUnion P = U) :
    (Σ a : s, P a.1) ≃ U :=
  Equiv.ofBijective
    (fun z ↦ ⟨(z.2 : ℕ), hunion ▸ Finset.mem_biUnion.mpr ⟨z.1.1, z.1.2, z.2.2⟩⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun ⟨⟨a₁, ha₁⟩, ⟨x₁, hx₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨x₂, hx₂⟩⟩ heq ↦ by
        have hval : x₁ = x₂ := congrArg Subtype.val heq
        subst hval
        have ha : a₁ = a₂ := by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj a₁ ha₁ a₂ ha₂ hne) hx₁ hx₂
        subst ha; rfl,
      by
        rw [Fintype.card_sigma, Fintype.card_coe, ← hunion,
          Finset.card_biUnion (fun a ha b hb hab ↦ hdisj a ha b hb hab)]
        exact (Finset.sum_coe_sort s (fun a ↦ Fintype.card (P a))).trans
          (Finset.sum_congr rfl fun a _ ↦ Fintype.card_coe (P a))⟩)

private noncomputable def glueMatchingToOddBij {n : ℕ} {A : BalancedAssignment n}
    (hA : IsBalancedTemplate n A) (hk : 0 < paramK n)
    {σ₁ : LeftPerm n} {σ₂ : RightPerm n} (π : ValidMatching n A σ₁ σ₂) :
    {f : oddIntervalSet n ≃ Finset.Icc 1 n // IsCoprimeOddBij f} := by
  let eL := sigmaPartitionEquiv (disjSmallOddPairs n) (partLeft n A σ₁)
    (fun _ hp _ hq hpq ↦ disjoint_partLeft A σ₁ hp hq hpq)
    (Finset.Icc 1 n) (biUnion_partLeft_eq hA hk σ₁)
  let eR := sigmaPartitionEquiv (disjSmallOddPairs n) (partRight n A σ₂)
    (fun _ hp _ hq hpq ↦ disjoint_partRight A σ₂ hp hq hpq)
    (oddIntervalSet n) (biUnion_partRight_eq hA hk σ₂)
  let g : Finset.Icc 1 n ≃ oddIntervalSet n :=
    eL.symm.trans ((Equiv.sigmaCongrRight fun p ↦ (π p).1).trans eR)
  refine ⟨g.symm, fun j ↦ ?_⟩
  have hcop := (π (eL.symm (g.symm j)).1).2 (eL.symm (g.symm j)).2
  have hcoeL : ((eL.symm (g.symm j)).2 : ℕ) = (g.symm j : ℕ) :=
    congrArg Subtype.val (eL.apply_symm_apply (g.symm j))
  have hcoeR : (((π (eL.symm (g.symm j)).1).1 (eL.symm (g.symm j)).2) : ℕ) = (j : ℕ) :=
    congrArg Subtype.val (g.apply_symm_apply j)
  rw [hcoeL, hcoeR] at hcop
  exact hcop.symm

private lemma glueMatchingToOddBij_symm_apply_coe {n : ℕ} {A : BalancedAssignment n}
    (hA : IsBalancedTemplate n A) (hk : 0 < paramK n)
    {σ₁ : LeftPerm n} {σ₂ : RightPerm n} (π : ValidMatching n A σ₁ σ₂)
    (p : disjSmallOddPairs n) (x : partLeft n A σ₁ p.1)
    (hmI : (x : ℕ) ∈ Finset.Icc 1 n) :
    ((glueMatchingToOddBij hA hk π).1.symm ⟨(x : ℕ), hmI⟩ : ℕ) = (((π p).1 x) : ℕ) := by
  dsimp only [glueMatchingToOddBij, Equiv.symm_symm]
  let eL := sigmaPartitionEquiv (disjSmallOddPairs n) (partLeft n A σ₁)
    (fun _ hp _ hq hpq ↦ disjoint_partLeft A σ₁ hp hq hpq)
    (Finset.Icc 1 n) (biUnion_partLeft_eq hA hk σ₁)
  let eR := sigmaPartitionEquiv (disjSmallOddPairs n) (partRight n A σ₂)
    (fun _ hp _ hq hpq ↦ disjoint_partRight A σ₂ hp hq hpq)
    (oddIntervalSet n) (biUnion_partRight_eq hA hk σ₂)
  have heL : eL.symm ⟨(x : ℕ), hmI⟩ = ⟨p, x⟩ := by
    have hsub : (⟨(x : ℕ), hmI⟩ : Finset.Icc 1 n) = eL ⟨p, x⟩ := Subtype.ext rfl
    exact eL.injective ((eL.apply_symm_apply _).trans hsub)
  change (eR (Equiv.sigmaCongrRight (fun q ↦ (π q).1) (eL.symm ⟨(x : ℕ), hmI⟩)) : ℕ) = _
  rw [heL, Equiv.sigmaCongrRight_apply]
  rfl

private lemma glueMatchingToOddBij_symm_mem {n : ℕ} {A : BalancedAssignment n}
    (hA : IsBalancedTemplate n A) (hk : 0 < paramK n)
    {σ₁ : LeftPerm n} {σ₂ : RightPerm n} (π : ValidMatching n A σ₁ σ₂)
    {p : Finset ℕ × Finset ℕ} (hp : p ∈ disjSmallOddPairs n)
    {m₁ : Finset.Icc 1 n} (hm₁ : (m₁ : ℕ) ∈ partLeft n A σ₁ p) :
    ((glueMatchingToOddBij hA hk π).1.symm m₁ : ℕ) ∈ partRight n A σ₂ p := by
  have heq := glueMatchingToOddBij_symm_apply_coe hA hk π ⟨p, hp⟩ ⟨(m₁ : ℕ), hm₁⟩ m₁.2
  rw [heq]
  exact ((π ⟨p, hp⟩).1 ⟨(m₁ : ℕ), hm₁⟩).2

private lemma card_perm_mapsTo_parts_le {α : Type*} [Fintype α] [DecidableEq α]
    {ι : Type*} [Fintype ι]
    (s t : ι → Finset α)
    (_hs_disj : ∀ i j, i ≠ j → Disjoint (s i) (s j))
    (hs_univ : Finset.univ.biUnion s = Finset.univ)
    (hcard : ∀ i, (s i).card = (t i).card) :
    (Finset.univ.filter (fun σ : Equiv.Perm α ↦ ∀ i, ∀ x ∈ s i, σ x ∈ t i)).card ≤
      ∏ i : ι, (s i).card.factorial := by
  classical
  let φ : {σ : Equiv.Perm α // ∀ i, ∀ x ∈ s i, σ x ∈ t i} → (∀ i : ι, s i ≃ t i) :=
    fun ⟨σ, hσ⟩ i ↦
      (Equiv.ofBijective (fun x : s i ↦ (⟨σ x.1, hσ i x.1 x.2⟩ : t i))
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun x y h ↦ Subtype.ext (σ.injective (congrArg Subtype.val h)),
            by simp [hcard i]⟩))
  have hφ_inj : Function.Injective φ := by
    rintro ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩ heq
    apply Subtype.ext; ext x
    have hx : x ∈ Finset.univ.biUnion s := by rw [hs_univ]; exact Finset.mem_univ x
    rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩
    have hi := congrFun heq i
    have hxi' := congrArg (fun e : s i ≃ t i ↦ (e ⟨x, hxi⟩ : α)) hi
    simpa [φ] using hxi'
  have hle : Fintype.card {σ : Equiv.Perm α // ∀ i, ∀ x ∈ s i, σ x ∈ t i} ≤
      Fintype.card (∀ i : ι, s i ≃ t i) := Fintype.card_le_of_injective φ hφ_inj
  rw [Fintype.card_subtype, Fintype.card_pi] at hle
  refine hle.trans_eq (Finset.prod_congr rfl fun i _ ↦ ?_)
  have heq_card : Fintype.card (s i) = Fintype.card (t i) := by
    simp only [Fintype.card_coe, hcard i]
  rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) (Fintype.equivOfCardEq heq_card).symm),
    Fintype.card_perm, Fintype.card_coe]

private lemma prod_factorial_le_sum_factorial {ι : Type*} (s : Finset ι) (a : ι → ℕ) :
    ∏ i ∈ s, (a i).factorial ≤ (∑ i ∈ s, a i).factorial := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hfac : (a i).factorial * (∑ j ∈ s, a j).factorial ≤
        (a i + ∑ j ∈ s, a j).factorial := by
      have hpos : 1 ≤ (a i + ∑ j ∈ s, a j).choose (a i) :=
        Nat.choose_pos (Nat.le_add_right _ _)
      calc (a i).factorial * (∑ j ∈ s, a j).factorial
          ≤ (a i + ∑ j ∈ s, a j).choose (a i) * ((a i).factorial * (∑ j ∈ s, a j).factorial) := by
            simpa using Nat.mul_le_mul_right ((a i).factorial * (∑ j ∈ s, a j).factorial) hpos
        _ = (a i + ∑ j ∈ s, a j).factorial := by
            have h := Nat.choose_mul_factorial_mul_factorial
              (Nat.le_add_right (a i) (∑ j ∈ s, a j))
            rwa [Nat.add_sub_cancel_left, mul_assoc] at h
    exact (Nat.mul_le_mul_left _ ih).trans hfac

private lemma card_bucketPerm_fiber_le {n : ℕ}
    (U : Finset ℕ) (B : Finset ℕ → Finset ℕ) (φ : U → Option (Finset ℕ))
    (hB_sub : ∀ S, B S ⊆ U)
    (hB_disj : ∀ {S₁ S₂ : Finset ℕ}, S₁ ⊆ oddPrimesW n → S₂ ⊆ oddPrimesW n → S₁ ≠ S₂ →
      Disjoint (B S₁) (B S₂))
    (hφ_some : ∀ (x : U) (T : Finset ℕ), φ x = some T → T ⊆ oddPrimesW n ∧ T.card < paramK n)
    (hφ_disj : ∀ (S T : Finset ℕ), ¬ Disjoint S T → ∀ x : U, (x : ℕ) ∈ B S → φ x ≠ some T)
    (β_fn : Finset ℕ → Finset ℕ → ℕ)
    (hβ_eq : ∀ S₁ S₂ : Finset ℕ, S₁ ⊆ oddPrimesW n → S₂ ⊆ oddPrimesW n →
      S₁.card < paramK n → S₂.card < paramK n →
        β_fn S₁ S₂ = (Finset.univ.filter (fun x : U ↦ (x : ℕ) ∈ B S₁ ∧ φ x = some S₂)).card ∧
        (¬ Disjoint S₁ S₂ → β_fn S₁ S₂ = 0))
    (betaStar : ℕ)
    (rem : ((S : smallOddSubsets n) → Equiv.Perm (B S.1)) → Finset ℕ)
    (hcard_rem : ∀ σ, (rem σ).card = betaStar)
    (bucket : ((S : smallOddSubsets n) → Equiv.Perm (B S.1)) → Finset ℕ → Finset ℕ → Finset ℕ)
    (hrem_iff : ∀ σ (S : smallOddSubsets n) (x : B S.1),
      (x : ℕ) ∈ rem σ ↔ φ ⟨(σ S x : ℕ), hB_sub S.1 (σ S x).2⟩ = none)
    (hbucket_iff : ∀ σ (S₁ S₂ : smallOddSubsets n) (x : B S₁.1),
      (x : ℕ) ∈ bucket σ S₁.1 S₂.1 ↔ φ ⟨(σ S₁ x : ℕ), hB_sub S₁.1 (σ S₁ x).2⟩ = some S₂.1)
    (R_tgt : Finset ℕ) (B_tgt : Finset ℕ → Finset ℕ → Finset ℕ) :
    (Finset.univ.filter (fun σ : (S : smallOddSubsets n) → Equiv.Perm (B S.1) ↦
        rem σ = R_tgt ∧
        ∀ p ∈ disjSmallOddPairs n, bucket σ p.1 p.2 = B_tgt p.1 p.2)).card ≤
      betaStar.factorial * ∏ p ∈ disjSmallOddPairs n, (β_fn p.1 p.2).factorial := by
  classical
  by_cases hne : (Finset.univ.filter (fun σ : (S : smallOddSubsets n) → Equiv.Perm (B S.1) ↦
      rem σ = R_tgt ∧
      ∀ p ∈ disjSmallOddPairs n, bucket σ p.1 p.2 = B_tgt p.1 p.2)).Nonempty
  · obtain ⟨σ₀, hσ₀⟩ := hne
    obtain ⟨hR₀, hB₀⟩ := (Finset.mem_filter.mp hσ₀).2
    let s : ∀ S₁ : smallOddSubsets n, Option (smallOddSubsets n) → Finset (B S₁.1) :=
      fun S₁ opt ↦ match opt with
      | none => (Finset.univ : Finset (B S₁.1)).filter (fun x ↦ (x : ℕ) ∈ R_tgt)
      | some S₂ => (Finset.univ : Finset (B S₁.1)).filter (fun x ↦ (x : ℕ) ∈ bucket σ₀ S₁.1 S₂.1)
    let t : ∀ S₁ : smallOddSubsets n, Option (smallOddSubsets n) → Finset (B S₁.1) :=
      fun S₁ opt ↦ match opt with
      | none => (Finset.univ : Finset (B S₁.1)).filter
          (fun x ↦ φ ⟨(x : ℕ), hB_sub S₁.1 x.2⟩ = none)
      | some S₂ => (Finset.univ : Finset (B S₁.1)).filter
          (fun x ↦ φ ⟨(x : ℕ), hB_sub S₁.1 x.2⟩ = some S₂.1)
    have hcard_st : ∀ (S₁ : smallOddSubsets n) (opt : Option (smallOddSubsets n)),
        (s S₁ opt).card = (t S₁ opt).card := by
      intro S₁ opt
      rcases opt with _ | S₂
      · exact Finset.card_bij (fun x _ ↦ σ₀ S₁ x)
          (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hrem_iff σ₀ S₁ x).mp (hR₀ ▸ (Finset.mem_filter.mp hx).2)⟩)
          (fun _ _ _ _ heq ↦ (σ₀ S₁).injective heq)
          (fun y hy ↦ ⟨(σ₀ S₁).symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hy' : φ ⟨(σ₀ S₁ ((σ₀ S₁).symm y) : ℕ),
                hB_sub S₁.1 (σ₀ S₁ ((σ₀ S₁).symm y)).2⟩ = none := by
              simp only [Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp hy).2
            exact hR₀ ▸ (hrem_iff σ₀ S₁ ((σ₀ S₁).symm y)).mpr hy'⟩,
            (σ₀ S₁).apply_symm_apply y⟩)
      · exact Finset.card_bij (fun x _ ↦ σ₀ S₁ x)
          (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hbucket_iff σ₀ S₁ S₂ x).mp (Finset.mem_filter.mp hx).2⟩)
          (fun _ _ _ _ heq ↦ (σ₀ S₁).injective heq)
          (fun y hy ↦ ⟨(σ₀ S₁).symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hy' : φ ⟨(σ₀ S₁ ((σ₀ S₁).symm y) : ℕ),
                hB_sub S₁.1 (σ₀ S₁ ((σ₀ S₁).symm y)).2⟩ = some S₂.1 := by
              simp only [Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp hy).2
            exact (hbucket_iff σ₀ S₁ S₂ ((σ₀ S₁).symm y)).mpr hy'⟩,
            (σ₀ S₁).apply_symm_apply y⟩)
    have hsub_pi : (Finset.univ.filter (fun σ : (S : smallOddSubsets n) → Equiv.Perm (B S.1) ↦
        rem σ = R_tgt ∧
        ∀ p ∈ disjSmallOddPairs n, bucket σ p.1 p.2 = B_tgt p.1 p.2)).card ≤
        ∏ S₁ : smallOddSubsets n,
          (Finset.univ.filter (fun τ : Equiv.Perm (B S₁.1) ↦
            ∀ (opt : Option (smallOddSubsets n)), ∀ x ∈ s S₁ opt, τ x ∈ t S₁ opt)).card := by
      simp_rw [← Fintype.card_subtype]
      rw [← Fintype.card_pi]
      let S_good := {σ : (S : smallOddSubsets n) → Equiv.Perm (B S.1) //
        rem σ = R_tgt ∧
        ∀ p ∈ disjSmallOddPairs n, bucket σ p.1 p.2 = B_tgt p.1 p.2}
      let f : S_good → ∀ S₁ : smallOddSubsets n,
          {τ : Equiv.Perm (B S₁.1) //
            ∀ (opt : Option (smallOddSubsets n)), ∀ x ∈ s S₁ opt, τ x ∈ t S₁ opt} :=
        fun ⟨σ, hR₁, hB₁⟩ S₁ ↦ ⟨σ S₁, fun opt x hx ↦ by
          rcases opt with _ | S₂
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (hrem_iff σ S₁ x).mp (hR₁ ▸ (Finset.mem_filter.mp hx).2)⟩
          · have hx0 : (x : ℕ) ∈ bucket σ₀ S₁.1 S₂.1 := (Finset.mem_filter.mp hx).2
            have hdisj : Disjoint S₁.1 S₂.1 := by
              by_contra hnd
              exact hφ_disj S₁.1 S₂.1 hnd _ (σ₀ S₁ x).2 ((hbucket_iff σ₀ S₁ S₂ x).mp hx0)
            have hp : (S₁.1, S₂.1) ∈ disjSmallOddPairs n :=
              mem_disjSmallOddPairs.mpr ⟨mem_smallOddSubsets.mp S₁.2,
                mem_smallOddSubsets.mp S₂.2, hdisj⟩
            have hx1 : (x : ℕ) ∈ bucket σ S₁.1 S₂.1 :=
              (hB₁ (S₁.1, S₂.1) hp).trans (hB₀ (S₁.1, S₂.1) hp).symm ▸ hx0
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hbucket_iff σ S₁ S₂ x).mp hx1⟩⟩
      exact Fintype.card_le_of_injective f fun ⟨σ₁, _⟩ ⟨σ₂, _⟩ heq ↦
        Subtype.ext (funext fun S₁ ↦ congrArg Subtype.val (congrFun heq S₁))
    have hprod_each : ∀ S₁ : smallOddSubsets n,
        (Finset.univ.filter (fun τ : Equiv.Perm (B S₁.1) ↦
          ∀ (opt : Option (smallOddSubsets n)), ∀ x ∈ s S₁ opt, τ x ∈ t S₁ opt)).card ≤
          (s S₁ none).card.factorial *
            ∏ S₂ : smallOddSubsets n, (s S₁ (some S₂)).card.factorial := by
      intro S₁
      refine (card_perm_mapsTo_parts_le (s S₁) (t S₁) (fun i j hij ↦ Finset.disjoint_left.mpr
        fun x hxi hxj ↦ ?_) (by
        ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
        cases hφ : φ ⟨(σ₀ S₁ x : ℕ), hB_sub S₁.1 (σ₀ S₁ x).2⟩ with
        | none => exact ⟨none, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hR₀ ▸ (hrem_iff σ₀ S₁ x).mpr hφ⟩⟩
        | some T =>
          have hT := hφ_some _ T hφ
          exact ⟨some ⟨T, mem_smallOddSubsets.mpr hT⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hbucket_iff σ₀ S₁ ⟨T, mem_smallOddSubsets.mpr hT⟩ x).mpr hφ⟩⟩)
        (hcard_st S₁)).trans_eq (by simp [Fintype.prod_option])
      rcases i with _ | S₂ <;> rcases j with _ | S₂'
      · exact False.elim (hij rfl)
      · have h1 := (hrem_iff σ₀ S₁ x).mp (hR₀ ▸ (Finset.mem_filter.mp hxi).2)
        have h2 := (hbucket_iff σ₀ S₁ S₂' x).mp (Finset.mem_filter.mp hxj).2
        rw [h1] at h2; cases h2
      · have h1 := (hbucket_iff σ₀ S₁ S₂ x).mp (Finset.mem_filter.mp hxi).2
        have h2 := (hrem_iff σ₀ S₁ x).mp (hR₀ ▸ (Finset.mem_filter.mp hxj).2)
        rw [h1] at h2; cases h2
      · have h1 := (hbucket_iff σ₀ S₁ S₂ x).mp (Finset.mem_filter.mp hxi).2
        have h2 := (hbucket_iff σ₀ S₁ S₂' x).mp (Finset.mem_filter.mp hxj).2
        rw [h1] at h2
        exact hij (congrArg some (Subtype.ext (Option.some.inj h2)))
    have hnone_sum : ∑ S₁ : smallOddSubsets n, (s S₁ none).card ≤ betaStar := by
      have hle : ∑ S₁ : smallOddSubsets n, (s S₁ none).card ≤ (rem σ₀).card := by
        have hmap_card : ∀ S₁ : smallOddSubsets n,
            (s S₁ none).card = ((s S₁ none).map (Function.Embedding.subtype _)).card :=
          fun S₁ ↦ (Finset.card_map _).symm
        simp_rw [hmap_card]
        rw [← Finset.card_biUnion (fun S₁ _ S₁' _ hne ↦ Finset.disjoint_left.mpr fun m hm1 hm2 ↦ by
          rcases Finset.mem_map.mp hm1 with ⟨x₁, _, hx1_eq⟩
          rcases Finset.mem_map.mp hm2 with ⟨x₂, _, hx2_eq⟩
          simp only [Function.Embedding.coe_subtype] at hx1_eq hx2_eq
          have hval : (x₂ : ℕ) = (x₁ : ℕ) := hx2_eq.trans hx1_eq.symm
          exact Finset.disjoint_left.mp
            (hB_disj (mem_smallOddSubsets.mp S₁.2).1 (mem_smallOddSubsets.mp S₁'.2).1
              (Subtype.coe_ne_coe.mpr hne)) x₁.2 (hval ▸ x₂.2))]
        refine Finset.card_le_card fun m hm ↦ ?_
        rcases Finset.mem_biUnion.mp hm with ⟨S₁, _, hm'⟩
        rcases Finset.mem_map.mp hm' with ⟨x, hx, rfl⟩
        exact hR₀ ▸ (Finset.mem_filter.mp hx).2
      exact hle.trans_eq (hcard_rem σ₀)
    have hbeta_prod :
        (∏ S₁ : smallOddSubsets n, ∏ S₂ : smallOddSubsets n, (s S₁ (some S₂)).card.factorial) =
          ∏ p ∈ disjSmallOddPairs n, (β_fn p.1 p.2).factorial := by
      have hterm : ∀ (S₁ S₂ : smallOddSubsets n),
          (s S₁ (some S₂)).card.factorial = (β_fn S₁.1 S₂.1).factorial := fun S₁ S₂ ↦ by
        congr 1
        have hS₁' := mem_smallOddSubsets.mp S₁.2
        have hS₂' := mem_smallOddSubsets.mp S₂.2
        rw [hcard_st S₁ (some S₂), (hβ_eq S₁.1 S₂.1 hS₁'.1 hS₂'.1 hS₁'.2 hS₂'.2).1]
        refine Finset.card_bij (fun (x : B S₁.1) _ ↦ (⟨(x : ℕ), hB_sub S₁.1 x.2⟩ : U))
          (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, (Finset.mem_filter.mp hx).2⟩)
          (fun x₁ _ x₂ _ heq ↦ Subtype.ext (congrArg (fun u : U ↦ (u : ℕ)) heq))
          (fun y hy ↦ by
            obtain ⟨_, hyB, hyφ⟩ := Finset.mem_filter.mp hy
            exact ⟨⟨(y : ℕ), hyB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyφ⟩, Subtype.ext rfl⟩)
      simp_rw [hterm]
      rw [← Finset.prod_product']
      have hbij_prod :
          (∏ p ∈ (Finset.univ : Finset (smallOddSubsets n)) ×ˢ
              (Finset.univ : Finset (smallOddSubsets n)),
              (β_fn (p.1 : Finset ℕ) (p.2 : Finset ℕ)).factorial) =
            ∏ q ∈ (smallOddSubsets n) ×ˢ (smallOddSubsets n), (β_fn q.1 q.2).factorial :=
        Finset.prod_bij (fun (p : smallOddSubsets n × smallOddSubsets n) _ ↦
            ((p.1 : Finset ℕ), (p.2 : Finset ℕ)))
          (fun p _ ↦ Finset.mem_product.mpr ⟨p.1.2, p.2.2⟩)
          (fun p₁ _ p₂ _ heq ↦ Prod.ext (Subtype.ext (congrArg Prod.fst heq))
            (Subtype.ext (congrArg Prod.snd heq)))
          (fun q hq ↦ by
            obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
            exact ⟨⟨⟨q.1, hq1⟩, ⟨q.2, hq2⟩⟩, Finset.mem_univ _, rfl⟩)
          (fun p _ ↦ rfl)
      rw [hbij_prod]
      have hsub : disjSmallOddPairs n ⊆ (smallOddSubsets n) ×ˢ (smallOddSubsets n) :=
        Finset.filter_subset _ _
      exact (Finset.prod_subset (f := fun p : Finset ℕ × Finset ℕ ↦ (β_fn p.1 p.2).factorial)
        hsub (fun ⟨S₁, S₂⟩ hp hpnot ↦ by
          have hnd : ¬ Disjoint S₁ S₂ := fun hd ↦ hpnot (Finset.mem_filter.mpr ⟨hp, hd⟩)
          have hp' := Finset.mem_product.mp hp
          have hS₁' := mem_smallOddSubsets.mp hp'.1
          have hS₂' := mem_smallOddSubsets.mp hp'.2
          rw [(hβ_eq S₁ S₂ hS₁'.1 hS₂'.1 hS₁'.2 hS₂'.2).2 hnd, Nat.factorial_zero])).symm
    calc (Finset.univ.filter (fun σ : (S : smallOddSubsets n) → Equiv.Perm (B S.1) ↦
            rem σ = R_tgt ∧
            ∀ p ∈ disjSmallOddPairs n, bucket σ p.1 p.2 = B_tgt p.1 p.2)).card
        ≤ ∏ S₁ : smallOddSubsets n,
            (Finset.univ.filter (fun τ : Equiv.Perm (B S₁.1) ↦
              ∀ (opt : Option (smallOddSubsets n)), ∀ x ∈ s S₁ opt, τ x ∈ t S₁ opt)).card :=
          hsub_pi
      _ ≤ ∏ S₁ : smallOddSubsets n, ((s S₁ none).card.factorial *
            ∏ S₂ : smallOddSubsets n, (s S₁ (some S₂)).card.factorial) :=
          Finset.prod_le_prod fun S₁ _ ↦ hprod_each S₁
      _ = (∏ S₁ : smallOddSubsets n, (s S₁ none).card.factorial) *
            ∏ S₁ : smallOddSubsets n, ∏ S₂ : smallOddSubsets n, (s S₁ (some S₂)).card.factorial :=
          Finset.prod_mul_distrib
      _ ≤ betaStar.factorial * ∏ p ∈ disjSmallOddPairs n, (β_fn p.1 p.2).factorial := by
          rw [hbeta_prod]
          exact Nat.mul_le_mul_right _
            ((prod_factorial_le_sum_factorial Finset.univ _).trans
              (Nat.factorial_le hnone_sum))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

private lemma card_leftPerm_fiber_le {n : ℕ} {A : BalancedAssignment n}
    (hA : IsBalancedTemplate n A) (R_B : Finset ℕ) (B_tgt : Finset ℕ → Finset ℕ → Finset ℕ) :
    (Finset.univ.filter (fun σ₁ : LeftPerm n ↦
        remLeft n A σ₁ = R_B ∧
        ∀ p ∈ disjSmallOddPairs n, leftBucket n A σ₁ p.1 p.2 = B_tgt p.1 p.2)).card ≤
      A.betaStar₁.factorial * ∏ p ∈ disjSmallOddPairs n, (A.β p.1 p.2).factorial :=
  card_bucketPerm_fiber_le (Finset.Icc 1 n) (classB n) A.φ₁
    (classB_subset_Icc n) (fun h1 h2 hne ↦ disjoint_classB h1 h2 hne)
    hA.2.2.1 (fun S T hnd ↦ (hA.2.2.2.2.1 S T hnd).1)
    A.β (fun S₁ S₂ h1 h2 hc1 hc2 ↦ ⟨(hA.2.2.2.2.2.1 S₁ S₂ h1 h2 hc1 hc2).1,
      (hA.2.2.2.2.2.1 S₁ S₂ h1 h2 hc1 hc2).2.2⟩)
    A.betaStar₁ (remLeft n A) (card_remLeft_eq A) (leftBucket n A)
    (fun σ S x ↦ by
      simp only [remLeft, Finset.mem_filter]
      have hlift : liftLeftPerm n σ ⟨(x : ℕ), classB_subset_Icc n S.1 x.2⟩ =
          ⟨(σ S x : ℕ), classB_subset_Icc n S.1 (σ S x).2⟩ :=
        Subtype.ext (liftLeftPerm_coe_bucket σ S.2 x)
      exact ⟨fun ⟨_, _, hφ⟩ ↦ by rwa [hlift] at hφ,
        fun hφ ↦ ⟨classB_subset_Icc n S.1 x.2, classB_subset_Icc n S.1 x.2, by rwa [hlift]⟩⟩)
    (fun σ S₁ S₂ x ↦ by
      simp only [leftBucket, Finset.mem_filter, x.2, true_and]
      have hlift : liftLeftPerm n σ ⟨(x : ℕ), classB_subset_Icc n S₁.1 x.2⟩ =
          ⟨(σ S₁ x : ℕ), classB_subset_Icc n S₁.1 (σ S₁ x).2⟩ :=
        Subtype.ext (liftLeftPerm_coe_bucket σ S₁.2 x)
      exact ⟨fun ⟨_, hφ⟩ ↦ by rwa [hlift] at hφ,
        fun hφ ↦ ⟨classB_subset_Icc n S₁.1 x.2, by rwa [hlift]⟩⟩)
    R_B B_tgt

private lemma card_rightPerm_fiber_le {n : ℕ} {A : BalancedAssignment n}
    (hA : IsBalancedTemplate n A) (R_C : Finset ℕ) (C_tgt : Finset ℕ → Finset ℕ → Finset ℕ) :
    (Finset.univ.filter (fun σ₂ : RightPerm n ↦
        remRight n A σ₂ = R_C ∧
        ∀ p ∈ disjSmallOddPairs n, rightBucket n A σ₂ p.1 p.2 = C_tgt p.1 p.2)).card ≤
      A.betaStar₂.factorial * ∏ p ∈ disjSmallOddPairs n, (A.β p.1 p.2).factorial := by
  have hswap : (∏ p ∈ disjSmallOddPairs n, (A.β p.2 p.1).factorial) =
      ∏ p ∈ disjSmallOddPairs n, (A.β p.1 p.2).factorial :=
    Finset.prod_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ by
        rw [mem_disjSmallOddPairs] at hp ⊢
        exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩)
      (fun p₁ _ p₂ _ heq ↦ Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
      (fun q hq ↦ ⟨(q.2, q.1), by
        rw [mem_disjSmallOddPairs] at hq ⊢
        exact ⟨hq.2.1, hq.1, hq.2.2.symm⟩, rfl⟩)
      (fun p _ ↦ rfl)
  have hsymm_cond : ∀ σ₂ : RightPerm n,
      (∀ p ∈ disjSmallOddPairs n, rightBucket n A σ₂ p.1 p.2 = C_tgt p.1 p.2) ↔
      (∀ p ∈ disjSmallOddPairs n, rightBucket n A σ₂ p.2 p.1 = C_tgt p.2 p.1) := fun σ₂ ↦
    ⟨fun h p hp ↦ h (p.2, p.1) (by
        rw [mem_disjSmallOddPairs] at hp ⊢; exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩),
      fun h p hp ↦ h (p.2, p.1) (by
        rw [mem_disjSmallOddPairs] at hp ⊢; exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩)⟩
  simp_rw [hsymm_cond]
  rw [← hswap]
  exact card_bucketPerm_fiber_le (oddIntervalSet n) (classC n) A.φ₂
    (classC_subset_oddIntervalSet n) (fun h1 h2 hne ↦ disjoint_classC h1 h2 hne)
    hA.2.2.2.1 (fun S T hnd ↦ (hA.2.2.2.2.1 T S (fun hd ↦ hnd hd.symm)).2)
    (fun S₂ S₁ ↦ A.β S₁ S₂)
    (fun S₂ S₁ h2 h1 hc2 hc1 ↦ ⟨(hA.2.2.2.2.2.1 S₁ S₂ h1 h2 hc1 hc2).2.1,
      fun hnd ↦ (hA.2.2.2.2.2.1 S₁ S₂ h1 h2 hc1 hc2).2.2 (fun hd ↦ hnd hd.symm)⟩)
    A.betaStar₂ (remRight n A) (card_remRight_eq A)
    (fun σ S₂ S₁ ↦ rightBucket n A σ S₁ S₂)
    (fun σ S x ↦ by
      simp only [remRight, Finset.mem_filter]
      have hlift : liftRightPerm n σ ⟨(x : ℕ), classC_subset_oddIntervalSet n S.1 x.2⟩ =
          ⟨(σ S x : ℕ), classC_subset_oddIntervalSet n S.1 (σ S x).2⟩ :=
        Subtype.ext (liftRightPerm_coe_bucket σ S.2 x)
      exact ⟨fun ⟨_, _, hφ⟩ ↦ by rwa [hlift] at hφ,
        fun hφ ↦ ⟨classC_subset_oddIntervalSet n S.1 x.2,
          classC_subset_oddIntervalSet n S.1 x.2, by rwa [hlift]⟩⟩)
    (fun σ S₂ S₁ x ↦ by
      simp only [rightBucket, Finset.mem_filter, x.2, true_and]
      have hlift : liftRightPerm n σ ⟨(x : ℕ), classC_subset_oddIntervalSet n S₂.1 x.2⟩ =
          ⟨(σ S₂ x : ℕ), classC_subset_oddIntervalSet n S₂.1 (σ S₂ x).2⟩ :=
        Subtype.ext (liftRightPerm_coe_bucket σ S₂.2 x)
      exact ⟨fun ⟨_, hφ⟩ ↦ by rwa [hlift] at hφ,
        fun hφ ↦ ⟨classC_subset_oddIntervalSet n S₂.1 x.2, by rwa [hlift]⟩⟩)
    R_C (fun S₂ S₁ ↦ C_tgt S₁ S₂)

private lemma leftBucket_eq_of_glue {n : ℕ} {A : BalancedAssignment n}
    (hA : IsBalancedTemplate n A) (hk : 0 < paramK n)
    {σ₁ : LeftPerm n} {σ₂ : RightPerm n} (π : ValidMatching n A σ₁ σ₂)
    {p : Finset ℕ × Finset ℕ} (hp : p ∈ disjSmallOddPairs n) (hp0 : p ≠ (∅, ∅)) :
    leftBucket n A σ₁ p.1 p.2 =
      (classB n p.1 \ remLeft n A σ₁).filter (fun m₁ ↦
        ∃ hm : m₁ ∈ Finset.Icc 1 n,
          ((glueMatchingToOddBij hA hk π).1.symm ⟨m₁, hm⟩ : ℕ) ∈
            classC n p.2 \ remRight n A σ₂) := by
  ext m₁
  simp only [Finset.mem_filter, Finset.mem_sdiff]
  refine ⟨fun hm ↦ ?_, fun ⟨⟨hmB1, hnotR1⟩, hmI, hmC2, hnotR2⟩ ↦ ?_⟩
  · have hmB1 : m₁ ∈ classB n p.1 := (Finset.mem_filter.mp hm).1
    have hmI : m₁ ∈ Finset.Icc 1 n := (Finset.mem_filter.mp hm).2.1
    have hnotR1 : m₁ ∉ remLeft n A σ₁ :=
      Finset.disjoint_left.mp (disjoint_leftBucket_remLeft A σ₁ p.1 p.2) hm
    have hmp : m₁ ∈ partLeft n A σ₁ p := by
      dsimp only [partLeft]; rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hp0 h))]; exact hm
    have hmR : ((glueMatchingToOddBij hA hk π).1.symm ⟨m₁, hmI⟩ : ℕ) ∈ partRight n A σ₂ p :=
      glueMatchingToOddBij_symm_mem hA hk π hp hmp
    dsimp only [partRight] at hmR
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hp0 h))] at hmR
    exact ⟨⟨hmB1, hnotR1⟩, hmI, (Finset.mem_filter.mp hmR).1,
      Finset.disjoint_left.mp (disjoint_rightBucket_remRight A σ₂ p.1 p.2) hmR⟩
  · have hbi : m₁ ∈ (disjSmallOddPairs n).biUnion (partLeft n A σ₁) := by
      rw [biUnion_partLeft_eq hA hk σ₁]; exact hmI
    rcases Finset.mem_biUnion.mp hbi with ⟨q, hq, hmq⟩
    have hmBq : m₁ ∈ leftBucket n A σ₁ q.1 q.2 := by
      dsimp only [partLeft] at hmq; split_ifs at hmq with hq0
      · exact hq0 ▸ (Finset.mem_union.mp hmq).resolve_right hnotR1
      · exact hmq
    have hmR : ((glueMatchingToOddBij hA hk π).1.symm ⟨m₁, hmI⟩ : ℕ) ∈ partRight n A σ₂ q :=
      glueMatchingToOddBij_symm_mem hA hk π hq hmq
    have hmCq : ((glueMatchingToOddBij hA hk π).1.symm ⟨m₁, hmI⟩ : ℕ) ∈
        rightBucket n A σ₂ q.1 q.2 := by
      dsimp only [partRight] at hmR; split_ifs at hmR with hq0
      · exact hq0 ▸ (Finset.mem_union.mp hmR).resolve_right hnotR2
      · exact hmR
    have hq1 : q.1 = p.1 := by
      by_contra hne
      exact Finset.disjoint_left.mp
        (disjoint_classB (mem_disjSmallOddPairs.mp hq).1.1 (mem_disjSmallOddPairs.mp hp).1.1 hne)
        (Finset.mem_filter.mp hmBq).1 hmB1
    have hq2 : q.2 = p.2 := by
      by_contra hne
      exact Finset.disjoint_left.mp
        (disjoint_classC (mem_disjSmallOddPairs.mp hq).2.1.1
          (mem_disjSmallOddPairs.mp hp).2.1.1 hne)
        (Finset.mem_filter.mp hmCq).1 hmC2
    have hqp : q = p := Prod.ext hq1 hq2
    exact hqp ▸ hmBq

private lemma leftBucket_empty_eq_of_glue {n : ℕ} {A : BalancedAssignment n}
    (hA : IsBalancedTemplate n A) (hk : 0 < paramK n)
    {σ₁ : LeftPerm n} {σ₂ : RightPerm n} (π : ValidMatching n A σ₁ σ₂) :
    leftBucket n A σ₁ ∅ ∅ =
      (classB n ∅ \ remLeft n A σ₁) \
        (smallOddSubsets n).biUnion (fun T ↦
          if T = ∅ then ∅
          else (classB n ∅ \ remLeft n A σ₁).filter (fun m₁ ↦
            ∃ hm : m₁ ∈ Finset.Icc 1 n,
              ((glueMatchingToOddBij hA hk π).1.symm ⟨m₁, hm⟩ : ℕ) ∈
                classC n T \ remRight n A σ₂)) := by
  ext m₁
  simp only [Finset.mem_sdiff, Finset.mem_biUnion]
  refine ⟨fun hm ↦ ?_, fun ⟨⟨hmB0, hnotR1⟩, hnotT⟩ ↦ ?_⟩
  · have hmB0 : m₁ ∈ classB n ∅ := (Finset.mem_filter.mp hm).1
    have hnotR1 : m₁ ∉ remLeft n A σ₁ :=
      Finset.disjoint_left.mp (disjoint_leftBucket_remLeft A σ₁ ∅ ∅) hm
    refine ⟨⟨hmB0, hnotR1⟩, fun ⟨T, hT, hmem⟩ ↦ ?_⟩
    split_ifs at hmem with hT0
    · simp at hmem
    · have hpT : ((∅ : Finset ℕ), T) ∈ disjSmallOddPairs n :=
        mem_disjSmallOddPairs.mpr ⟨⟨Finset.empty_subset _, hk⟩,
          mem_smallOddSubsets.mp hT, Finset.disjoint_empty_left T⟩
      have hp0 : ((∅ : Finset ℕ), T) ≠ (∅, ∅) := fun h ↦ hT0 (congrArg Prod.snd h)
      have hmT : m₁ ∈ leftBucket n A σ₁ ∅ T := by
        rw [leftBucket_eq_of_glue hA hk π hpT hp0]; dsimp only
        obtain ⟨hleft, hmI, hmC, hnotR2⟩ := Finset.mem_filter.mp hmem
        exact Finset.mem_filter.mpr
          ⟨hleft, hmI, Finset.mem_sdiff.mpr ⟨hmC, hnotR2⟩⟩
      have hopt := (Finset.mem_filter.mp hm).2.2.symm.trans (Finset.mem_filter.mp hmT).2.2
      exact hT0 (Option.some.inj hopt.symm)
  · have hmI : m₁ ∈ Finset.Icc 1 n := classB_subset_Icc n ∅ hmB0
    have hbi : m₁ ∈ (disjSmallOddPairs n).biUnion (partLeft n A σ₁) := by
      rw [biUnion_partLeft_eq hA hk σ₁]; exact hmI
    rcases Finset.mem_biUnion.mp hbi with ⟨q, hq, hmq⟩
    have hmBq : m₁ ∈ leftBucket n A σ₁ q.1 q.2 := by
      dsimp only [partLeft] at hmq; split_ifs at hmq with hq0
      · exact hq0 ▸ (Finset.mem_union.mp hmq).resolve_right hnotR1
      · exact hmq
    have hq1 : q.1 = ∅ := by
      by_contra hne
      exact Finset.disjoint_left.mp
        (disjoint_classB (mem_disjSmallOddPairs.mp hq).1.1 (Finset.empty_subset _) hne)
        (Finset.mem_filter.mp hmBq).1 hmB0
    by_cases hq2 : q.2 = ∅
    · have hq1' : q.1 = ∅ := hq1
      have hq2' : q.2 = ∅ := hq2
      rwa [hq1', hq2'] at hmBq
    · exfalso
      have hp0 : q ≠ (∅, ∅) := fun h ↦ hq2 (congrArg Prod.snd h)
      have hm_glue := hmBq
      rw [leftBucket_eq_of_glue hA hk π hq hp0, hq1] at hm_glue
      obtain ⟨hdiff, hmI', hmR⟩ := Finset.mem_filter.mp hm_glue
      refine hnotT ⟨q.2, mem_smallOddSubsets.mpr (mem_disjSmallOddPairs.mp hq).2.1, ?_⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hq2 h))]
      exact Finset.mem_filter.mpr ⟨hdiff, hmI', Finset.mem_sdiff.mp hmR⟩

private lemma rightBucket_eq_of_glue {n : ℕ} {A : BalancedAssignment n}
    (hA : IsBalancedTemplate n A) (hk : 0 < paramK n)
    {σ₁ : LeftPerm n} {σ₂ : RightPerm n} (π : ValidMatching n A σ₁ σ₂)
    {p : Finset ℕ × Finset ℕ} (hp : p ∈ disjSmallOddPairs n) (hp0 : p ≠ (∅, ∅)) :
    rightBucket n A σ₂ p.1 p.2 =
      (classC n p.2 \ remRight n A σ₂).filter (fun m₂ ↦
        ∃ hm : m₂ ∈ oddIntervalSet n,
          ((glueMatchingToOddBij hA hk π).1 ⟨m₂, hm⟩ : ℕ) ∈
            classB n p.1 \ remLeft n A σ₁) := by
  ext m₂
  let f := glueMatchingToOddBij hA hk π
  simp only [Finset.mem_filter, Finset.mem_sdiff]
  refine ⟨fun hm ↦ ?_, fun ⟨⟨hmC2, hnotR2⟩, hmO, hmB1, hnotR1⟩ ↦ ?_⟩
  · have hmC2 : m₂ ∈ classC n p.2 := (Finset.mem_filter.mp hm).1
    have hmO : m₂ ∈ oddIntervalSet n := (Finset.mem_filter.mp hm).2.1
    have hnotR2 : m₂ ∉ remRight n A σ₂ :=
      Finset.disjoint_left.mp (disjoint_rightBucket_remRight A σ₂ p.1 p.2) hm
    have hmp : m₂ ∈ partRight n A σ₂ p := by
      dsimp only [partRight]; rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hp0 h))]; exact hm
    let m₁ := f.1 ⟨m₂, hmO⟩
    have hbi : (m₁ : ℕ) ∈ (disjSmallOddPairs n).biUnion (partLeft n A σ₁) := by
      rw [biUnion_partLeft_eq hA hk σ₁]; exact m₁.2
    rcases Finset.mem_biUnion.mp hbi with ⟨q, hq, hmq⟩
    have hmR : (m₂ : ℕ) ∈ partRight n A σ₂ q := by
      have h1 := glueMatchingToOddBij_symm_mem hA hk π hq hmq
      have hsymm : (f.1.symm m₁ : ℕ) = m₂ := congrArg Subtype.val (f.1.symm_apply_apply ⟨m₂, hmO⟩)
      rwa [hsymm] at h1
    have hqp : q = p := by
      by_contra hne
      exact Finset.disjoint_left.mp (disjoint_partRight A σ₂ hq hp hne) hmR hmp
    rw [hqp] at hmq
    dsimp only [partLeft] at hmq
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hp0 h))] at hmq
    exact ⟨⟨hmC2, hnotR2⟩, hmO, (Finset.mem_filter.mp hmq).1,
      Finset.disjoint_left.mp (disjoint_leftBucket_remLeft A σ₁ p.1 p.2) hmq⟩
  · let m₁ := f.1 ⟨m₂, hmO⟩
    have hbi : (m₁ : ℕ) ∈ (disjSmallOddPairs n).biUnion (partLeft n A σ₁) := by
      rw [biUnion_partLeft_eq hA hk σ₁]; exact m₁.2
    rcases Finset.mem_biUnion.mp hbi with ⟨q, hq, hmq⟩
    have hmBq : (m₁ : ℕ) ∈ leftBucket n A σ₁ q.1 q.2 := by
      dsimp only [partLeft] at hmq; split_ifs at hmq with hq0
      · exact hq0 ▸ (Finset.mem_union.mp hmq).resolve_right hnotR1
      · exact hmq
    have hmR : (m₂ : ℕ) ∈ partRight n A σ₂ q := by
      have h1 := glueMatchingToOddBij_symm_mem hA hk π hq hmq
      have hsymm : (f.1.symm m₁ : ℕ) = m₂ := congrArg Subtype.val (f.1.symm_apply_apply ⟨m₂, hmO⟩)
      rwa [hsymm] at h1
    have hmCq : m₂ ∈ rightBucket n A σ₂ q.1 q.2 := by
      dsimp only [partRight] at hmR; split_ifs at hmR with hq0
      · exact hq0 ▸ (Finset.mem_union.mp hmR).resolve_right hnotR2
      · exact hmR
    have hq1 : q.1 = p.1 := by
      by_contra hne
      exact Finset.disjoint_left.mp
        (disjoint_classB (mem_disjSmallOddPairs.mp hq).1.1 (mem_disjSmallOddPairs.mp hp).1.1 hne)
        (Finset.mem_filter.mp hmBq).1 hmB1
    have hq2 : q.2 = p.2 := by
      by_contra hne
      exact Finset.disjoint_left.mp
        (disjoint_classC (mem_disjSmallOddPairs.mp hq).2.1.1
          (mem_disjSmallOddPairs.mp hp).2.1.1 hne)
        (Finset.mem_filter.mp hmCq).1 hmC2
    have hqp : q = p := Prod.ext hq1 hq2
    exact hqp ▸ hmCq

private lemma rightBucket_empty_eq_of_glue {n : ℕ} {A : BalancedAssignment n}
    (hA : IsBalancedTemplate n A) (hk : 0 < paramK n)
    {σ₁ : LeftPerm n} {σ₂ : RightPerm n} (π : ValidMatching n A σ₁ σ₂) :
    rightBucket n A σ₂ ∅ ∅ =
      (classC n ∅ \ remRight n A σ₂) \
        (smallOddSubsets n).biUnion (fun T ↦
          if T = ∅ then ∅
          else (classC n ∅ \ remRight n A σ₂).filter (fun m₂ ↦
            ∃ hm : m₂ ∈ oddIntervalSet n,
              ((glueMatchingToOddBij hA hk π).1 ⟨m₂, hm⟩ : ℕ) ∈
                classB n T \ remLeft n A σ₁)) := by
  ext m₂
  let f := glueMatchingToOddBij hA hk π
  simp only [Finset.mem_sdiff, Finset.mem_biUnion]
  refine ⟨fun hm ↦ ?_, fun ⟨⟨hmC0, hnotR2⟩, hnotT⟩ ↦ ?_⟩
  · have hmC0 : m₂ ∈ classC n ∅ := (Finset.mem_filter.mp hm).1
    have hnotR2 : m₂ ∉ remRight n A σ₂ :=
      Finset.disjoint_left.mp (disjoint_rightBucket_remRight A σ₂ ∅ ∅) hm
    refine ⟨⟨hmC0, hnotR2⟩, fun ⟨T, hT, hmem⟩ ↦ ?_⟩
    split_ifs at hmem with hT0
    · simp at hmem
    · have hpT : (T, (∅ : Finset ℕ)) ∈ disjSmallOddPairs n :=
        mem_disjSmallOddPairs.mpr ⟨mem_smallOddSubsets.mp hT,
          ⟨Finset.empty_subset _, hk⟩, Finset.disjoint_empty_right T⟩
      have hp0 : (T, (∅ : Finset ℕ)) ≠ (∅, ∅) := fun h ↦ hT0 (congrArg Prod.fst h)
      have hmT : m₂ ∈ rightBucket n A σ₂ T ∅ := by
        rw [rightBucket_eq_of_glue hA hk π hpT hp0]; dsimp only
        obtain ⟨hleft, hmO, hmB, hnotR1⟩ := Finset.mem_filter.mp hmem
        exact Finset.mem_filter.mpr
          ⟨hleft, hmO, Finset.mem_sdiff.mpr ⟨hmB, hnotR1⟩⟩
      have hopt := (Finset.mem_filter.mp hm).2.2.symm.trans (Finset.mem_filter.mp hmT).2.2
      exact hT0 (Option.some.inj hopt.symm)
  · have hmO : m₂ ∈ oddIntervalSet n := classC_subset_oddIntervalSet n ∅ hmC0
    let m₁ := f.1 ⟨m₂, hmO⟩
    have hbi : (m₁ : ℕ) ∈ (disjSmallOddPairs n).biUnion (partLeft n A σ₁) := by
      rw [biUnion_partLeft_eq hA hk σ₁]; exact m₁.2
    rcases Finset.mem_biUnion.mp hbi with ⟨q, hq, hmq⟩
    have hmR : (m₂ : ℕ) ∈ partRight n A σ₂ q := by
      have h1 := glueMatchingToOddBij_symm_mem hA hk π hq hmq
      have hsymm : (f.1.symm m₁ : ℕ) = m₂ := congrArg Subtype.val (f.1.symm_apply_apply ⟨m₂, hmO⟩)
      rwa [hsymm] at h1
    have hmCq : m₂ ∈ rightBucket n A σ₂ q.1 q.2 := by
      dsimp only [partRight] at hmR; split_ifs at hmR with hq0
      · exact hq0 ▸ (Finset.mem_union.mp hmR).resolve_right hnotR2
      · exact hmR
    have hq2 : q.2 = ∅ := by
      by_contra hne
      exact Finset.disjoint_left.mp
        (disjoint_classC (mem_disjSmallOddPairs.mp hq).2.1.1 (Finset.empty_subset _) hne)
        (Finset.mem_filter.mp hmCq).1 hmC0
    by_cases hq1 : q.1 = ∅
    · have hq1' : q.1 = ∅ := hq1
      have hq2' : q.2 = ∅ := hq2
      rwa [hq1', hq2'] at hmCq
    · exfalso
      have hp0 : q ≠ (∅, ∅) := fun h ↦ hq1 (congrArg Prod.fst h)
      have hm_glue := hmCq
      rw [rightBucket_eq_of_glue hA hk π hq hp0, hq2] at hm_glue
      obtain ⟨hdiff, hmO', hmL⟩ := Finset.mem_filter.mp hm_glue
      refine hnotT ⟨q.1, mem_smallOddSubsets.mpr (mem_disjSmallOddPairs.mp hq).1, ?_⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hq1 h))]
      exact Finset.mem_filter.mpr ⟨hdiff, hmO', Finset.mem_sdiff.mp hmL⟩

/-- **Reconstruction upper bound**: for any balanced template $A$
with $k(n) \ge 1$, the number $Y$ of valid procedure runs satisfies
$$Y \le C_0(n)\, n^{\beta_\ast^1 + \beta_\ast^2}\, \beta_\ast^1!\, \beta_\ast^2!
  \prod_{\substack{|S_1|, |S_2| < k \\ S_1 \cap S_2 = \emptyset}} \beta(S_1, S_2)!^2.$$ -/
public theorem card_procedureRun_le_reconstruction {n : ℕ} {A : BalancedAssignment n}
    (hA : IsBalancedTemplate n A) (hk : 0 < paramK n) :
    Fintype.card (ProcedureRun n A) ≤
      coprimeOddCount n * n ^ (A.betaStar₁ + A.betaStar₂) *
        A.betaStar₁.factorial * A.betaStar₂.factorial *
        (∏ p ∈ disjSmallOddPairs n, (A.β p.1 p.2).factorial) ^ 2 := by
  classical
  let Out := {f : oddIntervalSet n ≃ Finset.Icc 1 n // IsCoprimeOddBij f} ×
    (Finset.Icc 1 n).powersetCard A.betaStar₁ ×
    (oddIntervalSet n).powersetCard A.betaStar₂
  let ψ : ProcedureRun n A → Out := fun ⟨σ₁, σ₂, π⟩ ↦
    ⟨glueMatchingToOddBij hA hk π,
      ⟨remLeft n A σ₁, Finset.mem_powersetCard.mpr
        ⟨Finset.filter_subset _ _, card_remLeft_eq A σ₁⟩⟩,
      ⟨remRight n A σ₂, Finset.mem_powersetCard.mpr
        ⟨Finset.filter_subset _ _, card_remRight_eq A σ₂⟩⟩⟩
  have hfib_le : ∀ out : Out,
      (Finset.univ.filter (fun r : ProcedureRun n A ↦ ψ r = out)).card ≤
        A.betaStar₁.factorial * A.betaStar₂.factorial *
          (∏ p ∈ disjSmallOddPairs n, (A.β p.1 p.2).factorial) ^ 2 := by
    rintro ⟨f, ⟨R_B, hRB_mem⟩, ⟨R_C, hRC_mem⟩⟩
    let tgtB : Finset ℕ → Finset ℕ → Finset ℕ := fun S₁ S₂ ↦
      if S₁ = ∅ ∧ S₂ = ∅ then
        (classB n ∅ \ R_B) \
          (smallOddSubsets n).biUnion (fun T ↦
            if T = ∅ then ∅
            else (classB n ∅ \ R_B).filter (fun m₁ ↦
              ∃ hm : m₁ ∈ Finset.Icc 1 n, (f.1.symm ⟨m₁, hm⟩ : ℕ) ∈ classC n T \ R_C))
      else (classB n S₁ \ R_B).filter (fun m₁ ↦
        ∃ hm : m₁ ∈ Finset.Icc 1 n, (f.1.symm ⟨m₁, hm⟩ : ℕ) ∈ classC n S₂ \ R_C)
    let tgtC : Finset ℕ → Finset ℕ → Finset ℕ := fun S₁ S₂ ↦
      if S₁ = ∅ ∧ S₂ = ∅ then
        (classC n ∅ \ R_C) \
          (smallOddSubsets n).biUnion (fun T ↦
            if T = ∅ then ∅
            else (classC n ∅ \ R_C).filter (fun m₂ ↦
              ∃ hm : m₂ ∈ oddIntervalSet n, (f.1 ⟨m₂, hm⟩ : ℕ) ∈ classB n T \ R_B))
      else (classC n S₂ \ R_C).filter (fun m₂ ↦
        ∃ hm : m₂ ∈ oddIntervalSet n, (f.1 ⟨m₂, hm⟩ : ℕ) ∈ classB n S₁ \ R_B)
    let FibL := Finset.univ.filter (fun σ₁ : LeftPerm n ↦
      remLeft n A σ₁ = R_B ∧
      ∀ p ∈ disjSmallOddPairs n, leftBucket n A σ₁ p.1 p.2 = tgtB p.1 p.2)
    let FibR := Finset.univ.filter (fun σ₂ : RightPerm n ↦
      remRight n A σ₂ = R_C ∧
      ∀ p ∈ disjSmallOddPairs n, rightBucket n A σ₂ p.1 p.2 = tgtC p.1 p.2)
    have hinj : Set.InjOn (fun r : ProcedureRun n A ↦ (r.1, r.2.1))
        (Finset.univ.filter (fun r : ProcedureRun n A ↦
          ψ r = ⟨f, ⟨R_B, hRB_mem⟩, ⟨R_C, hRC_mem⟩⟩) : Set (ProcedureRun n A)) := by
      rintro ⟨σ₁, σ₂, π⟩ hr ⟨σ₁', σ₂', π'⟩ hr' heq
      have hσ₁ : σ₁ = σ₁' := congrArg Prod.fst heq
      have hσ₂ : σ₂ = σ₂' := congrArg Prod.snd heq
      subst hσ₁ hσ₂
      have hf : glueMatchingToOddBij hA hk π = f := congrArg Prod.fst (Finset.mem_filter.mp hr).2
      have hf' : glueMatchingToOddBij hA hk π' = f := congrArg Prod.fst (Finset.mem_filter.mp hr').2
      have hπ : π = π' := by
        funext p; apply Subtype.ext; ext x
        have hm₁ : (x : ℕ) ∈ partLeft n A σ₁ p.1 := x.2
        have hmI : (x : ℕ) ∈ Finset.Icc 1 n := by
          have hbi : (x : ℕ) ∈ (disjSmallOddPairs n).biUnion (partLeft n A σ₁) :=
            Finset.mem_biUnion.mpr ⟨p.1, p.2, hm₁⟩
          rwa [biUnion_partLeft_eq hA hk σ₁] at hbi
        have h1 := glueMatchingToOddBij_symm_apply_coe hA hk π p x hmI
        have h2 := glueMatchingToOddBij_symm_apply_coe hA hk π' p x hmI
        exact show ((π p).1 x : ℕ) = ((π' p).1 x : ℕ) by rw [← h1, ← h2, hf, hf']
      subst hπ; rfl
    have hmaps : ∀ r ∈ Finset.univ.filter (fun r : ProcedureRun n A ↦
        ψ r = ⟨f, ⟨R_B, hRB_mem⟩, ⟨R_C, hRC_mem⟩⟩), (r.1, r.2.1) ∈ FibL ×ˢ FibR := by
      rintro ⟨σ₁, σ₂, π⟩ hr
      have hψ := (Finset.mem_filter.mp hr).2
      have hf : glueMatchingToOddBij hA hk π = f := congrArg Prod.fst hψ
      have hRB : remLeft n A σ₁ = R_B :=
        congrArg Subtype.val (congrArg Prod.fst (congrArg Prod.snd hψ))
      have hRC : remRight n A σ₂ = R_C :=
        congrArg Subtype.val (congrArg Prod.snd (congrArg Prod.snd hψ))
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRB, fun p hp ↦ ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRC, fun p hp ↦ ?_⟩⟩
      · by_cases hp0 : p = (∅, ∅)
        · subst hp0
          rw [leftBucket_empty_eq_of_glue hA hk π]
          simp only [tgtB, and_self, ↓reduceIte, hRB, hRC, hf]
        · rw [leftBucket_eq_of_glue hA hk π hp hp0]
          have hne : ¬ (p.1 = ∅ ∧ p.2 = ∅) := fun ⟨h1, h2⟩ ↦ hp0 (Prod.ext h1 h2)
          dsimp only [tgtB]
          simp only [hne, ↓reduceIte, hRB, hRC, hf]
      · by_cases hp0 : p = (∅, ∅)
        · subst hp0
          rw [rightBucket_empty_eq_of_glue hA hk π]
          simp only [tgtC, and_self, ↓reduceIte, hRB, hRC, hf]
        · rw [rightBucket_eq_of_glue hA hk π hp hp0]
          have hne : ¬ (p.1 = ∅ ∧ p.2 = ∅) := fun ⟨h1, h2⟩ ↦ hp0 (Prod.ext h1 h2)
          dsimp only [tgtC]
          simp only [hne, ↓reduceIte, hRB, hRC, hf]
    calc (Finset.univ.filter (fun r : ProcedureRun n A ↦
            ψ r = ⟨f, ⟨R_B, hRB_mem⟩, ⟨R_C, hRC_mem⟩⟩)).card
        ≤ (FibL ×ˢ FibR).card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ = FibL.card * FibR.card := Finset.card_product _ _
      _ ≤ (A.betaStar₁.factorial * ∏ p ∈ disjSmallOddPairs n, (A.β p.1 p.2).factorial) *
            (A.betaStar₂.factorial * ∏ p ∈ disjSmallOddPairs n, (A.β p.1 p.2).factorial) :=
          Nat.mul_le_mul (card_leftPerm_fiber_le hA R_B tgtB) (card_rightPerm_fiber_le hA R_C tgtC)
      _ = A.betaStar₁.factorial * A.betaStar₂.factorial *
            (∏ p ∈ disjSmallOddPairs n, (A.β p.1 p.2).factorial) ^ 2 := by ring
  have hpart : Fintype.card (ProcedureRun n A) =
      ∑ out : Out, (Finset.univ.filter (fun r : ProcedureRun n A ↦ ψ r = out)).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := ψ)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  have hout_card : Fintype.card Out ≤ coprimeOddCount n * n ^ (A.betaStar₁ + A.betaStar₂) := by
    dsimp only [Out]
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
      Finset.card_powersetCard, Finset.card_powersetCard, Nat.card_Icc, card_oddIntervalSet,
      ← coprimeOddCount_def, pow_add, ← mul_assoc, mul_assoc (coprimeOddCount n)]
    have h1 : n + 1 - 1 = n := by omega
    rw [h1]
    exact Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.choose_le_pow n A.betaStar₁) (Nat.choose_le_pow n A.betaStar₂))
  calc Fintype.card (ProcedureRun n A)
      = ∑ out : Out, (Finset.univ.filter (fun r : ProcedureRun n A ↦ ψ r = out)).card := hpart
    _ ≤ ∑ _out : Out, (A.betaStar₁.factorial * A.betaStar₂.factorial *
          (∏ p ∈ disjSmallOddPairs n, (A.β p.1 p.2).factorial) ^ 2) :=
        Finset.sum_le_sum fun out _ ↦ hfib_le out
    _ = Fintype.card Out * (A.betaStar₁.factorial * A.betaStar₂.factorial *
          (∏ p ∈ disjSmallOddPairs n, (A.β p.1 p.2).factorial) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ (coprimeOddCount n * n ^ (A.betaStar₁ + A.betaStar₂)) *
          (A.betaStar₁.factorial * A.betaStar₂.factorial *
            (∏ p ∈ disjSmallOddPairs n, (A.β p.1 p.2).factorial) ^ 2) :=
        Nat.mul_le_mul_right _ hout_card
    _ = coprimeOddCount n * n ^ (A.betaStar₁ + A.betaStar₂) *
          A.betaStar₁.factorial * A.betaStar₂.factorial *
          (∏ p ∈ disjSmallOddPairs n, (A.β p.1 p.2).factorial) ^ 2 := by ring

end PartitionAndReconstruction

end Papers.arxiv_2203_06268
