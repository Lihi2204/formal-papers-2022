module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Pluta, Bernard Russo, "Ternary rings
   of operators arising from inverse semigroups", arXiv:2203.06564,
   https://arxiv.org/abs/2203.06564. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_06564.Basic

/-!
# Triple-Product Formula, Two-Point Lemmas, and Subsemiheap Examples

Formalizes Section 2 of Robert Pluta and Bernard Russo, *"Ternary rings of operators arising from
inverse semigroups"* (`arXiv:2203.06564`):

1. **Four-case triple-product formula (Lemma 2.1)**: `triple_a_case1`–`triple_a_case4`,
   `triple_a_eq_cases`.
2. **Two-point propagation rules (Lemmas 2.2–2.3 and Diagrams 1–10)**: `lem_two_points_le`,
   `lem_two_points_ge`, `grid_subset_of_row_pair`, `grid_subset_of_col_pair`.
3. **Subsemiheap families (Examples 2.4–2.7)**: `diagSubsemiheap`, `quadrantSubsemiheap`,
   `gridSubsemiheap`, `shiftedPeriodicSubsemiheap`, `periodicSubsemiheap`,
   `isInverseSubsemigroup_periodicSubsemiheap_iff`, `diagPlusPeriodicSubsemiheap`,
   `diagPlusGridSubsemiheap`, `example26_missing_bound_counterexample`,
   `example27_not_inverseSubsemigroup_counterexample`.
4. **Involution, translations, and subsemigroup separation (Remark 2.8)**: `starAntiEquiv`,
   `translateSemiheapEquiv`, `subsemiheap_translate_to_bicyclic`, `bicyclicLeSubsemigroup`,
   `not_exists_subsemiheap_bicyclicLeSubsemiheap`.

## Source correspondence

- `main.tex` (`arXiv:2203.06564`, Section 2):
  - `lem:0925211`: `triple_a_eq_cases`.
  - `lem:0925212` and Diagrams 1–5: `lem_two_points_le`, `grid_subset_of_row_pair`,
    `grid_subset_of_col_pair`.
  - `lem:0929211` and Diagrams 6–10: `lem_two_points_ge`.
  - Examples 2.4–2.5: `diagSubsemiheap`, `quadrantSubsemiheap`, `gridSubsemiheap`.
  - `ex:1201211`: `diagPlusPeriodicSubsemiheap`, `diagPlusGridSubsemiheap`,
    `example26_missing_bound_counterexample`.
  - `example:1220211`: `shiftedPeriodicSubsemiheap`, `periodicSubsemiheap`,
    `isInverseSubsemigroup_periodicSubsemiheap_iff`,
    `example27_not_inverseSubsemigroup_counterexample`.
  - `rem:0315221`: `starAntiEquiv`, `translateSemiheapEquiv`, `subsemiheap_translate_to_bicyclic`,
    `bicyclicLeSubsemigroup`, `not_exists_subsemiheap_bicyclicLeSubsemiheap`.

## Formalization Notes

- Example 2.6 (`ex:1201211`, `main.tex:807`): the strict chain omits $k_{\ell_0 - 1} < k_{\ell_0}$;
  witnessed by `example26_missing_bound_counterexample` and repaired in `diagPlusGridSubsemiheap`.
- Example 2.7 (`example:1220211`, `main.tex:888`): the union $\bigcup_{k \in A}
  K_{\alpha_0 + k, \beta_0 + k}^p$ is a subsemiheap for all $\alpha_0, \beta_0 \in \mathbb{Z}$,
  but (for $A \ne \emptyset$) an inverse subsemigroup if and only if $\alpha_0 = \beta_0$;
  witnessed by `example27_not_inverseSubsemigroup_counterexample` and characterized in
  `isInverseSubsemigroup_periodicSubsemiheap_iff`.
-/

public section

namespace Papers.arxiv_2203_06564

open Semigroup InverseSemigroup

/-! ### Section 2: Triple-Product Formula, Two-Point Lemmas, and Subsemiheap Examples -/

/-- Case (i) of the four-case triple-product formula ($q \le j$ and $r \le p + j - q$). -/
theorem triple_a_case1 {i j p q r s : ℤ} (hqj : q ≤ j) (hr : r ≤ p + j - q) :
    Semiheap.triple (a i j) (a p q) (a r s) = a i (s + p + j - q - r) := by
  rw [triple_E_eq, a_def, a_def, a_def, ExtendedBicyclic.mul_star_mul_of_le_of_le_add_sub hqj hr,
    a_def]
  congr 1
  omega

/-- Case (ii) of the four-case triple-product formula ($q \le j$ and $p + j - q \le r$). -/
theorem triple_a_case2 {i j p q r s : ℤ} (hqj : q ≤ j) (hr : p + j - q ≤ r) :
    Semiheap.triple (a i j) (a p q) (a r s) = a (i + r - p - j + q) s := by
  rw [triple_E_eq, a_def, a_def, a_def, ExtendedBicyclic.mul_star_mul_of_le_of_add_sub_le hqj hr,
    a_def]
  congr 1
  omega

/-- Case (iii) of the four-case triple-product formula ($j \le q$ and $p ≤ r$). -/
theorem triple_a_case3 {i j p q r s : ℤ} (hjq : j ≤ q) (hpr : p ≤ r) :
    Semiheap.triple (a i j) (a p q) (a r s) = a (i + q - j + r - p) s := by
  rw [triple_E_eq, a_def, a_def, a_def, ExtendedBicyclic.mul_star_mul_of_le_of_le_right hjq hpr,
    a_def]

/-- Case (iv) of the four-case triple-product formula ($j \le q$ and $r \le p$). -/
theorem triple_a_case4 {i j p q r s : ℤ} (hjq : j ≤ q) (hrp : r ≤ p) :
    Semiheap.triple (a i j) (a p q) (a r s) = a (i + q - j) (s + p - r) := by
  rw [triple_E_eq, a_def, a_def, a_def, ExtendedBicyclic.mul_star_mul_of_le_of_le_left hjq hrp,
    a_def]
  congr 1
  omega

/-- Four-case formula for the triple product $a_{i, j} a_{p, q}^* a_{r, s}$ in $E$. -/
theorem triple_a_eq_cases (i j p q r s : ℤ) :
    (q ≤ j ∧ r ≤ p + j - q →
      Semiheap.triple (a i j) (a p q) (a r s) = a i (s + p + j - q - r)) ∧
    (q ≤ j ∧ p + j - q ≤ r →
      Semiheap.triple (a i j) (a p q) (a r s) = a (i + r - p - j + q) s) ∧
    (j ≤ q ∧ p ≤ r →
      Semiheap.triple (a i j) (a p q) (a r s) = a (i + q - j + r - p) s) ∧
    (j ≤ q ∧ r ≤ p →
      Semiheap.triple (a i j) (a p q) (a r s) = a (i + q - j) (s + p - r)) :=
  ⟨fun ⟨h1, h2⟩ ↦ triple_a_case1 h1 h2, fun ⟨h1, h2⟩ ↦ triple_a_case2 h1 h2,
   fun ⟨h1, h2⟩ ↦ triple_a_case3 h1 h2, fun ⟨h1, h2⟩ ↦ triple_a_case4 h1 h2⟩

/-- Two-point propagation rule (nonpositive slope, $\alpha \le \gamma$ and $\beta \le \delta$):
every subsemiheap $K$ containing $a_{\alpha, \beta}$ and $a_{\gamma, \delta}$ also contains
$x_1, x_2, x_3$, together with $x_4$ when $\gamma - \alpha \le \delta - \beta$ and $x_5$ when
$\delta - \beta \le \gamma - \alpha$. -/
theorem lem_two_points_le {K : Subsemiheap E} {α β γ δ : ℤ}
    (h₁ : a α β ∈ K) (h₂ : a γ δ ∈ K) (hαγ : α ≤ γ) (hβδ : β ≤ δ) :
    a (α + δ - β) (β + γ - α) ∈ K ∧
    a (α + δ - β) δ ∈ K ∧
    a γ (β + γ - α) ∈ K ∧
    (γ - α ≤ δ - β → a γ (δ + (δ - β) - (γ - α)) ∈ K) ∧
    (δ - β ≤ γ - α → a (γ + (γ - α) - (δ - β)) δ ∈ K) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have ht := K.triple_mem h₁ h₂ h₁
    rwa [triple_a_case4 hβδ hαγ] at ht
  · have ht := K.triple_mem h₁ h₂ h₂
    rw [triple_a_case3 hβδ le_rfl] at ht
    simpa only [add_sub_cancel_right] using ht
  · have ht := K.triple_mem h₂ h₂ h₁
    rw [triple_a_case1 le_rfl (by omega)] at ht
    have hr : β + γ + δ - δ - α = β + γ - α := by omega
    rwa [hr] at ht
  · intro hle
    have ht := K.triple_mem h₂ h₁ h₂
    rw [triple_a_case1 hβδ (by omega)] at ht
    have hr : δ + α + δ - β - γ = δ + (δ - β) - (γ - α) := by omega
    rwa [hr] at ht
  · intro hle
    have ht := K.triple_mem h₂ h₁ h₂
    rw [triple_a_case2 hβδ (by omega)] at ht
    have hl : γ + γ - α - δ + β = γ + (γ - α) - (δ - β) := by omega
    rwa [hl] at ht

/-- Two-point propagation rule (nonnegative slope, $\alpha \le \gamma$ and $\delta \le \beta$):
every subsemiheap $K$ containing $a_{\alpha, \beta}$ and $a_{\gamma, \delta}$ also contains
$x_1, x_2, x_3, x_4$. -/
theorem lem_two_points_ge {K : Subsemiheap E} {α β γ δ : ℤ}
    (h₁ : a α β ∈ K) (h₂ : a γ δ ∈ K) (hαγ : α ≤ γ) (hδβ : δ ≤ β) :
    a α (β + (γ - α) + (β - δ)) ∈ K ∧
    a (γ + β - δ) β ∈ K ∧
    a γ (β + γ - α) ∈ K ∧
    a (γ + (β - δ) + (γ - α)) δ ∈ K := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have ht := K.triple_mem h₁ h₂ h₁
    rw [triple_a_case1 hδβ (by omega)] at ht
    have hr : β + γ + β - δ - α = β + (γ - α) + (β - δ) := by omega
    rwa [hr] at ht
  · have ht := K.triple_mem h₂ h₁ h₁
    rw [triple_a_case3 hδβ le_rfl] at ht
    have hl : γ + β - δ + α - α = γ + β - δ := by omega
    rwa [hl] at ht
  · have ht := K.triple_mem h₂ h₂ h₁
    rw [triple_a_case1 le_rfl (by omega)] at ht
    have hr : β + γ + δ - δ - α = β + γ - α := by omega
    rwa [hr] at ht
  · have ht := K.triple_mem h₂ h₁ h₂
    rw [triple_a_case3 hδβ hαγ] at ht
    have hl : γ + β - δ + γ - α = γ + (β - δ) + (γ - α) := by omega
    rwa [hl] at ht

/-- Triple product along any shifted diagonal equals the element at the maximum shift. -/
theorem triple_diag_eq_max (α β j₁ j₂ j₃ : ℤ) :
    Semiheap.triple (a (α + j₁) (β + j₁)) (a (α + j₂) (β + j₂)) (a (α + j₃) (β + j₃)) =
      a (α + max (max j₁ j₂) j₃) (β + max (max j₁ j₂) j₃) := by
  rw [triple_E_eq]
  ext <;> simp only [a_def, ExtendedBicyclic.mul_left, ExtendedBicyclic.mul_right,
    ExtendedBicyclic.star_left, ExtendedBicyclic.star_right] <;> omega

/-- Diagonal subsemiheap $D_{\alpha, \beta}(J) = \{a_{\alpha + j, \beta + j} : j \in J\}$ for any
$\alpha, \beta \in \mathbb{Z}$ and arbitrary index set $J \subseteq \mathbb{Z}$. -/
def diagSubsemiheap (α β : ℤ) (J : Set ℤ) : Subsemiheap E where
  carrier := {x : E | ∃ j ∈ J, x = a (α + j) (β + j)}
  triple_mem' := by
    rintro _ _ _ ⟨j₁, hj₁, rfl⟩ ⟨j₂, hj₂, rfl⟩ ⟨j₃, hj₃, rfl⟩
    refine ⟨max (max j₁ j₂) j₃, ?_, triple_diag_eq_max α β j₁ j₂ j₃⟩
    rcases le_total j₁ j₂ with h12 | h21
    · rw [max_eq_right h12]
      rcases le_total j₂ j₃ with h23 | h32
      · rwa [max_eq_right h23]
      · rwa [max_eq_left h32]
    · rw [max_eq_left h21]
      rcases le_total j₁ j₃ with h13 | h31
      · rwa [max_eq_right h13]
      · rwa [max_eq_left h31]

@[simp] theorem mem_diagSubsemiheap_iff {α β : ℤ} {J : Set ℤ} {x : E} :
    x ∈ diagSubsemiheap α β J ↔ ∃ j ∈ J, x = a (α + j) (β + j) := Iff.rfl

/-- Quadrant subsemiheap $K_{\alpha, \beta} = \{a_{i, j} : \alpha \le i \land \beta \le j\}$. -/
@[expose] def quadrantSubsemiheap (α β : ℤ) : Subsemiheap E where
  carrier := {x : E | α ≤ x.left ∧ β ≤ x.right}
  triple_mem' := by
    rintro x y z ⟨hxl, hxr⟩ ⟨hyl, hyr⟩ ⟨hzl, hzr⟩
    rw [triple_E_eq]
    simp only [Set.mem_ofPred_eq, ExtendedBicyclic.mul_left, ExtendedBicyclic.mul_right,
      ExtendedBicyclic.star_left, ExtendedBicyclic.star_right]
    omega

@[simp] theorem mem_quadrantSubsemiheap_iff {α β : ℤ} {x : E} :
    x ∈ quadrantSubsemiheap α β ↔ α ≤ x.left ∧ β ≤ x.right := Iff.rfl

/-- Identification of `quadrantSubsemiheap α β` with the two-sided idempotent cut
$a_{\alpha, \alpha} E a_{\beta, \beta}$. -/
theorem quadrantSubsemiheap_eq_idempotentCut (α β : ℤ) :
    quadrantSubsemiheap α β =
      idempotentCut (a α α) (a β β) (a_mem_idempotents α) (a_mem_idempotents β) :=
  SetLike.coe_injective (coe_idempotentCut_a α β).symm

/-- The quadrant subsemiheap $K_{0, 0}$ has carrier $E_{22}$ (the bicyclic semigroup). -/
theorem coe_quadrantSubsemiheap_zero : (quadrantSubsemiheap 0 0 : Set E) = E22 := rfl

private lemma exists_nat_mul_of_nonneg {n c : ℤ} {r σ : ℕ} (hr : r < σ)
    (hn : 0 ≤ n) (heq : n = (r : ℤ) + c * (σ : ℤ)) :
    ∃ m : ℕ, n = (r : ℤ) + (m : ℤ) * (σ : ℤ) := by
  have hc : 0 ≤ c := by
    by_contra hlt
    push Not at hlt
    have hle : c ≤ -1 := by omega
    have hmul : c * (σ : ℤ) ≤ (-1) * (σ : ℤ) :=
      mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg σ)
    omega
  exact ⟨c.toNat, by rw [Int.toNat_of_nonneg hc]; exact heq⟩

private lemma nat_mul_nonneg {m σ : ℕ} : (0 : ℤ) ≤ (m : ℤ) * (σ : ℤ) :=
  mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg σ)

/-- Grid subsemiheap $K_{\alpha, \beta}^\sigma = \{a_{\alpha + \ell \sigma, \beta + m \sigma} :
\ell, m \in \mathbb{N}_0\}$ for $\sigma > 0$. -/
def gridSubsemiheap (α β : ℤ) (σ : ℕ) (hσ : 0 < σ) : Subsemiheap E where
  carrier := {x : E | ∃ ℓ m : ℕ, x = a (α + (ℓ : ℤ) * σ) (β + (m : ℤ) * σ)}
  triple_mem' := by
    rintro _ _ _ ⟨ℓ₁, m₁, rfl⟩ ⟨ℓ₂, m₂, rfl⟩ ⟨ℓ₃, m₃, rfl⟩
    have hm₃ : (0 : ℤ) ≤ (m₃ : ℤ) * σ := nat_mul_nonneg
    have hℓ₁ : (0 : ℤ) ≤ (ℓ₁ : ℤ) * σ := nat_mul_nonneg
    have hσz : (0 : ℤ) < σ := Int.natCast_pos.mpr hσ
    by_cases hqj : β + (m₂ : ℤ) * σ ≤ β + (m₁ : ℤ) * σ
    · have hm₂₁ : (m₂ : ℤ) ≤ m₁ := by nlinarith
      by_cases hr : α + (ℓ₃ : ℤ) * σ ≤
          (α + (ℓ₂ : ℤ) * σ) + (β + (m₁ : ℤ) * σ) - (β + (m₂ : ℤ) * σ)
      · have hℓ₃_le : (ℓ₃ : ℤ) ≤ ℓ₂ + m₁ - m₂ := by nlinarith
        rw [triple_a_case1 hqj hr]
        obtain ⟨M, hM⟩ := exists_nat_mul_of_nonneg (r := 0) hσ
          (n := (β + (m₃ : ℤ) * σ) + (α + (ℓ₂ : ℤ) * σ) + (β + (m₁ : ℤ) * σ) -
            (β + (m₂ : ℤ) * σ) - (α + (ℓ₃ : ℤ) * σ) - β)
          (c := (m₃ : ℤ) + ℓ₂ + m₁ - m₂ - ℓ₃)
          (by have : ((m₃ : ℤ) + ℓ₂ + m₁ - m₂ - ℓ₃) * σ ≥ 0 := by nlinarith
              linarith)
          (by ring)
        rw [Nat.cast_zero, zero_add] at hM
        refine ⟨ℓ₁, M, ?_⟩
        congr 1
        linarith
      · have hℓ₃_gt : ℓ₂ + m₁ - m₂ < (ℓ₃ : ℤ) := by nlinarith
        rw [triple_a_case2 hqj (by omega)]
        obtain ⟨L, hL⟩ := exists_nat_mul_of_nonneg (r := 0) hσ
          (n := (α + (ℓ₁ : ℤ) * σ) + (α + (ℓ₃ : ℤ) * σ) - (α + (ℓ₂ : ℤ) * σ) -
            (β + (m₁ : ℤ) * σ) + (β + (m₂ : ℤ) * σ) - α)
          (c := (ℓ₁ : ℤ) + ℓ₃ - ℓ₂ - m₁ + m₂)
          (by have : ((ℓ₁ : ℤ) + ℓ₃ - ℓ₂ - m₁ + m₂) * σ ≥ 0 := by nlinarith
              linarith)
          (by ring)
        rw [Nat.cast_zero, zero_add] at hL
        refine ⟨L, m₃, ?_⟩
        congr 1
        linarith
    · have hm₁₂ : (m₁ : ℤ) < m₂ := by nlinarith
      by_cases hpr : α + (ℓ₂ : ℤ) * σ ≤ α + (ℓ₃ : ℤ) * σ
      · have hℓ₂₃ : (ℓ₂ : ℤ) ≤ ℓ₃ := by nlinarith
        rw [triple_a_case3 (by omega) hpr]
        obtain ⟨L, hL⟩ := exists_nat_mul_of_nonneg (r := 0) hσ
          (n := (α + (ℓ₁ : ℤ) * σ) + (β + (m₂ : ℤ) * σ) - (β + (m₁ : ℤ) * σ) +
            (α + (ℓ₃ : ℤ) * σ) - (α + (ℓ₂ : ℤ) * σ) - α)
          (c := (ℓ₁ : ℤ) + m₂ - m₁ + ℓ₃ - ℓ₂)
          (by have : ((ℓ₁ : ℤ) + m₂ - m₁ + ℓ₃ - ℓ₂) * σ ≥ 0 := by nlinarith
              linarith)
          (by ring)
        rw [Nat.cast_zero, zero_add] at hL
        refine ⟨L, m₃, ?_⟩
        congr 1
        linarith
      · have hℓ₃₂ : (ℓ₃ : ℤ) < ℓ₂ := by nlinarith
        rw [triple_a_case4 (by omega) (by omega)]
        obtain ⟨L, hL⟩ := exists_nat_mul_of_nonneg (r := 0) hσ
          (n := (α + (ℓ₁ : ℤ) * σ) + (β + (m₂ : ℤ) * σ) - (β + (m₁ : ℤ) * σ) - α)
          (c := (ℓ₁ : ℤ) + m₂ - m₁)
          (by have : ((ℓ₁ : ℤ) + m₂ - m₁) * σ ≥ 0 := by nlinarith
              linarith)
          (by ring)
        obtain ⟨M, hM⟩ := exists_nat_mul_of_nonneg (r := 0) hσ
          (n := (β + (m₃ : ℤ) * σ) + (α + (ℓ₂ : ℤ) * σ) - (α + (ℓ₃ : ℤ) * σ) - β)
          (c := (m₃ : ℤ) + ℓ₂ - ℓ₃)
          (by have : ((m₃ : ℤ) + ℓ₂ - ℓ₃) * σ ≥ 0 := by nlinarith
              linarith)
          (by ring)
        rw [Nat.cast_zero, zero_add] at hL hM
        refine ⟨L, M, ?_⟩
        congr 1 <;> linarith

@[simp] theorem mem_gridSubsemiheap_iff {α β : ℤ} {σ : ℕ} {hσ : 0 < σ} {x : E} :
    x ∈ gridSubsemiheap α β σ hσ ↔
      ∃ ℓ m : ℕ, x = a (α + (ℓ : ℤ) * σ) (β + (m : ℤ) * σ) := Iff.rfl

/-- Modular characterization of membership in `gridSubsemiheap α β σ hσ`. -/
theorem mem_gridSubsemiheap_iff_mod {α β : ℤ} {σ : ℕ} {hσ : 0 < σ} {x : E} :
    x ∈ gridSubsemiheap α β σ hσ ↔
      α ≤ x.left ∧ β ≤ x.right ∧ (x.left - α) % (σ : ℤ) = 0 ∧ (x.right - β) % (σ : ℤ) = 0 := by
  rw [mem_gridSubsemiheap_iff]
  constructor
  · rintro ⟨ℓ, m, rfl⟩
    simp only [a_left, a_right, add_sub_cancel_left, Int.mul_emod_left, and_true]
    exact ⟨le_add_of_nonneg_right nat_mul_nonneg, le_add_of_nonneg_right nat_mul_nonneg⟩
  · rintro ⟨hl, hr, hml, hmr⟩
    have hσpos : (0 : ℤ) < σ := Int.natCast_pos.mpr hσ
    have hdl : 0 ≤ (x.left - α) / (σ : ℤ) := Int.ediv_nonneg (by omega) (by omega)
    have hdr : 0 ≤ (x.right - β) / (σ : ℤ) := Int.ediv_nonneg (by omega) (by omega)
    refine ⟨((x.left - α) / (σ : ℤ)).toNat, ((x.right - β) / (σ : ℤ)).toNat, ?_⟩
    have heql := Int.emod_add_mul_ediv (x.left - α) (σ : ℤ)
    have heqr := Int.emod_add_mul_ediv (x.right - β) (σ : ℤ)
    rw [hml, zero_add] at heql
    rw [hmr, zero_add] at heqr
    ext
    · rw [a_left, Int.toNat_of_nonneg hdl]
      linarith
    · rw [a_right, Int.toNat_of_nonneg hdr]
      linarith

/-- For $\sigma = 1$, the grid subsemiheap $K_{\alpha, \beta}^1$ equals the quadrant
$K_{\alpha, \beta}$. -/
theorem gridSubsemiheap_one (α β : ℤ) :
    gridSubsemiheap α β 1 Nat.zero_lt_one = quadrantSubsemiheap α β := by
  refine Subsemiheap.ext_mem fun x ↦ ?_
  rw [mem_gridSubsemiheap_iff_mod, mem_quadrantSubsemiheap_iff]
  simp only [Nat.cast_one, Int.emod_one, and_true]

/-- Iterated row-pair propagation (Diagram 2): any subsemiheap $K$ containing $a_{\alpha, \beta}$
and $a_{\alpha, \beta + \sigma}$ ($\sigma > 0$) contains the entire grid
$K_{\alpha, \beta}^\sigma$. -/
theorem grid_subset_of_row_pair {K : Subsemiheap E} {α β : ℤ} {σ : ℕ} (hσ : 0 < σ)
    (h₀ : a α β ∈ K) (h₁ : a α (β + σ) ∈ K) :
    gridSubsemiheap α β σ hσ ≤ K := by
  have hrow : ∀ m : ℕ, a α (β + (m : ℤ) * σ) ∈ K := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      match m with
      | 0 => simpa only [Nat.cast_zero, zero_mul, add_zero] using h₀
      | 1 => simpa only [Nat.cast_one, one_mul] using h₁
      | m + 2 =>
        have hm0 := ih m (by omega)
        have hm1 := ih (m + 1) (by omega)
        have hstep := (lem_two_points_le hm0 hm1 le_rfl (by push_cast; nlinarith)).2.2.2.1
          (by push_cast; nlinarith)
        have hEq : β + ((m + 1 : ℕ) : ℤ) * σ +
            (β + ((m + 1 : ℕ) : ℤ) * σ - (β + (m : ℤ) * σ)) - (α - α) =
            β + ((m + 2 : ℕ) : ℤ) * σ := by push_cast; ring
        rwa [hEq] at hstep
  rintro x ⟨ℓ, m, rfl⟩
  have hcol : a (α + (ℓ : ℤ) * σ) β ∈ K := by
    have hx1 := (lem_two_points_le h₀ (hrow ℓ) le_rfl
      (le_add_of_nonneg_right nat_mul_nonneg)).1
    have hl : α + (β + (ℓ : ℤ) * σ) - β = α + (ℓ : ℤ) * σ := by omega
    have hr : β + α - α = β := by omega
    rwa [hl, hr] at hx1
  have ht := K.triple_mem hcol h₀ (hrow m)
  rw [triple_a_case1 (i := α + (ℓ : ℤ) * σ) (j := β) (p := α) (q := β) (r := α)
      (s := β + (m : ℤ) * σ) le_rfl
    (show α ≤ α + β - β from by omega)]
    at ht
  have hr : β + (m : ℤ) * σ + α + β - β - α = β + (m : ℤ) * σ := by omega
  rwa [hr] at ht

/-- Iterated column-pair propagation (Diagram 4): any subsemiheap $K$ containing
$a_{\alpha, \beta}$ and $a_{\alpha + \sigma, \beta}$ ($\sigma > 0$) contains the entire grid
$K_{\alpha, \beta}^\sigma$. -/
theorem grid_subset_of_col_pair {K : Subsemiheap E} {α β : ℤ} {σ : ℕ} (hσ : 0 < σ)
    (h₀ : a α β ∈ K) (h₁ : a (α + σ) β ∈ K) :
    gridSubsemiheap α β σ hσ ≤ K := by
  have hrow : a α (β + σ) ∈ K := by
    have hx1 := (lem_two_points_le h₀ h₁ (le_add_of_nonneg_right (Int.natCast_nonneg σ)) le_rfl).1
    have hl : α + β - β = α := by omega
    have hr : β + (α + (σ : ℤ)) - α = β + σ := by omega
    rwa [hl, hr] at hx1
  exact grid_subset_of_row_pair hσ h₀ hrow

/-- Shifted periodic subsemiheap
$\bigcup_{k \in A} K_{\alpha_0 + k,\, \beta_0 + ((k + d) \bmod \sigma)}^\sigma$ for $\sigma > 0$,
$d \in \mathbb{N}$, and $A \subseteq \{0, \dots, \sigma - 1\}$. -/
@[expose] def shiftedPeriodicSubsemiheap (α₀ β₀ : ℤ) (σ : ℕ) (hσ : 0 < σ) (d : ℕ)
    (A : Set ℕ) (hA : ∀ k ∈ A, k < σ) : Subsemiheap E where
  carrier :=
    ⋃ k ∈ A, (gridSubsemiheap (α₀ + k) (β₀ + ((k + d) % σ : ℕ)) σ hσ : Set E)
  triple_mem' := by
    have hrem : ∀ k : ℕ, (((k + d) % σ : ℕ) : ℤ) =
        (k : ℤ) + (d : ℤ) - (((k + d) / σ : ℕ) : ℤ) * (σ : ℤ) := fun k ↦ by
      have hdm : ((k + d) / σ) * σ + (k + d) % σ = k + d := by
        simpa [mul_comm] using Nat.div_add_mod (k + d) σ
      have hdmz : ((((k + d) / σ : ℕ) : ℤ) * (σ : ℤ)) + (((k + d) % σ : ℕ) : ℤ) =
          (k : ℤ) + (d : ℤ) := by
        exact_mod_cast hdm
      linarith
    intro x₁ x₂ x₃ hx₁ hx₂ hx₃
    simp only [Set.mem_iUnion, exists_prop, SetLike.mem_coe,
      mem_gridSubsemiheap_iff] at hx₁ hx₂ hx₃ ⊢
    rcases hx₁ with ⟨k₁, hk₁, ℓ₁, m₁, rfl⟩
    rcases hx₂ with ⟨k₂, hk₂, ℓ₂, m₂, rfl⟩
    rcases hx₃ with ⟨k₃, hk₃, ℓ₃, m₃, rfl⟩
    set r₁ := (k₁ + d) % σ
    set r₂ := (k₂ + d) % σ
    set r₃ := (k₃ + d) % σ
    have hr₁ : r₁ < σ := Nat.mod_lt _ hσ
    have hr₂ : r₂ < σ := Nat.mod_lt _ hσ
    have hr₃ : r₃ < σ := Nat.mod_lt _ hσ
    have hk₁lt : k₁ < σ := hA k₁ hk₁
    have hk₂lt : k₂ < σ := hA k₂ hk₂
    have hk₃lt : k₃ < σ := hA k₃ hk₃
    have hq₁ := hrem k₁
    have hq₂ := hrem k₂
    have hq₃ := hrem k₃
    have hσz : (0 : ℤ) < σ := Int.natCast_pos.mpr hσ
    by_cases hqj : β₀ + (r₂ : ℤ) + (m₂ : ℤ) * σ ≤ β₀ + (r₁ : ℤ) + (m₁ : ℤ) * σ
    · by_cases hr : α₀ + (k₃ : ℤ) + (ℓ₃ : ℤ) * σ ≤
          (α₀ + (k₂ : ℤ) + (ℓ₂ : ℤ) * σ) + (β₀ + (r₁ : ℤ) + (m₁ : ℤ) * σ) -
            (β₀ + (r₂ : ℤ) + (m₂ : ℤ) * σ)
      · rw [triple_a_case1 hqj hr]
        set cM := (m₃ : ℤ) + ℓ₂ + m₁ - m₂ - ℓ₃ + (((k₂ + d) / σ : ℕ) : ℤ) -
          (((k₃ + d) / σ : ℕ) : ℤ)
        have hnr : (β₀ + (r₃ : ℤ) + (m₃ : ℤ) * σ) + (α₀ + (k₂ : ℤ) + (ℓ₂ : ℤ) * σ) +
            (β₀ + (r₁ : ℤ) + (m₁ : ℤ) * σ) - (β₀ + (r₂ : ℤ) + (m₂ : ℤ) * σ) -
            (α₀ + (k₃ : ℤ) + (ℓ₃ : ℤ) * σ) - β₀ = (r₁ : ℤ) + cM * (σ : ℤ) := by
          simp only [cM]; linarith
        have hn0 : (r₃ : ℤ) + (m₃ : ℤ) * σ ≤ (r₁ : ℤ) + cM * (σ : ℤ) := by linarith
        have hr3_nonneg : (0 : ℤ) ≤ (r₃ : ℤ) + (m₃ : ℤ) * σ :=
          add_nonneg (Int.natCast_nonneg r₃) nat_mul_nonneg
        obtain ⟨M, hM⟩ := exists_nat_mul_of_nonneg (r := r₁) hr₁
          (by linarith) hnr
        refine ⟨k₁, hk₁, ℓ₁, M, ?_⟩
        congr 1
        linarith
      · rw [triple_a_case2 hqj (by omega)]
        set cL := (ℓ₁ : ℤ) + ℓ₃ - ℓ₂ - m₁ + m₂ + (((k₁ + d) / σ : ℕ) : ℤ) -
          (((k₂ + d) / σ : ℕ) : ℤ)
        have hnl : (α₀ + (k₁ : ℤ) + (ℓ₁ : ℤ) * σ) + (α₀ + (k₃ : ℤ) + (ℓ₃ : ℤ) * σ) -
            (α₀ + (k₂ : ℤ) + (ℓ₂ : ℤ) * σ) - (β₀ + (r₁ : ℤ) + (m₁ : ℤ) * σ) +
            (β₀ + (r₂ : ℤ) + (m₂ : ℤ) * σ) - α₀ = (k₃ : ℤ) + cL * (σ : ℤ) := by
          simp only [cL]; linarith
        have hk1_nonneg : (0 : ℤ) ≤ (k₁ : ℤ) + (ℓ₁ : ℤ) * σ :=
          add_nonneg (Int.natCast_nonneg k₁) nat_mul_nonneg
        obtain ⟨L, hL⟩ := exists_nat_mul_of_nonneg (r := k₃) hk₃lt
          (by linarith) hnl
        refine ⟨k₃, hk₃, L, m₃, ?_⟩
        congr 1
        linarith
    · by_cases hpr : α₀ + (k₂ : ℤ) + (ℓ₂ : ℤ) * σ ≤ α₀ + (k₃ : ℤ) + (ℓ₃ : ℤ) * σ
      · rw [triple_a_case3 (by omega) hpr]
        set cL := (ℓ₁ : ℤ) + m₂ - m₁ + ℓ₃ - ℓ₂ + (((k₁ + d) / σ : ℕ) : ℤ) -
          (((k₂ + d) / σ : ℕ) : ℤ)
        have hnl : (α₀ + (k₁ : ℤ) + (ℓ₁ : ℤ) * σ) + (β₀ + (r₂ : ℤ) + (m₂ : ℤ) * σ) -
            (β₀ + (r₁ : ℤ) + (m₁ : ℤ) * σ) + (α₀ + (k₃ : ℤ) + (ℓ₃ : ℤ) * σ) -
            (α₀ + (k₂ : ℤ) + (ℓ₂ : ℤ) * σ) - α₀ = (k₃ : ℤ) + cL * (σ : ℤ) := by
          simp only [cL]; linarith
        have hk1_nonneg : (0 : ℤ) ≤ (k₁ : ℤ) + (ℓ₁ : ℤ) * σ :=
          add_nonneg (Int.natCast_nonneg k₁) nat_mul_nonneg
        obtain ⟨L, hL⟩ := exists_nat_mul_of_nonneg (r := k₃) hk₃lt
          (by linarith) hnl
        refine ⟨k₃, hk₃, L, m₃, ?_⟩
        congr 1
        linarith
      · rw [triple_a_case4 (by omega) (by omega)]
        set cL := (ℓ₁ : ℤ) + m₂ - m₁ + (((k₁ + d) / σ : ℕ) : ℤ) - (((k₂ + d) / σ : ℕ) : ℤ)
        have hnl : (α₀ + (k₁ : ℤ) + (ℓ₁ : ℤ) * σ) + (β₀ + (r₂ : ℤ) + (m₂ : ℤ) * σ) -
            (β₀ + (r₁ : ℤ) + (m₁ : ℤ) * σ) - α₀ = (k₂ : ℤ) + cL * (σ : ℤ) := by
          simp only [cL]; linarith
        have hk1_nonneg : (0 : ℤ) ≤ (k₁ : ℤ) + (ℓ₁ : ℤ) * σ :=
          add_nonneg (Int.natCast_nonneg k₁) nat_mul_nonneg
        obtain ⟨L, hL⟩ := exists_nat_mul_of_nonneg (r := k₂) hk₂lt
          (by linarith) hnl
        set cM := (m₃ : ℤ) + ℓ₂ - ℓ₃ + (((k₂ + d) / σ : ℕ) : ℤ) - (((k₃ + d) / σ : ℕ) : ℤ)
        have hnr : (β₀ + (r₃ : ℤ) + (m₃ : ℤ) * σ) + (α₀ + (k₂ : ℤ) + (ℓ₂ : ℤ) * σ) -
            (α₀ + (k₃ : ℤ) + (ℓ₃ : ℤ) * σ) - β₀ = (r₂ : ℤ) + cM * (σ : ℤ) := by
          simp only [cM]; linarith
        have hr3_nonneg : (0 : ℤ) ≤ (r₃ : ℤ) + (m₃ : ℤ) * σ :=
          add_nonneg (Int.natCast_nonneg r₃) nat_mul_nonneg
        obtain ⟨M, hM⟩ := exists_nat_mul_of_nonneg (r := r₂) hr₂
          (by linarith) hnr
        refine ⟨k₂, hk₂, L, M, ?_⟩
        congr 1 <;> linarith

/-- Carrier identity for `shiftedPeriodicSubsemiheap`. -/
theorem coe_shiftedPeriodicSubsemiheap (α₀ β₀ : ℤ) (σ : ℕ) (hσ : 0 < σ) (d : ℕ)
    (A : Set ℕ) (hA : ∀ k ∈ A, k < σ) :
    (shiftedPeriodicSubsemiheap α₀ β₀ σ hσ d A hA : Set E) =
      ⋃ k ∈ A, (gridSubsemiheap (α₀ + k) (β₀ + ((k + d) % σ : ℕ)) σ hσ : Set E) := rfl

@[simp] theorem mem_shiftedPeriodicSubsemiheap_iff {α₀ β₀ : ℤ} {σ : ℕ} {hσ : 0 < σ}
    {d : ℕ} {A : Set ℕ} {hA : ∀ k ∈ A, k < σ} {x : E} :
    x ∈ shiftedPeriodicSubsemiheap α₀ β₀ σ hσ d A hA ↔
      ∃ k ∈ A, x ∈ gridSubsemiheap (α₀ + k) (β₀ + ((k + d) % σ : ℕ)) σ hσ := by
  change x ∈ ⋃ k ∈ A, (gridSubsemiheap (α₀ + k) (β₀ + ((k + d) % σ : ℕ)) σ hσ : Set E) ↔ _
  simp only [Set.mem_iUnion, exists_prop, SetLike.mem_coe]

/-- Unshifted periodic subsemiheap $\bigcup_{k \in A} K_{\alpha_0 + k, \beta_0 + k}^\sigma$
(the $d = 0$ specialization of `shiftedPeriodicSubsemiheap`). -/
@[expose] def periodicSubsemiheap (α₀ β₀ : ℤ) (σ : ℕ) (hσ : 0 < σ) (A : Set ℕ)
    (hA : ∀ k ∈ A, k < σ) : Subsemiheap E :=
  shiftedPeriodicSubsemiheap α₀ β₀ σ hσ 0 A hA

@[simp] theorem mem_periodicSubsemiheap_iff {α₀ β₀ : ℤ} {σ : ℕ} {hσ : 0 < σ}
    {A : Set ℕ} {hA : ∀ k ∈ A, k < σ} {x : E} :
    x ∈ periodicSubsemiheap α₀ β₀ σ hσ A hA ↔
      ∃ k ∈ A, x ∈ gridSubsemiheap (α₀ + k) (β₀ + k) σ hσ := by
  unfold periodicSubsemiheap
  rw [mem_shiftedPeriodicSubsemiheap_iff]
  refine exists_congr fun k ↦ and_congr_right fun hk ↦ ?_
  rw [add_zero, Nat.mod_eq_of_lt (hA k hk)]

/-- Carrier identity for `periodicSubsemiheap`. -/
theorem coe_periodicSubsemiheap (α₀ β₀ : ℤ) (σ : ℕ) (hσ : 0 < σ) (A : Set ℕ)
    (hA : ∀ k ∈ A, k < σ) :
    (periodicSubsemiheap α₀ β₀ σ hσ A hA : Set E) =
      ⋃ k ∈ A, (gridSubsemiheap (α₀ + k) (β₀ + k) σ hσ : Set E) := by
  ext x
  simp only [SetLike.mem_coe, mem_periodicSubsemiheap_iff, Set.mem_iUnion, exists_prop]

/-- Exact characterization of when `periodicSubsemiheap α₀ β₀ σ hσ A hA` (with $A \ne \emptyset$)
is an inverse subsemigroup of $E$: if and only if $\alpha_0 = \beta_0$. -/
theorem isInverseSubsemigroup_periodicSubsemiheap_iff {α₀ β₀ : ℤ} {σ : ℕ} (hσ : 0 < σ)
    {A : Set ℕ} (hA : ∀ k ∈ A, k < σ) (hAne : A.Nonempty) :
    IsInverseSubsemigroup (periodicSubsemiheap α₀ β₀ σ hσ A hA : Set E) ↔ α₀ = β₀ := by
  rw [isInverseSubsemigroup_iff]
  constructor
  · rintro ⟨_, hstar⟩
    obtain ⟨k₀, hk₀A, hk₀min⟩ := (Nat.lt_wfRel.wf).has_min A hAne
    have hmem : a (α₀ + k₀) (β₀ + k₀) ∈ (periodicSubsemiheap α₀ β₀ σ hσ A hA : Set E) := by
      rw [SetLike.mem_coe, mem_periodicSubsemiheap_iff]
      exact ⟨k₀, hk₀A, 0, 0, by simp only [Nat.cast_zero, zero_mul, add_zero]⟩
    have hs := hstar hmem
    rw [SetLike.mem_coe, mem_periodicSubsemiheap_iff] at hs
    rcases hs with ⟨k', hk'A, ℓ, m, hEq⟩
    rw [star_a, a_inj] at hEq
    have hk₀le : k₀ ≤ k' := not_lt.mp (hk₀min k' hk'A)
    have hℓ : (0 : ℤ) ≤ (ℓ : ℤ) * σ := nat_mul_nonneg
    have hm : (0 : ℤ) ≤ (m : ℤ) * σ := nat_mul_nonneg
    omega
  · rintro rfl
    refine ⟨?_, ?_⟩
    · intro x y hx hy
      rw [SetLike.mem_coe, mem_periodicSubsemiheap_iff] at hx hy ⊢
      rcases hx with ⟨k₁, hk₁, ℓ₁, m₁, rfl⟩
      rcases hy with ⟨k₂, hk₂, ℓ₂, m₂, rfl⟩
      rw [a_mul_a_eq_ite]
      split_ifs with hle
      · obtain ⟨M, hM⟩ := exists_nat_mul_of_nonneg (r := k₁) (hA k₁ hk₁)
          (n := (α₀ + (k₂ : ℤ) + (m₂ : ℤ) * σ) + (α₀ + (k₁ : ℤ) + (m₁ : ℤ) * σ) -
            (α₀ + (k₂ : ℤ) + (ℓ₂ : ℤ) * σ) - α₀)
          (c := (m₂ : ℤ) + m₁ - ℓ₂)
          (by have hk2 : (0 : ℤ) ≤ (k₂ : ℤ) + (m₂ : ℤ) * σ :=
                add_nonneg (Int.natCast_nonneg k₂) nat_mul_nonneg
              linarith)
          (by ring)
        refine ⟨k₁, hk₁, ℓ₁, M, ?_⟩
        congr 1
        linarith
      · obtain ⟨L, hL⟩ := exists_nat_mul_of_nonneg (r := k₂) (hA k₂ hk₂)
          (n := (α₀ + (k₁ : ℤ) + (ℓ₁ : ℤ) * σ) + (α₀ + (k₂ : ℤ) + (ℓ₂ : ℤ) * σ) -
            (α₀ + (k₁ : ℤ) + (m₁ : ℤ) * σ) - α₀)
          (c := (ℓ₁ : ℤ) + ℓ₂ - m₁)
          (by have hk1 : (0 : ℤ) ≤ (k₁ : ℤ) + (ℓ₁ : ℤ) * σ :=
                add_nonneg (Int.natCast_nonneg k₁) nat_mul_nonneg
              linarith)
          (by ring)
        refine ⟨k₂, hk₂, L, m₂, ?_⟩
        congr 1
        linarith
    · intro x hx
      rw [SetLike.mem_coe, mem_periodicSubsemiheap_iff] at hx ⊢
      rcases hx with ⟨k, hk, ℓ, m, rfl⟩
      exact ⟨k, hk, m, ℓ, star_a _ _⟩

/-- Counterexample showing `periodicSubsemiheap` need not be an inverse subsemigroup when
$\alpha_0 \ne \beta_0$: for $\alpha_0 = 0, \beta_0 = 1, \sigma = 1, A = \{0\}$, we have
$a_{0, 1} \in K$ while $a_{0, 1}^* = a_{1, 0} \notin K$. -/
theorem example27_not_inverseSubsemigroup_counterexample :
    let hA : ∀ k ∈ ({0} : Set ℕ), k < 1 := fun k hk ↦ by
      simp only [Set.mem_singleton_iff] at hk; omega
    let K := periodicSubsemiheap 0 1 1 Nat.zero_lt_one {0} hA
    a 0 1 ∈ K ∧ star (a 0 1) ∉ K ∧ ¬ IsInverseSubsemigroup (K : Set E) := by
  intro hA K
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_periodicSubsemiheap_iff]
    exact ⟨0, Set.mem_singleton 0, 0, 0, by simp only [Nat.cast_zero, zero_mul, add_zero]⟩
  · intro h
    rw [mem_periodicSubsemiheap_iff] at h
    rcases h with ⟨k, hk, ℓ, m, hEq⟩
    simp only [Set.mem_singleton_iff] at hk
    subst hk
    rw [star_a, a_inj] at hEq
    omega
  · rw [isInverseSubsemigroup_periodicSubsemiheap_iff Nat.zero_lt_one hA ⟨0, Set.mem_singleton 0⟩]
    omega

/-- Diagonal-plus-periodic subsemiheap
$D_{\alpha_0, \beta_0}(S) \cup \bigcup_{k \in A} K_{\alpha_0 + k_0 + k, \beta_0 + k_0 + k}^\sigma$,
where every $s \in S$ satisfies $s < k_0$. -/
def diagPlusPeriodicSubsemiheap (α₀ β₀ : ℤ) (k₀ : ℕ) (S : Set ℕ) (hS : ∀ s ∈ S, s < k₀)
    (σ : ℕ) (hσ : 0 < σ) (A : Set ℕ) (hA : ∀ k ∈ A, k < σ) : Subsemiheap E where
  carrier :=
    (diagSubsemiheap α₀ β₀ (Nat.cast '' S) : Set E) ∪
      (periodicSubsemiheap (α₀ + k₀) (β₀ + k₀) σ hσ A hA : Set E)
  triple_mem' := by
    let D := diagSubsemiheap α₀ β₀ (Nat.cast '' S)
    let P := periodicSubsemiheap (α₀ + k₀) (β₀ + k₀) σ hσ A hA
    rintro x y z (hx | hx) (hy | hy) (hz | hz)
    · exact Or.inl (D.triple_mem hx hy hz)
    · rcases hx with ⟨_, ⟨s₁, hs₁, rfl⟩, rfl⟩
      rcases hy with ⟨_, ⟨s₂, hs₂, rfl⟩, rfl⟩
      rcases (mem_periodicSubsemiheap_iff.mp hz) with ⟨k, hk, ℓ, m, rfl⟩
      have h1 : s₁ < k₀ := hS s₁ hs₁
      have h2 : s₂ < k₀ := hS s₂ hs₂
      have hℓ : (0 : ℤ) ≤ (k : ℤ) + (ℓ : ℤ) * σ :=
        add_nonneg (Int.natCast_nonneg k) nat_mul_nonneg
      refine Or.inr (mem_periodicSubsemiheap_iff.mpr ⟨k, hk, ℓ, m, ?_⟩)
      by_cases h12 : s₂ ≤ s₁
      · rw [triple_a_case2 (by omega) (by omega)]
        congr 1; omega
      · rw [triple_a_case3 (by omega) (by omega)]
        congr 1; omega
    · rcases hx with ⟨_, ⟨s₁, hs₁, rfl⟩, rfl⟩
      rcases (mem_periodicSubsemiheap_iff.mp hy) with ⟨k, hk, ℓ, m, rfl⟩
      rcases hz with ⟨_, ⟨s₃, hs₃, rfl⟩, rfl⟩
      have h1 : s₁ < k₀ := hS s₁ hs₁
      have h3 : s₃ < k₀ := hS s₃ hs₃
      have hℓ : (0 : ℤ) ≤ (k : ℤ) + (ℓ : ℤ) * σ :=
        add_nonneg (Int.natCast_nonneg k) nat_mul_nonneg
      have hm : (0 : ℤ) ≤ (k : ℤ) + (m : ℤ) * σ :=
        add_nonneg (Int.natCast_nonneg k) nat_mul_nonneg
      refine Or.inr (mem_periodicSubsemiheap_iff.mpr ⟨k, hk, m, ℓ, ?_⟩)
      rw [triple_a_case4 (by omega) (by omega)]
      congr 1 <;> omega
    · rcases hx with ⟨_, ⟨s₁, hs₁, rfl⟩, rfl⟩
      rcases (mem_periodicSubsemiheap_iff.mp hy) with ⟨k₁, hk₁, ℓ₁, m₁, rfl⟩
      rcases (mem_periodicSubsemiheap_iff.mp hz) with ⟨k₂, hk₂, ℓ₂, m₂, rfl⟩
      have h1 : s₁ < k₀ := hS s₁ hs₁
      have hℓ₁ : (0 : ℤ) ≤ (k₁ : ℤ) + (ℓ₁ : ℤ) * σ :=
        add_nonneg (Int.natCast_nonneg k₁) nat_mul_nonneg
      have hm₁ : (0 : ℤ) ≤ (k₁ : ℤ) + (m₁ : ℤ) * σ :=
        add_nonneg (Int.natCast_nonneg k₁) nat_mul_nonneg
      have hℓ₂ : (0 : ℤ) ≤ (k₂ : ℤ) + (ℓ₂ : ℤ) * σ :=
        add_nonneg (Int.natCast_nonneg k₂) nat_mul_nonneg
      have hm₂ : (0 : ℤ) ≤ (k₂ : ℤ) + (m₂ : ℤ) * σ :=
        add_nonneg (Int.natCast_nonneg k₂) nat_mul_nonneg
      by_cases hpr : α₀ + k₀ + k₁ + (ℓ₁ : ℤ) * σ ≤ α₀ + k₀ + k₂ + (ℓ₂ : ℤ) * σ
      · rw [triple_a_case3 (by omega) hpr]
        obtain ⟨L, hL⟩ := exists_nat_mul_of_nonneg (r := k₂) (hA k₂ hk₂)
          (n := (α₀ + s₁) + (β₀ + k₀ + k₁ + (m₁ : ℤ) * σ) - (β₀ + s₁) +
            (α₀ + k₀ + k₂ + (ℓ₂ : ℤ) * σ) - (α₀ + k₀ + k₁ + (ℓ₁ : ℤ) * σ) - (α₀ + k₀))
          (c := (m₁ : ℤ) + ℓ₂ - ℓ₁)
          (by have hk2 : (0 : ℤ) ≤ (k₂ : ℤ) + (ℓ₂ : ℤ) * σ := hℓ₂; linarith)
          (by ring)
        refine Or.inr (mem_periodicSubsemiheap_iff.mpr ⟨k₂, hk₂, L, m₂, ?_⟩)
        congr 1; linarith
      · rw [triple_a_case4 (by omega) (by omega)]
        obtain ⟨M, hM⟩ := exists_nat_mul_of_nonneg (r := k₁) (hA k₁ hk₁)
          (n := (β₀ + k₀ + k₂ + (m₂ : ℤ) * σ) + (α₀ + k₀ + k₁ + (ℓ₁ : ℤ) * σ) -
            (α₀ + k₀ + k₂ + (ℓ₂ : ℤ) * σ) - (β₀ + k₀))
          (c := (m₂ : ℤ) + ℓ₁ - ℓ₂)
          (by linarith) (by ring)
        refine Or.inr (mem_periodicSubsemiheap_iff.mpr ⟨k₁, hk₁, m₁, M, ?_⟩)
        congr 1 <;> linarith
    · rcases (mem_periodicSubsemiheap_iff.mp hx) with ⟨k, hk, ℓ, m, rfl⟩
      rcases hy with ⟨_, ⟨s₂, hs₂, rfl⟩, rfl⟩
      rcases hz with ⟨_, ⟨s₃, hs₃, rfl⟩, rfl⟩
      have h2 : s₂ < k₀ := hS s₂ hs₂
      have h3 : s₃ < k₀ := hS s₃ hs₃
      have hm : (0 : ℤ) ≤ (k : ℤ) + (m : ℤ) * σ :=
        add_nonneg (Int.natCast_nonneg k) nat_mul_nonneg
      refine Or.inr (mem_periodicSubsemiheap_iff.mpr ⟨k, hk, ℓ, m, ?_⟩)
      rw [triple_a_case1 (by omega) (by omega)]
      congr 1; omega
    · rcases (mem_periodicSubsemiheap_iff.mp hx) with ⟨k₁, hk₁, ℓ₁, m₁, rfl⟩
      rcases hy with ⟨_, ⟨s₂, hs₂, rfl⟩, rfl⟩
      rcases (mem_periodicSubsemiheap_iff.mp hz) with ⟨k₂, hk₂, ℓ₂, m₂, rfl⟩
      have h2 : s₂ < k₀ := hS s₂ hs₂
      have hℓ₁ : (0 : ℤ) ≤ (k₁ : ℤ) + (ℓ₁ : ℤ) * σ :=
        add_nonneg (Int.natCast_nonneg k₁) nat_mul_nonneg
      have hm₁ : (0 : ℤ) ≤ (k₁ : ℤ) + (m₁ : ℤ) * σ :=
        add_nonneg (Int.natCast_nonneg k₁) nat_mul_nonneg
      have hm₂ : (0 : ℤ) ≤ (k₂ : ℤ) + (m₂ : ℤ) * σ :=
        add_nonneg (Int.natCast_nonneg k₂) nat_mul_nonneg
      by_cases hr : α₀ + k₀ + k₂ + (ℓ₂ : ℤ) * σ ≤
          (α₀ + s₂) + (β₀ + k₀ + k₁ + (m₁ : ℤ) * σ) - (β₀ + s₂)
      · rw [triple_a_case1 (by omega) hr]
        obtain ⟨M, hM⟩ := exists_nat_mul_of_nonneg (r := k₁) (hA k₁ hk₁)
          (n := (β₀ + k₀ + k₂ + (m₂ : ℤ) * σ) + (α₀ + s₂) + (β₀ + k₀ + k₁ + (m₁ : ℤ) * σ) -
            (β₀ + s₂) - (α₀ + k₀ + k₂ + (ℓ₂ : ℤ) * σ) - (β₀ + k₀))
          (c := (m₂ : ℤ) + m₁ - ℓ₂)
          (by linarith) (by ring)
        refine Or.inr (mem_periodicSubsemiheap_iff.mpr ⟨k₁, hk₁, ℓ₁, M, ?_⟩)
        congr 1; linarith
      · rw [triple_a_case2 (by omega) (by omega)]
        obtain ⟨L, hL⟩ := exists_nat_mul_of_nonneg (r := k₂) (hA k₂ hk₂)
          (n := (α₀ + k₀ + k₁ + (ℓ₁ : ℤ) * σ) + (α₀ + k₀ + k₂ + (ℓ₂ : ℤ) * σ) - (α₀ + s₂) -
            (β₀ + k₀ + k₁ + (m₁ : ℤ) * σ) + (β₀ + s₂) - (α₀ + k₀))
          (c := (ℓ₁ : ℤ) + ℓ₂ - m₁)
          (by linarith) (by ring)
        refine Or.inr (mem_periodicSubsemiheap_iff.mpr ⟨k₂, hk₂, L, m₂, ?_⟩)
        congr 1; linarith
    · rcases (mem_periodicSubsemiheap_iff.mp hx) with ⟨k₁, hk₁, ℓ₁, m₁, rfl⟩
      rcases (mem_periodicSubsemiheap_iff.mp hy) with ⟨k₂, hk₂, ℓ₂, m₂, rfl⟩
      rcases hz with ⟨_, ⟨s₃, hs₃, rfl⟩, rfl⟩
      have h3 : s₃ < k₀ := hS s₃ hs₃
      have hℓ₁ : (0 : ℤ) ≤ (k₁ : ℤ) + (ℓ₁ : ℤ) * σ :=
        add_nonneg (Int.natCast_nonneg k₁) nat_mul_nonneg
      have hℓ₂ : (0 : ℤ) ≤ (k₂ : ℤ) + (ℓ₂ : ℤ) * σ :=
        add_nonneg (Int.natCast_nonneg k₂) nat_mul_nonneg
      by_cases hqj : β₀ + k₀ + k₂ + (m₂ : ℤ) * σ ≤ β₀ + k₀ + k₁ + (m₁ : ℤ) * σ
      · rw [triple_a_case1 hqj (by omega)]
        obtain ⟨M, hM⟩ := exists_nat_mul_of_nonneg (r := k₁) (hA k₁ hk₁)
          (n := (β₀ + s₃) + (α₀ + k₀ + k₂ + (ℓ₂ : ℤ) * σ) + (β₀ + k₀ + k₁ + (m₁ : ℤ) * σ) -
            (β₀ + k₀ + k₂ + (m₂ : ℤ) * σ) - (α₀ + s₃) - (β₀ + k₀))
          (c := (ℓ₂ : ℤ) + m₁ - m₂)
          (by linarith) (by ring)
        refine Or.inr (mem_periodicSubsemiheap_iff.mpr ⟨k₁, hk₁, ℓ₁, M, ?_⟩)
        congr 1; linarith
      · rw [triple_a_case4 (by omega) (by omega)]
        obtain ⟨L, hL⟩ := exists_nat_mul_of_nonneg (r := k₂) (hA k₂ hk₂)
          (n := (α₀ + k₀ + k₁ + (ℓ₁ : ℤ) * σ) + (β₀ + k₀ + k₂ + (m₂ : ℤ) * σ) -
            (β₀ + k₀ + k₁ + (m₁ : ℤ) * σ) - (α₀ + k₀))
          (c := (ℓ₁ : ℤ) + m₂ - m₁)
          (by linarith) (by ring)
        refine Or.inr (mem_periodicSubsemiheap_iff.mpr ⟨k₂, hk₂, L, ℓ₂, ?_⟩)
        congr 1 <;> linarith
    · exact Or.inr (P.triple_mem hx hy hz)

@[simp] theorem mem_diagPlusPeriodicSubsemiheap_iff {α₀ β₀ : ℤ} {k₀ : ℕ} {S : Set ℕ}
    {hS : ∀ s ∈ S, s < k₀} {σ : ℕ} {hσ : 0 < σ} {A : Set ℕ} {hA : ∀ k ∈ A, k < σ} {x : E} :
    x ∈ diagPlusPeriodicSubsemiheap α₀ β₀ k₀ S hS σ hσ A hA ↔
      (∃ s ∈ S, x = a (α₀ + s) (β₀ + s)) ∨
        x ∈ periodicSubsemiheap (α₀ + k₀) (β₀ + k₀) σ hσ A hA := by
  change x ∈ (diagSubsemiheap α₀ β₀ (Nat.cast '' S) : Set E) ∪
    (periodicSubsemiheap (α₀ + k₀) (β₀ + k₀) σ hσ A hA : Set E) ↔ _
  simp only [Set.mem_union, SetLike.mem_coe, mem_diagSubsemiheap_iff, Set.mem_image]
  refine or_congr_left ⟨?_, fun ⟨s, hs, hx⟩ ↦ ⟨s, ⟨s, hs, rfl⟩, hx⟩⟩
  rintro ⟨_, ⟨s, hs, rfl⟩, hx⟩
  exact ⟨s, hs, hx⟩

/-- Repaired diagonal-plus-grid subsemiheap
$D_{\alpha_0, \beta_0}(S) \cup K_{\alpha_0 + k_0, \beta_0 + k_0}^\sigma$ for $S \subseteq
\{0, \dots, k_0 - 1\}$ (requiring every diagonal shift to lie strictly below $k_0$). -/
def diagPlusGridSubsemiheap (α₀ β₀ : ℤ) (k₀ : ℕ) (S : Set ℕ) (hS : ∀ s ∈ S, s < k₀)
    (σ : ℕ) (hσ : 0 < σ) : Subsemiheap E :=
  (diagPlusPeriodicSubsemiheap α₀ β₀ k₀ S hS σ hσ {0}
      (fun _ hk ↦ by simpa only [Set.mem_singleton_iff] using hk ▸ hσ)).copy
    ((diagSubsemiheap α₀ β₀ (Nat.cast '' S) : Set E) ∪
      (gridSubsemiheap (α₀ + k₀) (β₀ + k₀) σ hσ : Set E))
    (by
      ext x
      simp only [SetLike.mem_coe, mem_diagPlusPeriodicSubsemiheap_iff, Set.mem_union,
        mem_diagSubsemiheap_iff, Set.mem_image, mem_periodicSubsemiheap_iff,
        Set.mem_singleton_iff, exists_eq_left, Nat.cast_zero, add_zero]
      constructor
      · rintro (⟨_, ⟨s, hs, rfl⟩, rfl⟩ | hx)
        · exact Or.inl ⟨s, hs, rfl⟩
        · exact Or.inr hx
      · rintro (⟨s, hs, rfl⟩ | hx)
        · exact Or.inl ⟨(s : ℤ), ⟨s, hs, rfl⟩, rfl⟩
        · exact Or.inr hx)

@[simp] theorem mem_diagPlusGridSubsemiheap_iff {α₀ β₀ : ℤ} {k₀ : ℕ} {S : Set ℕ}
    {hS : ∀ s ∈ S, s < k₀} {σ : ℕ} {hσ : 0 < σ} {x : E} :
    x ∈ diagPlusGridSubsemiheap α₀ β₀ k₀ S hS σ hσ ↔
      (∃ s ∈ S, x = a (α₀ + s) (β₀ + s)) ∨
        x ∈ gridSubsemiheap (α₀ + k₀) (β₀ + k₀) σ hσ := by
  change x ∈ (diagSubsemiheap α₀ β₀ (Nat.cast '' S) : Set E) ∪
    (gridSubsemiheap (α₀ + k₀) (β₀ + k₀) σ hσ : Set E) ↔ _
  simp only [Set.mem_union, SetLike.mem_coe, mem_diagSubsemiheap_iff, Set.mem_image]
  refine or_congr_left ⟨?_, fun ⟨s, hs, hx⟩ ↦ ⟨s, ⟨s, hs, rfl⟩, hx⟩⟩
  rintro ⟨_, ⟨s, hs, rfl⟩, hx⟩
  exact ⟨s, hs, hx⟩

/-- Counterexample showing the omitted bound $k_{\ell_0 - 1} < k_{\ell_0}$ in `ex:1201211` is
necessary: for $\alpha_0 = \beta_0 = 0, k_1 = 4, k_2 = 1, \sigma = 2$, the set
$S = \{a_{0, 0}, a_{4, 4}\} \cup K_{1, 1}^2$ contains $a_{4, 4}$ and $a_{1, 3}$, yet
$a_{4, 4} a_{1, 3}^* a_{4, 4} = a_{6, 4} \notin S$. -/
theorem example26_missing_bound_counterexample :
    let S : Set E := {a 0 0, a 4 4} ∪ (gridSubsemiheap 1 1 2 (by decide) : Set E)
    a 4 4 ∈ S ∧ a 1 3 ∈ S ∧ Semiheap.triple (a 4 4) (a 1 3) (a 4 4) = a 6 4 ∧ a 6 4 ∉ S ∧
      ¬ ∃ K : Subsemiheap E, (K : Set E) = S := by
  intro S
  have h44 : a 4 4 ∈ S := Or.inl (Or.inr rfl)
  have h13 : a 1 3 ∈ S := Or.inr ⟨0, 1, by norm_num⟩
  have htr : Semiheap.triple (a 4 4) (a 1 3) (a 4 4) = a 6 4 := by
    rw [triple_a_case2 (by omega) (by omega)]
    norm_num
  have h64 : a 6 4 ∉ S := by
    rintro ((h | h) | ⟨ℓ, m, hEq⟩)
    · rw [a_inj] at h; omega
    · simp only [Set.mem_singleton_iff] at h
      rw [a_inj] at h; omega
    · rw [a_inj] at hEq; omega
  refine ⟨h44, h13, htr, h64, ?_⟩
  rintro ⟨K, hK⟩
  have hm := K.triple_mem (show a 4 4 ∈ K by rwa [← SetLike.mem_coe, hK])
    (show a 1 3 ∈ K by rwa [← SetLike.mem_coe, hK])
    (show a 4 4 ∈ K by rwa [← SetLike.mem_coe, hK])
  rw [htr, ← SetLike.mem_coe, hK] at hm
  exact h64 hm

/-! ### Section 2 (Remark 2.8): Involution Anti-Equivalence, Translations, and Separation -/

/-- The adjoint involution $a_{i, j} \mapsto a_{j, i}$ is a semiheap anti-automorphism of $E$. -/
@[expose] def starAntiEquiv : SemiheapAntiEquiv E E := InverseSemigroup.starSemiheapAntiEquiv E

@[simp] theorem starAntiEquiv_apply (x : E) : starAntiEquiv x = star x := rfl

@[simp] theorem translate_a (α β i j : ℤ) :
    ExtendedBicyclic.translate α β (a i j) = a (i + α) (j + β) := rfl

/-- Coordinate translation $\varphi_{\alpha, \beta}(a_{i, j}) = a_{i + \alpha, j + \beta}$ is a
semiheap automorphism of $E$. -/
@[expose] def translateSemiheapEquiv (α β : ℤ) : SemiheapEquiv E E where
  equiv :=
    { toFun := ExtendedBicyclic.translate α β
      invFun := ExtendedBicyclic.translate (-α) (-β)
      left_inv := fun x ↦ by
        rw [ExtendedBicyclic.translate_comp, neg_add_cancel, neg_add_cancel,
          ExtendedBicyclic.translate_zero]
      right_inv := fun x ↦ by
        rw [ExtendedBicyclic.translate_comp, add_neg_cancel, add_neg_cancel,
          ExtendedBicyclic.translate_zero] }
  map_triple' x y z := ExtendedBicyclic.translate_mul_star_mul α β x y z

@[simp] theorem translateSemiheapEquiv_apply (α β : ℤ) (x : E) :
    translateSemiheapEquiv α β x = ExtendedBicyclic.translate α β x := rfl

/-- Action of `translateSemiheapEquiv α β` on `a i j`. -/
theorem translateSemiheapEquiv_a (α β i j : ℤ) :
    translateSemiheapEquiv α β (a i j) = a (i + α) (j + β) := rfl

@[simp] theorem translateSemiheapEquiv_symm (α β : ℤ) :
    (translateSemiheapEquiv α β).symm = translateSemiheapEquiv (-α) (-β) :=
  SemiheapEquiv.ext fun _ ↦ rfl

/-- Translating the quadrant $K_{\alpha, \beta}$ by $(-\alpha, -\beta)$ maps it onto the
bicyclic quadrant $K_{0, 0}$. -/
theorem map_translateSemiheapEquiv_quadrant (α β : ℤ) :
    (quadrantSubsemiheap α β).map (translateSemiheapEquiv (-α) (-β)).toSemiheapHom =
      quadrantSubsemiheap 0 0 := by
  refine Subsemiheap.ext_mem fun y ↦ ?_
  rw [Subsemiheap.mem_map, mem_quadrantSubsemiheap_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_quadrantSubsemiheap_iff] at hx
    simp only [SemiheapEquiv.coe_toSemiheapHom, translateSemiheapEquiv_apply,
      ExtendedBicyclic.translate_left, ExtendedBicyclic.translate_right]
    omega
  · rintro ⟨hl, hr⟩
    refine ⟨a (y.left + α) (y.right + β), ?_, ?_⟩
    · rw [mem_quadrantSubsemiheap_iff, a_left, a_right]
      omega
    · simp only [SemiheapEquiv.coe_toSemiheapHom, translateSemiheapEquiv_apply, translate_a]
      ext <;> simp only [a_left, a_right] <;> omega

/-- Every subsemiheap $K \le K_{\alpha, \beta}$ translates via $\varphi_{-\alpha, -\beta}$ to a
subsemiheap of the bicyclic semigroup $K_{0, 0}$. -/
theorem subsemiheap_translate_to_bicyclic {α β : ℤ} {K : Subsemiheap E}
    (hK : K ≤ quadrantSubsemiheap α β) :
    K.map (translateSemiheapEquiv (-α) (-β)).toSemiheapHom ≤ quadrantSubsemiheap 0 0 := by
  rw [← map_translateSemiheapEquiv_quadrant α β]
  exact Subsemiheap.map_mono hK

/-- The upper-triangular bicyclic subsemigroup $\{(i, j) \in K_{0, 0} \mid i \le j\}$ of $E$. -/
def bicyclicLeSubsemigroup : Subsemigroup E where
  carrier := {x : E | 0 ≤ x.left ∧ 0 ≤ x.right ∧ x.left ≤ x.right}
  mul_mem' := by
    rintro x y ⟨hxl, hxr, hxle⟩ ⟨hyl, hyr, hyle⟩
    simp only [Set.mem_ofPred_eq, ExtendedBicyclic.mul_left, ExtendedBicyclic.mul_right]
    omega

@[simp] theorem mem_bicyclicLeSubsemigroup_iff {x : E} :
    x ∈ bicyclicLeSubsemigroup ↔ 0 ≤ x.left ∧ 0 ≤ x.right ∧ x.left ≤ x.right := Iff.rfl

/-- `bicyclicLeSubsemigroup` is contained in the bicyclic semigroup $K_{0, 0}$. -/
theorem bicyclicLeSubsemigroup_subset_bicyclic :
    (bicyclicLeSubsemigroup : Set E) ⊆ quadrantSubsemiheap 0 0 := fun _ hx ↦ ⟨hx.1, hx.2.1⟩

/-- Witness showing `bicyclicLeSubsemigroup` is not closed under `Semiheap.triple`:
$[a_{1, 1}, a_{0, 1}, a_{1, 1}] = a_{2, 1} \notin \mathrm{bicyclicLeSubsemigroup}$. -/
theorem triple_notMem_bicyclicLeSubsemigroup :
    Semiheap.triple (a 1 1) (a 0 1) (a 1 1) = a 2 1 ∧ a 2 1 ∉ bicyclicLeSubsemigroup := by
  refine ⟨?_, ?_⟩
  · rw [triple_a_case2 (by omega) (by omega)]
    norm_num
  · rw [mem_bicyclicLeSubsemigroup_iff, a_left, a_right]
    omega

/-- There is no subsemiheap of $E$ whose carrier is the bicyclic subsemigroup
`bicyclicLeSubsemigroup` (demonstrating that subsemigroups of $K_{0, 0}$ need not be
subsemiheaps). -/
theorem not_exists_subsemiheap_bicyclicLeSubsemigroup :
    ¬ ∃ K : Subsemiheap E, (K : Set E) = bicyclicLeSubsemigroup := by
  rintro ⟨K, hK⟩
  have hm := K.triple_mem
    (show a 1 1 ∈ K by rw [← SetLike.mem_coe, hK]; simp [a_left, a_right])
    (show a 0 1 ∈ K by rw [← SetLike.mem_coe, hK]; simp [a_left, a_right])
    (show a 1 1 ∈ K by rw [← SetLike.mem_coe, hK]; simp [a_left, a_right])
  rw [triple_notMem_bicyclicLeSubsemigroup.1, ← SetLike.mem_coe, hK] at hm
  exact triple_notMem_bicyclicLeSubsemigroup.2 hm

end Papers.arxiv_2203_06564

end
