module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Maślany, "Isometries of
   combinatorial Tsirelson spaces", arXiv:2209.00113, https://arxiv.org/abs/2209.00113, DOI:
   https://doi.org/10.1090/proc/16465. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SequenceSpace.CombinatorialTsirelson.RegularFamily
public import PaperLib.Analysis.SequenceSpace.CombinatorialTsirelson.SchreierFamily
public import PaperLib.Analysis.SequenceSpace.CombinatorialTsirelson.Space
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.RCLike.Basic

/-!
# Combinatorial Tsirelson Space Preliminaries and Norm Estimates

This module specializes the combinatorial Tsirelson Banach space framework
(`CombinatorialTsirelson.Space`) to the real higher-order Schreier spaces
$T[\theta, \mathcal{S}_\alpha]$ (`CTSpace`) and the first-order Schreier space
$T[\theta, \mathcal{S}_1]$ (`CTSpaceOne`), and establishes the preliminary norm estimates
required for classifying their linear isometries in `arXiv:2209.00113v1`.

## Main declarations

* `Papers.arxiv_2209_00113.CTSpace`, `Papers.arxiv_2209_00113.CTSpaceOne`,
  `Papers.arxiv_2209_00113.basisVec`, `Papers.arxiv_2209_00113.restrictOp`,
  `Papers.arxiv_2209_00113.coordCLM`:
  paper abbreviations for $T[\theta, \mathcal{S}_\alpha]$, $T[\theta, \mathcal{S}_1]$, the
  standard unit basis vectors $e_n$, finite coordinate projections $E x$, and coordinate
  functionals $e_n^*$.
* `Papers.arxiv_2209_00113.ceilInv`, `Papers.arxiv_2209_00113.ceilInv_def`,
  `Papers.arxiv_2209_00113.one_le_ceilInv`, `Papers.arxiv_2209_00113.two_le_ceilInv`,
  `Papers.arxiv_2209_00113.inv_le_ceilInv`, `Papers.arxiv_2209_00113.ceilInv_lt_inv_add_one`,
  `Papers.arxiv_2209_00113.one_le_theta_mul_ceilInv`,
  `Papers.arxiv_2209_00113.one_lt_theta_mul_ceilInv_add_one`,
  `Papers.arxiv_2209_00113.theta_mul_lt_one_of_lt_ceilInv`:
  ceiling parameter $\lceil \theta^{-1} \rceil$ and its threshold inequalities for
  $\theta \in (0, 1/2]$.
* `Papers.arxiv_2209_00113.isBlockAdmissible_schreierOne_iff`,
  `Papers.arxiv_2209_00113.norm_eq_max_sup_schreierOne`,
  `Papers.arxiv_2209_00113.norm_ge_theta_sum_restrict_schreierOne`,
  `Papers.arxiv_2209_00113.norm_sum_block_ge_schreierOne`,
  `Papers.arxiv_2209_00113.norm_sum_block_ge_schreierOne_zero`:
  specialization of the implicit norm identity and consecutive-block lower bounds to
  $T[\theta, \mathcal{S}_1]$.
* `Papers.arxiv_2209_00113.theta_norm_restrict_le_of_zero_one`,
  `Papers.arxiv_2209_00113.theta_norm_restrict_eq_card_le`:
  single-block contraction estimate $\theta \|E x\| \le \theta(k - 1)$ for $\{0, 1\}$-valued
  vectors on sets of cardinality at most $k$ ($k \ge 2$).
* `Papers.arxiv_2209_00113.norm_single_add_sum_eq`:
  exact norm computation $\|e_i + \sum_{j \in A} e_j\| = \theta |A|$ when
  $A \in \mathcal{S}_\alpha$, $i < A$, $|A| \ge \lceil \theta^{-1} \rceil$, and
  $A \cup \{i\} \notin \mathcal{S}_\alpha$.

## Source correspondence

- Source paper: Natalia Maślany, *Isometries of combinatorial Tsirelson spaces*,
  `arXiv:2209.00113v1` (Proc. Amer. Math. Soc., DOI: `10.1090/proc/16465`).
- `\label{im}`, `\label{nt}`: `norm_eq_max_sup_schreierOne`,
  `norm_ge_theta_sum_restrict_schreierOne`.
- `\label{w1}`, `\label{w2}`: `norm_sum_block_ge_schreierOne`,
  `norm_sum_block_ge_schreierOne_zero`.
- `\label{obs}`: `theta_norm_restrict_le_of_zero_one`, `theta_norm_restrict_eq_card_le`.
- `\label{ogl}`: `norm_single_add_sum_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_00113

open PaperLib
open CombinatorialTsirelson
open scoped BigOperators ENNReal Ordinal

/-! ### Real combinatorial Tsirelson space carriers and operators -/

section Carriers

/-- The real combinatorial Tsirelson Banach space $T[\theta, \mathcal{S}_\alpha]$ associated
with a fundamental-sequence assignment `sys` and countable ordinal `α`. -/
abbrev CTSpace (θ : ℝ) (sys : Ordinal.{0} → ℕ+ → Ordinal.{0}) (α : Ordinal.{0}) : Type :=
  CombinatorialTsirelson.Space ℝ θ (CombinatorialTsirelson.schreierFamily sys α)

/-- The real combinatorial Tsirelson Banach space $T[\theta, \mathcal{S}_1]$ built from the
first Schreier family `schreierOne`. -/
abbrev CTSpaceOne (θ : ℝ) : Type :=
  CombinatorialTsirelson.Space ℝ θ CombinatorialTsirelson.schreierOne

/-- The `n`-th standard unit basis vector $e_n$ of `CombinatorialTsirelson.Space ℝ θ ℱ`. -/
noncomputable abbrev basisVec (θ : ℝ) (ℱ : Set (Finset ℕ+)) [Fact (θ ≤ 1)] (n : ℕ+) :
    CombinatorialTsirelson.Space ℝ θ ℱ :=
  CombinatorialTsirelson.Space.basisVec ℝ θ ℱ n

/-- The coordinate projection $E x$ onto a finite set `E : Finset ℕ+` as a bounded linear
operator on `CombinatorialTsirelson.Space ℝ θ ℱ`. -/
noncomputable abbrev restrictOp (θ : ℝ) (ℱ : Set (Finset ℕ+)) (E : Finset ℕ+) :
    CombinatorialTsirelson.Space ℝ θ ℱ →L[ℝ] CombinatorialTsirelson.Space ℝ θ ℱ :=
  CombinatorialTsirelson.Space.restrictOp ℝ θ ℱ E

/-- The `n`-th coordinate continuous linear functional $e_n^*$ on
`CombinatorialTsirelson.Space ℝ θ ℱ`. -/
noncomputable abbrev coordCLM (θ : ℝ) (ℱ : Set (Finset ℕ+)) (n : ℕ+) :
    StrongDual ℝ (CombinatorialTsirelson.Space ℝ θ ℱ) :=
  CombinatorialTsirelson.Space.coordCLM ℝ θ ℱ n

end Carriers

/-! ### Ceiling parameter $\lceil \theta^{-1} \rceil$ -/

section CeilInv

/-- The natural-number ceiling $\lceil \theta^{-1} \rceil$. -/
noncomputable def ceilInv (θ : ℝ) : ℕ :=
  ⌈θ⁻¹⌉₊

/-- Definitional expansion of `ceilInv`. -/
theorem ceilInv_def (θ : ℝ) : ceilInv θ = ⌈θ⁻¹⌉₊ := by
  rfl

/-- For every `θ > 0`, `1 ≤ ceilInv θ`. -/
theorem one_le_ceilInv {θ : ℝ} (hθ : 0 < θ) : 1 ≤ ceilInv θ :=
  Nat.ceil_pos.mpr (inv_pos.mpr hθ)

/-- For `0 < θ ≤ 1 / 2`, `2 ≤ ceilInv θ`. -/
theorem two_le_ceilInv {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 2) : 2 ≤ ceilInv θ := by
  have h2 : ((2 : ℕ) : ℝ) ≤ θ⁻¹ := by
    have hdiv : (1 / 2 : ℝ)⁻¹ ≤ θ⁻¹ := inv_anti₀ hθ0 hθ
    norm_num at hdiv ⊢
    exact hdiv
  exact Nat.cast_le.mp (h2.trans (Nat.le_ceil θ⁻¹))

/-- For every real `θ`, `θ⁻¹ ≤ (ceilInv θ : ℝ)`. -/
theorem inv_le_ceilInv (θ : ℝ) : θ⁻¹ ≤ (ceilInv θ : ℝ) :=
  Nat.le_ceil θ⁻¹

/-- For `0 < θ`, `(ceilInv θ : ℝ) < θ⁻¹ + 1`. -/
theorem ceilInv_lt_inv_add_one {θ : ℝ} (hθ : 0 < θ) : (ceilInv θ : ℝ) < θ⁻¹ + 1 :=
  Nat.ceil_lt_add_one (inv_nonneg.mpr hθ.le)

/-- For `0 < θ`, `1 ≤ θ * (ceilInv θ : ℝ)`. -/
theorem one_le_theta_mul_ceilInv {θ : ℝ} (hθ : 0 < θ) : 1 ≤ θ * (ceilInv θ : ℝ) := by
  have h1 : θ * θ⁻¹ ≤ θ * (ceilInv θ : ℝ) :=
    mul_le_mul_of_nonneg_left (inv_le_ceilInv θ) hθ.le
  rwa [mul_inv_cancel₀ hθ.ne'] at h1

/-- For `0 < θ`, `1 < θ * ((ceilInv θ : ℝ) + 1)`. -/
theorem one_lt_theta_mul_ceilInv_add_one {θ : ℝ} (hθ : 0 < θ) :
    1 < θ * ((ceilInv θ : ℝ) + 1) := by
  have h1 : θ * θ⁻¹ < θ * ((ceilInv θ : ℝ) + 1) :=
    mul_lt_mul_of_pos_left (by linarith [inv_le_ceilInv θ]) hθ
  rwa [mul_inv_cancel₀ hθ.ne'] at h1

/-- For `0 < θ` and `k < ceilInv θ`, `θ * (k : ℝ) < 1`. -/
theorem theta_mul_lt_one_of_lt_ceilInv {θ : ℝ} (hθ : 0 < θ) {k : ℕ} (hk : k < ceilInv θ) :
    θ * (k : ℝ) < 1 := by
  have h1 : (k : ℝ) < θ⁻¹ := Nat.lt_ceil.mp hk
  have h2 : θ * (k : ℝ) < θ * θ⁻¹ := mul_lt_mul_of_pos_left h1 hθ
  rwa [mul_inv_cancel₀ hθ.ne'] at h2

end CeilInv

/-! ### Norm identities and block lower bounds on $T[\theta, \mathcal{S}_1]$ -/

section SchreierOneNorm

/-- A tuple `E : Fin d → Finset ℕ+` is `schreierOne`-admissible if and only if `1 ≤ d`, every
block `E i` is nonempty, `d ≤ (E 0).min' _`, and `FinsetLt (E i) (E j)` for all `i < j`. -/
theorem isBlockAdmissible_schreierOne_iff {d : ℕ} {E : Fin d → Finset ℕ+} :
    IsBlockAdmissible schreierOne E ↔
      ∃ (hd : 1 ≤ d) (hne : ∀ i, (E i).Nonempty),
        d ≤ ((E ⟨0, hd⟩).min' (hne ⟨0, hd⟩) : ℕ) ∧
        ∀ {i j : Fin d}, i < j → FinsetLt (E i) (E j) := by
  constructor
  · intro hadm
    obtain ⟨hd, hne, hlt, hne', hmem⟩ := isBlockAdmissible_iff.mp hadm
    refine ⟨hd, hne, ?_, hlt⟩
    have hmin_strict : StrictMono fun i : Fin d ↦ (E i).min' (hne' i) := fun i j hij ↦
      finsetLt_iff.mp (hlt hij) _ (Finset.min'_mem _ _) _ (Finset.min'_mem _ _)
    have hbm_eq : blockMinima E hne' = Finset.univ.image fun i ↦ (E i).min' (hne' i) := by
      ext z
      simp [mem_blockMinima_iff]
    have hcard : (blockMinima E hne').card = d := by
      rw [hbm_eq, Finset.card_image_of_injective _ hmin_strict.injective, Finset.card_univ,
        Fintype.card_fin]
    have h0_mem : (E ⟨0, hd⟩).min' (hne ⟨0, hd⟩) ∈ blockMinima E hne' :=
      mem_blockMinima_iff.mpr ⟨⟨0, hd⟩, rfl⟩
    have hne_bm : (blockMinima E hne').Nonempty := ⟨_, h0_mem⟩
    rcases mem_schreierOne_iff.mp hmem with hemp | hlow
    · exact (hne_bm.ne_empty hemp).elim
    · simpa [hcard] using hlow _ h0_mem
  · rintro ⟨hd, hne, hlow, hlt⟩
    refine IsBlockAdmissible.mk' hd hne hlt ?_
    rw [mem_schreierOne_iff]
    refine Or.inr fun a ha ↦ ?_
    rcases mem_blockMinima_iff.mp ha with ⟨i, rfl⟩
    have hbm_eq : blockMinima E hne = Finset.univ.image fun j ↦ (E j).min' (hne j) := by
      ext z
      simp [mem_blockMinima_iff]
    have hcard : (blockMinima E hne).card ≤ d := by
      rw [hbm_eq]
      exact Finset.card_image_le.trans (by simp)
    refine hcard.trans (hlow.trans ?_)
    have : NeZero d := ⟨by omega⟩
    by_cases hi0 : i = ⟨0, hd⟩
    · rw [hi0]
    · have hlt0 : (⟨0, hd⟩ : Fin d) < i := Fin.pos_iff_ne_zero.mpr hi0
      exact le_of_lt (finsetLt_iff.mp (hlt hlt0) _ (Finset.min'_mem _ _) _ (Finset.min'_mem _ _))

/-- Implicit fixed-point norm identity on `CTSpaceOne θ` (`T[θ, S₁]`):
`‖x‖ = max (⨆ n, ‖x n‖) (⨆ ..., θ * ∑ i, ‖restrictOp θ schreierOne (E i) x‖)` over all
nonempty strictly consecutive finite blocks `d ≤ E 0 < E 1 < ⋯ < E (d - 1)`. -/
theorem norm_eq_max_sup_schreierOne {θ : ℝ} [Fact (0 < θ)] (x : CTSpaceOne θ) :
    ‖x‖ = max (⨆ n, ‖x n‖)
      (⨆ (d : ℕ) (E : Fin d → Finset ℕ+) (hd : 1 ≤ d) (hne : ∀ i, (E i).Nonempty)
        (_ : d ≤ ((E ⟨0, hd⟩).min' (hne ⟨0, hd⟩) : ℕ))
        (_ : ∀ {i j : Fin d}, i < j → FinsetLt (E i) (E j)),
        θ * ∑ i : Fin d, ‖restrictOp θ schreierOne (E i) x‖) := by
  rw [Space.norm_eq_max_sup ℝ θ schreierOne x]
  congr 1
  refine iSup_congr fun d ↦ iSup_congr fun E ↦ ?_
  by_cases hadm : IsBlockAdmissible schreierOne E
  · obtain ⟨hd, hne, hlow, hlt⟩ := isBlockAdmissible_schreierOne_iff.mp hadm
    rw [ciSup_pos hadm, ciSup_pos hd, ciSup_pos hne, ciSup_pos hlow]
    let P : Prop := ∀ {i j : Fin d}, i < j → FinsetLt (E i) (E j)
    let c : ℝ := θ * ∑ i : Fin d, ‖restrictOp θ schreierOne (E i) x‖
    exact (ciSup_pos (p := P) (f := fun _ ↦ c) hlt).symm
  · rw [ciSup_neg hadm]
    by_cases hd : 1 ≤ d
    · rw [ciSup_pos hd]
      by_cases hne : ∀ i, (E i).Nonempty
      · rw [ciSup_pos hne]
        by_cases hlow : d ≤ ((E ⟨0, hd⟩).min' (hne ⟨0, hd⟩) : ℕ)
        · rw [ciSup_pos hlow]
          have hnot_lt : ¬ ∀ {i j : Fin d}, i < j → FinsetLt (E i) (E j) := fun hlt ↦
            hadm (isBlockAdmissible_schreierOne_iff.mpr ⟨hd, hne, hlow, hlt⟩)
          rw [ciSup_neg hnot_lt]
        · rw [ciSup_neg hlow, Real.sSup_empty]
      · rw [ciSup_neg hne, Real.sSup_empty]
    · rw [ciSup_neg hd, Real.sSup_empty]

/-- Block restriction lower bound on `CTSpaceOne θ`: whenever `1 ≤ d`, `E 0 < ⋯ < E (d - 1)` are
nonempty finite subsets of `ℕ+` with `d ≤ (E 0).min' _`, we have
`θ * ∑ i, ‖restrictOp θ schreierOne (E i) x‖ ≤ ‖x‖`. -/
theorem norm_ge_theta_sum_restrict_schreierOne {θ : ℝ} [Fact (0 < θ)] {d : ℕ} (hd : 1 ≤ d)
    {E : Fin d → Finset ℕ+} (hEne : ∀ i, (E i).Nonempty)
    (hlow : d ≤ ((E ⟨0, hd⟩).min' (hEne ⟨0, hd⟩) : ℕ))
    (hElt : ∀ {i j : Fin d}, i < j → FinsetLt (E i) (E j)) (x : CTSpaceOne θ) :
    θ * ∑ i : Fin d, ‖restrictOp θ schreierOne (E i) x‖ ≤ ‖x‖ :=
  Space.norm_ge_theta_sum_restrict ℝ θ schreierOne
    (isBlockAdmissible_schreierOne_iff.mpr ⟨hd, hEne, hlow, hElt⟩) x

/-- Block sequence lower bound on `CTSpaceOne θ`: if `x : Fin d → CTSpaceOne θ` (`1 ≤ d`) has
supports inside strictly consecutive nonempty sets `E 0 < ⋯ < E (d - 1)` with
`d ≤ (E 0).min' _` and `w` is supported strictly before `E 0`, then
`θ * ∑ i, ‖x i‖ ≤ ‖w + ∑ i, x i‖`. -/
theorem norm_sum_block_ge_schreierOne {θ : ℝ} [Fact (0 < θ)] {d : ℕ} (hd : 1 ≤ d)
    {E : Fin d → Finset ℕ+} (hEne : ∀ i, (E i).Nonempty)
    (hlow : d ≤ ((E ⟨0, hd⟩).min' (hEne ⟨0, hd⟩) : ℕ))
    (hElt : ∀ {i j : Fin d}, i < j → FinsetLt (E i) (E j))
    {w : CTSpaceOne θ} {Ew : Finset ℕ+}
    (hw_supp : ∀ n, w n ≠ 0 → n ∈ Ew) (hw_lt : FinsetLt Ew (E ⟨0, hd⟩))
    {x : Fin d → CTSpaceOne θ} (hx_supp : ∀ i n, x i n ≠ 0 → n ∈ E i) :
    θ * ∑ i : Fin d, ‖x i‖ ≤ ‖w + ∑ i : Fin d, x i‖ := by
  have hadm := isBlockAdmissible_schreierOne_iff.mpr ⟨hd, hEne, hlow, hElt⟩
  obtain ⟨_, _, _, _, hmem⟩ := isBlockAdmissible_iff.mp hadm
  exact Space.norm_sum_block_ge ℝ θ schreierOne hd hEne hElt hmem hw_supp hw_lt hx_supp

/-- Block sequence lower bound on `CTSpaceOne θ` without an initial tail vector (`w = 0`). -/
theorem norm_sum_block_ge_schreierOne_zero {θ : ℝ} [Fact (0 < θ)] {d : ℕ} (hd : 1 ≤ d)
    {E : Fin d → Finset ℕ+} (hEne : ∀ i, (E i).Nonempty)
    (hlow : d ≤ ((E ⟨0, hd⟩).min' (hEne ⟨0, hd⟩) : ℕ))
    (hElt : ∀ {i j : Fin d}, i < j → FinsetLt (E i) (E j))
    {x : Fin d → CTSpaceOne θ} (hx_supp : ∀ i n, x i n ≠ 0 → n ∈ E i) :
    θ * ∑ i : Fin d, ‖x i‖ ≤ ‖∑ i : Fin d, x i‖ := by
  simpa using norm_sum_block_ge_schreierOne hd hEne hlow hElt
    (Ew := ∅) (fun n hn ↦ absurd (Space.zero_apply n) hn) (finsetLt_empty_left _) hx_supp

end SchreierOneNorm

/-! ### Single-block estimate for $\{0, 1\}$-valued vectors and exact sparse norms -/

section SparseNormEstimates

private lemma norm_restrictOp_le_card_of_zero_one {θ : ℝ} (hθ1 : θ ≤ 1)
    {ℱ : Set (Finset ℕ+)} {x : Space ℝ θ ℱ} (hx01 : ∀ n, x n = 0 ∨ x n = 1)
    (F : Finset ℕ+) : ‖restrictOp θ ℱ F x‖ ≤ (F.card : ℝ) := by
  have hle : tsirelsonENorm θ ℱ (restrict F (⇑x)) ≤ (F.card : ℝ≥0∞) := by
    refine (tsirelsonENorm_le_tsum hθ1 (restrict F (⇑x))).trans ?_
    rw [tsum_eq_sum (s := F) (fun n hn ↦ by simp [restrict_apply, hn])]
    calc
      ∑ n ∈ F, ‖restrict F (⇑x) n‖ₑ
        ≤ ∑ _ ∈ F, (1 : ℝ≥0∞) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          simp only [restrict_apply, hn, ↓reduceIte]
          rcases hx01 n with h0 | h1
          · simp [h0]
          · simp [h1]
      _ = (F.card : ℝ≥0∞) := by simp
  have hto := ENNReal.toReal_mono (ENNReal.natCast_ne_top F.card) hle
  have hfun : restrict F (⇑x) = ⇑(restrictOp θ ℱ F x) :=
    funext fun n ↦ (Space.restrictOp_apply ℝ θ ℱ F x n).symm
  rw [hfun] at hto
  simpa [Space.norm_def] using hto

/-- Single-block contraction bound for $\{0, 1\}$-valued vectors in $T[\theta, \mathcal{S}_\alpha]$
($\theta \in (0, 1/2]$, $1 \le \alpha < \omega_1$): for any finite set `E` with `E.card ≤ k` and
`2 ≤ k`, $\theta \|E x\| \le \theta(k - 1)$. -/
theorem theta_norm_restrict_le_of_zero_one {θ : ℝ} [Fact (0 < θ)] (hθhalf : θ ≤ 1 / 2)
    {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}}
    (hsys : CombinatorialTsirelson.IsNestedFundamentalSeqSystem sys)
    {α : Ordinal.{0}} (hα1 : 1 ≤ α) (hα : α < ω₁)
    {x : CTSpace θ sys α} (hx01 : ∀ n, x n = 0 ∨ x n = 1)
    {k : ℕ} (hk : 2 ≤ k) {E : Finset ℕ+} (hEcard : E.card ≤ k) :
    θ * ‖restrictOp θ (CombinatorialTsirelson.schreierFamily sys α) E x‖ ≤
      θ * ((k : ℝ) - 1) := by
  have hθ0 : 0 < θ := Fact.out
  have hθ1 : θ ≤ 1 := le_trans hθhalf (by norm_num)
  have hfact1 : Fact (θ ≤ 1) := ⟨hθ1⟩
  set ℱ := CombinatorialTsirelson.schreierFamily sys α
  have hS1 : schreierOne ⊆ ℱ :=
    schreierOne_subset_schreierFamily hsys.isFundamentalSeqSystem hα1 hα
  set y := restrictOp θ ℱ E x
  have hy_proj : y = (Space.unconditionalBasis ℝ θ ℱ hS1).proj E x := by
    ext n
    rw [Space.unconditionalBasis_proj_apply, Space.restrictOp_apply]
  have hy01 : ∀ n, y n = 0 ∨ y n = 1 := by
    intro n
    rw [hy_proj, Space.unconditionalBasis_proj_apply, restrict_apply]
    split_ifs
    · exact hx01 n
    · exact Or.inl rfl
  have hy_norm : ‖y‖ ≤ max 1 (θ * (k : ℝ)) := by
    rw [Space.norm_eq_max_sup ℝ θ ℱ y]
    refine max_le (le_max_of_le_left (ciSup_le fun n ↦ ?_))
      (le_max_of_le_right (ciSup_le fun d ↦ ?_))
    · rcases hy01 n with h0 | h1
      · simp [h0]
      · simp [h1]
    · by_cases hadm_ex : ∃ F : Fin d → Finset ℕ+, IsBlockAdmissible ℱ F
      · obtain ⟨F₀, _⟩ := hadm_ex
        have : Nonempty (Fin d → Finset ℕ+) := ⟨F₀⟩
        refine ciSup_le fun F ↦ ?_
        by_cases hF : IsBlockAdmissible ℱ F
        · simp only [ciSup_pos hF]
          have hsum_le : ∑ i : Fin d, ‖restrictOp θ ℱ (F i) y‖ ≤ (k : ℝ) := by
            have hterm : ∀ i : Fin d,
                ‖restrictOp θ ℱ (F i) y‖ ≤ ((F i ∩ E).card : ℝ) := by
              intro i
              have heq : restrictOp θ ℱ (F i) y = restrictOp θ ℱ (F i ∩ E) x := by
                ext n
                simp only [y, Space.restrictOp_apply, restrict_apply, Finset.mem_inter]
                by_cases hnF : n ∈ F i <;> by_cases hnE : n ∈ E <;> simp [hnF, hnE]
              rw [heq]
              exact norm_restrictOp_le_card_of_zero_one hθ1 hx01 (F i ∩ E)
            calc
              ∑ i : Fin d, ‖restrictOp θ ℱ (F i) y‖
                ≤ ∑ i : Fin d, ((F i ∩ E).card : ℝ) := Finset.sum_le_sum fun i _ ↦ hterm i
              _ = ((∑ i : Fin d, (F i ∩ E).card : ℕ) : ℝ) := by simp
              _ = (((Finset.univ.biUnion fun i : Fin d ↦ F i ∩ E).card : ℕ) : ℝ) := by
                  congr 1
                  symm
                  refine Finset.card_biUnion fun i _ j _ hij ↦ ?_
                  exact (hF.disjoint hij).mono Finset.inter_subset_left Finset.inter_subset_left
              _ ≤ (E.card : ℝ) := by
                  exact_mod_cast Finset.card_le_card
                    (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right)
              _ ≤ (k : ℝ) := by exact_mod_cast hEcard
          exact mul_le_mul_of_nonneg_left hsum_le hθ0.le
        · simp only [ciSup_neg hF, Real.sSup_empty]
          positivity
      · push Not at hadm_ex
        have hF0 : ∀ F : Fin d → Finset ℕ+,
            (⨆ (_ : IsBlockAdmissible ℱ F), θ * ∑ i : Fin d, ‖restrictOp θ ℱ (F i) y‖) = 0 :=
          fun F ↦ by simp [hadm_ex F]
        simp_rw [hF0]
        simp only [ciSup_const]
        positivity
  have hmax_le : max 1 (θ * (k : ℝ)) ≤ (k : ℝ) - 1 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    refine max_le (by linarith) ?_
    have hmul : θ * (k : ℝ) ≤ (1 / 2) * (k : ℝ) :=
      mul_le_mul_of_nonneg_right hθhalf (by positivity)
    linarith
  exact mul_le_mul_of_nonneg_left (hy_norm.trans hmax_le) hθ0.le

/-- Exact-cardinality specialization of `theta_norm_restrict_le_of_zero_one` for `k`-element
projections (`E.card = k`, `2 ≤ k`). -/
theorem theta_norm_restrict_eq_card_le {θ : ℝ} [Fact (0 < θ)] (hθhalf : θ ≤ 1 / 2)
    {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}}
    (hsys : CombinatorialTsirelson.IsNestedFundamentalSeqSystem sys)
    {α : Ordinal.{0}} (hα1 : 1 ≤ α) (hα : α < ω₁)
    {x : CTSpace θ sys α} (hx01 : ∀ n, x n = 0 ∨ x n = 1)
    {k : ℕ} (hk : 2 ≤ k) {E : Finset ℕ+} (hEcard : E.card = k) :
    θ * ‖restrictOp θ (CombinatorialTsirelson.schreierFamily sys α) E x‖ ≤
      θ * ((k : ℝ) - 1) :=
  theta_norm_restrict_le_of_zero_one hθhalf hsys hα1 hα hx01 hk hEcard.le

/-- Exact norm formula $\|e_i + \sum_{j \in A} e_j\| = \theta |A|$ in
$T[\theta, \mathcal{S}_\alpha]$ ($\theta \in (0, 1/2]$, $1 \le \alpha < \omega_1$) whenever
$A \in \mathcal{S}_\alpha$, $i < A$, $|A| \ge \lceil \theta^{-1} \rceil$, and
$A \cup \{i\} \notin \mathcal{S}_\alpha$. -/
theorem norm_single_add_sum_eq {θ : ℝ} [Fact (0 < θ)] (hθhalf : θ ≤ 1 / 2)
    {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}}
    (hsys : CombinatorialTsirelson.IsNestedFundamentalSeqSystem sys)
    {α : Ordinal.{0}} (hα1 : 1 ≤ α) (hα : α < ω₁)
    {i : ℕ+} {A : Finset ℕ+}
    (hA : A ∈ CombinatorialTsirelson.schreierFamily sys α)
    (hiA : ∀ j ∈ A, i < j) (hAcard : ceilInv θ ≤ A.card)
    (hiA_not : insert i A ∉ CombinatorialTsirelson.schreierFamily sys α) :
    let _ : Fact (θ ≤ 1) := ⟨le_trans hθhalf (by norm_num)⟩
    ‖basisVec θ (CombinatorialTsirelson.schreierFamily sys α) i +
      ∑ j ∈ A, basisVec θ (CombinatorialTsirelson.schreierFamily sys α) j‖ =
      θ * (A.card : ℝ) := by
  classical
  have hθ0 : 0 < θ := Fact.out
  have hθ1 : θ ≤ 1 := le_trans hθhalf (by norm_num)
  have hfact1 : Fact (θ ≤ 1) := ⟨hθ1⟩
  set ℱ := CombinatorialTsirelson.schreierFamily sys α
  set x : CTSpace θ sys α := basisVec θ ℱ i + ∑ j ∈ A, basisVec θ ℱ j
  have hreg : IsRegular ℱ := isRegular_schreierFamily hsys.isFundamentalSeqSystem hα
  have hi_notMem : i ∉ A := fun hi ↦ lt_irrefl i (hiA i hi)
  have hx_apply : ∀ n : ℕ+, x n = if n ∈ insert i A then 1 else 0 := by
    intro n
    simp only [x, Space.add_apply, Space.finset_sum_apply, Space.basisVec_apply, Pi.single_apply,
      Finset.mem_insert]
    by_cases hni : n = i
    · subst hni
      simp [hi_notMem]
    · by_cases hnA : n ∈ A
      · simp [hni, hnA]
      · simp [hni, hnA]
  have hx01 : ∀ n : ℕ+, x n = 0 ∨ x n = 1 := by
    intro n
    rw [hx_apply n]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have h1_le_card : 1 ≤ A.card := le_trans (one_le_ceilInv hθ0) hAcard
  have h1_le_norm_target : 1 ≤ θ * (A.card : ℝ) := by
    have hle : (ceilInv θ : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hAcard
    exact le_trans (one_le_theta_mul_ceilInv hθ0) (mul_le_mul_of_nonneg_left hle hθ0.le)
  have hlower : θ * (A.card : ℝ) ≤ ‖x‖ := by
    set m := A.card
    let e : Fin m ↪o ℕ+ := A.orderEmbOfFin rfl
    let S : Fin m → Finset ℕ+ := fun r ↦ {e r}
    have hS_adm : IsBlockAdmissible ℱ S := by
      refine IsBlockAdmissible.mk' h1_le_card (fun _ ↦ Finset.singleton_nonempty _)
        (fun {r s} hrs ↦ ?_) ?_
      · rw [finsetLt_iff]
        intro a ha b hb
        rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
        exact e.strictMono hrs
      · have hbm : blockMinima S (fun _ ↦ Finset.singleton_nonempty _) = A := by
          ext z
          simp only [mem_blockMinima_iff, S, Finset.min'_singleton]
          constructor
          · rintro ⟨r, rfl⟩
            exact Finset.orderEmbOfFin_mem A rfl r
          · intro hz
            have hz' : z ∈ Set.range e := by
              rw [Finset.range_orderEmbOfFin]
              exact hz
            rcases hz' with ⟨r, rfl⟩
            exact ⟨r, rfl⟩
        rw [hbm]
        exact hA
    have hsum_eq : ∑ r : Fin m, ‖restrictOp θ ℱ (S r) x‖ = (A.card : ℝ) := by
      have hterm : ∀ r : Fin m, ‖restrictOp θ ℱ (S r) x‖ = 1 := by
        intro r
        have heq : restrictOp θ ℱ (S r) x = basisVec θ ℱ (e r) := by
          ext n
          simp only [Space.restrictOp_apply, restrict_apply, S, Finset.mem_singleton, hx_apply,
            Space.basisVec_apply, Pi.single_apply]
          by_cases hnr : n = e r
          · subst hnr
            have hmem_ins : e r ∈ insert i A :=
              Finset.mem_insert_of_mem (Finset.orderEmbOfFin_mem A rfl r)
            simp [hmem_ins]
          · simp [hnr]
        rw [heq, Space.norm_basisVec]
      simp [hterm, m]
    simpa [hsum_eq] using Space.norm_ge_theta_sum_restrict ℝ θ ℱ hS_adm x
  have hupper : ‖x‖ ≤ θ * (A.card : ℝ) := by
    rw [Space.norm_eq_max_sup ℝ θ ℱ x]
    refine max_le (le_trans (ciSup_le fun n ↦ ?_) h1_le_norm_target) (ciSup_le fun d ↦ ?_)
    · rcases hx01 n with h0 | h1
      · simp [h0]
      · simp [h1]
    · by_cases hadm_ex : ∃ E : Fin d → Finset ℕ+, IsBlockAdmissible ℱ E
      · obtain ⟨E₀, _⟩ := hadm_ex
        have : Nonempty (Fin d → Finset ℕ+) := ⟨E₀⟩
        refine ciSup_le fun E ↦ ?_
        by_cases hE : IsBlockAdmissible ℱ E
        · simp only [ciSup_pos hE]
          obtain ⟨_, hEne, hElt, _, hEmem⟩ := isBlockAdmissible_iff.mp hE
          let B : Fin d → Finset ℕ+ := fun r ↦ E r ∩ insert i A
          let I : Finset (Fin d) := Finset.univ.filter fun r ↦ (B r).Nonempty
          have hrestrict_B : ∀ r : Fin d, restrictOp θ ℱ (E r) x = restrictOp θ ℱ (B r) x := by
            intro r
            ext n
            simp only [Space.restrictOp_apply, restrict_apply, B, Finset.mem_inter, hx_apply]
            by_cases hnE : n ∈ E r <;> by_cases hnS : n ∈ insert i A <;> simp [hnE, hnS]
          have hsum_I : ∑ r : Fin d, ‖restrictOp θ ℱ (E r) x‖ =
              ∑ r ∈ I, ‖restrictOp θ ℱ (B r) x‖ := by
            simp_rw [hrestrict_B]
            symm
            refine Finset.sum_subset (Finset.subset_univ I) fun r _ hrI ↦ ?_
            have hemp : B r = ∅ :=
              Finset.not_nonempty_iff_eq_empty.mp fun hne ↦
                hrI (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩)
            have hzero : restrictOp θ ℱ (B r) x = 0 := by
              ext n
              simp [hemp]
            simp [hzero]
          have hterm_le : ∀ r ∈ I,
              θ * ‖restrictOp θ ℱ (B r) x‖ ≤ θ * ((B r).card : ℝ) := by
            intro r hr
            have hBr_ne : (B r).Nonempty := (Finset.mem_filter.mp hr).2
            rcases lt_or_eq_of_le (Nat.succ_le_of_lt (Finset.card_pos.mpr hBr_ne)) with hge2 | h1
            · have hle_sub : θ * ‖restrictOp θ ℱ (B r) x‖ ≤ θ * (((B r).card : ℝ) - 1) :=
                theta_norm_restrict_le_of_zero_one hθhalf hsys hα1 hα hx01 hge2 le_rfl
              exact hle_sub.trans (mul_le_mul_of_nonneg_left (by linarith) hθ0.le)
            · have hcard_le := norm_restrictOp_le_card_of_zero_one hθ1 hx01 (B r)
              rw [← h1] at hcard_le ⊢
              exact mul_le_mul_of_nonneg_left (by simpa using hcard_le) hθ0.le
          have hB_disj : ∀ r ∈ I, ∀ s ∈ I, r ≠ s → Disjoint (B r) (B s) := fun _ _ _ _ hrs ↦
            (hE.disjoint hrs).mono Finset.inter_subset_left Finset.inter_subset_left
          have hU_sub : I.biUnion B ⊆ insert i A :=
            Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right
          have hU_card : (I.biUnion B).card = ∑ r ∈ I, (B r).card :=
            Finset.card_biUnion hB_disj
          by_cases hbig : ∃ rstar ∈ I, 2 ≤ (B rstar).card
          · obtain ⟨rstar, hrstar, hcard2⟩ := hbig
            have hstar_le : θ * ‖restrictOp θ ℱ (B rstar) x‖ ≤
                θ * (((B rstar).card : ℝ) - 1) :=
              theta_norm_restrict_le_of_zero_one hθhalf hsys hα1 hα hx01 hcard2 le_rfl
            have hrest_le : ∑ r ∈ I.erase rstar, θ * ‖restrictOp θ ℱ (B r) x‖ ≤
                ∑ r ∈ I.erase rstar, θ * ((B r).card : ℝ) :=
              Finset.sum_le_sum fun r hr ↦ hterm_le r (Finset.mem_of_mem_erase hr)
            have hsum_split :
                θ * ∑ r ∈ I, ‖restrictOp θ ℱ (B r) x‖ ≤
                  θ * (((I.biUnion B).card : ℝ) - 1) := by
              rw [Finset.mul_sum,
                ← Finset.add_sum_erase I (fun r ↦ θ * ‖restrictOp θ ℱ (B r) x‖) hrstar]
              have hcard_split :
                  (((B rstar).card : ℝ) - 1) + ∑ r ∈ I.erase rstar, ((B r).card : ℝ) =
                    ((I.biUnion B).card : ℝ) - 1 := by
                have hnat : (B rstar).card + ∑ r ∈ I.erase rstar, (B r).card =
                    (I.biUnion B).card := by
                  rw [hU_card, Finset.add_sum_erase I (fun r ↦ (B r).card) hrstar]
                have hreal : ((B rstar).card : ℝ) + ∑ r ∈ I.erase rstar, ((B r).card : ℝ) =
                    ((I.biUnion B).card : ℝ) := by
                  exact_mod_cast hnat
                linarith
              calc
                θ * ‖restrictOp θ ℱ (B rstar) x‖ +
                    ∑ r ∈ I.erase rstar, θ * ‖restrictOp θ ℱ (B r) x‖
                  ≤ θ * (((B rstar).card : ℝ) - 1) +
                      ∑ r ∈ I.erase rstar, θ * ((B r).card : ℝ) := add_le_add hstar_le hrest_le
                _ = θ * ((((B rstar).card : ℝ) - 1) +
                      ∑ r ∈ I.erase rstar, ((B r).card : ℝ)) := by
                    rw [← Finset.mul_sum, ← mul_add]
                _ = θ * (((I.biUnion B).card : ℝ) - 1) := by rw [hcard_split]
            have hU_le_ins : ((I.biUnion B).card : ℝ) ≤ (A.card : ℝ) + 1 := by
              have hle_nat : (I.biUnion B).card ≤ A.card + 1 := by
                simpa [Finset.card_insert_of_notMem hi_notMem] using Finset.card_le_card hU_sub
              exact_mod_cast hle_nat
            rw [hsum_I]
            exact hsum_split.trans (mul_le_mul_of_nonneg_left (by linarith) hθ0.le)
          · push Not at hbig
            rcases I.eq_empty_or_nonempty with hI_emp | _
            · rw [hsum_I, hI_emp]
              simp only [Finset.sum_empty, mul_zero]
              positivity
            · have hcard1 : ∀ r ∈ I, (B r).card = 1 := fun r hr ↦
                le_antisymm (Nat.lt_succ_iff.mp (hbig r hr))
                  (Finset.card_pos.mpr (Finset.mem_filter.mp hr).2)
              let kI := I.card
              let eI : Fin kI ↪o Fin d := I.orderEmbOfFin rfl
              have heI_mem : ∀ t : Fin kI, eI t ∈ I := fun t ↦
                Finset.orderEmbOfFin_mem I rfl t
              let f : Fin kI → ℕ+ := fun t ↦ (E (eI t)).min' (hEne (eI t))
              let g : Fin kI → ℕ+ := fun t ↦
                (B (eI t)).min' (Finset.mem_filter.mp (heI_mem t)).2
              have hf_mono : StrictMono f := fun s t hst ↦
                finsetLt_iff.mp (hElt (eI.strictMono hst)) _
                  (Finset.min'_mem _ _) _ (Finset.min'_mem _ _)
              have hg_mono : StrictMono g := fun s t hst ↦
                finsetLt_iff.mp
                  ((hElt (eI.strictMono hst)).mono Finset.inter_subset_left
                    Finset.inter_subset_left) _
                  (Finset.min'_mem _ _) _ (Finset.min'_mem _ _)
              have hfg_le : ∀ t : Fin kI, f t ≤ g t := fun t ↦
                Finset.min'_le _ _ (Finset.inter_subset_left (Finset.min'_mem _ _))
              have hf_mem : Finset.univ.image f ∈ ℱ :=
                isHereditary_iff.mp hreg.hereditary hEmem fun z hz ↦ by
                  rcases Finset.mem_image.mp hz with ⟨t, _, rfl⟩
                  exact mem_blockMinima_iff.mpr ⟨eI t, rfl⟩
              have hg_mem : Finset.univ.image g ∈ ℱ :=
                hreg.spreading.image_of_strictMono hf_mono hg_mono hfg_le hf_mem
              have hU_eq_g : I.biUnion B = Finset.univ.image g := by
                ext z
                simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨r, hrI, hzr⟩
                  have hcard_r : (B r).card = 1 := hcard1 r hrI
                  have hz_min : z = (B r).min' (Finset.mem_filter.mp hrI).2 :=
                    Finset.card_eq_one.mp hcard_r |>.elim fun a ha ↦ by
                      have hza : z = a := Finset.mem_singleton.mp (ha ▸ hzr)
                      have hma : (B r).min' (Finset.mem_filter.mp hrI).2 = a :=
                        Finset.mem_singleton.mp (ha ▸ Finset.min'_mem _ _)
                      exact hza.trans hma.symm
                  have hr_range : r ∈ Set.range eI := by
                    rw [Finset.range_orderEmbOfFin]
                    exact hrI
                  rcases hr_range with ⟨t, rfl⟩
                  exact ⟨t, hz_min.symm⟩
                · rintro ⟨t, rfl⟩
                  exact ⟨eI t, heI_mem t, Finset.min'_mem _ _⟩
              have hU_mem : I.biUnion B ∈ ℱ := hU_eq_g ▸ hg_mem
              have hU_ne : I.biUnion B ≠ insert i A := fun heq ↦ hiA_not (heq ▸ hU_mem)
              have hU_lt : (I.biUnion B).card < (insert i A).card :=
                Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hU_sub, hU_ne⟩)
              have hU_le_A : (I.biUnion B).card ≤ A.card := by
                rw [Finset.card_insert_of_notMem hi_notMem] at hU_lt
                omega
              rw [hsum_I, Finset.mul_sum]
              calc
                ∑ r ∈ I, θ * ‖restrictOp θ ℱ (B r) x‖
                  ≤ ∑ r ∈ I, θ * ((B r).card : ℝ) := Finset.sum_le_sum hterm_le
                _ = θ * ((I.biUnion B).card : ℝ) := by
                    rw [← Finset.mul_sum]
                    congr 1
                    exact_mod_cast hU_card.symm
                _ ≤ θ * (A.card : ℝ) :=
                    mul_le_mul_of_nonneg_left (by exact_mod_cast hU_le_A) hθ0.le
        · simp only [ciSup_neg hE, Real.sSup_empty]
          positivity
      · push Not at hadm_ex
        have hE0 : ∀ E : Fin d → Finset ℕ+,
            (⨆ (_ : IsBlockAdmissible ℱ E), θ * ∑ i : Fin d, ‖restrictOp θ ℱ (E i) x‖) = 0 :=
          fun E ↦ by simp [hadm_ex E]
        simp_rw [hE0]
        simp only [ciSup_const]
        positivity
  exact le_antisymm hupper hlower

end SparseNormEstimates

end Papers.arxiv_2209_00113

end
