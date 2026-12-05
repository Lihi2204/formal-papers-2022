module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caroline Hillairet, Anthony Reveillac, "On
   the chaotic expansion for counting processes", arXiv:2209.01972,
   https://arxiv.org/abs/2209.01972, DOI: https://doi.org/10.1214/24-ejp1193. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2209_01972.PseudoChaoticCharac
public import Papers.arxiv_2209_01972.HawkesCoupling
public import Papers.arxiv_2209_01972.HawkesTriangular

/-!
# Explicit Linear Hawkes Pseudo-Chaotic Expansion Coefficients

Formalizes the closed-form pseudo-chaotic expansion coefficients `hawkesPseudoChaosCoeff` for
linear Hawkes processes from Theorem 4.5 (`\label{th:explicitHawkes}`) in Section 4.2 of
Hillairet and Réveillac, *On the chaotic expansion for counting processes* (`arXiv:2209.01972v1`)
under standard Lean axioms:

- Closed-form kernels `hawkesPseudoChaosCoeff`, first-order formula `hawkesPseudoChaosCoeff_one`,
  subset-cardinality decomposition `hawkesPseudoChaosCoeff_eq_subset_card`, and lower-triangular
  evaluation via `hawkesTriangular` (`hawkesPseudoChaosCoeff_eq_triangular`).
- Symmetry (`isSymmetricFun_hawkesPseudoChaosCoeff`), measurability
  (`measurable_hawkesPseudoChaosCoeff`), pointwise bound `abs_hawkesPseudoChaosCoeff_le`, support
  and cancellation bounds on `hawkesOmegaM` and for bounded excitation kernels `Φ`, and
  `MemLp (hawkesPseudoChaosCoeff μ Φ T k) 2 (spaceMeasure k)` (`memLp_hawkesPseudoChaosCoeff_two`).

## Main declarations

- `Papers.«arxiv-2209.01972».hawkesPseudoChaosCoeff`,
  `Papers.«arxiv-2209.01972».hawkesPseudoChaosCoeff_one`,
  `Papers.«arxiv-2209.01972».hawkesLambda_addFinset_init_eq_triangular`,
  `Papers.«arxiv-2209.01972».hawkesPseudoChaosCoeff_eq_subset_card`,
  `Papers.«arxiv-2209.01972».hawkesPseudoChaosCoeff_eq_triangular`,
  `Papers.«arxiv-2209.01972».isSymmetricFun_hawkesPseudoChaosCoeff`,
  `Papers.«arxiv-2209.01972».measurable_hawkesPseudoChaosCoeff`,
  `Papers.«arxiv-2209.01972».abs_hawkesPseudoChaosCoeff_le`,
  `Papers.«arxiv-2209.01972».hawkesLambdaENN_mono_pts`,
  `Papers.«arxiv-2209.01972».hawkesLambda_mono_pts`,
  `Papers.«arxiv-2209.01972».hawkesLambdaENN_insertPt_of_lt`,
  `Papers.«arxiv-2209.01972».hawkesLambda_insertPt_of_lt`,
  `Papers.«arxiv-2209.01972».hawkesPseudoChaosCoeff_eq_zero_of_exists_gt_bound`,
  `Papers.«arxiv-2209.01972».hawkesPseudoChaosCoeff_eq_zero_of_gt_linear_bound`,
  `Papers.«arxiv-2209.01972».memLp_hawkesPseudoChaosCoeff_two`.

## Source correspondence

- `main.tex`:
  - `\label{th:explicitHawkes}`, `\label{eq:pseudochaosHawkes}` (`main.tex:821-910`):
    `hawkesPseudoChaosCoeff`, `hawkesPseudoChaosCoeff_one`,
    `hawkesPseudoChaosCoeff_eq_subset_card`, `hawkesPseudoChaosCoeff_eq_triangular`,
    `memLp_hawkesPseudoChaosCoeff_two`.

## Formalization notes

- As noted in `README.md#formalization-notes`, the printed coefficient formula in
  `\label{th:explicitHawkes}` (`main.tex:836, 841`) omits the time-horizon cutoff `t_i ≤ T`,
  making `c_1` non-square-integrable on $\mathbb{X}$. `hawkesPseudoChaosCoeff` includes the
  indicator restriction $(0, T]^k$ so every coefficient lies in $L^2(\mathbb{X}^k)$.
-/

public section
noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2209_01972


/-! ### 1. Explicit Linear Hawkes Pseudo-Chaotic Coefficients -/

/-- Explicit pseudo-chaotic expansion coefficient $c_k(x_1, \dots, x_k)$ for a linear Hawkes
process on $[0, T]$, vanishing unless all event times lie in $(0, T]$ and are pairwise distinct. -/
def hawkesPseudoChaosCoeff (μ : ℝ) (Φ : ℝ → ℝ) (T : ℝ≥0) :
    ∀ k : ℕ, (Fin k → SpaceX) → ℝ
  | 0, _ => 0
  | m + 1, x =>
      if (∀ i : Fin (m + 1), (0 : ℝ≥0) < (x i).1 ∧ (x i).1 ≤ T) ∧
          Function.Injective (fun i : Fin (m + 1) ↦ (x i).1) then
        let y := orderByTime x
        ∑ J : Finset (Fin m), (-1 : ℝ) ^ (m - J.card) *
          if ((y (Fin.last m)).2 : ℝ) ≤
              hawkesLambda μ Φ (y (Fin.last m)).1 (addFinset (Fin.init y) J PointConfig.empty)
            then (1 : ℝ) else 0
      else 0

/-- Definitional unfolding of `hawkesPseudoChaosCoeff`. -/
lemma hawkesPseudoChaosCoeff_def (μ : ℝ) (Φ : ℝ → ℝ) (T : ℝ≥0) :
    hawkesPseudoChaosCoeff μ Φ T = fun k ↦ match k with
      | 0 => fun _ ↦ 0
      | m + 1 => fun x ↦
          if (∀ i : Fin (m + 1), (0 : ℝ≥0) < (x i).1 ∧ (x i).1 ≤ T) ∧
              Function.Injective (fun i : Fin (m + 1) ↦ (x i).1) then
            let y := orderByTime x
            ∑ J : Finset (Fin m), (-1 : ℝ) ^ (m - J.card) *
              if ((y (Fin.last m)).2 : ℝ) ≤
                  hawkesLambda μ Φ (y (Fin.last m)).1
                    (addFinset (Fin.init y) J PointConfig.empty)
                then (1 : ℝ) else 0
          else 0 := by
  funext k x; cases k <;> rfl

@[simp, grind =] theorem hawkesPseudoChaosCoeff_zero (μ : ℝ) (Φ : ℝ → ℝ) (T : ℝ≥0)
    (x : Fin 0 → SpaceX) : hawkesPseudoChaosCoeff μ Φ T 0 x = 0 := (rfl)

theorem hawkesPseudoChaosCoeff_succ (μ : ℝ) (Φ : ℝ → ℝ) (T : ℝ≥0) (m : ℕ)
    (x : Fin (m + 1) → SpaceX) :
    hawkesPseudoChaosCoeff μ Φ T (m + 1) x =
      if (∀ i : Fin (m + 1), (0 : ℝ≥0) < (x i).1 ∧ (x i).1 ≤ T) ∧
          Function.Injective (fun i : Fin (m + 1) ↦ (x i).1) then
        let y := orderByTime x
        ∑ J : Finset (Fin m), (-1 : ℝ) ^ (m - J.card) *
          if ((y (Fin.last m)).2 : ℝ) ≤
              hawkesLambda μ Φ (y (Fin.last m)).1 (addFinset (Fin.init y) J PointConfig.empty)
            then (1 : ℝ) else 0
      else 0 := (rfl)

/-- First-order closed-form coefficient $c_1(x_1) = \mathbf{1}_{\{\theta_1 \le \mu\}}$ on
$(0, T] \times \mathbb{R}_+$. -/
theorem hawkesPseudoChaosCoeff_one {μ : ℝ} (hμ : 0 ≤ μ) (Φ : ℝ → ℝ) (T : ℝ≥0)
    (x : Fin 1 → SpaceX) :
    hawkesPseudoChaosCoeff μ Φ T 1 x =
      if (0 : ℝ≥0) < (x 0).1 ∧ (x 0).1 ≤ T ∧ ((x 0).2 : ℝ) ≤ μ then 1 else 0 := by
  rw [hawkesPseudoChaosCoeff_succ]
  have hguard : ((∀ i : Fin 1, (0 : ℝ≥0) < (x i).1 ∧ (x i).1 ≤ T) ∧
      Function.Injective (fun i : Fin 1 ↦ (x i).1)) ↔
      ((0 : ℝ≥0) < (x 0).1 ∧ (x 0).1 ≤ T) :=
    ⟨fun h ↦ h.1 0,
      fun h ↦ ⟨fun i ↦ by rw [Fin.eq_zero i]; exact h, fun i j _ ↦ Subsingleton.elim i j⟩⟩
  by_cases hx : (0 : ℝ≥0) < (x 0).1 ∧ (x 0).1 ≤ T
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hguard.mpr hx) h]
    have hord : orderByTime x (Fin.last 0) = x 0 := by
      rw [orderByTime_eq_comp_perm, Function.comp_apply, Fin.eq_zero (orderByTimePerm x _)]
    rw [Finset.univ_unique, Finset.sum_singleton, show (default : Finset (Fin 0)) = ∅ from rfl,
      Finset.card_empty, Nat.sub_self, pow_zero, one_mul, addFinset_empty,
      hawkesLambda_empty hμ Φ, hord]
    by_cases hθ : ((x 0).2 : ℝ) ≤ μ
    · simp [hx.1, hx.2, hθ]
    · simp [hx.1, hx.2, hθ]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hguard.mp h) hx]
    exact (ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hx).symm

private lemma strictMono_range_eq_imp {n : ℕ} {f g : Fin n → ℝ≥0}
    (hf : StrictMono f) (hg : StrictMono g) (hr : Set.range f = Set.range g) : f = g := by
  have hind : ∀ k : ℕ, ∀ hk : k < n, f ⟨k, hk⟩ = g ⟨k, hk⟩ := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have hle (a b : Fin n → ℝ≥0) (ha : StrictMono a) (hb : StrictMono b)
          (hab : ∀ j < k, ∀ hj : j < n, a ⟨j, hj⟩ = b ⟨j, hj⟩)
          (hex : ∃ i, a ⟨k, hk⟩ = b i) : b ⟨k, hk⟩ ≤ a ⟨k, hk⟩ := by
        obtain ⟨i, hi⟩ := hex; refine hi ▸ hb.monotone (Fin.mk_le_mk.mpr ?_)
        by_contra hik; have hilt : i.1 < k := lt_of_not_ge hik
        exact lt_irrefl _ ((ha (Fin.mk_lt_mk.mpr hilt)).trans_eq
          (hi.trans (hab i.1 hilt i.2).symm))
      obtain ⟨j, hj⟩ := hr ▸ Set.mem_range_self (⟨k, hk⟩ : Fin n)
      obtain ⟨i, hi⟩ := hr.symm ▸ Set.mem_range_self (⟨k, hk⟩ : Fin n)
      exact le_antisymm
        (hle g f hg hf (fun j hjlt hj ↦ (ih j hjlt hj).symm) ⟨i, hi.symm⟩)
        (hle f g hf hg ih ⟨j, hj.symm⟩)
  funext ⟨k, hk⟩; exact hind k hk

private lemma orderByTime_eq_comp_of_strictMono {k : ℕ} {x : Fin k → SpaceX}
    (hinj : Function.Injective (fun i ↦ (x i).1)) {σ : Equiv.Perm (Fin k)}
    (hmono : StrictMono (fun i ↦ (x (σ i)).1)) :
    orderByTime x = x ∘ σ := by
  have hv_mono : StrictMono (fun i ↦ (orderByTime x i).1) :=
    (monotone_fst_orderByTime x).strictMono_of_injective
      (by rw [orderByTime_eq_comp_perm]; exact hinj.comp (orderByTimePerm x).injective)
  have hrange : Set.range (fun i ↦ (orderByTime x i).1) = Set.range (fun i ↦ (x (σ i)).1) := by
    ext t; simp only [orderByTime_eq_comp_perm, Function.comp_apply, Set.mem_range]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ.symm (orderByTimePerm x i), by simpa using hi⟩,
      fun ⟨i, hi⟩ ↦ ⟨(orderByTimePerm x).symm (σ i), by simpa using hi⟩⟩
  have hfst := strictMono_range_eq_imp hv_mono hmono hrange
  funext i; have hi := congrFun hfst i
  rw [orderByTime_eq_comp_perm, Function.comp_apply] at hi ⊢; exact congrArg x (hinj hi)

private lemma orderByTime_comp_perm {k : ℕ} {x : Fin k → SpaceX}
    (hinj : Function.Injective (fun i ↦ (x i).1)) (σ : Equiv.Perm (Fin k)) :
    orderByTime (x ∘ σ) = orderByTime x := by
  let τ : Equiv.Perm (Fin k) := σ⁻¹ * orderByTimePerm x
  have hcomp : (x ∘ σ) ∘ τ = orderByTime x := by funext i; simp [τ, orderByTime_eq_comp_perm]
  have hmono : StrictMono (fun i ↦ ((x ∘ σ) (τ i)).1) := by
    rw [show (fun i ↦ ((x ∘ σ) (τ i)).1) = fun i ↦ (orderByTime x i).1 from
      congrArg (fun f i ↦ (f i).1) hcomp]
    exact (monotone_fst_orderByTime x).strictMono_of_injective
      (by rw [orderByTime_eq_comp_perm]; exact hinj.comp (orderByTimePerm x).injective)
  exact (orderByTime_eq_comp_of_strictMono (hinj.comp σ.injective) hmono).trans hcomp

/-- Explicit evaluation of $\lambda_{t_{(m+1)}}(\varpi_{\{y_1,\dots,y_n\}})$ on a subset
$J \subseteq \{0, \dots, m - 1\}$ of ordered past jumps using `hawkesTriangular`. -/
theorem hawkesLambda_addFinset_init_eq_triangular {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ}
    (hΦ : ∀ u ≥ 0, 0 ≤ Φ u) {m : ℕ} {x : Fin (m + 1) → SpaceX}
    (hpos : ∀ i, (0 : ℝ≥0) < (x i).1) (hinj : Function.Injective (fun i ↦ (x i).1))
    (J : Finset (Fin m)) :
    let y := orderByTime x
    let yJ : Fin J.card → SpaceX := fun i ↦ (Fin.init y) (J.orderEmbOfFin rfl i)
    hawkesLambda μ Φ (y (Fin.last m)).1 (addFinset (Fin.init y) J PointConfig.empty) =
      μ + ∑ i : Fin J.card,
        if ((yJ i).2 : ℝ) ≤ hawkesTriangular μ Φ yJ i
          then Φ (((y (Fin.last m)).1 : ℝ) - ((yJ i).1 : ℝ)) else 0 := by
  intro y yJ
  have hy_mono : StrictMono (fun i ↦ (y i).1) :=
    (monotone_fst_orderByTime x).strictMono_of_injective
      (by rw [orderByTime_eq_comp_perm]; exact hinj.comp (orderByTimePerm x).injective)
  have hyJ_smono : StrictMono (fun i ↦ (yJ i).1) := fun _ _ hij ↦
    hy_mono (Fin.castSucc_lt_castSucc_iff.mpr ((J.orderEmbOfFin rfl).strictMono hij))
  have hcfg : addFinset (Fin.init y) J PointConfig.empty = finiteConfig yJ := by
    ext z
    simp only [addFinset_def, PointConfig.pts_union, PointConfig.pts_empty, Set.empty_union,
      pts_finiteConfig, Set.mem_range, Finset.coe_image, Set.mem_image, Finset.mem_coe]
    exact ⟨fun ⟨j, hj, h⟩ ↦ let ⟨i, hi⟩ := (J.orderIsoOfFin rfl).surjective ⟨j, hj⟩
        ⟨i, h ▸ congrArg (fun w : J ↦ Fin.init y w.1) hi⟩,
      fun ⟨i, h⟩ ↦ ⟨J.orderEmbOfFin rfl i, J.orderEmbOfFin_mem rfl i, h⟩⟩
  rw [hcfg]
  exact hawkesLambda_finiteConfig_eq_of_gt hμ hΦ
    (fun _ _ h ↦ hyJ_smono.injective (congrArg Prod.fst h)) hyJ_smono.monotone
    (fun i ↦ by dsimp only [yJ, Fin.init_def, y]; rw [orderByTime_eq_comp_perm]; exact hpos _)
    (fun _ ↦ hy_mono (Fin.castSucc_lt_last _))

/-- Subset-cardinality decomposition of `hawkesPseudoChaosCoeff μ Φ T (m + 1) x` separating the
empty-subset term $(-1)^m \mathbf{1}_{\{\theta_{(m+1)} \le \mu\}}$ from subsets of size
$1 \le n \le m$. -/
theorem hawkesPseudoChaosCoeff_eq_subset_card {μ : ℝ} (hμ : 0 ≤ μ) (Φ : ℝ → ℝ) (T : ℝ≥0)
    {m : ℕ} {x : Fin (m + 1) → SpaceX}
    (hpos : ∀ i, (0 : ℝ≥0) < (x i).1) (hT : ∀ i, (x i).1 ≤ T)
    (hinj : Function.Injective (fun i ↦ (x i).1)) :
    let y := orderByTime x
    hawkesPseudoChaosCoeff μ Φ T (m + 1) x =
      (-1 : ℝ) ^ m * (if ((y (Fin.last m)).2 : ℝ) ≤ μ then (1 : ℝ) else 0) +
        ∑ n ∈ Finset.Icc 1 m, ∑ J ∈ (Finset.univ : Finset (Fin m)).powersetCard n,
          (-1 : ℝ) ^ (m - n) *
            if ((y (Fin.last m)).2 : ℝ) ≤
                hawkesLambda μ Φ (y (Fin.last m)).1 (addFinset (Fin.init y) J PointConfig.empty)
              then (1 : ℝ) else 0 := by
  intro y
  rw [hawkesPseudoChaosCoeff_succ,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨fun i ↦ ⟨hpos i, hT i⟩, hinj⟩ h]
  let f : Finset (Fin m) → ℝ := fun J ↦ (-1 : ℝ) ^ (m - J.card) *
    if ((y (Fin.last m)).2 : ℝ) ≤
        hawkesLambda μ Φ (y (Fin.last m)).1 (addFinset (Fin.init y) J PointConfig.empty)
      then (1 : ℝ) else 0
  change (∑ J : Finset (Fin m), f J) = _
  rw [← Finset.sum_fiberwise_of_maps_to (fun J _ ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ J))),
    show Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) from
      by ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp)]
  congr 1
  · rw [show (Finset.univ : Finset (Finset (Fin m))).filter (fun J ↦ J.card = 0) = {∅} from
        by ext J; simp, Finset.sum_singleton]
    dsimp only [f]; rw [Finset.card_empty, Nat.sub_zero, addFinset_empty, hawkesLambda_empty hμ Φ]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [show (Finset.univ : Finset (Finset (Fin m))).filter (fun J ↦ J.card = n) =
        (Finset.univ : Finset (Fin m)).powersetCard n from
        by ext J; simp [Finset.mem_powersetCard]]
    exact Finset.sum_congr rfl fun J hJ ↦ by dsimp only [f]; rw [(Finset.mem_powersetCard.mp hJ).2]

/-- Explicit closed-form representation of `hawkesPseudoChaosCoeff μ Φ T (m + 1) x` via
`hawkesTriangular` for every valid tuple `x` in $(0, T] \times \mathbb{R}_+$. -/
theorem hawkesPseudoChaosCoeff_eq_triangular {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ}
    (hΦ : ∀ u ≥ 0, 0 ≤ Φ u) (T : ℝ≥0) {m : ℕ} {x : Fin (m + 1) → SpaceX}
    (hpos : ∀ i, (0 : ℝ≥0) < (x i).1) (hT : ∀ i, (x i).1 ≤ T)
    (hinj : Function.Injective (fun i ↦ (x i).1)) :
    let y := orderByTime x
    hawkesPseudoChaosCoeff μ Φ T (m + 1) x =
      (-1 : ℝ) ^ m * (if ((y (Fin.last m)).2 : ℝ) ≤ μ then (1 : ℝ) else 0) +
        ∑ n ∈ Finset.Icc 1 m, ∑ J ∈ (Finset.univ : Finset (Fin m)).powersetCard n,
          (-1 : ℝ) ^ (m - n) *
            if ((y (Fin.last m)).2 : ℝ) ≤ μ + ∑ i : Fin J.card,
                (let yJ : Fin J.card → SpaceX :=
                  fun a ↦ (Fin.init y) (J.orderEmbOfFin rfl a)
                 if ((yJ i).2 : ℝ) ≤ hawkesTriangular μ Φ yJ i
                   then Φ (((y (Fin.last m)).1 : ℝ) - ((yJ i).1 : ℝ)) else 0)
              then (1 : ℝ) else 0 := by
  intro y; rw [hawkesPseudoChaosCoeff_eq_subset_card hμ Φ T hpos hT hinj]; congr 1
  exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun J _ ↦ by
    rw [hawkesLambda_addFinset_init_eq_triangular hμ hΦ hpos hinj J]

/-- `hawkesPseudoChaosCoeff μ Φ T k` is symmetric in its `k` arguments for every `k : ℕ`. -/
theorem isSymmetricFun_hawkesPseudoChaosCoeff (μ : ℝ) (Φ : ℝ → ℝ) (T : ℝ≥0) (k : ℕ) :
    IsSymmetricFun (hawkesPseudoChaosCoeff μ Φ T k) := by
  rw [isSymmetricFun_iff]; intro σ x
  cases k with
  | zero => simp
  | succ m =>
    rw [hawkesPseudoChaosCoeff_succ, hawkesPseudoChaosCoeff_succ]
    have hiff : ((∀ i : Fin (m + 1), (0 : ℝ≥0) < ((x ∘ σ) i).1 ∧ ((x ∘ σ) i).1 ≤ T) ∧
          Function.Injective (fun i ↦ ((x ∘ σ) i).1)) ↔
        ((∀ i : Fin (m + 1), (0 : ℝ≥0) < (x i).1 ∧ (x i).1 ≤ T) ∧
          Function.Injective (fun i ↦ (x i).1)) :=
      and_congr ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i ↦ h (σ i)⟩
        ⟨fun h i j hij ↦ σ.injective (by
          have := h (show (x (σ (σ.symm i))).1 = (x (σ (σ.symm j))).1 by simpa using hij)
          simpa using congrArg σ this), fun h ↦ h.comp σ.injective⟩
    by_cases hx : (∀ i : Fin (m + 1), (0 : ℝ≥0) < (x i).1 ∧ (x i).1 ≤ T) ∧
        Function.Injective (fun i ↦ (x i).1)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hx) h,
        ite_eq_left_iff.mpr fun h ↦ absurd hx h]
      dsimp only; rw [orderByTime_comp_perm hx.2 σ]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hx,
        ite_eq_right_iff.mpr fun h ↦ absurd h hx]

private lemma measurable_addFinset_empty {n : ℕ} (J : Finset (Fin n)) :
    Measurable fun x : Fin n → SpaceX ↦ addFinset x J PointConfig.empty := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    rw [show (fun x : Fin n → SpaceX ↦ addFinset x ∅ PointConfig.empty) = fun _ ↦ PointConfig.empty
      from funext fun x ↦ addFinset_empty x PointConfig.empty]; exact measurable_const
  | insert i s _ ih =>
    rw [show (fun x : Fin n → SpaceX ↦ addFinset x (insert i s) PointConfig.empty) =
        fun x ↦ (addFinset x s PointConfig.empty).insertPt (x i) from funext fun x ↦ by
      ext z; simp only [addFinset_def, PointConfig.pts_union, PointConfig.pts_insertPt,
        Set.mem_union, Set.mem_insert_iff, Finset.coe_insert, Finset.coe_image,
        Set.image_insert_eq]; tauto]
    exact measurable_insertPt_pair.comp ((measurable_pi_apply i).prodMk ih)

/-- Measurability of `hawkesPseudoChaosCoeff μ Φ T k` when `Φ` is measurable. -/
@[fun_prop] theorem measurable_hawkesPseudoChaosCoeff (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ)
    (T : ℝ≥0) (k : ℕ) :
    Measurable (hawkesPseudoChaosCoeff μ Φ T k) := by
  cases k with
  | zero => exact measurable_const
  | succ m =>
    let S : Set (Fin (m + 1) → SpaceX) :=
      {x | (∀ i, (0 : ℝ≥0) < (x i).1 ∧ (x i).1 ≤ T) ∧ Function.Injective (fun i ↦ (x i).1)}
    have hSm : MeasurableSet S := by
      have h1 : MeasurableSet {x : Fin (m + 1) → SpaceX |
          ∀ i, (0 : ℝ≥0) < (x i).1 ∧ (x i).1 ≤ T} := by
        rw [show {x : Fin (m + 1) → SpaceX | ∀ i, (0 : ℝ≥0) < (x i).1 ∧ (x i).1 ≤ T} =
            ⋂ i : Fin (m + 1), {x | (0 : ℝ≥0) < (x i).1} ∩ {x | (x i).1 ≤ T} from by ext x; simp]
        exact MeasurableSet.iInter fun i ↦
          (measurableSet_lt measurable_const (measurable_fst.comp (measurable_pi_apply i))).inter
            (measurableSet_le (measurable_fst.comp (measurable_pi_apply i)) measurable_const)
      have h2 : MeasurableSet {x : Fin (m + 1) → SpaceX |
          Function.Injective (fun i ↦ (x i).1)} := by
        rw [show {x : Fin (m + 1) → SpaceX | Function.Injective (fun i ↦ (x i).1)} =
            ⋂ p : {p : Fin (m + 1) × Fin (m + 1) // p.1 ≠ p.2},
              {x | (x p.1.1).1 ≠ (x p.1.2).1} from by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_iInter, ne_eq, Subtype.forall, Prod.forall]
          exact ⟨fun h i j hij heq ↦ hij (h heq),
            fun h i j heq ↦ by_contra fun hij ↦ h i j hij heq⟩]
        exact MeasurableSet.iInter fun p ↦ (measurableSet_eq_fun
          (measurable_fst.comp (measurable_pi_apply p.1.1))
          (measurable_fst.comp (measurable_pi_apply p.1.2))).compl
      exact h1.inter h2
    let F : (Fin (m + 1) → SpaceX) → ℝ := fun y ↦
      ∑ J : Finset (Fin m), (-1 : ℝ) ^ (m - J.card) *
        if ((y (Fin.last m)).2 : ℝ) ≤
            hawkesLambda μ Φ (y (Fin.last m)).1 (addFinset (Fin.init y) J PointConfig.empty)
          then (1 : ℝ) else 0
    have hFm : Measurable F := Finset.measurable_sum Finset.univ fun J _ ↦ measurable_const.mul <|
      Measurable.ite (measurableSet_le
        (measurable_coe_nnreal_real.comp (measurable_snd.comp (measurable_pi_apply (Fin.last m))))
        ((measurable_hawkesLambda_uncurry μ hΦ).comp
          ((measurable_fst.comp (measurable_pi_apply (Fin.last m))).prodMk
            ((measurable_addFinset_empty J).comp
              (Measurable.of_eval fun i ↦ measurable_pi_apply i.castSucc)))))
        measurable_const measurable_const
    let term (σ : Equiv.Perm (Fin (m + 1))) (x : Fin (m + 1) → SpaceX) : ℝ :=
      if x ∈ S ∧ StrictMono (fun i ↦ (x (σ i)).1) then F (x ∘ σ) else 0
    have hterm_meas (σ : Equiv.Perm (Fin (m + 1))) : Measurable (term σ) := by
      have hm_smono : MeasurableSet
          {x : Fin (m + 1) → SpaceX | StrictMono (fun i ↦ (x (σ i)).1)} := by
        rw [show {x : Fin (m + 1) → SpaceX | StrictMono (fun i ↦ (x (σ i)).1)} =
            ⋂ p : {p : Fin (m + 1) × Fin (m + 1) // p.1 < p.2},
              {x | (x (σ p.1.1)).1 < (x (σ p.1.2)).1} from by
          ext x
          simp only [StrictMono, Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall, Prod.forall]]
        exact MeasurableSet.iInter fun p ↦ measurableSet_lt
          (measurable_fst.comp (measurable_pi_apply (σ p.1.1)))
          (measurable_fst.comp (measurable_pi_apply (σ p.1.2)))
      exact Measurable.ite (hSm.inter hm_smono)
        (hFm.comp (Measurable.of_eval fun i ↦ measurable_pi_apply (σ i))) measurable_const
    rw [show hawkesPseudoChaosCoeff μ Φ T (m + 1) =
        fun x ↦ ∑ σ : Equiv.Perm (Fin (m + 1)), term σ x from funext fun x ↦ by
      rw [hawkesPseudoChaosCoeff_succ]
      by_cases hx : x ∈ S
      · have hxS : (∀ i : Fin (m + 1), (0 : ℝ≥0) < (x i).1 ∧ (x i).1 ≤ T) ∧
            Function.Injective (fun i ↦ (x i).1) := hx
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hxS h]
        have hperm_mono : StrictMono (fun i ↦ (x (orderByTimePerm x i)).1) :=
          Monotone.strictMono_of_injective (fun _ _ hij ↦ by
            simpa only [orderByTime_eq_comp_perm, Function.comp_apply] using
              monotone_fst_orderByTime x hij) (hxS.2.comp (orderByTimePerm x).injective)
        rw [Finset.sum_eq_single (orderByTimePerm x) (fun σ _ hσ ↦
            ite_eq_right_iff.mpr fun h ↦ absurd (Equiv.ext fun i ↦ by
              have hi := congrArg Prod.fst (congrFun (orderByTime_eq_comp_of_strictMono hxS.2 h.2)
                i).symm
              rw [Function.comp_apply, orderByTime_eq_comp_perm, Function.comp_apply] at hi
              exact hxS.2 hi) hσ)
            (fun h ↦ absurd (Finset.mem_univ _) h)]
        dsimp only [term]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx, hperm_mono⟩ h, ← orderByTime_eq_comp_perm x]
      · have hxS : ¬ ((∀ i : Fin (m + 1), (0 : ℝ≥0) < (x i).1 ∧ (x i).1 ≤ T) ∧
            Function.Injective (fun i ↦ (x i).1)) := hx
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxS]
        exact (Finset.sum_eq_zero fun σ _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 hx).symm]
    exact Finset.measurable_sum Finset.univ fun σ _ ↦ hterm_meas σ

/-- Pointwise bound $|c_{m+1}(x)| \le 2^m$ for `hawkesPseudoChaosCoeff`. -/
theorem abs_hawkesPseudoChaosCoeff_le (μ : ℝ) (Φ : ℝ → ℝ) (T : ℝ≥0) (m : ℕ)
    (x : Fin (m + 1) → SpaceX) :
    |hawkesPseudoChaosCoeff μ Φ T (m + 1) x| ≤ (2 : ℝ) ^ m := by
  rw [hawkesPseudoChaosCoeff_succ]
  split_ifs
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ J : Finset (Fin m), |(-1 : ℝ) ^ (m - J.card) *
            if ((orderByTime x (Fin.last m)).2 : ℝ) ≤
                hawkesLambda μ Φ (orderByTime x (Fin.last m)).1
                  (addFinset (Fin.init (orderByTime x)) J PointConfig.empty)
              then (1 : ℝ) else 0|
        ≤ ∑ _J : Finset (Fin m), (1 : ℝ) := Finset.sum_le_sum fun J _ ↦ by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; split_ifs <;> norm_num
      _ = (2 : ℝ) ^ m := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
            nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · rw [abs_zero]; positivity

/-- Monotonicity of `hawkesLambdaIterENN` with respect to configuration point inclusion. -/
theorem hawkesLambdaIterENN_mono_pts (μ : ℝ) (Φ : ℝ → ℝ) {ω₁ ω₂ : ConfigX}
    (hsub : ω₁.pts ⊆ ω₂.pts) :
    ∀ (k : ℕ) (t : ℝ≥0), hawkesLambdaIterENN μ Φ k t ω₁ ≤ hawkesLambdaIterENN μ Φ k t ω₂
  | 0, _ => by rw [hawkesLambdaIterENN_zero, hawkesLambdaIterENN_zero]
  | k + 1, t => by
    rw [hawkesLambdaIterENN_succ, hawkesLambdaIterENN_succ]
    refine add_le_add_right ?_ _
    let inc : ω₁.pts → ω₂.pts := fun x ↦ ⟨x.1, hsub x.2⟩
    have hinc : Function.Injective inc :=
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ω₂.pts → SpaceX) h)
    let f₂ : ω₂.pts → ℝ≥0∞ := fun x ↦
      if (0 : ℝ≥0) < x.1.1 ∧ x.1.1 < t ∧ (x.1.2 : ℝ≥0∞) ≤ hawkesLambdaIterENN μ Φ k x.1.1 ω₂
        then ENNReal.ofReal (Φ ((t : ℝ) - (x.1.1 : ℝ))) else 0
    refine (tsum_le_tsum (g := fun x ↦ f₂ (inc x)) fun x ↦ ?_).trans
      (tsum_comp_le_tsum_of_injective hinc f₂)
    dsimp only [f₂, inc]; split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ⟨h1.1, h1.2.1, h1.2.2.trans (hawkesLambdaIterENN_mono_pts μ Φ hsub k x.1.1)⟩ h2
    · exact zero_le
    · exact le_rfl

/-- Monotonicity of `hawkesLambdaENN` with respect to configuration point inclusion. -/
theorem hawkesLambdaENN_mono_pts (μ : ℝ) (Φ : ℝ → ℝ) {ω₁ ω₂ : ConfigX} (hsub : ω₁.pts ⊆ ω₂.pts)
    (t : ℝ≥0) :
    hawkesLambdaENN μ Φ t ω₁ ≤ hawkesLambdaENN μ Φ t ω₂ := by
  rw [hawkesLambdaENN_apply, hawkesLambdaENN_apply]
  exact iSup_mono fun k ↦ hawkesLambdaIterENN_mono_pts μ Φ hsub k t

/-- Monotonicity of `hawkesLambda` with respect to configuration point inclusion. -/
theorem hawkesLambda_mono_pts (μ : ℝ) (Φ : ℝ → ℝ) {ω₁ ω₂ : ConfigX} (hsub : ω₁.pts ⊆ ω₂.pts)
    {t : ℝ≥0} (hlt : hawkesLambdaENN μ Φ t ω₂ < ⊤) :
    hawkesLambda μ Φ t ω₁ ≤ hawkesLambda μ Φ t ω₂ := by
  rw [hawkesLambda_apply, hawkesLambda_apply]
  exact ENNReal.toReal_mono hlt.ne (hawkesLambdaENN_mono_pts μ Φ hsub t)

/-- Splitting an extended-nonnegative sum over `(ω.insertPt z).pts` when `z ∉ ω.pts`. -/
theorem tsum_pts_insertPt_enn_eq {ω : ConfigX} {z : SpaceX} (hzω : z ∉ ω.pts)
    (f : SpaceX → ℝ≥0∞) :
    (∑' y : (ω.insertPt z).pts, f y.1) = f z + ∑' y : ω.pts, f y.1 := by
  let b : (ω.insertPt z).pts := ⟨z, (PointConfig.pts_insertPt z ω).symm ▸ Set.mem_insert z ω.pts⟩
  rw [tsum_eq_add_tsum_ite b]; congr 1
  let inc : ω.pts → (ω.insertPt z).pts :=
    fun y ↦ ⟨y.1, (PointConfig.pts_insertPt z ω).symm ▸ Set.mem_insert_of_mem z y.2⟩
  have hinc : Function.Injective inc :=
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : (ω.insertPt z).pts → SpaceX) h)
  symm
  refine (tsum_congr fun y ↦ ?_).trans (hinc.tsum_eq ?_)
  · have hne : inc y ≠ b := fun h ↦ by
      have hyz : y.1 = z := congrArg Subtype.val h
      exact hzω (hyz ▸ y.2)
    split_ifs with h
    · exact absurd h hne
    · rfl
  · intro y hy
    by_cases hyω : y.1 ∈ ω.pts
    · exact ⟨⟨y.1, hyω⟩, Subtype.ext rfl⟩
    · exfalso
      have hyz : y.1 = z := ((PointConfig.pts_insertPt z ω).subset y.2).resolve_right hyω
      have hy' := Function.mem_support.mp hy
      split_ifs at hy' with h
      · exact hy' rfl
      · exact h (Subtype.ext hyz)

/-- Inserting a point `z` with `z.1 = 0` or mark exceeding `hawkesLambdaENN μ Φ z.1 ω` leaves
every Picard iterate `hawkesLambdaIterENN` unchanged at all times. -/
theorem hawkesLambdaIterENN_insertPt_of_not_accept (μ : ℝ) (Φ : ℝ → ℝ) {ω : ConfigX}
    {z : SpaceX} (hz : z.1 = 0 ∨ hawkesLambdaENN μ Φ z.1 ω < (z.2 : ℝ≥0∞)) :
    ∀ (k : ℕ) (t : ℝ≥0),
      hawkesLambdaIterENN μ Φ k t (ω.insertPt z) = hawkesLambdaIterENN μ Φ k t ω
  | 0, _ => by rw [hawkesLambdaIterENN_zero, hawkesLambdaIterENN_zero]
  | k + 1, t => by
    by_cases hzω : z ∈ ω.pts
    · rw [PointConfig.insertPt_of_mem hzω]
    · rw [hawkesLambdaIterENN_succ, hawkesLambdaIterENN_succ,
        tsum_pts_insertPt_enn_eq hzω (fun y ↦
          if (0 : ℝ≥0) < y.1 ∧ y.1 < t ∧ (y.2 : ℝ≥0∞) ≤ hawkesLambdaIterENN μ Φ k y.1
            (ω.insertPt z) then ENNReal.ofReal (Φ ((t : ℝ) - (y.1 : ℝ))) else 0)]
      have hz0 : (if (0 : ℝ≥0) < z.1 ∧ z.1 < t ∧ (z.2 : ℝ≥0∞) ≤
            hawkesLambdaIterENN μ Φ k z.1 (ω.insertPt z)
          then ENNReal.ofReal (Φ ((t : ℝ) - (z.1 : ℝ))) else 0) = 0 := by
        refine ite_eq_right_iff.mpr fun h ↦ ?_
        rcases hz with hz0 | hzlt
        · exact absurd h.1 (by simp [hz0])
        · have hle := h.2.2
          rw [hawkesLambdaIterENN_insertPt_of_not_accept μ Φ (Or.inr hzlt) k z.1] at hle
          exact absurd (hle.trans (hawkesLambdaIterENN_le_hawkesLambdaENN μ Φ k z.1 ω))
            (not_le_of_gt hzlt)
      rw [hz0, zero_add]; congr 1
      exact tsum_congr fun y ↦ by rw [hawkesLambdaIterENN_insertPt_of_not_accept μ Φ hz k y.1.1]

/-- Inserting a point `z` whose mark strictly exceeds $\lambda^{\mathrm{ENN}}_{z.1}(\omega)$ leaves
every Picard iterate `hawkesLambdaIterENN` unchanged at all times. -/
theorem hawkesLambdaIterENN_insertPt_of_lt (μ : ℝ) (Φ : ℝ → ℝ) {ω : ConfigX} {z : SpaceX}
    (hz : hawkesLambdaENN μ Φ z.1 ω < (z.2 : ℝ≥0∞)) :
    ∀ (k : ℕ) (t : ℝ≥0),
      hawkesLambdaIterENN μ Φ k t (ω.insertPt z) = hawkesLambdaIterENN μ Φ k t ω :=
  hawkesLambdaIterENN_insertPt_of_not_accept μ Φ (Or.inr hz)

/-- Inserting a point `z` with $\lambda^{\mathrm{ENN}}_{z.1}(\omega) < z.2$ leaves
`hawkesLambdaENN` unchanged at all times. -/
theorem hawkesLambdaENN_insertPt_of_lt (μ : ℝ) (Φ : ℝ → ℝ) {ω : ConfigX} {z : SpaceX}
    (hz : hawkesLambdaENN μ Φ z.1 ω < (z.2 : ℝ≥0∞)) (t : ℝ≥0) :
    hawkesLambdaENN μ Φ t (ω.insertPt z) = hawkesLambdaENN μ Φ t ω := by
  rw [hawkesLambdaENN_apply, hawkesLambdaENN_apply]
  exact iSup_congr fun k ↦ hawkesLambdaIterENN_insertPt_of_lt μ Φ hz k t

/-- Inserting a point `z` with $\lambda^{\mathrm{ENN}}_{z.1}(\omega) < z.2$ leaves
`hawkesLambda` unchanged at all times. -/
theorem hawkesLambda_insertPt_of_lt (μ : ℝ) (Φ : ℝ → ℝ) {ω : ConfigX} {z : SpaceX}
    (hz : hawkesLambdaENN μ Φ z.1 ω < (z.2 : ℝ≥0∞)) (t : ℝ≥0) :
    hawkesLambda μ Φ t (ω.insertPt z) = hawkesLambda μ Φ t ω := by
  rw [hawkesLambda_apply, hawkesLambda_apply, hawkesLambdaENN_insertPt_of_lt μ Φ hz t]

/-- Adding `insert j J` via `addFinset` equals `insertPt (y j)` on `addFinset y J ω`. -/
theorem addFinset_insert_eq_insertPt {n : ℕ} (y : Fin n → SpaceX) (j : Fin n)
    (J : Finset (Fin n)) (ω : ConfigX) :
    addFinset y (insert j J) ω = (addFinset y J ω).insertPt (y j) := by
  ext z; simp only [addFinset_def, PointConfig.pts_union, PointConfig.pts_insertPt, Set.mem_union,
    Set.mem_insert_iff, Finset.coe_insert, Finset.coe_image, Set.image_insert_eq]; tauto

private lemma finset_sum_pow_neg_cancel {n : ℕ} (i₀ : Fin n) (F : Finset (Fin n) → ℝ)
    (hF : ∀ J : Finset (Fin n), i₀ ∉ J → F (insert i₀ J) = F J) :
    ∑ J : Finset (Fin n), (-1 : ℝ) ^ (n - J.card) * F J = 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun J : Finset (Fin n) ↦ i₀ ∈ J)]
  have hpair : (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) ↦ i₀ ∈ J),
        (-1 : ℝ) ^ (n - J.card) * F J) =
      - ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) ↦ i₀ ∉ J),
        (-1 : ℝ) ^ (n - J.card) * F J := by
    rw [← Finset.sum_neg_distrib]; symm
    refine Finset.sum_bij (fun J _ ↦ insert i₀ J)
      (fun J _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i₀ J⟩)
      (fun J₁ hJ₁ J₂ hJ₂ heq ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ₁ hJ₂
        simpa [Finset.erase_insert hJ₁, Finset.erase_insert hJ₂] using
          congrArg (fun K ↦ K.erase i₀) heq)
      (fun J hJ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ
        exact ⟨J.erase i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i₀ J⟩,
          Finset.insert_erase hJ⟩)
      (fun J hJ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ
        have hle : (insert i₀ J).card ≤ n := by simpa using Finset.card_le_univ (insert i₀ J)
        have hexp : n - J.card = (n - (insert i₀ J).card) + 1 := by
          rw [Finset.card_insert_of_notMem hJ] at hle ⊢; omega
        rw [hF J hJ, hexp, pow_succ]; ring)
  rw [hpair, neg_add_cancel]

private lemma hawkesPseudoChaosCoeff_cancel_of_lt {μ : ℝ} {Φ : ℝ → ℝ} {T : ℝ≥0} {m : ℕ}
    {x : Fin (m + 1) → SpaceX}
    (hguard : (∀ i : Fin (m + 1), (0 : ℝ≥0) < (x i).1 ∧ (x i).1 ≤ T) ∧
      Function.Injective (fun i : Fin (m + 1) ↦ (x i).1))
    (hvan : ∃ i : Fin (m + 1), ∀ J : Finset (Fin m),
      hawkesLambdaENN μ Φ ((orderByTime x) i).1
          (addFinset (Fin.init (orderByTime x)) J PointConfig.empty) <
        (((orderByTime x) i).2 : ℝ≥0∞)) :
    hawkesPseudoChaosCoeff μ Φ T (m + 1) x = 0 := by
  rw [hawkesPseudoChaosCoeff_succ, ite_eq_left_iff.mpr fun h ↦ absurd hguard h]
  dsimp only; let y := orderByTime x; obtain ⟨i, hi⟩ := hvan
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · refine finset_sum_pow_neg_cancel j _ fun J _ ↦ ?_
    rw [addFinset_insert_eq_insertPt, show Fin.init y j = y j.castSucc from rfl,
      hawkesLambda_insertPt_of_lt μ Φ (hi J) (y (Fin.last m)).1]
  · refine Finset.sum_eq_zero fun J _ ↦ ?_
    have hnot : ¬ ((y (Fin.last m)).2 : ℝ) ≤
        hawkesLambda μ Φ (y (Fin.last m)).1 (addFinset (Fin.init y) J PointConfig.empty) := by
      intro hle; rw [hawkesLambda_apply] at hle
      exact not_le_of_gt (hi J) ((coe_le_iff_coe_le_toReal
        (lt_of_lt_of_le (hi J) le_top).ne).mpr hle)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mul_zero]

/-- On the good event `ω ∈ hawkesOmegaM M μ Φ T`, `hawkesPseudoChaosCoeff μ Φ T k x = 0`
whenever `x` is a tuple of points of `ω` having at least one mark exceeding `M`. -/
theorem hawkesPseudoChaosCoeff_eq_zero_of_exists_gt_bound (μ : ℝ) (Φ : ℝ → ℝ) (T : ℝ≥0)
    {ω : ConfigX} {M : ℝ≥0} (hω : ω ∈ hawkesOmegaM M μ Φ T)
    (hlam : ∀ t ≤ T, hawkesLambdaENN μ Φ t ω < ⊤) {k : ℕ} (hk : 1 ≤ k)
    {x : Fin k → SpaceX} (hxω : ∀ i, x i ∈ ω.pts) (hgt : ∃ i, M < (x i).2) :
    hawkesPseudoChaosCoeff μ Φ T k x = 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
  by_cases hguard : (∀ i : Fin (m + 1), (0 : ℝ≥0) < (x i).1 ∧ (x i).1 ≤ T) ∧
      Function.Injective (fun i : Fin (m + 1) ↦ (x i).1)
  · refine hawkesPseudoChaosCoeff_cancel_of_lt hguard ?_
    obtain ⟨i₀, hi₀⟩ := hgt
    refine ⟨(orderByTimePerm x).symm i₀, fun J ↦ ?_⟩
    rw [show orderByTime x ((orderByTimePerm x).symm i₀) = x i₀ by
      rw [orderByTime_eq_comp_perm, Function.comp_apply, Equiv.apply_symm_apply]]
    have hsub : (addFinset (Fin.init (orderByTime x)) J PointConfig.empty).pts ⊆ ω.pts := by
      rintro z hz; simp only [addFinset_def, PointConfig.pts_union, PointConfig.pts_empty,
        Set.empty_union, Finset.coe_image, Set.mem_image, Finset.mem_coe, Fin.init_def] at hz
      rcases hz with ⟨_, _, rfl⟩; rw [orderByTime_eq_comp_perm, Function.comp_apply]; exact hxω _
    have hle_M : hawkesLambdaENN μ Φ (x i₀).1 ω ≤ (M : ℝ≥0∞) := by
      have h1 := (mem_hawkesOmegaM_iff.mp hω) (x i₀).1 (hguard.1 i₀).2
      rw [hawkesLambda_apply] at h1
      rw [← ENNReal.ofReal_toReal (hlam (x i₀).1 (hguard.1 i₀).2).ne, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal h1
    exact lt_of_le_of_lt ((hawkesLambdaENN_mono_pts μ Φ hsub (x i₀).1).trans hle_M)
      (ENNReal.coe_lt_coe.mpr hi₀)
  · rw [hawkesPseudoChaosCoeff_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hguard]

/-- When `0 ≤ Φ u ≤ C` on `[0, ∞)`, `hawkesPseudoChaosCoeff μ Φ T (m + 1) x = 0` whenever
some mark exceeds $\mu + m C$. -/
theorem hawkesPseudoChaosCoeff_eq_zero_of_gt_linear_bound {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ}
    (hΦ₀ : ∀ u ≥ 0, 0 ≤ Φ u) {C : ℝ} (hΦC : ∀ u ≥ 0, Φ u ≤ C) (T : ℝ≥0)
    {m : ℕ} {x : Fin (m + 1) → SpaceX}
    (hgt : ∃ i : Fin (m + 1), μ + (m : ℝ) * C < ((x i).2 : ℝ)) :
    hawkesPseudoChaosCoeff μ Φ T (m + 1) x = 0 := by
  by_cases hguard : (∀ i : Fin (m + 1), (0 : ℝ≥0) < (x i).1 ∧ (x i).1 ≤ T) ∧
      Function.Injective (fun i : Fin (m + 1) ↦ (x i).1)
  · have hC : 0 ≤ C := (hΦ₀ 0 le_rfl).trans (hΦC 0 le_rfl)
    refine hawkesPseudoChaosCoeff_cancel_of_lt hguard ?_
    obtain ⟨i₀, hi₀⟩ := hgt
    refine ⟨(orderByTimePerm x).symm i₀, fun J ↦ ?_⟩
    rw [show orderByTime x ((orderByTimePerm x).symm i₀) = x i₀ by
      rw [orderByTime_eq_comp_perm, Function.comp_apply, Equiv.apply_symm_apply]]
    let ωJ := addFinset (Fin.init (orderByTime x)) J PointConfig.empty
    have hpts_fin : ωJ.pts.Finite := by
      rw [show ωJ.pts = (J.image (Fin.init (orderByTime x)) : Set SpaceX) from by
        ext z; simp [ωJ, addFinset_def]]
      exact Finset.finite_toSet _
    have hfin_H : {z ∈ ωJ.pts | (0 : ℝ≥0) < z.1 ∧ z.1 ≤ (x i₀).1 ∧
        (z.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ z.1 ωJ}.Finite := hpts_fin.subset fun _ h ↦ h.1
    have hlt_top := (hawkesLambdaENN_eq_sde_and_lt_top_of_finite μ Φ
      (hfin_H.subset fun _ ⟨hz, h0, hlt, hle⟩ ↦ ⟨hz, h0, hlt.le, hle⟩)).1
    have hH_lt : hawkesHENN μ Φ (x i₀).1 ωJ < ⊤ := by
      rw [hawkesHENN_apply, tsum_pts_eq_sum_of_finite (M₀ := ℝ≥0∞) hfin_H (fun _ ↦ 1)]
      exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.one_lt_top
    have hH_le : hawkesH μ Φ (x i₀).1 ωJ ≤ (m : ℝ) := by
      rw [(hawkesH_eq_sde_and_ncard_of_finite μ Φ hfin_H).1]
      exact_mod_cast (Set.ncard_le_ncard (fun z hz ↦ by
        simpa [ωJ, addFinset_def] using hz.1) (Finset.finite_toSet _)).trans
        ((Set.ncard_coe_finset _).symm ▸ Finset.card_image_le.trans
          (by simpa using Finset.card_le_univ J))
    have hlam_lt : hawkesLambda μ Φ (x i₀).1 ωJ < ((x i₀).2 : ℝ) := by
      have h1 := hawkesLambda_le_add_mul_hawkesH hμ hΦ₀ hΦC hH_lt (x i₀).1 le_rfl; nlinarith
    rw [hawkesLambda_apply] at hlam_lt
    rw [← ENNReal.ofReal_toReal hlt_top.ne, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff
      (by linarith [mul_nonneg (Nat.cast_nonneg m) hC])).mpr hlam_lt
  · rw [hawkesPseudoChaosCoeff_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hguard]

/-- Square-integrability `MemLp (hawkesPseudoChaosCoeff μ Φ T k) 2 (spaceMeasure k)` when
`0 ≤ μ` and `0 ≤ Φ u ≤ C` on `[0, ∞)`. -/
theorem memLp_hawkesPseudoChaosCoeff_two {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ}
    (hΦm : Measurable Φ) (hΦ₀ : ∀ u ≥ 0, 0 ≤ Φ u) {C : ℝ} (hΦC : ∀ u ≥ 0, Φ u ≤ C)
    (T : ℝ≥0) (k : ℕ) :
    MemLp (hawkesPseudoChaosCoeff μ Φ T k) 2 (spaceMeasure k) := by
  cases k with
  | zero =>
    rw [show hawkesPseudoChaosCoeff μ Φ T 0 = 0 from funext fun _ ↦ rfl]; exact MemLp.zero
  | succ m =>
    have hC : 0 ≤ C := (hΦ₀ 0 le_rfl).trans (hΦC 0 le_rfl)
    let M₀ : ℝ≥0 := (μ + (m : ℝ) * C).toNNReal
    have hM₀_real : (M₀ : ℝ) = μ + (m : ℝ) * C :=
      Real.coe_toNNReal _ (add_nonneg hμ (mul_nonneg (Nat.cast_nonneg m) hC))
    have hsupp : hawkesPseudoChaosCoeff μ Φ T (m + 1) =
        (rectBox T M₀ (m + 1)).indicator (hawkesPseudoChaosCoeff μ Φ T (m + 1)) := by
      funext x
      by_cases hx : x ∈ rectBox T M₀ (m + 1)
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        rw [mem_rectBox_iff, not_forall] at hx; obtain ⟨i, hi⟩ := hx
        rw [mem_rectTM_iff, not_and_or, not_le, not_le] at hi
        rcases hi with hiT | hiM
        · rw [hawkesPseudoChaosCoeff_succ,
            ite_eq_right_iff.mpr fun h ↦ absurd (h.1 i).2 (not_le_of_gt hiT)]
        · exact hawkesPseudoChaosCoeff_eq_zero_of_gt_linear_bound hμ hΦ₀ hΦC T
            ⟨i, by rw [← hM₀_real]; exact NNReal.coe_lt_coe.mpr hiM⟩
    rw [hsupp, memLp_indicator_iff_restrict (measurableSet_rectBox T M₀ (m + 1)).nullMeasurableSet,
      ← rectMeasureTM_eq_restrict_rectBox]
    exact MemLp.of_bound
      (measurable_hawkesPseudoChaosCoeff μ hΦm T (m + 1)).aestronglyMeasurable ((2 : ℝ) ^ m)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact abs_hawkesPseudoChaosCoeff_le μ Φ T m x)


end Papers.arxiv_2209_01972
