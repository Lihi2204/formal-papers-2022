module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Bhasin, Sayar Karmakar, Moumanti
   Podder, Souvik Roy, "Ergodicity of a generalized probabilistic cellular automaton with
   parity-based neighbourhoods", arXiv:2212.01753, https://arxiv.org/abs/2212.01753. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01753.Basic
public import PaperLib.Probability.Coupling.MonotoneCoupling
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Cylinder Transition Formulas and Symmetries

One-step cylinder transition formulas for the envelope GPCA `Ê_{p,q}` on `{0, ?, 1}^ℤ`,
explicit counterexamples to the unshifted/swapped `f₃` and `f₄` index formulas in `mainTCS.tex`,
and invariance of the four reflection/translation/swap symmetries under `Ê_{p,q}` and weak limits.

## Main declarations

- `Papers.arxiv_2212_01753.envPush_cyl_eq_sum`: general one-step cylinder transition formula.
- `Papers.arxiv_2212_01753.lemmaEPQ_f1`–`lemmaEPQ_f4`, `Papers.arxiv_2212_01753.lemma_e_pq_1`–
  `lemma_e_pq_4`: four parity/length cases of the one-step cylinder transition formula.
- `Papers.arxiv_2212_01753.erratum_lemma_e_pq_3_counterexample`,
  `Papers.arxiv_2212_01753.erratum_lemma_e_pq_4_counterexample`: counterexamples to the unshifted
  index formulas printed in `f₃` and `f₄` in `mainTCS.tex`.
- `Papers.arxiv_2212_01753.IsSymmetricEnvMeasure`, `Papers.arxiv_2212_01753.lemma_suffice`,
  `Papers.arxiv_2212_01753.isSymmetricEnvMeasure_dirac_qmark`,
  `Papers.arxiv_2212_01753.isSymmetricEnvMeasure_of_tendsto`: symmetry conditions (i)–(iv) and
  preservation under `Ê_{p,q}` and weak limits.

## Source correspondence

- `mainTCS.tex` (`arXiv:2212.01753`, Section 4):
  - Cylinder transition lemma: `envPush_cyl_eq_sum`, `lemma_e_pq_1`–`lemma_e_pq_4`.
  - Symmetry preservation: `IsSymmetricEnvMeasure`, `lemma_suffice`.

## Formalization Notes

- In `mainTCS.tex` (Section 4), the third case of the cylinder transition lemma (`f_3`) wrote
  `∏_{t=1}^k` over unshifted indices `(a_{2t-1}, a_{2t})` and swapped `(a_{2k+1}, a_{2k})` in the
  final factor, and the fourth case (`f_4`) wrote unshifted `(a_{2t-1}, a_{2t})` in the product
  and omitted the final site `b_{2k-1}`; `lemmaEPQ_f3` and `lemmaEPQ_f4` use the corrected index
  shifts and product limits, verified by `erratum_lemma_e_pq_3_counterexample` and
  `erratum_lemma_e_pq_4_counterexample`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2212_01753

/-! ### General One-Step Cylinder Transition Formula -/

section CylinderTransitions

private lemma cyl_eq_pi_local (i : ℤ) {k : ℕ} (w : Fin k → EnvSymbol) :
    cyl i w = (intervalFinset i k : Set ℤ).pi
      (fun x ↦ if hx : ∃ j : Fin k, x = i + j.1 then {w hx.choose} else Set.univ) := by
  classical
  ext η
  simp only [mem_cyl_iff, Set.mem_pi, Finset.mem_coe, mem_intervalFinset_iff]
  constructor
  · rintro h x ⟨j, rfl⟩
    have hex : ∃ j' : Fin k, i + (j : ℤ) = i + (j' : ℤ) := ⟨j, rfl⟩
    rw [dite_eq_left hex, Set.mem_singleton_iff]
    have hjeq : hex.choose = j := Fin.ext (by have := hex.choose_spec; omega)
    rw [hjeq]
    exact h j
  · intro h j
    have hex : ∃ j' : Fin k, i + (j : ℤ) = i + (j' : ℤ) := ⟨j, rfl⟩
    have h1 := h (i + j.1) hex
    rw [dite_eq_left hex, Set.mem_singleton_iff] at h1
    have hjeq : hex.choose = j := Fin.ext (by have := hex.choose_spec; omega)
    rwa [hjeq] at h1

private lemma envKernel_cyl_eq_prod_local {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (η : ℤ → EnvSymbol) (i : ℤ) {k : ℕ} (w : Fin k → EnvSymbol) :
    envKernel p q hp hq hpq η (cyl i w) =
      ∏ j : Fin k, ENNReal.ofReal
        (envRule p q (η (nbrPair (i + j.1)).1) (η (nbrPair (i + j.1)).2) (w j)) := by
  classical
  rw [cyl_eq_pi_local, envKernel_apply_pi]
  have heq : (∏ x ∈ intervalFinset i k,
      (envSitePMF p q hp hq hpq (η (nbrPair x).1) (η (nbrPair x).2)).toMeasure
        (if hx : ∃ j : Fin k, x = i + j.1 then {w hx.choose} else Set.univ)) =
      ∏ x ∈ intervalFinset i k,
        if hx : ∃ j : Fin k, x = i + j.1 then
          ENNReal.ofReal (envRule p q (η (nbrPair x).1) (η (nbrPair x).2) (w hx.choose))
        else 1 := by
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    split_ifs with hx
    · rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.of_discrete), envSitePMF_apply]
    · rw [measure_univ]
  rw [heq]
  refine (Finset.prod_bij (fun (j : Fin k) (_ : j ∈ Finset.univ) ↦ i + j.1)
    (fun (j : Fin k) _ ↦ (mem_intervalFinset_iff i k _).2 ⟨j, rfl⟩)
    (fun (j₁ : Fin k) _ (j₂ : Fin k) _ h ↦ Fin.ext (by omega))
    (fun x hx ↦ by
      obtain ⟨j, rfl⟩ := (mem_intervalFinset_iff i k x).1 hx
      exact ⟨j, Finset.mem_univ j, rfl⟩)
    (fun (j : Fin k) _ ↦ ?_)).symm
  have hex : ∃ j' : Fin k, i + (j.1 : ℤ) = i + (j'.1 : ℤ) := ⟨j, rfl⟩
  change _ = if hx : ∃ j' : Fin k, i + (j.1 : ℤ) = i + (j'.1 : ℤ) then
    ENNReal.ofReal (envRule p q (η (nbrPair (i + j.1)).1) (η (nbrPair (i + j.1)).2) (w hx.choose))
    else 1
  rw [dite_eq_left hex, show hex.choose = j from Fin.ext (by have := hex.choose_spec; omega)]

private lemma pairwiseDisjoint_cyl (i₀ : ℤ) (k₀ : ℕ) :
    ((Finset.univ : Finset (Fin k₀ → EnvSymbol)) : Set (Fin k₀ → EnvSymbol)).PairwiseDisjoint
      (cyl i₀) := by
  intro a₁ _ a₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro η h1 h2
  exact hne (funext fun j ↦ (h1 j).symm.trans (h2 j))

private lemma iUnion_cyl_eq_univ (i₀ : ℤ) (k₀ : ℕ) :
    (⋃ a : Fin k₀ → EnvSymbol, cyl i₀ a) = Set.univ := by
  ext η
  simp only [Set.mem_iUnion, mem_cyl_iff, Set.mem_univ, iff_true]
  exact ⟨fun j ↦ η (i₀ + j.1), fun _ ↦ rfl⟩

private lemma prod_ofReal_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, ENNReal.ofReal (f i)) = ENNReal.ofReal (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ENNReal.ofReal_mul (hf a (Finset.mem_insert_self a s))]

/-- Index-parametrized one-step cylinder transition formula for `Ê_{p,q}`: given explicit
index maps `idx₁ idx₂ : Fin k → Fin k₀` tracking `(nbrPair (i + j)).1 - i₀` and
`(nbrPair (i + j)).2 - i₀`, expresses `(Ê_{p,q} μ)(cyl i b)` as a sum over `Fin k₀ → EnvSymbol`. -/
theorem envPush_cyl_eq_sum_idx {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (μ : ProbabilityMeasure (ℤ → EnvSymbol)) (i : ℤ) {k : ℕ} (b : Fin k → EnvSymbol)
    (i₀ : ℤ) (k₀ : ℕ) (idx₁ idx₂ : Fin k → Fin k₀)
    (hidx₁ : ∀ j : Fin k, i₀ + (idx₁ j).1 = (nbrPair (i + j.1)).1)
    (hidx₂ : ∀ j : Fin k, i₀ + (idx₂ j).1 = (nbrPair (i + j.1)).2) :
    ((kernelPush (envKernel p q hp hq hpq) μ : Measure (ℤ → EnvSymbol)) (cyl i b)).toReal =
      ∑ a : Fin k₀ → EnvSymbol,
        (∏ j : Fin k, envRule p q (a (idx₁ j)) (a (idx₂ j)) (b j)) *
        ((μ : Measure (ℤ → EnvSymbol)) (cyl i₀ a)).toReal := by
  classical
  let W : (Fin k₀ → EnvSymbol) → ℝ := fun a ↦
    ∏ j : Fin k, envRule p q (a (idx₁ j)) (a (idx₂ j)) (b j)
  have hW_nonneg : ∀ a, 0 ≤ W a := fun a ↦
    Finset.prod_nonneg fun j _ ↦ envRule_nonneg hp hq hpq _ _ _
  have hker_eq : ∀ a : Fin k₀ → EnvSymbol, ∀ η ∈ cyl i₀ a,
      envKernel p q hp hq hpq η (cyl i b) = ENNReal.ofReal (W a) := by
    intro a η hη
    rw [envKernel_cyl_eq_prod_local hp hq hpq η i b]
    have hcoord : ∀ j : Fin k,
        envRule p q (η (nbrPair (i + j.1)).1) (η (nbrPair (i + j.1)).2) (b j) =
        envRule p q (a (idx₁ j)) (a (idx₂ j)) (b j) := by
      intro j
      have h1 := hη (idx₁ j); have h2 := hη (idx₂ j)
      rw [hidx₁ j] at h1; rw [hidx₂ j] at h2; rw [h1, h2]
    simp_rw [hcoord]
    exact prod_ofReal_nonneg Finset.univ _ fun j _ ↦ envRule_nonneg hp hq hpq _ _ _
  have hmeas_eq : (kernelPush (envKernel p q hp hq hpq) μ : Measure (ℤ → EnvSymbol)) (cyl i b) =
      ∑ a : Fin k₀ → EnvSymbol,
        ENNReal.ofReal (W a) * (μ : Measure (ℤ → EnvSymbol)) (cyl i₀ a) := by
    rw [coe_kernelPush, Measure.bind_apply (measurableSet_cyl i b) (Kernel.aemeasurable _)]
    have huniv : (Set.univ : Set (ℤ → EnvSymbol)) =
        ⋃ a ∈ (Finset.univ : Finset (Fin k₀ → EnvSymbol)), cyl i₀ a := by
      simpa using (iUnion_cyl_eq_univ i₀ k₀).symm
    rw [← setLIntegral_univ, huniv,
      lintegral_biUnion_finset (pairwiseDisjoint_cyl i₀ k₀) (fun a _ ↦ measurableSet_cyl i₀ a)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [setLIntegral_congr_fun (measurableSet_cyl i₀ a) (hker_eq a), lintegral_const,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  rw [hmeas_eq, ENNReal.toReal_sum
    (fun _ _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hW_nonneg a)]

/-- General one-step cylinder transition formula for `Ê_{p,q}`: for any contiguous cylinder
`cyl i b` whose neighbour coordinates `(nbrPair (i + j)).1, (nbrPair (i + j)).2` all lie in
`[i₀, i₀ + k₀)`, the one-step probability `(Ê_{p,q} μ)(cyl i b)` is the sum over all blocks
`a : Fin k₀ → EnvSymbol` of the product of local transition probabilities times `μ(cyl i₀ a)`. -/
theorem envPush_cyl_eq_sum {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (μ : ProbabilityMeasure (ℤ → EnvSymbol)) (i : ℤ) {k : ℕ} (b : Fin k → EnvSymbol)
    (i₀ : ℤ) (k₀ : ℕ)
    (hcov₁ : ∀ j : Fin k, i₀ ≤ (nbrPair (i + j.1)).1 ∧ (nbrPair (i + j.1)).1 < i₀ + k₀)
    (hcov₂ : ∀ j : Fin k, i₀ ≤ (nbrPair (i + j.1)).2 ∧ (nbrPair (i + j.1)).2 < i₀ + k₀) :
    ((kernelPush (envKernel p q hp hq hpq) μ : Measure (ℤ → EnvSymbol)) (cyl i b)).toReal =
      ∑ a : Fin k₀ → EnvSymbol,
        (∏ j : Fin k, envRule p q
          (a ⟨((nbrPair (i + j.1)).1 - i₀).toNat, by have := hcov₁ j; omega⟩)
          (a ⟨((nbrPair (i + j.1)).2 - i₀).toNat, by have := hcov₂ j; omega⟩)
          (b j)) *
        ((μ : Measure (ℤ → EnvSymbol)) (cyl i₀ a)).toReal :=
  envPush_cyl_eq_sum_idx hp hq hpq μ i b i₀ k₀
    (fun j ↦ ⟨((nbrPair (i + j.1)).1 - i₀).toNat, by have := hcov₁ j; omega⟩)
    (fun j ↦ ⟨((nbrPair (i + j.1)).2 - i₀).toNat, by have := hcov₂ j; omega⟩)
    (fun j ↦ by have := hcov₁ j; dsimp; omega)
    (fun j ↦ by have := hcov₂ j; dsimp; omega)

/-- Transition kernel weight `f₁` for an odd starting index `i` and an even-length target
cylinder `b : Fin (2 * k) → EnvSymbol`, summed over `a : Fin (2 * k) → EnvSymbol` at `i + 1`. -/
def lemmaEPQ_f1 (p q : ℝ) (k : ℕ) (a b : Fin (2 * k) → EnvSymbol) : ℝ :=
  ∏ t : Fin k,
    envRule p q (a ⟨2 * t.1, by omega⟩) (a ⟨2 * t.1 + 1, by omega⟩) (b ⟨2 * t.1, by omega⟩) *
    envRule p q (a ⟨2 * t.1, by omega⟩) (a ⟨2 * t.1 + 1, by omega⟩) (b ⟨2 * t.1 + 1, by omega⟩)

/-- Transition kernel weight `f₂` for an odd starting index `i` and an odd-length target
cylinder `b : Fin (2 * k - 1) → EnvSymbol` (`k ≥ 1`), summed over `a : Fin (2 * k) → EnvSymbol`
at `i + 1`. -/
def lemmaEPQ_f2 (p q : ℝ) (k : ℕ) (hk : 1 ≤ k) (a : Fin (2 * k) → EnvSymbol)
    (b : Fin (2 * k - 1) → EnvSymbol) : ℝ :=
  (∏ t : Fin (k - 1),
    envRule p q (a ⟨2 * t.1, by omega⟩) (a ⟨2 * t.1 + 1, by omega⟩) (b ⟨2 * t.1, by omega⟩) *
    envRule p q (a ⟨2 * t.1, by omega⟩) (a ⟨2 * t.1 + 1, by omega⟩) (b ⟨2 * t.1 + 1, by omega⟩)) *
  envRule p q (a ⟨2 * (k - 1), by omega⟩) (a ⟨2 * (k - 1) + 1, by omega⟩)
    (b ⟨2 * (k - 1), by omega⟩)

/-- Transition kernel weight `f₃` for an even starting index `i` and an even-length target
cylinder `b : Fin (2 * k) → EnvSymbol` (`k ≥ 1`), summed over `a : Fin (2 * k + 2) → EnvSymbol`
at `i`. -/
def lemmaEPQ_f3 (p q : ℝ) (k : ℕ) (hk : 1 ≤ k) (a : Fin (2 * k + 2) → EnvSymbol)
    (b : Fin (2 * k) → EnvSymbol) : ℝ :=
  envRule p q (a ⟨0, by omega⟩) (a ⟨1, by omega⟩) (b ⟨0, by omega⟩) *
  (∏ t : Fin (k - 1),
    envRule p q (a ⟨2 * t.1 + 2, by omega⟩) (a ⟨2 * t.1 + 3, by omega⟩)
      (b ⟨2 * t.1 + 1, by omega⟩) *
    envRule p q (a ⟨2 * t.1 + 2, by omega⟩) (a ⟨2 * t.1 + 3, by omega⟩)
      (b ⟨2 * t.1 + 2, by omega⟩)) *
  envRule p q (a ⟨2 * k, by omega⟩) (a ⟨2 * k + 1, by omega⟩) (b ⟨2 * k - 1, by omega⟩)

/-- Transition kernel weight `f₄` for an even starting index `i` and an odd-length target
cylinder `b : Fin (2 * k - 1) → EnvSymbol` (`k ≥ 1`), summed over `a : Fin (2 * k) → EnvSymbol`
at `i`. -/
def lemmaEPQ_f4 (p q : ℝ) (k : ℕ) (hk : 1 ≤ k) (a : Fin (2 * k) → EnvSymbol)
    (b : Fin (2 * k - 1) → EnvSymbol) : ℝ :=
  envRule p q (a ⟨0, by omega⟩) (a ⟨1, by omega⟩) (b ⟨0, by omega⟩) *
  ∏ t : Fin (k - 1),
    envRule p q (a ⟨2 * t.1 + 2, by omega⟩) (a ⟨2 * t.1 + 3, by omega⟩)
      (b ⟨2 * t.1 + 1, by omega⟩) *
    envRule p q (a ⟨2 * t.1 + 2, by omega⟩) (a ⟨2 * t.1 + 3, by omega⟩)
      (b ⟨2 * t.1 + 2, by omega⟩)

private lemma prod_fin_two_mul {M : Type*} [CommMonoid M] (k : ℕ) (g : Fin (2 * k) → M) :
    (∏ j : Fin (2 * k), g j) =
      ∏ t : Fin k, g ⟨2 * t.1, by omega⟩ * g ⟨2 * t.1 + 1, by omega⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    let g' : Fin (2 * k + 1 + 1) → M := fun j ↦ g ⟨j.1, by omega⟩
    have hbij : (∏ j : Fin (2 * (k + 1)), g j) = ∏ j : Fin (2 * k + 1 + 1), g' j :=
      Finset.prod_bij (fun j _ ↦ ⟨j.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    rw [hbij, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc,
      ih (fun j ↦ g' j.castSucc.castSucc), mul_assoc]
    conv_rhs => rw [Fin.prod_univ_castSucc]
    rfl

private lemma nbrPair_odd_add {i : ℤ} (hodd : ¬ Even i) (m : ℕ) :
    nbrPair (i + m) = (i + 1 + 2 * ((m / 2 : ℕ) : ℤ), i + 1 + 2 * ((m / 2 : ℕ) : ℤ) + 1) := by
  obtain ⟨r, rfl⟩ := Int.not_even_iff_odd.1 hodd
  rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have hodd' : ¬ Even (2 * r + 1 + ((t + t : ℕ) : ℤ)) := by
      rw [Int.not_even_iff_odd]; exact ⟨r + t, by push_cast; ring⟩
    rw [nbrPair_odd hodd', show (t + t) / 2 = t by omega]
    exact Prod.ext (by push_cast; ring) (by push_cast; ring)
  · have hev' : Even (2 * r + 1 + ((2 * t + 1 : ℕ) : ℤ)) := ⟨r + t + 1, by push_cast; ring⟩
    rw [nbrPair_even hev', show (2 * t + 1) / 2 = t by omega]
    exact Prod.ext (by push_cast; ring) (by push_cast; ring)

private lemma nbrPair_even_add {i : ℤ} (hev : Even i) (m : ℕ) :
    nbrPair (i + m) =
      if m = 0 then (i, i + 1)
      else (i + 2 * (((m - 1) / 2 + 1 : ℕ) : ℤ),
        i + 2 * (((m - 1) / 2 + 1 : ℕ) : ℤ) + 1) := by
  obtain ⟨r, rfl⟩ := hev
  rcases m with _ | m
  · rw [ite_eq_left rfl, Int.ofNat_zero, add_zero, nbrPair_even ⟨r, rfl⟩]
  · rw [ite_eq_right (Nat.succ_ne_zero m)]
    rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have hodd' : ¬ Even (r + r + ((t + t + 1 : ℕ) : ℤ)) := by
        rw [Int.not_even_iff_odd]; exact ⟨r + t, by push_cast; ring⟩
      rw [nbrPair_odd hodd', show (t + t + 1 - 1) / 2 + 1 = t + 1 by omega]
      exact Prod.ext (by push_cast; ring) (by push_cast; ring)
    · have hev' : Even (r + r + ((2 * t + 1 + 1 : ℕ) : ℤ)) := ⟨r + t + 1, by push_cast; ring⟩
      rw [nbrPair_even hev', show (2 * t + 1 + 1 - 1) / 2 + 1 = t + 1 by omega]
      exact Prod.ext (by push_cast; ring) (by push_cast; ring)

/-- One-step cylinder transition formula (case 1): odd starting index `i` and even length
`2 * k`. -/
theorem lemma_e_pq_1 {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (μ : ProbabilityMeasure (ℤ → EnvSymbol)) {i : ℤ} (hodd : ¬ Even i)
    (k : ℕ) (b : Fin (2 * k) → EnvSymbol) :
    ((kernelPush (envKernel p q hp hq hpq) μ : Measure (ℤ → EnvSymbol)) (cyl i b)).toReal =
      ∑ a : Fin (2 * k) → EnvSymbol,
        lemmaEPQ_f1 p q k a b * ((μ : Measure (ℤ → EnvSymbol)) (cyl (i + 1) a)).toReal := by
  let idx₁ : Fin (2 * k) → Fin (2 * k) := fun j ↦ ⟨2 * (j.1 / 2), by omega⟩
  let idx₂ : Fin (2 * k) → Fin (2 * k) := fun j ↦ ⟨2 * (j.1 / 2) + 1, by omega⟩
  have hidx₁ : ∀ j : Fin (2 * k), i + 1 + (idx₁ j).1 = (nbrPair (i + j.1)).1 := by
    intro j; rw [nbrPair_odd_add hodd j.1]; rfl
  have hidx₂ : ∀ j : Fin (2 * k), i + 1 + (idx₂ j).1 = (nbrPair (i + j.1)).2 := by
    intro j; rw [nbrPair_odd_add hodd j.1]; dsimp [idx₂]; ring
  rw [envPush_cyl_eq_sum_idx hp hq hpq μ i b (i + 1) (2 * k) idx₁ idx₂ hidx₁ hidx₂]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  rw [prod_fin_two_mul]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  simp only [idx₁, idx₂, show 2 * ((2 * t.1) / 2) = 2 * t.1 by omega,
    show 2 * ((2 * t.1 + 1) / 2) = 2 * t.1 by omega]

/-- One-step cylinder transition formula (case 2): odd starting index `i` and odd length
`2 * k - 1` (`k ≥ 1`). -/
theorem lemma_e_pq_2 {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (μ : ProbabilityMeasure (ℤ → EnvSymbol)) {i : ℤ} (hodd : ¬ Even i)
    (k : ℕ) (hk : 1 ≤ k) (b : Fin (2 * k - 1) → EnvSymbol) :
    ((kernelPush (envKernel p q hp hq hpq) μ : Measure (ℤ → EnvSymbol)) (cyl i b)).toReal =
      ∑ a : Fin (2 * k) → EnvSymbol,
        lemmaEPQ_f2 p q k hk a b * ((μ : Measure (ℤ → EnvSymbol)) (cyl (i + 1) a)).toReal := by
  let idx₁ : Fin (2 * k - 1) → Fin (2 * k) := fun j ↦ ⟨2 * (j.1 / 2), by omega⟩
  let idx₂ : Fin (2 * k - 1) → Fin (2 * k) := fun j ↦ ⟨2 * (j.1 / 2) + 1, by omega⟩
  have hidx₁ : ∀ j : Fin (2 * k - 1), i + 1 + (idx₁ j).1 = (nbrPair (i + j.1)).1 := by
    intro j; rw [nbrPair_odd_add hodd j.1]; rfl
  have hidx₂ : ∀ j : Fin (2 * k - 1), i + 1 + (idx₂ j).1 = (nbrPair (i + j.1)).2 := by
    intro j; rw [nbrPair_odd_add hodd j.1]; dsimp [idx₂]; ring
  rw [envPush_cyl_eq_sum_idx hp hq hpq μ i b (i + 1) (2 * k) idx₁ idx₂ hidx₁ hidx₂]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  let g : Fin (2 * (k - 1) + 1) → ℝ := fun j ↦
    envRule p q (a (idx₁ ⟨j.1, by omega⟩)) (a (idx₂ ⟨j.1, by omega⟩)) (b ⟨j.1, by omega⟩)
  have hbij : (∏ j : Fin (2 * k - 1), envRule p q (a (idx₁ j)) (a (idx₂ j)) (b j)) =
      ∏ j : Fin (2 * (k - 1) + 1), g j :=
    Finset.prod_bij (fun (j : Fin (2 * k - 1)) _ ↦ ⟨j.1, by omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  rw [hbij, Fin.prod_univ_castSucc, prod_fin_two_mul, lemmaEPQ_f2]
  congr 1
  · refine Finset.prod_congr rfl fun t _ ↦ ?_
    simp only [g, Fin.val_castSucc, idx₁, idx₂, show 2 * ((2 * t.1) / 2) = 2 * t.1 by omega,
      show 2 * ((2 * t.1 + 1) / 2) = 2 * t.1 by omega]
  · simp only [g, Fin.val_last, idx₁, idx₂,
      show 2 * ((2 * (k - 1)) / 2) = 2 * (k - 1) by omega]

private lemma even_idx_pair_simplify {k₀ k : ℕ} (hk₀ : k < k₀) (a : Fin k₀ → EnvSymbol)
    (b : Fin k → EnvSymbol) (p q : ℝ)
    (idx₁ idx₂ : Fin k → Fin k₀)
    (h1 : ∀ m : Fin k, m.1 ≠ 0 → (idx₁ m).1 = 2 * ((m.1 - 1) / 2 + 1))
    (h2 : ∀ m : Fin k, m.1 ≠ 0 → (idx₂ m).1 = 2 * ((m.1 - 1) / 2 + 1) + 1)
    (t : ℕ) (ht : 2 * t + 2 < k) :
    envRule p q (a (idx₁ ⟨2 * t + 1, by omega⟩)) (a (idx₂ ⟨2 * t + 1, by omega⟩))
        (b ⟨2 * t + 1, by omega⟩) *
      envRule p q (a (idx₁ ⟨2 * t + 1 + 1, by omega⟩)) (a (idx₂ ⟨2 * t + 1 + 1, by omega⟩))
        (b ⟨2 * t + 1 + 1, by omega⟩) =
      envRule p q (a ⟨2 * t + 2, by omega⟩) (a ⟨2 * t + 3, by omega⟩)
        (b ⟨2 * t + 1, by omega⟩) *
      envRule p q (a ⟨2 * t + 2, by omega⟩) (a ⟨2 * t + 3, by omega⟩)
        (b ⟨2 * t + 2, by omega⟩) := by
  have hn1 : (⟨2 * t + 1, by omega⟩ : Fin k).1 ≠ 0 := by dsimp; omega
  have hn2 : (⟨2 * t + 1 + 1, by omega⟩ : Fin k).1 ≠ 0 := by dsimp; omega
  have e1 : idx₁ ⟨2 * t + 1, by omega⟩ = ⟨2 * t + 2, by omega⟩ :=
    Fin.ext (by rw [h1 ⟨2 * t + 1, by omega⟩ hn1]; dsimp; omega)
  have e2 : idx₂ ⟨2 * t + 1, by omega⟩ = ⟨2 * t + 3, by omega⟩ :=
    Fin.ext (by rw [h2 ⟨2 * t + 1, by omega⟩ hn1]; dsimp; omega)
  have e3 : idx₁ ⟨2 * t + 1 + 1, by omega⟩ = ⟨2 * t + 2, by omega⟩ :=
    Fin.ext (by rw [h1 ⟨2 * t + 1 + 1, by omega⟩ hn2]; dsimp; omega)
  have e4 : idx₂ ⟨2 * t + 1 + 1, by omega⟩ = ⟨2 * t + 3, by omega⟩ :=
    Fin.ext (by rw [h2 ⟨2 * t + 1 + 1, by omega⟩ hn2]; dsimp; omega)
  have eb : (⟨2 * t + 1 + 1, by omega⟩ : Fin k) = ⟨2 * t + 2, by omega⟩ :=
    Fin.ext (by dsimp)
  rw [e1, e2, e3, e4, eb]

/-- One-step cylinder transition formula (case 3): even starting index `i` and even length `2 * k`
(`k ≥ 1`). -/
theorem lemma_e_pq_3 {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (μ : ProbabilityMeasure (ℤ → EnvSymbol)) {i : ℤ} (hev : Even i)
    (k : ℕ) (hk : 1 ≤ k) (b : Fin (2 * k) → EnvSymbol) :
    ((kernelPush (envKernel p q hp hq hpq) μ : Measure (ℤ → EnvSymbol)) (cyl i b)).toReal =
      ∑ a : Fin (2 * k + 2) → EnvSymbol,
        lemmaEPQ_f3 p q k hk a b * ((μ : Measure (ℤ → EnvSymbol)) (cyl i a)).toReal := by
  let idx₁ : Fin (2 * k) → Fin (2 * k + 2) := fun j ↦
    ⟨if j.1 = 0 then 0 else 2 * ((j.1 - 1) / 2 + 1), by split_ifs <;> omega⟩
  let idx₂ : Fin (2 * k) → Fin (2 * k + 2) := fun j ↦
    ⟨if j.1 = 0 then 1 else 2 * ((j.1 - 1) / 2 + 1) + 1, by split_ifs <;> omega⟩
  have hidx₁ : ∀ j : Fin (2 * k), i + (idx₁ j).1 = (nbrPair (i + j.1)).1 := fun j ↦ by
    rw [nbrPair_even_add hev j.1]; by_cases hj : j.1 = 0 <;> simp [idx₁, hj]
  have hidx₂ : ∀ j : Fin (2 * k), i + (idx₂ j).1 = (nbrPair (i + j.1)).2 := fun j ↦ by
    rw [nbrPair_even_add hev j.1]
    by_cases hj : j.1 = 0
    · simp [idx₂, hj]
    · simp only [hj, ↓reduceIte, idx₂]; push_cast; ring
  rw [envPush_cyl_eq_sum_idx hp hq hpq μ i b i (2 * k + 2) idx₁ idx₂ hidx₁ hidx₂]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  let g : Fin ((2 * (k - 1) + 1) + 1) → ℝ := fun j ↦
    envRule p q (a (idx₁ ⟨j.1, by omega⟩)) (a (idx₂ ⟨j.1, by omega⟩)) (b ⟨j.1, by omega⟩)
  have hbij : (∏ j : Fin (2 * k), envRule p q (a (idx₁ j)) (a (idx₂ j)) (b j)) =
      ∏ j : Fin ((2 * (k - 1) + 1) + 1), g j :=
    Finset.prod_bij (fun (j : Fin (2 * k)) _ ↦ ⟨j.1, by omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  rw [hbij, Fin.prod_univ_succ, Fin.prod_univ_castSucc, ← mul_assoc, prod_fin_two_mul, lemmaEPQ_f3]
  have hlast_ne : 2 * k - 1 ≠ 0 := by omega
  have elast1 : (if 2 * k - 1 = 0 then 0 else 2 * ((2 * k - 1 - 1) / 2 + 1)) = 2 * k := by
    rw [ite_eq_right hlast_ne]; omega
  have elast2 : (if 2 * k - 1 = 0 then 1 else 2 * ((2 * k - 1 - 1) / 2 + 1) + 1) =
      2 * k + 1 := by rw [ite_eq_right hlast_ne]; omega
  simp only [g, Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last,
    idx₁, idx₂, ↓reduceIte, show 2 * (k - 1) + 1 = 2 * k - 1 by omega, elast1, elast2]
  congr 2
  refine Finset.prod_congr rfl fun t _ ↦
    even_idx_pair_simplify (by omega : 2 * k < 2 * k + 2) a b p q idx₁ idx₂
      (fun m hm ↦ by dsimp [idx₁]; rw [ite_eq_right hm])
      (fun m hm ↦ by dsimp [idx₂]; rw [ite_eq_right hm]) t.1 (by omega)

/-- One-step cylinder transition formula (case 4): even starting index `i` and odd length
`2 * k - 1` (`k ≥ 1`). -/
theorem lemma_e_pq_4 {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (μ : ProbabilityMeasure (ℤ → EnvSymbol)) {i : ℤ} (hev : Even i)
    (k : ℕ) (hk : 1 ≤ k) (b : Fin (2 * k - 1) → EnvSymbol) :
    ((kernelPush (envKernel p q hp hq hpq) μ : Measure (ℤ → EnvSymbol)) (cyl i b)).toReal =
      ∑ a : Fin (2 * k) → EnvSymbol,
        lemmaEPQ_f4 p q k hk a b * ((μ : Measure (ℤ → EnvSymbol)) (cyl i a)).toReal := by
  let idx₁ : Fin (2 * k - 1) → Fin (2 * k) := fun j ↦
    ⟨if j.1 = 0 then 0 else 2 * ((j.1 - 1) / 2 + 1), by split_ifs <;> omega⟩
  let idx₂ : Fin (2 * k - 1) → Fin (2 * k) := fun j ↦
    ⟨if j.1 = 0 then 1 else 2 * ((j.1 - 1) / 2 + 1) + 1, by split_ifs <;> omega⟩
  have hidx₁ : ∀ j : Fin (2 * k - 1), i + (idx₁ j).1 = (nbrPair (i + j.1)).1 := fun j ↦ by
    rw [nbrPair_even_add hev j.1]; by_cases hj : j.1 = 0 <;> simp [idx₁, hj]
  have hidx₂ : ∀ j : Fin (2 * k - 1), i + (idx₂ j).1 = (nbrPair (i + j.1)).2 := fun j ↦ by
    rw [nbrPair_even_add hev j.1]
    by_cases hj : j.1 = 0
    · simp [idx₂, hj]
    · simp only [hj, ↓reduceIte, idx₂]; push_cast; ring
  rw [envPush_cyl_eq_sum_idx hp hq hpq μ i b i (2 * k) idx₁ idx₂ hidx₁ hidx₂]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  let g : Fin (2 * (k - 1) + 1) → ℝ := fun j ↦
    envRule p q (a (idx₁ ⟨j.1, by omega⟩)) (a (idx₂ ⟨j.1, by omega⟩)) (b ⟨j.1, by omega⟩)
  have hbij : (∏ j : Fin (2 * k - 1), envRule p q (a (idx₁ j)) (a (idx₂ j)) (b j)) =
      ∏ j : Fin (2 * (k - 1) + 1), g j :=
    Finset.prod_bij (fun (j : Fin (2 * k - 1)) _ ↦ ⟨j.1, by omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  rw [hbij, Fin.prod_univ_succ, prod_fin_two_mul, lemmaEPQ_f4]
  simp only [g, Fin.val_zero, Fin.val_succ, idx₁, idx₂, ↓reduceIte]
  congr 1
  refine Finset.prod_congr rfl fun t _ ↦
    even_idx_pair_simplify (by omega : 2 * k - 1 < 2 * k) a b p q idx₁ idx₂
      (fun m hm ↦ by dsimp [idx₁]; rw [ite_eq_right hm])
      (fun m hm ↦ by dsimp [idx₂]; rw [ite_eq_right hm]) t.1 (by omega)

/-- Dirac probability measure concentrated on configuration `η : ℤ → EnvSymbol`. -/
noncomputable def diracEnvPM (η : ℤ → EnvSymbol) : ProbabilityMeasure (ℤ → EnvSymbol) :=
  ⟨Measure.dirac η, Measure.dirac.isProbabilityMeasure⟩

@[simp]
theorem coe_diracEnvPM (η : ℤ → EnvSymbol) :
    (diracEnvPM η : Measure (ℤ → EnvSymbol)) = Measure.dirac η := rfl

private lemma diracEnvPM_const_cyl_toReal (c : EnvSymbol) (i : ℤ) {k : ℕ}
    (b : Fin k → EnvSymbol) :
    ((diracEnvPM (fun _ ↦ c) : Measure (ℤ → EnvSymbol)) (cyl i b)).toReal =
      if b = (fun _ ↦ c) then 1 else 0 := by
  classical
  rw [coe_diracEnvPM, Measure.dirac_apply' _ (measurableSet_cyl i b)]
  split_ifs with h
  · subst h
    have hmem : (fun _ : ℤ ↦ c) ∈ cyl i (fun _ : Fin k ↦ c) := fun _ ↦ rfl
    rw [Set.indicator_of_mem hmem]
    simp
  · rw [Set.indicator_of_notMem (fun hm ↦ h (funext fun j ↦ (hm j).symm))]
    simp

/-- Explicit counterexample to the unshifted and swapped `f₃` formula: for
`p = q = 1/4`, `μ = δ_{1^ℤ}`, `i = 0`, `k = 1`, and `b = (0, 0)`, the true transition
probability is `9/16`, whereas the unshifted formula evaluates to `81/256`. -/
theorem erratum_lemma_e_pq_3_counterexample :
    let p : ℝ := 1 / 4
    let q : ℝ := 1 / 4
    let hp : 0 ≤ p := by norm_num
    let hq : 0 ≤ q := by norm_num
    let hpq : p + q ≤ 1 := by norm_num
    let μ : ProbabilityMeasure (ℤ → EnvSymbol) := diracEnvPM (fun _ ↦ EnvSymbol.one)
    let b : Fin 2 → EnvSymbol := fun _ ↦ EnvSymbol.zero
    let f3Source : (Fin 4 → EnvSymbol) → (Fin 2 → EnvSymbol) → ℝ := fun a b' ↦
      envRule p q (a 0) (a 1) (b' 0) *
        (envRule p q (a 0) (a 1) (b' 0) * envRule p q (a 0) (a 1) (b' 1)) *
        envRule p q (a 2) (a 1) (b' 1)
    ((kernelPush (envKernel p q hp hq hpq) μ : Measure (ℤ → EnvSymbol)) (cyl 0 b)).toReal =
      9 / 16 ∧
    (∑ a : Fin 4 → EnvSymbol,
      f3Source a b * ((μ : Measure (ℤ → EnvSymbol)) (cyl 0 a)).toReal) = 81 / 256 ∧
    (81 / 256 : ℝ) ≠ 9 / 16 := by
  intro p q hp hq hpq μ b f3Source
  refine ⟨?_, ?_, by norm_num⟩
  · rw [lemma_e_pq_3 hp hq hpq μ (by decide : Even (0 : ℤ)) 1 le_rfl b]
    simp only [μ, diracEnvPM_const_cyl_toReal, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, lemmaEPQ_f3, envRule_def, p, q, b]
    norm_num
  · simp only [μ, diracEnvPM_const_cyl_toReal, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, f3Source, envRule_def, p, q, b]
    norm_num

/-- Explicit counterexample to the unshifted `f₄` formula: for `p = q = 1/4`,
`μ = δ_{1^ℤ}`, `i = 0`, `k = 2`, and `b = (0, 0, 1)`, the true transition probability is
`9/64`, whereas the unshifted formula repeating `(a₁, a₂)` and `b₁` evaluates to `27/64`. -/
theorem erratum_lemma_e_pq_4_counterexample :
    let p : ℝ := 1 / 4
    let q : ℝ := 1 / 4
    let hp : 0 ≤ p := by norm_num
    let hq : 0 ≤ q := by norm_num
    let hpq : p + q ≤ 1 := by norm_num
    let μ : ProbabilityMeasure (ℤ → EnvSymbol) := diracEnvPM (fun _ ↦ EnvSymbol.one)
    let b : Fin 3 → EnvSymbol := ![EnvSymbol.zero, EnvSymbol.zero, EnvSymbol.one]
    let f4Source : (Fin 4 → EnvSymbol) → (Fin 3 → EnvSymbol) → ℝ := fun a b' ↦
      envRule p q (a 0) (a 1) (b' 0) *
        (envRule p q (a 0) (a 1) (b' 0) * envRule p q (a 0) (a 1) (b' 1))
    ((kernelPush (envKernel p q hp hq hpq) μ : Measure (ℤ → EnvSymbol)) (cyl 0 b)).toReal =
      9 / 64 ∧
    (∑ a : Fin 4 → EnvSymbol,
      f4Source a b * ((μ : Measure (ℤ → EnvSymbol)) (cyl 0 a)).toReal) = 27 / 64 ∧
    (27 / 64 : ℝ) ≠ 9 / 64 := by
  intro p q hp hq hpq μ b f4Source
  refine ⟨?_, ?_, by norm_num⟩
  · rw [lemma_e_pq_4 hp hq hpq μ (by decide : Even (0 : ℤ)) 2 (by omega) b]
    simp only [μ, diracEnvPM_const_cyl_toReal, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, lemmaEPQ_f4, envRule_def, p, q, b]
    norm_num
  · simp only [μ, diracEnvPM_const_cyl_toReal, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, f4Source, envRule_def, p, q, b]
    norm_num

end CylinderTransitions

/-! ### Symmetry Conditions and Invariance Under `Ê_{p,q}` -/

section Symmetries

/-- Reversal of an even-length word `b : Fin (2 * k) → EnvSymbol`. -/
def revEvenBlock {k : ℕ} (b : Fin (2 * k) → EnvSymbol) : Fin (2 * k) → EnvSymbol :=
  fun j ↦ b ⟨2 * k - 1 - j.1, by omega⟩

/-- Reversal of an odd-length word `b : Fin (2 * k + 1) → EnvSymbol`. -/
def revOddBlock {k : ℕ} (b : Fin (2 * k + 1) → EnvSymbol) : Fin (2 * k + 1) → EnvSymbol :=
  fun j ↦ b ⟨2 * k - j.1, by omega⟩

@[simp]
theorem revEvenBlock_revEvenBlock {k : ℕ} (b : Fin (2 * k) → EnvSymbol) :
    revEvenBlock (revEvenBlock b) = b := by
  ext j; dsimp [revEvenBlock]; congr 1; ext; dsimp; omega

@[simp]
theorem revOddBlock_revOddBlock {k : ℕ} (b : Fin (2 * k + 1) → EnvSymbol) :
    revOddBlock (revOddBlock b) = b := by
  ext j; dsimp [revOddBlock]; congr 1; ext; dsimp; omega

private def revEvenEquiv (k : ℕ) :
    (Fin (2 * k) → EnvSymbol) ≃ (Fin (2 * k) → EnvSymbol) where
  toFun := revEvenBlock
  invFun := revEvenBlock
  left_inv := revEvenBlock_revEvenBlock
  right_inv := revEvenBlock_revEvenBlock

/-- Symmetry conditions (i)–(iv) for a probability measure `μ` on `{0, ?, 1}^ℤ`:
(i) invariance under translation by `2`,
(ii) invariance under reversing any even-length block at the same starting site,
(iii) invariance under reversing any odd-length block while shifting the starting site by `1`,
(iv) invariance under swapping adjacent sites `(j, j + 1)` whenever `i + j + 1` is even. -/
def IsSymmetricEnvMeasure (μ : ProbabilityMeasure (ℤ → EnvSymbol)) : Prop :=
  (∀ (i : ℤ) (k : ℕ) (b : Fin k → EnvSymbol),
    (μ : Measure (ℤ → EnvSymbol)) (cyl i b) =
      (μ : Measure (ℤ → EnvSymbol)) (cyl (i + 2) b)) ∧
  (∀ (i : ℤ) (k : ℕ) (b : Fin (2 * k) → EnvSymbol),
    (μ : Measure (ℤ → EnvSymbol)) (cyl i b) =
      (μ : Measure (ℤ → EnvSymbol)) (cyl i (revEvenBlock b))) ∧
  (∀ (i : ℤ) (k : ℕ) (b : Fin (2 * k + 1) → EnvSymbol),
    (μ : Measure (ℤ → EnvSymbol)) (cyl i b) =
      (μ : Measure (ℤ → EnvSymbol)) (cyl (i + 1) (revOddBlock b))) ∧
  (∀ (i : ℤ) (k : ℕ) (j : ℕ) (hj : j + 1 < k) (hij : Even (i + (j + 1 : ℤ)))
    (b : Fin k → EnvSymbol),
    (μ : Measure (ℤ → EnvSymbol)) (cyl i b) =
      (μ : Measure (ℤ → EnvSymbol)) (cyl i (b ∘ Equiv.swap ⟨j, by omega⟩ ⟨j + 1, hj⟩)))

theorem isSymmetricEnvMeasure_def (μ : ProbabilityMeasure (ℤ → EnvSymbol)) :
    IsSymmetricEnvMeasure μ ↔
      (∀ (i : ℤ) (k : ℕ) (b : Fin k → EnvSymbol),
        (μ : Measure (ℤ → EnvSymbol)) (cyl i b) =
          (μ : Measure (ℤ → EnvSymbol)) (cyl (i + 2) b)) ∧
      (∀ (i : ℤ) (k : ℕ) (b : Fin (2 * k) → EnvSymbol),
        (μ : Measure (ℤ → EnvSymbol)) (cyl i b) =
          (μ : Measure (ℤ → EnvSymbol)) (cyl i (revEvenBlock b))) ∧
      (∀ (i : ℤ) (k : ℕ) (b : Fin (2 * k + 1) → EnvSymbol),
        (μ : Measure (ℤ → EnvSymbol)) (cyl i b) =
          (μ : Measure (ℤ → EnvSymbol)) (cyl (i + 1) (revOddBlock b))) ∧
      (∀ (i : ℤ) (k : ℕ) (j : ℕ) (hj : j + 1 < k) (_hij : Even (i + (j + 1 : ℤ)))
        (b : Fin k → EnvSymbol),
        (μ : Measure (ℤ → EnvSymbol)) (cyl i b) =
          (μ : Measure (ℤ → EnvSymbol))
            (cyl i (b ∘ Equiv.swap ⟨j, by omega⟩ ⟨j + 1, hj⟩))) :=
  Iff.rfl

theorem isSymmetricEnvMeasure_iff (μ : ProbabilityMeasure (ℤ → EnvSymbol)) :
    IsSymmetricEnvMeasure μ ↔
      (∀ (i : ℤ) (k : ℕ) (b : Fin k → EnvSymbol),
        ((μ : Measure (ℤ → EnvSymbol)) (cyl i b)).toReal =
          ((μ : Measure (ℤ → EnvSymbol)) (cyl (i + 2) b)).toReal) ∧
      (∀ (i : ℤ) (k : ℕ) (b : Fin (2 * k) → EnvSymbol),
        ((μ : Measure (ℤ → EnvSymbol)) (cyl i b)).toReal =
          ((μ : Measure (ℤ → EnvSymbol)) (cyl i (revEvenBlock b))).toReal) ∧
      (∀ (i : ℤ) (k : ℕ) (b : Fin (2 * k + 1) → EnvSymbol),
        ((μ : Measure (ℤ → EnvSymbol)) (cyl i b)).toReal =
          ((μ : Measure (ℤ → EnvSymbol)) (cyl (i + 1) (revOddBlock b))).toReal) ∧
      (∀ (i : ℤ) (k : ℕ) (j : ℕ) (hj : j + 1 < k) (_hij : Even (i + (j + 1 : ℤ)))
        (b : Fin k → EnvSymbol),
        ((μ : Measure (ℤ → EnvSymbol)) (cyl i b)).toReal =
          ((μ : Measure (ℤ → EnvSymbol))
            (cyl i (b ∘ Equiv.swap ⟨j, by omega⟩ ⟨j + 1, hj⟩))).toReal) := by
  simp only [isSymmetricEnvMeasure_def,
    ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]

theorem IsSymmetricEnvMeasure.shift_two {μ : ProbabilityMeasure (ℤ → EnvSymbol)}
    (hμ : IsSymmetricEnvMeasure μ) (i : ℤ) (k : ℕ) (b : Fin k → EnvSymbol) :
    (μ : Measure (ℤ → EnvSymbol)) (cyl i b) =
      (μ : Measure (ℤ → EnvSymbol)) (cyl (i + 2) b) :=
  hμ.1 i k b

theorem IsSymmetricEnvMeasure.rev_even {μ : ProbabilityMeasure (ℤ → EnvSymbol)}
    (hμ : IsSymmetricEnvMeasure μ) (i : ℤ) (k : ℕ) (b : Fin (2 * k) → EnvSymbol) :
    (μ : Measure (ℤ → EnvSymbol)) (cyl i b) =
      (μ : Measure (ℤ → EnvSymbol)) (cyl i (revEvenBlock b)) :=
  hμ.2.1 i k b

theorem IsSymmetricEnvMeasure.rev_odd {μ : ProbabilityMeasure (ℤ → EnvSymbol)}
    (hμ : IsSymmetricEnvMeasure μ) (i : ℤ) (k : ℕ) (b : Fin (2 * k + 1) → EnvSymbol) :
    (μ : Measure (ℤ → EnvSymbol)) (cyl i b) =
      (μ : Measure (ℤ → EnvSymbol)) (cyl (i + 1) (revOddBlock b)) :=
  hμ.2.2.1 i k b

theorem IsSymmetricEnvMeasure.swap_adj {μ : ProbabilityMeasure (ℤ → EnvSymbol)}
    (hμ : IsSymmetricEnvMeasure μ) (i : ℤ) (k : ℕ) (j : ℕ) (hj : j + 1 < k)
    (hij : Even (i + (j + 1 : ℤ))) (b : Fin k → EnvSymbol) :
    (μ : Measure (ℤ → EnvSymbol)) (cyl i b) =
      (μ : Measure (ℤ → EnvSymbol)) (cyl i (b ∘ Equiv.swap ⟨j, by omega⟩ ⟨j + 1, hj⟩)) :=
  hμ.2.2.2 i k j hj hij b

private lemma IsSymmetricEnvMeasure.shift_two_toReal {μ : ProbabilityMeasure (ℤ → EnvSymbol)}
    (hμ : IsSymmetricEnvMeasure μ) (i : ℤ) (k : ℕ) (b : Fin k → EnvSymbol) :
    ((μ : Measure (ℤ → EnvSymbol)) (cyl i b)).toReal =
      ((μ : Measure (ℤ → EnvSymbol)) (cyl (i + 2) b)).toReal :=
  congrArg ENNReal.toReal (hμ.1 i k b)

private lemma IsSymmetricEnvMeasure.rev_even_toReal {μ : ProbabilityMeasure (ℤ → EnvSymbol)}
    (hμ : IsSymmetricEnvMeasure μ) (i : ℤ) (k : ℕ) (b : Fin (2 * k) → EnvSymbol) :
    ((μ : Measure (ℤ → EnvSymbol)) (cyl i b)).toReal =
      ((μ : Measure (ℤ → EnvSymbol)) (cyl i (revEvenBlock b))).toReal :=
  congrArg ENNReal.toReal (hμ.2.1 i k b)

private lemma IsSymmetricEnvMeasure.rev_odd_toReal {μ : ProbabilityMeasure (ℤ → EnvSymbol)}
    (hμ : IsSymmetricEnvMeasure μ) (i : ℤ) (k : ℕ) (b : Fin (2 * k + 1) → EnvSymbol) :
    ((μ : Measure (ℤ → EnvSymbol)) (cyl i b)).toReal =
      ((μ : Measure (ℤ → EnvSymbol)) (cyl (i + 1) (revOddBlock b))).toReal :=
  congrArg ENNReal.toReal (hμ.2.2.1 i k b)

private lemma IsSymmetricEnvMeasure.swap_adj_toReal {μ : ProbabilityMeasure (ℤ → EnvSymbol)}
    (hμ : IsSymmetricEnvMeasure μ) (i : ℤ) (k : ℕ) (j : ℕ) (hj : j + 1 < k)
    (hij : Even (i + (j + 1 : ℤ))) (b : Fin k → EnvSymbol) :
    ((μ : Measure (ℤ → EnvSymbol)) (cyl i b)).toReal =
      ((μ : Measure (ℤ → EnvSymbol))
        (cyl i (b ∘ Equiv.swap ⟨j, by omega⟩ ⟨j + 1, hj⟩))).toReal :=
  congrArg ENNReal.toReal (hμ.2.2.2 i k j hj hij b)

theorem IsSymmetricEnvMeasure.shift_two_nat {μ : ProbabilityMeasure (ℤ → EnvSymbol)}
    (hμ : IsSymmetricEnvMeasure μ) (i : ℤ) (m : ℕ) {k : ℕ} (b : Fin k → EnvSymbol) :
    (μ : Measure (ℤ → EnvSymbol)) (cyl (i + 2 * (m : ℤ)) b) =
      (μ : Measure (ℤ → EnvSymbol)) (cyl i b) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show i + 2 * ((m + 1 : ℕ) : ℤ) = (i + 2 * (m : ℤ)) + 2 by push_cast; ring,
      ← hμ.shift_two (i + 2 * (m : ℤ)) k b, ih]

theorem IsSymmetricEnvMeasure.shift_two_int {μ : ProbabilityMeasure (ℤ → EnvSymbol)}
    (hμ : IsSymmetricEnvMeasure μ) (i m : ℤ) {k : ℕ} (b : Fin k → EnvSymbol) :
    (μ : Measure (ℤ → EnvSymbol)) (cyl (i + 2 * m) b) =
      (μ : Measure (ℤ → EnvSymbol)) (cyl i b) := by
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · exact hμ.shift_two_nat i n b
  · have h := hμ.shift_two_nat (i + 2 * -(n : ℤ)) n b
    rw [show i + 2 * -(n : ℤ) + 2 * (n : ℤ) = i by ring] at h
    exact h.symm

theorem IsSymmetricEnvMeasure.cyl2_swap {μ : ProbabilityMeasure (ℤ → EnvSymbol)}
    (hμ : IsSymmetricEnvMeasure μ) (i : ℤ) (x y : EnvSymbol) :
    (μ : Measure (ℤ → EnvSymbol)) (cyl i ![x, y]) =
      (μ : Measure (ℤ → EnvSymbol)) (cyl i ![y, x]) := by
  let b : Fin (2 * 1) → EnvSymbol := ![x, y]
  have hrev : revEvenBlock b = ![y, x] := by ext j; fin_cases j <;> rfl
  exact (hμ.rev_even i 1 b).trans (congrArg (μ : Measure (ℤ → EnvSymbol)) (congrArg (cyl i) hrev))

theorem IsSymmetricEnvMeasure.cyl1_zero_eq_one {μ : ProbabilityMeasure (ℤ → EnvSymbol)}
    (hμ : IsSymmetricEnvMeasure μ) (x : EnvSymbol) :
    (μ : Measure (ℤ → EnvSymbol)) (cyl 0 ![x]) =
      (μ : Measure (ℤ → EnvSymbol)) (cyl 1 ![x]) := by
  have h := hμ.rev_odd 0 0 (![x] : Fin (2 * 0 + 1) → EnvSymbol)
  have hrev : revOddBlock (![x] : Fin (2 * 0 + 1) → EnvSymbol) = ![x] := by
    ext j; fin_cases j; rfl
  simpa [hrev] using h

private lemma dirac_qmark_ite_eq {α : Type*} {b₁ b₂ : α → EnvSymbol}
    [Decidable (b₁ = fun _ ↦ EnvSymbol.qmark)] [Decidable (b₂ = fun _ ↦ EnvSymbol.qmark)]
    (heq : (b₁ = fun _ ↦ EnvSymbol.qmark) ↔ (b₂ = fun _ ↦ EnvSymbol.qmark)) :
    (if b₁ = fun _ ↦ EnvSymbol.qmark then (1 : ℝ) else 0) =
      if b₂ = fun _ ↦ EnvSymbol.qmark then 1 else 0 := by
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (heq.1 h1) h2
  · exact absurd (heq.2 h2) h1
  · rfl

/-- The Dirac measure `δ_{?^ℤ}` satisfies all four symmetry conditions. -/
theorem isSymmetricEnvMeasure_dirac_qmark :
    IsSymmetricEnvMeasure (diracEnvPM (fun _ ↦ EnvSymbol.qmark)) := by
  rw [isSymmetricEnvMeasure_iff]
  refine ⟨fun i k b ↦ ?_, fun i k b ↦ ?_, fun i k b ↦ ?_, fun i k j hj hij b ↦ ?_⟩
  · simp only [diracEnvPM_const_cyl_toReal]
  · simp only [diracEnvPM_const_cyl_toReal]
    refine dirac_qmark_ite_eq ⟨fun h ↦ funext fun m ↦ ?_, fun h ↦ funext fun m ↦ ?_⟩
    · simp [revEvenBlock, h]
    · have hm := congrFun h ⟨2 * k - 1 - m.1, by omega⟩
      dsimp [revEvenBlock] at hm
      rwa [show (⟨2 * k - 1 - (2 * k - 1 - m.1), by omega⟩ : Fin (2 * k)) = m from
        Fin.ext (by simp only; omega)] at hm
  · simp only [diracEnvPM_const_cyl_toReal]
    refine dirac_qmark_ite_eq ⟨fun h ↦ funext fun m ↦ ?_, fun h ↦ funext fun m ↦ ?_⟩
    · simp [revOddBlock, h]
    · have hm := congrFun h ⟨2 * k - m.1, by omega⟩
      dsimp [revOddBlock] at hm
      rwa [show (⟨2 * k - (2 * k - m.1), by omega⟩ : Fin (2 * k + 1)) = m from
        Fin.ext (by simp only; omega)] at hm
  · simp only [diracEnvPM_const_cyl_toReal]
    let sw := Equiv.swap (⟨j, by omega⟩ : Fin k) ⟨j + 1, hj⟩
    refine dirac_qmark_ite_eq ⟨fun h ↦ funext fun m ↦ by simp [h], fun h ↦ funext fun m ↦ ?_⟩
    have hm := congrFun h (sw.symm m)
    simpa [sw] using hm

private lemma tendsto_cyl_toReal {ι : Type*} {L : Filter ι}
    {μs : ι → ProbabilityMeasure (ℤ → EnvSymbol)} {μ : ProbabilityMeasure (ℤ → EnvSymbol)}
    (h : Tendsto μs L (𝓝 μ)) (i : ℤ) {k : ℕ} (w : Fin k → EnvSymbol) :
    Tendsto (fun n ↦ ((μs n : Measure (ℤ → EnvSymbol)) (cyl i w)).toReal)
      L (𝓝 ((μ : Measure (ℤ → EnvSymbol)) (cyl i w)).toReal) := by
  have hs : IsClopen (cyl i w) := ⟨isClosed_cyl i w, isOpen_cyl i w⟩
  have hcont_ind : Continuous ((cyl i w).indicator (fun _ ↦ (1 : ℝ))) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ cyl i w
    · exact (continuousAt_const : ContinuousAt (fun _ ↦ (1 : ℝ)) x).congr
        (Filter.eventuallyEq_of_mem (hs.isOpen.mem_nhds hx) fun y hy ↦
          (Set.indicator_of_mem hy (fun _ ↦ (1 : ℝ))).symm)
    · exact (continuousAt_const : ContinuousAt (fun _ ↦ (0 : ℝ)) x).congr
        (Filter.eventuallyEq_of_mem (hs.isClosed.isOpen_compl.mem_nhds hx) fun y hy ↦
          (Set.indicator_of_notMem hy (fun _ ↦ (1 : ℝ))).symm)
  let f : C(ℤ → EnvSymbol, ℝ) := ⟨(cyl i w).indicator (fun _ ↦ 1), hcont_ind⟩
  have hint := ((ProbabilityMeasure.continuous_integral_continuousMap f).tendsto μ).comp h
  have heval : ∀ ν : ProbabilityMeasure (ℤ → EnvSymbol),
      ∫ x, f x ∂(ν : Measure (ℤ → EnvSymbol)) =
        ((ν : Measure (ℤ → EnvSymbol)) (cyl i w)).toReal := fun ν ↦ by
    change ∫ x, (cyl i w).indicator (1 : (ℤ → EnvSymbol) → ℝ) x ∂(ν : Measure (ℤ → EnvSymbol)) = _
    rw [integral_indicator_one (measurableSet_cyl i w)]; rfl
  simpa only [Function.comp_def, heval] using hint

/-- Weak limits of symmetric probability measures on `{0, ?, 1}^ℤ` are symmetric. -/
theorem isSymmetricEnvMeasure_of_tendsto {ι : Type*} {L : Filter ι} [NeBot L]
    {μs : ι → ProbabilityMeasure (ℤ → EnvSymbol)} {μ : ProbabilityMeasure (ℤ → EnvSymbol)}
    (hlim : Tendsto μs L (𝓝 μ)) (hsym : ∀ n, IsSymmetricEnvMeasure (μs n)) :
    IsSymmetricEnvMeasure μ := by
  rw [isSymmetricEnvMeasure_iff]
  refine ⟨fun i k b ↦ ?_, fun i k b ↦ ?_, fun i k b ↦ ?_, fun i k j hj hij b ↦ ?_⟩
  · exact tendsto_nhds_unique (tendsto_cyl_toReal hlim i b)
      (by simpa only [fun n ↦ (hsym n).shift_two_toReal i k b] using
        tendsto_cyl_toReal hlim (i + 2) b)
  · exact tendsto_nhds_unique (tendsto_cyl_toReal hlim i b)
      (by simpa only [fun n ↦ (hsym n).rev_even_toReal i k b] using
        tendsto_cyl_toReal hlim i (revEvenBlock b))
  · exact tendsto_nhds_unique (tendsto_cyl_toReal hlim i b)
      (by simpa only [fun n ↦ (hsym n).rev_odd_toReal i k b] using
        tendsto_cyl_toReal hlim (i + 1) (revOddBlock b))
  · exact tendsto_nhds_unique (tendsto_cyl_toReal hlim i b)
      (by simpa only [fun n ↦ (hsym n).swap_adj_toReal i k j hj hij b] using
        tendsto_cyl_toReal hlim i (b ∘ Equiv.swap ⟨j, by omega⟩ ⟨j + 1, hj⟩))

/-- Local transition rule symmetry: swapping the two neighbour inputs `(a₀, a₁)` leaves
`envRule p q a₀ a₁ b` unchanged. -/
theorem envRule_comm (p q : ℝ) (a₀ a₁ b : EnvSymbol) :
    envRule p q a₀ a₁ b = envRule p q a₁ a₀ b := by
  rcases a₀ with _ | _ | _ <;> rcases a₁ with _ | _ | _ <;> rcases b with _ | _ | _ <;>
    simp [envRule_def]

private lemma lemmaEPQ_f1_rev (p q : ℝ) (k : ℕ) (a b : Fin (2 * k) → EnvSymbol) :
    lemmaEPQ_f1 p q k (revEvenBlock a) (revEvenBlock b) = lemmaEPQ_f1 p q k a b := by
  unfold lemmaEPQ_f1
  let e : Fin k ≃ Fin k :=
    { toFun := fun t ↦ ⟨k - 1 - t.1, by omega⟩
      invFun := fun t ↦ ⟨k - 1 - t.1, by omega⟩
      left_inv := fun t ↦ Fin.ext (by dsimp; omega)
      right_inv := fun t ↦ Fin.ext (by dsimp; omega) }
  refine Fintype.prod_equiv e _ _ fun t ↦ ?_
  dsimp only [revEvenBlock]
  rw [envRule_comm p q (a ⟨2 * k - 1 - 2 * t.1, _⟩),
    envRule_comm p q (a ⟨2 * k - 1 - 2 * t.1, _⟩), mul_comm]
  congr 1
  · congr 1 <;> congr 1 <;> apply Fin.ext <;> dsimp [e] <;> omega
  · congr 1 <;> congr 1 <;> apply Fin.ext <;> dsimp [e] <;> omega

private lemma lemmaEPQ_f3_rev (p q : ℝ) (k : ℕ) (hk : 1 ≤ k)
    (a : Fin (2 * (k + 1)) → EnvSymbol) (b : Fin (2 * k) → EnvSymbol) :
    lemmaEPQ_f3 p q k hk
      (fun j : Fin (2 * k + 2) ↦ (revEvenBlock a) ⟨j.1, by omega⟩) (revEvenBlock b) =
      lemmaEPQ_f3 p q k hk (fun j : Fin (2 * k + 2) ↦ a ⟨j.1, by omega⟩) b := by
  unfold lemmaEPQ_f3
  let e : Fin (k - 1) ≃ Fin (k - 1) :=
    { toFun := fun t ↦ ⟨k - 2 - t.1, by omega⟩
      invFun := fun t ↦ ⟨k - 2 - t.1, by omega⟩
      left_inv := fun t ↦ Fin.ext (by dsimp; omega)
      right_inv := fun t ↦ Fin.ext (by dsimp; omega) }
  have hk2 : 2 * (k + 1) = 2 * k + 2 := by ring
  have hmid : (∏ t : Fin (k - 1),
      envRule p q ((revEvenBlock a) ⟨2 * t.1 + 2, by omega⟩)
        ((revEvenBlock a) ⟨2 * t.1 + 3, by omega⟩) ((revEvenBlock b) ⟨2 * t.1 + 1, by omega⟩) *
      envRule p q ((revEvenBlock a) ⟨2 * t.1 + 2, by omega⟩)
        ((revEvenBlock a) ⟨2 * t.1 + 3, by omega⟩) ((revEvenBlock b) ⟨2 * t.1 + 2, by omega⟩)) =
      ∏ t : Fin (k - 1),
        envRule p q (a ⟨2 * t.1 + 2, by omega⟩) (a ⟨2 * t.1 + 3, by omega⟩)
          (b ⟨2 * t.1 + 1, by omega⟩) *
        envRule p q (a ⟨2 * t.1 + 2, by omega⟩) (a ⟨2 * t.1 + 3, by omega⟩)
          (b ⟨2 * t.1 + 2, by omega⟩) := by
    refine Fintype.prod_equiv e _ _ fun t ↦ ?_
    dsimp only [revEvenBlock]
    rw [envRule_comm p q (a ⟨2 * (k + 1) - 1 - (2 * t.1 + 2), _⟩),
      envRule_comm p q (a ⟨2 * (k + 1) - 1 - (2 * t.1 + 2), _⟩), mul_comm]
    congr 1
    · congr 1 <;> congr 1 <;> apply Fin.ext <;> dsimp [e] <;> omega
    · congr 1 <;> congr 1 <;> apply Fin.ext <;> dsimp [e] <;> omega
  dsimp only [revEvenBlock] at hmid ⊢
  rw [hmid, envRule_comm p q (a ⟨2 * (k + 1) - 1 - 0, _⟩),
    envRule_comm p q (a ⟨2 * (k + 1) - 1 - 2 * k, _⟩)]
  have hterm1 : envRule p q (a ⟨2 * (k + 1) - 1 - 1, by omega⟩)
      (a ⟨2 * (k + 1) - 1 - 0, by omega⟩) (b ⟨2 * k - 1 - 0, by omega⟩) =
      envRule p q (a ⟨2 * k, by omega⟩) (a ⟨2 * k + 1, by omega⟩)
        (b ⟨2 * k - 1, by omega⟩) := rfl
  have hterm2 : envRule p q (a ⟨2 * (k + 1) - 1 - (2 * k + 1), by omega⟩)
      (a ⟨2 * (k + 1) - 1 - 2 * k, by omega⟩) (b ⟨2 * k - 1 - (2 * k - 1), by omega⟩) =
      envRule p q (a ⟨0, by omega⟩) (a ⟨1, by omega⟩) (b ⟨0, by omega⟩) := by
    congr 1 <;> congr 1 <;> apply Fin.ext <;> simp only <;> omega
  rw [hterm1, hterm2]
  ring

private lemma lemmaEPQ_f4_rev_eq_f2 (p q : ℝ) (k : ℕ)
    (a : Fin (2 * (k + 1)) → EnvSymbol) (b : Fin (2 * k + 1) → EnvSymbol) :
    lemmaEPQ_f4 p q (k + 1) (by omega) (revEvenBlock a)
      (fun j : Fin (2 * (k + 1) - 1) ↦ (revOddBlock b) ⟨j.1, by omega⟩) =
      lemmaEPQ_f2 p q (k + 1) (by omega) a
        (fun j : Fin (2 * (k + 1) - 1) ↦ b ⟨j.1, by omega⟩) := by
  unfold lemmaEPQ_f4 lemmaEPQ_f2
  let e : Fin k ≃ Fin k :=
    { toFun := fun t ↦ ⟨k - 1 - t.1, by omega⟩
      invFun := fun t ↦ ⟨k - 1 - t.1, by omega⟩
      left_inv := fun t ↦ Fin.ext (by dsimp; omega)
      right_inv := fun t ↦ Fin.ext (by dsimp; omega) }
  have hprod : (∏ t : Fin k,
      envRule p q ((revEvenBlock a) ⟨2 * t.1 + 2, by omega⟩)
        ((revEvenBlock a) ⟨2 * t.1 + 3, by omega⟩) ((revOddBlock b) ⟨2 * t.1 + 1, by omega⟩) *
      envRule p q ((revEvenBlock a) ⟨2 * t.1 + 2, by omega⟩)
        ((revEvenBlock a) ⟨2 * t.1 + 3, by omega⟩) ((revOddBlock b) ⟨2 * t.1 + 2, by omega⟩)) =
      ∏ t : Fin k,
        envRule p q (a ⟨2 * t.1, by omega⟩) (a ⟨2 * t.1 + 1, by omega⟩)
          (b ⟨2 * t.1, by omega⟩) *
        envRule p q (a ⟨2 * t.1, by omega⟩) (a ⟨2 * t.1 + 1, by omega⟩)
          (b ⟨2 * t.1 + 1, by omega⟩) := by
    refine Fintype.prod_equiv e _ _ fun t ↦ ?_
    dsimp only [revEvenBlock, revOddBlock]
    rw [envRule_comm p q (a ⟨2 * (k + 1) - 1 - (2 * t.1 + 2), _⟩),
      envRule_comm p q (a ⟨2 * (k + 1) - 1 - (2 * t.1 + 2), _⟩), mul_comm]
    congr 1
    · congr 1 <;> congr 1 <;> apply Fin.ext <;> dsimp [e] <;> omega
    · congr 1 <;> congr 1 <;> apply Fin.ext <;> dsimp [e] <;> omega
  dsimp only [revEvenBlock, revOddBlock]
  rw [envRule_comm p q (a ⟨2 * (k + 1) - 1 - 0, _⟩), mul_comm]
  exact congrArg₂ (· * ·) hprod rfl

private lemma nbrPair_bounds (i : ℤ) (m : ℕ) :
    i ≤ (nbrPair (i + m)).1 ∧ (nbrPair (i + m)).1 < i + (m + 3 : ℕ) ∧
    i ≤ (nbrPair (i + m)).2 ∧ (nbrPair (i + m)).2 < i + (m + 3 : ℕ) := by
  rcases Int.even_or_odd (i + m) with hev | hodd
  · rw [nbrPair_even hev]; push_cast; omega
  · have hnot : ¬ Even (i + m) := Int.not_even_iff_odd.2 hodd
    rw [nbrPair_odd hnot]; push_cast; omega

private lemma cyl_cast_length {k₁ k₂ : ℕ} (hk : k₁ = k₂) (i : ℤ) (b : Fin k₁ → EnvSymbol) :
    cyl i b = cyl i (fun j : Fin k₂ ↦ b ⟨j.1, by omega⟩) := by
  subst hk; rfl

/-- Symmetry preservation: if `μ` satisfies the four symmetry conditions (i)–(iv), then
`Ê_{p,q} μ` also satisfies all four symmetry conditions. -/
theorem lemma_suffice {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    {μ : ProbabilityMeasure (ℤ → EnvSymbol)} (hμ : IsSymmetricEnvMeasure μ) :
    IsSymmetricEnvMeasure (kernelPush (envKernel p q hp hq hpq) μ) := by
  rw [isSymmetricEnvMeasure_iff]
  refine ⟨fun i k b ↦ ?_, fun i k b ↦ ?_, fun i k b ↦ ?_, fun i k j hj hij b ↦ ?_⟩
  · let idx₁ : Fin k → Fin (k + 3) := fun m ↦
      ⟨((nbrPair (i + m.1)).1 - i).toNat, by have := nbrPair_bounds i m.1; omega⟩
    let idx₂ : Fin k → Fin (k + 3) := fun m ↦
      ⟨((nbrPair (i + m.1)).2 - i).toNat, by have := nbrPair_bounds i m.1; omega⟩
    have hidx₁ : ∀ m : Fin k, i + (idx₁ m).1 = (nbrPair (i + m.1)).1 := fun m ↦ by
      have := nbrPair_bounds i m.1; dsimp [idx₁]; omega
    have hidx₂ : ∀ m : Fin k, i + (idx₂ m).1 = (nbrPair (i + m.1)).2 := fun m ↦ by
      have := nbrPair_bounds i m.1; dsimp [idx₂]; omega
    have hidx₁' : ∀ m : Fin k, (i + 2) + (idx₁ m).1 = (nbrPair ((i + 2) + m.1)).1 := fun m ↦ by
      rw [show (i + 2) + (m.1 : ℤ) = (i + m.1) + 2 by ring, nbrPair_shift_two, ← hidx₁ m]; ring
    have hidx₂' : ∀ m : Fin k, (i + 2) + (idx₂ m).1 = (nbrPair ((i + 2) + m.1)).2 := fun m ↦ by
      rw [show (i + 2) + (m.1 : ℤ) = (i + m.1) + 2 by ring, nbrPair_shift_two, ← hidx₂ m]; ring
    rw [envPush_cyl_eq_sum_idx hp hq hpq μ i b i (k + 3) idx₁ idx₂ hidx₁ hidx₂,
      envPush_cyl_eq_sum_idx hp hq hpq μ (i + 2) b (i + 2) (k + 3) idx₁ idx₂ hidx₁' hidx₂']
    exact Finset.sum_congr rfl fun a _ ↦ by rw [hμ.shift_two_toReal i (k + 3) a]
  · rcases k with _ | k
    · rw [show revEvenBlock b = b from funext fun x ↦ Fin.elim0 ⟨x.1, by omega⟩]
    · have hm : 1 ≤ k + 1 := Nat.succ_pos k
      rcases Int.even_or_odd i with hev | hodd
      · rw [lemma_e_pq_3 hp hq hpq μ hev (k + 1) hm b,
          lemma_e_pq_3 hp hq hpq μ hev (k + 1) hm (revEvenBlock b)]
        let eA : (Fin (2 * (k + 1) + 2) → EnvSymbol) ≃ (Fin (2 * (k + 2)) → EnvSymbol) :=
          Equiv.piCongrLeft (fun _ ↦ EnvSymbol)
            { toFun := fun x ↦ ⟨x.1, by omega⟩, invFun := fun x ↦ ⟨x.1, by omega⟩,
              left_inv := fun x ↦ Fin.ext rfl, right_inv := fun x ↦ Fin.ext rfl }
        let e := eA.trans ((revEvenEquiv (k + 2)).trans eA.symm)
        conv_rhs => rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hf3 := lemmaEPQ_f3_rev p q (k + 1) hm (eA a) b
        rw [show (fun j : Fin (2 * (k + 1) + 2) ↦ revEvenBlock (eA a) ⟨j.1, by omega⟩) =
            e a from rfl,
          show (fun j : Fin (2 * (k + 1) + 2) ↦ eA a ⟨j.1, by omega⟩) = a from rfl] at hf3
        rw [hf3]
        congr 1
        rw [cyl_cast_length (by omega : 2 * (k + 1) + 2 = 2 * (k + 2)) i (e a),
          cyl_cast_length (by omega : 2 * (k + 1) + 2 = 2 * (k + 2)) i a]
        have h1 : (fun j : Fin (2 * (k + 2)) ↦ (e a) ⟨j.1, by omega⟩) =
            revEvenBlock (eA a) := rfl
        have h2 : (fun j : Fin (2 * (k + 2)) ↦ a ⟨j.1, by omega⟩) = eA a := rfl
        rw [h1, h2]
        exact hμ.rev_even_toReal i (k + 2) (eA a)
      · have hnot : ¬ Even i := Int.not_even_iff_odd.2 hodd
        rw [lemma_e_pq_1 hp hq hpq μ hnot (k + 1) b,
          lemma_e_pq_1 hp hq hpq μ hnot (k + 1) (revEvenBlock b)]
        conv_rhs => rw [← Equiv.sum_comp (revEvenEquiv (k + 1))]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        dsimp [revEvenEquiv]
        rw [lemmaEPQ_f1_rev, ← hμ.rev_even_toReal (i + 1) (k + 1) a]
  · let b' : Fin (2 * (k + 1) - 1) → EnvSymbol := fun j ↦ b ⟨j.1, by omega⟩
    let rb' : Fin (2 * (k + 1) - 1) → EnvSymbol := fun j ↦ (revOddBlock b) ⟨j.1, by omega⟩
    rw [cyl_cast_length (show 2 * k + 1 = 2 * (k + 1) - 1 by omega) i b,
      cyl_cast_length (show 2 * k + 1 = 2 * (k + 1) - 1 by omega) (i + 1) (revOddBlock b)]
    rcases Int.even_or_odd i with hev | hodd
    · have hodd1 : ¬ Even (i + 1) := by rw [Int.not_even_iff_odd]; exact hev.add_one
      rw [lemma_e_pq_4 hp hq hpq μ hev (k + 1) (by omega) b',
        lemma_e_pq_2 hp hq hpq μ hodd1 (k + 1) (by omega) rb']
      conv_rhs => rw [← Equiv.sum_comp (revEvenEquiv (k + 1))]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp [revEvenEquiv]
      have hf := lemmaEPQ_f4_rev_eq_f2 p q k (revEvenBlock a) (revOddBlock b)
      simp only [revEvenBlock_revEvenBlock, revOddBlock_revOddBlock] at hf
      rw [← hf, ← hμ.rev_even_toReal ((i + 1) + 1) (k + 1) a,
        show (i + 1) + 1 = i + 2 by ring]
      rw [← hμ.shift_two_toReal i _ a]
    · have hnot : ¬ Even i := Int.not_even_iff_odd.2 hodd
      rw [lemma_e_pq_2 hp hq hpq μ hnot (k + 1) (by omega) b',
        lemma_e_pq_4 hp hq hpq μ hodd.add_one (k + 1) (by omega) rb']
      conv_rhs => rw [← Equiv.sum_comp (revEvenEquiv (k + 1))]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp [revEvenEquiv]
      rw [lemmaEPQ_f4_rev_eq_f2 p q k a b, ← hμ.rev_even_toReal (i + 1) (k + 1) a]
  · let idx₁ : Fin k → Fin (k + 3) := fun m ↦
      ⟨((nbrPair (i + m.1)).1 - i).toNat, by have := nbrPair_bounds i m.1; omega⟩
    let idx₂ : Fin k → Fin (k + 3) := fun m ↦
      ⟨((nbrPair (i + m.1)).2 - i).toNat, by have := nbrPair_bounds i m.1; omega⟩
    have hidx₁ : ∀ m : Fin k, i + (idx₁ m).1 = (nbrPair (i + m.1)).1 := fun m ↦ by
      have := nbrPair_bounds i m.1; dsimp [idx₁]; omega
    have hidx₂ : ∀ m : Fin k, i + (idx₂ m).1 = (nbrPair (i + m.1)).2 := fun m ↦ by
      have := nbrPair_bounds i m.1; dsimp [idx₂]; omega
    let sw := Equiv.swap (⟨j, by omega⟩ : Fin k) ⟨j + 1, hj⟩
    rw [envPush_cyl_eq_sum_idx hp hq hpq μ i b i (k + 3) idx₁ idx₂ hidx₁ hidx₂,
      envPush_cyl_eq_sum_idx hp hq hpq μ i (b ∘ sw) i (k + 3) idx₁ idx₂ hidx₁ hidx₂]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    have hnbr : nbrPair (i + (j : ℤ)) = nbrPair (i + ((j + 1 : ℕ) : ℤ)) := by
      obtain ⟨r, hr⟩ := hij
      have hodd : ¬ Even (i + (j : ℤ)) := by rw [Int.not_even_iff_odd]; exact ⟨r - 1, by omega⟩
      rw [nbrPair_odd hodd, nbrPair_even (by push_cast; exact ⟨r, hr⟩)]
      exact Prod.ext (by push_cast; ring) (by push_cast; ring)
    refine (Fintype.prod_equiv sw _ _ fun m ↦ ?_).symm
    have hswap1 : idx₁ (sw m) = idx₁ m := by
      ext; dsimp [idx₁, sw]
      rcases eq_or_ne m ⟨j, by omega⟩ with hm0 | hm0
      · rw [hm0, Equiv.swap_apply_left, hnbr]
      · rcases eq_or_ne m ⟨j + 1, hj⟩ with hm1 | hm1
        · rw [hm1, Equiv.swap_apply_right, hnbr]
        · rw [Equiv.swap_apply_of_ne_of_ne hm0 hm1]
    have hswap2 : idx₂ (sw m) = idx₂ m := by
      ext; dsimp [idx₂, sw]
      rcases eq_or_ne m ⟨j, by omega⟩ with hm0 | hm0
      · rw [hm0, Equiv.swap_apply_left, hnbr]
      · rcases eq_or_ne m ⟨j + 1, hj⟩ with hm1 | hm1
        · rw [hm1, Equiv.swap_apply_right, hnbr]
        · rw [Equiv.swap_apply_of_ne_of_ne hm0 hm1]
    simp only [Function.comp_apply, hswap1, hswap2]

end Symmetries

end Papers.arxiv_2212_01753
