module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dat Thai Van, "A note on convergence in
   mean for $d$-dimensional arrays of random vectors in Hilbert spaces under the Ces\`{a}ro
   uniform integrability", arXiv:2207.11487 (v1), https://arxiv.org/abs/2207.11487. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.PNat.Interval
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Positive Integer Lattice $\mathbb{Z}^d_+$ and Cesàro Uniform Integrability

This module formalizes the $d$-dimensional positive integer lattice $\mathbb{Z}^d_+$, its
coordinatewise partial order $\mathbf{m} \prec \mathbf{n}$, the lattice norm
$|\mathbf{n}| = \prod_{r=1}^d n_r$, prefix boxes $\{\mathbf{i} \in \mathbb{Z}^d_+ :
\mathbf{i} \prec \mathbf{n}\}$, the asymptotic filter $|\mathbf{n}| \to \infty$ (including the
vanishing of $\bigl(\prod_{r=1}^d \log(2 n_r)\bigr) / |\mathbf{n}|^{1/2}$ as
$|\mathbf{n}| \to \infty$ for $d \ge 1$), and Cesàro uniform integrability for $d$-dimensional
arrays of real-valued random variables from Section 1 of Dat Thai Van (`arXiv:2207.11487`).

## Main declarations

* `Papers.arxiv_2207_11487.Lattice`: the $d$-dimensional positive integer lattice
  $\mathbb{Z}^d_+ = \mathrm{Fin}\, d \to \mathbb{N}_+$, with extensionality `lattice_ext`,
  `lattice_one_apply`, `lattice_le_iff`, `one_le_lattice`, and natural-number embedding
  `latticeToNat` (`latticeToNat_apply`, `one_le_latticeToNat`, `latticeToNat_injective`,
  `latticeToNat_mono`).
* `Papers.arxiv_2207_11487.latticeNorm`, `Papers.arxiv_2207_11487.latticeIic`: the product norm
  $|\mathbf{n}| = \prod_{r=1}^d n_r$ and prefix box
  $\{\mathbf{i} \in \mathbb{Z}^d_+ : \mathbf{i} \prec \mathbf{n}\}$, with `latticeNorm_def`,
  `latticeNorm_one`, `one_le_latticeNorm`, `latticeNorm_pos`, `latticeNorm_ne_zero`,
  `latticeNorm_mono`, `latticeIic_def`, `mem_latticeIic`, `self_mem_latticeIic`,
  `latticeIic_nonempty`, `card_latticeIic`, and `latticeIic_mono`.
* `Papers.arxiv_2207_11487.latticeAtTop`: the asymptotic filter $|\mathbf{n}| \to \infty$ on
  $\mathbb{Z}^d_+$, with `latticeAtTop_def`, `neBot_latticeAtTop`, `tendsto_latticeAtTop_iff`,
  `tendsto_latticeAtTop_nhds_zero_iff`, and `tendsto_prod_log_div_sqrt_latticeAtTop`.
* `Papers.arxiv_2207_11487.cesaroTailAvg`, `Papers.arxiv_2207_11487.CesaroUniformIntegrable`:
  Cesàro tail averages and Cesàro uniform integrability for $d$-dimensional arrays of random
  variables, with `cesaroTailAvg_def`, `cesaroUniformIntegrable_def`, `cesaroTailAvg_antitone`,
  `cesaroUniformIntegrable_iff_forall_lt`, `cesaroUniformIntegrable_iff_forall_pos_lt`,
  `cesaroUniformIntegrable_iff_real`, `CesaroUniformIntegrable.integrable`,
  `cesaroTailAvg_congr_ae`, and `cesaroUniformIntegrable_congr_ae`.

## Source correspondence

Cites `Dat.tex` (`arXiv:2207.11487`, Section 1):
* Section 1 ($\mathbb{Z}^d_+$, $\mathbf{m} \prec \mathbf{n}$, $|\mathbf{n}|$, $\mathbf{1}$):
  `Lattice`, `lattice_ext`, `lattice_one_apply`, `lattice_le_iff`, `one_le_lattice`,
  `latticeToNat`, `latticeToNat_apply`, `one_le_latticeToNat`, `latticeToNat_injective`,
  `latticeToNat_mono`, `latticeNorm`, `latticeNorm_def`, `latticeNorm_one`, `one_le_latticeNorm`,
  `latticeNorm_pos`, `latticeNorm_ne_zero`, `latticeNorm_mono`, `latticeIic`, `latticeIic_def`,
  `mem_latticeIic`, `self_mem_latticeIic`, `latticeIic_nonempty`, `card_latticeIic`,
  `latticeIic_mono`, `latticeAtTop`, `latticeAtTop_def`, `neBot_latticeAtTop`,
  `tendsto_latticeAtTop_iff`, `tendsto_latticeAtTop_nhds_zero_iff`, and
  `tendsto_prod_log_div_sqrt_latticeAtTop`.
* Section 1 (Cesàro uniform integrability): `cesaroTailAvg`, `CesaroUniformIntegrable`,
  `cesaroTailAvg_def`, `cesaroUniformIntegrable_def`, `cesaroTailAvg_antitone`,
  `cesaroUniformIntegrable_iff_forall_lt`, `cesaroUniformIntegrable_iff_forall_pos_lt`,
  `cesaroUniformIntegrable_iff_real`, `CesaroUniformIntegrable.integrable`,
  `cesaroTailAvg_congr_ae`, and `cesaroUniformIntegrable_congr_ae`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_11487

open Filter Finset MeasureTheory
open scoped ENNReal Topology

/-! ### Positive integer lattice $\mathbb{Z}^d_+$ -/

/-- The $d$-dimensional positive integer lattice $\mathbb{Z}^d_+ = \mathrm{Fin}\, d \to
\mathbb{N}_+$, equipped with the coordinatewise partial order $\mathbf{m} \prec \mathbf{n}$ and
bottom element $\mathbf{1} = (1, \ldots, 1)$. -/
abbrev Lattice (d : ℕ) : Type := Fin d → ℕ+

/-- Coordinatewise extensionality for points in `Lattice d`. -/
theorem lattice_ext {d : ℕ} {m n : Lattice d} (h : ∀ r, m r = n r) : m = n :=
  funext h

/-- Evaluation of `1 : Lattice d` at each coordinate. -/
theorem lattice_one_apply {d : ℕ} (r : Fin d) : (1 : Lattice d) r = 1 :=
  rfl

/-- Characterization of the partial order `m ≤ n` on `Lattice d` as coordinatewise inequality. -/
theorem lattice_le_iff {d : ℕ} {m n : Lattice d} : m ≤ n ↔ ∀ r, m r ≤ n r :=
  Iff.rfl

/-- Every element of `Lattice d` is at least `1`. -/
theorem one_le_lattice {d : ℕ} (n : Lattice d) : (1 : Lattice d) ≤ n :=
  fun r ↦ Subtype.mk_le_mk.mpr (n r).pos

/-- Canonical embedding of `Lattice d` into `Fin d → ℕ`. -/
def latticeToNat {d : ℕ} (n : Lattice d) : Fin d → ℕ :=
  fun r ↦ (n r : ℕ)

/-- Coordinate evaluation of `latticeToNat`. -/
@[simp]
theorem latticeToNat_apply {d : ℕ} (n : Lattice d) (r : Fin d) :
    latticeToNat n r = (n r : ℕ) :=
  rfl

/-- Every coordinate of `latticeToNat n` is at least `1`. -/
theorem one_le_latticeToNat {d : ℕ} (n : Lattice d) (r : Fin d) :
    1 ≤ latticeToNat n r :=
  (n r).pos

/-- Injectivity of `latticeToNat`. -/
theorem latticeToNat_injective {d : ℕ} :
    Function.Injective (latticeToNat : Lattice d → Fin d → ℕ) :=
  fun _ _ h ↦ lattice_ext fun r ↦ PNat.coe_injective (congr_fun h r)

/-- Monotonicity of `latticeToNat`. -/
theorem latticeToNat_mono {d : ℕ} :
    Monotone (latticeToNat : Lattice d → Fin d → ℕ) :=
  fun _ _ h r ↦ h r

/-! ### Lattice norm and prefix boxes -/

/-- The lattice norm $|\mathbf{n}| = \prod_{r=1}^d n_r$ on $\mathbb{Z}^d_+$. -/
def latticeNorm {d : ℕ} (n : Lattice d) : ℕ :=
  ∏ r : Fin d, (n r : ℕ)

/-- Definitional unfolding of `latticeNorm`. -/
theorem latticeNorm_def {d : ℕ} (n : Lattice d) :
    latticeNorm n = ∏ r : Fin d, (n r : ℕ) :=
  rfl

/-- The lattice norm of `1 : Lattice d` equals `1`. -/
@[simp]
theorem latticeNorm_one (d : ℕ) : latticeNorm (1 : Lattice d) = 1 := by
  simp [latticeNorm_def]

/-- Every element of `Lattice d` has lattice norm at least `1`. -/
theorem one_le_latticeNorm {d : ℕ} (n : Lattice d) : 1 ≤ latticeNorm n :=
  Finset.one_le_prod fun r _ ↦ (n r).pos

/-- Every element of `Lattice d` has strictly positive lattice norm. -/
theorem latticeNorm_pos {d : ℕ} (n : Lattice d) : 0 < latticeNorm n :=
  one_le_latticeNorm n

/-- Every element of `Lattice d` has nonzero lattice norm. -/
theorem latticeNorm_ne_zero {d : ℕ} (n : Lattice d) : latticeNorm n ≠ 0 :=
  (latticeNorm_pos n).ne'

/-- Monotonicity of `latticeNorm` with respect to the coordinatewise order on `Lattice d`. -/
theorem latticeNorm_mono {d : ℕ} : Monotone (latticeNorm : Lattice d → ℕ) :=
  fun _ _ h ↦ Finset.prod_le_prod fun r _ ↦ h r

/-- The finite prefix box $\{\mathbf{i} \in \mathbb{Z}^d_+ : \mathbf{i} \prec \mathbf{n}\}$. -/
def latticeIic {d : ℕ} (n : Lattice d) : Finset (Lattice d) :=
  Fintype.piFinset fun r ↦ Finset.Icc 1 (n r)

/-- Definitional unfolding of `latticeIic`. -/
theorem latticeIic_def {d : ℕ} (n : Lattice d) :
    latticeIic n = Fintype.piFinset fun r ↦ Finset.Icc 1 (n r) :=
  rfl

/-- Membership in `latticeIic n` is equivalent to `i ≤ n`. -/
@[simp, grind =]
theorem mem_latticeIic {d : ℕ} {i n : Lattice d} : i ∈ latticeIic n ↔ i ≤ n := by
  rw [latticeIic_def, Fintype.mem_piFinset]
  simp [lattice_le_iff]

/-- Every `n : Lattice d` belongs to its own prefix box `latticeIic n`. -/
theorem self_mem_latticeIic {d : ℕ} (n : Lattice d) : n ∈ latticeIic n :=
  mem_latticeIic.mpr le_rfl

/-- Every prefix box `latticeIic n` is nonempty. -/
theorem latticeIic_nonempty {d : ℕ} (n : Lattice d) : (latticeIic n).Nonempty :=
  ⟨n, self_mem_latticeIic n⟩

/-- The cardinality of `latticeIic n` equals `latticeNorm n`. -/
@[simp]
theorem card_latticeIic {d : ℕ} (n : Lattice d) : (latticeIic n).card = latticeNorm n := by
  rw [latticeIic_def, Fintype.card_piFinset, latticeNorm_def]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [PNat.card_Icc]
  exact Nat.add_sub_cancel (n r : ℕ) 1

/-- Monotonicity of prefix boxes `latticeIic`. -/
theorem latticeIic_mono {d : ℕ} : Monotone (latticeIic : Lattice d → Finset (Lattice d)) :=
  fun _ _ h _ hi ↦ mem_latticeIic.mpr ((mem_latticeIic.mp hi).trans h)

/-! ### Asymptotic filter $|\mathbf{n}| \to \infty$ -/

/-- The filter $|\mathbf{n}| \to \infty$ on `Lattice d`, defined as the comap of `Filter.atTop`
along `latticeNorm`. -/
def latticeAtTop (d : ℕ) : Filter (Lattice d) :=
  Filter.comap latticeNorm Filter.atTop

/-- Definitional unfolding of `latticeAtTop`. -/
theorem latticeAtTop_def (d : ℕ) :
    latticeAtTop d = Filter.comap latticeNorm Filter.atTop :=
  rfl

/-- For `0 < d`, the filter `latticeAtTop d` is nontrivial (`NeBot`). -/
theorem neBot_latticeAtTop {d : ℕ} (hd : 0 < d) : Filter.NeBot (latticeAtTop d) := by
  rw [latticeAtTop_def]
  refine Filter.comap_neBot_iff.mpr fun {s} hs ↦ ?_
  obtain ⟨M, hM⟩ := Filter.mem_atTop_sets.mp hs
  let r₀ : Fin d := ⟨0, hd⟩
  let n : Lattice d :=
    fun r ↦ if r = r₀ then ⟨max M 1, lt_of_lt_of_le Nat.one_pos (le_max_right M 1)⟩ else 1
  refine ⟨n, hM (latticeNorm n) ?_⟩
  rw [latticeNorm_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
  have hcoord : M ≤ (n r₀ : ℕ) := by simp [n]
  have hrest : 1 ≤ ∏ r ∈ Finset.univ.erase r₀, (n r : ℕ) :=
    Finset.one_le_prod fun r _ ↦ (n r).pos
  exact hcoord.trans (Nat.le_mul_of_pos_right _ hrest)

private theorem mem_latticeAtTop_iff {d : ℕ} {s : Set (Lattice d)} :
    s ∈ latticeAtTop d ↔ ∃ N : ℕ, ∀ n : Lattice d, N ≤ latticeNorm n → n ∈ s := by
  rw [latticeAtTop_def, Filter.mem_comap]
  constructor
  · rintro ⟨t, ht, hsub⟩
    obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp ht
    exact ⟨N, fun n hn ↦ hsub (hN (latticeNorm n) hn)⟩
  · rintro ⟨N, hN⟩
    exact ⟨Set.Ici N, Filter.Ici_mem_atTop N, fun n hn ↦ hN n hn⟩

/-- Filter convergence characterization along `latticeAtTop d`. -/
theorem tendsto_latticeAtTop_iff {α : Type*} {d : ℕ} {f : Lattice d → α} {l : Filter α} :
    Tendsto f (latticeAtTop d) l ↔
      ∀ s ∈ l, ∃ N : ℕ, ∀ n : Lattice d, N ≤ latticeNorm n → f n ∈ s := by
  simp only [Filter.Tendsto, Filter.le_def, Filter.mem_map, mem_latticeAtTop_iff]
  rfl

/-- Characterization of convergence to `0` along `latticeAtTop d` in a seminormed group. -/
theorem tendsto_latticeAtTop_nhds_zero_iff {E : Type*} [SeminormedAddCommGroup E] {d : ℕ}
    {f : Lattice d → E} :
    Tendsto f (latticeAtTop d) (𝓝 0) ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : Lattice d, N ≤ latticeNorm n → ‖f n‖ < ε := by
  rw [Metric.tendsto_nhds]
  simp only [dist_zero_right, Filter.Eventually, mem_latticeAtTop_iff, Set.mem_ofPred_eq]

private theorem log_two_mul_div_sqrt_nonneg (m : ℕ) (hm : 1 ≤ m) :
    0 ≤ Real.log (2 * (m : ℝ)) / Real.sqrt (m : ℝ) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have h2m : (1 : ℝ) ≤ 2 * (m : ℝ) := by linarith
  exact div_nonneg (Real.log_nonneg h2m) (Real.sqrt_nonneg _)

private theorem log_two_mul_div_sqrt_le (m : ℕ) (hm : 1 ≤ m) :
    Real.log (2 * (m : ℝ)) / Real.sqrt (m : ℝ) ≤
      8 / Real.sqrt (Real.sqrt (m : ℝ)) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  let u : ℝ := Real.sqrt (Real.sqrt (m : ℝ))
  have hu1 : 1 ≤ u := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hm1)
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  have hu2 : u ^ 2 = Real.sqrt (m : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hu4 : u ^ 4 = (m : ℝ) := by
    calc
      u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (m : ℝ)) ^ 2 := by rw [hu2]
      _ = (m : ℝ) := Real.sq_sqrt (by positivity)
  have hlog : Real.log (2 * (m : ℝ)) = Real.log 2 + 4 * Real.log u := by
    have h2m_eq : (2 : ℝ) * (m : ℝ) = 2 * u ^ 4 := by rw [hu4]
    rw [h2m_eq, Real.log_mul (by norm_num) (pow_ne_zero 4 hu0.ne'), Real.log_pow]
    push_cast
    ring
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlogu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu0
  have hnum : Real.log (2 * (m : ℝ)) ≤ 8 * u := by linarith
  have hden : Real.sqrt (m : ℝ) = u * u := by rw [← hu2, sq]
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) hu0, hden]
  calc
    Real.log (2 * (m : ℝ)) * u ≤ (8 * u) * u := mul_le_mul_of_nonneg_right hnum hu0.le
    _ = 8 * (u * u) := by ring

private theorem log_two_mul_div_sqrt_le_eight (m : ℕ) (hm : 1 ≤ m) :
    Real.log (2 * (m : ℝ)) / Real.sqrt (m : ℝ) ≤ 8 := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hu1 : 1 ≤ Real.sqrt (Real.sqrt (m : ℝ)) :=
    Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hm1)
  exact (log_two_mul_div_sqrt_le m hm).trans (div_le_self (by norm_num) hu1)

private theorem exists_coord_ge_of_pow_le_latticeNorm {d : ℕ} (hd : 0 < d) (K : ℕ)
    (n : Lattice d) (hn : K ^ d ≤ latticeNorm n) :
    ∃ r₀ : Fin d, K ≤ (n r₀ : ℕ) := by
  by_contra h
  push Not at h
  have hlt : latticeNorm n < K ^ d := by
    rw [latticeNorm_def]
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    have hprod : ∏ r : Fin d, (n r : ℕ) < ∏ _r : Fin d, K :=
      Finset.prod_lt_prod_of_nonempty₀ (fun r _ ↦ (n r).pos) (fun r _ ↦ h r) hne
    simpa using hprod
  exact (not_le_of_gt hlt) hn

/-- For $d \ge 1$, the ratio $\bigl(\prod_{r=1}^d \log(2 n_r)\bigr) / |\mathbf{n}|^{1/2}$ converges
to $0$ along $|\mathbf{n}| \to \infty$. -/
theorem tendsto_prod_log_div_sqrt_latticeAtTop {d : ℕ} (hd : 0 < d) :
    Tendsto
      (fun n : Lattice d ↦
        (∏ r : Fin d, Real.log (2 * ((n r : ℕ) : ℝ))) / Real.sqrt (latticeNorm n))
      (latticeAtTop d) (𝓝 0) := by
  rw [tendsto_latticeAtTop_nhds_zero_iff]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (max (1 : ℝ) (((8 : ℝ) ^ d / ε) ^ 4))
  have hK1_real : (1 : ℝ) < (K : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK
  have hK1 : 1 ≤ K := by exact_mod_cast hK1_real.le
  have hK_pow : ((8 : ℝ) ^ d / ε) ^ 4 < (K : ℝ) := lt_of_le_of_lt (le_max_right _ _) hK
  let uK : ℝ := Real.sqrt (Real.sqrt (K : ℝ))
  have huK_pos : 0 < uK := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have huK4 : uK ^ 4 = (K : ℝ) := by
    have h1 : uK ^ 2 = Real.sqrt (K : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
    calc
      uK ^ 4 = (uK ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (K : ℝ)) ^ 2 := by rw [h1]
      _ = (K : ℝ) := Real.sq_sqrt (by positivity)
  have hratio_lt : (8 : ℝ) ^ d / ε < uK := by
    rw [← huK4] at hK_pow
    exact lt_of_pow_lt_pow_left₀ 4 huK_pos.le hK_pow
  have hbound_lt : (8 : ℝ) ^ d / uK < ε := (div_lt_comm₀ huK_pos hε).mpr hratio_lt
  refine ⟨K ^ d, fun n hn ↦ ?_⟩
  obtain ⟨r₀, hr₀⟩ := exists_coord_ge_of_pow_le_latticeNorm hd K n hn
  let g : Fin d → ℝ := fun r ↦ Real.log (2 * ((n r : ℕ) : ℝ)) / Real.sqrt ((n r : ℕ) : ℝ)
  have hg_nonneg : ∀ r : Fin d, 0 ≤ g r := fun r ↦
    log_two_mul_div_sqrt_nonneg (n r : ℕ) (n r).pos
  have hsqrt_prod :
      Real.sqrt ((latticeNorm n : ℕ) : ℝ) = ∏ r : Fin d, Real.sqrt ((n r : ℕ) : ℝ) := by
    rw [latticeNorm_def, Nat.cast_prod]
    have hsub : ∀ s : Finset (Fin d),
        Real.sqrt (∏ r ∈ s, ((n r : ℕ) : ℝ)) = ∏ r ∈ s, Real.sqrt ((n r : ℕ) : ℝ) := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Real.sqrt_mul (by positivity), ih, Finset.prod_insert ha]
    exact hsub Finset.univ
  have hval_eq :
      (∏ r : Fin d, Real.log (2 * ((n r : ℕ) : ℝ))) / Real.sqrt (latticeNorm n) =
        ∏ r : Fin d, g r := by
    rw [hsqrt_prod, Finset.prod_div_distrib]
  have hval_nonneg : 0 ≤ ∏ r : Fin d, g r :=
    Finset.prod_nonneg fun r _ ↦ hg_nonneg r
  rw [hval_eq, Real.norm_of_nonneg hval_nonneg]
  rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ r₀)]
  have hu_le : uK ≤ Real.sqrt (Real.sqrt ((n r₀ : ℕ) : ℝ)) :=
    Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (Nat.cast_le.mpr hr₀))
  have hr₀_le : g r₀ ≤ 8 / uK :=
    (log_two_mul_div_sqrt_le (n r₀ : ℕ) (n r₀).pos).trans
      (div_le_div_of_nonneg_left (by norm_num) huK_pos hu_le)
  have hrest_le : ∏ r ∈ Finset.univ.erase r₀, g r ≤ (8 : ℝ) ^ (d - 1) := by
    calc
      ∏ r ∈ Finset.univ.erase r₀, g r
          ≤ ∏ _r ∈ Finset.univ.erase r₀, (8 : ℝ) :=
        Finset.prod_le_prod₀ (fun r _ ↦ hg_nonneg r)
          (fun r _ ↦ log_two_mul_div_sqrt_le_eight (n r : ℕ) (n r).pos)
      _ = (8 : ℝ) ^ (Finset.univ.erase r₀).card := by simp
      _ = (8 : ℝ) ^ (d - 1) := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_fin]
  have hrest_nonneg : 0 ≤ ∏ r ∈ Finset.univ.erase r₀, g r :=
    Finset.prod_nonneg fun r _ ↦ hg_nonneg r
  have hprod_le : g r₀ * ∏ r ∈ Finset.univ.erase r₀, g r ≤ (8 : ℝ) ^ d / uK := by
    calc
      g r₀ * ∏ r ∈ Finset.univ.erase r₀, g r
          ≤ (8 / uK) * (8 : ℝ) ^ (d - 1) :=
        mul_le_mul hr₀_le hrest_le hrest_nonneg (by positivity)
      _ = (8 * (8 : ℝ) ^ (d - 1)) / uK := by ring
      _ = (8 : ℝ) ^ d / uK := by
        have hd1 : 1 + (d - 1) = d := by omega
        have hpow : (8 : ℝ) * (8 : ℝ) ^ (d - 1) = (8 : ℝ) ^ d := by
          conv_rhs => rw [← hd1, pow_add, pow_one]
        rw [hpow]
  exact hprod_le.trans_lt hbound_lt

/-! ### Cesàro uniform integrability -/

/-- The Cesàro tail average
$\frac{1}{|\mathbf{n}|} \sum_{\mathbf{i} \prec \mathbf{n}}
\mathbb{E}\bigl(|X_{\mathbf{i}}| \mathbf{1}_{\{|X_{\mathbf{i}}| > a\}}\bigr)$
valued in `ℝ≥0∞`. -/
noncomputable def cesaroTailAvg {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (X : Lattice d → Ω → ℝ) (μ : Measure Ω) (a : ℝ) (n : Lattice d) : ℝ≥0∞ :=
  (latticeNorm n : ℝ≥0∞)⁻¹ * ∑ i ∈ latticeIic n, ∫⁻ ω in {ω | a < |X i ω|}, ‖X i ω‖ₑ ∂μ

/-- A $d$-dimensional array of real-valued random variables
$\{X_{\mathbf{n}}, \mathbf{n} \in \mathbb{Z}^d_+\}$ is uniformly integrable in the Cesàro sense
if $\lim_{a \to \infty} \sup_{\mathbf{n} \in \mathbb{Z}^d_+} \frac{1}{|\mathbf{n}|}
\sum_{\mathbf{i} \prec \mathbf{n}}
\mathbb{E}\bigl(|X_{\mathbf{i}}| \mathbf{1}_{\{|X_{\mathbf{i}}| > a\}}\bigr) = 0$. -/
def CesaroUniformIntegrable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (X : Lattice d → Ω → ℝ) (μ : Measure Ω) : Prop :=
  Tendsto (fun a : ℝ ↦ ⨆ n : Lattice d, cesaroTailAvg X μ a n) atTop (𝓝 0)

/-- Definitional unfolding of `cesaroTailAvg`. -/
theorem cesaroTailAvg_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (X : Lattice d → Ω → ℝ) (μ : Measure Ω) (a : ℝ) (n : Lattice d) :
    cesaroTailAvg X μ a n =
      (latticeNorm n : ℝ≥0∞)⁻¹ * ∑ i ∈ latticeIic n, ∫⁻ ω in {ω | a < |X i ω|}, ‖X i ω‖ₑ ∂μ :=
  rfl

/-- Definitional unfolding of `CesaroUniformIntegrable`. -/
theorem cesaroUniformIntegrable_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (X : Lattice d → Ω → ℝ) (μ : Measure Ω) :
    CesaroUniformIntegrable X μ ↔
      Tendsto (fun a : ℝ ↦ ⨆ n : Lattice d, cesaroTailAvg X μ a n) atTop (𝓝 0) :=
  Iff.rfl

/-- Antitonicity of `cesaroTailAvg` in the truncation threshold `a`. -/
theorem cesaroTailAvg_antitone {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : Lattice d → Ω → ℝ} {μ : Measure Ω} {a₁ a₂ : ℝ} {n : Lattice d} (ha : a₁ ≤ a₂) :
    cesaroTailAvg X μ a₂ n ≤ cesaroTailAvg X μ a₁ n := by
  rw [cesaroTailAvg_def, cesaroTailAvg_def]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ lintegral_mono_set fun ω hω ↦ ha.trans_lt hω) zero_le

/-- Epsilon-threshold characterization of `CesaroUniformIntegrable` in `ℝ≥0∞`. -/
theorem cesaroUniformIntegrable_iff_forall_lt {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : Lattice d → Ω → ℝ} {μ : Measure Ω} :
    CesaroUniformIntegrable X μ ↔
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ a : ℝ, ∀ n : Lattice d, cesaroTailAvg X μ a n < ε := by
  rw [cesaroUniformIntegrable_def]
  constructor
  · intro hCUI ε hε
    have hev : ∀ᶠ a in atTop, (⨆ n : Lattice d, cesaroTailAvg X μ a n) < ε :=
      hCUI.eventually (Iio_mem_nhds hε)
    obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp hev
    exact ⟨a, fun n ↦ (le_iSup (fun m ↦ cesaroTailAvg X μ a m) n).trans_lt (ha a le_rfl)⟩
  · intro h
    refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
    obtain ⟨a, ha⟩ := h ε hε
    refine Filter.eventually_atTop.mpr ⟨a, fun b hab ↦ iSup_le fun n ↦ ?_⟩
    exact (cesaroTailAvg_antitone hab).trans (ha n).le

/-- Positive-threshold characterization of `CesaroUniformIntegrable` in `ℝ≥0∞`. -/
theorem cesaroUniformIntegrable_iff_forall_pos_lt {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : Lattice d → Ω → ℝ} {μ : Measure Ω} :
    CesaroUniformIntegrable X μ ↔
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ a : ℝ, 0 < a ∧ ∀ n : Lattice d, cesaroTailAvg X μ a n < ε := by
  rw [cesaroUniformIntegrable_iff_forall_lt]
  constructor
  · intro h ε hε
    obtain ⟨a, ha⟩ := h ε hε
    refine ⟨max a 1, lt_of_lt_of_le zero_lt_one (le_max_right a 1), fun n ↦ ?_⟩
    exact (cesaroTailAvg_antitone (le_max_left a 1)).trans_lt (ha n)
  · intro h ε hε
    obtain ⟨a, _, ha⟩ := h ε hε
    exact ⟨a, ha⟩

/-- Every Cesàro uniformly integrable array of `AEStronglyMeasurable` random variables on a
finite measure space consists of `Integrable` random variables. -/
theorem CesaroUniformIntegrable.integrable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : Lattice d → Ω → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hX : ∀ n, AEStronglyMeasurable (X n) μ) (hCUI : CesaroUniformIntegrable X μ) :
    ∀ n, Integrable (X n) μ := by
  obtain ⟨a, _, ha⟩ := cesaroUniformIntegrable_iff_forall_pos_lt.mp hCUI 1 zero_lt_one
  intro n
  refine ⟨hX n, ?_⟩
  let s : Set Ω := {ω | a < |X n ω|}
  have htail_lt :
      (latticeNorm n : ℝ≥0∞)⁻¹ * ∫⁻ ω in s, ‖X n ω‖ₑ ∂μ < 1 := by
    have hsingle :
        ∫⁻ ω in s, ‖X n ω‖ₑ ∂μ ≤
          ∑ i ∈ latticeIic n, ∫⁻ ω in {ω | a < |X i ω|}, ‖X i ω‖ₑ ∂μ :=
      Finset.single_le_sum (f := fun i ↦ ∫⁻ ω in {ω | a < |X i ω|}, ‖X i ω‖ₑ ∂μ)
        (fun _ _ ↦ zero_le) (self_mem_latticeIic n)
    have hmul :
        (latticeNorm n : ℝ≥0∞)⁻¹ * ∫⁻ ω in s, ‖X n ω‖ₑ ∂μ ≤ cesaroTailAvg X μ a n := by
      rw [cesaroTailAvg_def]
      exact mul_le_mul_of_nonneg_left hsingle zero_le
    exact hmul.trans_lt (ha n)
  have htail_top : ∫⁻ ω in s, ‖X n ω‖ₑ ∂μ < ⊤ := by
    have hn0 : (latticeNorm n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (latticeNorm_ne_zero n)
    have hn_top : (latticeNorm n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (latticeNorm n)
    calc
      ∫⁻ ω in s, ‖X n ω‖ₑ ∂μ
          = (latticeNorm n : ℝ≥0∞) * ((latticeNorm n : ℝ≥0∞)⁻¹ * ∫⁻ ω in s, ‖X n ω‖ₑ ∂μ) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hn0 hn_top, one_mul]
      _ ≤ (latticeNorm n : ℝ≥0∞) * 1 := mul_le_mul_of_nonneg_left htail_lt.le zero_le
      _ = (latticeNorm n : ℝ≥0∞) := mul_one _
      _ < ⊤ := ENNReal.natCast_lt_top (latticeNorm n)
  have hs_null : NullMeasurableSet s μ :=
    nullMeasurableSet_lt aemeasurable_const (hX n).norm.aemeasurable
  have hpt : ∀ ω, ‖X n ω‖ₑ ≤ ENNReal.ofReal a + s.indicator (fun ω ↦ ‖X n ω‖ₑ) ω := by
    intro ω
    by_cases hω : ω ∈ s
    · rw [Set.indicator_of_mem hω]
      exact le_add_self
    · rw [Set.indicator_of_notMem hω, add_zero, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_of_not_gt hω)
  calc
    ∫⁻ ω, ‖X n ω‖ₑ ∂μ
        ≤ ∫⁻ ω, (ENNReal.ofReal a + s.indicator (fun ω ↦ ‖X n ω‖ₑ) ω) ∂μ :=
      lintegral_mono hpt
    _ = (∫⁻ _ω, ENNReal.ofReal a ∂μ) + ∫⁻ ω, s.indicator (fun ω ↦ ‖X n ω‖ₑ) ω ∂μ :=
      lintegral_add_left measurable_const _
    _ = ENNReal.ofReal a * μ Set.univ + ∫⁻ ω in s, ‖X n ω‖ₑ ∂μ := by
      rw [lintegral_const, lintegral_indicator₀ hs_null]
    _ < ⊤ := ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ), htail_top⟩

private theorem cesaroTailAvg_eq_ofReal {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : Lattice d → Ω → ℝ} {μ : Measure Ω}
    (hX : ∀ n, AEStronglyMeasurable (X n) μ) (hint : ∀ n, Integrable (X n) μ)
    (a : ℝ) (n : Lattice d) :
    cesaroTailAvg X μ a n =
      ENNReal.ofReal ((latticeNorm n : ℝ)⁻¹ *
        ∑ i ∈ latticeIic n, ∫ ω, |X i ω| * Set.indicator (Set.Ioi a) 1 |X i ω| ∂μ) := by
  have hterm : ∀ i : Lattice d,
      ∫⁻ ω in {ω | a < |X i ω|}, ‖X i ω‖ₑ ∂μ =
        ENNReal.ofReal (∫ ω, |X i ω| * Set.indicator (Set.Ioi a) 1 |X i ω| ∂μ) := by
    intro i
    let s : Set Ω := {ω | a < |X i ω|}
    let f : Ω → ℝ := fun ω ↦ |X i ω| * Set.indicator (Set.Ioi a) 1 |X i ω|
    have hf_eq : ∀ ω, f ω = s.indicator (fun ω ↦ |X i ω|) ω := by
      intro ω
      by_cases hω : a < |X i ω|
      · have hm : ω ∈ s := hω
        have hi : |X i ω| ∈ Set.Ioi a := hω
        simp [f, hm, hi]
      · have hm : ω ∉ s := hω
        have hi : |X i ω| ∉ Set.Ioi a := hω
        simp [f, hm, hi]
    have hf_nonneg : 0 ≤ᵐ[μ] f := ae_of_all μ fun ω ↦ by
      rw [hf_eq ω]
      exact Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) _
    have hf_meas : AEStronglyMeasurable f μ := by
      have h1 : AEStronglyMeasurable (fun ω ↦ |X i ω|) μ := (hX i).norm
      have h2 : AEStronglyMeasurable (fun ω ↦ Set.indicator (Set.Ioi a) (1 : ℝ → ℝ) |X i ω|) μ :=
        (measurable_const.indicator measurableSet_Ioi).comp_aemeasurable
          (hX i).norm.aemeasurable |>.aestronglyMeasurable
      exact h1.mul h2
    have hf_bound : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ ‖X i ω‖ := ae_of_all μ fun ω ↦ by
      rw [hf_eq ω, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hω : ω ∈ s
      · rw [Set.indicator_of_mem hω, abs_abs]
      · rw [Set.indicator_of_notMem hω, abs_zero]
        exact abs_nonneg _
    have hf_int : Integrable f μ := (hint i).mono hf_meas hf_bound
    have hs_null : NullMeasurableSet s μ :=
      nullMeasurableSet_lt aemeasurable_const (hX i).norm.aemeasurable
    have hofReal_eq : (fun ω ↦ ENNReal.ofReal (f ω)) = s.indicator (fun ω ↦ ‖X i ω‖ₑ) := by
      ext ω
      rw [hf_eq ω]
      by_cases hω : ω ∈ s
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, Real.eNorm_eq_ofReal_abs]
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, ENNReal.ofReal_zero]
    rw [ofReal_integral_eq_lintegral_ofReal hf_int hf_nonneg, hofReal_eq,
      lintegral_indicator₀ hs_null]
  have hsum_nonneg : ∀ i ∈ latticeIic n,
      0 ≤ ∫ ω, |X i ω| * Set.indicator (Set.Ioi a) 1 |X i ω| ∂μ := by
    intro i _
    refine integral_nonneg fun ω ↦ ?_
    exact mul_nonneg (abs_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  rw [cesaroTailAvg_def]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg hsum_nonneg,
    ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hn_pos : (0 : ℝ) < (latticeNorm n : ℝ) := Nat.cast_pos.mpr (latticeNorm_pos n)
  rw [ENNReal.ofReal_inv_of_pos hn_pos, ENNReal.ofReal_natCast]

/-- Real Bochner-integral characterization of `CesaroUniformIntegrable` on a finite measure
space. -/
theorem cesaroUniformIntegrable_iff_real {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : Lattice d → Ω → ℝ} {μ : Measure Ω}
    (hX : ∀ n, AEStronglyMeasurable (X n) μ) (hint : ∀ n, Integrable (X n) μ) :
    CesaroUniformIntegrable X μ ↔
      ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧ ∀ n : Lattice d,
        (latticeNorm n : ℝ)⁻¹ *
          ∑ i ∈ latticeIic n, ∫ ω, |X i ω| * Set.indicator (Set.Ioi a) 1 |X i ω| ∂μ < ε := by
  rw [cesaroUniformIntegrable_iff_forall_pos_lt]
  constructor
  · intro h ε hε
    obtain ⟨a, ha0, ha⟩ := h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
    refine ⟨a, ha0, fun n ↦ ?_⟩
    have hn := ha n
    rw [cesaroTailAvg_eq_ofReal hX hint a n] at hn
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mp hn
  · intro h ε hε
    let δ : ℝ := if ε = ⊤ then 1 else ε.toReal
    have hδ : 0 < δ := by
      by_cases htop : ε = ⊤
      · simp [δ, htop]
      · simp only [δ, htop, ↓reduceIte]
        exact ENNReal.toReal_pos hε.ne' htop
    have hδ_le : ENNReal.ofReal δ ≤ ε := by
      by_cases htop : ε = ⊤
      · simp [δ, htop]
      · simp only [δ, htop, ↓reduceIte, ENNReal.ofReal_toReal htop, le_rfl]
    obtain ⟨a, ha0, ha⟩ := h δ hδ
    refine ⟨a, ha0, fun n ↦ ?_⟩
    rw [cesaroTailAvg_eq_ofReal hX hint a n]
    exact ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr (ha n)).trans_le hδ_le

/-- Almost-everywhere congruence of `cesaroTailAvg`. -/
theorem cesaroTailAvg_congr_ae {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X Y : Lattice d → Ω → ℝ} {μ : Measure Ω} (hXY : ∀ n, X n =ᵐ[μ] Y n)
    (a : ℝ) (n : Lattice d) :
    cesaroTailAvg X μ a n = cesaroTailAvg Y μ a n := by
  rw [cesaroTailAvg_def, cesaroTailAvg_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hset : ({ω | a < |X i ω|} : Set Ω) =ᵐ[μ] {ω | a < |Y i ω|} :=
    (hXY i).mono fun ω hω ↦ by simp [hω]
  rw [Measure.restrict_congr_set hset]
  refine lintegral_congr_ae (ae_restrict_of_ae ((hXY i).mono fun ω hω ↦ ?_))
  dsimp only
  rw [hω]

/-- Almost-everywhere invariance of `CesaroUniformIntegrable`. -/
theorem cesaroUniformIntegrable_congr_ae {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X Y : Lattice d → Ω → ℝ} {μ : Measure Ω} (hXY : ∀ n, X n =ᵐ[μ] Y n) :
    CesaroUniformIntegrable X μ ↔ CesaroUniformIntegrable Y μ := by
  simp only [cesaroUniformIntegrable_def, cesaroTailAvg_congr_ae hXY]

end Papers.arxiv_2207_11487
