module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ron Ofir, Thomas Kriecherbauer, Lars Grüne, and Michael Margaliot, "On the gain of entrainment in
the n-dimensional ribosome flow model", arXiv:2210.10404, https://arxiv.org/abs/2210.10404
(J. R. Soc. Interface 20 (2023), DOI: 10.1098/rsif.2022.0763). Original paper copyright (c) 2023
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2210_10404.Entrainment

/-!
# RFM Non-Degeneracy Criteria and Concrete Examples

This module formalizes degenerate versus non-degenerate periodic solutions of the $n$-dimensional
Ribosome Flow Model (RFM), establishes general non-degeneracy criteria for boundary-modulated RFMs,
and analyzes the concrete periodic RFM rate families from the source paper:

1. **Degenerate and non-degenerate periodic solutions**:
   `Papers.«arxiv-2210.10404».IsRFMDegenerateSol` holds when some
   coordinate trajectory $t \mapsto \gamma_k(t)$ is constant on $\mathbb{R}$, and
   `Papers.«arxiv-2210.10404».IsRFMNonDegenerateSol` is its negation, together with period-interval
   reduction on
   `Set.Ico 0 T` and a coordinate witness helper.
2. **Boundary-modulated non-degeneracy criteria**: for any $n \ge 1$ and continuous, strictly
   positive, $T$-periodic transition rates (`0 < T`),
   `Papers.«arxiv-2210.10404».isRFMNonDegenerateSol_of_const_tail`
   (constant $u_1, \dots, u_n$ and non-constant $u_0$) and
   `Papers.«arxiv-2210.10404».isRFMNonDegenerateSol_of_const_init` (constant $u_0, \dots, u_{n-1}$
   and non-constant $u_n$)
   prove that `Papers.«arxiv-2210.10404».rfmPeriodicSol T u` has no constant coordinate.
3. **Concrete $n = 3$, $2\pi$-periodic RFM**: `Papers.«arxiv-2210.10404».rfmExampleDim3Rates`
   defines the $2\pi$-periodic
   transition rates $(3 + \cos(t + 5), 1, 4 + 2\sin(t - 4), 2 - \cos(t - 1))$, establishes
   positivity, continuity, periodicity, existence-uniqueness of its $2\pi$-periodic solution in
   `Papers.«arxiv-2210.10404».rfmOpenCube 3`, exact period averages `(3, 1, 4, 2)`, closed-form
   constant-rate equilibrium
   coordinate $e_3 = (25 - \sqrt{193}) / 36$, closed-form constant production rate
   $R_C = (25 - \sqrt{193}) / 18$, and tight rational enclosures matching four-digit approximations.
4. **Cosine-modulated $1$-periodic rate family**: `Papers.«arxiv-2210.10404».rfmCosineRate` models
   $\bar{u} + A \cos(2\pi t + \varphi)$ with positivity for $|A| < \bar{u}$, continuity,
   $1$-periodicity, period average $\bar{u}$, non-constancy for $A \ne 0$, and non-degeneracy
   instantiations for boundary-modulated $n$-dimensional RFMs.

## Main declarations

- `Papers.«arxiv-2210.10404».IsRFMDegenerateSol`,
  `Papers.«arxiv-2210.10404».isRFMDegenerateSol_def`,
  `Papers.«arxiv-2210.10404».isRFMDegenerateSol_iff`,
  `Papers.«arxiv-2210.10404».IsRFMNonDegenerateSol`,
  `Papers.«arxiv-2210.10404».isRFMNonDegenerateSol_def`,
  `Papers.«arxiv-2210.10404».isRFMNonDegenerateSol_iff`,
  `Papers.«arxiv-2210.10404».isRFMDegenerateSol_iff_forall_mem_Ico`,
  `Papers.«arxiv-2210.10404».IsRFMNonDegenerateSol.exists_ne_of_const`:
  degenerate and non-degenerate periodic RFM solution predicates and period-interval equivalences.
- `Papers.«arxiv-2210.10404».isRFMNonDegenerateSol_of_const_tail`,
  `Papers.«arxiv-2210.10404».isRFMNonDegenerateSol_of_const_init`: general
  non-degeneracy theorems for initiation-modulated and exit-modulated $n$-dimensional RFMs.
- `Papers.«arxiv-2210.10404».rfmExampleDim3Rates`,
  `Papers.«arxiv-2210.10404».rfmExampleDim3Rates_def`,
  `Papers.«arxiv-2210.10404».rfmExampleDim3Rates_zero`,
  `Papers.«arxiv-2210.10404».rfmExampleDim3Rates_one`,
  `Papers.«arxiv-2210.10404».rfmExampleDim3Rates_two`,
  `Papers.«arxiv-2210.10404».rfmExampleDim3Rates_three`,
  `Papers.«arxiv-2210.10404».rfmExampleDim3Rates_pos`,
  `Papers.«arxiv-2210.10404».rfmExampleDim3Rates_continuous`,
  `Papers.«arxiv-2210.10404».rfmExampleDim3Rates_periodic`,
  `Papers.«arxiv-2210.10404».existsUnique_rfmExampleDim3PeriodicSol`,
  `Papers.«arxiv-2210.10404».rfmRateAverage_rfmExampleDim3Rates`,
  `Papers.«arxiv-2210.10404».rfmEquilibrium_rfmExampleDim3_last`,
  `Papers.«arxiv-2210.10404».rfmConstantProductionRate_rfmExampleDim3`,
  `Papers.«arxiv-2210.10404».rfmEquilibrium_rfmExampleDim3_last_bounds`,
  `Papers.«arxiv-2210.10404».rfmConstantProductionRate_rfmExampleDim3_bounds`: concrete
  $3$-dimensional $2\pi$-periodic
  RFM rates, periodic solution existence-uniqueness, exact averaged equilibrium, and rational
  bounds.
- `Papers.«arxiv-2210.10404».rfmCosineRate`, `Papers.«arxiv-2210.10404».rfmCosineRate_def`,
  `Papers.«arxiv-2210.10404».rfmCosineRate_pos`,
  `Papers.«arxiv-2210.10404».rfmCosineRate_continuous`,
  `Papers.«arxiv-2210.10404».rfmCosineRate_periodic`,
  `Papers.«arxiv-2210.10404».periodAverage_rfmCosineRate`,
  `Papers.«arxiv-2210.10404».rfmCosineRate_not_const`,
  `Papers.«arxiv-2210.10404».isRFMNonDegenerateSol_rfmCosineRate_zero`,
  `Papers.«arxiv-2210.10404».isRFMNonDegenerateSol_rfmCosineRate_last`: cosine-modulated
  $1$-periodic rate family and
  boundary-modulated non-degeneracy instances.

## Source correspondence

Source: `main.tex` (`arXiv:2210.10404`):
- Section 2 (Examples 2–3, `\label{exa:n3}` and subsequent $R_C$ computation):
  `Papers.«arxiv-2210.10404».rfmExampleDim3Rates`,
  `Papers.«arxiv-2210.10404».existsUnique_rfmExampleDim3PeriodicSol`,
  `Papers.«arxiv-2210.10404».rfmRateAverage_rfmExampleDim3Rates`,
  `Papers.«arxiv-2210.10404».rfmEquilibrium_rfmExampleDim3_last`,
  `Papers.«arxiv-2210.10404».rfmConstantProductionRate_rfmExampleDim3`,
  `Papers.«arxiv-2210.10404».rfmEquilibrium_rfmExampleDim3_last_bounds`,
  `Papers.«arxiv-2210.10404».rfmConstantProductionRate_rfmExampleDim3_bounds`.
- Section 3 (Definition 1): `Papers.«arxiv-2210.10404».IsRFMDegenerateSol`,
  `Papers.«arxiv-2210.10404».IsRFMNonDegenerateSol`,
  `Papers.«arxiv-2210.10404».isRFMDegenerateSol_iff_forall_mem_Ico`,
  `Papers.«arxiv-2210.10404».IsRFMNonDegenerateSol.exists_ne_of_const`.
- Section 3 (Example 4, `\label{exa:random}`): `Papers.«arxiv-2210.10404».rfmCosineRate`,
  `Papers.«arxiv-2210.10404».rfmCosineRate_pos`,
  `Papers.«arxiv-2210.10404».rfmCosineRate_continuous`,
  `Papers.«arxiv-2210.10404».rfmCosineRate_periodic`,
  `Papers.«arxiv-2210.10404».periodAverage_rfmCosineRate`,
  `Papers.«arxiv-2210.10404».rfmCosineRate_not_const`.
-/

@[expose] public section

open Filter Function MeasureTheory Set

namespace Papers.arxiv_2210_10404

open ODE Dynamics

/-! ## Degenerate and Non-Degenerate Periodic Solutions -/

section Degeneracy

/-- A trajectory `γ : ℝ → EuclideanSpace ℝ (Fin n)` is **degenerate** if there exists a coordinate
index `k : Fin n` such that `t ↦ γ t k` is constant on `ℝ`. -/
def IsRFMDegenerateSol {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ k : Fin n, ∃ c : ℝ, ∀ t : ℝ, γ t k = c

/-- Defining equality for `Papers.«arxiv-2210.10404».IsRFMDegenerateSol`. -/
theorem isRFMDegenerateSol_def {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsRFMDegenerateSol γ = (∃ k : Fin n, ∃ c : ℝ, ∀ t : ℝ, γ t k = c) := rfl

/-- Coordinatewise characterization of `Papers.«arxiv-2210.10404».IsRFMDegenerateSol`. -/
@[simp, grind =]
theorem isRFMDegenerateSol_iff {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsRFMDegenerateSol γ ↔ ∃ k : Fin n, ∃ c : ℝ, ∀ t : ℝ, γ t k = c := Iff.rfl

/-- A trajectory `γ : ℝ → EuclideanSpace ℝ (Fin n)` is **non-degenerate** if none of its coordinates
`t ↦ γ t k` is constant on `ℝ`. -/
def IsRFMNonDegenerateSol {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ¬ IsRFMDegenerateSol γ

/-- Defining equality for `Papers.«arxiv-2210.10404».IsRFMNonDegenerateSol`. -/
theorem isRFMNonDegenerateSol_def {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsRFMNonDegenerateSol γ = ¬ IsRFMDegenerateSol γ := rfl

/-- Coordinatewise characterization of `Papers.«arxiv-2210.10404».IsRFMNonDegenerateSol`. -/
@[simp, grind =]
theorem isRFMNonDegenerateSol_iff {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsRFMNonDegenerateSol γ ↔ ∀ k : Fin n, ¬ ∃ c : ℝ, ∀ t : ℝ, γ t k = c :=
  not_exists

/-- For a `T`-periodic trajectory `γ` with `0 < T`, `Papers.«arxiv-2210.10404».IsRFMDegenerateSol γ`
holds if and only if some coordinate `k : Fin n` is constant on the single period `Set.Ico 0 T`. -/
theorem isRFMDegenerateSol_iff_forall_mem_Ico {n : ℕ} {T : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hT : 0 < T) (hγ : Periodic γ T) :
    IsRFMDegenerateSol γ ↔ ∃ k : Fin n, ∃ c : ℝ, ∀ t ∈ Ico 0 T, γ t k = c := by
  constructor
  · rintro ⟨k, c, hc⟩
    exact ⟨k, c, fun t _ ↦ hc t⟩
  · rintro ⟨k, c, hc⟩
    refine ⟨k, c, fun t ↦ ?_⟩
    let m : ℤ := ⌊t / T⌋
    let s : ℝ := t - (m : ℝ) * T
    have hs0 : 0 ≤ s := by
      have h1 : (m : ℝ) ≤ t / T := Int.floor_le (t / T)
      have h2 : (m : ℝ) * T ≤ t := (le_div_iff₀ hT).mp h1
      dsimp only [s]
      linarith
    have hsT : s < T := by
      have h1 : t / T < (m : ℝ) + 1 := Int.lt_floor_add_one (t / T)
      have h2 : t < ((m : ℝ) + 1) * T := (div_lt_iff₀ hT).mp h1
      dsimp only [s]
      linarith
    have hshift : γ t = γ s := by
      simpa only [s, sub_add_cancel] using hγ.int_mul m s
    rw [hshift]
    exact hc s ⟨hs0, hsT⟩

/-- If `γ` is non-degenerate, then for every coordinate `k : Fin n` and every value `c : ℝ`, there
exists some time `t : ℝ` where `γ t k ≠ c`. -/
theorem IsRFMNonDegenerateSol.exists_ne_of_const {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : IsRFMNonDegenerateSol γ) (k : Fin n) (c : ℝ) : ∃ t : ℝ, γ t k ≠ c := by
  by_contra h
  push Not at h
  exact hγ ⟨k, c, h⟩

end Degeneracy

/-! ## General Non-Degeneracy Criteria for Boundary-Modulated RFMs -/

section NonDegeneracyCriteria

private noncomputable def reindexCLM {n m : ℕ} (idx : Fin m → Fin n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j ↦ EuclideanSpace.proj (idx j))

private theorem reindexCLM_apply {n m : ℕ} (idx : Fin m → Fin n) (x : EuclideanSpace ℝ (Fin n))
    (j : Fin m) :
    reindexCLM idx x j = x (idx j) := rfl

private theorem rfmExtState_reindexCLM_succ {n m : ℕ} (idx : Fin m → Fin n)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    rfmExtState x ((idx j).val + 1) = rfmExtState (reindexCLM idx x) (j.val + 1) := by
  rw [rfmExtState_succ_fin, rfmExtState_succ_fin]; rfl

private theorem reindexCLM_const_of_sol {n m : ℕ} [NeZero m] {T : ℝ} {u : Fin (n + 1) → ℝ → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {idx : Fin m → Fin n} {uBar : Fin (m + 1) → ℝ}
    (hT : 0 < T) (huBar_pos : ∀ i, 0 < uBar i) (hγ_per : Periodic γ T)
    (hγ_deriv : ∀ t, HasDerivAt γ (rfmField u t (γ t)) t)
    (hγ_open : ∀ t, γ t ∈ rfmOpenCube n)
    (hfield : ∀ t, reindexCLM idx (rfmField u t (γ t)) =
      rfmField (fun i _ ↦ uBar i) t (reindexCLM idx (γ t))) :
    ∀ t, reindexCLM idx (γ t) = rfmEquilibrium uBar := by
  let L := reindexCLM idx
  have hsol : IsNonautPeriodicODESol T (rfmField (fun i _ ↦ uBar i)) (fun t ↦ L (γ t)) := by
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · change L (γ (t + T)) = L (γ t); rw [hγ_per t]
    · have hd := L.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
      change HasDerivAt (fun s ↦ L (γ s)) (L (rfmField u t (γ t))) t at hd
      rwa [hfield t] at hd
  have hbox : ∀ t, L (γ t) ∈ boxCube (Fin m) 0 1 := fun t j ↦ by
    have hj := mem_rfmOpenCube_iff.mp (hγ_open t) (idx j)
    exact ⟨hj.1.le, hj.2.le⟩
  have heq := eq_rfmPeriodicSol_of_isNonautPeriodicODESol hT (fun i _ ↦ huBar_pos i)
    (fun _ ↦ continuous_const) (fun _ _ ↦ rfl) hsol hbox
  intro t
  rw [congrFun heq t, rfmPeriodicSol_const_eq_rfmEquilibrium hT huBar_pos t]

private theorem hasDerivAt_coord {n : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hx : HasDerivAt x v t) (k : Fin n) :
    HasDerivAt (fun s ↦ x s k) (v k) t := by
  change HasDerivAt (EuclideanSpace.proj k ∘ x) (EuclideanSpace.proj k v) t
  exact (EuclideanSpace.proj k).hasFDerivAt.comp_hasDerivAt t hx

private theorem rfmField_coord_eq_zero_of_const {n : ℕ} {u : Fin (n + 1) → ℝ → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ_deriv : ∀ t, HasDerivAt γ (rfmField u t (γ t)) t)
    {k : Fin n} (hk_const : ∀ t, γ t k = γ 0 k) (t : ℝ) :
    rfmField u t (γ t) k = 0 := by
  have hd : HasDerivAt (fun s ↦ γ s k) (rfmField u t (γ t) k) t :=
    hasDerivAt_coord (hγ_deriv t) k
  have hc : HasDerivAt (fun _ : ℝ ↦ γ 0 k) 0 t := hasDerivAt_const t (γ 0 k)
  have hfun : (fun s ↦ γ s k) = (fun _ : ℝ ↦ γ 0 k) := funext hk_const
  rw [hfun] at hd
  exact hd.unique hc

/-- **Non-degeneracy under initiation modulation**: for `n ≥ 1`, `0 < T`, and continuous, strictly
positive, `T`-periodic transition rates `u : Fin (n + 1) → ℝ → ℝ`, if all rates `u k.succ` (`k : Fin
n`) are constant while the initiation rate `u 0` is non-constant, then the unique `T`-periodic
solution `Papers.«arxiv-2210.10404».rfmPeriodicSol T u` is non-degenerate. -/
theorem isRFMNonDegenerateSol_of_const_tail {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i))
    (hu_per : ∀ i, Periodic (u i) T)
    (hu_tail : ∀ k : Fin n, ∃ c : ℝ, ∀ t : ℝ, u k.succ t = c)
    (hu0 : ¬ ∃ c : ℝ, ∀ t : ℝ, u 0 t = c) :
    IsRFMNonDegenerateSol (rfmPeriodicSol T u) := by
  intro hdeg
  obtain ⟨k, c, hkc⟩ := hdeg
  set γ := rfmPeriodicSol T u
  have hγ_per : Periodic γ T := rfmPeriodicSol_periodic hT hu_pos hu_cont hu_per
  have hγ_deriv : ∀ t, HasDerivAt γ (rfmField u t (γ t)) t :=
    rfmPeriodicSol_hasDerivAt hT hu_pos hu_cont hu_per
  have hγ_open : ∀ t, γ t ∈ rfmOpenCube n :=
    rfmPeriodicSol_mem_openCube_of_periodic hT hu_pos hu_cont hu_per
  have hγ_const_k : ∀ t, γ t k = γ 0 k := fun t ↦ (hkc t).trans (hkc 0).symm
  have hu_tail_eq : ∀ (j : Fin n) (t : ℝ), u j.succ t = u j.succ 0 := by
    intro j t
    obtain ⟨cj, hcj⟩ := hu_tail j
    exact (hcj t).trans (hcj 0).symm
  have hu_ge1_eq : ∀ (i : Fin (n + 1)), 0 < i.val → ∀ t : ℝ, u i t = u i 0 := by
    intro i hi t
    let j : Fin n := ⟨i.val - 1, by omega⟩
    have hj : j.succ = i := by ext; simp [j]; omega
    rw [← hj]
    exact hu_tail_eq j t
  have hk_pos : 0 < γ 0 k := (mem_rfmOpenCube_iff.mp (hγ_open 0) k).1
  have h_ext_next : ∀ t : ℝ, rfmExtState (γ t) (k.val + 2) = rfmExtState (γ 0) (k.val + 2) := by
    by_cases htail : k.val + 1 < n
    · let m : ℕ := n - 1 - k.val
      have hm_pos : 0 < m := by dsimp only [m]; omega
      have : NeZero m := ⟨hm_pos.ne'⟩
      let idx : Fin m → Fin n := fun j ↦ ⟨k.val + 1 + j.val, by omega⟩
      let uBar : Fin (m + 1) → ℝ := fun i ↦
        if i.val = 0 then u k.succ 0 * γ 0 k else u ⟨k.val + 1 + i.val, by omega⟩ 0
      have huBar_pos : ∀ i : Fin (m + 1), 0 < uBar i := by
        intro i; dsimp only [uBar]; split_ifs
        · exact mul_pos (hu_pos k.succ 0) hk_pos
        · exact hu_pos _ 0
      have hγTail_field : ∀ t, reindexCLM idx (rfmField u t (γ t)) =
          rfmField (fun i _ ↦ uBar i) t (reindexCLM idx (γ t)) := by
        intro t
        ext j
        rw [reindexCLM_apply, rfmField_apply, rfmField_apply]
        have h_in : rfmFlowTerm (fun i ↦ u i t) (γ t) (idx j).castSucc =
            rfmFlowTerm uBar (reindexCLM idx (γ t)) j.castSucc := by
          rw [rfmFlowTerm_def, rfmFlowTerm_def, Fin.val_castSucc, Fin.val_castSucc,
            rfmExtState_reindexCLM_succ]
          by_cases hj0 : j.val = 0
          · have hi_eq : (idx j).castSucc = k.succ := by ext; simp [idx, hj0]
            have hidx_val : (idx j).val = k.val + 1 := by simp [idx, hj0]
            have hjc0 : j.castSucc.val = 0 := hj0
            rw [hi_eq, hu_tail_eq k t, hidx_val, rfmExtState_succ_fin, hγ_const_k t, hj0,
              rfmExtState_zero, mul_one]
            dsimp only [uBar]; rw [ite_eq_left hjc0]
          · have hp : j.val - 1 < m := by omega
            have hj_pos : 0 < (idx j).castSucc.val := by simp [idx]
            rw [hu_ge1_eq (idx j).castSucc hj_pos t]
            have hne : j.castSucc.val ≠ 0 := by simpa [Fin.val_castSucc] using hj0
            have hu_eq : u (idx j).castSucc 0 = uBar j.castSucc := by
              dsimp only [uBar]; rw [ite_eq_right hne]; rfl
            have hleft : rfmExtState (γ t) (idx j).val =
                rfmExtState (reindexCLM idx (γ t)) j.val := by
              have h1 : (idx j).val = (k.val + 1 + (j.val - 1)) + 1 := by dsimp only [idx]; omega
              have h2 : j.val = (j.val - 1) + 1 := by omega
              rw [h1, rfmExtState_succ_of_lt (γ t) (by omega)]
              conv_rhs => rw [h2]
              rw [rfmExtState_succ_of_lt (reindexCLM idx (γ t)) hp]; rfl
            rw [hu_eq, hleft]
        have h_out : rfmFlowTerm (fun i ↦ u i t) (γ t) (idx j).succ =
            rfmFlowTerm uBar (reindexCLM idx (γ t)) j.succ := by
          rw [rfmFlowTerm_def, rfmFlowTerm_def, Fin.val_succ, Fin.val_succ,
            rfmExtState_reindexCLM_succ]
          have hpos_i : 0 < (idx j).succ.val := by simp [idx]
          rw [hu_ge1_eq (idx j).succ hpos_i t]
          have hne : j.succ.val ≠ 0 := by simp
          have hu_eq : u (idx j).succ 0 = uBar j.succ := by
            dsimp only [uBar]; rw [ite_eq_right hne]; rfl
          have hright : rfmExtState (γ t) ((idx j).val + 1 + 1) =
              rfmExtState (reindexCLM idx (γ t)) (j.val + 1 + 1) := by
            by_cases hjm : j.val + 1 < m
            · have hk1 : k.val + 1 + (j.val + 1) < n := by dsimp only [m] at hjm; omega
              have h1 : (idx j).val + 1 + 1 = (k.val + 1 + (j.val + 1)) + 1 := by
                dsimp only [idx]; omega
              rw [h1, rfmExtState_succ_of_lt (γ t) hk1,
                rfmExtState_succ_of_lt (reindexCLM idx (γ t)) hjm]; rfl
            · have hgt1 : n < (idx j).val + 1 + 1 := by dsimp only [idx, m] at *; omega
              have hgt2 : m < j.val + 1 + 1 := by omega
              rw [rfmExtState_of_gt (γ t) hgt1, rfmExtState_of_gt (reindexCLM idx (γ t)) hgt2]
          rw [hu_eq, hright]
        rw [h_in, h_out]
      have hγTail_eq := reindexCLM_const_of_sol hT huBar_pos hγ_per hγ_deriv hγ_open hγTail_field
      intro t
      let j0 : Fin m := ⟨0, hm_pos⟩
      have hj0 : idx j0 = ⟨k.val + 1, htail⟩ := by ext; simp [idx, j0]
      have heq0 : reindexCLM idx (γ t) j0 = reindexCLM idx (γ 0) j0 := by
        rw [hγTail_eq t, hγTail_eq 0]
      rw [reindexCLM_apply, reindexCLM_apply, hj0] at heq0
      have hk2 : k.val + 2 = (k.val + 1) + 1 := by omega
      rw [hk2, rfmExtState_succ_of_lt (γ t) htail, rfmExtState_succ_of_lt (γ 0) htail, heq0]
    · intro t
      have hgt : n < k.val + 2 := by omega
      rw [rfmExtState_of_gt (γ t) hgt, rfmExtState_of_gt (γ 0) hgt]
  have h_back : ∀ d ≤ k.val, ∀ t : ℝ,
      rfmExtState (γ t) (k.val - d + 1) = rfmExtState (γ 0) (k.val - d + 1) ∧
      rfmExtState (γ t) (k.val - d + 2) = rfmExtState (γ 0) (k.val - d + 2) := by
    intro d
    induction d with
    | zero =>
      intro _ t
      simp only [Nat.sub_zero]
      refine ⟨?_, h_ext_next t⟩
      rw [rfmExtState_succ_fin, rfmExtState_succ_fin, hγ_const_k t]
    | succ d ih =>
      intro hd1 t
      have ih' := ih (by omega)
      have hj_pos : 0 < k.val - d := by omega
      have hj_lt : k.val - d < n := by omega
      let kj : Fin n := ⟨k.val - d, hj_lt⟩
      have hkj_const : ∀ s, γ s kj = γ 0 kj := fun s ↦ by
        have h1 := (ih' s).1
        rwa [← rfmExtState_succ_fin (γ s) kj, ← rfmExtState_succ_fin (γ 0) kj]
      have hderiv_t := rfmField_coord_eq_zero_of_const hγ_deriv hkj_const t
      have hderiv_0 := rfmField_coord_eq_zero_of_const hγ_deriv hkj_const 0
      rw [rfmField_apply, rfmFlowTerm_def, rfmFlowTerm_def, Fin.val_castSucc, Fin.val_succ,
        sub_eq_zero] at hderiv_t hderiv_0
      have h1 : k.val - (d + 1) + 1 = k.val - d := by omega
      have h2 : k.val - (d + 1) + 2 = k.val - d + 1 := by omega
      rw [h1, h2]
      refine ⟨?_, (ih' t).1⟩
      have hcast_pos : 0 < kj.castSucc.val := by simpa [kj] using hj_pos
      have hsucc_pos : 0 < kj.succ.val := by simp [kj]
      rw [hu_ge1_eq kj.castSucc hcast_pos t, hu_ge1_eq kj.succ hsucc_pos t] at hderiv_t
      have hs1 : rfmExtState (γ t) (kj.val + 1) = rfmExtState (γ 0) (kj.val + 1) := (ih' t).1
      have hs2 : rfmExtState (γ t) (kj.val + 1 + 1) = rfmExtState (γ 0) (kj.val + 1 + 1) :=
        (ih' t).2
      dsimp only [kj] at hs1 hs2 hderiv_t hderiv_0
      rw [hs1, hs2] at hderiv_t
      have h_eq : u kj.castSucc 0 * rfmExtState (γ t) (k.val - d) *
            (1 - rfmExtState (γ 0) (k.val - d + 1)) =
          u kj.castSucc 0 * rfmExtState (γ 0) (k.val - d) *
            (1 - rfmExtState (γ 0) (k.val - d + 1)) := hderiv_t.trans hderiv_0.symm
      have h1m_pos : 0 < 1 - rfmExtState (γ 0) (k.val - d + 1) := by
        rw [rfmExtState_succ_of_lt (γ 0) hj_lt]
        exact sub_pos.mpr (mem_rfmOpenCube_iff.mp (hγ_open 0) kj).2
      exact mul_left_cancel₀ (hu_pos kj.castSucc 0).ne' (mul_right_cancel₀ h1m_pos.ne' h_eq)
  have h0 := h_back k.val le_rfl
  let k0 : Fin n := ⟨0, NeZero.pos n⟩
  have h0_1 : ∀ t, rfmExtState (γ t) 1 = rfmExtState (γ 0) 1 := fun t ↦ by
    simpa only [Nat.sub_self, zero_add] using (h0 t).1
  have h0_2 : ∀ t, rfmExtState (γ t) 2 = rfmExtState (γ 0) 2 := fun t ↦ by
    simpa only [Nat.sub_self, zero_add] using (h0 t).2
  have hk0_const : ∀ t, γ t k0 = γ 0 k0 := fun t ↦ by
    have ht := h0_1 t
    rwa [← rfmExtState_succ_fin (γ t) k0, ← rfmExtState_succ_fin (γ 0) k0]
  have h1m0_pos : 0 < 1 - γ 0 k0 := sub_pos.mpr (mem_rfmOpenCube_iff.mp (hγ_open 0) k0).2
  have hu0_const : ∀ t, u 0 t =
      (u k0.succ 0 * γ 0 k0 * (1 - rfmExtState (γ 0) 2)) / (1 - γ 0 k0) := by
    intro t
    have hderiv_t := rfmField_coord_eq_zero_of_const hγ_deriv hk0_const t
    rw [rfmField_apply, rfmFlowTerm_def, rfmFlowTerm_def] at hderiv_t
    have hcast0 : k0.castSucc = (0 : Fin (n + 1)) := rfl
    rw [hcast0, Fin.val_zero, Fin.val_succ, rfmExtState_zero, mul_one] at hderiv_t
    have h1t : rfmExtState (γ t) 1 = γ 0 k0 := (h0_1 t).trans (rfmExtState_succ_fin (γ 0) k0)
    have hsucc_pos : 0 < k0.succ.val := by rw [Fin.val_succ]; omega
    rw [hu_ge1_eq k0.succ hsucc_pos t, h1t, h0_2 t] at hderiv_t
    have hmul : u 0 t * (1 - γ 0 k0) = u k0.succ 0 * γ 0 k0 * (1 - rfmExtState (γ 0) 2) :=
      sub_eq_zero.mp hderiv_t
    exact eq_div_of_mul_eq h1m0_pos.ne' hmul
  exact hu0 ⟨_, hu0_const⟩

/-- **Non-degeneracy under exit modulation**: for `n ≥ 1`, `0 < T`, and continuous, strictly
positive, `T`-periodic transition rates `u : Fin (n + 1) → ℝ → ℝ`, if all rates `u k.castSucc` (`k :
Fin n`) are constant while the exit rate `u (Fin.last n)` is non-constant, then the unique
`T`-periodic solution `Papers.«arxiv-2210.10404».rfmPeriodicSol T u` is non-degenerate. -/
theorem isRFMNonDegenerateSol_of_const_init {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i))
    (hu_per : ∀ i, Periodic (u i) T)
    (hu_init : ∀ k : Fin n, ∃ c : ℝ, ∀ t : ℝ, u k.castSucc t = c)
    (hun : ¬ ∃ c : ℝ, ∀ t : ℝ, u (Fin.last n) t = c) :
    IsRFMNonDegenerateSol (rfmPeriodicSol T u) := by
  intro hdeg
  obtain ⟨k, c, hkc⟩ := hdeg
  set γ := rfmPeriodicSol T u
  have hγ_per : Periodic γ T := rfmPeriodicSol_periodic hT hu_pos hu_cont hu_per
  have hγ_deriv : ∀ t, HasDerivAt γ (rfmField u t (γ t)) t :=
    rfmPeriodicSol_hasDerivAt hT hu_pos hu_cont hu_per
  have hγ_open : ∀ t, γ t ∈ rfmOpenCube n :=
    rfmPeriodicSol_mem_openCube_of_periodic hT hu_pos hu_cont hu_per
  have hγ_const_k : ∀ t, γ t k = γ 0 k := fun t ↦ (hkc t).trans (hkc 0).symm
  have hu_init_eq : ∀ (j : Fin n) (t : ℝ), u j.castSucc t = u j.castSucc 0 := by
    intro j t
    obtain ⟨cj, hcj⟩ := hu_init j
    exact (hcj t).trans (hcj 0).symm
  have hu_lt_n_eq : ∀ (i : Fin (n + 1)), i.val < n → ∀ t : ℝ, u i t = u i 0 := by
    intro i hi t
    let j : Fin n := ⟨i.val, hi⟩
    have hj : j.castSucc = i := by ext; rfl
    rw [← hj]
    exact hu_init_eq j t
  have hk_lt1 : γ 0 k < 1 := (mem_rfmOpenCube_iff.mp (hγ_open 0) k).2
  have h_ext_prev : ∀ t : ℝ, rfmExtState (γ t) k.val = rfmExtState (γ 0) k.val := by
    by_cases hhead : 0 < k.val
    · let m : ℕ := k.val
      have : NeZero m := ⟨hhead.ne'⟩
      let idx : Fin m → Fin n := fun j ↦ ⟨j.val, by omega⟩
      let uBar : Fin (m + 1) → ℝ := fun i ↦
        if hi : i.val < m then u ⟨i.val, by omega⟩ 0 else u k.castSucc 0 * (1 - γ 0 k)
      have huBar_pos : ∀ i : Fin (m + 1), 0 < uBar i := by
        intro i; dsimp only [uBar]; split_ifs
        · exact hu_pos _ 0
        · exact mul_pos (hu_pos k.castSucc 0) (sub_pos.mpr hk_lt1)
      have hγHead_field : ∀ t, reindexCLM idx (rfmField u t (γ t)) =
          rfmField (fun i _ ↦ uBar i) t (reindexCLM idx (γ t)) := by
        intro t
        ext j
        rw [reindexCLM_apply, rfmField_apply, rfmField_apply]
        have h_in : rfmFlowTerm (fun i ↦ u i t) (γ t) (idx j).castSucc =
            rfmFlowTerm uBar (reindexCLM idx (γ t)) j.castSucc := by
          rw [rfmFlowTerm_def, rfmFlowTerm_def, Fin.val_castSucc, Fin.val_castSucc,
            rfmExtState_reindexCLM_succ]
          have hlt_n : (idx j).castSucc.val < n := by simp [idx]; omega
          rw [hu_lt_n_eq (idx j).castSucc hlt_n t]
          have hlt_m : j.castSucc.val < m := j.isLt
          have hu_eq : u (idx j).castSucc 0 = uBar j.castSucc := by
            dsimp only [uBar]; rw [dite_eq_left hlt_m]; rfl
          have hleft : rfmExtState (γ t) (idx j).val =
              rfmExtState (reindexCLM idx (γ t)) j.val := by
            cases hjv : j.val with
            | zero => rw [rfmExtState_zero, rfmExtState_zero]
            | succ p =>
              have hp : p < m := by omega
              rw [rfmExtState_succ_of_lt (γ t) (by omega),
                rfmExtState_succ_of_lt (reindexCLM idx (γ t)) hp]; rfl
          rw [hu_eq, hleft]
        have h_out : rfmFlowTerm (fun i ↦ u i t) (γ t) (idx j).succ =
            rfmFlowTerm uBar (reindexCLM idx (γ t)) j.succ := by
          rw [rfmFlowTerm_def, rfmFlowTerm_def, Fin.val_succ, Fin.val_succ,
            rfmExtState_reindexCLM_succ]
          by_cases hj1 : j.val + 1 < m
          · have hlt_n : (idx j).succ.val < n := by simp [idx]; omega
            rw [hu_lt_n_eq (idx j).succ hlt_n t]
            have hlt_m : j.succ.val < m := hj1
            have hu_eq : u (idx j).succ 0 = uBar j.succ := by
              dsimp only [uBar]; rw [dite_eq_left hlt_m]; rfl
            have hright : rfmExtState (γ t) ((idx j).val + 1 + 1) =
                rfmExtState (reindexCLM idx (γ t)) (j.val + 1 + 1) := by
              have h1 : (idx j).val + 1 + 1 = (j.val + 1) + 1 := rfl
              rw [h1, rfmExtState_succ_of_lt (γ t) (by omega),
                rfmExtState_succ_of_lt (reindexCLM idx (γ t)) hj1]; rfl
            rw [hu_eq, hright]
          · have hj_last : j.val + 1 = m := by omega
            have hidx_eq : (idx j).succ = k.castSucc := by ext; simp [idx, m, hj_last]
            have hidx_val : (idx j).val + 1 = k.val := by simp [idx, m, hj_last]
            rw [hidx_eq, hu_init_eq k t, hidx_val, rfmExtState_succ_fin, hγ_const_k t]
            have hm_gt : m < k.val + 1 := by omega
            rw [rfmExtState_of_gt (reindexCLM idx (γ t)) hm_gt, sub_zero, mul_one]
            have hnot_m : ¬ j.succ.val < m := by rw [Fin.val_succ]; omega
            dsimp only [uBar]; rw [dite_eq_right hnot_m]; ring
        rw [h_in, h_out]
      have hγHead_eq := reindexCLM_const_of_sol hT huBar_pos hγ_per hγ_deriv hγ_open hγHead_field
      intro t
      let jL : Fin m := ⟨m - 1, Nat.sub_lt hhead one_pos⟩
      have hjL : idx jL = ⟨k.val - 1, by omega⟩ := by ext; simp [idx, jL, m]
      have heqL : reindexCLM idx (γ t) jL = reindexCLM idx (γ 0) jL := by
        rw [hγHead_eq t, hγHead_eq 0]
      rw [reindexCLM_apply, reindexCLM_apply, hjL] at heqL
      have hk_eq : k.val = (k.val - 1) + 1 := (Nat.sub_add_cancel hhead).symm
      rw [hk_eq, rfmExtState_succ_of_lt (γ t) (by omega), rfmExtState_succ_of_lt (γ 0) (by omega),
        heqL]
    · intro t
      have hk0 : k.val = 0 := by omega
      rw [hk0, rfmExtState_zero, rfmExtState_zero]
  have h_fwd : ∀ d, k.val + d < n → ∀ t : ℝ,
      rfmExtState (γ t) (k.val + d) = rfmExtState (γ 0) (k.val + d) ∧
      rfmExtState (γ t) (k.val + d + 1) = rfmExtState (γ 0) (k.val + d + 1) := by
    intro d
    induction d with
    | zero =>
      intro _ t
      simp only [add_zero]
      refine ⟨h_ext_prev t, ?_⟩
      rw [rfmExtState_succ_fin, rfmExtState_succ_fin, hγ_const_k t]
    | succ d ih =>
      intro hd1 t
      have ih' := ih (by omega)
      have hj_lt : k.val + d < n := by omega
      let kj : Fin n := ⟨k.val + d, hj_lt⟩
      have hkj_const : ∀ s, γ s kj = γ 0 kj := fun s ↦ by
        have h2 := (ih' s).2
        rwa [← rfmExtState_succ_fin (γ s) kj, ← rfmExtState_succ_fin (γ 0) kj]
      have hderiv_t := rfmField_coord_eq_zero_of_const hγ_deriv hkj_const t
      have hderiv_0 := rfmField_coord_eq_zero_of_const hγ_deriv hkj_const 0
      rw [rfmField_apply, rfmFlowTerm_def, rfmFlowTerm_def, Fin.val_castSucc, Fin.val_succ,
        sub_eq_zero] at hderiv_t hderiv_0
      have h1 : k.val + (d + 1) = k.val + d + 1 := by omega
      rw [h1]
      refine ⟨(ih' t).2, ?_⟩
      have hcast_lt : kj.castSucc.val < n := by simp [kj, hj_lt]
      have hsucc_lt : kj.succ.val < n := by simp [kj]; omega
      rw [hu_lt_n_eq kj.castSucc hcast_lt t, hu_lt_n_eq kj.succ hsucc_lt t] at hderiv_t
      have hs1 : rfmExtState (γ t) kj.val = rfmExtState (γ 0) kj.val := (ih' t).1
      have hs2 : rfmExtState (γ t) (kj.val + 1) = rfmExtState (γ 0) (kj.val + 1) := (ih' t).2
      dsimp only [kj] at hs1 hs2 hderiv_t hderiv_0
      rw [hs1, hs2] at hderiv_t
      have h_eq : u kj.succ 0 * rfmExtState (γ 0) (k.val + d + 1) *
            (1 - rfmExtState (γ t) (k.val + d + 1 + 1)) =
          u kj.succ 0 * rfmExtState (γ 0) (k.val + d + 1) *
            (1 - rfmExtState (γ 0) (k.val + d + 1 + 1)) := hderiv_t.symm.trans hderiv_0
      have hprod_pos : 0 < u kj.succ 0 * rfmExtState (γ 0) (k.val + d + 1) := by
        rw [rfmExtState_succ_of_lt (γ 0) hj_lt]
        exact mul_pos (hu_pos kj.succ 0) (mem_rfmOpenCube_iff.mp (hγ_open 0) kj).1
      have h1m_eq : 1 - rfmExtState (γ t) (k.val + d + 1 + 1) =
          1 - rfmExtState (γ 0) (k.val + d + 1 + 1) := mul_left_cancel₀ hprod_pos.ne' h_eq
      linarith
  have hn_pos : 0 < n := NeZero.pos n
  let kLast : Fin n := ⟨n - 1, Nat.sub_lt hn_pos one_pos⟩
  have hlast := fun t ↦ h_fwd (n - 1 - k.val) (by omega) t
  have hidx_eq : k.val + (n - 1 - k.val) = n - 1 := by omega
  have hidx_eq1 : n - 1 + 1 = n := Nat.sub_add_cancel hn_pos
  simp only [hidx_eq, hidx_eq1] at hlast
  have hkLast_const : ∀ t, γ t kLast = γ 0 kLast := fun t ↦ by
    have h2 := (hlast t).2
    rwa [← rfmExtState_last_of_neZero (γ t), ← rfmExtState_last_of_neZero (γ 0)]
  have hlast_pos : 0 < γ 0 kLast := (mem_rfmOpenCube_iff.mp (hγ_open 0) kLast).1
  have hun_const : ∀ t, u (Fin.last n) t =
      (u kLast.castSucc 0 * rfmExtState (γ 0) (n - 1) * (1 - γ 0 kLast)) / γ 0 kLast := by
    intro t
    have hderiv_t := rfmField_coord_eq_zero_of_const hγ_deriv hkLast_const t
    rw [rfmField_apply, rfmFlowTerm_def, rfmFlowTerm_def] at hderiv_t
    have hsucc_last : kLast.succ = Fin.last n := by ext; simp [kLast]; omega
    rw [hsucc_last, Fin.val_castSucc, Fin.val_last, rfmExtState_last_of_neZero (γ t),
      rfmExtState_succ_last (γ t), sub_zero, mul_one,
      hu_init_eq kLast t, (hlast t).1] at hderiv_t
    have hkL : kLast.val = n - 1 := rfl
    rw [hkL, hidx_eq1, rfmExtState_last_of_neZero (γ t), hkLast_const t] at hderiv_t
    exact eq_div_of_mul_eq hlast_pos.ne' (sub_eq_zero.mp hderiv_t).symm
  exact hun ⟨_, hun_const⟩

end NonDegeneracyCriteria

/-! ## Concrete $n = 3$, $2\pi$-Periodic RFM -/

section ConcreteDim3

/-- Concrete $2\pi$-periodic transition rates $(3 + \cos(t + 5), 1, 4 + 2\sin(t - 4), 2 - \cos(t -
1))$ for a $3$-dimensional RFM. -/
noncomputable def rfmExampleDim3Rates (i : Fin 4) (t : ℝ) : ℝ :=
  match i with
  | 0 => 3 + Real.cos (t + 5)
  | 1 => 1
  | 2 => 4 + 2 * Real.sin (t - 4)
  | 3 => 2 - Real.cos (t - 1)

/-- Defining equality for `Papers.«arxiv-2210.10404».rfmExampleDim3Rates`. -/
theorem rfmExampleDim3Rates_def (i : Fin 4) (t : ℝ) :
    rfmExampleDim3Rates i t = match i with
      | 0 => 3 + Real.cos (t + 5)
      | 1 => 1
      | 2 => 4 + 2 * Real.sin (t - 4)
      | 3 => 2 - Real.cos (t - 1) := rfl

/-- Evaluation of `Papers.«arxiv-2210.10404».rfmExampleDim3Rates` at index `0`. -/
@[simp]
theorem rfmExampleDim3Rates_zero (t : ℝ) :
    rfmExampleDim3Rates 0 t = 3 + Real.cos (t + 5) := rfl

/-- Evaluation of `Papers.«arxiv-2210.10404».rfmExampleDim3Rates` at index `1`. -/
@[simp]
theorem rfmExampleDim3Rates_one (t : ℝ) :
    rfmExampleDim3Rates 1 t = 1 := rfl

/-- Evaluation of `Papers.«arxiv-2210.10404».rfmExampleDim3Rates` at index `2`. -/
@[simp]
theorem rfmExampleDim3Rates_two (t : ℝ) :
    rfmExampleDim3Rates 2 t = 4 + 2 * Real.sin (t - 4) := rfl

/-- Evaluation of `Papers.«arxiv-2210.10404».rfmExampleDim3Rates` at index `3`. -/
@[simp]
theorem rfmExampleDim3Rates_three (t : ℝ) :
    rfmExampleDim3Rates 3 t = 2 - Real.cos (t - 1) := rfl

/-- All transition rates of `Papers.«arxiv-2210.10404».rfmExampleDim3Rates` are strictly positive
for all `t : ℝ`. -/
theorem rfmExampleDim3Rates_pos (i : Fin 4) (t : ℝ) : 0 < rfmExampleDim3Rates i t := by
  fin_cases i <;> dsimp [rfmExampleDim3Rates]
  · linarith [Real.neg_one_le_cos (t + 5)]
  · norm_num
  · linarith [Real.neg_one_le_sin (t - 4)]
  · linarith [Real.cos_le_one (t - 1)]

/-- Every transition rate of `Papers.«arxiv-2210.10404».rfmExampleDim3Rates` is continuous on `ℝ`.
-/
theorem rfmExampleDim3Rates_continuous (i : Fin 4) : Continuous (rfmExampleDim3Rates i) := by
  fin_cases i
  · change Continuous fun t ↦ 3 + Real.cos (t + 5); fun_prop
  · change Continuous fun _ : ℝ ↦ (1 : ℝ); fun_prop
  · change Continuous fun t ↦ 4 + 2 * Real.sin (t - 4); fun_prop
  · change Continuous fun t ↦ 2 - Real.cos (t - 1); fun_prop

/-- Every transition rate of `Papers.«arxiv-2210.10404».rfmExampleDim3Rates` is `(2 *
Real.pi)`-periodic. -/
theorem rfmExampleDim3Rates_periodic (i : Fin 4) :
    Periodic (rfmExampleDim3Rates i) (2 * Real.pi) := by
  intro t
  fin_cases i
  · change 3 + Real.cos (t + 2 * Real.pi + 5) = 3 + Real.cos (t + 5)
    rw [add_right_comm t (2 * Real.pi) 5, Real.cos_add_two_pi]
  · rfl
  · change 4 + 2 * Real.sin (t + 2 * Real.pi - 4) = 4 + 2 * Real.sin (t - 4)
    rw [show t + 2 * Real.pi - 4 = t - 4 + 2 * Real.pi by ring, Real.sin_add_two_pi]
  · change 2 - Real.cos (t + 2 * Real.pi - 1) = 2 - Real.cos (t - 1)
    rw [show t + 2 * Real.pi - 1 = t - 1 + 2 * Real.pi by ring, Real.cos_add_two_pi]

/-- Existence and uniqueness of the `(2 * Real.pi)`-periodic solution of the $3$-dimensional RFM
driven by `Papers.«arxiv-2210.10404».rfmExampleDim3Rates` in `Papers.«arxiv-2210.10404».rfmOpenCube
3`. -/
theorem existsUnique_rfmExampleDim3PeriodicSol :
    ∃! γ : ℝ → EuclideanSpace ℝ (Fin 3),
      IsNonautPeriodicODESol (2 * Real.pi) (rfmField rfmExampleDim3Rates) γ ∧
        ∀ t, γ t ∈ rfmOpenCube 3 := by
  refine ⟨rfmPeriodicSol (2 * Real.pi) rfmExampleDim3Rates, ?_, ?_⟩
  · exact ⟨isNonautPeriodicODESol_rfmPeriodicSol Real.two_pi_pos rfmExampleDim3Rates_pos
        rfmExampleDim3Rates_continuous rfmExampleDim3Rates_periodic,
      rfmPeriodicSol_mem_openCube_of_periodic Real.two_pi_pos rfmExampleDim3Rates_pos
        rfmExampleDim3Rates_continuous rfmExampleDim3Rates_periodic⟩
  · rintro γ ⟨hγ_sol, hγ_open⟩
    exact eq_rfmPeriodicSol_of_isNonautPeriodicODESol Real.two_pi_pos rfmExampleDim3Rates_pos
      rfmExampleDim3Rates_continuous rfmExampleDim3Rates_periodic hγ_sol
      fun t ↦ rfmOpenCube_subset_boxCube 3 (hγ_open t)

/-- Exact `(2 * Real.pi)`-period averages `(3, 1, 4, 2)` of
`Papers.«arxiv-2210.10404».rfmExampleDim3Rates`. -/
theorem rfmRateAverage_rfmExampleDim3Rates :
    rfmRateAverage (2 * Real.pi) rfmExampleDim3Rates 0 = 3 ∧
    rfmRateAverage (2 * Real.pi) rfmExampleDim3Rates 1 = 1 ∧
    rfmRateAverage (2 * Real.pi) rfmExampleDim3Rates 2 = 4 ∧
    rfmRateAverage (2 * Real.pi) rfmExampleDim3Rates 3 = 2 := by
  have hcos_shift (a : ℝ) : Dynamics.phaseAverage (fun t ↦ Real.cos (t + a)) = 0 := by
    rw [Real.cos_periodic.phaseAverage_add_right a, Dynamics.phaseAverage_cos]
  have hsin_shift (a : ℝ) : Dynamics.phaseAverage (fun t ↦ Real.sin (t + a)) = 0 := by
    rw [Real.sin_periodic.phaseAverage_add_right a, Dynamics.phaseAverage_sin]
  have hint {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f volume 0 (2 * Real.pi) :=
    hf.intervalIntegrable 0 (2 * Real.pi)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rfmRateAverage_def, ← Dynamics.phaseAverage_eq_periodAverage]
    have hfun : rfmExampleDim3Rates 0 = fun t ↦ (3 : ℝ) + Real.cos (t + 5) := rfl
    rw [hfun, Dynamics.phaseAverage_add (hint continuous_const) (hint (by fun_prop)),
      Dynamics.phaseAverage_const, hcos_shift 5, add_zero]
  · rw [rfmRateAverage_def, ← Dynamics.phaseAverage_eq_periodAverage]
    have hfun : rfmExampleDim3Rates 1 = fun _ : ℝ ↦ (1 : ℝ) := rfl
    rw [hfun, Dynamics.phaseAverage_const]
  · rw [rfmRateAverage_def, ← Dynamics.phaseAverage_eq_periodAverage]
    have hfun : rfmExampleDim3Rates 2 = fun t ↦ (4 : ℝ) + 2 * Real.sin (t + (-4)) := by
      funext t; simp [sub_eq_add_neg]
    rw [hfun, Dynamics.phaseAverage_add (hint continuous_const) (hint (by fun_prop)),
      Dynamics.phaseAverage_const, Dynamics.phaseAverage_smul, hsin_shift (-4), mul_zero, add_zero]
  · rw [rfmRateAverage_def, ← Dynamics.phaseAverage_eq_periodAverage]
    have hfun : rfmExampleDim3Rates 3 = fun t ↦ (2 : ℝ) - Real.cos (t + (-1)) := by
      funext t; simp [sub_eq_add_neg]
    rw [hfun, Dynamics.phaseAverage_sub (hint continuous_const) (hint (by fun_prop)),
      Dynamics.phaseAverage_const, hcos_shift (-1), sub_zero]

private theorem rfmEquilibrium_rfmExampleDim3_eq :
    rfmEquilibrium (rfmRateAverage (2 * Real.pi) rfmExampleDim3Rates) 2 =
      (25 - Real.sqrt 193) / 36 := by
  let uBar := rfmRateAverage (2 * Real.pi) rfmExampleDim3Rates
  obtain ⟨hu0, hu1, hu2, hu3⟩ := rfmRateAverage_rfmExampleDim3Rates
  have huBar_pos : ∀ i : Fin 4, 0 < uBar i := by
    intro i; fin_cases i <;> dsimp only [uBar]
    · change 0 < rfmRateAverage (2 * Real.pi) rfmExampleDim3Rates 0; linarith
    · change 0 < rfmRateAverage (2 * Real.pi) rfmExampleDim3Rates 1; linarith
    · change 0 < rfmRateAverage (2 * Real.pi) rfmExampleDim3Rates 2; linarith
    · change 0 < rfmRateAverage (2 * Real.pi) rfmExampleDim3Rates 3; linarith
  have hsqrt_gt : (13 : ℝ) < Real.sqrt 193 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hsqrt_lt : Real.sqrt 193 < 14 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  let x : ℝ := (25 - Real.sqrt 193) / 36
  have hx_pos : 0 < x := by dsimp only [x]; linarith
  have hx_lt1 : x < 1 := by dsimp only [x]; linarith
  have h1mx_pos : 0 < 1 - x := by linarith
  let y : ℝ := x / (2 * (1 - x))
  have hy_pos : 0 < y := div_pos hx_pos (by linarith)
  have hy_lt1 : y < 1 := (div_lt_one (by linarith)).mpr (by dsimp only [x]; linarith)
  let z : ℝ := 1 - 2 * x / 3
  have hz_pos : 0 < z := by dsimp only [z, x]; linarith
  have hz_lt1 : z < 1 := by dsimp only [z]; linarith
  have hsqrt_sq : Real.sqrt 193 ^ 2 = 193 := Real.sq_sqrt (by norm_num)
  have hx_quad : 18 * x ^ 2 - 25 * x + 6 = 0 := by dsimp only [x]; nlinarith [hsqrt_sq]
  have hz_flow : z * (1 - y) = 2 * x := by
    dsimp only [y, z]; field_simp [h1mx_pos.ne']; linarith [hx_quad]
  have hy_flow : 4 * y * (1 - x) = 2 * x := by
    dsimp only [y]; field_simp [h1mx_pos.ne']; ring
  let e : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun k : Fin 3 ↦
    match k with
    | 0 => z
    | 1 => y
    | 2 => x
  have he : IsRFMEquilibrium uBar e := by
    refine ⟨?_, ?_⟩
    · intro k
      fin_cases k
      · exact ⟨hz_pos, hz_lt1⟩
      · exact ⟨hy_pos, hy_lt1⟩
      · exact ⟨hx_pos, hx_lt1⟩
    · intro k
      fin_cases k <;> dsimp
      · change rfmFlowTerm uBar e (0 : Fin 3).castSucc = rfmFlowTerm uBar e (0 : Fin 3).succ
        have hc : (0 : Fin 3).castSucc = 0 := rfl
        have hs : (0 : Fin 3).succ = 1 := rfl
        rw [hc, hs, rfmFlowTerm_zero, rfmFlowTerm_def, Fin.val_one,
          rfmExtState_succ_of_lt e (by decide : 0 < 3),
          rfmExtState_succ_of_lt e (by decide : 1 < 3)]
        change uBar 0 * (1 - z) = uBar 1 * z * (1 - y)
        rw [show uBar 0 = 3 from hu0, show uBar 1 = 1 from hu1]
        dsimp only [z] at hz_flow ⊢; linarith
      · change rfmFlowTerm uBar e (1 : Fin 3).castSucc = rfmFlowTerm uBar e (1 : Fin 3).succ
        have hc : (1 : Fin 3).castSucc = 1 := rfl
        have hs : (1 : Fin 3).succ = 2 := rfl
        rw [hc, hs, rfmFlowTerm_def, rfmFlowTerm_def, Fin.val_one, Fin.val_two,
          rfmExtState_succ_of_lt e (by decide : 0 < 3),
          rfmExtState_succ_of_lt e (by decide : 1 < 3),
          rfmExtState_succ_of_lt e (by decide : 2 < 3)]
        change uBar 1 * z * (1 - y) = uBar 2 * y * (1 - x)
        rw [show uBar 1 = 1 from hu1, show uBar 2 = 4 from hu2]; linarith
      · change rfmFlowTerm uBar e (2 : Fin 3).castSucc = rfmFlowTerm uBar e (2 : Fin 3).succ
        have hc : (2 : Fin 3).castSucc = 2 := rfl
        have hs : (2 : Fin 3).succ = Fin.last 3 := rfl
        rw [hc, hs, rfmFlowTerm_def, rfmFlowTerm_last, Fin.val_two,
          rfmExtState_succ_of_lt e (by decide : 1 < 3),
          rfmExtState_succ_of_lt e (by decide : 2 < 3)]
        change uBar 2 * y * (1 - x) = uBar (Fin.last 3) * x
        rw [show uBar 2 = 4 from hu2, show uBar (Fin.last 3) = 2 from hu3]
        exact hy_flow
  have heq : e = rfmEquilibrium uBar := eq_rfmEquilibrium_of_isRFMEquilibrium huBar_pos he
  rw [← heq]

/-- Exact closed-form last-site equilibrium density `e_3 = (25 - √193) / 36` for the averaged rates
of `Papers.«arxiv-2210.10404».rfmExampleDim3Rates`. -/
theorem rfmEquilibrium_rfmExampleDim3_last :
    rfmEquilibrium (rfmRateAverage (2 * Real.pi) rfmExampleDim3Rates) 2 =
      (25 - Real.sqrt 193) / 36 :=
  rfmEquilibrium_rfmExampleDim3_eq

/-- Exact closed-form constant-rate production rate `R_C = (25 - √193) / 18` for the averaged rates
of `Papers.«arxiv-2210.10404».rfmExampleDim3Rates`. -/
theorem rfmConstantProductionRate_rfmExampleDim3 :
    rfmConstantProductionRate (rfmRateAverage (2 * Real.pi) rfmExampleDim3Rates) =
      (25 - Real.sqrt 193) / 18 := by
  rw [rfmConstantProductionRate_def]
  have hu3 : rfmRateAverage (2 * Real.pi) rfmExampleDim3Rates (Fin.last 3) = 2 :=
    rfmRateAverage_rfmExampleDim3Rates.2.2.2
  have he2 : rfmEquilibrium (rfmRateAverage (2 * Real.pi) rfmExampleDim3Rates)
      ⟨3 - 1, Nat.sub_lt (NeZero.pos 3) one_pos⟩ = (25 - Real.sqrt 193) / 36 :=
    rfmEquilibrium_rfmExampleDim3_last
  rw [hu3, he2]
  ring

private theorem sqrt_193_bounds :
    (138922 / 10000 : ℝ) < Real.sqrt 193 ∧ Real.sqrt 193 < 13894 / 1000 :=
  ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num),
    Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)⟩

/-- Tight rational bounds `0.3085 < e_3 < 0.3086` on the last-site equilibrium density of the
averaged `Papers.«arxiv-2210.10404».rfmExampleDim3Rates` system. -/
theorem rfmEquilibrium_rfmExampleDim3_last_bounds :
    3085 / 10000 < rfmEquilibrium (rfmRateAverage (2 * Real.pi) rfmExampleDim3Rates) 2 ∧
    rfmEquilibrium (rfmRateAverage (2 * Real.pi) rfmExampleDim3Rates) 2 < 3086 / 10000 := by
  rw [rfmEquilibrium_rfmExampleDim3_last]
  obtain ⟨hlo, hhi⟩ := sqrt_193_bounds
  exact ⟨by linarith, by linarith⟩

/-- Tight rational bounds `0.6170 < R_C < 0.6171` on the constant-rate production rate of the
averaged `Papers.«arxiv-2210.10404».rfmExampleDim3Rates` system. -/
theorem rfmConstantProductionRate_rfmExampleDim3_bounds :
    6170 / 10000 < rfmConstantProductionRate (rfmRateAverage (2 * Real.pi) rfmExampleDim3Rates) ∧
    rfmConstantProductionRate (rfmRateAverage (2 * Real.pi) rfmExampleDim3Rates) <
      6171 / 10000 := by
  rw [rfmConstantProductionRate_rfmExampleDim3]
  obtain ⟨hlo, hhi⟩ := sqrt_193_bounds
  exact ⟨by linarith, by linarith⟩

end ConcreteDim3

/-! ## Cosine-Modulated Periodic Rate Family -/

section CosineRates

/-- Cosine-modulated $1$-periodic transition rate `t ↦ uBar + A * Real.cos (2 * Real.pi * t + φ)`.
-/
noncomputable def rfmCosineRate (uBar A φ t : ℝ) : ℝ :=
  uBar + A * Real.cos (2 * Real.pi * t + φ)

/-- Defining equality for `Papers.«arxiv-2210.10404».rfmCosineRate`. -/
theorem rfmCosineRate_def (uBar A φ t : ℝ) :
    rfmCosineRate uBar A φ t = uBar + A * Real.cos (2 * Real.pi * t + φ) := rfl

/-- When `|A| < uBar`, `Papers.«arxiv-2210.10404».rfmCosineRate uBar A φ t` is strictly positive for
all `t : ℝ`. -/
theorem rfmCosineRate_pos {uBar A φ : ℝ} (hA : |A| < uBar) (t : ℝ) :
    0 < rfmCosineRate uBar A φ t := by
  rw [rfmCosineRate_def]
  have hcos : |A * Real.cos (2 * Real.pi * t + φ)| ≤ |A| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg A) (Real.abs_cos_le_one _)
  linarith [(abs_le.mp hcos).1]

/-- `Papers.«arxiv-2210.10404».rfmCosineRate uBar A φ` is continuous on `ℝ`. -/
theorem rfmCosineRate_continuous (uBar A φ : ℝ) :
    Continuous (rfmCosineRate uBar A φ) := by
  change Continuous fun t ↦ uBar + A * Real.cos (2 * Real.pi * t + φ)
  fun_prop

/-- `Papers.«arxiv-2210.10404».rfmCosineRate uBar A φ` is $1$-periodic on `ℝ`. -/
theorem rfmCosineRate_periodic (uBar A φ : ℝ) :
    Periodic (rfmCosineRate uBar A φ) 1 := by
  intro t
  simp only [rfmCosineRate_def, mul_add, mul_one, add_right_comm (2 * Real.pi * t) (2 * Real.pi) φ,
    Real.cos_add_two_pi]

/-- The period-$1$ average of `Papers.«arxiv-2210.10404».rfmCosineRate uBar A φ` equals `uBar`. -/
theorem periodAverage_rfmCosineRate (uBar A φ : ℝ) :
    Dynamics.periodAverage 1 (rfmCosineRate uBar A φ) = uBar := by
  have hfun : rfmCosineRate uBar A φ = fun t ↦ uBar + A * Real.cos (2 * Real.pi * t + φ) := rfl
  have hc : IntervalIntegrable (fun _ : ℝ ↦ uBar) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have hg : IntervalIntegrable (fun t : ℝ ↦ A * Real.cos (2 * Real.pi * t + φ)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [hfun, Dynamics.periodAverage_add hc hg,
    Dynamics.periodAverage_const one_ne_zero, Dynamics.periodAverage_smul,
    Real.cos_periodic.periodAverage_comp_mul_add_eq_phaseAverage Real.two_pi_pos
      (div_self Real.two_pi_pos.ne').symm φ,
    Dynamics.phaseAverage_cos, mul_zero, add_zero]

/-- For nonzero amplitude `A ≠ 0`, `Papers.«arxiv-2210.10404».rfmCosineRate uBar A φ` is
non-constant on `ℝ`. -/
theorem rfmCosineRate_not_const {uBar A φ : ℝ} (hA : A ≠ 0) :
    ¬ ∃ c : ℝ, ∀ t : ℝ, rfmCosineRate uBar A φ t = c := by
  rintro ⟨c, hc⟩
  have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  have h1 := hc (-φ / (2 * Real.pi))
  have h2 := hc ((Real.pi - φ) / (2 * Real.pi))
  have harg1 : 2 * Real.pi * (-φ / (2 * Real.pi)) + φ = 0 := by field_simp [hpi]; ring
  have harg2 : 2 * Real.pi * ((Real.pi - φ) / (2 * Real.pi)) + φ = Real.pi := by
    field_simp [hpi]; ring
  rw [rfmCosineRate_def, harg1, Real.cos_zero, mul_one] at h1
  rw [rfmCosineRate_def, harg2, Real.cos_pi, mul_neg_one] at h2
  exact hA (by linarith)

/-- An $n$-dimensional RFM (`n ≥ 1`) with cosine-modulated initiation rate `rfmCosineRate uBar0 A φ`
(`A ≠ 0`, `|A| < uBar0`) and strictly positive constant remaining rates `c k` admits a
non-degenerate $1$-periodic solution. -/
theorem isRFMNonDegenerateSol_rfmCosineRate_zero {n : ℕ} [NeZero n]
    {uBar0 A φ : ℝ} (hA_ne : A ≠ 0) (hA_lt : |A| < uBar0)
    {c : Fin n → ℝ} (hc_pos : ∀ k, 0 < c k) :
    IsRFMNonDegenerateSol
      (rfmPeriodicSol 1 (Fin.cons (rfmCosineRate uBar0 A φ) (fun k _ ↦ c k))) := by
  refine isRFMNonDegenerateSol_of_const_tail one_pos ?_ ?_ ?_ ?_ (rfmCosineRate_not_const hA_ne)
  · exact fun i t ↦ Fin.cases (rfmCosineRate_pos hA_lt t) (fun k ↦ hc_pos k) i
  · exact fun i ↦ Fin.cases (rfmCosineRate_continuous uBar0 A φ) (fun _ ↦ continuous_const) i
  · exact fun i ↦ Fin.cases (rfmCosineRate_periodic uBar0 A φ) (fun _ _ ↦ rfl) i
  · exact fun k ↦ ⟨c k, fun _ ↦ rfl⟩

/-- An $n$-dimensional RFM (`n ≥ 1`) with strictly positive constant initial rates `c k` and
cosine-modulated exit rate `rfmCosineRate uBarN A φ` (`A ≠ 0`, `|A| < uBarN`) admits a
non-degenerate $1$-periodic solution. -/
theorem isRFMNonDegenerateSol_rfmCosineRate_last {n : ℕ} [NeZero n]
    {c : Fin n → ℝ} (hc_pos : ∀ k, 0 < c k)
    {uBarN A φ : ℝ} (hA_ne : A ≠ 0) (hA_lt : |A| < uBarN) :
    IsRFMNonDegenerateSol
      (rfmPeriodicSol 1 (Fin.snoc (fun k _ ↦ c k) (rfmCosineRate uBarN A φ))) := by
  refine isRFMNonDegenerateSol_of_const_init one_pos ?_ ?_ ?_ ?_ ?_
  · intro i t
    refine Fin.lastCases ?_ (fun k ↦ by simpa only [Fin.snoc_castSucc] using hc_pos k) i
    simpa only [Fin.snoc_last] using rfmCosineRate_pos hA_lt t
  · intro i
    refine Fin.lastCases ?_ (fun _ ↦ by simpa only [Fin.snoc_castSucc] using continuous_const) i
    simpa only [Fin.snoc_last] using rfmCosineRate_continuous uBarN A φ
  · intro i
    refine Fin.lastCases ?_ (fun _ _ ↦ by simp only [Fin.snoc_castSucc]) i
    simpa only [Fin.snoc_last] using rfmCosineRate_periodic uBarN A φ
  · exact fun k ↦ ⟨c k, fun _ ↦ by simp only [Fin.snoc_castSucc]⟩
  · simpa only [Fin.snoc_last] using rfmCosineRate_not_const hA_ne

end CosineRates

end Papers.arxiv_2210_10404
