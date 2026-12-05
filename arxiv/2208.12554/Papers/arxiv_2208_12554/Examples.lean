module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario E. Villanueva, Matthias A. Müller,
   Boris Houska, "Configuration-Constrained Tube MPC", arXiv:2208.12554,
   https://arxiv.org/abs/2208.12554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12554.PolytopicTubes
public import Papers.arxiv_2208_12554.ConfigurationDomains
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Illustrative Polytope Configurations and Tube MPC Benchmark Example

Concrete examples illustrating non-simple versus entirely simple template polytopes and
demonstrating that configuration-constrained tube MPC (CCTMPC) strictly outperforms both
fully parameterized tube MPC (FPTMPC) and disturbance affine feedback MPC (DAFMPC) on a
four-dimensional nilpotent linear system, formalized under standard Lean axioms.

## Main declarations

- `fig1Y`, `fig1y`, `fig1y'`: 3D template matrix $Y \in \mathbb{R}^{7 \times 3}$ and facet
  parameter vectors $y, y' \in \mathbb{R}^7$.
- `fig1_shared_facets`, `fig1_faceConfig_ne`, `fig1_not_entirelySimple`,
  `fig1_prime_entirelySimple`, `fig1_not_locallyConfigStable`, `fig1_prime_locallyConfigStable`:
  both polytopes share all $7$ facets, have distinct face configurations, and $P(Y, y)$ is neither
  entirely simple nor locally configuration stable whereas $P(Y, y')$ is both.
- `ex3A`, `ex3B`, `ex3C`, `ex3U`, `ex3W`, `ex3Y`, `ex3E`, `ex3ys`, `ex3OptLaw`: the 4D nilpotent
  control system, template matrix, reduced configuration matrix, optimal invariant parameter, and
  piecewise-linear optimal feedback law.
- `ex3A_cube_eq_zero`, `ex3_ys_mem_reduced_cone`, `ex3OptLaw_mem_U`, `ex3OptLaw_optimal_sq`,
  `ex3_optPolytope_isRCI`, `ex3_optPolytope_isEntirelySimple`,
  `ex3_optPolytope_locallyConfigStable`: nilpotency $A^3 = 0$, conic feasibility
  $E y_{\mathrm{s}} \le 0$, optimality of $\mu$, robust control invariance, and entire simplicity
  of $P(Y, y_{\mathrm{s}})$.
- `ex3ExtremeX03`, `ex3ExtremeX113`, `ex3ExtremeX213`, `ex3ExtremeX123`, `ex3ExtremeX223`,
  `ex3ExtremeX133`, `ex3ExtremeX233`, `ex3_fptmpc_infeasible`: extreme partial state trajectories
  at horizon $N = 3$ and infeasibility of FPTMPC achieving $P(Y, y_{\mathrm{s}})$.
- `ex3DisturbanceLaw`, `ex3OptLaw_two_step_eq_disturbanceLaw`, `ex3_dafmpc_not_affine`,
  `ex3_dafmpc_no_affineMap`: equivalent two-step disturbance feedback law and impossibility of
  affine interpolation (DAFMPC).

## Source correspondence

Formalizes Figure 1 (`fig::configuration`) and Section 6.3 Example 3 (`sec::ex3`, `eq::system3`,
`eq::muopt`, `eq::PTU1`--`eq::PTU4`, `eq::PTS1`--`eq::PTS4`, `eq::PTSU1`--`eq::PTSU4`) of
Villanueva, Müller, and Houska, *Configuration-Constrained Tube MPC*, `arXiv:2208.12554`.

## Formalization Notes

None for the results in this module.
-/

public section

namespace Papers.arxiv_2208_12554

open Matrix Set

private lemma submatrixRows_rank_eq_card_of_supported_zero {m n : ℕ}
    (Y : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin m))
    (h : ∀ d : Fin m → ℝ, (∀ i ∉ I, d i = 0) →
      (∀ j : Fin n, ∑ i : Fin m, Y i j * d i = 0) → ∀ i, d i = 0) :
    (submatrixRows Y I).rank = I.card := by
  have hinj : Function.Injective (submatrixRows Y I)ᵀ.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    classical
    let d : Fin m → ℝ := fun i ↦ if hi : i ∈ I then c ⟨i, hi⟩ else 0
    have hd_off : ∀ i ∉ I, d i = 0 := fun i hi ↦ dite_eq_right_iff.mpr fun hmem ↦ absurd hmem hi
    have hsum : ∀ j : Fin n, ∑ i : Fin m, Y i j * d i = 0 := by
      intro j
      have hcj : ((submatrixRows Y I)ᵀ *ᵥ c) j = 0 := congr_fun hc j
      rw [Matrix.mulVec, dotProduct] at hcj
      have hconv : ∑ i : Fin m, Y i j * d i =
          ∑ i : {i // i ∈ I}, (submatrixRows Y I)ᵀ j i * c i := by
        calc
          ∑ i : Fin m, Y i j * d i = ∑ i ∈ I, Y i j * d i :=
            (Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ by simp [d, hi]).symm
          _ = ∑ i : {i // i ∈ I}, Y i.1 j * d i.1 :=
            (Finset.sum_coe_sort I fun i ↦ Y i j * d i).symm
          _ = ∑ i : {i // i ∈ I}, (submatrixRows Y I)ᵀ j i * c i :=
            Finset.sum_congr rfl fun i _ ↦ by simp [d, i.2, submatrixRows_apply]
      rw [hconv, hcj]
    have hzero := h d hd_off hsum
    ext ⟨i, hi⟩
    simpa [d, hi] using hzero i
  calc
    (submatrixRows Y I).rank = (submatrixRows Y I)ᵀ.rank := (Matrix.rank_transpose _).symm
    _ = Module.finrank ℝ (LinearMap.range (submatrixRows Y I)ᵀ.mulVecLin) := rfl
    _ = Module.finrank ℝ ({i // i ∈ I} → ℝ) := LinearMap.finrank_range_of_inj hinj
    _ = Fintype.card {i // i ∈ I} := Module.finrank_pi ℝ
    _ = I.card := Fintype.card_coe I

section Figure1

/-- The $7 \times 3$ template matrix $Y$ with rows forming the six unit-cube facet normals
together with the oblique normal $(-1, 2, 2)$. -/
def fig1Y : Matrix (Fin 7) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 | 1, 1 | 2, 2 => 1
    | 3, 0 | 4, 0 | 5, 1 | 6, 2 => -1
    | 3, 1 | 3, 2 => 2
    | _, _ => 0

theorem fig1Y_def :
    fig1Y = Matrix.of fun i j ↦
      match i.1, j.1 with
      | 0, 0 | 1, 1 | 2, 2 => 1
      | 3, 0 | 4, 0 | 5, 1 | 6, 2 => -1
      | 3, 1 | 3, 2 => 2
      | _, _ => 0 := by rfl

@[simp]
theorem fig1Y_apply (i : Fin 7) (j : Fin 3) :
    fig1Y i j =
      match i.1, j.1 with
      | 0, 0 | 1, 1 | 2, 2 => 1
      | 3, 0 | 4, 0 | 5, 1 | 6, 2 => -1
      | 3, 1 | 3, 2 => 2
      | _, _ => 0 := by rfl

/-- The parameter vector $y = (1, 1, 1, 3, 1, 1, 1)^\top$ producing a non-simple 3D polytope. -/
def fig1y : Fin 7 → ℝ := fun i ↦ if i = 3 then 3 else 1
theorem fig1y_def : fig1y = fun i ↦ if i = 3 then 3 else 1 := by rfl
@[simp] theorem fig1y_apply (i : Fin 7) : fig1y i = if i = 3 then 3 else 1 := by rfl

/-- The perturbed parameter vector $y' = (1, 1, 1, 5/2, 1, 1, 1)^\top$ producing an entirely
simple 3D polytope. -/
noncomputable def fig1y' : Fin 7 → ℝ := fun i ↦ if i = 3 then 5 / 2 else 1
theorem fig1y'_def : fig1y' = fun i ↦ if i = 3 then 5 / 2 else 1 := by rfl
@[simp] theorem fig1y'_apply (i : Fin 7) : fig1y' i = if i = 3 then 5 / 2 else 1 := by rfl

private lemma fig1Y_mulVec (x : Fin 3 → ℝ) :
    (fig1Y *ᵥ x) 0 = x 0 ∧ (fig1Y *ᵥ x) 1 = x 1 ∧ (fig1Y *ᵥ x) 2 = x 2 ∧
    (fig1Y *ᵥ x) 3 = -x 0 + 2 * x 1 + 2 * x 2 ∧
    (fig1Y *ᵥ x) 4 = -x 0 ∧ (fig1Y *ᵥ x) 5 = -x 1 ∧ (fig1Y *ᵥ x) 6 = -x 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma fig1_mem_poly {y : Fin 7 → ℝ} {x : Fin 3 → ℝ}
    (h : x 0 ≤ y 0 ∧ x 1 ≤ y 1 ∧ x 2 ≤ y 2 ∧ -x 0 + 2 * x 1 + 2 * x 2 ≤ y 3 ∧
      -x 0 ≤ y 4 ∧ -x 1 ≤ y 5 ∧ -x 2 ≤ y 6) :
    fig1Y *ᵥ x ≤ y := by
  obtain ⟨m0, m1, m2, m3, m4, m5, m6⟩ := fig1Y_mulVec x
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  intro k
  fin_cases k
  · rw [Fin.zero_eta, m0]; exact h0
  · rw [Fin.mk_one, m1]; exact h1
  · change (fig1Y *ᵥ x) 2 ≤ y 2; rw [m2]; exact h2
  · change (fig1Y *ᵥ x) 3 ≤ y 3; rw [m3]; exact h3
  · change (fig1Y *ᵥ x) 4 ≤ y 4; rw [m4]; exact h4
  · change (fig1Y *ᵥ x) 5 ≤ y 5; rw [m5]; exact h5
  · change (fig1Y *ᵥ x) 6 ≤ y 6; rw [m6]; exact h6

/-- Both $P(Y, y)$ and $P(Y, y')$ have all seven singleton facets nonempty, so the collection of
all singletons is a shared partial face configuration. -/
theorem fig1_shared_facets :
    IsPartialFaceConfig fig1Y fig1y (Set.range fun i : Fin 7 ↦ {i}) ∧
    IsPartialFaceConfig fig1Y fig1y' (Set.range fun i : Fin 7 ↦ {i}) := by
  have hpt : ∀ {y : Fin 7 → ℝ} {i : Fin 7} (x : Fin 3 → ℝ),
      fig1Y *ᵥ x ≤ y → (fig1Y *ᵥ x) i = y i → {i} ∈ faceConfig fig1Y y := fun x hle heq ↦
    mem_faceConfig_iff.mpr ⟨x, mem_face_iff_eq.mpr ⟨hle, fun k hk ↦ by
      rw [Finset.mem_singleton.mp hk]; exact heq⟩⟩
  have hcheck : ∀ (y : Fin 7 → ℝ), (y = fig1y ∨ y = fig1y') →
      IsPartialFaceConfig fig1Y y (Set.range fun i : Fin 7 ↦ {i}) := by
    intro y hy
    rw [isPartialFaceConfig_iff]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · rcases hy with rfl | rfl <;> exact hpt ![1, 0, 0] (fig1_mem_poly (by norm_num))
        (by change (fig1Y *ᵥ _) 0 = _; rw [(fig1Y_mulVec _).1]; norm_num)
    · rcases hy with rfl | rfl <;> exact hpt ![0, 1, 0] (fig1_mem_poly (by norm_num))
        (by change (fig1Y *ᵥ _) 1 = _; rw [(fig1Y_mulVec _).2.1]; norm_num)
    · rcases hy with rfl | rfl <;> exact hpt ![0, 0, 1] (fig1_mem_poly (by norm_num))
        (by change (fig1Y *ᵥ _) 2 = _; rw [(fig1Y_mulVec _).2.2.1]; norm_num)
    · rcases hy with rfl | rfl
      · exact hpt ![1, 1, 1] (fig1_mem_poly (by norm_num))
          (by change (fig1Y *ᵥ _) 3 = _; rw [(fig1Y_mulVec _).2.2.2.1]; norm_num)
      · exact hpt ![1 / 2, 3 / 4, 3 / 4] (fig1_mem_poly (by norm_num))
          (by change (fig1Y *ᵥ _) 3 = _; rw [(fig1Y_mulVec _).2.2.2.1]; norm_num)
    · rcases hy with rfl | rfl <;> exact hpt ![-1, 0, 0] (fig1_mem_poly (by norm_num))
        (by change (fig1Y *ᵥ _) 4 = _; rw [(fig1Y_mulVec _).2.2.2.2.1]; norm_num)
    · rcases hy with rfl | rfl <;> exact hpt ![0, -1, 0] (fig1_mem_poly (by norm_num))
        (by change (fig1Y *ᵥ _) 5 = _; rw [(fig1Y_mulVec _).2.2.2.2.2.1]; norm_num)
    · rcases hy with rfl | rfl <;> exact hpt ![0, 0, -1] (fig1_mem_poly (by norm_num))
        (by change (fig1Y *ᵥ _) 6 = _; rw [(fig1Y_mulVec _).2.2.2.2.2.2]; norm_num)
  exact ⟨hcheck fig1y (Or.inl rfl), hcheck fig1y' (Or.inr rfl)⟩

private lemma fig1_four_face_nonempty :
    (face fig1Y fig1y {0, 1, 2, 3}).Nonempty := by
  obtain ⟨m0, m1, m2, m3, _⟩ := fig1Y_mulVec (fun _ ↦ (1 : ℝ))
  refine ⟨fun _ ↦ (1 : ℝ), mem_face_iff_eq.mpr ⟨fig1_mem_poly (by norm_num), fun i hi ↦ ?_⟩⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · rw [m0]; norm_num
  · rw [m1]; norm_num
  · rw [m2]; norm_num
  · rw [m3]; norm_num

/-- The polytope $P(Y, y)$ is not entirely simple: the four facets $\{0, 1, 2, 3\}$ meet at
$(1, 1, 1)$, so $Y_I \in \mathbb{R}^{4 \times 3}$ cannot have rank $4$. -/
theorem fig1_not_entirelySimple : ¬ IsEntirelySimple fig1Y fig1y := by
  intro hS
  have hle : ({0, 1, 2, 3} : Finset (Fin 7)).card ≤ 3 := hS.card_le fig1_four_face_nonempty
  have hcard : ({0, 1, 2, 3} : Finset (Fin 7)).card = 4 := by decide
  omega

/-- The polytope $P(Y, y')$ is entirely simple: every nonempty face $\mathcal{F}_I(y')$ has
linearly independent active facet normals, so $\mathrm{rank}(Y_I) = |I|$. -/
theorem fig1_prime_entirelySimple : IsEntirelySimple fig1Y fig1y' := by
  rw [isEntirelySimple_iff]
  intro I ⟨x, hx⟩
  have heq := (mem_face_iff_eq.mp hx).2
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := fig1Y_mulVec x
  have h04 : ¬ (0 ∈ I ∧ 4 ∈ I) := by
    rintro ⟨ha, hb⟩; have := heq 0 ha; have := heq 4 hb; simp at *; linarith
  have h15 : ¬ (1 ∈ I ∧ 5 ∈ I) := by
    rintro ⟨ha, hb⟩; have := heq 1 ha; have := heq 5 hb; simp at *; linarith
  have h26 : ¬ (2 ∈ I ∧ 6 ∈ I) := by
    rintro ⟨ha, hb⟩; have := heq 2 ha; have := heq 6 hb; simp at *; linarith
  have h3_gap : 3 ∈ I → (0 ∉ I ∧ 4 ∉ I) ∨ (1 ∉ I ∧ 5 ∉ I) ∨ (2 ∉ I ∧ 6 ∉ I) := by
    intro h3I
    by_contra hcon
    push Not at hcon
    rcases hcon with ⟨h04', h15', h26'⟩
    have hx0 : x 0 = 1 ∨ x 0 = -1 := by
      by_cases ha : 0 ∈ I
      · left; have := heq 0 ha; simp at *; linarith
      · right; have := heq 4 (h04' ha); simp at *; linarith
    have hx1 : x 1 = 1 ∨ x 1 = -1 := by
      by_cases ha : 1 ∈ I
      · left; have := heq 1 ha; simp at *; linarith
      · right; have := heq 5 (h15' ha); simp at *; linarith
    have hx2 : x 2 = 1 ∨ x 2 = -1 := by
      by_cases ha : 2 ∈ I
      · left; have := heq 2 ha; simp at *; linarith
      · right; have := heq 6 (h26' ha); simp at *; linarith
    have hx3 : -x 0 + 2 * x 1 + 2 * x 2 = 5 / 2 := by
      have := heq 3 h3I; simp at *; linarith
    rcases hx0 with hx0 | hx0 <;> rcases hx1 with hx1 | hx1 <;>
      rcases hx2 with hx2 | hx2 <;> linarith
  refine submatrixRows_rank_eq_card_of_supported_zero fig1Y I fun d hd_off hsum ↦ ?_
  have he0 : d 0 - d 3 - d 4 = 0 := by
    have := hsum 0; simp [Fin.sum_univ_succ] at this; linarith
  have he1 : d 1 + 2 * d 3 - d 5 = 0 := by
    have := hsum 1; simp [Fin.sum_univ_succ] at this; linarith
  have he2 : d 2 + 2 * d 3 - d 6 = 0 := by
    have := hsum 2; simp [Fin.sum_univ_succ] at this; linarith
  have hd3 : d 3 = 0 := by
    by_cases h3I : 3 ∈ I
    · rcases h3_gap h3I with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have := hd_off 0 ha; have := hd_off 4 hb; linarith
      · have := hd_off 1 ha; have := hd_off 5 hb; linarith
      · have := hd_off 2 ha; have := hd_off 6 hb; linarith
    · exact hd_off 3 h3I
  have hpair : ∀ {a b : Fin 7}, ¬ (a ∈ I ∧ b ∈ I) → d a = d b → d a = 0 ∧ d b = 0 := by
    intro a b hab hdb
    by_cases ha : a ∈ I
    · have := hd_off b fun hb ↦ hab ⟨ha, hb⟩; exact ⟨by linarith, this⟩
    · have := hd_off a ha; exact ⟨this, by linarith⟩
  obtain ⟨hd0, hd4⟩ := hpair h04 (by linarith)
  obtain ⟨hd1, hd5⟩ := hpair h15 (by linarith)
  obtain ⟨hd2, hd6⟩ := hpair h26 (by linarith)
  intro i
  fin_cases i <;> assumption

/-- The polytopes $P(Y, y)$ and $P(Y, y')$ have distinct face configurations. -/
theorem fig1_faceConfig_ne : faceConfig fig1Y fig1y ≠ faceConfig fig1Y fig1y' := by
  intro heq
  have hmem : ({0, 1, 2, 3} : Finset (Fin 7)) ∈ faceConfig fig1Y fig1y' := by
    rw [← heq, mem_faceConfig_iff]
    exact fig1_four_face_nonempty
  have hle : ({0, 1, 2, 3} : Finset (Fin 7)).card ≤ 3 :=
    fig1_prime_entirelySimple.card_le (mem_faceConfig_iff.mp hmem)
  have hcard : ({0, 1, 2, 3} : Finset (Fin 7)).card = 4 := by decide
  omega

/-- The non-simple polytope $P(Y, y)$ fails local configuration stability. -/
theorem fig1_not_locallyConfigStable : ¬ IsLocallyConfigStable fig1Y fig1y := by
  rw [locallyConfigStable_iff_entirelySimple]; exact fig1_not_entirelySimple

/-- The entirely simple polytope $P(Y, y')$ is locally configuration stable. -/
theorem fig1_prime_locallyConfigStable : IsLocallyConfigStable fig1Y fig1y' := by
  rw [locallyConfigStable_iff_entirelySimple]; exact fig1_prime_entirelySimple

end Figure1

section Example3

/-- State transition matrix $A \in \mathbb{R}^{4 \times 4}$ of the four-dimensional nilpotent
control system. -/
noncomputable def ex3A : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 2 | 1, 2 | 1, 3 => 1 / 2
    | 0, 3 => -(1 / 2)
    | 2, 3 => 1
    | _, _ => 0

theorem ex3A_def :
    ex3A = Matrix.of fun i j ↦
      match i.1, j.1 with
      | 0, 2 | 1, 2 | 1, 3 => 1 / 2
      | 0, 3 => -(1 / 2)
      | 2, 3 => 1
      | _, _ => 0 := by rfl

@[simp]
theorem ex3A_apply (i j : Fin 4) :
    ex3A i j =
      match i.1, j.1 with
      | 0, 2 | 1, 2 | 1, 3 => 1 / 2
      | 0, 3 => -(1 / 2)
      | 2, 3 => 1
      | _, _ => 0 := by rfl

/-- Input matrix $B \in \mathbb{R}^{4 \times 1}$ injecting scalar control into the second state
component. -/
def ex3B : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
theorem ex3B_def : ex3B = Matrix.of fun i _ ↦ if i = 1 then 1 else 0 := by rfl
@[simp] theorem ex3B_apply (i : Fin 4) (j : Fin 1) :
    ex3B i j = if i = 1 then 1 else 0 := by rfl

/-- Disturbance matrix $C \in \mathbb{R}^{4 \times 1}$ injecting scalar disturbance into the
fourth state component. -/
def ex3C : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 3 then 1 else 0
theorem ex3C_def : ex3C = Matrix.of fun i _ ↦ if i = 3 then 1 else 0 := by rfl
@[simp] theorem ex3C_apply (i : Fin 4) (j : Fin 1) :
    ex3C i j = if i = 3 then 1 else 0 := by rfl

/-- Admissible control set $\mathbb{U} = [0, 1] \subseteq \mathbb{R}^1$. -/
def ex3U : Set (Fin 1 → ℝ) := {u | 0 ≤ u 0 ∧ u 0 ≤ 1}
theorem ex3U_def : ex3U = {u | 0 ≤ u 0 ∧ u 0 ≤ 1} := by rfl
@[simp] theorem mem_ex3U_iff {u : Fin 1 → ℝ} : u ∈ ex3U ↔ 0 ≤ u 0 ∧ u 0 ≤ 1 := by rfl

/-- Disturbance set $\mathbb{W} = [-1, 1] \subseteq \mathbb{R}^1$. -/
def ex3W : Set (Fin 1 → ℝ) := {w | -1 ≤ w 0 ∧ w 0 ≤ 1}
theorem ex3W_def : ex3W = {w | -1 ≤ w 0 ∧ w 0 ≤ 1} := by rfl
@[simp] theorem mem_ex3W_iff {w : Fin 1 → ℝ} : w ∈ ex3W ↔ -1 ≤ w 0 ∧ w 0 ≤ 1 := by rfl

/-- Template matrix $Y \in \mathbb{R}^{6 \times 4}$ defining six facet directions in
$\mathbb{R}^4$. -/
def ex3Y : Matrix (Fin 6) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 3 | 2, 0 | 2, 2 => 1
    | 1, 3 | 2, 1 | 3, 2 | 4, 2 | 5, 1 => -1
    | 3, 1 | 4, 1 => 2
    | 4, 0 => -2
    | _, _ => 0

theorem ex3Y_def :
    ex3Y = Matrix.of fun i j ↦
      match i.1, j.1 with
      | 0, 3 | 2, 0 | 2, 2 => 1
      | 1, 3 | 2, 1 | 3, 2 | 4, 2 | 5, 1 => -1
      | 3, 1 | 4, 1 => 2
      | 4, 0 => -2
      | _, _ => 0 := by rfl

@[simp]
theorem ex3Y_apply (i : Fin 6) (j : Fin 4) :
    ex3Y i j =
      match i.1, j.1 with
      | 0, 3 | 2, 0 | 2, 2 => 1
      | 1, 3 | 2, 1 | 3, 2 | 4, 2 | 5, 1 => -1
      | 3, 1 | 4, 1 => 2
      | 4, 0 => -2
      | _, _ => 0 := by rfl

/-- Reduced vertex configuration matrix $E \in \mathbb{R}^{2 \times 6}$ associated with `ex3Y`. -/
def ex3E : Matrix (Fin 2) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 | 0, 1 | 1, 3 | 1, 4 => -1
    | 1, 2 | 1, 5 => -2
    | _, _ => 0

theorem ex3E_def :
    ex3E = Matrix.of fun i j ↦
      match i.1, j.1 with
      | 0, 0 | 0, 1 | 1, 3 | 1, 4 => -1
      | 1, 2 | 1, 5 => -2
      | _, _ => 0 := by rfl

@[simp]
theorem ex3E_apply (i : Fin 2) (j : Fin 6) :
    ex3E i j =
      match i.1, j.1 with
      | 0, 0 | 0, 1 | 1, 3 | 1, 4 => -1
      | 1, 2 | 1, 5 => -2
      | _, _ => 0 := by rfl

/-- Optimal invariant facet parameter $y_{\mathrm{s}} = (1, 1, 0, 1, 1, 0)^\top$. -/
def ex3ys : Fin 6 → ℝ := fun i ↦ if i = 2 ∨ i = 5 then 0 else 1
theorem ex3ys_def : ex3ys = fun i ↦ if i = 2 ∨ i = 5 then 0 else 1 := by rfl
@[simp] theorem ex3ys_apply (i : Fin 6) : ex3ys i = if i = 2 ∨ i = 5 then 0 else 1 := by rfl

/-- Saturated piecewise-linear optimal feedback law $\mu : \mathbb{R}^4 \to \mathbb{U}$ minimizing
$(x_2^+)^2$ over $u \in [0, 1]$. -/
noncomputable def ex3OptLaw (x : Fin 4 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ if 0 < x 2 + x 3 then 0 else if -2 ≤ x 2 + x 3 then -(x 2 + x 3) / 2 else 1

theorem ex3OptLaw_def :
    ex3OptLaw = fun x _ ↦
      if 0 < x 2 + x 3 then 0 else if -2 ≤ x 2 + x 3 then -(x 2 + x 3) / 2 else 1 := by rfl

@[simp] theorem ex3OptLaw_apply (x : Fin 4 → ℝ) (j : Fin 1) :
    ex3OptLaw x j =
      if 0 < x 2 + x 3 then 0 else if -2 ≤ x 2 + x 3 then -(x 2 + x 3) / 2 else 1 := by rfl

private lemma ex3Y_mulVec (x : Fin 4 → ℝ) :
    (ex3Y *ᵥ x) 0 = x 3 ∧ (ex3Y *ᵥ x) 1 = -x 3 ∧ (ex3Y *ᵥ x) 2 = x 0 - x 1 + x 2 ∧
    (ex3Y *ᵥ x) 3 = 2 * x 1 - x 2 ∧ (ex3Y *ᵥ x) 4 = -2 * x 0 + 2 * x 1 - x 2 ∧
    (ex3Y *ᵥ x) 5 = -x 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private lemma ex3_step (x : Fin 4 → ℝ) (u w : Fin 1 → ℝ) :
    let x' := ex3A *ᵥ x + ex3B *ᵥ u + ex3C *ᵥ w
    x' 0 = (x 2 - x 3) / 2 ∧ x' 1 = (x 2 + x 3) / 2 + u 0 ∧ x' 2 = x 3 ∧ x' 3 = w 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · simp [Matrix.mulVec, dotProduct]

/-- The state transition matrix `ex3A` is nilpotent of index $3$: $A^3 = 0$. -/
theorem ex3A_cube_eq_zero : ex3A ^ 3 = 0 := by
  ext i j
  rw [pow_succ, pow_two]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- The optimal invariant parameter $y_{\mathrm{s}}$ lies in the reduced configuration cone
$\{y \mid E y \le 0\}$. -/
theorem ex3_ys_mem_reduced_cone : ex3E *ᵥ ex3ys ≤ 0 := by
  intro i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six]

/-- The optimal feedback law always takes values in $\mathbb{U} = [0, 1]$. -/
theorem ex3OptLaw_mem_U (x : Fin 4 → ℝ) : ex3OptLaw x ∈ ex3U := by
  rw [mem_ex3U_iff, ex3OptLaw_apply]
  split_ifs with h1 h2
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by norm_num, by norm_num⟩

/-- At every state $x \in \mathbb{R}^4$, `ex3OptLaw x` minimizes the squared second component
$(x_2^+)^2$ over all admissible controls $u \in \mathbb{U}$. -/
theorem ex3OptLaw_optimal_sq (x : Fin 4 → ℝ) {u : Fin 1 → ℝ} (hu : u ∈ ex3U) (w : Fin 1 → ℝ) :
    ((ex3A *ᵥ x + ex3B *ᵥ ex3OptLaw x + ex3C *ᵥ w) 1) ^ 2 ≤
      ((ex3A *ᵥ x + ex3B *ᵥ u + ex3C *ᵥ w) 1) ^ 2 := by
  rw [mem_ex3U_iff] at hu
  rw [(ex3_step x (ex3OptLaw x) w).2.1, (ex3_step x u w).2.1, ex3OptLaw_apply]
  split_ifs with h1 h2
  · nlinarith
  · have hzero : (x 2 + x 3) / 2 + -(x 2 + x 3) / 2 = 0 := by ring
    rw [hzero]; nlinarith
  · nlinarith

/-- The polytope $P(Y, y_{\mathrm{s}})$ is robust control invariant for `(ex3A, ex3B, ex3C)` on
$(\mathbb{U}, \mathbb{W})$, witnessed explicitly by the piecewise-linear law `ex3OptLaw`. -/
theorem ex3_optPolytope_isRCI :
    IsRCI (fun _ : Fin 1 ↦ ex3A) (fun _ : Fin 1 ↦ ex3B) ex3C ex3U ex3W
      (ex3Y.halfspacePolyhedron ex3ys) := by
  rw [isRCI_iff]
  refine ⟨ex3OptLaw, ex3OptLaw_mem_U, ?_⟩
  rintro z hz
  rw [mem_closedLoopProp_iff] at hz
  rcases hz with ⟨x, hx, w, hw, AB, hAB, rfl⟩
  have hAB_eq : AB = (ex3A, ex3B) := by
    rw [matrixPolytope_def] at hAB
    have hrange : (Set.range fun _ : Fin 1 ↦ (ex3A, ex3B)) = {(ex3A, ex3B)} := by ext p; simp
    rw [hrange, convexHull_singleton, Set.mem_singleton_iff] at hAB
    exact hAB
  subst hAB_eq
  rw [Matrix.mem_halfspacePolyhedron_iff] at hx ⊢
  rw [mem_ex3W_iff] at hw
  obtain ⟨hy0, hy1, hy2, hy3, hy4, hy5⟩ := ex3Y_mulVec x
  have h0 : x 3 ≤ 1 := by simpa [hy0] using hx 0
  have h1 : -x 3 ≤ 1 := by simpa [hy1] using hx 1
  have h2 : x 0 - x 1 + x 2 ≤ 0 := by simpa [hy2] using hx 2
  have h3 : 2 * x 1 - x 2 ≤ 1 := by simpa [hy3] using hx 3
  have h4 : -2 * x 0 + 2 * x 1 - x 2 ≤ 1 := by simpa [hy4] using hx 4
  have h5 : -x 1 ≤ 0 := by simpa [hy5] using hx 5
  set x' := ex3A *ᵥ x + ex3B *ᵥ ex3OptLaw x + ex3C *ᵥ w
  obtain ⟨hs0, hs1, hs2, hs3⟩ := ex3_step x (ex3OptLaw x) w
  obtain ⟨hn0, hn1, hn2, hn3, hn4, hn5⟩ := ex3Y_mulVec x'
  have hx' : x' 3 ≤ 1 ∧ -x' 3 ≤ 1 ∧ x' 0 - x' 1 + x' 2 ≤ 0 ∧
      2 * x' 1 - x' 2 ≤ 1 ∧ -2 * x' 0 + 2 * x' 1 - x' 2 ≤ 1 ∧ -x' 1 ≤ 0 := by
    by_cases hpos : 0 < x 2 + x 3
    · have hu0 : ex3OptLaw x 0 = 0 := by simp [hpos]
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · have hge : -2 ≤ x 2 + x 3 := by linarith
      have hu0 : ex3OptLaw x 0 = -(x 2 + x 3) / 2 := by simp [hpos, hge]
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  intro i
  fin_cases i
  · rw [Fin.zero_eta, hn0]; simp only [ex3ys_apply]; norm_num; linarith
  · rw [Fin.mk_one, hn1]; simp only [ex3ys_apply]; norm_num; linarith
  · change (ex3Y *ᵥ x') 2 ≤ ex3ys 2; rw [hn2]; simp only [ex3ys_apply]; norm_num; linarith
  · change (ex3Y *ᵥ x') 3 ≤ ex3ys 3; rw [hn3]; simp only [ex3ys_apply]; norm_num; linarith
  · change (ex3Y *ᵥ x') 4 ≤ ex3ys 4; rw [hn4]; simp only [ex3ys_apply]; norm_num; linarith
  · change (ex3Y *ᵥ x') 5 ≤ ex3ys 5; rw [hn5]; simp only [ex3ys_apply]; norm_num; linarith

/-- The optimal RCI polytope $P(Y, y_{\mathrm{s}})$ is entirely simple. -/
theorem ex3_optPolytope_isEntirelySimple : IsEntirelySimple ex3Y ex3ys := by
  rw [isEntirelySimple_iff]
  intro I ⟨x, hx⟩
  have heq := (mem_face_iff_eq.mp hx).2
  obtain ⟨hy0, hy1, hy2, hy3, hy4, hy5⟩ := ex3Y_mulVec x
  have h01 : ¬ (0 ∈ I ∧ 1 ∈ I) := by
    rintro ⟨ha, hb⟩; have := heq 0 ha; have := heq 1 hb; simp at *; linarith
  have h2345 : ¬ (2 ∈ I ∧ 3 ∈ I ∧ 4 ∈ I ∧ 5 ∈ I) := by
    rintro ⟨h2, h3, h4, h5⟩
    have := heq 2 h2; have := heq 3 h3; have := heq 4 h4; have := heq 5 h5
    simp at *; linarith
  refine submatrixRows_rank_eq_card_of_supported_zero ex3Y I fun d hd_off hsum ↦ ?_
  have hj0 : d 2 - 2 * d 4 = 0 := by have := hsum 0; simp [Fin.sum_univ_six] at this; linarith
  have hj1 : -d 2 + 2 * d 3 + 2 * d 4 - d 5 = 0 := by
    have := hsum 1; simp [Fin.sum_univ_six] at this; linarith
  have hj2 : d 2 - d 3 - d 4 = 0 := by have := hsum 2; simp [Fin.sum_univ_six] at this; linarith
  have hj3 : d 0 - d 1 = 0 := by have := hsum 3; simp [Fin.sum_univ_six] at this; linarith
  have hd01 : d 0 = 0 ∧ d 1 = 0 := by
    by_cases ha : 0 ∈ I
    · have := hd_off 1 fun hb ↦ h01 ⟨ha, hb⟩; exact ⟨by linarith, this⟩
    · have := hd_off 0 ha; exact ⟨this, by linarith⟩
  have hd4 : d 4 = 0 := by
    by_cases h2 : 2 ∈ I
    · by_cases h3 : 3 ∈ I
      · by_cases h4 : 4 ∈ I
        · have := hd_off 5 fun h5 ↦ h2345 ⟨h2, h3, h4, h5⟩; linarith
        · exact hd_off 4 h4
      · have := hd_off 3 h3; linarith
    · have := hd_off 2 h2; linarith
  obtain ⟨hd0, hd1⟩ := hd01
  have hd2 : d 2 = 0 := by linarith
  have hd3 : d 3 = 0 := by linarith
  have hd5 : d 5 = 0 := by linarith
  intro i
  fin_cases i <;> assumption

/-- The optimal RCI polytope $P(Y, y_{\mathrm{s}})$ is locally configuration stable. -/
theorem ex3_optPolytope_locallyConfigStable : IsLocallyConfigStable ex3Y ex3ys := by
  rw [locallyConfigStable_iff_entirelySimple]; exact ex3_optPolytope_isEntirelySimple

/-- Nominal extreme partial state trajectory $\tilde x^{0, 3}$ at horizon $3$. -/
def ex3ExtremeX03 (u : Fin 5 → ℝ) : Fin 4 → ℝ := ![0, u 0, 0, 0]
theorem ex3ExtremeX03_def : ex3ExtremeX03 = fun u ↦ ![0, u 0, 0, 0] := by rfl
@[simp] theorem ex3ExtremeX03_apply (u : Fin 5 → ℝ) (i : Fin 4) :
    ex3ExtremeX03 u i = (![0, u 0, 0, 0] : Fin 4 → ℝ) i := by rfl

/-- Extreme partial state trajectory $\tilde x^{1, 1, 3}$ excited at step $0$ by $w = +1$. -/
noncomputable def ex3ExtremeX113 (u : Fin 5 → ℝ) : Fin 4 → ℝ := ![1 / 2, 1 / 2 + u 1, 0, 0]
theorem ex3ExtremeX113_def : ex3ExtremeX113 = fun u ↦ ![1 / 2, 1 / 2 + u 1, 0, 0] := by rfl
@[simp] theorem ex3ExtremeX113_apply (u : Fin 5 → ℝ) (i : Fin 4) :
    ex3ExtremeX113 u i = (![1 / 2, 1 / 2 + u 1, 0, 0] : Fin 4 → ℝ) i := by rfl

/-- Extreme partial state trajectory $\tilde x^{2, 1, 3}$ excited at step $0$ by $w = -1$. -/
noncomputable def ex3ExtremeX213 (u : Fin 5 → ℝ) : Fin 4 → ℝ :=
  ![-(1 / 2), -(1 / 2) + u 2, 0, 0]
theorem ex3ExtremeX213_def : ex3ExtremeX213 = fun u ↦ ![-(1 / 2), -(1 / 2) + u 2, 0, 0] := by rfl
@[simp] theorem ex3ExtremeX213_apply (u : Fin 5 → ℝ) (i : Fin 4) :
    ex3ExtremeX213 u i = (![-(1 / 2), -(1 / 2) + u 2, 0, 0] : Fin 4 → ℝ) i := by rfl

/-- Extreme partial state trajectory $\tilde x^{1, 2, 3}$ excited at step $1$ by $w = +1$. -/
noncomputable def ex3ExtremeX123 (u : Fin 5 → ℝ) : Fin 4 → ℝ := ![-(1 / 2), 1 / 2 + u 3, 1, 0]
theorem ex3ExtremeX123_def : ex3ExtremeX123 = fun u ↦ ![-(1 / 2), 1 / 2 + u 3, 1, 0] := by rfl
@[simp] theorem ex3ExtremeX123_apply (u : Fin 5 → ℝ) (i : Fin 4) :
    ex3ExtremeX123 u i = (![-(1 / 2), 1 / 2 + u 3, 1, 0] : Fin 4 → ℝ) i := by rfl

/-- Extreme partial state trajectory $\tilde x^{2, 2, 3}$ excited at step $1$ by $w = -1$. -/
noncomputable def ex3ExtremeX223 (u : Fin 5 → ℝ) : Fin 4 → ℝ := ![1 / 2, -(1 / 2) + u 4, -1, 0]
theorem ex3ExtremeX223_def : ex3ExtremeX223 = fun u ↦ ![1 / 2, -(1 / 2) + u 4, -1, 0] := by rfl
@[simp] theorem ex3ExtremeX223_apply (u : Fin 5 → ℝ) (i : Fin 4) :
    ex3ExtremeX223 u i = (![1 / 2, -(1 / 2) + u 4, -1, 0] : Fin 4 → ℝ) i := by rfl

/-- Extreme partial state trajectory $\tilde x^{1, 3, 3}$ excited at step $2$ by $w = +1$. -/
def ex3ExtremeX133 : Fin 4 → ℝ := ![0, 0, 0, 1]
theorem ex3ExtremeX133_def : ex3ExtremeX133 = ![0, 0, 0, 1] := by rfl
@[simp] theorem ex3ExtremeX133_apply (i : Fin 4) :
    ex3ExtremeX133 i = (![0, 0, 0, 1] : Fin 4 → ℝ) i := by rfl

/-- Extreme partial state trajectory $\tilde x^{2, 3, 3}$ excited at step $2$ by $w = -1$. -/
def ex3ExtremeX233 : Fin 4 → ℝ := ![0, 0, 0, -1]
theorem ex3ExtremeX233_def : ex3ExtremeX233 = ![0, 0, 0, -1] := by rfl
@[simp] theorem ex3ExtremeX233_apply (i : Fin 4) :
    ex3ExtremeX233 i = (![0, 0, 0, -1] : Fin 4 → ℝ) i := by rfl

/-- Impossibility of FPTMPC achieving the optimal RCI polytope $P(Y, y_{\mathrm{s}})$: no control
parameter vector $\tilde u \in \mathbb{R}^5$ satisfies all four extreme input constraints and all
eight extreme trajectory inclusions simultaneously. -/
theorem ex3_fptmpc_infeasible :
    ¬ ∃ u : Fin 5 → ℝ,
      u 0 + u 1 + u 3 ∈ Set.Icc (0 : ℝ) 1 ∧
      u 0 + u 1 + u 4 ∈ Set.Icc (0 : ℝ) 1 ∧
      u 0 + u 2 + u 3 ∈ Set.Icc (0 : ℝ) 1 ∧
      u 0 + u 2 + u 4 ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ d ∈ ({ex3ExtremeX133, ex3ExtremeX233} : Set (Fin 4 → ℝ)),
        ex3ExtremeX03 u + ex3ExtremeX113 u + ex3ExtremeX123 u + d ∈
          ex3Y.halfspacePolyhedron ex3ys ∧
        ex3ExtremeX03 u + ex3ExtremeX113 u + ex3ExtremeX223 u + d ∈
          ex3Y.halfspacePolyhedron ex3ys ∧
        ex3ExtremeX03 u + ex3ExtremeX213 u + ex3ExtremeX123 u + d ∈
          ex3Y.halfspacePolyhedron ex3ys ∧
        ex3ExtremeX03 u + ex3ExtremeX213 u + ex3ExtremeX223 u + d ∈
          ex3Y.halfspacePolyhedron ex3ys := by
  rintro ⟨u, hu1, hu2, hu3, hu4, htraj⟩
  obtain ⟨hs1, hs2, hs3, hs4⟩ := htraj ex3ExtremeX133 (Or.inl rfl)
  rw [Matrix.mem_halfspacePolyhedron_iff] at hs1 hs2 hs3 hs4
  have hr1 := hs1 3; have hr2 := hs2 3; have hr3 := hs3 4; have hr4 := hs4 5
  have he1 : (ex3Y *ᵥ (ex3ExtremeX03 u + ex3ExtremeX113 u + ex3ExtremeX123 u +
      ex3ExtremeX133)) 3 = 1 + 2 * (u 0 + u 1 + u 3) := by
    rw [(ex3Y_mulVec _).2.2.2.1]; simp; ring
  have he2 : (ex3Y *ᵥ (ex3ExtremeX03 u + ex3ExtremeX113 u + ex3ExtremeX223 u +
      ex3ExtremeX133)) 3 = 1 + 2 * (u 0 + u 1 + u 4) := by
    rw [(ex3Y_mulVec _).2.2.2.1]; simp; ring
  have he3 : (ex3Y *ᵥ (ex3ExtremeX03 u + ex3ExtremeX213 u + ex3ExtremeX123 u +
      ex3ExtremeX133)) 4 = 1 + 2 * (u 0 + u 2 + u 3) := by
    rw [(ex3Y_mulVec _).2.2.2.2.1]; simp; ring
  have he4 : (ex3Y *ᵥ (ex3ExtremeX03 u + ex3ExtremeX213 u + ex3ExtremeX223 u +
      ex3ExtremeX133)) 5 = 1 - (u 0 + u 2 + u 4) := by
    rw [(ex3Y_mulVec _).2.2.2.2.2]; simp; ring
  simp only [ex3ys_apply] at hr1 hr2 hr3 hr4
  norm_num at hr1 hr2 hr3 hr4
  have hq1 : u 0 + u 1 + u 3 = 0 := by linarith [hu1.1]
  have hq2 : u 0 + u 1 + u 4 = 0 := by linarith [hu2.1]
  have hq3 : u 0 + u 2 + u 3 = 0 := by linarith [hu3.1]
  have hq4 : u 0 + u 2 + u 4 = 1 := by linarith [hu4.2]
  linarith

/-- Two-step disturbance feedback representation $\widetilde\mu(w^-, w^{--})$ of the optimal
control law `ex3OptLaw`. -/
noncomputable def ex3DisturbanceLaw (w1 w2 : ℝ) : ℝ :=
  if 0 < w1 + w2 then 0 else if -2 ≤ w1 + w2 then -(w1 + w2) / 2 else 1

theorem ex3DisturbanceLaw_def :
    ex3DisturbanceLaw = fun w1 w2 ↦
      if 0 < w1 + w2 then 0 else if -2 ≤ w1 + w2 then -(w1 + w2) / 2 else 1 := by rfl

theorem ex3DisturbanceLaw_apply (w1 w2 : ℝ) :
    ex3DisturbanceLaw w1 w2 =
      if 0 < w1 + w2 then 0 else if -2 ≤ w1 + w2 then -(w1 + w2) / 2 else 1 := by rfl

/-- After two steps of the dynamics with disturbances $w^{--}$ and $w^-$, the optimal state
feedback law `ex3OptLaw` coincides with `ex3DisturbanceLaw`. -/
theorem ex3OptLaw_two_step_eq_disturbanceLaw (x₀ : Fin 4 → ℝ) (u₀ u₁ : Fin 1 → ℝ)
    (w1 w2 : ℝ) :
    let x₁ := ex3A *ᵥ x₀ + ex3B *ᵥ u₀ + ex3C *ᵥ (fun _ ↦ w2)
    let x₂ := ex3A *ᵥ x₁ + ex3B *ᵥ u₁ + ex3C *ᵥ (fun _ ↦ w1)
    ex3OptLaw x₂ 0 = ex3DisturbanceLaw w1 w2 := by
  intro x₁ x₂
  have h1 : x₁ 3 = w2 := (ex3_step x₀ u₀ (fun _ ↦ w2)).2.2.2
  have h2 := ex3_step x₁ u₁ (fun _ ↦ w1)
  have hsum : x₂ 2 + x₂ 3 = w1 + w2 := by
    dsimp only [x₂]; rw [h2.2.2.1, h2.2.2.2, h1, add_comm]
  rw [ex3OptLaw_apply, ex3DisturbanceLaw_apply, hsum]

theorem ex3DisturbanceLaw_neg_one_one : ex3DisturbanceLaw (-1) 1 = 0 := by
  rw [ex3DisturbanceLaw_apply]; norm_num

theorem ex3DisturbanceLaw_one_one : ex3DisturbanceLaw 1 1 = 0 := by
  rw [ex3DisturbanceLaw_apply]; norm_num

theorem ex3DisturbanceLaw_neg_one_neg_one : ex3DisturbanceLaw (-1) (-1) = 1 := by
  rw [ex3DisturbanceLaw_apply]; norm_num

theorem ex3DisturbanceLaw_one_neg_one : ex3DisturbanceLaw 1 (-1) = 0 := by
  rw [ex3DisturbanceLaw_apply]; norm_num

/-- Impossibility of affine disturbance feedback interpolation (DAFMPC): no affine function
$c_0 + c_1 w^- + c_2 w^{--}$ interpolates the four optimal extreme-scenario values of
`ex3DisturbanceLaw`. -/
theorem ex3_dafmpc_not_affine :
    ¬ ∃ c₀ c₁ c₂ : ℝ,
      c₀ + c₁ * (-1) + c₂ * 1 = ex3DisturbanceLaw (-1) 1 ∧
      c₀ + c₁ * 1 + c₂ * 1 = ex3DisturbanceLaw 1 1 ∧
      c₀ + c₁ * (-1) + c₂ * (-1) = ex3DisturbanceLaw (-1) (-1) ∧
      c₀ + c₁ * 1 + c₂ * (-1) = ex3DisturbanceLaw 1 (-1) := by
  rintro ⟨c₀, c₁, c₂, h1, h2, h3, h4⟩
  rw [ex3DisturbanceLaw_neg_one_one] at h1
  rw [ex3DisturbanceLaw_one_one] at h2
  rw [ex3DisturbanceLaw_neg_one_neg_one] at h3
  rw [ex3DisturbanceLaw_one_neg_one] at h4
  linarith

/-- No affine map $f : \mathbb{R}^2 \to \mathbb{R}$ agrees with `ex3DisturbanceLaw` on
$[-1, 1] \times [-1, 1]$. -/
theorem ex3_dafmpc_no_affineMap :
    ¬ ∃ f : (ℝ × ℝ) →ᵃ[ℝ] ℝ,
      ∀ w₁ ∈ Set.Icc (-1 : ℝ) 1, ∀ w₂ ∈ Set.Icc (-1 : ℝ) 1,
        f (w₁, w₂) = ex3DisturbanceLaw w₁ w₂ := by
  rintro ⟨f, hf⟩
  have h1 : f (-1, 1) = 0 := by
    rw [hf (-1) (by norm_num) 1 (by norm_num), ex3DisturbanceLaw_neg_one_one]
  have h2 : f (1, 1) = 0 := by
    rw [hf 1 (by norm_num) 1 (by norm_num), ex3DisturbanceLaw_one_one]
  have h3 : f (-1, -1) = 1 := by
    rw [hf (-1) (by norm_num) (-1) (by norm_num), ex3DisturbanceLaw_neg_one_neg_one]
  have h4 : f (1, -1) = 0 := by
    rw [hf 1 (by norm_num) (-1) (by norm_num), ex3DisturbanceLaw_one_neg_one]
  have heq : f (1, 1) - f (-1, 1) = f (1, -1) - f (-1, -1) := by
    have ha := (f.linear_apply_vsub (1, 1) (-1, 1)).symm
    have hb := (f.linear_apply_vsub (1, -1) (-1, -1)).symm
    have hv : ((1 : ℝ), (1 : ℝ)) -ᵥ (-1, 1) = ((1 : ℝ), (-1 : ℝ)) -ᵥ (-1, -1) := by
      ext <;> norm_num
    rw [vsub_eq_sub] at ha hb
    rw [ha, hb, hv]
  linarith

end Example3

end Papers.arxiv_2208_12554
