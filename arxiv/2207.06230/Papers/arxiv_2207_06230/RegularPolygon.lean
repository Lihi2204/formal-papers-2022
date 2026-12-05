module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Kula, "Intersections of vertical
   lines with non-vertical lines", arXiv:2207.06230 (v1), https://arxiv.org/abs/2207.06230.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_06230.ParallelCover
public import Papers.arxiv_2207_06230.TrigOrbit

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Parallel Cover Sizes `I(Q)` of Regular Polygons and Centered Regular Polygons

Computes the exact parallel-cover cardinality set $I(Q)$ for the vertices of a regular $n$-gon
and a regular $n$-gon together with its center, as stated in Mateusz Kula, *"Intersections of
vertical lines with non-vertical lines"* (`arXiv:2207.06230v1`, `main.tex:73-75` and `88-94`).

## Main declarations

- `Papers.«arxiv-2207.06230».regPolyVertex`, `Papers.«arxiv-2207.06230».regPolyVertices`: the
  `n` vertices `(cos(2πj/n), sin(2πj/n))` (`0 ≤ j < n`) of the unit regular `n`-gon.
- `Papers.«arxiv-2207.06230».centeredRegPolyVertices`: the `n + 1` points consisting of the
  center `(0, 0)` together with `regPolyVertices n`.
- `Papers.«arxiv-2207.06230».regPolyVertices_card`,
  `Papers.«arxiv-2207.06230».regPolyVertices_not_collinear`: cardinality `n` and non-collinearity
  for `3 ≤ n`.
- `Papers.«arxiv-2207.06230».parallelCoverSizes_regPoly_even`:
  `I(q₁, ..., q_{2k}) = {k, k + 1, 2k}` for `1 ≤ k` (`main.tex:90`, item (1)).
- `Papers.«arxiv-2207.06230».parallelCoverSizes_regPoly_odd`:
  `I(q₁, ..., q_{2k+1}) = {k + 1, 2k + 1}` for `1 ≤ k` (`main.tex:91`, item (2); see
  Formalization notes).
- `Papers.«arxiv-2207.06230».parallelCoverSizes_centeredRegPoly_fourMulAddTwo`:
  `I(q, q₁, ..., q_{4k+2}) = {2k + 1, 2k + 3, 4k + 3}` for `1 ≤ k` (`main.tex:92`, item (3)).
- `Papers.«arxiv-2207.06230».parallelCoverSizes_centeredRegPoly_fourMul`:
  `I(q, q₁, ..., q_{4k}) = {2k + 1, 4k + 1}` for `1 ≤ k` (`main.tex:93`, item (4)).

## Source correspondence

- `main.tex:73-75`: `regPolyVertices 7`, `parallelCoverSizes_regPoly_heptagon` (`I = {4, 7}`).
- `main.tex:90` (1): `parallelCoverSizes_regPoly_even`.
- `main.tex:91` (2): `parallelCoverSizes_regPoly_odd`.
- `main.tex:92` (3): `parallelCoverSizes_centeredRegPoly_fourMulAddTwo`.
- `main.tex:93` (4): `parallelCoverSizes_centeredRegPoly_fourMul`.

## Formalization notes

- At `main.tex:91` (item (2)), the preprint writes $I(q_1,\ldots,q_n)=\{k,2k+1\}$ for $n=2k+1$.
  Every non-generic direction parallel to an edge or diagonal of a regular $(2k+1)$-gon partitions
  its $2k+1$ vertices into $k$ symmetric pairs and $1$ opposite vertex on the axis of symmetry,
  producing $k+1$ parallel lines rather than $k$ (matching the author's own values $4$ and $7$
  for $n=7=2\cdot 3+1$ at `main.tex:74,79`). We formalize the sharp identity
  `{k + 1, 2 * k + 1}` in `parallelCoverSizes_regPoly_odd` and prove counterexamples for `k = 1`
  and `k = 3` in `MainResults.lean`.
-/

public section

namespace Papers.arxiv_2207_06230

/-- The `j`-th vertex `(cos(2πj/n), sin(2πj/n))` of the unit regular `n`-gon. -/
noncomputable def regPolyVertex (n j : ℕ) : ℝ × ℝ :=
  (Real.cos (2 * Real.pi * j / n), Real.sin (2 * Real.pi * j / n))

/-- Definitional equation for `regPolyVertex`. -/
theorem regPolyVertex_def (n j : ℕ) :
    regPolyVertex n j = (Real.cos (2 * Real.pi * j / n), Real.sin (2 * Real.pi * j / n)) := by rfl

/-- The finite set of `n` vertices of the unit regular `n`-gon. -/
noncomputable def regPolyVertices (n : ℕ) : Finset (ℝ × ℝ) := by
  classical
  exact (Finset.range n).image (regPolyVertex n)

/-- Membership characterization for `regPolyVertices`. -/
@[simp] theorem mem_regPolyVertices_iff {n : ℕ} {p : ℝ × ℝ} :
    p ∈ regPolyVertices n ↔ ∃ j < n, regPolyVertex n j = p := by
  classical
  simp [regPolyVertices]

/-- The finite set consisting of the center `(0, 0)` and the `n` vertices of the unit regular
`n`-gon. -/
noncomputable def centeredRegPolyVertices (n : ℕ) : Finset (ℝ × ℝ) := by
  classical
  exact insert (0, 0) (regPolyVertices n)

/-- Membership characterization for `centeredRegPolyVertices`. -/
@[simp] theorem mem_centeredRegPolyVertices_iff {n : ℕ} {p : ℝ × ℝ} :
    p ∈ centeredRegPolyVertices n ↔ p = (0, 0) ∨ p ∈ regPolyVertices n := by
  classical
  simp [centeredRegPolyVertices]

/-- Every vertex of `regPolyVertices n` belongs to `centeredRegPolyVertices n`. -/
theorem regPolyVertices_subset_centeredRegPolyVertices (n : ℕ) :
    (regPolyVertices n : Set (ℝ × ℝ)) ⊆ centeredRegPolyVertices n := by
  intro p hp
  exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hp))

private lemma regPolyVertex_injOn {n : ℕ} (hn : 1 ≤ n) :
    Set.InjOn (regPolyVertex n) (Finset.range n : Set ℕ) := by
  intro i hi j hj heq
  simp only [Finset.mem_coe, Finset.mem_range] at hi hj
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hcos := congrArg Prod.fst heq
  have hsin := congrArg Prod.snd heq
  dsimp [regPolyVertex] at hcos hsin
  rw [cos_eq_cos_iff_int] at hcos
  rw [sin_eq_sin_iff_int] at hsin
  rcases hcos with ⟨k₁, hk₁⟩ | ⟨k, hk⟩
  · rcases hsin with ⟨k, hk⟩ | ⟨k₂, hk₂⟩
    · field_simp [hn0] at hk
      have hint : (i : ℤ) - (j : ℤ) = (n : ℤ) * k := by exact_mod_cast hk
      have hk0 : k = 0 := by nlinarith
      subst hk0
      omega
    · field_simp [hn0] at hk₁ hk₂
      have hint1 : (i : ℤ) + (j : ℤ) = (n : ℤ) * k₁ := by exact_mod_cast hk₁
      have hint2 : 2 * ((i : ℤ) + (j : ℤ)) = (n : ℤ) * (1 + 2 * k₂) := by exact_mod_cast hk₂
      have hmul : (n : ℤ) * (2 * k₁ - (1 + 2 * k₂)) = 0 := by
        linear_combination hint2 - 2 * hint1
      have hzero : 2 * k₁ - (1 + 2 * k₂) = 0 :=
        (mul_eq_zero.mp hmul).resolve_left (by omega)
      omega
  · field_simp [hn0] at hk
    have hint : (i : ℤ) - (j : ℤ) = (n : ℤ) * k := by exact_mod_cast hk
    have hk0 : k = 0 := by nlinarith
    subst hk0
    omega

/-- The regular `n`-gon has `n` distinct vertices for `n ≥ 1`. -/
theorem regPolyVertices_card {n : ℕ} (hn : 1 ≤ n) : (regPolyVertices n).card = n := by
  classical
  unfold regPolyVertices
  rw [Finset.card_image_of_injOn (regPolyVertex_injOn hn), Finset.card_range]

/-- The origin `(0, 0)` does not lie on the unit circle of `regPolyVertices n`. -/
theorem origin_notMem_regPolyVertices (n : ℕ) : (0, 0) ∉ regPolyVertices n := by
  classical
  simp only [regPolyVertices, Finset.mem_image, Finset.mem_range]
  rintro ⟨j, -, heq⟩
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  dsimp [regPolyVertex] at h1 h2
  have hsq := Real.cos_sq_add_sin_sq (2 * Real.pi * j / n)
  rw [h1, h2] at hsq
  norm_num at hsq

/-- For `n ≥ 1`, `centeredRegPolyVertices n` has cardinality `n + 1`. -/
theorem centeredRegPolyVertices_card {n : ℕ} (hn : 1 ≤ n) :
    (centeredRegPolyVertices n).card = n + 1 := by
  classical
  unfold centeredRegPolyVertices
  rw [Finset.card_insert_of_notMem (origin_notMem_regPolyVertices n), regPolyVertices_card hn]

/-- Angular characterization of `parallelCoverSizes Q`: `k ∈ I(Q)` iff there exists `φ : ℝ`
such that `p ↦ p.1 * cos φ + p.2 * sin φ` takes `k` distinct values on `Q`. -/
theorem mem_parallelCoverSizes_iff_exists_angle {Q : Finset (ℝ × ℝ)} {k : ℕ} :
    k ∈ parallelCoverSizes Q ↔
      ∃ φ : ℝ, (Q.image (fun p ↦ p.1 * Real.cos φ + p.2 * Real.sin φ)).card = k := by
  classical
  rw [mem_parallelCoverSizes_iff_exists_normal]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, hcard⟩
    let z : ℂ := ⟨u.1, u.2⟩
    have hz : z ≠ 0 := fun h0 ↦ hu (Prod.ext (congrArg Complex.re h0) (congrArg Complex.im h0))
    let φ : ℝ := Complex.arg z
    have hnorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have hcos : u.1 = ‖z‖ * Real.cos φ := by
      have h : u.1 = Real.cos φ * ‖z‖ := (div_eq_iff hnorm).mp (Complex.cos_arg hz).symm
      linarith
    have hsin : u.2 = ‖z‖ * Real.sin φ := by
      have h : u.2 = Real.sin φ * ‖z‖ := (div_eq_iff hnorm).mp (Complex.sin_arg z).symm
      linarith
    refine ⟨φ, ?_⟩
    have himg : Q.image (fun p ↦ u.1 * p.1 + u.2 * p.2) =
        (Q.image (fun p ↦ p.1 * Real.cos φ + p.2 * Real.sin φ)).image (fun x ↦ ‖z‖ * x) := by
      ext y
      simp only [Finset.mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨p, hp, rfl⟩
        refine ⟨p.1 * Real.cos φ + p.2 * Real.sin φ, ⟨p, hp, rfl⟩, ?_⟩
        rw [hcos, hsin]
        ring
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        refine ⟨p, hp, ?_⟩
        rw [hcos, hsin]
        ring
    rw [himg, Finset.card_image_of_injective _ (mul_right_injective₀ hnorm)] at hcard
    exact hcard
  · rintro ⟨φ, hcard⟩
    refine ⟨(Real.cos φ, Real.sin φ), ?_, ?_⟩
    · intro h0
      have h1 : Real.cos φ = 0 := congrArg Prod.fst h0
      have h2 : Real.sin φ = 0 := congrArg Prod.snd h0
      have hsq := Real.cos_sq_add_sin_sq φ
      rw [h1, h2] at hsq
      norm_num at hsq
    · simpa only [mul_comm] using hcard

private lemma regPolyVertex_proj (n j : ℕ) (φ : ℝ) :
    (regPolyVertex n j).1 * Real.cos φ + (regPolyVertex n j).2 * Real.sin φ =
      Real.cos (2 * Real.pi * j / n - φ) := by
  dsimp [regPolyVertex]
  rw [Real.cos_sub]

private lemma regPoly_cos_eq_iff {n : ℕ} (hn : 1 ≤ n) {i j : ℕ} (hi : i < n) (hj : j < n)
    (φ : ℝ) :
    Real.cos (2 * Real.pi * i / n - φ) = Real.cos (2 * Real.pi * j / n - φ) ↔
      i = j ∨ ∃ k : ℤ, 2 * φ = 2 * Real.pi * ((i : ℤ) + j - n * k) / n := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi2 : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  rw [cos_eq_cos_iff_int]
  refine ⟨?_, ?_⟩
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · right
      refine ⟨k, ?_⟩
      field_simp [hn0] at hk ⊢
      push_cast
      have h2 : 2 * (φ * (n : ℝ) - Real.pi * ((i : ℝ) + (j : ℝ) - (n : ℝ) * (k : ℝ))) = 0 := by
        linear_combination -hk
      linarith
    · left
      field_simp [hn0] at hk
      have h1 : (2 * Real.pi) * ((i : ℝ) - (j : ℝ) - (n : ℝ) * (k : ℝ)) = 0 := by
        linear_combination hk
      have h2 : (i : ℝ) - (j : ℝ) - (n : ℝ) * (k : ℝ) = 0 :=
        (mul_eq_zero.mp h1).resolve_left hpi2
      have hint : (i : ℤ) - (j : ℤ) = (n : ℤ) * k := by
        exact_mod_cast sub_eq_zero.mp h2
      have hk0 : k = 0 := by nlinarith
      subst hk0
      omega
  · rintro (rfl | ⟨k, hk⟩)
    · right
      refine ⟨0, by simp⟩
    · left
      refine ⟨k, ?_⟩
      field_simp [hn0] at hk ⊢
      push_cast at hk
      linear_combination -2 * hk

/-- The vertices of a regular `n`-gon (`3 ≤ n`) are not collinear (`main.tex:77`). -/
theorem regPolyVertices_not_collinear {n : ℕ} (hn : 3 ≤ n) :
    ¬ Collinear ℝ (regPolyVertices n : Set (ℝ × ℝ)) := by
  classical
  intro hcol
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p₀, v, hv⟩ := hcol
  have hq0 : regPolyVertex n 0 ∈ regPolyVertices n :=
    Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
  have hq1 : regPolyVertex n 1 ∈ regPolyVertices n :=
    Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
  have hq2 : regPolyVertex n 2 ∈ regPolyVertices n :=
    Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
  obtain ⟨t₀, ht₀⟩ := hv (regPolyVertex n 0) hq0
  obtain ⟨t₁, ht₁⟩ := hv (regPolyVertex n 1) hq1
  obtain ⟨t₂, ht₂⟩ := hv (regPolyVertex n 2) hq2
  have hdet : ((regPolyVertex n 1).1 - (regPolyVertex n 0).1) *
      ((regPolyVertex n 2).2 - (regPolyVertex n 0).2) -
      ((regPolyVertex n 1).2 - (regPolyVertex n 0).2) *
      ((regPolyVertex n 2).1 - (regPolyVertex n 0).1) = 0 := by
    have hx₀ := congrArg Prod.fst ht₀
    have hy₀ := congrArg Prod.snd ht₀
    have hx₁ := congrArg Prod.fst ht₁
    have hy₁ := congrArg Prod.snd ht₁
    have hx₂ := congrArg Prod.fst ht₂
    have hy₂ := congrArg Prod.snd ht₂
    simp only [vadd_eq_add, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hx₀ hy₀ hx₁ hy₁ hx₂ hy₂
    rw [hx₀, hy₀, hx₁, hy₁, hx₂, hy₂]
    ring
  let θ : ℝ := 2 * Real.pi / n
  have h0 : regPolyVertex n 0 = (1, 0) := by simp [regPolyVertex]
  have h1 : regPolyVertex n 1 = (Real.cos θ, Real.sin θ) := by simp [regPolyVertex, θ]
  have h2 : regPolyVertex n 2 = (Real.cos (2 * θ), Real.sin (2 * θ)) := by
    dsimp [regPolyVertex, θ]
    congr 2 <;> ring
  rw [h0, h1, h2, Real.cos_two_mul, Real.sin_two_mul] at hdet
  have htrig : 2 * Real.sin θ * (1 - Real.cos θ) = 0 := by
    linear_combination hdet
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hθ_pos : 0 < θ := div_pos (mul_pos two_pos Real.pi_pos) hn_pos
  have hθ_lt : θ < Real.pi := by
    dsimp [θ]
    rw [div_lt_iff₀ hn_pos]
    have hn3 : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  have hcos_lt : Real.cos θ < 1 := by
    have hsq := Real.cos_sq_add_sin_sq θ
    nlinarith [sq_pos_of_pos hsin_pos]
  nlinarith

private lemma regPoly_projection_generic_card {n : ℕ} (hn : 1 ≤ n) :
    ((regPolyVertices n).image
      (fun p ↦ p.1 * Real.cos (Real.pi / (2 * n)) + p.2 * Real.sin (Real.pi / (2 * n)))).card =
        n := by
  classical
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold regPolyVertices
  rw [Finset.image_image, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj heq
  simp only [Finset.mem_coe, Finset.mem_range] at hi hj
  dsimp [Function.comp] at heq
  rw [regPolyVertex_proj, regPolyVertex_proj, regPoly_cos_eq_iff hn hi hj] at heq
  rcases heq with rfl | ⟨k, hk⟩
  · rfl
  · exfalso
    field_simp [hn0] at hk
    have hint : 2 * ((i : ℤ) + j - n * k) = 1 := by exact_mod_cast hk.symm
    omega

private lemma regPoly_projection_grid_card {n : ℕ} (hn : 1 ≤ n) (m : ℤ) :
    2 * ((regPolyVertices n).image
      (fun p ↦ p.1 * Real.cos (Real.pi * m / n) + p.2 * Real.sin (Real.pi * m / n))).card =
      n + (Finset.filter (fun i : ℕ ↦ ((m - (i : ℤ)) % (n : ℤ)).toNat = i)
        (Finset.range n)).card := by
  classical
  let φ : ℝ := Real.pi * m / n
  let S : Finset ℕ := Finset.range n
  let σ : ℕ → ℕ := fun i ↦ ((m - (i : ℤ)) % (n : ℤ)).toNat
  change 2 * ((regPolyVertices n).image (fun p ↦ p.1 * Real.cos φ + p.2 * Real.sin φ)).card =
    n + (S.filter (fun i ↦ σ i = i)).card
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_pos : (0 : ℤ) < n := Int.natCast_pos.mpr (by omega)
  have himg_eq : (regPolyVertices n).image (fun p ↦ p.1 * Real.cos φ + p.2 * Real.sin φ) =
      S.image (fun i : ℕ ↦ Real.cos (2 * Real.pi * i / n - φ)) := by
    unfold regPolyVertices
    rw [Finset.image_image]
    refine Finset.image_congr fun i _ ↦ ?_
    exact regPolyVertex_proj n i φ
  rw [himg_eq]
  have hmaps : ∀ i ∈ S, σ i ∈ S := by
    intro i _
    simp only [S, Finset.mem_range, σ]
    have hlt := Int.emod_lt_of_pos (m - (i : ℤ)) hn_pos
    have hnonneg := Int.emod_nonneg (m - (i : ℤ)) (ne_of_gt hn_pos)
    omega
  have hinv : ∀ i ∈ S, σ (σ i) = i := by
    intro i hi
    simp only [S, Finset.mem_range] at hi
    have hnonneg := Int.emod_nonneg (m - (i : ℤ)) (ne_of_gt hn_pos)
    have hcoe : ((σ i : ℕ) : ℤ) = (m - (i : ℤ)) % (n : ℤ) := Int.toNat_of_nonneg hnonneg
    dsimp [σ]
    have hmod : (m - ((σ i : ℕ) : ℤ)) % (n : ℤ) = (i : ℤ) := by
      rw [hcoe]
      have heq1 : (m - (m - (i : ℤ)) % (n : ℤ)) ≡ (i : ℤ) [ZMOD (n : ℤ)] := by
        have hsub := Int.emod_add_mul_ediv (m - (i : ℤ)) (n : ℤ)
        rw [Int.modEq_iff_dvd]
        refine ⟨-((m - (i : ℤ)) / (n : ℤ)), ?_⟩
        linarith
      have hi0 : (0 : ℤ) ≤ (i : ℤ) := Int.natCast_nonneg i
      have hin : (i : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr hi
      rw [Int.ModEq, Int.emod_eq_of_lt hi0 hin] at heq1
      exact heq1
    rw [hmod]
    exact Int.toNat_natCast i
  have hg : ∀ i ∈ S, ∀ j ∈ S,
      Real.cos (2 * Real.pi * i / n - φ) = Real.cos (2 * Real.pi * j / n - φ) ↔
        i = j ∨ j = σ i := by
    intro i hi j hj
    simp only [S, Finset.mem_range] at hi hj
    rw [regPoly_cos_eq_iff hn hi hj]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨k, hk⟩)
      · exact Or.inl rfl
      · right
        dsimp [φ] at hk
        field_simp [hn0] at hk
        have hint : m - (i : ℤ) = (j : ℤ) + (n : ℤ) * (-k) := by
          have h1 : (m : ℤ) = (i : ℤ) + j - n * k := by exact_mod_cast hk
          linarith
        have hj0 : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg j
        have hjn : (j : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr hj
        dsimp [σ]
        rw [hint, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hj0 hjn]
        exact (Int.toNat_natCast j).symm
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · right
        have hnonneg := Int.emod_nonneg (m - (i : ℤ)) (ne_of_gt hn_pos)
        have hcoe : ((σ i : ℕ) : ℤ) = (m - (i : ℤ)) % (n : ℤ) := Int.toNat_of_nonneg hnonneg
        have hdiv := Int.emod_add_mul_ediv (m - (i : ℤ)) (n : ℤ)
        refine ⟨-((m - (i : ℤ)) / (n : ℤ)), ?_⟩
        dsimp [φ]
        field_simp [hn0]
        push_cast
        have hint : (m : ℝ) =
            ((i : ℝ) + ((σ i : ℕ) : ℝ) - (n : ℝ) * (-((m - (i : ℤ)) / (n : ℤ) : ℤ) : ℝ)) := by
          have : (m : ℤ) = (i : ℤ) + ((σ i : ℕ) : ℤ) - (n : ℤ) * (-((m - (i : ℤ)) / (n : ℤ))) := by
            linarith
          exact_mod_cast this
        linear_combination hint
  have h := two_mul_card_image_of_involution S σ
    (fun i : ℕ ↦ Real.cos (2 * Real.pi * i / n - φ)) hmaps hinv hg
  simpa [S] using h

private lemma regPoly_projection_values {n : ℕ} (hn : 1 ≤ n) (φ : ℝ) :
    ((regPolyVertices n).image (fun p ↦ p.1 * Real.cos φ + p.2 * Real.sin φ)).card = n ∨
      ∃ m : ℤ, φ = Real.pi * m / n := by
  classical
  by_cases hgrid : ∃ m : ℤ, φ = Real.pi * m / n
  · exact Or.inr hgrid
  · left
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    unfold regPolyVertices
    rw [Finset.image_image, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj heq
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    dsimp [Function.comp] at heq
    rw [regPolyVertex_proj, regPolyVertex_proj, regPoly_cos_eq_iff hn hi hj] at heq
    rcases heq with rfl | ⟨k, hk⟩
    · rfl
    · exfalso
      apply hgrid
      refine ⟨(i : ℤ) + j - n * k, ?_⟩
      field_simp [hn0] at hk ⊢
      push_cast
      linear_combination hk

/-- Item (1) (`main.tex:90`): if `n = 2 * k` (`1 ≤ k`), then `I(q₁, ..., q_n) = {k, k + 1, 2k}`. -/
theorem parallelCoverSizes_regPoly_even {k : ℕ} (hk : 1 ≤ k) :
    parallelCoverSizes (regPolyVertices (2 * k)) = {k, k + 1, 2 * k} := by
  classical
  ext c
  simp only [mem_parallelCoverSizes_iff_exists_angle, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, rfl⟩
    rcases regPoly_projection_values (by omega : 1 ≤ 2 * k) φ with hgen | ⟨m, rfl⟩
    · exact Or.inr (Or.inr hgen)
    · have hcnt := regPoly_projection_grid_card (by omega : 1 ≤ 2 * k) m
      rw [fixed_count_even k (by omega) m] at hcnt
      split_ifs at hcnt
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inl (by omega)
  · rintro (hc | hc | hc)
    · rw [hc]
      refine ⟨Real.pi * (1 : ℤ) / (2 * k : ℕ), ?_⟩
      have hcnt := regPoly_projection_grid_card (by omega : 1 ≤ 2 * k) 1
      rw [fixed_count_even k (by omega) 1,
        ite_eq_right (fun h1 ↦ by obtain ⟨r, hr⟩ := h1; omega)] at hcnt
      omega
    · rw [hc]
      refine ⟨Real.pi * (0 : ℤ) / (2 * k : ℕ), ?_⟩
      have hcnt := regPoly_projection_grid_card (by omega : 1 ≤ 2 * k) 0
      rw [fixed_count_even k (by omega) 0, ite_eq_left Even.zero] at hcnt
      omega
    · rw [hc]
      exact ⟨Real.pi / (2 * (2 * k : ℕ)), regPoly_projection_generic_card (by omega)⟩

/-- Item (2) (`main.tex:91`, corrected): if `n = 2 * k + 1` (`1 ≤ k`), then
`I(q₁, ..., q_n) = {k + 1, 2k + 1}`. -/
theorem parallelCoverSizes_regPoly_odd {k : ℕ} (hk : 1 ≤ k) :
    parallelCoverSizes (regPolyVertices (2 * k + 1)) = {k + 1, 2 * k + 1} := by
  classical
  ext c
  simp only [mem_parallelCoverSizes_iff_exists_angle, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, rfl⟩
    rcases regPoly_projection_values (by omega : 1 ≤ 2 * k + 1) φ with hgen | ⟨m, rfl⟩
    · exact Or.inr hgen
    · have hcnt := regPoly_projection_grid_card (by omega : 1 ≤ 2 * k + 1) m
      rw [fixed_count_odd k m] at hcnt
      exact Or.inl (by omega)
  · rintro (hc | hc)
    · rw [hc]
      refine ⟨Real.pi * (0 : ℤ) / (2 * k + 1 : ℕ), ?_⟩
      have hcnt := regPoly_projection_grid_card (by omega : 1 ≤ 2 * k + 1) 0
      rw [fixed_count_odd k 0] at hcnt
      omega
    · rw [hc]
      exact ⟨Real.pi / (2 * (2 * k + 1 : ℕ)), regPoly_projection_generic_card (by omega)⟩

/-- Special case `n = 7` (`main.tex:73-75, 79`): for a regular heptagon,
`I(q₁, ..., q₇) = {4, 7}`. -/
theorem parallelCoverSizes_regPoly_heptagon :
    parallelCoverSizes (regPolyVertices 7) = {4, 7} := by
  simpa using parallelCoverSizes_regPoly_odd (k := 3) (by omega)

private lemma zero_mem_regPoly_projection_even_iff (h : ℕ) (hh : 1 ≤ h) (φ : ℝ) :
    (0 : ℝ) ∈ (regPolyVertices (2 * h)).image
      (fun p ↦ p.1 * Real.cos φ + p.2 * Real.sin φ) ↔
        ∃ m : ℤ, φ = Real.pi * m / (2 * h : ℕ) ∧ (Even m ↔ Even (h : ℤ)) := by
  classical
  have hn0 : ((2 * h : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [regPolyVertices, Finset.image_image, Finset.mem_image, Finset.mem_range,
    Function.comp_apply, regPolyVertex_proj]
  have hcos0 : ∀ x : ℝ, Real.cos x = 0 ↔ ∃ z : ℤ, (z : ℝ) * Real.pi = Real.pi / 2 - x := by
    intro x
    rw [← Real.sin_pi_div_two_sub x, Real.sin_eq_zero_iff]
  simp only [hcos0]
  refine ⟨?_, ?_⟩
  · rintro ⟨j, hj, z, hz⟩
    let m : ℤ := 2 * (j : ℤ) + (h : ℤ) * (2 * z - 1)
    refine ⟨m, ?_, ?_⟩
    · dsimp [m]
      field_simp [hn0] at hz ⊢
      push_cast at hz ⊢
      have h2 : 2 * (Real.pi * (2 * (j : ℝ) + (h : ℝ) * (2 * (z : ℝ) - 1)) -
          φ * (2 * (h : ℝ))) = 0 := by
        linear_combination hz
      linarith
    · refine ⟨fun hm ↦ ?_, fun hh_even ↦ ?_⟩
      · obtain ⟨r, hr⟩ := hm
        refine ⟨(j : ℤ) + (h : ℤ) * z - r, ?_⟩
        dsimp [m] at hr
        linear_combination -hr
      · obtain ⟨r, hr⟩ := hh_even
        refine ⟨(j : ℤ) + r * (2 * z - 1), ?_⟩
        dsimp [m]
        rw [hr]
        ring
  · rintro ⟨m, rfl, hpar⟩
    have heven_mh : Even (m + (h : ℤ)) := by
      by_cases hm : Even m
      · rcases hm with ⟨r₁, hr₁⟩
        obtain ⟨r₂, hr₂⟩ := hpar.mp ⟨r₁, hr₁⟩
        exact ⟨r₁ + r₂, by linarith⟩
      · have hodd_m : Odd m := Int.not_even_iff_odd.mp hm
        have hodd_h : Odd (h : ℤ) := Int.not_even_iff_odd.mp (mt hpar.mpr hm)
        obtain ⟨r₁, hr₁⟩ := hodd_m
        obtain ⟨r₂, hr₂⟩ := hodd_h
        exact ⟨r₁ + r₂ + 1, by linarith⟩
    obtain ⟨t, ht⟩ := heven_mh
    have hn_pos : (0 : ℤ) < (2 * h : ℕ) := Int.natCast_pos.mpr (by omega)
    let j : ℕ := (t % ((2 * h : ℕ) : ℤ)).toNat
    have hj_lt : j < 2 * h := by
      have hlt := Int.emod_lt_of_pos t hn_pos
      have hnn := Int.emod_nonneg t (ne_of_gt hn_pos)
      omega
    have hj_coe : (j : ℤ) = t % ((2 * h : ℕ) : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg t (ne_of_gt hn_pos))
    refine ⟨j, hj_lt, 2 * (t / ((2 * h : ℕ) : ℤ)), ?_⟩
    have hdiv := Int.emod_add_mul_ediv t ((2 * h : ℕ) : ℤ)
    rw [← hj_coe] at hdiv
    field_simp [hn0]
    have hint : 2 * ((t / ((2 * h : ℕ) : ℤ) : ℤ) : ℝ) * (((2 * h : ℕ) : ℤ) : ℝ) =
        (h : ℝ) - (2 * (j : ℝ) - (m : ℝ)) := by
      have : 2 * (t / ((2 * h : ℕ) : ℤ)) * ((2 * h : ℕ) : ℤ) =
          (h : ℤ) - (2 * (j : ℤ) - m) := by
        linear_combination 2 * hdiv - ht
      exact_mod_cast this
    push_cast at hint ⊢
    linear_combination 2 * hint

private lemma centeredRegPoly_projection_card_even (h : ℕ) (φ : ℝ) :
    ((centeredRegPolyVertices (2 * h)).image
      (fun p ↦ p.1 * Real.cos φ + p.2 * Real.sin φ)).card =
        ((regPolyVertices (2 * h)).image
          (fun p ↦ p.1 * Real.cos φ + p.2 * Real.sin φ)).card +
          if (0 : ℝ) ∈ (regPolyVertices (2 * h)).image
            (fun p ↦ p.1 * Real.cos φ + p.2 * Real.sin φ) then 0 else 1 := by
  classical
  unfold centeredRegPolyVertices
  rw [Finset.image_insert]
  simp only [zero_mul, add_zero]
  split_ifs with hmem
  · rw [Finset.insert_eq_of_mem hmem, add_zero]
  · rw [Finset.card_insert_of_notMem hmem]

/-- Item (3) (`main.tex:92`): if `n = 4 * k + 2` (`1 ≤ k`) and `q = (0, 0)` is the center of the
circle on which `q₁, ..., q_n` lie, then `I(q, q₁, ..., q_n) = {2k + 1, 2k + 3, 4k + 3}`. -/
theorem parallelCoverSizes_centeredRegPoly_fourMulAddTwo {k : ℕ} (hk : 1 ≤ k) :
    parallelCoverSizes (centeredRegPolyVertices (4 * k + 2)) =
      {2 * k + 1, 2 * k + 3, 4 * k + 3} := by
  classical
  have heq_mul : 4 * k + 2 = 2 * (2 * k + 1) := by omega
  ext c
  simp only [mem_parallelCoverSizes_iff_exists_angle, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, rfl⟩
    rw [heq_mul, centeredRegPoly_projection_card_even (2 * k + 1) φ]
    rcases regPoly_projection_values (by omega : 1 ≤ 2 * (2 * k + 1)) φ with hgen | ⟨m, rfl⟩
    · have hzero : (0 : ℝ) ∉ (regPolyVertices (2 * (2 * k + 1))).image
          (fun p ↦ p.1 * Real.cos φ + p.2 * Real.sin φ) := by
        rw [zero_mem_regPoly_projection_even_iff (2 * k + 1) (by omega) φ]
        rintro ⟨m, hφ, _⟩
        have hcnt := regPoly_projection_grid_card (by omega : 1 ≤ 2 * (2 * k + 1)) m
        rw [← hφ, hgen, fixed_count_even (2 * k + 1) (by omega) m] at hcnt
        split_ifs at hcnt <;> omega
      rw [hgen, ite_eq_right fun h ↦ (hzero h).elim]
      exact Or.inr (Or.inr (by omega))
    · have hcnt := regPoly_projection_grid_card (by omega : 1 ≤ 2 * (2 * k + 1)) m
      rw [fixed_count_even (2 * k + 1) (by omega) m] at hcnt
      have hzero : (0 : ℝ) ∈ (regPolyVertices (2 * (2 * k + 1))).image
          (fun p ↦ p.1 * Real.cos (Real.pi * m / (2 * (2 * k + 1) : ℕ)) +
            p.2 * Real.sin (Real.pi * m / (2 * (2 * k + 1) : ℕ))) ↔ ¬ Even m := by
        rw [zero_mem_regPoly_projection_even_iff (2 * k + 1) (by omega)]
        refine ⟨?_, fun hodd ↦ ⟨m, rfl, ⟨fun hm ↦ (hodd hm).elim, fun hh ↦ by
          obtain ⟨r, hr⟩ := hh; omega⟩⟩⟩
        rintro ⟨m', hm', hpar⟩ hm
        have hn0 : ((2 * (2 * k + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn0] at hm'
        have heq_m : m = m' := by exact_mod_cast hm'
        subst heq_m
        have heven_h : Even ((2 * k + 1 : ℕ) : ℤ) := hpar.mp hm
        obtain ⟨r, hr⟩ := heven_h
        omega
      split_ifs at hcnt with hm
      · rw [ite_eq_right fun hz ↦ hzero.mp hz hm]
        exact Or.inr (Or.inl (by omega))
      · rw [ite_eq_left (hzero.mpr hm)]
        exact Or.inl (by omega)
  · rintro (hc | hc | hc)
    · rw [hc]
      refine ⟨Real.pi * (1 : ℤ) / (2 * (2 * k + 1) : ℕ), ?_⟩
      rw [heq_mul, centeredRegPoly_projection_card_even (2 * k + 1)]
      have hcnt := regPoly_projection_grid_card (by omega : 1 ≤ 2 * (2 * k + 1)) 1
      rw [fixed_count_even (2 * k + 1) (by omega) 1,
        ite_eq_right (fun h1 ↦ by obtain ⟨r, hr⟩ := h1; omega)] at hcnt
      have hzero : (0 : ℝ) ∈ (regPolyVertices (2 * (2 * k + 1))).image
          (fun p ↦ p.1 * Real.cos (Real.pi * (1 : ℤ) / (2 * (2 * k + 1) : ℕ)) +
            p.2 * Real.sin (Real.pi * (1 : ℤ) / (2 * (2 * k + 1) : ℕ))) := by
        rw [zero_mem_regPoly_projection_even_iff (2 * k + 1) (by omega)]
        exact ⟨1, rfl, ⟨fun h1 ↦ by obtain ⟨r, hr⟩ := h1; omega,
          fun hh ↦ by obtain ⟨r, hr⟩ := hh; omega⟩⟩
      rw [ite_eq_left hzero]
      omega
    · rw [hc]
      refine ⟨Real.pi * (0 : ℤ) / (2 * (2 * k + 1) : ℕ), ?_⟩
      rw [heq_mul, centeredRegPoly_projection_card_even (2 * k + 1)]
      have hcnt := regPoly_projection_grid_card (by omega : 1 ≤ 2 * (2 * k + 1)) 0
      rw [fixed_count_even (2 * k + 1) (by omega) 0, ite_eq_left Even.zero] at hcnt
      have hzero : (0 : ℝ) ∉ (regPolyVertices (2 * (2 * k + 1))).image
          (fun p ↦ p.1 * Real.cos (Real.pi * (0 : ℤ) / (2 * (2 * k + 1) : ℕ)) +
            p.2 * Real.sin (Real.pi * (0 : ℤ) / (2 * (2 * k + 1) : ℕ))) := by
        rw [zero_mem_regPoly_projection_even_iff (2 * k + 1) (by omega)]
        rintro ⟨m', hm', hpar⟩
        have hn0 : ((2 * (2 * k + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn0] at hm'
        have hm'0 : m' = 0 := by exact_mod_cast hm'.symm
        subst hm'0
        obtain ⟨r, hr⟩ := hpar.mp Even.zero
        omega
      rw [ite_eq_right fun h ↦ (hzero h).elim]
      omega
    · rw [hc]
      refine ⟨Real.pi / (2 * (2 * (2 * k + 1) : ℕ)), ?_⟩
      rw [heq_mul, centeredRegPoly_projection_card_even (2 * k + 1),
        regPoly_projection_generic_card (by omega)]
      have hzero : (0 : ℝ) ∉ (regPolyVertices (2 * (2 * k + 1))).image
          (fun p ↦ p.1 * Real.cos (Real.pi / (2 * (2 * (2 * k + 1) : ℕ))) +
            p.2 * Real.sin (Real.pi / (2 * (2 * (2 * k + 1) : ℕ)))) := by
        rw [zero_mem_regPoly_projection_even_iff (2 * k + 1) (by omega)]
        rintro ⟨m', hm', _⟩
        have hn0 : ((2 * (2 * k + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn0] at hm'
        have hint : 2 * m' = 1 := by exact_mod_cast hm'.symm
        omega
      rw [ite_eq_right fun h ↦ (hzero h).elim]
      omega

/-- Item (4) (`main.tex:93`): if `n = 4 * k` (`1 ≤ k`) and `q = (0, 0)` is the center of the
circle on which `q₁, ..., q_n` lie, then `I(q, q₁, ..., q_n) = {2k + 1, 4k + 1}`. -/
theorem parallelCoverSizes_centeredRegPoly_fourMul {k : ℕ} (hk : 1 ≤ k) :
    parallelCoverSizes (centeredRegPolyVertices (4 * k)) = {2 * k + 1, 4 * k + 1} := by
  classical
  have heq_mul : 4 * k = 2 * (2 * k) := by omega
  ext c
  simp only [mem_parallelCoverSizes_iff_exists_angle, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, rfl⟩
    rw [heq_mul, centeredRegPoly_projection_card_even (2 * k) φ]
    rcases regPoly_projection_values (by omega : 1 ≤ 2 * (2 * k)) φ with hgen | ⟨m, rfl⟩
    · have hzero : (0 : ℝ) ∉ (regPolyVertices (2 * (2 * k))).image
          (fun p ↦ p.1 * Real.cos φ + p.2 * Real.sin φ) := by
        rw [zero_mem_regPoly_projection_even_iff (2 * k) (by omega) φ]
        rintro ⟨m, hφ, _⟩
        have hcnt := regPoly_projection_grid_card (by omega : 1 ≤ 2 * (2 * k)) m
        rw [← hφ, hgen, fixed_count_even (2 * k) (by omega) m] at hcnt
        split_ifs at hcnt <;> omega
      rw [hgen, ite_eq_right fun h ↦ (hzero h).elim]
      exact Or.inr (by omega)
    · have hcnt := regPoly_projection_grid_card (by omega : 1 ≤ 2 * (2 * k)) m
      rw [fixed_count_even (2 * k) (by omega) m] at hcnt
      have hzero : (0 : ℝ) ∈ (regPolyVertices (2 * (2 * k))).image
          (fun p ↦ p.1 * Real.cos (Real.pi * m / (2 * (2 * k) : ℕ)) +
            p.2 * Real.sin (Real.pi * m / (2 * (2 * k) : ℕ))) ↔ Even m := by
        rw [zero_mem_regPoly_projection_even_iff (2 * k) (by omega)]
        refine ⟨?_, fun hm ↦ ⟨m, rfl, ⟨fun _ ↦ ⟨(k : ℤ), by push_cast; ring⟩, fun _ ↦ hm⟩⟩⟩
        rintro ⟨m', hm', hpar⟩
        have hn0 : ((2 * (2 * k) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn0] at hm'
        have heq_m : m = m' := by exact_mod_cast hm'
        subst heq_m
        exact hpar.mpr ⟨(k : ℤ), by push_cast; ring⟩
      split_ifs at hcnt with hm
      · rw [ite_eq_left (hzero.mpr hm)]
        exact Or.inl (by omega)
      · rw [ite_eq_right fun hz ↦ hm (hzero.mp hz)]
        exact Or.inl (by omega)
  · rintro (hc | hc)
    · rw [hc]
      refine ⟨Real.pi * (0 : ℤ) / (2 * (2 * k) : ℕ), ?_⟩
      rw [heq_mul, centeredRegPoly_projection_card_even (2 * k)]
      have hcnt := regPoly_projection_grid_card (by omega : 1 ≤ 2 * (2 * k)) 0
      rw [fixed_count_even (2 * k) (by omega) 0, ite_eq_left Even.zero] at hcnt
      have hzero : (0 : ℝ) ∈ (regPolyVertices (2 * (2 * k))).image
          (fun p ↦ p.1 * Real.cos (Real.pi * (0 : ℤ) / (2 * (2 * k) : ℕ)) +
            p.2 * Real.sin (Real.pi * (0 : ℤ) / (2 * (2 * k) : ℕ))) := by
        rw [zero_mem_regPoly_projection_even_iff (2 * k) (by omega)]
        exact ⟨0, rfl, ⟨fun _ ↦ ⟨(k : ℤ), by push_cast; ring⟩, fun _ ↦ Even.zero⟩⟩
      rw [ite_eq_left hzero]
      omega
    · rw [hc]
      refine ⟨Real.pi / (2 * (2 * (2 * k) : ℕ)), ?_⟩
      rw [heq_mul, centeredRegPoly_projection_card_even (2 * k),
        regPoly_projection_generic_card (by omega)]
      have hzero : (0 : ℝ) ∉ (regPolyVertices (2 * (2 * k))).image
          (fun p ↦ p.1 * Real.cos (Real.pi / (2 * (2 * (2 * k) : ℕ))) +
            p.2 * Real.sin (Real.pi / (2 * (2 * (2 * k) : ℕ)))) := by
        rw [zero_mem_regPoly_projection_even_iff (2 * k) (by omega)]
        rintro ⟨m', hm', _⟩
        have hn0 : ((2 * (2 * k) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn0] at hm'
        have hint : 2 * m' = 1 := by exact_mod_cast hm'.symm
        omega
      rw [ite_eq_right fun h ↦ (hzero h).elim]

end Papers.arxiv_2207_06230

end
