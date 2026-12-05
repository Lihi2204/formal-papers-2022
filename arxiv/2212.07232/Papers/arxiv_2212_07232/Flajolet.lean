module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Deb, Alan D. Sokal, "Classical
   continued fractions for some multivariate polynomials generalizing the Genocchi and median
   Genocchi numbers", arXiv:2212.07232, https://arxiv.org/abs/2212.07232, DOI:
   https://doi.org/10.1016/j.aam.2024.102756. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatticePath.Motzkin
public import Papers.arxiv_2212_07232.ContinuedFractions

/-!
# Flajolet's Master Theorems and Labeled Motzkin, Dyck, and Schröder Paths

This module formalizes Section 5 (Subsections 5.1--5.2) of Deb and Sokal (`arXiv:2212.07232v1`) on
canonical `Combinatorics.MotzkinPath`, `Combinatorics.DyckPath`, and `PowerSeries` carriers:

* **Theorem 5.1** (`flajolet_motzkin_jFraction`, `flajolet_motzkinWeightSum_jFraction`,
  `flajolet_dyck_sFraction`, `flajolet_schroder_tFraction`, ,
  , , ):
  Flajolet's J-, S-, and T-type continued-fraction representations for weighted Motzkin, Dyck, and
  Schröder paths.
* `SchroderPath`, `schroderToMotzkin`, `motzkinToSchroder`, `schroderMotzkinEquiv`: Schröder paths
  and their canonical bijection with Motzkin paths replacing long level steps `(2, 0)` by level
  steps `(1, 0)` (L6746--6747).
* **Theorem 5.2** (`flajolet_labeled_motzkin_jFraction`,
  ), **Corollary 5.3**
  (`flajolet_labeled_dyck_sFraction`, ), and **Theorem
  5.4** (`flajolet_labeled_schroder_tFraction`, ):
  master continued fractions for `(𝒜, ℬ, 𝒞)`-labeled Motzkin, Dyck, and Schröder paths.
-/

universe u

namespace Papers.arxiv_2212_07232

open Combinatorics PowerSeries

public section

/-! ### Section 5.1: Three-weight Motzkin paths and Flajolet's J- and S-fractions -/

/-- Step weight on `MotzkinStep` starting at height `h` with independent rise weight `a h`, fall
weight `b h`, and level weight `c h` (§5.1, L6676--6681). -/
def motzkinStepWeight3 {R : Type*} (a b c : ℕ → R) (h : ℕ) : MotzkinStep → R
  | .up => a h
  | .level => c h
  | .down => b h

/-- Total weight `W(ω)` of `ω : MotzkinPath p j l` with rise weights `a`, fall weights `b`, and
level weights `c` (§5.1, L6676--6681). -/
def motzkinWeight3 {R : Type*} [Mul R] [One R] (a b c : ℕ → R) :
    ∀ {p j l : ℕ}, MotzkinPath p j l → R
  | _, _, _, .nil _ => 1
  | _, j, _, .cons s _ tail => motzkinStepWeight3 a b c j s * motzkinWeight3 a b c tail

@[simp]
theorem motzkinWeight3_nil {R : Type*} [Mul R] [One R] (a b c : ℕ → R) (j : ℕ) :
    motzkinWeight3 a b c (.nil j) = 1 := by rfl

@[simp]
theorem motzkinWeight3_cons {R : Type*} [Mul R] [One R] (a b c : ℕ → R) {p j k l : ℕ}
    (s : MotzkinStep) (hs : s.nextHeight? j = some k) (tail : MotzkinPath p k l) :
    motzkinWeight3 a b c (.cons s hs tail) =
      motzkinStepWeight3 a b c j s * motzkinWeight3 a b c tail := by rfl

theorem motzkinWeight3_eq_prod {R : Type*} [CommMonoid R] (a b c : ℕ → R) {p j l : ℕ}
    (ω : MotzkinPath p j l) :
    motzkinWeight3 a b c ω =
      ∏ t : Fin p, motzkinStepWeight3 a b c (ω.height t.castSucc) (ω.step t) := by
  induction ω with
  | nil j => simp
  | cons s hs tail ih =>
    rw [motzkinWeight3_cons, Fin.prod_univ_succ, ih]
    rfl

theorem motzkinWeight3_one_left {R : Type*} [CommMonoid R] (b c : ℕ → R) {p j l : ℕ}
    (ω : MotzkinPath p j l) :
    motzkinWeight3 (fun _ ↦ 1) b c ω = ω.weight c b := by
  rw [motzkinWeight3_eq_prod, MotzkinPath.weight_eq_prod]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  cases ω.step t <;> rfl

/-- Sum of `motzkinWeight3 a b c` over `MotzkinPath p j l`. -/
def motzkinWeightSum3 {R : Type*} [CommSemiring R] (a b c : ℕ → R) (p j l : ℕ) : R :=
  ∑ ω : MotzkinPath p j l, motzkinWeight3 a b c ω

theorem motzkinWeightSum3_def {R : Type*} [CommSemiring R] (a b c : ℕ → R) (p j l : ℕ) :
    motzkinWeightSum3 a b c p j l = ∑ ω : MotzkinPath p j l, motzkinWeight3 a b c ω := by rfl

theorem motzkinWeightSum3_zero {R : Type*} [CommSemiring R] (a b c : ℕ → R) (j l : ℕ) :
    motzkinWeightSum3 a b c 0 j l = if j = l then 1 else 0 := by
  rw [motzkinWeightSum3_def]
  by_cases h : j = l
  · subst h
    have hu : (Finset.univ : Finset (MotzkinPath 0 j j)) = {.nil j} := by
      ext ω; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; cases ω; rfl
    simp [hu]
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun ω _ ↦ ?_
    cases ω; exact absurd rfl h

theorem motzkinWeightSum3_succ_left {R : Type*} [CommSemiring R] (a b c : ℕ → R) (p j l : ℕ) :
    motzkinWeightSum3 a b c (p + 1) j l =
      a j * motzkinWeightSum3 a b c p (j + 1) l +
      c j * motzkinWeightSum3 a b c p j l +
      (match j with | 0 => 0 | j' + 1 => b (j' + 1) * motzkinWeightSum3 a b c p j' l) := by
  rw [motzkinWeightSum3_def]
  cases j with
  | zero =>
    rw [← Equiv.sum_comp (MotzkinPath.equivSuccLeft p 0 l).symm,
      Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Fintype.sum_empty, add_zero, motzkinWeightSum3_def, Finset.mul_sum]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ rfl)
      (Finset.sum_congr rfl fun _ _ ↦ rfl)
  | succ j' =>
    rw [← Equiv.sum_comp (MotzkinPath.equivSuccLeft p (j' + 1) l).symm,
      Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [motzkinWeightSum3_def, Finset.mul_sum, add_assoc]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ rfl)
      (congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ rfl)
        (Finset.sum_congr rfl fun _ _ ↦ rfl))

private noncomputable def motzkinGen3 {R : Type*} [CommRing R] (a b c : ℕ → R) (j : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun p ↦ motzkinWeightSum3 a b c p j 0

private theorem motzkinGen3_zero_eq {R : Type*} [CommRing R] (a b c : ℕ → R) :
    motzkinGen3 a b c 0 =
      1 + X * (C (a 0) * motzkinGen3 a b c 1 + C (c 0) * motzkinGen3 a b c 0) := by
  ext p
  cases p with
  | zero => simp [motzkinGen3, motzkinWeightSum3_zero]
  | succ p =>
    simp [motzkinGen3, coeff_succ_X_mul, motzkinWeightSum3_succ_left]

private theorem motzkinGen3_succ_eq {R : Type*} [CommRing R] (a b c : ℕ → R) (j : ℕ) :
    motzkinGen3 a b c (j + 1) =
      X * (C (a (j + 1)) * motzkinGen3 a b c (j + 2) +
        C (c (j + 1)) * motzkinGen3 a b c (j + 1) +
        C (b (j + 1)) * motzkinGen3 a b c j) := by
  ext p
  cases p with
  | zero => simp [motzkinGen3, motzkinWeightSum3_zero]
  | succ p =>
    simp [motzkinGen3, coeff_succ_X_mul, motzkinWeightSum3_succ_left]

private theorem motzkinGen3_factor {R : Type*} [CommRing R] (a b c : ℕ → R) (j : ℕ) :
    motzkinGen3 a b c (j + 1) =
      C (b 1) * X *
        motzkinGen3 (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) (fun k ↦ c (k + 1)) j *
        motzkinGen3 a b c 0 := by
  let a' : ℕ → R := fun k ↦ a (k + 1)
  let b' : ℕ → R := fun k ↦ b (k + 1)
  let c' : ℕ → R := fun k ↦ c (k + 1)
  let D : ℕ → R⟦X⟧ := fun k ↦
    motzkinGen3 a b c (k + 1) - C (b 1) * X * motzkinGen3 a' b' c' k * motzkinGen3 a b c 0
  have hD0 : D 0 = X * (C (a 1) * D 1 + C (c 1) * D 0) := by
    have hM1 := motzkinGen3_succ_eq a b c 0
    have hM'0 := motzkinGen3_zero_eq a' b' c'
    have ha0 : a' 0 = a 1 := rfl
    have hc0 : c' 0 = c 1 := rfl
    rw [ha0, hc0] at hM'0
    dsimp only [D]
    linear_combination hM1 - C (b 1) * X * motzkinGen3 a b c 0 * hM'0
  have hDsucc : ∀ k, D (k + 1) =
      X * (C (a (k + 2)) * D (k + 2) + C (c (k + 2)) * D (k + 1) + C (b (k + 2)) * D k) := by
    intro k
    have hMk := motzkinGen3_succ_eq a b c (k + 1)
    have hM'k := motzkinGen3_succ_eq a' b' c' k
    have ha : a' (k + 1) = a (k + 2) := rfl
    have hb : b' (k + 1) = b (k + 2) := rfl
    have hc : c' (k + 1) = c (k + 2) := rfl
    rw [ha, hb, hc] at hM'k
    dsimp only [D]
    linear_combination hMk - C (b 1) * X * motzkinGen3 a b c 0 * hM'k
  have hcoeff : ∀ (n k : ℕ), coeff n (D k) = 0 := by
    intro n
    induction n with
    | zero =>
      intro k
      cases k with
      | zero => rw [hD0]; simp
      | succ k => rw [hDsucc k]; simp
    | succ n ih =>
      intro k
      cases k with
      | zero =>
        rw [hD0, coeff_succ_X_mul]
        simp [ih 1, ih 0]
      | succ k =>
        rw [hDsucc k, coeff_succ_X_mul]
        simp [ih (k + 2), ih (k + 1), ih k]
  exact sub_eq_zero.mp (PowerSeries.ext fun n ↦ hcoeff n j)

/-- **Theorem 5.1 (Flajolet's master J-fraction for Motzkin paths)**
(, , L6686--6709): the generating series of
Motzkin paths with rise weights `a`, fall weights `b`, and level weights `c` equals the J-fraction
with `β_k = a_{k-1} b_k` (`k ≥ 1`) and `γ_k = c_k` (`k ≥ 0`). -/
theorem flajolet_motzkin_jFraction {R : Type*} [CommRing R] (a b c : ℕ → R) :
    (PowerSeries.mk fun n ↦ ∑ ω : MotzkinPath n 0 0, motzkinWeight3 a b c ω) =
      jFraction (fun k ↦ a (k - 1) * b k) c := by
  let F : ℕ → R⟦X⟧ := fun k ↦
    motzkinGen3 (fun h ↦ a (h + k)) (fun h ↦ b (h + k)) (fun h ↦ c (h + k)) 0
  have hF : ∀ k,
      (1 - C (c k) * X - C (a k * b (k + 1)) * X ^ 2 * F (k + 1)) * F k = 1 := by
    intro k
    have h0 := motzkinGen3_zero_eq (fun h ↦ a (h + k)) (fun h ↦ b (h + k)) (fun h ↦ c (h + k))
    have h1 := motzkinGen3_factor (fun h ↦ a (h + k)) (fun h ↦ b (h + k)) (fun h ↦ c (h + k)) 0
    have hshift : (fun j ↦ a (j + 1 + k)) = (fun h ↦ a (h + (k + 1))) :=
      funext fun j ↦ congrArg a (by omega)
    have hshiftb : (fun j ↦ b (j + 1 + k)) = (fun h ↦ b (h + (k + 1))) :=
      funext fun j ↦ congrArg b (by omega)
    have hshiftc : (fun j ↦ c (j + 1 + k)) = (fun h ↦ c (h + (k + 1))) :=
      funext fun j ↦ congrArg c (by omega)
    rw [hshift, hshiftb, hshiftc, Nat.zero_add, Nat.add_comm 1 k] at h1
    simp only [Nat.zero_add] at h0
    rw [h1] at h0
    change (1 - C (c k) * X - C (a k * b (k + 1)) * X ^ 2 *
      motzkinGen3 (fun h ↦ a (h + (k + 1))) (fun h ↦ b (h + (k + 1))) (fun h ↦ c (h + (k + 1))) 0) *
      motzkinGen3 (fun h ↦ a (h + k)) (fun h ↦ b (h + k)) (fun h ↦ c (h + k)) 0 = 1
    rw [map_mul]
    linear_combination h0
  have heq := eq_jFraction_of_shift (β := fun k ↦ a (k - 1) * b k) (γ := c) (F := F) (fun k ↦ by
    simpa only [Nat.add_sub_cancel] using hF k)
  simpa [F, motzkinGen3, motzkinWeightSum3_def] using heq

/-- Specialization of Flajolet's Motzkin J-fraction to `Combinatorics.motzkinWeightSum` (`a = 1`,
, L6698--6709). -/
theorem flajolet_motzkinWeightSum_jFraction {R : Type*} [CommRing R] (β γ : ℕ → R) :
    (PowerSeries.mk fun n ↦ motzkinWeightSum γ β n 0 0) = jFraction β γ := by
  have h := flajolet_motzkin_jFraction (fun _ ↦ (1 : R)) β γ
  simp only [one_mul] at h
  rw [← h]
  ext n
  simp only [coeff_mk, motzkinWeightSum_def]
  exact Finset.sum_congr rfl fun ω _ ↦ (motzkinWeight3_one_left β γ ω).symm

/-! ### Section 5.1: Schröder paths and Flajolet's T- and S-fractions -/

/-- **Schröder path** (`\scrs_L`, §5.1, L6723--6744) of horizontal length `L` in `ℕ × ℕ` starting
at height `j` and ending at height `l`, with steps `(1, 1)` (`up`), `(1, -1)` (`down`), and
`(2, 0)` (`longLevel`). -/
inductive SchroderPath : ℕ → ℕ → ℕ → Type
  | nil (j : ℕ) : SchroderPath 0 j j
  | up {L j l : ℕ} (tail : SchroderPath L (j + 1) l) : SchroderPath (L + 1) j l
  | down {L j l : ℕ} (tail : SchroderPath L j l) : SchroderPath (L + 1) (j + 1) l
  | longLevel {L j l : ℕ} (tail : SchroderPath L j l) : SchroderPath (L + 2) j l
  deriving DecidableEq

/-- Exhaustive list of Schröder paths in `SchroderPath L j l` (used for `Fintype`). -/
def schroderList : ∀ (L j l : ℕ), List (SchroderPath L j l)
  | 0, j, l => if h : j = l then [h ▸ .nil j] else []
  | 1, 0, l => (schroderList 0 1 l).map .up
  | 1, j + 1, l => (schroderList 0 (j + 2) l).map .up ++ (schroderList 0 j l).map .down
  | L + 2, 0, l =>
      (schroderList (L + 1) 1 l).map .up ++ (schroderList L 0 l).map .longLevel
  | L + 2, j + 1, l =>
      (schroderList (L + 1) (j + 2) l).map .up ++
      (schroderList (L + 1) j l).map .down ++
      (schroderList L (j + 1) l).map .longLevel

theorem mem_schroderList {L j l : ℕ} (ω : SchroderPath L j l) :
    ω ∈ schroderList L j l := by
  induction ω with
  | nil j => simp [schroderList]
  | @up L j l tail ih =>
    have hm : tail.up ∈ (schroderList L (j + 1) l).map SchroderPath.up :=
      List.mem_map.mpr ⟨tail, ih, rfl⟩
    rcases L with _ | L <;> rcases j with _ | j
    · exact hm
    · exact List.mem_append_left _ hm
    · exact List.mem_append_left _ hm
    · exact List.mem_append_left _ (List.mem_append_left _ hm)
  | @down L j l tail ih =>
    have hm : tail.down ∈ (schroderList L j l).map SchroderPath.down :=
      List.mem_map.mpr ⟨tail, ih, rfl⟩
    rcases L with _ | L
    · exact List.mem_append_right _ hm
    · exact List.mem_append_left _ (List.mem_append_right _ hm)
  | @longLevel L j l tail ih =>
    have hm : tail.longLevel ∈ (schroderList L j l).map SchroderPath.longLevel :=
      List.mem_map.mpr ⟨tail, ih, rfl⟩
    rcases j with _ | j <;> exact List.mem_append_right _ hm

instance instFintypeSchroderPath {L j l : ℕ} : Fintype (SchroderPath L j l) where
  elems := (schroderList L j l).toFinset
  complete ω := List.mem_toFinset.mpr (mem_schroderList ω)

/-- Parity invariant of Schröder paths: `Even (L + j + l)` for every `ω : SchroderPath L j l`. -/
theorem SchroderPath.even_add {L j l : ℕ} (ω : SchroderPath L j l) : Even (L + j + l) := by
  induction ω with
  | nil j => exact ⟨j, by omega⟩
  | up _ ih => obtain ⟨k, hk⟩ := ih; exact ⟨k, by omega⟩
  | down _ ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, by omega⟩
  | longLevel _ ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, by omega⟩

/-- Number of elementary steps in a Schröder path (mapping each `longLevel` to one Motzkin step). -/
def SchroderPath.numSteps {L j l : ℕ} : SchroderPath L j l → ℕ
  | .nil _ => 0
  | .up tail => tail.numSteps + 1
  | .down tail => tail.numSteps + 1
  | .longLevel tail => tail.numSteps + 1

/-- Horizontal Schröder length of a Motzkin path (mapping each `.level` step to horizontal length
`2`). -/
def motzkinHorizLen {p j l : ℕ} : MotzkinPath p j l → ℕ
  | .nil _ => 0
  | .cons .up _ tail => motzkinHorizLen tail + 1
  | .cons .level _ tail => motzkinHorizLen tail + 2
  | .cons .down _ tail => motzkinHorizLen tail + 1

/-- Bijection from Schröder paths to Motzkin paths replacing each long level step `(2, 0)` with a
level step `(1, 0)` (§5.1, L6746--6747). -/
def schroderToMotzkin {L j l : ℕ} : ∀ (ω : SchroderPath L j l), MotzkinPath ω.numSteps j l
  | .nil j => .nil j
  | .up tail => .cons .up rfl (schroderToMotzkin tail)
  | .down tail => .cons .down rfl (schroderToMotzkin tail)
  | .longLevel tail => .cons .level rfl (schroderToMotzkin tail)

/-- Inverse map from Motzkin paths to Schröder paths replacing each level step `(1, 0)` with a long
level step `(2, 0)` (§5.1, L6746--6747). -/
def motzkinToSchroder {p j l : ℕ} : ∀ (μ : MotzkinPath p j l), SchroderPath (motzkinHorizLen μ) j l
  | .nil j => .nil j
  | @MotzkinPath.cons _ j k _ s hs tail =>
      match s, j, k, hs, tail with
      | .up, _, _, rfl, tail => .up (motzkinToSchroder tail)
      | .level, _, _, rfl, tail => .longLevel (motzkinToSchroder tail)
      | .down, _ + 1, _, rfl, tail => .down (motzkinToSchroder tail)

private theorem motzkinToSchroder_schroderToMotzkin {L j l : ℕ} (ω : SchroderPath L j l) :
    (⟨motzkinHorizLen (schroderToMotzkin ω), motzkinToSchroder (schroderToMotzkin ω)⟩ :
      Σ L' : ℕ, SchroderPath L' j l) = ⟨L, ω⟩ := by
  induction ω with
  | nil _ => rfl
  | @up L j l tail ih =>
    exact congrArg (fun s : Σ L', SchroderPath L' (j + 1) l ↦
      (⟨s.1 + 1, s.2.up⟩ : Σ L', SchroderPath L' j l)) ih
  | @down L j l tail ih =>
    exact congrArg (fun s : Σ L', SchroderPath L' j l ↦
      (⟨s.1 + 1, s.2.down⟩ : Σ L', SchroderPath L' (j + 1) l)) ih
  | @longLevel L j l tail ih =>
    exact congrArg (fun s : Σ L', SchroderPath L' j l ↦
      (⟨s.1 + 2, s.2.longLevel⟩ : Σ L', SchroderPath L' j l)) ih

private theorem schroderToMotzkin_motzkinToSchroder {p j l : ℕ} (μ : MotzkinPath p j l) :
    (⟨(motzkinToSchroder μ).numSteps, schroderToMotzkin (motzkinToSchroder μ)⟩ :
      Σ p' : ℕ, MotzkinPath p' j l) = ⟨p, μ⟩ := by
  induction μ with
  | nil _ => rfl
  | @cons p j k l s hs tail ih =>
    cases s with
    | up =>
      cases hs
      exact congrArg (fun s : Σ p', MotzkinPath p' (j + 1) l ↦
        (⟨s.1 + 1, .cons .up rfl s.2⟩ : Σ p', MotzkinPath p' j l)) ih
    | level =>
      cases hs
      exact congrArg (fun s : Σ p', MotzkinPath p' j l ↦
        (⟨s.1 + 1, .cons .level rfl s.2⟩ : Σ p', MotzkinPath p' j l)) ih
    | down =>
      rcases j with _ | j'
      · simp at hs
      · cases hs
        exact congrArg (fun s : Σ p', MotzkinPath p' k l ↦
          (⟨s.1 + 1, .cons .down rfl s.2⟩ : Σ p', MotzkinPath p' (k + 1) l)) ih

/-- Canonical equivalence between all Schröder paths from `j` to `l` and all Motzkin paths from `j`
to `l` (§5.1, L6746--6747). -/
def schroderMotzkinEquiv (j l : ℕ) :
    (Σ L : ℕ, SchroderPath L j l) ≃ (Σ p : ℕ, MotzkinPath p j l) where
  toFun x := ⟨x.2.numSteps, schroderToMotzkin x.2⟩
  invFun y := ⟨motzkinHorizLen y.2, motzkinToSchroder y.2⟩
  left_inv x := motzkinToSchroder_schroderToMotzkin x.2
  right_inv y := schroderToMotzkin_motzkinToSchroder y.2

/-- Weight of a Schröder path with rise weights `a`, fall weights `b`, and long-level weights `c`
(§5.1--5.2, L6748--6766 & L6921--6934). -/
def SchroderPath.weight3 {R : Type*} [Mul R] [One R] (a b c : ℕ → R) :
    ∀ {L j l : ℕ}, SchroderPath L j l → R
  | _, _, _, .nil _ => 1
  | _, j, _, .up tail => a j * tail.weight3 a b c
  | _, j + 1, _, .down tail => b (j + 1) * tail.weight3 a b c
  | _, j, _, .longLevel tail => c j * tail.weight3 a b c

@[simp]
theorem SchroderPath.weight3_nil {R : Type*} [Mul R] [One R] (a b c : ℕ → R) (j : ℕ) :
    (SchroderPath.nil j).weight3 a b c = 1 := by rfl

@[simp]
theorem SchroderPath.weight3_up {R : Type*} [Mul R] [One R] (a b c : ℕ → R) {L j l : ℕ}
    (tail : SchroderPath L (j + 1) l) :
    (SchroderPath.up tail).weight3 a b c = a j * tail.weight3 a b c := by rfl

@[simp]
theorem SchroderPath.weight3_down {R : Type*} [Mul R] [One R] (a b c : ℕ → R) {L j l : ℕ}
    (tail : SchroderPath L j l) :
    (SchroderPath.down tail).weight3 a b c = b (j + 1) * tail.weight3 a b c := by rfl

@[simp]
theorem SchroderPath.weight3_longLevel {R : Type*} [Mul R] [One R] (a b c : ℕ → R) {L j l : ℕ}
    (tail : SchroderPath L j l) :
    (SchroderPath.longLevel tail).weight3 a b c = c j * tail.weight3 a b c := by rfl

private def schroderEquivOneZero (l : ℕ) :
    SchroderPath 1 0 l ≃ SchroderPath 0 1 l where
  toFun | .up tail => tail
  invFun := .up
  left_inv ω := by cases ω; rfl
  right_inv _ := rfl

private def schroderEquivOneSucc (j' l : ℕ) :
    SchroderPath 1 (j' + 1) l ≃ SchroderPath 0 (j' + 2) l ⊕ SchroderPath 0 j' l where
  toFun
    | .up tail => Sum.inl tail
    | .down tail => Sum.inr tail
  invFun
    | Sum.inl tail => .up tail
    | Sum.inr tail => .down tail
  left_inv ω := by cases ω <;> rfl
  right_inv x := by rcases x with t | t <;> rfl

private def schroderEquivSuccSuccZero (L l : ℕ) :
    SchroderPath (L + 2) 0 l ≃ SchroderPath (L + 1) 1 l ⊕ SchroderPath L 0 l where
  toFun
    | .up tail => Sum.inl tail
    | .longLevel tail => Sum.inr tail
  invFun
    | Sum.inl tail => .up tail
    | Sum.inr tail => .longLevel tail
  left_inv ω := by cases ω <;> rfl
  right_inv x := by rcases x with t | t <;> rfl

private def schroderEquivSuccSuccSucc (L j' l : ℕ) :
    SchroderPath (L + 2) (j' + 1) l ≃
      SchroderPath (L + 1) (j' + 2) l ⊕ SchroderPath (L + 1) j' l ⊕ SchroderPath L (j' + 1) l where
  toFun
    | .up tail => Sum.inl tail
    | .down tail => Sum.inr (Sum.inl tail)
    | .longLevel tail => Sum.inr (Sum.inr tail)
  invFun
    | Sum.inl tail => .up tail
    | Sum.inr (Sum.inl tail) => .down tail
    | Sum.inr (Sum.inr tail) => .longLevel tail
  left_inv ω := by cases ω <;> rfl
  right_inv x := by rcases x with t | (t | t) <;> rfl

/-- Sum of `SchroderPath.weight3 a b c` over `SchroderPath L j l`. -/
def schroderWeightSum3 {R : Type*} [CommSemiring R] (a b c : ℕ → R) (L j l : ℕ) : R :=
  ∑ ω : SchroderPath L j l, ω.weight3 a b c

theorem schroderWeightSum3_def {R : Type*} [CommSemiring R] (a b c : ℕ → R) (L j l : ℕ) :
    schroderWeightSum3 a b c L j l = ∑ ω : SchroderPath L j l, ω.weight3 a b c := by rfl

theorem schroderWeightSum3_zero {R : Type*} [CommSemiring R] (a b c : ℕ → R) (j l : ℕ) :
    schroderWeightSum3 a b c 0 j l = if j = l then 1 else 0 := by
  rw [schroderWeightSum3_def]
  by_cases h : j = l
  · subst h
    have hu : (Finset.univ : Finset (SchroderPath 0 j j)) = {.nil j} := by
      ext ω; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; cases ω; rfl
    simp [hu]
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun ω _ ↦ ?_
    cases ω; exact absurd rfl h

theorem schroderWeightSum3_one {R : Type*} [CommSemiring R] (a b c : ℕ → R) (j l : ℕ) :
    schroderWeightSum3 a b c 1 j l =
      a j * schroderWeightSum3 a b c 0 (j + 1) l +
      (match j with | 0 => 0 | j' + 1 => b (j' + 1) * schroderWeightSum3 a b c 0 j' l) := by
  cases j with
  | zero =>
    rw [schroderWeightSum3_def, ← Equiv.sum_comp (schroderEquivOneZero l).symm,
      schroderWeightSum3_def, Finset.mul_sum, add_zero]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  | succ j' =>
    rw [schroderWeightSum3_def, ← Equiv.sum_comp (schroderEquivOneSucc j' l).symm]
    simp [schroderEquivOneSucc, Fintype.sum_sum_type, ← Finset.mul_sum, ← schroderWeightSum3_def]

theorem schroderWeightSum3_succ_succ {R : Type*} [CommSemiring R] (a b c : ℕ → R) (L j l : ℕ) :
    schroderWeightSum3 a b c (L + 2) j l =
      a j * schroderWeightSum3 a b c (L + 1) (j + 1) l +
      (match j with | 0 => 0 | j' + 1 => b (j' + 1) * schroderWeightSum3 a b c (L + 1) j' l) +
      c j * schroderWeightSum3 a b c L j l := by
  cases j with
  | zero =>
    rw [schroderWeightSum3_def, ← Equiv.sum_comp (schroderEquivSuccSuccZero L l).symm]
    simp [schroderEquivSuccSuccZero, Fintype.sum_sum_type, ← Finset.mul_sum,
      ← schroderWeightSum3_def]
  | succ j' =>
    rw [schroderWeightSum3_def, ← Equiv.sum_comp (schroderEquivSuccSuccSucc L j' l).symm]
    simp [schroderEquivSuccSuccSucc, Fintype.sum_sum_type, ← Finset.mul_sum,
      ← schroderWeightSum3_def, add_assoc]

private noncomputable def schroderGenFull {R : Type*} [CommRing R] (a b c : ℕ → R) (j : ℕ) :
    R⟦X⟧ :=
  PowerSeries.mk fun L ↦ schroderWeightSum3 a b c L j 0

private theorem schroderGenFull_zero_eq {R : Type*} [CommRing R] (a b c : ℕ → R) :
    schroderGenFull a b c 0 =
      1 + C (a 0) * X * schroderGenFull a b c 1 + C (c 0) * X ^ 2 * schroderGenFull a b c 0 := by
  ext L
  rcases L with _ | _ | L
  · simp [schroderGenFull, schroderWeightSum3_zero]
  · simp [schroderGenFull, sq, mul_assoc, coeff_succ_X_mul, schroderWeightSum3_one]
  · have hx2 : C (c 0) * X ^ 2 * schroderGenFull a b c 0 =
        X * (X * (C (c 0) * schroderGenFull a b c 0)) := by ring
    have hx1 : C (a 0) * X * schroderGenFull a b c 1 =
        X * (C (a 0) * schroderGenFull a b c 1) := by ring
    rw [hx1, hx2]
    simp [schroderGenFull, coeff_succ_X_mul, schroderWeightSum3_succ_succ]

private theorem schroderGenFull_succ_eq {R : Type*} [CommRing R] (a b c : ℕ → R) (j : ℕ) :
    schroderGenFull a b c (j + 1) =
      C (a (j + 1)) * X * schroderGenFull a b c (j + 2) +
      C (b (j + 1)) * X * schroderGenFull a b c j +
      C (c (j + 1)) * X ^ 2 * schroderGenFull a b c (j + 1) := by
  ext L
  rcases L with _ | _ | L
  · simp [schroderGenFull, schroderWeightSum3_zero]
  · simp [schroderGenFull, sq, mul_assoc, coeff_succ_X_mul, schroderWeightSum3_one]
  · have hx1 : C (a (j + 1)) * X * schroderGenFull a b c (j + 2) =
        X * (C (a (j + 1)) * schroderGenFull a b c (j + 2)) := by ring
    have hx2 : C (b (j + 1)) * X * schroderGenFull a b c j =
        X * (C (b (j + 1)) * schroderGenFull a b c j) := by ring
    have hx3 : C (c (j + 1)) * X ^ 2 * schroderGenFull a b c (j + 1) =
        X * (X * (C (c (j + 1)) * schroderGenFull a b c (j + 1))) := by ring
    rw [hx1, hx2, hx3]
    simp [schroderGenFull, coeff_succ_X_mul, schroderWeightSum3_succ_succ, add_assoc]

private theorem schroderGenFull_factor {R : Type*} [CommRing R] (a b c : ℕ → R) (j : ℕ) :
    schroderGenFull a b c (j + 1) =
      C (b 1) * X *
        schroderGenFull (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) (fun k ↦ c (k + 1)) j *
        schroderGenFull a b c 0 := by
  let a' : ℕ → R := fun k ↦ a (k + 1)
  let b' : ℕ → R := fun k ↦ b (k + 1)
  let c' : ℕ → R := fun k ↦ c (k + 1)
  let D : ℕ → R⟦X⟧ := fun k ↦
    schroderGenFull a b c (k + 1) -
      C (b 1) * X * schroderGenFull a' b' c' k * schroderGenFull a b c 0
  have hD0 : D 0 = X * (C (a 1) * D 1 + C (c 1) * X * D 0) := by
    have hS1 := schroderGenFull_succ_eq a b c 0
    have hS'0 := schroderGenFull_zero_eq a' b' c'
    have ha0 : a' 0 = a 1 := rfl
    have hc0 : c' 0 = c 1 := rfl
    rw [ha0, hc0] at hS'0
    dsimp only [D]
    linear_combination hS1 - C (b 1) * X * schroderGenFull a b c 0 * hS'0
  have hDsucc : ∀ k, D (k + 1) =
      X * (C (a (k + 2)) * D (k + 2) + C (b (k + 2)) * D k + C (c (k + 2)) * X * D (k + 1)) := by
    intro k
    have hSk := schroderGenFull_succ_eq a b c (k + 1)
    have hS'k := schroderGenFull_succ_eq a' b' c' k
    have ha : a' (k + 1) = a (k + 2) := rfl
    have hb : b' (k + 1) = b (k + 2) := rfl
    have hc : c' (k + 1) = c (k + 2) := rfl
    rw [ha, hb, hc] at hS'k
    dsimp only [D]
    linear_combination hSk - C (b 1) * X * schroderGenFull a b c 0 * hS'k
  have hcoeff : ∀ (n k : ℕ), coeff n (D k) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro k
      rcases n with _ | n
      · cases k with
        | zero => rw [hD0]; simp
        | succ k => rw [hDsucc k]; simp
      · cases k with
        | zero =>
          rw [hD0, coeff_succ_X_mul, map_add, coeff_C_mul, ih n (Nat.lt_succ_self n) 1, mul_zero,
            zero_add]
          rcases n with _ | n'
          · simp
          · rw [show C (c 1) * X * D 0 = X * (C (c 1) * D 0) by ring, coeff_succ_X_mul,
              coeff_C_mul, ih n' (by omega) 0, mul_zero]
        | succ k =>
          rw [hDsucc k, coeff_succ_X_mul, map_add, map_add, coeff_C_mul, coeff_C_mul,
            ih n (Nat.lt_succ_self n) (k + 2), ih n (Nat.lt_succ_self n) k, mul_zero, mul_zero,
            add_zero, zero_add]
          rcases n with _ | n'
          · simp
          · rw [show C (c (k + 2)) * X * D (k + 1) = X * (C (c (k + 2)) * D (k + 1)) by ring,
              coeff_succ_X_mul, coeff_C_mul, ih n' (by omega) (k + 1), mul_zero]
  exact sub_eq_zero.mp (PowerSeries.ext fun n ↦ hcoeff n j)

private theorem coeff_odd_schroderGenFull_zero {R : Type*} [CommRing R] (a b c : ℕ → R) (m : ℕ) :
    coeff (2 * m + 1) (schroderGenFull a b c 0) = 0 := by
  simp only [schroderGenFull, coeff_mk, schroderWeightSum3_def]
  refine Finset.sum_eq_zero fun ω _ ↦ ?_
  exfalso
  obtain ⟨k, hk⟩ := ω.even_add
  omega

private theorem evenExtract_mul {R : Type*} [CommRing R] {f g : R⟦X⟧}
    (hf : ∀ m, coeff (2 * m + 1) f = 0) (_hg : ∀ m, coeff (2 * m + 1) g = 0) :
    (PowerSeries.mk fun n ↦ coeff (2 * n) (f * g)) =
      (PowerSeries.mk fun n ↦ coeff (2 * n) f) * (PowerSeries.mk fun n ↦ coeff (2 * n) g) := by
  ext n
  rw [coeff_mk, coeff_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j ↦ coeff i f * coeff j g,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      fun i j ↦ coeff i (mk fun m ↦ coeff (2 * m) f) * coeff j (mk fun m ↦ coeff (2 * m) g)]
  symm
  have hbij :
      (∑ k ∈ Finset.range (n + 1),
        coeff k (mk fun m ↦ coeff (2 * m) f) * coeff (n - k) (mk fun m ↦ coeff (2 * m) g)) =
      ∑ j ∈ (Finset.range (2 * n + 1)).filter Even, coeff j f * coeff (2 * n - j) g := by
    refine Finset.sum_bij (fun i _ ↦ 2 * i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨i, by ring⟩⟩
    · intro i₁ _ i₂ _ h; omega
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjr, m, rfl⟩
      rw [Finset.mem_range] at hjr
      exact ⟨m, Finset.mem_range.mpr (by omega), by ring⟩
    · intro i _
      simp [Nat.mul_sub_left_distrib]
  rw [hbij]
  refine Finset.sum_subset (Finset.filter_subset Even _) fun j hj hne ↦ ?_
  rw [Finset.mem_filter] at hne
  have hodd : Odd j := Nat.not_even_iff_odd.mp fun he ↦ hne ⟨hj, he⟩
  obtain ⟨m, rfl⟩ := hodd
  rw [hf m, zero_mul]

/-- **Flajolet's T-fraction for Schröder paths** (, §5.1,
L6748--6766): the generating series by semi-length `n` of Schröder paths of length `2n` with rise
weights `a`, fall weights `b`, and long-level weights `c` equals the T-fraction with
`α_k = a_{k-1} b_k` and `δ_k = c_{k-1}` (`k ≥ 1`). -/
theorem flajolet_schroder_tFraction {R : Type*} [CommRing R] (a b c : ℕ → R) :
    (PowerSeries.mk fun n ↦ ∑ ω : SchroderPath (2 * n) 0 0, ω.weight3 a b c) =
      tFraction (fun k ↦ a (k - 1) * b k) (fun k ↦ c (k - 1)) := by
  let F : ℕ → R⟦X⟧ := fun k ↦
    PowerSeries.mk fun n ↦
      coeff (2 * n) (schroderGenFull (fun h ↦ a (h + k)) (fun h ↦ b (h + k))
        (fun h ↦ c (h + k)) 0)
  have hF : ∀ k,
      (1 - C (c k) * X - C (a k * b (k + 1)) * X * F (k + 1)) * F k = 1 := by
    intro k
    let S₀ := schroderGenFull (fun h ↦ a (h + k)) (fun h ↦ b (h + k)) (fun h ↦ c (h + k)) 0
    let S₁ := schroderGenFull (fun h ↦ a (h + (k + 1))) (fun h ↦ b (h + (k + 1)))
      (fun h ↦ c (h + (k + 1))) 0
    have h0 := schroderGenFull_zero_eq (fun h ↦ a (h + k)) (fun h ↦ b (h + k))
      (fun h ↦ c (h + k))
    have h1 := schroderGenFull_factor (fun h ↦ a (h + k)) (fun h ↦ b (h + k))
      (fun h ↦ c (h + k)) 0
    have hsa : (fun j ↦ a (j + 1 + k)) = (fun h ↦ a (h + (k + 1))) :=
      funext fun j ↦ congrArg a (by omega)
    have hsb : (fun j ↦ b (j + 1 + k)) = (fun h ↦ b (h + (k + 1))) :=
      funext fun j ↦ congrArg b (by omega)
    have hsc : (fun j ↦ c (j + 1 + k)) = (fun h ↦ c (h + (k + 1))) :=
      funext fun j ↦ congrArg c (by omega)
    rw [hsa, hsb, hsc, Nat.zero_add, Nat.add_comm 1 k] at h1
    simp only [Nat.zero_add] at h0
    have hrel : S₀ = 1 + C (c k) * X ^ 2 * S₀ + C (a k * b (k + 1)) * X ^ 2 * (S₁ * S₀) := by
      dsimp only [S₀, S₁]
      rw [h1] at h0
      rw [map_mul]
      linear_combination h0
    have hprod_ev := evenExtract_mul (coeff_odd_schroderGenFull_zero _ _ _)
      (coeff_odd_schroderGenFull_zero _ _ _) (f := S₁) (g := S₀)
    have heq_F : F k = 1 + C (c k) * X * F k + C (a k * b (k + 1)) * X * (F (k + 1) * F k) := by
      have hprod_F : F (k + 1) * F k = mk (fun n ↦ coeff (2 * n) (S₁ * S₀)) := hprod_ev.symm
      rw [hprod_F]
      ext n
      have hn := congrArg (coeff (2 * n)) hrel
      cases n with
      | zero =>
        simpa [F, S₀, S₁, sq, mul_assoc] using hn
      | succ n =>
        have hx2 : ∀ (r : R) (G : R⟦X⟧),
            coeff (2 * (n + 1)) (C r * X ^ 2 * G) = r * coeff (2 * n) G := fun r G ↦ by
          rw [show C r * X ^ 2 * G = X * (X * (C r * G)) by ring,
            show 2 * (n + 1) = (2 * n + 1) + 1 by omega, coeff_succ_X_mul, coeff_succ_X_mul,
            coeff_C_mul]
        have hx1 : ∀ (r : R) (G : R⟦X⟧),
            coeff (n + 1) (C r * X * G) = r * coeff n G := fun r G ↦ by
          rw [show C r * X * G = X * (C r * G) by ring, coeff_succ_X_mul, coeff_C_mul]
        have hone2 : coeff (2 * (n + 1)) (1 : R⟦X⟧) = 0 := by rw [coeff_one]; simp
        have hone1 : coeff (n + 1) (1 : R⟦X⟧) = 0 := by rw [coeff_one]; simp
        rw [map_add, map_add, hone2, zero_add, hx2, hx2] at hn
        rw [map_add, map_add, hone1, zero_add, hx1, hx1]
        simpa [F, S₀] using hn
    linear_combination heq_F
  have heq := eq_tFraction_of_shift
    (α := fun k ↦ a (k - 1) * b k) (δ := fun k ↦ c (k - 1)) (F := F)
    (fun k ↦ by simpa only [Nat.add_sub_cancel] using hF k)
  simpa [F, schroderGenFull, schroderWeightSum3_def] using heq

private theorem motzkinWeight3_zero_of_not_isDyck {R : Type*} [CommSemiring R] (a b : ℕ → R)
    {p j l : ℕ} {ω : MotzkinPath p j l} (hnot : ¬ ω.IsDyck) :
    motzkinWeight3 a b (fun _ ↦ 0) ω = 0 := by
  rw [motzkinWeight3_eq_prod]
  rw [MotzkinPath.isDyck_iff] at hnot
  push Not at hnot
  obtain ⟨t, ht⟩ := hnot
  exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [motzkinStepWeight3, ht])

private theorem motzkinWeightSum3_zero_c_eq_dyck {R : Type*} [CommSemiring R] (a b : ℕ → R)
    (p : ℕ) :
    motzkinWeightSum3 a b (fun _ ↦ 0) p 0 0 =
      ∑ d : DyckPath p 0 0, motzkinWeight3 a b (fun _ ↦ 0) d.1 := by
  rw [motzkinWeightSum3_def, ← Finset.sum_subtype
    (Finset.univ.filter fun ω : MotzkinPath p 0 0 ↦ ω.IsDyck) (fun _ ↦ by simp)]
  symm
  exact Finset.sum_subset (Finset.subset_univ _) fun ω _ hnot ↦
    motzkinWeight3_zero_of_not_isDyck a b
      (fun hd ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩))

private theorem coeff_odd_motzkinGen3_zero_c {R : Type*} [CommRing R] (a b : ℕ → R) (m : ℕ) :
    coeff (2 * m + 1) (motzkinGen3 a b (fun _ ↦ 0) 0) = 0 := by
  simp only [motzkinGen3, coeff_mk, motzkinWeightSum3_zero_c_eq_dyck]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  exfalso
  obtain ⟨k, hk⟩ := MotzkinPath.even_add_of_isDyck d.2
  omega

/-- **Flajolet's S-fraction for Dyck paths** (, §5.1, L6710--6720):
the generating series by semi-length `n` of Dyck paths `DyckPath (2 * n) 0 0` with rise weights `a`
and fall weights `b` equals the S-fraction with `α_k = a_{k-1} b_k` (`k ≥ 1`). -/
theorem flajolet_dyck_sFraction {R : Type*} [CommRing R] (a b : ℕ → R) :
    (PowerSeries.mk fun n ↦ ∑ d : DyckPath (2 * n) 0 0, motzkinWeight3 a b (fun _ ↦ 0) d.1) =
      sFraction (fun k ↦ a (k - 1) * b k) := by
  let F : ℕ → R⟦X⟧ := fun k ↦
    PowerSeries.mk fun n ↦
      coeff (2 * n) (motzkinGen3 (fun h ↦ a (h + k)) (fun h ↦ b (h + k)) (fun _ ↦ 0) 0)
  have hF : ∀ k, (1 - C (0 : R) * X - C (a k * b (k + 1)) * X * F (k + 1)) * F k = 1 := by
    intro k
    let M₀ := motzkinGen3 (fun h ↦ a (h + k)) (fun h ↦ b (h + k)) (fun _ ↦ 0) 0
    let M₁ := motzkinGen3 (fun h ↦ a (h + (k + 1))) (fun h ↦ b (h + (k + 1))) (fun _ ↦ 0) 0
    have h0 := motzkinGen3_zero_eq (fun h ↦ a (h + k)) (fun h ↦ b (h + k)) (fun _ ↦ (0 : R))
    have h1 := motzkinGen3_factor (fun h ↦ a (h + k)) (fun h ↦ b (h + k)) (fun _ ↦ (0 : R)) 0
    have hsa : (fun j ↦ a (j + 1 + k)) = (fun h ↦ a (h + (k + 1))) :=
      funext fun j ↦ congrArg a (by omega)
    have hsb : (fun j ↦ b (j + 1 + k)) = (fun h ↦ b (h + (k + 1))) :=
      funext fun j ↦ congrArg b (by omega)
    rw [hsa, hsb, Nat.zero_add, Nat.add_comm 1 k] at h1
    simp only [Nat.zero_add, map_zero, zero_mul, add_zero] at h0
    have hrel : M₀ = 1 + C (a k * b (k + 1)) * X ^ 2 * (M₁ * M₀) := by
      dsimp only [M₀, M₁]
      rw [h1] at h0
      rw [map_mul]
      linear_combination h0
    have hprod_ev := evenExtract_mul (coeff_odd_motzkinGen3_zero_c _ _)
      (coeff_odd_motzkinGen3_zero_c _ _) (f := M₁) (g := M₀)
    have heq_F : F k = 1 + C (a k * b (k + 1)) * X * (F (k + 1) * F k) := by
      have hprod_F : F (k + 1) * F k = mk (fun n ↦ coeff (2 * n) (M₁ * M₀)) := hprod_ev.symm
      rw [hprod_F]
      ext n
      have hn := congrArg (coeff (2 * n)) hrel
      cases n with
      | zero => simpa [F, M₀, M₁, sq, mul_assoc] using hn
      | succ n =>
        have hx2 : ∀ (r : R) (G : R⟦X⟧),
            coeff (2 * (n + 1)) (C r * X ^ 2 * G) = r * coeff (2 * n) G := fun r G ↦ by
          rw [show C r * X ^ 2 * G = X * (X * (C r * G)) by ring,
            show 2 * (n + 1) = (2 * n + 1) + 1 by omega, coeff_succ_X_mul, coeff_succ_X_mul,
            coeff_C_mul]
        have hx1 : ∀ (r : R) (G : R⟦X⟧),
            coeff (n + 1) (C r * X * G) = r * coeff n G := fun r G ↦ by
          rw [show C r * X * G = X * (C r * G) by ring, coeff_succ_X_mul, coeff_C_mul]
        have hone2 : coeff (2 * (n + 1)) (1 : R⟦X⟧) = 0 := by rw [coeff_one]; simp
        have hone1 : coeff (n + 1) (1 : R⟦X⟧) = 0 := by rw [coeff_one]; simp
        rw [map_add, hone2, zero_add, hx2] at hn
        rw [map_add, hone1, zero_add, hx1]
        simpa [F, M₀] using hn
    simp only [map_zero, zero_mul, sub_zero]
    linear_combination heq_F
  have heq := eq_tFraction_of_shift (α := fun k ↦ a (k - 1) * b k) (δ := fun _ ↦ 0) (F := F)
    (fun k ↦ by simpa only [Nat.add_sub_cancel] using hF k)
  rw [tFraction_fun_zero] at heq
  simpa [F, motzkinGen3, motzkinWeightSum3_zero_c_eq_dyck] using heq

/-! ### Section 5.2: Labeled Motzkin, Dyck, and Schröder paths (Theorems 5.2, 5.4 & Cor 5.3) -/

/-- Step label type for `(𝒜, ℬ, 𝒞)`-labeled Motzkin paths (§5.2, ). -/
@[expose]
def MotzkinStepLabel (A B C : ℕ → Type u) (h : ℕ) : MotzkinStep → Type u
  | .up => A h
  | .level => C h
  | .down => B h

instance instFintypeMotzkinStepLabel (A B C : ℕ → Type u)
    [∀ h, Fintype (A h)] [∀ h, Fintype (B h)] [∀ h, Fintype (C h)]
    (h : ℕ) : ∀ (s : MotzkinStep), Fintype (MotzkinStepLabel A B C h s)
  | .up => inferInstanceAs (Fintype (A h))
  | .level => inferInstanceAs (Fintype (C h))
  | .down => inferInstanceAs (Fintype (B h))

/-- Carrier `ℳ_n(𝒜, ℬ, 𝒞)` of `(𝒜, ℬ, 𝒞)`-labeled Motzkin paths of length `n` (§5.2, L6778--6805).
-/
abbrev LabeledMotzkinPath (A B C : ℕ → Type u) (n : ℕ) : Type u :=
  Σ ω : MotzkinPath n 0 0, ∀ i : Fin n, MotzkinStepLabel A B C (ω.height i.castSucc) (ω.step i)

/-- Carrier `𝒟_{2n}(𝒜, ℬ)` of `(𝒜, ℬ)`-labeled Dyck paths of length `2n` (§5.2, L6800--6806). -/
abbrev LabeledDyckPath (A B : ℕ → Type u) (n : ℕ) : Type u :=
  Σ d : DyckPath (2 * n) 0 0,
    ∀ i : Fin (2 * n), MotzkinStepLabel A B (fun _ ↦ PEmpty.{u + 1})
      (d.1.height i.castSucc) (d.1.step i)

/-- Weight of a single `(𝒜, ℬ, 𝒞)`-labeled Motzkin step at height `h`. -/
def motzkinLabeledStepWeight {R : Type*} {A B C : ℕ → Type u}
    (wtA : ∀ h, A h → R) (wtB : ∀ h, B h → R) (wtC : ∀ h, C h → R) (h : ℕ) :
    ∀ (s : MotzkinStep), MotzkinStepLabel A B C h s → R
  | .up, x => wtA h x
  | .level, x => wtC h x
  | .down, x => wtB h x

/-- Product weight of an `(𝒜, ℬ, 𝒞)`-labeled Motzkin path `p` (§5.2, L6800--6830). -/
def labeledMotzkinWeight {R : Type*} [CommMonoid R] {A B C : ℕ → Type u}
    (wtA : ∀ h, A h → R) (wtB : ∀ h, B h → R) (wtC : ∀ h, C h → R) {n : ℕ}
    (p : LabeledMotzkinPath A B C n) : R :=
  ∏ i : Fin n, motzkinLabeledStepWeight wtA wtB wtC (p.1.height i.castSucc) (p.1.step i) (p.2 i)

/-- **Theorem 5.2 (Flajolet's master theorem for labeled Motzkin paths)**
(, L6871--6891). -/
theorem flajolet_labeled_motzkin_jFraction {R : Type*} [CommRing R]
    (A B C : ℕ → Type u) [∀ h, Fintype (A h)] [∀ h, Fintype (B h)] [∀ h, Fintype (C h)]
    (wtA : ∀ h, A h → R) (wtB : ∀ h, B h → R) (wtC : ∀ h, C h → R) :
    (PowerSeries.mk fun n ↦
      ∑ p : LabeledMotzkinPath A B C n, labeledMotzkinWeight wtA wtB wtC p) =
      jFraction
        (fun k ↦ (∑ x : A (k - 1), wtA (k - 1) x) * (∑ y : B k, wtB k y))
        (fun h ↦ ∑ z : C h, wtC h z) := by
  rw [← flajolet_motzkin_jFraction
    (fun h ↦ ∑ x : A h, wtA h x) (fun h ↦ ∑ y : B h, wtB h y) (fun h ↦ ∑ z : C h, wtC h z)]
  ext n
  simp only [coeff_mk, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [motzkinWeight3_eq_prod]
  dsimp only [labeledMotzkinWeight]
  rw [← Fintype.prod_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases ω.step i <;> rfl

/-- **Corollary 5.3 (Flajolet's master theorem for labeled Dyck paths)**
(, L6905--6917). -/
theorem flajolet_labeled_dyck_sFraction {R : Type*} [CommRing R]
    (A B : ℕ → Type u) [∀ h, Fintype (A h)] [∀ h, Fintype (B h)]
    (wtA : ∀ h, A h → R) (wtB : ∀ h, B h → R) :
    (PowerSeries.mk fun n ↦
      ∑ p : LabeledDyckPath A B n,
        ∏ i : Fin (2 * n),
          motzkinLabeledStepWeight wtA wtB (fun _ e ↦ e.elim)
            (p.1.1.height i.castSucc) (p.1.1.step i) (p.2 i)) =
      sFraction (fun k ↦ (∑ x : A (k - 1), wtA (k - 1) x) * (∑ y : B k, wtB k y)) := by
  rw [← flajolet_dyck_sFraction (fun h ↦ ∑ x : A h, wtA h x) (fun h ↦ ∑ y : B h, wtB h y)]
  ext n
  simp only [coeff_mk, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [motzkinWeight3_eq_prod, ← Fintype.prod_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases hs : d.1.step i with
  | up => rfl
  | down => rfl
  | level => exact absurd hs ((MotzkinPath.isDyck_iff d.1).mp d.2 i)

/-- Step-label tuple type along a `SchroderPath` (§5.2, L6808--6815). -/
@[expose]
def SchroderPath.Labeling (A B C : ℕ → Type u) : ∀ {L j l : ℕ}, SchroderPath L j l → Type u
  | _, _, _, .nil _ => PUnit.{u + 1}
  | _, j, _, .up tail => A j × tail.Labeling A B C
  | _, j + 1, _, .down tail => B (j + 1) × tail.Labeling A B C
  | _, j, _, .longLevel tail => C j × tail.Labeling A B C

instance instFintypeSchroderLabeling (A B C : ℕ → Type u)
    [∀ h, Fintype (A h)] [∀ h, Fintype (B h)] [∀ h, Fintype (C h)]
    {L j l : ℕ} : ∀ (ω : SchroderPath L j l), Fintype (ω.Labeling A B C)
  | .nil _ => inferInstanceAs (Fintype PUnit.{u + 1})
  | @SchroderPath.up _ j _ tail =>
      @instFintypeProd (A j) (tail.Labeling A B C) _ (instFintypeSchroderLabeling A B C tail)
  | @SchroderPath.down _ j _ tail =>
      @instFintypeProd (B (j + 1)) (tail.Labeling A B C) _ (instFintypeSchroderLabeling A B C tail)
  | @SchroderPath.longLevel _ j _ tail =>
      @instFintypeProd (C j) (tail.Labeling A B C) _ (instFintypeSchroderLabeling A B C tail)

/-- Carrier `𝒮_{2n}(𝒜, ℬ, 𝒞)` of `(𝒜, ℬ, 𝒞)`-labeled Schröder paths of length `2n` (§5.2,
L6808--6815). -/
abbrev LabeledSchroderPath (A B C : ℕ → Type u) (L j l : ℕ) : Type u :=
  Σ ω : SchroderPath L j l, ω.Labeling A B C

/-- Product weight of an `(𝒜, ℬ, 𝒞)`-labeled Schröder path (§5.2, L6808--6830). -/
def SchroderPath.labeledWeight {R : Type*} [Mul R] [One R] {A B C : ℕ → Type u}
    (wtA : ∀ h, A h → R) (wtB : ∀ h, B h → R) (wtC : ∀ h, C h → R) :
    ∀ {L j l : ℕ} (ω : SchroderPath L j l), SchroderPath.Labeling A B C ω → R
  | _, _, _, .nil _, _ => 1
  | _, j, _, .up tail, p => wtA j p.1 * tail.labeledWeight wtA wtB wtC p.2
  | _, j + 1, _, .down tail, p => wtB (j + 1) p.1 * tail.labeledWeight wtA wtB wtC p.2
  | _, j, _, .longLevel tail, p => wtC j p.1 * tail.labeledWeight wtA wtB wtC p.2

@[simp]
theorem SchroderPath.labeledWeight_nil {R : Type*} [Mul R] [One R] {A B C : ℕ → Type u}
    (wtA : ∀ h, A h → R) (wtB : ∀ h, B h → R) (wtC : ∀ h, C h → R) (j : ℕ) (u : PUnit.{u + 1}) :
    (SchroderPath.nil j).labeledWeight wtA wtB wtC u = 1 := by rfl

@[simp]
theorem SchroderPath.labeledWeight_up {R : Type*} [Mul R] [One R] {A B C : ℕ → Type u}
    (wtA : ∀ h, A h → R) (wtB : ∀ h, B h → R) (wtC : ∀ h, C h → R)
    {L j l : ℕ} (tail : SchroderPath L (j + 1) l) (p : A j × tail.Labeling A B C) :
    (SchroderPath.up tail).labeledWeight wtA wtB wtC p =
      wtA j p.1 * tail.labeledWeight wtA wtB wtC p.2 := by rfl

@[simp]
theorem SchroderPath.labeledWeight_down {R : Type*} [Mul R] [One R] {A B C : ℕ → Type u}
    (wtA : ∀ h, A h → R) (wtB : ∀ h, B h → R) (wtC : ∀ h, C h → R)
    {L j l : ℕ} (tail : SchroderPath L j l) (p : B (j + 1) × tail.Labeling A B C) :
    (SchroderPath.down tail).labeledWeight wtA wtB wtC p =
      wtB (j + 1) p.1 * tail.labeledWeight wtA wtB wtC p.2 := by rfl

@[simp]
theorem SchroderPath.labeledWeight_longLevel {R : Type*} [Mul R] [One R] {A B C : ℕ → Type u}
    (wtA : ∀ h, A h → R) (wtB : ∀ h, B h → R) (wtC : ∀ h, C h → R)
    {L j l : ℕ} (tail : SchroderPath L j l) (p : C j × tail.Labeling A B C) :
    (SchroderPath.longLevel tail).labeledWeight wtA wtB wtC p =
      wtC j p.1 * tail.labeledWeight wtA wtB wtC p.2 := by rfl

private theorem sum_schroder_labeledWeight {R : Type*} [CommSemiring R]
    (A B C : ℕ → Type u) [∀ h, Fintype (A h)] [∀ h, Fintype (B h)] [∀ h, Fintype (C h)]
    (wtA : ∀ h, A h → R) (wtB : ∀ h, B h → R) (wtC : ∀ h, C h → R)
    {L j l : ℕ} (ω : SchroderPath L j l) :
    (∑ ξ : ω.Labeling A B C, ω.labeledWeight wtA wtB wtC ξ) =
      ω.weight3 (fun h ↦ ∑ x : A h, wtA h x)
        (fun h ↦ ∑ y : B h, wtB h y) (fun h ↦ ∑ z : C h, wtC h z) := by
  induction ω with
  | nil j =>
    rw [SchroderPath.weight3_nil]
    change ∑ u : PUnit.{u + 1}, (SchroderPath.nil j).labeledWeight wtA wtB wtC u = 1
    simp
  | @up L j l tail ih =>
    rw [SchroderPath.weight3_up]
    change (∑ p : A j × tail.Labeling A B C, (SchroderPath.up tail).labeledWeight wtA wtB wtC p) = _
    simp only [SchroderPath.labeledWeight_up]
    rw [Fintype.sum_prod_type, ← ih, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ ↦ by dsimp only; exact (Finset.mul_sum _ _ _).symm
  | @down L j l tail ih =>
    rw [SchroderPath.weight3_down]
    change (∑ p : B (j + 1) × tail.Labeling A B C,
      (SchroderPath.down tail).labeledWeight wtA wtB wtC p) = _
    simp only [SchroderPath.labeledWeight_down]
    rw [Fintype.sum_prod_type, ← ih, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ ↦ by dsimp only; exact (Finset.mul_sum _ _ _).symm
  | @longLevel L j l tail ih =>
    rw [SchroderPath.weight3_longLevel]
    change (∑ p : C j × tail.Labeling A B C,
      (SchroderPath.longLevel tail).labeledWeight wtA wtB wtC p) = _
    simp only [SchroderPath.labeledWeight_longLevel]
    rw [Fintype.sum_prod_type, ← ih, Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ ↦ by dsimp only; exact (Finset.mul_sum _ _ _).symm

/-- **Theorem 5.4 (Flajolet's master theorem for labeled Schröder paths)**
(, L6921--6934). -/
theorem flajolet_labeled_schroder_tFraction {R : Type*} [CommRing R]
    (A B C : ℕ → Type u) [∀ h, Fintype (A h)] [∀ h, Fintype (B h)] [∀ h, Fintype (C h)]
    (wtA : ∀ h, A h → R) (wtB : ∀ h, B h → R) (wtC : ∀ h, C h → R) :
    (PowerSeries.mk fun n ↦
      ∑ p : LabeledSchroderPath A B C (2 * n) 0 0, p.1.labeledWeight wtA wtB wtC p.2) =
      tFraction
        (fun k ↦ (∑ x : A (k - 1), wtA (k - 1) x) * (∑ y : B k, wtB k y))
        (fun k ↦ ∑ z : C (k - 1), wtC (k - 1) z) := by
  rw [← flajolet_schroder_tFraction
    (fun h ↦ ∑ x : A h, wtA h x) (fun h ↦ ∑ y : B h, wtB h y) (fun h ↦ ∑ z : C h, wtC h z)]
  ext n
  simp only [coeff_mk, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun ω _ ↦ sum_schroder_labeledWeight A B C wtA wtB wtC ω

end

end Papers.arxiv_2212_07232
