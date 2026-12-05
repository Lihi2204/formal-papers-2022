module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iasson Karafyllis, Dionysis Theodosis,
   Markos Papageorgiou, "Constructing Artificial Traffic Fluids by Designing Cruise
   Controllers", arXiv:2203.02788 (v1), https://arxiv.org/abs/2203.02788. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02788.MacroscopicModels

/-!
# One-Dimensional Microscopic Longitudinal Models (`arXiv:2203.02788`)

Formalizes the one-dimensional longitudinal microscopic ODE systems under the Pseudo-Relativistic
Cruise Controller (PRCC) and Newtonian Cruise Controller (NCC) when Assumption H holds, including
inter-vehicle spacings, the ordered longitudinal state space, the nearest-neighbor interaction
force, the action-reaction zero-sum conservation law, the impossibility of uniformly positive
net interaction forces, and the exact collapse of all-pairs interactions to nearest neighbors when
$\lambda < 2L$, all under standard Lean axioms.

## Main declarations

In `namespace Papers.arxiv_2203_02788`:
* `interSpacing`, `lineDomain`, `interSpacing_gt_div_of_mem_lineDomain`,
  `interSpacing_pos_of_mem_lineDomain`, `scaled_dist_gt_of_mem_lineDomain`: 1D inter-vehicle
  spacings, ordered longitudinal state space, and pairwise scaled-distance lower bounds.
* `microLineForce`, `microLineForce_head`, `microLineForce_interior`, `microLineForce_tail`,
  `sum_microLineForce_eq_zero`, `not_all_microLineForce_mem_Ioo_pos`,
  `allPairsLineForce_eq_microLineForce`: nearest-neighbor net longitudinal force, boundary and
  interior formulas, action-reaction zero-sum identity, sign-change obstruction, and reduction
  from all-pairs interactions under $\lambda < 2L$.
* `IsMicroLinePRCCSol`, `IsMicroLineNCCSol`: solution predicates on $(0, \infty)$ for the 1D
  longitudinal microscopic PRCC and NCC ODE systems.

## Source correspondence

From `2-D_ACC_SCL.tex` (`arXiv:2203.02788v1`, 2022), Appendix:
* `\eqref{A.1}`–`\eqref{A.5}`: `interSpacing`, `lineDomain`, `microLineForce`,
  `allPairsLineForce_eq_microLineForce`, `IsMicroLinePRCCSol`.
* `\eqref{A.23}`–`\eqref{A.27}`: `IsMicroLineNCCSol`.

## Formalization Notes

* Appendix line 1218 and `\eqref{A.28}`: `arXiv:2203.02788v1` writes $G : \bar{\Omega} \to
  (0, \rho_{\max})$ with $G(t, x_i(t)) = G_i(t)$ for $i = 1, \ldots, n$. Because
  $\sum_{i=1}^n G_i(t) = 0$ identically (`sum_microLineForce_eq_zero`), $G_i(t)$ cannot lie in
  $(0, \rho_{\max})$ for all $i$ whenever $n \ge 1$ (`not_all_microLineForce_mem_Ioo_pos`); the
  codomain of $G$ must be $\mathbb{R}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2203_02788

open Set
open scoped BigOperators

/-- Inter-vehicle longitudinal spacing `s_i = x_{i-1} - x_i` for `i : Fin n` with `0 < i.val`. -/
def interSpacing {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (hi : 0 < i.val) : ℝ :=
  x ⟨i.val - 1, by have := i.isLt; omega⟩ - x i

theorem interSpacing_def {n : ℕ} (x : Fin n → ℝ) :
    interSpacing x = fun i hi ↦ x ⟨i.val - 1, by have := i.isLt; omega⟩ - x i := by rfl

@[simp, grind =] theorem interSpacing_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (hi : 0 < i.val) :
    interSpacing x i hi = x ⟨i.val - 1, by have := i.isLt; omega⟩ - x i := by rfl

/-- Longitudinal microscopic state space `Ω = {(x, v) : v_i ∈ (0, vMax) ∧ n (x_{i-1} - x_i) > L}`
for `n` vehicles ordered along a line. -/
def lineDomain (n : ℕ) (L vMax : ℝ) : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {p | (∀ i, p.2 i ∈ Ioo 0 vMax) ∧
    ∀ (i : Fin n) (hi : 0 < i.val), L < (n : ℝ) * interSpacing p.1 i hi}

theorem lineDomain_def (n : ℕ) (L vMax : ℝ) :
    lineDomain n L vMax = {p | (∀ i, p.2 i ∈ Ioo 0 vMax) ∧
      ∀ (i : Fin n) (hi : 0 < i.val), L < (n : ℝ) * interSpacing p.1 i hi} := by rfl

@[simp, grind =] theorem mem_lineDomain_iff {n : ℕ} {L vMax : ℝ}
    {p : (Fin n → ℝ) × (Fin n → ℝ)} :
    p ∈ lineDomain n L vMax ↔ (∀ i, p.2 i ∈ Ioo 0 vMax) ∧
      ∀ (i : Fin n) (hi : 0 < i.val), L < (n : ℝ) * interSpacing p.1 i hi := by rfl

/-- Every adjacent gap `s_i` in `lineDomain n L vMax` exceeds `L / n`. -/
theorem interSpacing_gt_div_of_mem_lineDomain {n : ℕ} {L vMax : ℝ}
    {p : (Fin n → ℝ) × (Fin n → ℝ)} (hp : p ∈ lineDomain n L vMax) (i : Fin n) (hi : 0 < i.val) :
    L / (n : ℝ) < interSpacing p.1 i hi := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_trans hi i.isLt)
  rw [div_lt_iff₀ hn, mul_comm]; exact (mem_lineDomain_iff.mp hp).2 i hi

/-- Every adjacent gap `s_i` in `lineDomain n L vMax` is strictly positive when `0 ≤ L`. -/
theorem interSpacing_pos_of_mem_lineDomain {n : ℕ} {L vMax : ℝ} (hL : 0 ≤ L)
    {p : (Fin n → ℝ) × (Fin n → ℝ)} (hp : p ∈ lineDomain n L vMax) (i : Fin n) (hi : 0 < i.val) :
    0 < interSpacing p.1 i hi :=
  lt_of_le_of_lt (div_nonneg hL (Nat.cast_nonneg n)) (interSpacing_gt_div_of_mem_lineDomain hp i hi)

private lemma pos_gap_steps {n : ℕ} {L vMax : ℝ} {p : (Fin n → ℝ) × (Fin n → ℝ)}
    (hp : p ∈ lineDomain n L vMax) :
    ∀ {a k : ℕ} (_ : 0 < k) (hbound : a + k < n),
      (k : ℝ) * L < (n : ℝ) * (p.1 ⟨a, by omega⟩ - p.1 ⟨a + k, hbound⟩)
  | a, 1, _, hbound => by
    simpa [interSpacing_apply] using
      (mem_lineDomain_iff.mp hp).2 ⟨a + 1, hbound⟩ (Nat.zero_lt_succ a)
  | a, k + 2, _, hbound => by
    have ih := pos_gap_steps hp (a := a) (k := k + 1) (Nat.zero_lt_succ k) (by omega)
    have hlast := (mem_lineDomain_iff.mp hp).2 ⟨a + (k + 1) + 1, hbound⟩ (Nat.zero_lt_succ _)
    simp only [interSpacing_apply, Nat.add_sub_cancel] at hlast
    have hcast : ((k + 2 : ℕ) : ℝ) * L = ((k + 1 : ℕ) : ℝ) * L + L := by push_cast; ring
    have hsplit : (n : ℝ) * (p.1 ⟨a, by omega⟩ - p.1 ⟨a + (k + 2), hbound⟩) =
        (n : ℝ) * (p.1 ⟨a, by omega⟩ - p.1 ⟨a + (k + 1), by omega⟩) +
          (n : ℝ) * (p.1 ⟨a + (k + 1), by omega⟩ - p.1 ⟨a + (k + 1) + 1, hbound⟩) := by
      simp only [Nat.add_assoc]; ring
    linarith

/-- Vehicles in `lineDomain n L vMax` satisfy `(j - i) * L < n * (x_i - x_j)` whenever `i < j`. -/
theorem scaled_dist_gt_of_mem_lineDomain {n : ℕ} {L vMax : ℝ}
    {p : (Fin n → ℝ) × (Fin n → ℝ)} (hp : p ∈ lineDomain n L vMax) {i j : Fin n}
    (hij : i.val < j.val) :
    ((j.val - i.val : ℕ) : ℝ) * L < (n : ℝ) * (p.1 i - p.1 j) := by
  have hj_lt := j.isLt
  have h := pos_gap_steps hp (a := i.val) (k := j.val - i.val) (by omega) (by omega)
  rwa [show (⟨i.val + (j.val - i.val), by omega⟩ : Fin n) = j from Fin.ext (by dsimp; omega)] at h

/-- Nearest-neighbor 1D microscopic longitudinal interaction force `G_i` acting on vehicle `i`
under scaled potential `Φ(n s)` and viscosity kernel `n^2 K(n s)`. -/
def microLineForce {n : ℕ} (Φ K g : ℝ → ℝ) (x v : Fin n → ℝ) (i : Fin n) : ℝ :=
  (if hL : 0 < i.val then
    (n : ℝ) * deriv Φ ((n : ℝ) * interSpacing x i hL) +
      (n : ℝ) ^ 2 * K ((n : ℝ) * interSpacing x i hL) *
        (g (v ⟨i.val - 1, by have := i.isLt; omega⟩) - g (v i))
  else 0) +
  (if hR : i.val + 1 < n then
    -(n : ℝ) * deriv Φ ((n : ℝ) * interSpacing x ⟨i.val + 1, hR⟩ (Nat.zero_lt_succ i.val)) +
      (n : ℝ) ^ 2 * K ((n : ℝ) * interSpacing x ⟨i.val + 1, hR⟩ (Nat.zero_lt_succ i.val)) *
        (g (v ⟨i.val + 1, hR⟩) - g (v i))
  else 0)

theorem microLineForce_def {n : ℕ} (Φ K g : ℝ → ℝ) (x v : Fin n → ℝ) :
    microLineForce Φ K g x v = fun i ↦
      (if hL : 0 < i.val then
        (n : ℝ) * deriv Φ ((n : ℝ) * interSpacing x i hL) +
          (n : ℝ) ^ 2 * K ((n : ℝ) * interSpacing x i hL) *
            (g (v ⟨i.val - 1, by have := i.isLt; omega⟩) - g (v i))
      else 0) +
      (if hR : i.val + 1 < n then
        -(n : ℝ) * deriv Φ ((n : ℝ) * interSpacing x ⟨i.val + 1, hR⟩ (Nat.zero_lt_succ i.val)) +
          (n : ℝ) ^ 2 * K ((n : ℝ) * interSpacing x ⟨i.val + 1, hR⟩ (Nat.zero_lt_succ i.val)) *
            (g (v ⟨i.val + 1, hR⟩) - g (v i))
      else 0) := by rfl

@[simp] theorem microLineForce_of_le_one {n : ℕ} (hn : n ≤ 1) (Φ K g : ℝ → ℝ)
    (x v : Fin n → ℝ) (i : Fin n) :
    microLineForce Φ K g x v i = 0 := by
  have hi := i.isLt
  have hL : ¬ 0 < i.val := by omega
  have hR : ¬ i.val + 1 < n := by omega
  simp [microLineForce, hL, hR]

/-- Net interaction force on the leading vehicle (`i.val = 0`, `1 < n`). -/
theorem microLineForce_head {n : ℕ} (hn : 1 < n) (Φ K g : ℝ → ℝ) (x v : Fin n → ℝ)
    (i : Fin n) (hi : i.val = 0) :
    microLineForce Φ K g x v i =
      -(n : ℝ) * deriv Φ ((n : ℝ) * interSpacing x ⟨1, hn⟩ zero_lt_one) +
        (n : ℝ) ^ 2 * K ((n : ℝ) * interSpacing x ⟨1, hn⟩ zero_lt_one) *
          (g (v ⟨1, hn⟩) - g (v ⟨0, by omega⟩)) := by
  have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi
  rw [hi_eq]; simp [microLineForce, hn]

/-- Net interaction force on an interior vehicle (`0 < i.val` and `i.val + 1 < n`). -/
theorem microLineForce_interior {n : ℕ} (Φ K g : ℝ → ℝ) (x v : Fin n → ℝ)
    (i : Fin n) (hL : 0 < i.val) (hR : i.val + 1 < n) :
    microLineForce Φ K g x v i =
      (n : ℝ) * deriv Φ ((n : ℝ) * interSpacing x i hL) -
        (n : ℝ) * deriv Φ ((n : ℝ) * interSpacing x ⟨i.val + 1, hR⟩ (Nat.zero_lt_succ i.val)) +
        (n : ℝ) ^ 2 * K ((n : ℝ) * interSpacing x i hL) *
          (g (v ⟨i.val - 1, by have := i.isLt; omega⟩) - g (v i)) +
        (n : ℝ) ^ 2 * K ((n : ℝ) * interSpacing x ⟨i.val + 1, hR⟩ (Nat.zero_lt_succ i.val)) *
          (g (v ⟨i.val + 1, hR⟩) - g (v i)) := by
  rw [microLineForce]; split_ifs; ring

/-- Net interaction force on the trailing vehicle (`0 < i.val` and `¬ i.val + 1 < n`). -/
theorem microLineForce_tail {n : ℕ} (Φ K g : ℝ → ℝ) (x v : Fin n → ℝ)
    (i : Fin n) (hL : 0 < i.val) (hR : ¬ i.val + 1 < n) :
    microLineForce Φ K g x v i =
      (n : ℝ) * deriv Φ ((n : ℝ) * interSpacing x i hL) +
        (n : ℝ) ^ 2 * K ((n : ℝ) * interSpacing x i hL) *
          (g (v ⟨i.val - 1, by have := i.isLt; omega⟩) - g (v i)) := by
  simp [microLineForce, hL, hR]

/-- Action-reaction conservation identity: the sum of `microLineForce` across all `n` vehicles is
identically zero. -/
theorem sum_microLineForce_eq_zero {n : ℕ} (Φ K g : ℝ → ℝ) (x v : Fin n → ℝ) :
    ∑ i : Fin n, microLineForce Φ K g x v i = 0 := by
  rcases n with _ | m
  · simp
  · let edge : ℕ → ℝ := fun k ↦
      if hk : k + 1 < m + 1 then
        (m + 1 : ℕ) * deriv Φ ((m + 1 : ℕ) * interSpacing x ⟨k + 1, hk⟩ (Nat.zero_lt_succ k)) +
          ((m + 1 : ℕ) : ℝ) ^ 2 * K ((m + 1 : ℕ) *
            interSpacing x ⟨k + 1, hk⟩ (Nat.zero_lt_succ k)) *
            (g (v ⟨k, by omega⟩) - g (v ⟨k + 1, hk⟩))
      else 0
    have hterm : ∀ i : Fin (m + 1), microLineForce Φ K g x v i =
        (if 0 < i.val then edge (i.val - 1) else 0) - edge i.val := fun i ↦ by
      have hi := i.isLt; rw [microLineForce]
      by_cases hL : 0 < i.val <;> by_cases hR : i.val + 1 < m + 1
      · have hL' : i.val - 1 + 1 < m + 1 := by omega
        have hf1 : (⟨i.val - 1 + 1, hL'⟩ : Fin (m + 1)) = i := Fin.ext (by dsimp; omega)
        simp only [hL, hR, ↓reduceDIte, ↓reduceIte, edge, hL', hf1]; ring
      · have hL' : i.val - 1 + 1 < m + 1 := by omega
        have hf1 : (⟨i.val - 1 + 1, hL'⟩ : Fin (m + 1)) = i := Fin.ext (by dsimp; omega)
        simp only [hL, hR, ↓reduceDIte, ↓reduceIte, edge, hL', hf1]; ring
      · simp only [hL, hR, ↓reduceDIte, ↓reduceIte, edge]; ring
      · simp only [hL, hR, ↓reduceDIte, ↓reduceIte, edge, add_zero, sub_zero]
    simp_rw [hterm, Finset.sum_sub_distrib]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ if 0 < k then edge (k - 1) else 0) (m + 1),
      Fin.sum_univ_eq_sum_range edge (m + 1),
      Finset.sum_range_succ' (fun k ↦ if 0 < k then edge (k - 1) else 0) m,
      Finset.sum_range_succ edge m]
    simp [edge]

/-- For `0 < n`, the microscopic longitudinal forces `microLineForce Φ K g x v i` cannot all lie
in `(0, ρMax)` because their sum across `Fin n` vanishes identically. -/
theorem not_all_microLineForce_mem_Ioo_pos {n : ℕ} (hn : 0 < n) (ρMax : ℝ) (Φ K g : ℝ → ℝ)
    (x v : Fin n → ℝ) :
    ¬ ∀ i : Fin n, microLineForce Φ K g x v i ∈ Ioo 0 ρMax := by
  intro hall
  have hpos : 0 < ∑ i : Fin n, microLineForce Φ K g x v i :=
    Finset.sum_pos (fun i _ ↦ (hall i).1) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  linarith [sum_microLineForce_eq_zero Φ K g x v]

/-- Under Assumption H (`0 < L`, `lam < 2 * L`, and `deriv Φ`, `K` vanishing on `[lam, ∞)`), the
all-pairs 1D interaction sum over `j ≠ i` collapses identically to `microLineForce` on
`lineDomain n L vMax`. -/
theorem allPairsLineForce_eq_microLineForce {n : ℕ} {L lam vMax : ℝ} (hL_pos : 0 < L)
    (hlam2L : lam < 2 * L) {Φ K g : ℝ → ℝ} (hΦ_cut : ∀ d ≥ lam, deriv Φ d = 0)
    (hK_cut : ∀ d ≥ lam, K d = 0) {x v : Fin n → ℝ} (hp : (x, v) ∈ lineDomain n L vMax)
    (i : Fin n) :
    (∑ j ∈ Finset.univ.erase i,
      (-(n : ℝ) * deriv Φ ((n : ℝ) * |x i - x j|) * ((x i - x j) / |x i - x j|) +
        (n : ℝ) ^ 2 * K ((n : ℝ) * |x i - x j|) * (g (v j) - g (v i)))) =
      microLineForce Φ K g x v i := by
  have hi_lt := i.isLt
  let term : Fin n → ℝ := fun j ↦
    -(n : ℝ) * deriv Φ ((n : ℝ) * |x i - x j|) * ((x i - x j) / |x i - x j|) +
      (n : ℝ) ^ 2 * K ((n : ℝ) * |x i - x j|) * (g (v j) - g (v i))
  have hfar : ∀ j : Fin n, j ≠ i → ¬ (0 < i.val ∧ j.val = i.val - 1) →
      ¬ (i.val + 1 < n ∧ j.val = i.val + 1) → term j = 0 := fun j hij hnL hnR ↦ by
    have hj_lt := j.isLt
    have hgap2 : 2 * L < (n : ℝ) * |x i - x j| := by
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · have hdiff : (2 : ℝ) ≤ (j.val - i.val : ℕ) := by
          exact_mod_cast (by omega : 2 ≤ j.val - i.val)
        have hsc := scaled_dist_gt_of_mem_lineDomain hp hlt
        have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        rw [abs_of_pos (by nlinarith)]; nlinarith
      · exact absurd (Fin.ext heq).symm hij
      · have hdiff : (2 : ℝ) ≤ (i.val - j.val : ℕ) := by
          exact_mod_cast (by omega : 2 ≤ i.val - j.val)
        have hsc := scaled_dist_gt_of_mem_lineDomain hp hgt
        have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        rw [abs_sub_comm, abs_of_pos (by nlinarith)]; nlinarith
    have hge : lam ≤ (n : ℝ) * |x i - x j| := (hlam2L.trans hgap2).le
    simp [term, hΦ_cut _ hge, hK_cut _ hge]
  let sL : Finset (Fin n) := if hL : 0 < i.val then {⟨i.val - 1, by omega⟩} else ∅
  let sR : Finset (Fin n) := if hR : i.val + 1 < n then {⟨i.val + 1, hR⟩} else ∅
  have hdisj : Disjoint sL sR := by
    rw [Finset.disjoint_left]; intro j hjL hjR
    dsimp [sL, sR] at hjL hjR; split_ifs at hjL hjR <;> simp [Fin.ext_iff] at hjL hjR
    omega
  have hsub_u : sL ∪ sR ⊆ Finset.univ.erase i := fun j hj ↦ by
    rw [Finset.mem_erase]; refine ⟨fun hji ↦ ?_, Finset.mem_univ j⟩
    rcases Finset.mem_union.mp hj with hjL | hjR
    · dsimp [sL] at hjL; split_ifs at hjL with hL
      · simp only [Finset.mem_singleton] at hjL
        have hv := congrArg Fin.val (hjL.symm.trans hji); dsimp at hv; omega
      · simp at hjL
    · dsimp [sR] at hjR; split_ifs at hjR with hR
      · simp only [Finset.mem_singleton] at hjR
        have hv := congrArg Fin.val (hjR.symm.trans hji); dsimp at hv; omega
      · simp at hjR
  have hsum_eq : ∑ j ∈ Finset.univ.erase i, term j = ∑ j ∈ sL, term j + ∑ j ∈ sR, term j := by
    rw [← Finset.sum_union hdisj]
    refine (Finset.sum_subset hsub_u fun j hj hnot ↦ hfar j (Finset.mem_erase.mp hj).1 ?_ ?_).symm
    · rintro ⟨hL, hjv⟩; apply hnot; apply Finset.mem_union_left
      have hjeq : j = ⟨i.val - 1, by omega⟩ := Fin.ext hjv
      simp [sL, hL, hjeq]
    · rintro ⟨hR, hjv⟩; apply hnot; apply Finset.mem_union_right
      have hjeq : j = ⟨i.val + 1, hR⟩ := Fin.ext hjv
      simp [sR, hR, hjeq]
  have hsum_L : ∑ j ∈ sL, term j = if hL : 0 < i.val then
      (n : ℝ) * deriv Φ ((n : ℝ) * interSpacing x i hL) +
        (n : ℝ) ^ 2 * K ((n : ℝ) * interSpacing x i hL) *
          (g (v ⟨i.val - 1, by omega⟩) - g (v i)) else 0 := by
    dsimp [sL]; split_ifs with hL
    · rw [Finset.sum_singleton]
      have hs := interSpacing_pos_of_mem_lineDomain hL_pos.le hp i hL
      have hsub : x i - x ⟨i.val - 1, by omega⟩ = -interSpacing x i hL := by simp
      dsimp [term]; rw [hsub, abs_neg, abs_of_pos hs, neg_div, div_self hs.ne']; ring
    · simp
  have hsum_R : ∑ j ∈ sR, term j = if hR : i.val + 1 < n then
      -(n : ℝ) * deriv Φ ((n : ℝ) * interSpacing x ⟨i.val + 1, hR⟩ (Nat.zero_lt_succ i.val)) +
        (n : ℝ) ^ 2 * K ((n : ℝ) * interSpacing x ⟨i.val + 1, hR⟩ (Nat.zero_lt_succ i.val)) *
          (g (v ⟨i.val + 1, hR⟩) - g (v i)) else 0 := by
    dsimp [sR]; split_ifs with hR
    · rw [Finset.sum_singleton]
      have hs := interSpacing_pos_of_mem_lineDomain hL_pos.le hp ⟨i.val + 1, hR⟩
        (Nat.zero_lt_succ i.val)
      have hsub : x i - x ⟨i.val + 1, hR⟩ =
          interSpacing x ⟨i.val + 1, hR⟩ (Nat.zero_lt_succ i.val) := by simp
      dsimp [term]; rw [hsub, abs_of_pos hs, div_self hs.ne']; ring
    · simp
  change ∑ j ∈ Finset.univ.erase i, term j = microLineForce Φ K g x v i
  rw [hsum_eq, hsum_L, hsum_R, microLineForce]

/-- Solution predicate on `(0, ∞)` for the 1D longitudinal microscopic PRCC ODE system. -/
def IsMicroLinePRCCSol {n : ℕ} (L vMax vStar : ℝ) (Φ K f g : ℝ → ℝ)
    (x v : ℝ → Fin n → ℝ) : Prop :=
  (∀ t > 0, (x t, v t) ∈ lineDomain n L vMax) ∧
  (∀ t > 0, ∀ i : Fin n, HasDerivAt (fun τ ↦ x τ i) (v t i) t) ∧
  (∀ t > 0, ∀ i : Fin n, DifferentiableAt ℝ (fun τ ↦ v τ i) t ∧
    macroQ vMax vStar (v t i) * deriv (fun τ ↦ v τ i) t =
      -f (v t i - vStar) + microLineForce Φ K g (x t) (v t) i)

theorem isMicroLinePRCCSol_def {n : ℕ} (L vMax vStar : ℝ) (Φ K f g : ℝ → ℝ)
    (x v : ℝ → Fin n → ℝ) :
    IsMicroLinePRCCSol L vMax vStar Φ K f g x v =
      ((∀ t > 0, (x t, v t) ∈ lineDomain n L vMax) ∧
      (∀ t > 0, ∀ i : Fin n, HasDerivAt (fun τ ↦ x τ i) (v t i) t) ∧
      (∀ t > 0, ∀ i : Fin n, DifferentiableAt ℝ (fun τ ↦ v τ i) t ∧
        macroQ vMax vStar (v t i) * deriv (fun τ ↦ v τ i) t =
          -f (v t i - vStar) + microLineForce Φ K g (x t) (v t) i)) := by rfl

@[simp, grind =] theorem isMicroLinePRCCSol_iff {n : ℕ} (L vMax vStar : ℝ) (Φ K f g : ℝ → ℝ)
    (x v : ℝ → Fin n → ℝ) :
    IsMicroLinePRCCSol L vMax vStar Φ K f g x v ↔
      (∀ t > 0, (x t, v t) ∈ lineDomain n L vMax) ∧
      (∀ t > 0, ∀ i : Fin n, HasDerivAt (fun τ ↦ x τ i) (v t i) t) ∧
      (∀ t > 0, ∀ i : Fin n, DifferentiableAt ℝ (fun τ ↦ v τ i) t ∧
        macroQ vMax vStar (v t i) * deriv (fun τ ↦ v τ i) t =
          -f (v t i - vStar) + microLineForce Φ K g (x t) (v t) i) := by rfl

/-- Solution predicate on `(0, ∞)` for the 1D longitudinal microscopic NCC ODE system. -/
def IsMicroLineNCCSol {n : ℕ} (L vMax vStar γ : ℝ) (Φ K r g : ℝ → ℝ)
    (x v : ℝ → Fin n → ℝ) : Prop :=
  (∀ t > 0, (x t, v t) ∈ lineDomain n L vMax) ∧
  (∀ t > 0, ∀ i : Fin n, HasDerivAt (fun τ ↦ x τ i) (v t i) t) ∧
  (∀ t > 0, ∀ i : Fin n,
    let G_i := microLineForce Φ K g (x t) (v t) i
    HasDerivAt (fun τ ↦ v τ i)
      (-(γ + macroRelaxGain vMax vStar r G_i) * (v t i - vStar) + G_i) t)

theorem isMicroLineNCCSol_def {n : ℕ} (L vMax vStar γ : ℝ) (Φ K r g : ℝ → ℝ)
    (x v : ℝ → Fin n → ℝ) :
    IsMicroLineNCCSol L vMax vStar γ Φ K r g x v =
      ((∀ t > 0, (x t, v t) ∈ lineDomain n L vMax) ∧
      (∀ t > 0, ∀ i : Fin n, HasDerivAt (fun τ ↦ x τ i) (v t i) t) ∧
      (∀ t > 0, ∀ i : Fin n,
        let G_i := microLineForce Φ K g (x t) (v t) i
        HasDerivAt (fun τ ↦ v τ i)
          (-(γ + macroRelaxGain vMax vStar r G_i) * (v t i - vStar) + G_i) t)) := by rfl

@[simp, grind =] theorem isMicroLineNCCSol_iff {n : ℕ} (L vMax vStar γ : ℝ) (Φ K r g : ℝ → ℝ)
    (x v : ℝ → Fin n → ℝ) :
    IsMicroLineNCCSol L vMax vStar γ Φ K r g x v ↔
      (∀ t > 0, (x t, v t) ∈ lineDomain n L vMax) ∧
      (∀ t > 0, ∀ i : Fin n, HasDerivAt (fun τ ↦ x τ i) (v t i) t) ∧
      (∀ t > 0, ∀ i : Fin n,
        let G_i := microLineForce Φ K g (x t) (v t) i
        HasDerivAt (fun τ ↦ v τ i)
          (-(γ + macroRelaxGain vMax vStar r G_i) * (v t i - vStar) + G_i) t) := by rfl

end Papers.arxiv_2203_02788
