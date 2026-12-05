module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alessandro Podo and Filippo Revello, "Integer solutions to the anomaly equations for a class of
chiral gauge theories", arXiv:2205.03428 (v1), https://arxiv.org/abs/2205.03428. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2205_03428.ThreeFlavor

/-!
# General `n_f`-Flavor and Degenerate `n_f = 3` Anomaly Solutions

Formalizes the degenerate `n_f = 3` (`D_{ij} = 0`) singular cubic parametrization
(`\label{eq:cubic_sol}`, lines 306–350) and the
general `ν = n_f`-flavor parametrization (`\label{sec:gen_sol}`, eq. (388), lines 352–390) of
Podo and Revello
(`arXiv:2205.03428v1`), under standard Lean axioms:

1. **Singular cubic form and double point**: `generalCubicForm`, pencil expansion
   `generalCubicForm_line_expansion` into `generalCubicA₁` and `generalCubicA₂`, verification of
   vanishing and first partial derivatives at `Π_0 = [1 : -1 : ... : 1 : -1 : 1]`
   (`generalCubicForm_doublePoint`), and integrality `d_ν ∣ A_1` (`d_last_dvd_generalCubicA₁`).
2. **General `ν` parametrization**: raw charges (`generalRawP`, `generalRawQ`), gcd normalization
   (`generalMu`, `generalSolP`, `generalSolQ`), soundness under the Dynkin constraint
   `∑_{i=1}^{ν-1} D_{iν} (ℓ_i + m_i) = 0` (`isAnomalyCancelled_generalRaw`,
   `isAnomalyCancelled_generalSol`), algebraic characterization of the `A_1 = 0` locus
   (`generalRaw_weighted_sq_diff`, `generalSol_eq_vectorlike_of_A₁_eq_zero`,
   `generalSol_weighted_sq_diff_ne_zero`), ruling-line parametrization for `A_1 = A_2 = 0`
   (`IsGeneralRulingDir`, `generalRulingSolP`, `generalRulingSolQ`), joint completeness
   `general_param_completeness`, and standing-hypothesis non-vacuity witness
   `general_param_completeness_chiral_witness`.

## Source correspondence

- `integers.tex`, Section 3.2.2 (`\label{eq:cubic_sol}`–
  `\label{eq:sol_degenerate_3}`, lines 306–350) and Section 3.3 (`\label{sec:gen_sol}`, lines
  352–390).
- Note on source indices: in `\label{eq:As}` (line 328) and `\label{eq:As_general}` (line 382),
  the printed indices `ℓ_1^3 + m_1^3` (second summand) and `ℓ_3^3` correspond to `ℓ_2^3 + m_2^3`
  and `ℓ_ν^3` arising from substituting `L = k_1 Π_0 + k_2 Σ` into the cubic form
  (`generalCubicForm_line_expansion`).

## Formalization notes

- Eqs. (336)–(344) / (367)–(374) omit ruling lines `A_1 = A_2 = 0` through `Π_0` and do not
  recover non-constant vectorlike or `∑ d_i (p_i^2 - q_i^2) = 0` chiral solutions (see
  `Papers/arxiv_2205_03428/README.md`, `## Formalization Notes`), repaired via
  `generalRulingSolP` / `generalRulingSolQ` in `general_param_completeness`.
-/

public section

namespace Papers.arxiv_2205_03428

open scoped BigOperators

private lemma int_sign_mul_natAbs_gf (s : ℤ) : s.sign * (s.natAbs : ℤ) = s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [Int.sign_eq_neg_one_of_neg hs, Int.ofNat_natAbs_of_nonpos hs.le]; ring
  · simp
  · rw [Int.sign_eq_one_of_pos hs, Int.natAbs_of_nonneg hs.le]; ring

private lemma int_sign_sq_of_ne_zero_gf {s : ℤ} (hs : s ≠ 0) : s.sign * s.sign = 1 := by
  rcases lt_or_gt_of_ne hs with h | h
  · rw [Int.sign_eq_neg_one_of_neg h]; ring
  · rw [Int.sign_eq_one_of_pos h]; ring

private lemma finset_gcd_natAbs_dvd_gf {ι : Type*} [Fintype ι] (f : ι → ℤ) (i : ι) :
    ((Finset.univ.gcd fun j : ι ↦ (f j).natAbs : ℕ) : ℤ) ∣ f i :=
  Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ i))

private lemma gcd_rescale_recover_gf {ι : Type*} [Fintype ι] (f : ι → ℤ) (s : ℤ)
    (hs : s ≠ 0) (hf : ∃ i, f i ≠ 0) :
    let g : ℕ := Finset.univ.gcd fun j : ι ↦ (f j).natAbs
    let gs : ℕ := Finset.univ.gcd fun j : ι ↦ (s * f j).natAbs
    ∀ i : ι, (s.sign * (g : ℤ)) * ((s * f i) / (gs : ℤ)) = f i := by
  intro g gs i
  have hgs : gs = s.natAbs * g := by
    have hfun : (fun j : ι ↦ (s * f j).natAbs) = (fun j : ι ↦ s.natAbs * (f j).natAbs) := by
      ext j; exact Int.natAbs_mul s (f j)
    dsimp only [gs, g]
    rw [hfun, Finset.gcd_mul_left, normalize_eq]
  have hg_ne : g ≠ 0 := by
    rcases hf with ⟨i₀, hi₀⟩
    intro hg0
    have hd : g ∣ (f i₀).natAbs := Finset.gcd_dvd (Finset.mem_univ i₀)
    rw [hg0, zero_dvd_iff, Int.natAbs_eq_zero] at hd
    exact hi₀ hd
  have hgs_pos : (0 : ℤ) < (gs : ℤ) := by
    rw [hgs]
    exact Nat.cast_pos.mpr (Nat.mul_pos (Int.natAbs_pos.mpr hs) (Nat.pos_of_ne_zero hg_ne))
  rcases finset_gcd_natAbs_dvd_gf f i with ⟨q, hq⟩
  have hmul : s * f i = (gs : ℤ) * (s.sign * q) := by
    rw [hq, hgs, Nat.cast_mul]
    calc
      s * ((g : ℤ) * q) = (s.sign * (s.natAbs : ℤ)) * ((g : ℤ) * q) := by
        rw [int_sign_mul_natAbs_gf]
      _ = (s.natAbs : ℤ) * (g : ℤ) * (s.sign * q) := by ring
  rw [hmul, Int.mul_ediv_cancel_left _ hgs_pos.ne']
  calc
    s.sign * (g : ℤ) * (s.sign * q) = (s.sign * s.sign) * ((g : ℤ) * q) := by ring
    _ = 1 * f i := by rw [int_sign_sq_of_ne_zero_gf hs, ← hq]
    _ = f i := one_mul _

private abbrev finCast {ν : ℕ} (i : Fin (ν - 1)) : Fin ν :=
  ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le ν 1)⟩

private abbrev finLast {ν : ℕ} (hν : 0 < ν) : Fin ν :=
  ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩

private lemma sum_fin_split_last {ν : ℕ} (hν : 0 < ν) (f : Fin ν → ℤ) :
    (∑ i : Fin ν, f i) = (∑ i : Fin (ν - 1), f (finCast i)) + f (finLast hν) := by
  rcases Nat.exists_eq_succ_of_ne_zero hν.ne' with ⟨m, rfl⟩
  rw [Fin.sum_univ_castSucc]
  rfl

/-! ### Arbitrary `ν = n_f` (and degenerate `n_f = 3`) singular cubic -/

section GeneralNF

/-- Homogeneous cubic polynomial `F(p_1, q_1, ..., p_{ν-1}, q_{ν-1}, p_ν)` on `ℙℚ^{2ν-2}`
(`\label{eq:cubic_sol_nf}` / `\label{eq:cubic_sol}`) obtained by eliminating `q_ν` via the
dimension linear anomaly equation `∑_{i=1}^ν (p_i + q_i) d_i = 0`. -/
def generalCubicForm {ν : ℕ} (d : Fin ν → ℤ) (hν : 0 < ν)
    (p : Fin ν → ℤ) (q : Fin (ν - 1) → ℤ) : ℤ :=
  d (finLast hν) ^ 2 * (∑ i : Fin (ν - 1), d (finCast i) * (p (finCast i) ^ 3 + q i ^ 3)) +
    d (finLast hν) ^ 3 * p (finLast hν) ^ 3 -
    ((∑ i : Fin (ν - 1), d (finCast i) * (p (finCast i) + q i)) +
      d (finLast hν) * p (finLast hν)) ^ 3

@[simp, grind =]
theorem generalCubicForm_apply {ν : ℕ} (d : Fin ν → ℤ) (hν : 0 < ν)
    (p : Fin ν → ℤ) (q : Fin (ν - 1) → ℤ) :
    generalCubicForm d hν p q =
      d ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩ ^ 2 *
          (∑ i : Fin (ν - 1), d ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le ν 1)⟩ *
            (p ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le ν 1)⟩ ^ 3 + q i ^ 3)) +
        d ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩ ^ 3 * p ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩ ^ 3 -
        ((∑ i : Fin (ν - 1), d ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le ν 1)⟩ *
            (p ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le ν 1)⟩ + q i)) +
          d ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩ * p ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩) ^ 3 := by
  rw [generalCubicForm]

/-- Linear coefficient `A_1(ℓ, m)` (`\label{eq:As_general}` / `\label{eq:As}`) in the
intersection of `generalCubicForm` with the pencil `L = k_1 Π_0 + k_2 Σ`. -/
def generalCubicA₁ {ν : ℕ} (d : Fin ν → ℤ) (hν : 0 < ν)
    (l : Fin ν → ℤ) (m : Fin (ν - 1) → ℤ) : ℤ :=
  3 * d (finLast hν) ^ 2 *
      (∑ i : Fin (ν - 1), d (finCast i) * (l (finCast i) ^ 2 - m i ^ 2)) +
    3 * d (finLast hν) ^ 3 * l (finLast hν) ^ 2 -
    3 * d (finLast hν) *
      ((∑ i : Fin (ν - 1), d (finCast i) * (l (finCast i) + m i)) +
        d (finLast hν) * l (finLast hν)) ^ 2

@[simp, grind =]
theorem generalCubicA₁_apply {ν : ℕ} (d : Fin ν → ℤ) (hν : 0 < ν)
    (l : Fin ν → ℤ) (m : Fin (ν - 1) → ℤ) :
    generalCubicA₁ d hν l m =
      3 * d ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩ ^ 2 *
          (∑ i : Fin (ν - 1), d ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le ν 1)⟩ *
            (l ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le ν 1)⟩ ^ 2 - m i ^ 2)) +
        3 * d ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩ ^ 3 *
          l ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩ ^ 2 -
        3 * d ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩ *
          ((∑ i : Fin (ν - 1), d ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le ν 1)⟩ *
              (l ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le ν 1)⟩ + m i)) +
            d ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩ * l ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩) ^ 2 := by
  rw [generalCubicA₁]

/-- Cubic coefficient `A_2(ℓ, m)` (`\label{eq:As_general}` / `\label{eq:As}`) in the
intersection of `generalCubicForm` with the pencil `L = k_1 Π_0 + k_2 Σ`. -/
def generalCubicA₂ {ν : ℕ} (d : Fin ν → ℤ) (hν : 0 < ν)
    (l : Fin ν → ℤ) (m : Fin (ν - 1) → ℤ) : ℤ :=
  d (finLast hν) ^ 2 *
      (∑ i : Fin (ν - 1), d (finCast i) * (l (finCast i) ^ 3 + m i ^ 3)) +
    d (finLast hν) ^ 3 * l (finLast hν) ^ 3 -
    ((∑ i : Fin (ν - 1), d (finCast i) * (l (finCast i) + m i)) +
      d (finLast hν) * l (finLast hν)) ^ 3

@[simp, grind =]
theorem generalCubicA₂_apply {ν : ℕ} (d : Fin ν → ℤ) (hν : 0 < ν)
    (l : Fin ν → ℤ) (m : Fin (ν - 1) → ℤ) :
    generalCubicA₂ d hν l m =
      d ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩ ^ 2 *
          (∑ i : Fin (ν - 1), d ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le ν 1)⟩ *
            (l ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le ν 1)⟩ ^ 3 + m i ^ 3)) +
        d ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩ ^ 3 *
          l ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩ ^ 3 -
        ((∑ i : Fin (ν - 1), d ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le ν 1)⟩ *
            (l ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le ν 1)⟩ + m i)) +
          d ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩ * l ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩) ^ 3 := by
  rw [generalCubicA₂]

/-- Pencil intersection identity: substituting `L = k_1 Π_0 + k_2 Σ` into `generalCubicForm`
yields `k_2 ^ 2 * (k_1 * A_1 + k_2 * A_2)` identically. -/
theorem generalCubicForm_line_expansion {ν : ℕ} (d : Fin ν → ℤ) (hν : 0 < ν)
    (l : Fin ν → ℤ) (m : Fin (ν - 1) → ℤ) (k₁ k₂ : ℤ) :
    generalCubicForm d hν (fun i ↦ k₁ + k₂ * l i) (fun i ↦ -k₁ + k₂ * m i) =
      k₂ ^ 2 * (k₁ * generalCubicA₁ d hν l m + k₂ * generalCubicA₂ d hν l m) := by
  rw [generalCubicForm_apply, generalCubicA₁_apply, generalCubicA₂_apply]
  set S₁ := ∑ i : Fin (ν - 1), d (finCast i) * (l (finCast i) + m i)
  set S₂ := ∑ i : Fin (ν - 1), d (finCast i) * (l (finCast i) ^ 2 - m i ^ 2)
  set S₃ := ∑ i : Fin (ν - 1), d (finCast i) * (l (finCast i) ^ 3 + m i ^ 3)
  have hlin : (∑ i : Fin (ν - 1),
      d (finCast i) * (k₁ + k₂ * l (finCast i) + (-k₁ + k₂ * m i))) +
      d (finLast hν) * (k₁ + k₂ * l (finLast hν)) =
      k₁ * d (finLast hν) + k₂ * (S₁ + d (finLast hν) * l (finLast hν)) := by
    have hsum : (∑ i : Fin (ν - 1),
        d (finCast i) * (k₁ + k₂ * l (finCast i) + (-k₁ + k₂ * m i))) = k₂ * S₁ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]
    ring
  have hcub : (∑ i : Fin (ν - 1),
      d (finCast i) * ((k₁ + k₂ * l (finCast i)) ^ 3 + (-k₁ + k₂ * m i) ^ 3)) =
      3 * k₁ ^ 2 * k₂ * S₁ + 3 * k₁ * k₂ ^ 2 * S₂ + k₂ ^ 3 * S₃ := by
    have hsplit : (∑ i : Fin (ν - 1),
        d (finCast i) * ((k₁ + k₂ * l (finCast i)) ^ 3 + (-k₁ + k₂ * m i) ^ 3)) =
        ∑ i : Fin (ν - 1),
          (3 * k₁ ^ 2 * k₂ * (d (finCast i) * (l (finCast i) + m i)) +
          3 * k₁ * k₂ ^ 2 * (d (finCast i) * (l (finCast i) ^ 2 - m i ^ 2)) +
          k₂ ^ 3 * (d (finCast i) * (l (finCast i) ^ 3 + m i ^ 3))) := by
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hlin, hcub]
  ring

/-- Double-point theorem at `Π_0 = [1 : -1 : ... : 1 : -1 : 1]`: `F(Π_0) = 0` and all first
partial derivatives `∂F/∂p_i`, `∂F/∂q_i`, and `∂F/∂p_ν` vanish at `Π_0`. -/
theorem generalCubicForm_doublePoint {ν : ℕ} (d : Fin ν → ℤ) (hν : 0 < ν) :
    let last : Fin ν := ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩
    let lin₀ := (∑ i : Fin (ν - 1),
      d ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le ν 1)⟩ * ((1 : ℤ) + (-1))) + d last * 1
    generalCubicForm d hν (fun _ ↦ 1) (fun _ ↦ -1) = 0 ∧
    (∀ i : Fin (ν - 1),
      3 * d last ^ 2 * d ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le ν 1)⟩ * (1 : ℤ) ^ 2 -
        3 * d ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le ν 1)⟩ * lin₀ ^ 2 = 0) ∧
    (∀ i : Fin (ν - 1),
      3 * d last ^ 2 * d ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le ν 1)⟩ * (-1 : ℤ) ^ 2 -
        3 * d ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le ν 1)⟩ * lin₀ ^ 2 = 0) ∧
    (3 * d last ^ 3 * (1 : ℤ) ^ 2 - 3 * d last * lin₀ ^ 2 = 0) := by
  intro last lin₀
  have hlin₀ : lin₀ = d last := by
    dsimp only [lin₀]
    simp
  refine ⟨?_, fun _ ↦ by rw [hlin₀]; ring, fun _ ↦ by rw [hlin₀]; ring, by rw [hlin₀]; ring⟩
  simp

/-- Divisibility `d_ν ∣ A_1`, ensuring that `(A_1 / d_ν) * linSum` is an integer without
denominators. -/
theorem d_last_dvd_generalCubicA₁ {ν : ℕ} (d : Fin ν → ℤ) (hν : 0 < ν)
    (l : Fin ν → ℤ) (m : Fin (ν - 1) → ℤ) :
    d ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩ ∣ generalCubicA₁ d hν l m := by
  rw [generalCubicA₁_apply]
  refine ⟨3 * d (finLast hν) *
      (∑ i : Fin (ν - 1), d (finCast i) * (l (finCast i) ^ 2 - m i ^ 2)) +
    3 * d (finLast hν) ^ 2 * l (finLast hν) ^ 2 -
    3 * ((∑ i : Fin (ν - 1), d (finCast i) * (l (finCast i) + m i)) +
      d (finLast hν) * l (finLast hν)) ^ 2, ?_⟩
  ring

/-- Raw integer charge `\tilde{p}_i = A_2 - A_1 \ell_i`. -/
def generalRawP {ν : ℕ} (d : Fin ν → ℤ) (hν : 0 < ν)
    (l : Fin ν → ℤ) (m : Fin (ν - 1) → ℤ) (i : Fin ν) : ℤ :=
  generalCubicA₂ d hν l m - generalCubicA₁ d hν l m * l i

@[simp, grind =]
theorem generalRawP_apply {ν : ℕ} (d : Fin ν → ℤ) (hν : 0 < ν)
    (l : Fin ν → ℤ) (m : Fin (ν - 1) → ℤ) (i : Fin ν) :
    generalRawP d hν l m i = generalCubicA₂ d hν l m - generalCubicA₁ d hν l m * l i := by
  rw [generalRawP]

/-- Raw integer charge `\tilde{q}_i`: `-A_2 - A_1 m_i` for
`i < ν - 1` and `-A_2 + (A_1 / d_ν) (∑_{j=1}^{ν-1} d_j (\ell_j + m_j) + d_ν \ell_ν)` for
`i = ν - 1`. -/
def generalRawQ {ν : ℕ} (d : Fin ν → ℤ) (hν : 0 < ν)
    (l : Fin ν → ℤ) (m : Fin (ν - 1) → ℤ) (i : Fin ν) : ℤ :=
  if h : i.1 < ν - 1 then
    -generalCubicA₂ d hν l m - generalCubicA₁ d hν l m * m ⟨i.1, h⟩
  else
    -generalCubicA₂ d hν l m +
      (generalCubicA₁ d hν l m / d (finLast hν)) *
        ((∑ j : Fin (ν - 1), d (finCast j) * (l (finCast j) + m j)) +
          d (finLast hν) * l (finLast hν))

@[simp, grind =]
theorem generalRawQ_apply {ν : ℕ} (d : Fin ν → ℤ) (hν : 0 < ν)
    (l : Fin ν → ℤ) (m : Fin (ν - 1) → ℤ) (i : Fin ν) :
    generalRawQ d hν l m i =
      if h : i.1 < ν - 1 then
        -generalCubicA₂ d hν l m - generalCubicA₁ d hν l m * m ⟨i.1, h⟩
      else
        -generalCubicA₂ d hν l m +
          (generalCubicA₁ d hν l m / d ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩) *
            ((∑ j : Fin (ν - 1),
                d ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le ν 1)⟩ *
                  (l ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le ν 1)⟩ + m j)) +
              d ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩ *
                l ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩) := by
  rw [generalRawQ]

/-- Normalization constant `μ_ν = gcd(\tilde{p}_1, ..., \tilde{p}_ν, \tilde{q}_1, ...,
\tilde{q}_ν)`. -/
def generalMu {ν : ℕ} (d : Fin ν → ℤ) (hν : 0 < ν)
    (l : Fin ν → ℤ) (m : Fin (ν - 1) → ℤ) : ℤ :=
  ((Nat.gcd
      (Finset.univ.gcd fun i : Fin ν ↦ (generalRawP d hν l m i).natAbs)
      (Finset.univ.gcd fun i : Fin ν ↦ (generalRawQ d hν l m i).natAbs) : ℕ) : ℤ)

@[simp, grind =]
theorem generalMu_apply {ν : ℕ} (d : Fin ν → ℤ) (hν : 0 < ν)
    (l : Fin ν → ℤ) (m : Fin (ν - 1) → ℤ) :
    generalMu d hν l m =
      ((Nat.gcd
          (Finset.univ.gcd fun i : Fin ν ↦ (generalRawP d hν l m i).natAbs)
          (Finset.univ.gcd fun i : Fin ν ↦ (generalRawQ d hν l m i).natAbs) : ℕ) : ℤ) := by
  rw [generalMu]

/-- Nonnegativity of the general `ν`-flavor gcd normalization constant `generalMu`. -/
theorem generalMu_nonneg {ν : ℕ} (d : Fin ν → ℤ) (hν : 0 < ν)
    (l : Fin ν → ℤ) (m : Fin (ν - 1) → ℤ) :
    0 ≤ generalMu d hν l m := by
  rw [generalMu_apply]
  exact Nat.cast_nonneg _

/-- Divisibility of each raw charge `generalRawP` by `generalMu`. -/
theorem generalMu_dvd_generalRawP {ν : ℕ} (d : Fin ν → ℤ) (hν : 0 < ν)
    (l : Fin ν → ℤ) (m : Fin (ν - 1) → ℤ) (i : Fin ν) :
    generalMu d hν l m ∣ generalRawP d hν l m i := by
  rw [generalMu_apply]
  exact dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _))
    (finset_gcd_natAbs_dvd_gf (generalRawP d hν l m) i)

/-- Divisibility of each raw charge `generalRawQ` by `generalMu`. -/
theorem generalMu_dvd_generalRawQ {ν : ℕ} (d : Fin ν → ℤ) (hν : 0 < ν)
    (l : Fin ν → ℤ) (m : Fin (ν - 1) → ℤ) (i : Fin ν) :
    generalMu d hν l m ∣ generalRawQ d hν l m i := by
  rw [generalMu_apply]
  exact dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _))
    (finset_gcd_natAbs_dvd_gf (generalRawQ d hν l m) i)

/-- Gcd-normalized integer charge `p_i = (n / μ_ν) \tilde{p}_i`. -/
def generalSolP {ν : ℕ} (d : Fin ν → ℤ) (hν : 0 < ν)
    (l : Fin ν → ℤ) (m : Fin (ν - 1) → ℤ) (n : ℤ) (i : Fin ν) : ℤ :=
  n * (generalRawP d hν l m i / generalMu d hν l m)

@[simp, grind =]
theorem generalSolP_apply {ν : ℕ} (d : Fin ν → ℤ) (hν : 0 < ν)
    (l : Fin ν → ℤ) (m : Fin (ν - 1) → ℤ) (n : ℤ) (i : Fin ν) :
    generalSolP d hν l m n i = n * (generalRawP d hν l m i / generalMu d hν l m) := by
  rw [generalSolP]

/-- Gcd-normalized integer charge `q_i = (n / μ_ν) \tilde{q}_i`. -/
def generalSolQ {ν : ℕ} (d : Fin ν → ℤ) (hν : 0 < ν)
    (l : Fin ν → ℤ) (m : Fin (ν - 1) → ℤ) (n : ℤ) (i : Fin ν) : ℤ :=
  n * (generalRawQ d hν l m i / generalMu d hν l m)

@[simp, grind =]
theorem generalSolQ_apply {ν : ℕ} (d : Fin ν → ℤ) (hν : 0 < ν)
    (l : Fin ν → ℤ) (m : Fin (ν - 1) → ℤ) (n : ℤ) (i : Fin ν) :
    generalSolQ d hν l m n i = n * (generalRawQ d hν l m i / generalMu d hν l m) := by
  rw [generalSolQ]

private lemma generalRaw_sum_lin {ν : ℕ} (d : Fin ν → ℤ) (hν : 0 < ν)
    (l : Fin ν → ℤ) (m : Fin (ν - 1) → ℤ) :
    (∀ i : Fin (ν - 1),
      generalRawP d hν l m (finCast i) + generalRawQ d hν l m (finCast i) =
        -generalCubicA₁ d hν l m * (l (finCast i) + m i)) ∧
    generalRawP d hν l m (finLast hν) + generalRawQ d hν l m (finLast hν) =
      (generalCubicA₁ d hν l m / d (finLast hν)) *
        (∑ i : Fin (ν - 1), d (finCast i) * (l (finCast i) + m i)) := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [generalRawP_apply, generalRawQ_apply]
    split_ifs with h
    · ring
    · exact absurd i.2 h
  · have hdiv : d (finLast hν) * (generalCubicA₁ d hν l m / d (finLast hν)) =
        generalCubicA₁ d hν l m :=
      Int.mul_ediv_cancel' (d_last_dvd_generalCubicA₁ d hν l m)
    rw [generalRawP_apply, generalRawQ_apply]
    split_ifs with h
    · exact absurd h (lt_irrefl _)
    · set S₁ := ∑ j : Fin (ν - 1), d (finCast j) * (l (finCast j) + m j)
      calc
        generalCubicA₂ d hν l m - generalCubicA₁ d hν l m * l (finLast hν) +
            (-generalCubicA₂ d hν l m +
              generalCubicA₁ d hν l m / d (finLast hν) *
                (S₁ + d (finLast hν) * l (finLast hν))) =
          generalCubicA₁ d hν l m / d (finLast hν) * S₁ +
            (d (finLast hν) * (generalCubicA₁ d hν l m / d (finLast hν)) -
              generalCubicA₁ d hν l m) * l (finLast hν) := by ring
        _ = _ := by rw [hdiv, sub_self, zero_mul, add_zero]

/-- Soundness of the raw general-`ν` parametrization (`generalRawP`, `generalRawQ`): whenever
`d_ν ≠ 0` and the Dynkin constraint
`∑_{i=1}^{ν-1} D_{iν} (\ell_i + m_i) = 0` holds, the raw charges satisfy
`IsAnomalyCancelled`. -/
theorem isAnomalyCancelled_generalRaw {ν : ℕ} (d T : Fin ν → ℤ) (hν : 0 < ν)
    (hd_last : d ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩ ≠ 0)
    (l : Fin ν → ℤ) (m : Fin (ν - 1) → ℤ)
    (hDynkin : ∑ i : Fin (ν - 1),
      dynkinDet (d ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le ν 1)⟩)
        (T ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le ν 1)⟩)
        (d ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩)
        (T ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩) *
        (l ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le ν 1)⟩ + m i) = 0) :
    IsAnomalyCancelled d T (generalRawP d hν l m) (generalRawQ d hν l m) := by
  set A₁ := generalCubicA₁ d hν l m
  set A₂ := generalCubicA₂ d hν l m
  have hdiv : d (finLast hν) * (A₁ / d (finLast hν)) = A₁ :=
    Int.mul_ediv_cancel' (d_last_dvd_generalCubicA₁ d hν l m)
  rcases generalRaw_sum_lin d hν l m with ⟨hsum_i, hsum_last⟩
  have heq2 : ∑ i : Fin ν, (generalRawP d hν l m i + generalRawQ d hν l m i) * d i = 0 := by
    rw [sum_fin_split_last hν]
    have hfront : (∑ i : Fin (ν - 1),
        (generalRawP d hν l m (finCast i) + generalRawQ d hν l m (finCast i)) *
          d (finCast i)) =
        -A₁ * (∑ i : Fin (ν - 1), d (finCast i) * (l (finCast i) + m i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsum_i i]
      ring
    rw [hfront, hsum_last]
    set S₁ := ∑ i : Fin (ν - 1), d (finCast i) * (l (finCast i) + m i)
    calc
      -A₁ * S₁ + (A₁ / d (finLast hν) * S₁) * d (finLast hν) =
          (d (finLast hν) * (A₁ / d (finLast hν)) - A₁) * S₁ := by ring
      _ = 0 := by rw [hdiv, sub_self, zero_mul]
  have heq1 : ∑ i : Fin ν, (generalRawP d hν l m i + generalRawQ d hν l m i) * T i = 0 := by
    apply mul_right_injective₀ hd_last
    dsimp only
    rw [mul_zero, sum_fin_split_last hν, mul_add]
    have hfront : d (finLast hν) * (∑ i : Fin (ν - 1),
        (generalRawP d hν l m (finCast i) + generalRawQ d hν l m (finCast i)) *
          T (finCast i)) =
        ∑ i : Fin (ν - 1), -A₁ * (d (finLast hν) * T (finCast i)) *
          (l (finCast i) + m i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsum_i i]
      ring
    have hback : d (finLast hν) *
        ((generalRawP d hν l m (finLast hν) + generalRawQ d hν l m (finLast hν)) *
          T (finLast hν)) =
        ∑ i : Fin (ν - 1), A₁ * (d (finCast i) * T (finLast hν)) *
          (l (finCast i) + m i) := by
      rw [hsum_last]
      calc
        _ = (d (finLast hν) * (A₁ / d (finLast hν)) * T (finLast hν)) *
              (∑ i : Fin (ν - 1), d (finCast i) * (l (finCast i) + m i)) := by ring
        _ = (A₁ * T (finLast hν)) *
              (∑ i : Fin (ν - 1), d (finCast i) * (l (finCast i) + m i)) := by rw [hdiv]
        _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hfront, hback, ← Finset.sum_add_distrib]
    have hterm : (∑ i : Fin (ν - 1),
        (-A₁ * (d (finLast hν) * T (finCast i)) * (l (finCast i) + m i) +
          A₁ * (d (finCast i) * T (finLast hν)) * (l (finCast i) + m i))) =
        A₁ * (∑ i : Fin (ν - 1),
          dynkinDet (d (finCast i)) (T (finCast i)) (d (finLast hν)) (T (finLast hν)) *
            (l (finCast i) + m i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [dynkinDet_apply]
      ring
    rw [hterm, hDynkin, mul_zero]
  have heq3 : ∑ i : Fin ν, (generalRawP d hν l m i ^ 3 + generalRawQ d hν l m i ^ 3) * d i = 0 := by
    apply mul_right_injective₀ (pow_ne_zero 2 hd_last)
    dsimp only
    rw [mul_zero]
    let q_init : Fin (ν - 1) → ℤ := fun i ↦ generalRawQ d hν l m (finCast i)
    have hlin_last : (∑ i : Fin (ν - 1),
        d (finCast i) * (generalRawP d hν l m (finCast i) + q_init i)) +
        d (finLast hν) * generalRawP d hν l m (finLast hν) =
        -d (finLast hν) * generalRawQ d hν l m (finLast hν) := by
      have heq2' := heq2
      rw [sum_fin_split_last hν] at heq2'
      linarith [show (∑ i : Fin (ν - 1),
          (generalRawP d hν l m (finCast i) + generalRawQ d hν l m (finCast i)) *
            d (finCast i)) =
          (∑ i : Fin (ν - 1),
            d (finCast i) * (generalRawP d hν l m (finCast i) + q_init i)) from
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _]
    have hcub_eq : d (finLast hν) ^ 2 *
        (∑ i : Fin ν, (generalRawP d hν l m i ^ 3 + generalRawQ d hν l m i ^ 3) * d i) =
        generalCubicForm d hν (generalRawP d hν l m) q_init := by
      rw [sum_fin_split_last hν, generalCubicForm_apply, hlin_last]
      have hcomm : (∑ i : Fin (ν - 1),
          (generalRawP d hν l m (finCast i) ^ 3 + generalRawQ d hν l m (finCast i) ^ 3) *
            d (finCast i)) =
          (∑ i : Fin (ν - 1),
            d (finCast i) * (generalRawP d hν l m (finCast i) ^ 3 + q_init i ^ 3)) :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [hcomm]
      ring
    have hp_line : generalRawP d hν l m = fun i ↦ A₂ + (-A₁) * l i := by
      ext i
      rw [generalRawP_apply]
      dsimp only [A₁, A₂]
      ring
    have hq_line : q_init = fun i ↦ -A₂ + (-A₁) * m i := by
      ext i
      dsimp only [q_init]
      rw [generalRawQ_apply]
      dsimp only [A₁, A₂]
      split_ifs with h
      · ring
      · exact absurd i.2 h
    rw [hcub_eq, hp_line, hq_line, generalCubicForm_line_expansion]
    dsimp only [A₁, A₂]
    ring
  rw [isAnomalyCancelled_def]
  exact ⟨heq1, heq2, heq3⟩

/-- Soundness of the gcd-normalized general-`ν` parametrization (`generalSolP`, `generalSolQ`):
whenever `d_ν ≠ 0` and `∑_{i=1}^{ν-1} D_{iν} (\ell_i + m_i) = 0`,
the normalized charges satisfy `IsAnomalyCancelled` for every `n : ℤ`. -/
theorem isAnomalyCancelled_generalSol {ν : ℕ} (d T : Fin ν → ℤ) (hν : 0 < ν)
    (hd_last : d ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩ ≠ 0)
    (l : Fin ν → ℤ) (m : Fin (ν - 1) → ℤ) (n : ℤ)
    (hDynkin : ∑ i : Fin (ν - 1),
      dynkinDet (d ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le ν 1)⟩)
        (T ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le ν 1)⟩)
        (d ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩)
        (T ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩) *
        (l ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le ν 1)⟩ + m i) = 0) :
    IsAnomalyCancelled d T (generalSolP d hν l m n) (generalSolQ d hν l m n) := by
  have hraw := isAnomalyCancelled_generalRaw d T hν hd_last l m hDynkin
  set μ := generalMu d hν l m
  by_cases hμ : μ = 0
  · apply isAnomalyCancelled_of_vectorlike
    intro i
    rw [generalSolP_apply, generalSolQ_apply]
    change n * (generalRawP d hν l m i / μ) + n * (generalRawQ d hν l m i / μ) = 0
    rw [hμ, Int.ediv_zero, Int.ediv_zero, mul_zero, add_zero]
  · have hres := isAnomalyCancelled_smul
      (isAnomalyCancelled_ediv hraw hμ
        (generalMu_dvd_generalRawP d hν l m) (generalMu_dvd_generalRawQ d hν l m)) n
    have heqP : (fun i : Fin ν ↦ n * (generalRawP d hν l m i / μ)) = generalSolP d hν l m n := by
      ext i; rw [generalSolP_apply]
    have heqQ : (fun i : Fin ν ↦ n * (generalRawQ d hν l m i / μ)) = generalSolQ d hν l m n := by
      ext i; rw [generalSolQ_apply]
    rwa [heqP, heqQ] at hres

private lemma general_solution_coeffs {ν : ℕ} (d T p q : Fin ν → ℤ) (hν : 0 < ν)
    (hsol : IsAnomalyCancelled d T p q) :
    let m : Fin (ν - 1) → ℤ := fun i ↦ q (finCast i)
    (∑ i : Fin (ν - 1),
      dynkinDet (d (finCast i)) (T (finCast i)) (d (finLast hν)) (T (finLast hν)) *
        (p (finCast i) + m i) = 0) ∧
    generalCubicA₂ d hν p m = 0 ∧
    generalCubicA₁ d hν p m = 3 * d (finLast hν) ^ 2 * (∑ i : Fin ν, d i * (p i ^ 2 - q i ^ 2)) ∧
    (∀ i : Fin ν, generalRawP d hν p m i = -generalCubicA₁ d hν p m * p i) ∧
    (∀ i : Fin ν, generalRawQ d hν p m i = -generalCubicA₁ d hν p m * q i) := by
  intro m
  rw [isAnomalyCancelled_def] at hsol
  rcases hsol with ⟨h1, h2, h3⟩
  have h1s := h1
  have h2s := h2
  have h3s := h3
  rw [sum_fin_split_last hν] at h1s h2s h3s
  have hDynkin : ∑ i : Fin (ν - 1),
      dynkinDet (d (finCast i)) (T (finCast i)) (d (finLast hν)) (T (finLast hν)) *
        (p (finCast i) + m i) = 0 := by
    have h1m : (∑ i : Fin (ν - 1),
          (p (finCast i) + q (finCast i)) * T (finCast i) * d (finLast hν)) +
        (p (finLast hν) + q (finLast hν)) * T (finLast hν) * d (finLast hν) = 0 := by
      have := congrArg (· * d (finLast hν)) h1s
      simpa only [add_mul, Finset.sum_mul, zero_mul] using this
    have h2m : (∑ i : Fin (ν - 1),
          (p (finCast i) + q (finCast i)) * d (finCast i) * T (finLast hν)) +
        (p (finLast hν) + q (finLast hν)) * d (finLast hν) * T (finLast hν) = 0 := by
      have := congrArg (· * T (finLast hν)) h2s
      simpa only [add_mul, Finset.sum_mul, zero_mul] using this
    have hsub : (∑ i : Fin (ν - 1),
          (p (finCast i) + q (finCast i)) * d (finCast i) * T (finLast hν)) -
        (∑ i : Fin (ν - 1),
          (p (finCast i) + q (finCast i)) * T (finCast i) * d (finLast hν)) =
        ∑ i : Fin (ν - 1),
          dynkinDet (d (finCast i)) (T (finCast i)) (d (finLast hν)) (T (finLast hν)) *
            (p (finCast i) + m i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [m]
      rw [dynkinDet_apply]
      ring
    linarith [h1m, h2m, hsub]
  have hlinSum : (∑ i : Fin (ν - 1), d (finCast i) * (p (finCast i) + m i)) +
      d (finLast hν) * p (finLast hν) = -d (finLast hν) * q (finLast hν) := by
    have hcomm : (∑ i : Fin (ν - 1), d (finCast i) * (p (finCast i) + m i)) =
        ∑ i : Fin (ν - 1), (p (finCast i) + q (finCast i)) * d (finCast i) :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hcomm]
    linarith
  have hA2 : generalCubicA₂ d hν p m = 0 := by
    rw [generalCubicA₂_apply, hlinSum]
    have hcomm : (∑ i : Fin (ν - 1), d (finCast i) * (p (finCast i) ^ 3 + m i ^ 3)) =
        ∑ i : Fin (ν - 1), (p (finCast i) ^ 3 + q (finCast i) ^ 3) * d (finCast i) :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hcomm]
    have h3s' : (∑ i : Fin (ν - 1), (p (finCast i) ^ 3 + q (finCast i) ^ 3) * d (finCast i)) =
        -(p (finLast hν) ^ 3 + q (finLast hν) ^ 3) * d (finLast hν) := by linarith
    rw [h3s']
    ring
  have hA1 : generalCubicA₁ d hν p m =
      3 * d (finLast hν) ^ 2 * (∑ i : Fin ν, d i * (p i ^ 2 - q i ^ 2)) := by
    rw [generalCubicA₁_apply, hlinSum, sum_fin_split_last hν]
    dsimp only [m]
    ring
  have hdiv : d (finLast hν) * (generalCubicA₁ d hν p m / d (finLast hν)) =
      generalCubicA₁ d hν p m :=
    Int.mul_ediv_cancel' (d_last_dvd_generalCubicA₁ d hν p m)
  refine ⟨hDynkin, hA2, hA1, fun i ↦ by rw [generalRawP_apply, hA2]; ring, fun i ↦ ?_⟩
  rw [generalRawQ_apply]
  split_ifs with hi
  · rw [hA2]
    dsimp only [m]
    ring
  · rw [hA2, hlinSum]
    have hilast : i = finLast hν := by
      ext
      have hi_lt : i.1 < ν := i.2
      dsimp only [finLast]
      omega
    rw [hilast]
    calc
      -0 + generalCubicA₁ d hν p m / d (finLast hν) * (-d (finLast hν) * q (finLast hν)) =
          -(d (finLast hν) * (generalCubicA₁ d hν p m / d (finLast hν))) *
            q (finLast hν) := by ring
      _ = -generalCubicA₁ d hν p m * q (finLast hν) := by rw [hdiv]

/-- Vectorlike solutions `q_i = -p_i` lie in the tangent cone `A_1 = 0` of the double point
`Π_0`. -/
theorem generalCubicA₁_eq_zero_of_vectorlike {ν : ℕ} (d : Fin ν → ℤ) (hν : 0 < ν)
    (p q : Fin ν → ℤ) (hvl : ∀ i, p i + q i = 0) :
    generalCubicA₁ d hν p (fun i ↦ q ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le ν 1)⟩) = 0 := by
  rw [generalCubicA₁_apply]
  have h1 : (∑ i : Fin (ν - 1), d (finCast i) * (p (finCast i) + q (finCast i))) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hvl _, mul_zero]
  have h2 : (∑ i : Fin (ν - 1), d (finCast i) * (p (finCast i) ^ 2 - q (finCast i) ^ 2)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hq : q (finCast i) = -p (finCast i) := eq_neg_of_add_eq_zero_right (hvl _)
    rw [hq]
    ring
  rw [h1, h2]
  ring

/-- Polynomial identity `3 d_ν^2 ∑_{i=1}^ν d_i (\tilde{p}_i^2 - \tilde{q}_i^2) = A_1^3` for the
raw general-`ν` parametrization (`\label{eq:sol_general}` / `\label{eq:sol_degenerate_3}`). -/
theorem generalRaw_weighted_sq_diff {ν : ℕ} (d : Fin ν → ℤ) (hν : 0 < ν)
    (l : Fin ν → ℤ) (m : Fin (ν - 1) → ℤ) :
    3 * d ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩ ^ 2 *
        (∑ i : Fin ν, d i * (generalRawP d hν l m i ^ 2 - generalRawQ d hν l m i ^ 2)) =
      generalCubicA₁ d hν l m ^ 3 := by
  set dν := d (finLast hν)
  set A₁ := generalCubicA₁ d hν l m
  set A₂ := generalCubicA₂ d hν l m
  set S₁ := ∑ i : Fin (ν - 1), d (finCast i) * (l (finCast i) + m i)
  set S₂ := ∑ i : Fin (ν - 1), d (finCast i) * (l (finCast i) ^ 2 - m i ^ 2)
  set L := S₁ + dν * l (finLast hν)
  have hdiv : dν * (A₁ / dν) = A₁ := Int.mul_ediv_cancel' (d_last_dvd_generalCubicA₁ d hν l m)
  have hfront : (∑ i : Fin (ν - 1), d (finCast i) *
      (generalRawP d hν l m (finCast i) ^ 2 - generalRawQ d hν l m (finCast i) ^ 2)) =
      -2 * A₁ * A₂ * S₁ + A₁ ^ 2 * S₂ := by
    have hterm : ∀ i : Fin (ν - 1),
        d (finCast i) *
          (generalRawP d hν l m (finCast i) ^ 2 - generalRawQ d hν l m (finCast i) ^ 2) =
        -2 * A₁ * A₂ * (d (finCast i) * (l (finCast i) + m i)) +
          A₁ ^ 2 * (d (finCast i) * (l (finCast i) ^ 2 - m i ^ 2)) := by
      intro i
      rw [generalRawP_apply, generalRawQ_apply]
      split_ifs with h
      · dsimp only [A₁, A₂]; ring
      · exact absurd i.2 h
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    dsimp only [S₁, S₂]
  have hlast_q : dν * generalRawQ d hν l m (finLast hν) = -dν * A₂ + A₁ * L := by
    rw [generalRawQ_apply]
    split_ifs with h
    · exact absurd h (lt_irrefl _)
    · dsimp only [dν, A₁, A₂, L, S₁]
      calc
        d (finLast hν) * (-generalCubicA₂ d hν l m +
            generalCubicA₁ d hν l m / d (finLast hν) *
              ((∑ j : Fin (ν - 1), d (finCast j) * (l (finCast j) + m j)) +
                d (finLast hν) * l (finLast hν)))
          = -d (finLast hν) * generalCubicA₂ d hν l m +
              (d (finLast hν) * (generalCubicA₁ d hν l m / d (finLast hν))) *
                ((∑ j : Fin (ν - 1), d (finCast j) * (l (finCast j) + m j)) +
                  d (finLast hν) * l (finLast hν)) := by ring
        _ = -d (finLast hν) * generalCubicA₂ d hν l m +
              generalCubicA₁ d hν l m *
                ((∑ j : Fin (ν - 1), d (finCast j) * (l (finCast j) + m j)) +
                  d (finLast hν) * l (finLast hν)) := by rw [hdiv]
  have hlast_p : generalRawP d hν l m (finLast hν) = A₂ - A₁ * l (finLast hν) := by
    rw [generalRawP_apply]
  have hlast_sq : 3 * dν ^ 2 * (dν *
      (generalRawP d hν l m (finLast hν) ^ 2 - generalRawQ d hν l m (finLast hν) ^ 2)) =
      6 * dν ^ 2 * A₁ * A₂ * S₁ + A₁ ^ 2 * (3 * dν ^ 3 * l (finLast hν) ^ 2 - 3 * dν * L ^ 2) := by
    have hcalc : 3 * dν ^ 2 * (dν *
        (generalRawP d hν l m (finLast hν) ^ 2 - generalRawQ d hν l m (finLast hν) ^ 2)) =
        3 * dν ^ 3 * generalRawP d hν l m (finLast hν) ^ 2 -
          3 * dν * (dν * generalRawQ d hν l m (finLast hν)) ^ 2 := by ring
    rw [hcalc, hlast_p, hlast_q]
    dsimp only [L]
    ring
  have hA1_expr : A₁ = 3 * dν ^ 2 * S₂ + 3 * dν ^ 3 * l (finLast hν) ^ 2 - 3 * dν * L ^ 2 := by
    rw [show A₁ = generalCubicA₁ d hν l m from rfl, generalCubicA₁_apply]
  rw [sum_fin_split_last hν, mul_add]
  change 3 * dν ^ 2 * (∑ i : Fin (ν - 1), d (finCast i) *
      (generalRawP d hν l m (finCast i) ^ 2 - generalRawQ d hν l m (finCast i) ^ 2)) +
      3 * dν ^ 2 * (dν *
        (generalRawP d hν l m (finLast hν) ^ 2 - generalRawQ d hν l m (finLast hν) ^ 2)) = A₁ ^ 3
  rw [hfront, hlast_sq]
  calc
    3 * dν ^ 2 * (-2 * A₁ * A₂ * S₁ + A₁ ^ 2 * S₂) +
        (6 * dν ^ 2 * A₁ * A₂ * S₁ + A₁ ^ 2 * (3 * dν ^ 3 * l (finLast hν) ^ 2 - 3 * dν * L ^ 2))
      = A₁ ^ 2 * (3 * dν ^ 2 * S₂ + 3 * dν ^ 3 * l (finLast hν) ^ 2 - 3 * dν * L ^ 2) := by ring
    _ = A₁ ^ 2 * A₁ := by rw [← hA1_expr]
    _ = A₁ ^ 3 := by ring

/-- When `A_1 = 0`, `generalSolP` and `generalSolQ` reduce to a constant vectorlike assignment
`p_i = -q_i = p_j` (a multiple of `Π_0`), so non-constant vectorlike solutions are not recovered
by `generalSolP` / `generalSolQ`. -/
theorem generalSol_eq_vectorlike_of_A₁_eq_zero {ν : ℕ} (d : Fin ν → ℤ) (hν : 0 < ν)
    (l : Fin ν → ℤ) (m : Fin (ν - 1) → ℤ) (n : ℤ)
    (hA1 : generalCubicA₁ d hν l m = 0) :
    ∀ i j : Fin ν,
      generalSolP d hν l m n i + generalSolQ d hν l m n i = 0 ∧
      generalSolP d hν l m n i = generalSolP d hν l m n j := by
  have hrawP : ∀ i : Fin ν, generalRawP d hν l m i = generalCubicA₂ d hν l m := fun i ↦ by
    rw [generalRawP_apply, hA1, zero_mul, sub_zero]
  have hrawQ : ∀ i : Fin ν, generalRawQ d hν l m i = -generalCubicA₂ d hν l m := fun i ↦ by
    rw [generalRawQ_apply, hA1, Int.zero_ediv, zero_mul]
    split_ifs <;> ring
  intro i j
  rw [generalSolP_apply, generalSolQ_apply, hrawP i, hrawQ i, generalSolP_apply, hrawP j]
  refine ⟨?_, rfl⟩
  rw [Int.neg_ediv_of_dvd (by rw [← hrawP i]; exact generalMu_dvd_generalRawP d hν l m i)]
  ring

/-- Every non-vectorlike or non-constant solution `(p, q)` with `∑ d_i (p_i^2 - q_i^2) = 0`
cannot be produced by `generalSolP` / `generalSolQ` for any `(l, m, n)`. -/
theorem generalSol_weighted_sq_diff_ne_zero {ν : ℕ} (d p q : Fin ν → ℤ) (hν : 0 < ν)
    (hsq : ∑ i : Fin ν, d i * (p i ^ 2 - q i ^ 2) = 0)
    (hne : ∃ i j : Fin ν, p i + q i ≠ 0 ∨ p i ≠ p j) :
    ¬ ∃ l m n, generalSolP d hν l m n = p ∧ generalSolQ d hν l m n = q := by
  rintro ⟨l, m, n, rfl, rfl⟩
  by_cases hA1 : generalCubicA₁ d hν l m = 0
  · rcases hne with ⟨i, j, h⟩
    have hvl := generalSol_eq_vectorlike_of_A₁_eq_zero d hν l m n hA1 i j
    exact h.elim (fun h1 ↦ h1 hvl.1) (fun h2 ↦ h2 hvl.2)
  · have hn : n ≠ 0 := by
      intro hn0
      subst hn0
      rcases hne with ⟨i, j, h⟩
      simp [generalSolP_apply, generalSolQ_apply] at h
    set μ := generalMu d hν l m
    have hμ : μ ≠ 0 := by
      intro hμ0
      rcases hne with ⟨i, j, h⟩
      have hp0 : ∀ k : Fin ν, generalSolP d hν l m n k = 0 := fun k ↦ by
        rw [generalSolP_apply]
        change n * (generalRawP d hν l m k / μ) = 0
        rw [hμ0, Int.ediv_zero, mul_zero]
      have hq0 : ∀ k : Fin ν, generalSolQ d hν l m n k = 0 := fun k ↦ by
        rw [generalSolQ_apply]
        change n * (generalRawQ d hν l m k / μ) = 0
        rw [hμ0, Int.ediv_zero, mul_zero]
      exact h.elim (fun h1 ↦ h1 (by rw [hp0, hq0, add_zero])) (fun h2 ↦ h2 (by rw [hp0, hp0]))
    have hmulP : ∀ i : Fin ν, μ * generalSolP d hν l m n i = n * generalRawP d hν l m i := by
      intro i
      rw [generalSolP_apply]
      have hdvd := generalMu_dvd_generalRawP d hν l m i
      calc
        μ * (n * (generalRawP d hν l m i / μ))
          = n * (μ * (generalRawP d hν l m i / μ)) := by ring
        _ = n * generalRawP d hν l m i := by rw [Int.mul_ediv_cancel' hdvd]
    have hmulQ : ∀ i : Fin ν, μ * generalSolQ d hν l m n i = n * generalRawQ d hν l m i := by
      intro i
      rw [generalSolQ_apply]
      have hdvd := generalMu_dvd_generalRawQ d hν l m i
      calc
        μ * (n * (generalRawQ d hν l m i / μ))
          = n * (μ * (generalRawQ d hν l m i / μ)) := by ring
        _ = n * generalRawQ d hν l m i := by rw [Int.mul_ediv_cancel' hdvd]
    have hsum_scaled : μ ^ 2 * (∑ i : Fin ν,
        d i * (generalSolP d hν l m n i ^ 2 - generalSolQ d hν l m n i ^ 2)) =
        n ^ 2 * (∑ i : Fin ν, d i * (generalRawP d hν l m i ^ 2 - generalRawQ d hν l m i ^ 2)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc
        μ ^ 2 * (d i * (generalSolP d hν l m n i ^ 2 - generalSolQ d hν l m n i ^ 2))
          = d i * ((μ * generalSolP d hν l m n i) ^ 2 - (μ * generalSolQ d hν l m n i) ^ 2) := by
            ring
        _ = d i * ((n * generalRawP d hν l m i) ^ 2 - (n * generalRawQ d hν l m i) ^ 2) := by
            rw [hmulP i, hmulQ i]
        _ = n ^ 2 * (d i * (generalRawP d hν l m i ^ 2 - generalRawQ d hν l m i ^ 2)) := by
            ring
    have hA1_cube : n ^ 2 * generalCubicA₁ d hν l m ^ 3 = 0 := by
      calc
        n ^ 2 * generalCubicA₁ d hν l m ^ 3
          = n ^ 2 * (3 * d (finLast hν) ^ 2 * ∑ i : Fin ν,
              d i * (generalRawP d hν l m i ^ 2 - generalRawQ d hν l m i ^ 2)) := by
            rw [generalRaw_weighted_sq_diff]
        _ = 3 * d (finLast hν) ^ 2 * (n ^ 2 * ∑ i : Fin ν,
              d i * (generalRawP d hν l m i ^ 2 - generalRawQ d hν l m i ^ 2)) := by ring
        _ = 3 * d (finLast hν) ^ 2 * (μ ^ 2 * ∑ i : Fin ν,
              d i * (generalSolP d hν l m n i ^ 2 - generalSolQ d hν l m n i ^ 2)) := by
            rw [hsum_scaled]
        _ = 0 := by rw [hsq, mul_zero, mul_zero]
    exact mul_ne_zero (pow_ne_zero 2 hn) (pow_ne_zero 3 hA1) hA1_cube

/-- Ruling-line condition `A_1 = 0 ∧ A_2 = 0` for the line `L = k_1 Π_0 + k_2 Σ` to lie
completely on the singular cubic `generalCubicForm = 0`. -/
def IsGeneralRulingDir {ν : ℕ} (d : Fin ν → ℤ) (hν : 0 < ν)
    (l : Fin ν → ℤ) (m : Fin (ν - 1) → ℤ) : Prop :=
  generalCubicA₁ d hν l m = 0 ∧ generalCubicA₂ d hν l m = 0

@[simp, grind =]
theorem isGeneralRulingDir_iff {ν : ℕ} (d : Fin ν → ℤ) (hν : 0 < ν)
    (l : Fin ν → ℤ) (m : Fin (ν - 1) → ℤ) :
    IsGeneralRulingDir d hν l m ↔
      generalCubicA₁ d hν l m = 0 ∧ generalCubicA₂ d hν l m = 0 :=
  Iff.rfl

/-- Raw ruling-line charge `\tilde{p}_i = d_ν (k_1 + k_2 \ell_i)` along `L = k_1 Π_0 + k_2 Σ`
when `A_1 = A_2 = 0`. -/
def generalRulingRawP {ν : ℕ} (d : Fin ν → ℤ) (hν : 0 < ν)
    (l : Fin ν → ℤ) (k₁ k₂ : ℤ) (i : Fin ν) : ℤ :=
  d (finLast hν) * (k₁ + k₂ * l i)

@[simp, grind =]
theorem generalRulingRawP_apply {ν : ℕ} (d : Fin ν → ℤ) (hν : 0 < ν)
    (l : Fin ν → ℤ) (k₁ k₂ : ℤ) (i : Fin ν) :
    generalRulingRawP d hν l k₁ k₂ i =
      d ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩ * (k₁ + k₂ * l i) := by
  rw [generalRulingRawP]

/-- Raw ruling-line charge `\tilde{q}_i` along `L = k_1 Π_0 + k_2 Σ` when `A_1 = A_2 = 0`. -/
def generalRulingRawQ {ν : ℕ} (d : Fin ν → ℤ) (hν : 0 < ν)
    (l : Fin ν → ℤ) (m : Fin (ν - 1) → ℤ) (k₁ k₂ : ℤ) (i : Fin ν) : ℤ :=
  if h : i.1 < ν - 1 then
    d (finLast hν) * (-k₁ + k₂ * m ⟨i.1, h⟩)
  else
    -(k₁ * d (finLast hν) +
      k₂ * ((∑ j : Fin (ν - 1), d (finCast j) * (l (finCast j) + m j)) +
        d (finLast hν) * l (finLast hν)))

@[simp, grind =]
theorem generalRulingRawQ_apply {ν : ℕ} (d : Fin ν → ℤ) (hν : 0 < ν)
    (l : Fin ν → ℤ) (m : Fin (ν - 1) → ℤ) (k₁ k₂ : ℤ) (i : Fin ν) :
    generalRulingRawQ d hν l m k₁ k₂ i =
      if h : i.1 < ν - 1 then
        d ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩ * (-k₁ + k₂ * m ⟨i.1, h⟩)
      else
        -(k₁ * d ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩ +
          k₂ * ((∑ j : Fin (ν - 1),
              d ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le ν 1)⟩ *
                (l ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le ν 1)⟩ + m j)) +
            d ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩ * l ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩)) := by
  rw [generalRulingRawQ]

/-- Normalization constant `gcd` for the ruling-line charges `generalRulingRawP/Q`. -/
def generalRulingMu {ν : ℕ} (d : Fin ν → ℤ) (hν : 0 < ν)
    (l : Fin ν → ℤ) (m : Fin (ν - 1) → ℤ) (k₁ k₂ : ℤ) : ℤ :=
  ((Nat.gcd
      (Finset.univ.gcd fun i : Fin ν ↦ (generalRulingRawP d hν l k₁ k₂ i).natAbs)
      (Finset.univ.gcd fun i : Fin ν ↦ (generalRulingRawQ d hν l m k₁ k₂ i).natAbs) : ℕ) : ℤ)

@[simp, grind =]
theorem generalRulingMu_apply {ν : ℕ} (d : Fin ν → ℤ) (hν : 0 < ν)
    (l : Fin ν → ℤ) (m : Fin (ν - 1) → ℤ) (k₁ k₂ : ℤ) :
    generalRulingMu d hν l m k₁ k₂ =
      ((Nat.gcd
          (Finset.univ.gcd fun i : Fin ν ↦ (generalRulingRawP d hν l k₁ k₂ i).natAbs)
          (Finset.univ.gcd fun i : Fin ν ↦ (generalRulingRawQ d hν l m k₁ k₂ i).natAbs) :
          ℕ) : ℤ) := by
  rw [generalRulingMu]

/-- Divisibility of each raw ruling-line charge `generalRulingRawP` by `generalRulingMu`. -/
theorem generalRulingMu_dvd_generalRulingRawP {ν : ℕ} (d : Fin ν → ℤ) (hν : 0 < ν)
    (l : Fin ν → ℤ) (m : Fin (ν - 1) → ℤ) (k₁ k₂ : ℤ) (i : Fin ν) :
    generalRulingMu d hν l m k₁ k₂ ∣ generalRulingRawP d hν l k₁ k₂ i := by
  rw [generalRulingMu_apply]
  exact dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _))
    (finset_gcd_natAbs_dvd_gf (generalRulingRawP d hν l k₁ k₂) i)

/-- Divisibility of each raw ruling-line charge `generalRulingRawQ` by `generalRulingMu`. -/
theorem generalRulingMu_dvd_generalRulingRawQ {ν : ℕ} (d : Fin ν → ℤ) (hν : 0 < ν)
    (l : Fin ν → ℤ) (m : Fin (ν - 1) → ℤ) (k₁ k₂ : ℤ) (i : Fin ν) :
    generalRulingMu d hν l m k₁ k₂ ∣ generalRulingRawQ d hν l m k₁ k₂ i := by
  rw [generalRulingMu_apply]
  exact dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _))
    (finset_gcd_natAbs_dvd_gf (generalRulingRawQ d hν l m k₁ k₂) i)

/-- Gcd-normalized ruling-line integer charge `p_i` along `L = k_1 Π_0 + k_2 Σ`. -/
def generalRulingSolP {ν : ℕ} (d : Fin ν → ℤ) (hν : 0 < ν)
    (l : Fin ν → ℤ) (m : Fin (ν - 1) → ℤ) (k₁ k₂ n : ℤ) (i : Fin ν) : ℤ :=
  n * (generalRulingRawP d hν l k₁ k₂ i / generalRulingMu d hν l m k₁ k₂)

@[simp, grind =]
theorem generalRulingSolP_apply {ν : ℕ} (d : Fin ν → ℤ) (hν : 0 < ν)
    (l : Fin ν → ℤ) (m : Fin (ν - 1) → ℤ) (k₁ k₂ n : ℤ) (i : Fin ν) :
    generalRulingSolP d hν l m k₁ k₂ n i =
      n * (generalRulingRawP d hν l k₁ k₂ i / generalRulingMu d hν l m k₁ k₂) := by
  rw [generalRulingSolP]

/-- Gcd-normalized ruling-line integer charge `q_i` along `L = k_1 Π_0 + k_2 Σ`. -/
def generalRulingSolQ {ν : ℕ} (d : Fin ν → ℤ) (hν : 0 < ν)
    (l : Fin ν → ℤ) (m : Fin (ν - 1) → ℤ) (k₁ k₂ n : ℤ) (i : Fin ν) : ℤ :=
  n * (generalRulingRawQ d hν l m k₁ k₂ i / generalRulingMu d hν l m k₁ k₂)

@[simp, grind =]
theorem generalRulingSolQ_apply {ν : ℕ} (d : Fin ν → ℤ) (hν : 0 < ν)
    (l : Fin ν → ℤ) (m : Fin (ν - 1) → ℤ) (k₁ k₂ n : ℤ) (i : Fin ν) :
    generalRulingSolQ d hν l m k₁ k₂ n i =
      n * (generalRulingRawQ d hν l m k₁ k₂ i / generalRulingMu d hν l m k₁ k₂) := by
  rw [generalRulingSolQ]

/-- Soundness of the raw ruling-line parametrization (`generalRulingRawP/Q`) whenever
`IsGeneralRulingDir d hν l m`, `d_ν ≠ 0`, and the Dynkin constraint holds. -/
theorem isAnomalyCancelled_generalRulingRaw {ν : ℕ} (d T : Fin ν → ℤ) (hν : 0 < ν)
    (hd_last : d ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩ ≠ 0)
    (l : Fin ν → ℤ) (m : Fin (ν - 1) → ℤ) (k₁ k₂ : ℤ)
    (hDynkin : ∑ i : Fin (ν - 1),
      dynkinDet (d ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le ν 1)⟩)
        (T ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le ν 1)⟩)
        (d ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩)
        (T ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩) *
        (l ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le ν 1)⟩ + m i) = 0)
    (hrul : IsGeneralRulingDir d hν l m) :
    IsAnomalyCancelled d T (generalRulingRawP d hν l k₁ k₂)
      (generalRulingRawQ d hν l m k₁ k₂) := by
  set dν := d (finLast hν)
  set S₁ := ∑ i : Fin (ν - 1), d (finCast i) * (l (finCast i) + m i)
  have hsum_i : ∀ i : Fin (ν - 1),
      generalRulingRawP d hν l k₁ k₂ (finCast i) +
        generalRulingRawQ d hν l m k₁ k₂ (finCast i) =
        dν * k₂ * (l (finCast i) + m i) := fun i ↦ by
    rw [generalRulingRawP_apply, generalRulingRawQ_apply]
    split_ifs with h
    · dsimp only [dν]; ring
    · exact absurd i.2 h
  have hsum_last :
      generalRulingRawP d hν l k₁ k₂ (finLast hν) +
        generalRulingRawQ d hν l m k₁ k₂ (finLast hν) = -k₂ * S₁ := by
    rw [generalRulingRawP_apply, generalRulingRawQ_apply]
    split_ifs with h
    · exact absurd h (lt_irrefl _)
    · dsimp only [dν, S₁]; ring
  have heq2 : ∑ i : Fin ν,
      (generalRulingRawP d hν l k₁ k₂ i + generalRulingRawQ d hν l m k₁ k₂ i) * d i = 0 := by
    rw [sum_fin_split_last hν]
    have hfront : (∑ i : Fin (ν - 1),
        (generalRulingRawP d hν l k₁ k₂ (finCast i) +
          generalRulingRawQ d hν l m k₁ k₂ (finCast i)) * d (finCast i)) = dν * k₂ * S₁ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsum_i i]; ring
    rw [hfront, hsum_last]
    dsimp only [dν]; ring
  have heq1 : ∑ i : Fin ν,
      (generalRulingRawP d hν l k₁ k₂ i + generalRulingRawQ d hν l m k₁ k₂ i) * T i = 0 := by
    apply mul_right_injective₀ hd_last
    dsimp only
    rw [mul_zero, sum_fin_split_last hν, mul_add]
    have hfront : dν * (∑ i : Fin (ν - 1),
        (generalRulingRawP d hν l k₁ k₂ (finCast i) +
          generalRulingRawQ d hν l m k₁ k₂ (finCast i)) * T (finCast i)) =
        ∑ i : Fin (ν - 1), dν * k₂ * (dν * T (finCast i)) * (l (finCast i) + m i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsum_i i]; ring
    have hback : dν * ((generalRulingRawP d hν l k₁ k₂ (finLast hν) +
          generalRulingRawQ d hν l m k₁ k₂ (finLast hν)) * T (finLast hν)) =
        ∑ i : Fin (ν - 1), -dν * k₂ * (d (finCast i) * T (finLast hν)) *
          (l (finCast i) + m i) := by
      rw [hsum_last]
      calc
        dν * (-k₂ * S₁ * T (finLast hν)) = (-dν * k₂ * T (finLast hν)) * S₁ := by ring
        _ = ∑ i : Fin (ν - 1),
              (-dν * k₂ * T (finLast hν)) * (d (finCast i) * (l (finCast i) + m i)) := by
            rw [Finset.mul_sum]
        _ = _ := Finset.sum_congr rfl fun i _ ↦ by ring
    change dν * (∑ i : Fin (ν - 1), _) + dν * (_ * T (finLast hν)) = 0
    rw [hfront, hback, ← Finset.sum_add_distrib]
    have hterm : (∑ i : Fin (ν - 1),
        (dν * k₂ * (dν * T (finCast i)) * (l (finCast i) + m i) +
          -dν * k₂ * (d (finCast i) * T (finLast hν)) * (l (finCast i) + m i))) =
        (-dν * k₂) * ∑ i : Fin (ν - 1),
          dynkinDet (d (finCast i)) (T (finCast i)) dν (T (finLast hν)) *
            (l (finCast i) + m i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [dynkinDet_apply]; ring
    rw [hterm, hDynkin, mul_zero]
  have heq3 : ∑ i : Fin ν,
      (generalRulingRawP d hν l k₁ k₂ i ^ 3 +
        generalRulingRawQ d hν l m k₁ k₂ i ^ 3) * d i = 0 := by
    apply mul_right_injective₀ (pow_ne_zero 2 hd_last)
    dsimp only
    rw [mul_zero]
    let q_init : Fin (ν - 1) → ℤ := fun i ↦ generalRulingRawQ d hν l m k₁ k₂ (finCast i)
    have hlin_last : (∑ i : Fin (ν - 1),
        d (finCast i) * (generalRulingRawP d hν l k₁ k₂ (finCast i) + q_init i)) +
        dν * generalRulingRawP d hν l k₁ k₂ (finLast hν) =
        -dν * generalRulingRawQ d hν l m k₁ k₂ (finLast hν) := by
      have heq2' := heq2
      rw [sum_fin_split_last hν] at heq2'
      linarith [show (∑ i : Fin (ν - 1),
          (generalRulingRawP d hν l k₁ k₂ (finCast i) +
            generalRulingRawQ d hν l m k₁ k₂ (finCast i)) * d (finCast i)) =
          (∑ i : Fin (ν - 1),
            d (finCast i) * (generalRulingRawP d hν l k₁ k₂ (finCast i) + q_init i)) from
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _]
    have hcub_eq : dν ^ 2 * (∑ i : Fin ν,
        (generalRulingRawP d hν l k₁ k₂ i ^ 3 +
          generalRulingRawQ d hν l m k₁ k₂ i ^ 3) * d i) =
        generalCubicForm d hν (generalRulingRawP d hν l k₁ k₂) q_init := by
      rw [sum_fin_split_last hν, generalCubicForm_apply, hlin_last]
      have hcomm : (∑ i : Fin (ν - 1),
          (generalRulingRawP d hν l k₁ k₂ (finCast i) ^ 3 +
            generalRulingRawQ d hν l m k₁ k₂ (finCast i) ^ 3) * d (finCast i)) =
          (∑ i : Fin (ν - 1),
            d (finCast i) * (generalRulingRawP d hν l k₁ k₂ (finCast i) ^ 3 + q_init i ^ 3)) :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [hcomm]
      dsimp only [dν]; ring
    have hhom : generalCubicForm d hν (generalRulingRawP d hν l k₁ k₂) q_init =
        dν ^ 3 * generalCubicForm d hν (fun i ↦ k₁ + k₂ * l i) (fun i ↦ -k₁ + k₂ * m i) := by
      rw [generalCubicForm_apply, generalCubicForm_apply]
      have hp_eq : ∀ i : Fin ν, generalRulingRawP d hν l k₁ k₂ i = dν * (k₁ + k₂ * l i) :=
        fun i ↦ by rw [generalRulingRawP_apply]
      have hq_eq : ∀ i : Fin (ν - 1), q_init i = dν * (-k₁ + k₂ * m i) := fun i ↦ by
        dsimp only [q_init]
        rw [generalRulingRawQ_apply]
        split_ifs with h
        · rfl
        · exact absurd i.2 h
      have h1 : (∑ i : Fin (ν - 1),
          d (finCast i) * (generalRulingRawP d hν l k₁ k₂ (finCast i) ^ 3 + q_init i ^ 3)) =
          dν ^ 3 * ∑ i : Fin (ν - 1),
            d (finCast i) * ((k₁ + k₂ * l (finCast i)) ^ 3 + (-k₁ + k₂ * m i) ^ 3) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hp_eq (finCast i), hq_eq i]; ring
      have h2 : (∑ i : Fin (ν - 1),
          d (finCast i) * (generalRulingRawP d hν l k₁ k₂ (finCast i) + q_init i)) +
          d (finLast hν) * generalRulingRawP d hν l k₁ k₂ (finLast hν) =
          dν * ((∑ i : Fin (ν - 1),
            d (finCast i) * (k₁ + k₂ * l (finCast i) + (-k₁ + k₂ * m i))) +
            d (finLast hν) * (k₁ + k₂ * l (finLast hν))) := by
        rw [mul_add, Finset.mul_sum, hp_eq (finLast hν)]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hp_eq (finCast i), hq_eq i]; ring
      rw [h1, h2, hp_eq (finLast hν)]
      dsimp only [dν]; ring
    rw [isGeneralRulingDir_iff] at hrul
    rw [hcub_eq, hhom, generalCubicForm_line_expansion, hrul.1, hrul.2]
    ring
  rw [isAnomalyCancelled_def]
  exact ⟨heq1, heq2, heq3⟩

/-- Soundness of the gcd-normalized ruling-line parametrization (`generalRulingSolP/Q`). -/
theorem isAnomalyCancelled_generalRulingSol {ν : ℕ} (d T : Fin ν → ℤ) (hν : 0 < ν)
    (hd_last : d ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩ ≠ 0)
    (l : Fin ν → ℤ) (m : Fin (ν - 1) → ℤ) (k₁ k₂ n : ℤ)
    (hDynkin : ∑ i : Fin (ν - 1),
      dynkinDet (d ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le ν 1)⟩)
        (T ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le ν 1)⟩)
        (d ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩)
        (T ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩) *
        (l ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le ν 1)⟩ + m i) = 0)
    (hrul : IsGeneralRulingDir d hν l m) :
    IsAnomalyCancelled d T (generalRulingSolP d hν l m k₁ k₂ n)
      (generalRulingSolQ d hν l m k₁ k₂ n) := by
  have hraw := isAnomalyCancelled_generalRulingRaw d T hν hd_last l m k₁ k₂ hDynkin hrul
  set μ := generalRulingMu d hν l m k₁ k₂
  by_cases hμ : μ = 0
  · apply isAnomalyCancelled_of_vectorlike
    intro i
    rw [generalRulingSolP_apply, generalRulingSolQ_apply]
    change n * (generalRulingRawP d hν l k₁ k₂ i / μ) +
      n * (generalRulingRawQ d hν l m k₁ k₂ i / μ) = 0
    rw [hμ, Int.ediv_zero, Int.ediv_zero, mul_zero, add_zero]
  · have hres := isAnomalyCancelled_smul
      (isAnomalyCancelled_ediv hraw hμ
        (generalRulingMu_dvd_generalRulingRawP d hν l m k₁ k₂)
        (generalRulingMu_dvd_generalRulingRawQ d hν l m k₁ k₂)) n
    have heqP : (fun i : Fin ν ↦ n * (generalRulingRawP d hν l k₁ k₂ i / μ)) =
        generalRulingSolP d hν l m k₁ k₂ n := by
      ext i; rw [generalRulingSolP_apply]
    have heqQ : (fun i : Fin ν ↦ n * (generalRulingRawQ d hν l m k₁ k₂ i / μ)) =
        generalRulingSolQ d hν l m k₁ k₂ n := by
      ext i; rw [generalRulingSolQ_apply]
    rwa [heqP, heqQ] at hres

/-- Completeness of the general `ν = n_f` parametrization: for `ν ≥ 2` and
`d_ν ≠ 0`, every solution `(p, q)` of `IsAnomalyCancelled d T p q` satisfies the Dynkin
constraint `∑_{i=1}^{ν-1} D_{iν} (\ell_i + m_i) = 0` for `ℓ_i = p_i`, `m_i = q_i`, `ℓ_ν = p_ν`,
and either lies on the secant branch `A_1 ≠ 0` (`generalSolP` / `generalSolQ`) or lies on a
ruling line `A_1 = A_2 = 0` (`IsGeneralRulingDir`, recovered by `generalRulingSolP` /
`generalRulingSolQ`). -/
theorem general_param_completeness {ν : ℕ} (d T p q : Fin ν → ℤ) (hν2 : 2 ≤ ν)
    (hd_last : d ⟨ν - 1, Nat.sub_lt (Nat.zero_lt_of_lt hν2) Nat.one_pos⟩ ≠ 0)
    (hsol : IsAnomalyCancelled d T p q) :
    let hν : 0 < ν := Nat.zero_lt_of_lt hν2
    let m : Fin (ν - 1) → ℤ := fun i ↦ q ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le ν 1)⟩
    (∑ i : Fin (ν - 1),
      dynkinDet (d ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le ν 1)⟩)
        (T ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le ν 1)⟩)
        (d ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩)
        (T ⟨ν - 1, Nat.sub_lt hν Nat.one_pos⟩) *
        (p ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le ν 1)⟩ + m i) = 0) ∧
    ((generalCubicA₁ d hν p m ≠ 0 ∧
        ∃ n : ℤ, generalSolP d hν p m n = p ∧ generalSolQ d hν p m n = q) ∨
      (IsGeneralRulingDir d hν p m ∧
        ∃ k₁ k₂ n : ℤ,
          generalRulingSolP d hν p m k₁ k₂ n = p ∧
          generalRulingSolQ d hν p m k₁ k₂ n = q)) := by
  intro hν m
  rcases general_solution_coeffs d T p q hν hsol with
    ⟨hDynkin, hA2, hA1_eq, hrawP, hrawQ⟩
  refine ⟨hDynkin, ?_⟩
  by_cases hA1 : generalCubicA₁ d hν p m = 0
  · right
    refine ⟨⟨hA1, hA2⟩, ?_⟩
    set s := d (finLast hν)
    have hrawP_rul : ∀ i : Fin ν, generalRulingRawP d hν p 0 1 i = s * p i := fun i ↦ by
      rw [generalRulingRawP_apply]; dsimp only [s]; ring
    have hlinSum : (∑ j : Fin (ν - 1), d (finCast j) * (p (finCast j) + m j)) +
        d (finLast hν) * p (finLast hν) = -d (finLast hν) * q (finLast hν) := by
      have h2 := (isAnomalyCancelled_def d T p q).mp hsol |>.2.1
      rw [sum_fin_split_last hν] at h2
      have hcomm : (∑ j : Fin (ν - 1), d (finCast j) * (p (finCast j) + m j)) =
          ∑ j : Fin (ν - 1), (p (finCast j) + q (finCast j)) * d (finCast j) :=
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hcomm]
      linarith
    have hrawQ_rul : ∀ i : Fin ν, generalRulingRawQ d hν p m 0 1 i = s * q i := fun i ↦ by
      rw [generalRulingRawQ_apply]
      split_ifs with h
      · dsimp only [s, m]; ring
      · have hilast : i = finLast hν := by
          ext; have hi_lt : i.1 < ν := i.2; dsimp only [finLast]; omega
        rw [hilast, zero_mul, zero_add, one_mul, hlinSum]
        dsimp only [s]; ring
    let f : Fin ν ⊕ Fin ν → ℤ := Sum.elim p q
    by_cases hf : ∃ x : Fin ν ⊕ Fin ν, f x ≠ 0
    · have hrec := gcd_rescale_recover_gf f s hd_last hf
      set g : ℕ := Finset.univ.gcd fun x : Fin ν ⊕ Fin ν ↦ (f x).natAbs
      set gs : ℕ := Finset.univ.gcd fun x : Fin ν ⊕ Fin ν ↦ (s * f x).natAbs
      have hgs_eq : (gs : ℤ) = generalRulingMu d hν p m 0 1 := by
        rw [generalRulingMu_apply]
        congr 1
        dsimp only [gs, f]
        apply Nat.dvd_antisymm
        · refine Nat.dvd_gcd (Finset.dvd_gcd fun i _ ↦ ?_) (Finset.dvd_gcd fun i _ ↦ ?_)
          · rw [hrawP_rul i]; exact Finset.gcd_dvd (Finset.mem_univ (Sum.inl i))
          · rw [hrawQ_rul i]; exact Finset.gcd_dvd (Finset.mem_univ (Sum.inr i))
        · refine Finset.dvd_gcd fun x _ ↦ ?_
          rcases x with i | i
          · dsimp only [Sum.elim_inl]; rw [← hrawP_rul i]
            exact dvd_trans (Nat.gcd_dvd_left _ _) (Finset.gcd_dvd (Finset.mem_univ i))
          · dsimp only [Sum.elim_inr]; rw [← hrawQ_rul i]
            exact dvd_trans (Nat.gcd_dvd_right _ _) (Finset.gcd_dvd (Finset.mem_univ i))
      refine ⟨0, 1, s.sign * (g : ℤ), ?_, ?_⟩
      · ext i
        have hi := hrec (Sum.inl i)
        dsimp only [f, Sum.elim_inl] at hi
        rw [← hrawP_rul i, hgs_eq] at hi
        rw [generalRulingSolP_apply]
        exact hi
      · ext i
        have hi := hrec (Sum.inr i)
        dsimp only [f, Sum.elim_inr] at hi
        rw [← hrawQ_rul i, hgs_eq] at hi
        rw [generalRulingSolQ_apply]
        exact hi
    · push Not at hf
      refine ⟨0, 1, 0, ?_, ?_⟩
      · ext i
        have hi : p i = 0 := hf (Sum.inl i)
        rw [generalRulingSolP_apply, zero_mul, hi]
      · ext i
        have hi : q i = 0 := hf (Sum.inr i)
        rw [generalRulingSolQ_apply, zero_mul, hi]
  · left
    refine ⟨hA1, ?_⟩
    set s := -generalCubicA₁ d hν p m
    have hs : s ≠ 0 := neg_ne_zero.mpr hA1
    let f : Fin ν ⊕ Fin ν → ℤ := Sum.elim p q
    have hf : ∃ x : Fin ν ⊕ Fin ν, f x ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hA1
      rw [hA1_eq]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ ?_)
      have hpi : p i = 0 := hall (Sum.inl i)
      have hqi : q i = 0 := hall (Sum.inr i)
      rw [hpi, hqi]
      ring
    have hrec := gcd_rescale_recover_gf f s hs hf
    set g : ℕ := Finset.univ.gcd fun x : Fin ν ⊕ Fin ν ↦ (f x).natAbs
    set gs : ℕ := Finset.univ.gcd fun x : Fin ν ⊕ Fin ν ↦ (s * f x).natAbs
    have hgs_eq : (gs : ℤ) = generalMu d hν p m := by
      rw [generalMu_apply]
      congr 1
      dsimp only [gs, f]
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd (Finset.dvd_gcd fun i _ ↦ ?_) (Finset.dvd_gcd fun i _ ↦ ?_)
        · rw [hrawP i]
          exact Finset.gcd_dvd (Finset.mem_univ (Sum.inl i))
        · rw [hrawQ i]
          exact Finset.gcd_dvd (Finset.mem_univ (Sum.inr i))
      · refine Finset.dvd_gcd fun x _ ↦ ?_
        rcases x with i | i
        · dsimp only [Sum.elim_inl]
          rw [← hrawP i]
          exact dvd_trans (Nat.gcd_dvd_left _ _) (Finset.gcd_dvd (Finset.mem_univ i))
        · dsimp only [Sum.elim_inr]
          rw [← hrawQ i]
          exact dvd_trans (Nat.gcd_dvd_right _ _) (Finset.gcd_dvd (Finset.mem_univ i))
    refine ⟨s.sign * (g : ℤ), ?_, ?_⟩
    · ext i
      have hi := hrec (Sum.inl i)
      dsimp only [f, Sum.elim_inl] at hi
      rw [← hrawP i, hgs_eq] at hi
      rw [generalSolP_apply]
      exact hi
    · ext i
      have hi := hrec (Sum.inr i)
      dsimp only [f, Sum.elim_inr] at hi
      rw [← hrawQ i, hgs_eq] at hi
      rw [generalSolQ_apply]
      exact hi

/-- Standing-hypothesis non-vacuity witness for `general_param_completeness` on the non-degenerate
`ν = 4` `SU(5)` model `(1, 5̄, 10, 15)` (`d = ![1, 5, 10, 15]`, `T = ![0, 1, 3, 7]`) with chiral
anomaly-cancelled charges `p = ![-21, -9, 11, -1]` and `q = ![1, 1, 1, -3]` (`p_i + q_i ≠ 0` for
all `i`, `generalCubicA₁ ≠ 0`, recovered on the secant branch at `n = -1`). -/
theorem general_param_completeness_chiral_witness :
    let d : Fin 4 → ℤ := ![1, 5, 10, 15]
    let T : Fin 4 → ℤ := ![0, 1, 3, 7]
    let p : Fin 4 → ℤ := ![-21, -9, 11, -1]
    let q : Fin 4 → ℤ := ![1, 1, 1, -3]
    let m : Fin 3 → ℤ := fun i ↦ q ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le 4 1)⟩
    (∀ i : Fin 4, 0 < d i) ∧
      (∀ i j : Fin 4, i ≠ j → dynkinDet (d i) (T i) (d j) (T j) ≠ 0) ∧
      (∀ i : Fin 4, p i + q i ≠ 0) ∧
      IsAnomalyCancelled d T p q ∧
      generalCubicA₁ d (by omega : 0 < 4) p m ≠ 0 ∧
      (∑ i : Fin 3,
        dynkinDet (d ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le 4 1)⟩)
          (T ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le 4 1)⟩)
          (d ⟨3, by omega⟩) (T ⟨3, by omega⟩) *
          (p ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le 4 1)⟩ + m i) = 0) ∧
      (∃ n : ℤ,
        generalSolP d (by omega : 0 < 4) p m n = p ∧
        generalSolQ d (by omega : 0 < 4) p m n = q) ∧
      generalSolP d (by omega : 0 < 4) p m (-1) = p ∧
      generalSolQ d (by omega : 0 < 4) p m (-1) = q := by
  intro d T p q m
  have hd_pos : ∀ i : Fin 4, 0 < d i := fun i ↦ by fin_cases i <;> decide
  have hD_ne : ∀ i j : Fin 4, i ≠ j → dynkinDet (d i) (T i) (d j) (T j) ≠ 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [d, T, dynkinDet_apply]
  have hchiral : ∀ i : Fin 4, p i + q i ≠ 0 := fun i ↦ by fin_cases i <;> decide
  have hcan : IsAnomalyCancelled d T p q := by
    rw [isAnomalyCancelled_def]
    refine ⟨?_, ?_, ?_⟩ <;> simp [Fin.sum_univ_four, d, T, p, q]
  have hA1 : generalCubicA₁ d (by omega : 0 < 4) p m ≠ 0 := by
    rw [generalCubicA₁_apply]
    simp [Fin.sum_univ_three, d, p, q, m]
  have hcomp := general_param_completeness d T p q (by omega) (by decide) hcan
  have hsec : ∃ n : ℤ,
      generalSolP d (by omega : 0 < 4) p m n = p ∧
      generalSolQ d (by omega : 0 < 4) p m n = q := by
    rcases hcomp.2 with ⟨_, hn⟩ | ⟨hrul, _⟩
    · exact hn
    · exact absurd hrul.1 hA1
  have hP : generalSolP d (by omega : 0 < 4) p m (-1) = p := by
    ext i
    fin_cases i <;>
      (simp only [generalSolP_apply, generalRawP_apply, generalRawQ_apply, generalCubicA₁_apply,
         generalCubicA₂_apply, generalMu_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
         Fin.isValue, Int.reduceNeg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
         d, p, q, m]
       decide)
  have hQ : generalSolQ d (by omega : 0 < 4) p m (-1) = q := by
    ext i
    fin_cases i <;>
      (simp only [generalSolQ_apply, generalRawP_apply, generalRawQ_apply, generalCubicA₁_apply,
         generalCubicA₂_apply, generalMu_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
         Fin.isValue, Int.reduceNeg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
         d, p, q, m]
       decide)
  exact ⟨hd_pos, hD_ne, hchiral, hcan, hA1, hcomp.1, hsec, hP, hQ⟩

end GeneralNF

end Papers.arxiv_2205_03428
