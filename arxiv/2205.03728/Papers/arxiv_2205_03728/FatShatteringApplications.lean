module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Changlong Wu, Mohsen Heidari, Ananth Grama, and Wojciech Szpankowski,
"Precise Regret Bounds for Log-loss via a Truncated Bayesian Algorithm",
arXiv:2205.03728 (v1, 2022), https://arxiv.org/abs/2205.03728.
Original paper copyright (c) 2022 Changlong Wu, Mohsen Heidari, Ananth Grama, and
Wojciech Szpankowski, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2205_03728.FatShattering
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Fat-Shattering Regret Bounds and Example 2 (`arXiv:2205.03728v1`, Section 3 Part 3)

Formalizes polynomial and polylogarithmic-quadratic regret upper bounds from sequential
fat-shattering numbers (Remark, lines 1036–1038) and the full unconditional
dimension-independent regret upper bound for the Euclidean absolute-inner-product class
$\mathcal{H}_{\mathrm{abs}}(d) = \{\mathbf{x} \mapsto |\langle \mathbf{w}, \mathbf{x} \rangle| :
\mathbf{w} \in \mathcal{B}_2^d(1)\}$ (Example 2 `\label{ex2}`, lines 1019–1034) from Section 3 of
Changlong Wu, Mohsen Heidari, Ananth Grama, and Wojciech Szpankowski,
*"Precise Regret Bounds for Log-loss via a Truncated Bayesian Algorithm"* (`arXiv:2205.03728v1`).

## Main declarations

- **Regret upper bounds via sequential fat-shattering (Remark)**:
  `Papers.«arxiv-2205.03728».fatShattering_poly_seqRegret_le`,
  `Papers.«arxiv-2205.03728».fatShattering_polylog_seqRegret_le`.
- **Dimension-independent fat-shattering & regret bound for Example 2 (`\label{ex2}`)**:
  `Papers.«arxiv-2205.03728».absLinearClass`,
  `Papers.«arxiv-2205.03728».absLinearClass_def`,
  `Papers.«arxiv-2205.03728».absLinearClass_mem_Icc`,
  `Papers.«arxiv-2205.03728».seqFatShatteringNumber_linear_le`,
  `Papers.«arxiv-2205.03728».card_globalCover_ge_two_pow_of_isFatShattered`,
  `Papers.«arxiv-2205.03728».seqFatShatteringNumber_absLinear_le`,
  `Papers.«arxiv-2205.03728».ex2_absLinear_seqRegret_le`.

## Source correspondence

- `nips22.tex` (`arXiv:2205.03728v1`):
  - Remark (lines 1036–1038): `fatShattering_poly_seqRegret_le`,
    `fatShattering_polylog_seqRegret_le`.
  - `\label{ex2}` (lines 1019–1034): `absLinearClass`, `seqFatShatteringNumber_linear_le`,
    `card_globalCover_ge_two_pow_of_isFatShattered`, `seqFatShatteringNumber_absLinear_le`,
    `ex2_absLinear_seqRegret_le`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2205_03728

/-! ### 1. Regret Upper Bounds via Fat-Shattering (Remark & Example 2 `\label{ex2}`) -/

private lemma log_fatShattering_cover_le (T : ℕ) (hT : 2 ≤ T) {X : Type*} {H : Set (X → ℝ)}
    (hH_bound : ∀ h ∈ H, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (hInvLe : 1 / α ≤ (T : ℝ))
    (hBdd : BddAbove {n : ℕ | ∃ τ : BinTree n X, IsFatShattered H (α / 3) τ}) :
    ∃ G : Finset (SeqFun T X),
      G.Nonempty ∧ (∀ g ∈ G, ∀ t xPref, g t xPref ∈ Set.Icc (0 : ℝ) 1) ∧
      IsGlobalSeqCover H (G : Set (SeqFun T X)) α ∧
      Real.log (G.card : ℝ) ≤
        ((seqFatShatteringNumber H (α / 3) : ℝ) + 1) * (2 * Real.log (Real.exp 1 * (T : ℝ))) := by
  have hTPos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hTGe2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  obtain ⟨G, hGVal, _, hGCard⟩ := @th6_globalCover_of_fatShattering T X H hH_bound α hα hBdd
  rw [validSeqCover_def] at hGVal
  have hGCardPos : (1 : ℝ) ≤ (G.card : ℝ) := Nat.one_le_cast.mpr hGVal.1.card_pos
  have hCeilLe : (Nat.ceil (3 * (T : ℝ) / (2 * α)) : ℝ) ≤ 3 * (T : ℝ) / α := by
    have hLt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 3 * (T : ℝ) / (2 * α))
    have hDiv : (1 : ℝ) ≤ 3 * (T : ℝ) / (2 * α) :=
      (one_le_div (by positivity)).mpr (by nlinarith)
    have hSum : 3 * (T : ℝ) / (2 * α) + 3 * (T : ℝ) / (2 * α) = 3 * (T : ℝ) / α := by
      rw [← add_div]; ring
    linarith
  have hExpGt : (3 : ℝ) ≤ Real.exp 1 ^ 2 := by have := Real.add_one_le_exp (1 : ℝ); nlinarith
  have hProdLe : (Nat.ceil (3 * (T : ℝ) / (2 * α)) : ℝ) ≤ (Real.exp 1 * (T : ℝ)) ^ 2 := by
    calc
      (Nat.ceil (3 * (T : ℝ) / (2 * α)) : ℝ) ≤ 3 * (T : ℝ) / α := hCeilLe
      _ = 3 * (T : ℝ) * (1 / α) := by ring
      _ ≤ 3 * (T : ℝ) * (T : ℝ) := mul_le_mul_of_nonneg_left hInvLe (by positivity)
      _ ≤ (Real.exp 1 ^ 2) * (T : ℝ) * (T : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hExpGt hTPos.le) hTPos.le
      _ = (Real.exp 1 * (T : ℝ)) ^ 2 := by ring
  have hArgPos : 0 < (Nat.ceil (3 * (T : ℝ) / (2 * α)) : ℝ) :=
    Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))
  have hLogBase : Real.log (Nat.ceil (3 * (T : ℝ) / (2 * α)) : ℝ) ≤
      2 * Real.log (Real.exp 1 * (T : ℝ)) := by
    calc
      Real.log (Nat.ceil (3 * (T : ℝ) / (2 * α)) : ℝ) ≤
          Real.log ((Real.exp 1 * (T : ℝ)) ^ 2) := Real.log_le_log hArgPos hProdLe
      _ = 2 * Real.log (Real.exp 1 * (T : ℝ)) := by rw [Real.log_pow]; norm_num
  refine ⟨G, hGVal.1, hGVal.2.1, hGVal.2.2, ?_⟩
  calc
    Real.log (G.card : ℝ) ≤
        Real.log ((Nat.ceil (3 * (T : ℝ) / (2 * α)) : ℝ) ^
          (seqFatShatteringNumber H (α / 3) + 1)) :=
      Real.log_le_log (by linarith) (hGCard (by omega) hα1)
    _ = ((seqFatShatteringNumber H (α / 3) : ℝ) + 1) *
          Real.log (Nat.ceil (3 * (T : ℝ) / (2 * α)) : ℝ) := by
      rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
    _ ≤ ((seqFatShatteringNumber H (α / 3) : ℝ) + 1) * (2 * Real.log (Real.exp 1 * (T : ℝ))) :=
      mul_le_mul_of_nonneg_left hLogBase (by positivity)

/-- Remark (lines 1036–1038): if $d(\alpha / 3) \le C \alpha^{-s}$ for $s > 0$, choosing
$\alpha = T^{-1/(s+1)}$ in Lemma 8 (`\label{th6}`) and Theorem 1 (`\label{th1}`) yields
$r_T^a(\mathcal{H}) \le \tilde{O}(T^{s/(s+1)})$. -/
theorem fatShattering_poly_seqRegret_le {T : ℕ} (hT : 2 ≤ T) {X : Type*} {H : Set (X → ℝ)}
    (hH_ne : H.Nonempty) (hH_bound : ∀ h ∈ H, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    {s C : ℝ} (hs : 0 < s) (hC : 0 < C)
    (hFat : ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      BddAbove {n : ℕ | ∃ τ : BinTree n X, IsFatShattered H (α / 3) τ} ∧
      (seqFatShatteringNumber H (α / 3) : ℝ) ≤ C * α ^ (-s)) :
    seqRegret T H ≤
      (2 + 2 * (C + 1) * Real.log (Real.exp 1 * (T : ℝ))) * (T : ℝ) ^ (s / (s + 1)) := by
  by_cases hX : Nonempty X
  · have hTPos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
    have hTGe2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    let α : ℝ := (T : ℝ) ^ (-1 / (s + 1))
    have hαPos : 0 < α := Real.rpow_pos_of_pos hTPos _
    have hαLt1 : α < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith)
      (div_neg_of_neg_of_pos (by norm_num) (by linarith))
    have hInvLe : 1 / α ≤ (T : ℝ) := by
      have hEq : 1 / α = (T : ℝ) ^ (1 / (s + 1)) := by
        dsimp [α]; rw [one_div, ← Real.rpow_neg hTPos.le]; congr 1; ring
      rw [hEq]
      calc
        (T : ℝ) ^ (1 / (s + 1)) ≤ (T : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith)
            ((div_le_one (by linarith)).mpr (by linarith))
        _ = (T : ℝ) := Real.rpow_one _
    obtain ⟨hBdd, hFatBound⟩ := hFat α ⟨hαPos, hαLt1⟩
    obtain ⟨G, hGne, hGbound, hGcov, hLogCard⟩ :=
      log_fatShattering_cover_le T hT hH_bound hαPos hαLt1 hInvLe hBdd
    have hReg := th1_fixed_alpha hH_ne hH_bound hGne hGbound hαPos hGcov
    have hαT : α * (T : ℝ) = (T : ℝ) ^ (s / (s + 1)) := by
      calc
        α * (T : ℝ) = (T : ℝ) ^ (-1 / (s + 1)) * (T : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (T : ℝ) ^ (-1 / (s + 1) + 1) := (Real.rpow_add hTPos _ _).symm
        _ = (T : ℝ) ^ (s / (s + 1)) := by congr 1; field_simp [show s + 1 ≠ 0 by linarith]; ring
    have hαPow : α ^ (-s) = (T : ℝ) ^ (s / (s + 1)) := by
      dsimp [α]; rw [← Real.rpow_mul hTPos.le]; congr 1; field_simp [show s + 1 ≠ 0 by linarith]
    have hαPowGe1 : 1 ≤ (T : ℝ) ^ (s / (s + 1)) :=
      Real.one_le_rpow (by linarith) (div_nonneg hs.le (by linarith))
    have hLogPos : 0 ≤ 2 * Real.log (Real.exp 1 * (T : ℝ)) := by
      have := Real.add_one_le_exp (1 : ℝ)
      exact mul_nonneg (by norm_num) (Real.log_nonneg (by nlinarith))
    have hDimAdd1 : (seqFatShatteringNumber H (α / 3) : ℝ) + 1 ≤
        (C + 1) * (T : ℝ) ^ (s / (s + 1)) := by rw [hαPow] at hFatBound; linarith
    calc
      seqRegret T H ≤ 2 * α * (T : ℝ) + Real.log (G.card : ℝ) := hReg
      _ ≤ 2 * (T : ℝ) ^ (s / (s + 1)) +
            ((C + 1) * (T : ℝ) ^ (s / (s + 1))) * (2 * Real.log (Real.exp 1 * (T : ℝ))) := by
        rw [mul_assoc, hαT]
        exact add_le_add_right (le_trans hLogCard (mul_le_mul_of_nonneg_right hDimAdd1 hLogPos)) _
      _ = (2 + 2 * (C + 1) * Real.log (Real.exp 1 * (T : ℝ))) * (T : ℝ) ^ (s / (s + 1)) := by ring
  · have hEmpty : IsEmpty X := not_nonempty_iff.mp hX
    have hReg0 : seqRegret T H = 0 := by
      obtain ⟨T', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
      rw [seqRegret_def]
      have hRatio0 : seqRatio (fun x : Fin T'.succ → X ↦ fun y : Fin T'.succ → Bool ↦
          ⨆ h : H, expertProb h.1 x y) = 0 := Real.iSup_of_isEmpty _
      rw [hRatio0, Real.log_zero]
    rw [hReg0]
    have hTPos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
    have hExpGe1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hTGe1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hLogNonneg : 0 ≤ Real.log (Real.exp 1 * (T : ℝ)) := Real.log_nonneg (by nlinarith)
    positivity

/-- Polylogarithmic-quadratic fat-shattering regret bound (Example 2 `\label{ex2}`, lines
1019–1034): if $d(\alpha / 3) \le C \alpha^{-2} \log^p(1/\alpha)$, choosing $\alpha = T^{-1/3}$
yields $r_T^a(\mathcal{H}) \le \tilde{O}(T^{2/3})$ independently of the ambient dimension. -/
theorem fatShattering_polylog_seqRegret_le {T p : ℕ} (hT : 2 ≤ T) {X : Type*} {H : Set (X → ℝ)}
    (hH_ne : H.Nonempty) (hH_bound : ∀ h ∈ H, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1) {C : ℝ} (hC : 0 < C)
    (hFat : ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      BddAbove {n : ℕ | ∃ τ : BinTree n X, IsFatShattered H (α / 3) τ} ∧
      (seqFatShatteringNumber H (α / 3) : ℝ) ≤ C * α ^ (-2 : ℝ) * (Real.log (1 / α)) ^ p) :
    seqRegret T H ≤
      (2 + 2 * (C + 1) * (Real.log (Real.exp 1 * (T : ℝ))) ^ (p + 1)) * (T : ℝ) ^ (2 / 3 : ℝ) := by
  by_cases hX : Nonempty X
  · have hTPos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
    have hTGe2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    let α : ℝ := (T : ℝ) ^ (-1 / 3 : ℝ)
    have hαPos : 0 < α := Real.rpow_pos_of_pos hTPos _
    have hαLt1 : α < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
    have hInvLe : 1 / α ≤ (T : ℝ) := by
      have hEq : 1 / α = (T : ℝ) ^ (1 / 3 : ℝ) := by
        dsimp [α]; rw [one_div, ← Real.rpow_neg hTPos.le]; congr 1; norm_num
      rw [hEq]
      calc
        (T : ℝ) ^ (1 / 3 : ℝ) ≤ (T : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = (T : ℝ) := Real.rpow_one _
    obtain ⟨hBdd, hFatBound⟩ := hFat α ⟨hαPos, hαLt1⟩
    obtain ⟨G, hGne, hGbound, hGcov, hLogCard⟩ :=
      log_fatShattering_cover_le T hT hH_bound hαPos hαLt1 hInvLe hBdd
    have hReg := th1_fixed_alpha hH_ne hH_bound hGne hGbound hαPos hGcov
    have hαT : α * (T : ℝ) = (T : ℝ) ^ (2 / 3 : ℝ) := by
      calc
        α * (T : ℝ) = (T : ℝ) ^ (-1 / 3 : ℝ) * (T : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (T : ℝ) ^ (-1 / 3 + 1 : ℝ) := (Real.rpow_add hTPos _ _).symm
        _ = (T : ℝ) ^ (2 / 3 : ℝ) := by congr 1; norm_num
    have hαPow : α ^ (-2 : ℝ) = (T : ℝ) ^ (2 / 3 : ℝ) := by
      dsimp [α]; rw [← Real.rpow_mul hTPos.le]; congr 1; norm_num
    have hLogGe1 : 1 ≤ Real.log (Real.exp 1 * (T : ℝ)) := by
      calc
        (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (Real.exp 1 * (T : ℝ)) :=
          Real.log_le_log (Real.exp_pos 1) (by nlinarith [Real.exp_pos 1])
    have hLogInvLe : Real.log (1 / α) ≤ Real.log (Real.exp 1 * (T : ℝ)) :=
      Real.log_le_log (by positivity) (le_trans hInvLe (by nlinarith [Real.add_one_le_exp (1 : ℝ)]))
    have hPowLog : (Real.log (1 / α)) ^ p ≤ (Real.log (Real.exp 1 * (T : ℝ))) ^ p :=
      pow_le_pow_left₀ (Real.log_nonneg ((one_le_div hαPos).mpr hαLt1.le)) hLogInvLe p
    have hLogPowGe1 : 1 ≤ (Real.log (Real.exp 1 * (T : ℝ))) ^ p := one_le_pow₀ hLogGe1
    have hT23Ge1 : 1 ≤ (T : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hDimAdd1 : (seqFatShatteringNumber H (α / 3) : ℝ) + 1 ≤
        (C + 1) * (T : ℝ) ^ (2 / 3 : ℝ) * (Real.log (Real.exp 1 * (T : ℝ))) ^ p := by
      rw [hαPow] at hFatBound
      have h1 := mul_le_mul_of_nonneg_left hPowLog
        (show 0 ≤ C * (T : ℝ) ^ (2 / 3 : ℝ) by positivity)
      have h2 : (1 : ℝ) ≤ 1 * (T : ℝ) ^ (2 / 3 : ℝ) * (Real.log (Real.exp 1 * (T : ℝ))) ^ p := by
        nlinarith
      linarith
    calc
      seqRegret T H ≤ 2 * α * (T : ℝ) + Real.log (G.card : ℝ) := hReg
      _ ≤ 2 * (T : ℝ) ^ (2 / 3 : ℝ) +
            ((C + 1) * (T : ℝ) ^ (2 / 3 : ℝ) * (Real.log (Real.exp 1 * (T : ℝ))) ^ p) *
              (2 * Real.log (Real.exp 1 * (T : ℝ))) := by
        rw [mul_assoc, hαT]
        exact add_le_add_right
          (le_trans hLogCard (mul_le_mul_of_nonneg_right hDimAdd1 (by linarith))) _
      _ = (2 + 2 * (C + 1) * (Real.log (Real.exp 1 * (T : ℝ))) ^ (p + 1)) *
            (T : ℝ) ^ (2 / 3 : ℝ) := by rw [pow_succ]; ring
  · have hEmpty : IsEmpty X := not_nonempty_iff.mp hX
    have hReg0 : seqRegret T H = 0 := by
      obtain ⟨T', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
      rw [seqRegret_def]
      have hRatio0 : seqRatio (fun x : Fin T'.succ → X ↦ fun y : Fin T'.succ → Bool ↦
          ⨆ h : H, expertProb h.1 x y) = 0 := Real.iSup_of_isEmpty _
      rw [hRatio0, Real.log_zero]
    rw [hReg0]
    have hTPos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
    have hExpGe1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hTGe1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hLogNonneg : 0 ≤ Real.log (Real.exp 1 * (T : ℝ)) := Real.log_nonneg (by nlinarith)
    positivity

/-! ### 2. Unconditional Dimension-Independent Proof of Example 2 (`\label{ex2}`) -/

/-- Hypothesis class $\mathcal{H}_{\mathrm{abs}}(d) = \{\mathbf{x} \mapsto
|\langle \mathbf{w}, \mathbf{x} \rangle| : \mathbf{w} \in \mathcal{B}_2^d(1)\}$ on the
unit Euclidean ball $\mathcal{B}_2^d(1)$ (Example 2 `\label{ex2}`, lines 1019–1034, and
Theorem 6 application, lines 1054–1065). -/
@[expose] def absLinearClass (d : ℕ) :
    Set (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) :=
  {h | ∃ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
    h = fun x ↦ |@inner ℝ _ _ w x.1|}

lemma absLinearClass_def (d : ℕ) :
    absLinearClass d =
      {h | ∃ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
        h = fun x ↦ |@inner ℝ _ _ w x.1|} := rfl

lemma absLinearClass_mem_Icc (d : ℕ) {h} (hh : h ∈ absLinearClass d)
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    h x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [absLinearClass_def] at hh
  obtain ⟨w, hw, rfl⟩ := hh
  have hwNorm : ‖w‖ ≤ 1 := by simpa [dist_zero_right] using Metric.mem_closedBall.mp hw
  have hxNorm : ‖x.1‖ ≤ 1 := by simpa [dist_zero_right] using Metric.mem_closedBall.mp x.2
  refine ⟨abs_nonneg _, ?_⟩
  calc
    |@inner ℝ _ _ w x.1| ≤ ‖w‖ * ‖x.1‖ := abs_real_inner_le_norm w x.1
    _ ≤ 1 * 1 := mul_le_mul hwNorm hxNorm (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private lemma sum_bool_sign_cancel {D : ℕ} (k : Fin D) (f : (Fin D → Bool) → ℝ)
    (hf : ∀ eps, f (Function.update eps k !(eps k)) = -f eps) :
    ∑ eps : Fin D → Bool, f eps = 0 := by
  let flip : Equiv.Perm (Fin D → Bool) :=
    { toFun := fun eps ↦ Function.update eps k !(eps k)
      invFun := fun eps ↦ Function.update eps k !(eps k)
      left_inv := fun eps ↦ by ext j; by_cases h : j = k <;> simp [h]
      right_inv := fun eps ↦ by ext j; by_cases h : j = k <;> simp [h] }
  have hEq : ∑ eps : Fin D → Bool, f eps = ∑ eps : Fin D → Bool, f (flip eps) :=
    (Equiv.sum_comp flip f).symm
  have hNeg : ∑ eps : Fin D → Bool, f (flip eps) = - ∑ eps : Fin D → Bool, f eps := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun eps _ ↦ hf eps
  linarith

private lemma strictPrefixOf_update_of_le {D : ℕ} (eps : Fin D → Bool) {j k : Fin D}
    (hjk : j.1 ≤ k.1) (b : Bool) :
    strictPrefixOf (Function.update eps k b) j = strictPrefixOf eps j := by
  ext ⟨u, hu⟩
  have hNe : (⟨u, Nat.lt_trans hu j.2⟩ : Fin D) ≠ k := fun h ↦ by
    have hVal : u = k.1 := congrArg Fin.val h
    exact absurd hVal (Nat.ne_of_lt (Nat.lt_of_lt_of_le hu hjk))
  exact Function.update_of_ne hNe b eps

/-- Dimension-independent sequential fat-shattering bound for shifted linear predictors on the
unit Euclidean ball: if $\mathcal{H}_{\mathrm{lin}}(d)$ $\beta$-fat-shatters a depth-$D$ tree,
then $D \le 1 / (4\beta^2)$, hence $d_{\mathrm{lin}}(\beta) \le \lfloor 1/(4\beta^2) \rfloor$. -/
theorem seqFatShatteringNumber_linear_le (d : ℕ) {β : ℝ} (hβ : 0 < β) :
    let Hlin : Set (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) :=
      {h | ∃ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
        h = fun x ↦ (@inner ℝ _ _ w x.1 + 1) / 2}
    (∀ {D : ℕ} (τ : BinTree D (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)),
      IsFatShattered Hlin β τ → (D : ℝ) ≤ 1 / (4 * β ^ 2)) ∧
    BddAbove {n : ℕ | ∃ τ : BinTree n _, IsFatShattered Hlin β τ} ∧
    seqFatShatteringNumber Hlin β ≤ Nat.floor (1 / (4 * β ^ 2)) := by
  intro Hlin
  have hDepth : ∀ {D : ℕ} (τ : BinTree D (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)),
      IsFatShattered Hlin β τ → (D : ℝ) ≤ 1 / (4 * β ^ 2) := by
    intro D τ hFat
    rcases Nat.eq_zero_or_pos D with rfl | hDPos
    · simp only [CharP.cast_eq_zero]
      positivity
    obtain ⟨s, _, hs⟩ := hFat
    let σ : Bool → ℝ := fun b ↦ if b then 1 else -1
    have hσNeg : ∀ b : Bool, σ (!b) = -σ b := fun b ↦ by cases b <;> simp [σ]
    have hσSq : ∀ b : Bool, σ b * σ b = 1 := fun b ↦ by cases b <;> simp [σ]
    let V : (Fin D → Bool) → EuclideanSpace ℝ (Fin d) :=
      fun eps ↦ ∑ k : Fin D, σ (eps k) • (τ k (strictPrefixOf eps k)).1
    have hPointwise : ∀ eps : Fin D → Bool,
        2 * β * (D : ℝ) + ∑ k : Fin D, σ (eps k) * (2 * s k (strictPrefixOf eps k) - 1) ≤
          ‖V eps‖ := by
      intro eps
      obtain ⟨_, ⟨w, hw, rfl⟩, hPath⟩ := hs eps
      have hwNorm : ‖w‖ ≤ 1 := by simpa [dist_zero_right] using Metric.mem_closedBall.mp hw
      have hTerm : ∀ k : Fin D,
          2 * β + σ (eps k) * (2 * s k (strictPrefixOf eps k) - 1) ≤
            σ (eps k) * @inner ℝ _ _ w (τ k (strictPrefixOf eps k)).1 := by
        intro k
        cases hk : eps k
        · have h0 := (hPath k).1 hk; simp only [σ, Bool.false_eq_true, ↓reduceIte]; linarith
        · have h1 := (hPath k).2 hk; simp only [σ, ↓reduceIte]; linarith
      calc
        2 * β * (D : ℝ) + ∑ k : Fin D, σ (eps k) * (2 * s k (strictPrefixOf eps k) - 1) =
            ∑ k : Fin D, (2 * β + σ (eps k) * (2 * s k (strictPrefixOf eps k) - 1)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_comm (D : ℝ)]
        _ ≤ ∑ k : Fin D, σ (eps k) * @inner ℝ _ _ w (τ k (strictPrefixOf eps k)).1 :=
          Finset.sum_le_sum fun k _ ↦ hTerm k
        _ = @inner ℝ _ _ w (V eps) := by
          dsimp [V]; rw [inner_sum]
          exact Finset.sum_congr rfl fun k _ ↦ (inner_smul_right _ _ _).symm
        _ ≤ ‖w‖ * ‖V eps‖ := real_inner_le_norm w (V eps)
        _ ≤ 1 * ‖V eps‖ := mul_le_mul_of_nonneg_right hwNorm (norm_nonneg _)
        _ = ‖V eps‖ := one_mul _
    have hLinCancel : ∑ eps : Fin D → Bool,
        ∑ k : Fin D, σ (eps k) * (2 * s k (strictPrefixOf eps k) - 1) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ ↦ sum_bool_sign_cancel k _ fun eps ↦ ?_
      rw [Function.update_self, hσNeg, strictPrefixOf_update_of_le eps le_rfl]; ring
    have hSumNormGe : (2 ^ D : ℝ) * (2 * β * (D : ℝ)) ≤ ∑ eps : Fin D → Bool, ‖V eps‖ := by
      have hSum := Finset.sum_le_sum (s := Finset.univ) fun eps _ ↦ hPointwise eps
      rw [Finset.sum_add_distrib, hLinCancel, add_zero, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat] at hSum
      exact hSum
    have hSumSqLe : ∑ eps : Fin D → Bool, ‖V eps‖ ^ 2 ≤ (2 ^ D : ℝ) * (D : ℝ) := by
      have hExpand : ∀ eps : Fin D → Bool, ‖V eps‖ ^ 2 =
          ∑ j : Fin D, ∑ k : Fin D, σ (eps j) * σ (eps k) *
            @inner ℝ _ _ (τ j (strictPrefixOf eps j)).1 (τ k (strictPrefixOf eps k)).1 := by
        intro eps
        rw [← real_inner_self_eq_norm_sq]
        dsimp [V]
        rw [sum_inner]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [inner_smul_left, inner_smul_right]; simp [mul_assoc]
      simp_rw [hExpand]
      rw [Finset.sum_comm]
      have hPair : ∀ j : Fin D,
          (∑ eps : Fin D → Bool, ∑ k : Fin D, σ (eps j) * σ (eps k) *
            @inner ℝ _ _ (τ j (strictPrefixOf eps j)).1 (τ k (strictPrefixOf eps k)).1) ≤
          (2 ^ D : ℝ) := by
        intro j
        rw [Finset.sum_comm]
        have hOffDiag : ∀ k : Fin D, k ≠ j →
            ∑ eps : Fin D → Bool, σ (eps j) * σ (eps k) *
              @inner ℝ _ _ (τ j (strictPrefixOf eps j)).1 (τ k (strictPrefixOf eps k)).1 = 0 := by
          intro k hkj
          rcases lt_or_gt_of_ne (fun h ↦ hkj (Fin.ext h)) with hlt | hgt
          · refine sum_bool_sign_cancel j _ fun eps ↦ ?_
            rw [Function.update_self, Function.update_of_ne hkj, hσNeg,
              strictPrefixOf_update_of_le eps le_rfl,
              strictPrefixOf_update_of_le eps (le_of_lt hlt)]
            ring
          · refine sum_bool_sign_cancel k _ fun eps ↦ ?_
            rw [Function.update_self, Function.update_of_ne hkj.symm, hσNeg,
              strictPrefixOf_update_of_le eps le_rfl,
              strictPrefixOf_update_of_le eps (le_of_lt hgt)]
            ring
        rw [Finset.sum_eq_single j (fun k _ hkj ↦ hOffDiag k hkj)
          (fun hj ↦ absurd (Finset.mem_univ j) hj)]
        have hDiagTerm : ∀ eps : Fin D → Bool,
            σ (eps j) * σ (eps j) *
              @inner ℝ _ _ (τ j (strictPrefixOf eps j)).1 (τ j (strictPrefixOf eps j)).1 ≤ 1 := by
          intro eps
          rw [hσSq, one_mul, real_inner_self_eq_norm_sq]
          have hNorm : ‖(τ j (strictPrefixOf eps j)).1‖ ≤ 1 := by
            simpa [dist_zero_right] using
              Metric.mem_closedBall.mp (τ j (strictPrefixOf eps j)).2
          nlinarith [norm_nonneg (τ j (strictPrefixOf eps j)).1]
        calc
          ∑ eps : Fin D → Bool, σ (eps j) * σ (eps j) *
              @inner ℝ _ _ (τ j (strictPrefixOf eps j)).1 (τ j (strictPrefixOf eps j)).1 ≤
            ∑ _eps : Fin D → Bool, (1 : ℝ) := Finset.sum_le_sum fun eps _ ↦ hDiagTerm eps
          _ = (2 ^ D : ℝ) := by
            simp [Fintype.card_fin, Fintype.card_bool]
      calc
        ∑ j : Fin D, ∑ eps : Fin D → Bool, ∑ k : Fin D, σ (eps j) * σ (eps k) *
            @inner ℝ _ _ (τ j (strictPrefixOf eps j)).1 (τ k (strictPrefixOf eps k)).1 ≤
          ∑ _j : Fin D, (2 ^ D : ℝ) := Finset.sum_le_sum fun j _ ↦ hPair j
        _ = (2 ^ D : ℝ) * (D : ℝ) := by simp [mul_comm]
    have hCS : (∑ eps : Fin D → Bool, ‖V eps‖) ^ 2 ≤
        ((Finset.univ : Finset (Fin D → Bool)).card : ℝ) *
          ∑ eps : Fin D → Bool, ‖V eps‖ ^ 2 := by
      have hSqNonneg :
          0 ≤ ∑ e₁ : Fin D → Bool, ∑ e₂ : Fin D → Bool, (‖V e₁‖ - ‖V e₂‖) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hExpandSq :
          (∑ e₁ : Fin D → Bool, ∑ e₂ : Fin D → Bool, (‖V e₁‖ - ‖V e₂‖) ^ 2) =
            2 * (((Finset.univ : Finset (Fin D → Bool)).card : ℝ) *
              ∑ eps : Fin D → Bool, ‖V eps‖ ^ 2) -
            2 * (∑ eps : Fin D → Bool, ‖V eps‖) ^ 2 := by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          ← Finset.mul_sum, ← Finset.sum_mul, nsmul_eq_mul]
        have h1 :
            (∑ x : Fin D → Bool, ((Finset.univ : Finset (Fin D → Bool)).card : ℝ) * ‖V x‖ ^ 2) =
              ((Finset.univ : Finset (Fin D → Bool)).card : ℝ) *
                ∑ x : Fin D → Bool, ‖V x‖ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
        have h2 : (∑ i : Fin D → Bool, 2 * ‖V i‖) = 2 * ∑ i : Fin D → Bool, ‖V i‖ :=
          (Finset.mul_sum _ _ _).symm
        rw [h1, h2]
        ring
      linarith only [hSqNonneg, hExpandSq]
    have hCard : ((Finset.univ : Finset (Fin D → Bool)).card : ℝ) = (2 ^ D : ℝ) := by
      simp [Fintype.card_fin, Fintype.card_bool]
    rw [hCard] at hCS
    have hSq : ((2 ^ D : ℝ) * (2 * β * (D : ℝ))) ^ 2 ≤
        (2 ^ D : ℝ) * ((2 ^ D : ℝ) * (D : ℝ)) := by
      calc
        ((2 ^ D : ℝ) * (2 * β * (D : ℝ))) ^ 2 ≤ (∑ eps : Fin D → Bool, ‖V eps‖) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hSumNormGe 2
        _ ≤ (2 ^ D : ℝ) * ∑ eps : Fin D → Bool, ‖V eps‖ ^ 2 := hCS
        _ ≤ (2 ^ D : ℝ) * ((2 ^ D : ℝ) * (D : ℝ)) :=
          mul_le_mul_of_nonneg_left hSumSqLe (by positivity)
    have h2PowPos : (0 : ℝ) < (2 ^ D : ℝ) ^ 2 := by positivity
    have hCancel : (2 * β * (D : ℝ)) ^ 2 ≤ (D : ℝ) := by
      nlinarith [show ((2 ^ D : ℝ) * (2 * β * (D : ℝ))) ^ 2 =
          (2 ^ D : ℝ) ^ 2 * (2 * β * (D : ℝ)) ^ 2 by ring,
        show (2 ^ D : ℝ) * ((2 ^ D : ℝ) * (D : ℝ)) = (2 ^ D : ℝ) ^ 2 * (D : ℝ) by ring]
    have hDPosR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hDPos
    rw [le_div_iff₀ (by positivity : 0 < 4 * β ^ 2)]
    nlinarith
  have hBdd : BddAbove {n : ℕ | ∃ τ : BinTree n _, IsFatShattered Hlin β τ} :=
    ⟨Nat.floor (1 / (4 * β ^ 2)), fun n ⟨τ, hτ⟩ ↦ Nat.le_floor (hDepth τ hτ)⟩
  refine ⟨hDepth, hBdd, ?_⟩
  rw [seqFatShatteringNumber_def]
  exact csSup_le' fun n ⟨τ, hτ⟩ ↦ Nat.le_floor (hDepth τ hτ)

/-- Any global sequential $\gamma$-cover of a class that $\alpha$-fat-shatters a depth-$D$ tree
with $\gamma < \alpha$ has size at least $2^D$. -/
theorem card_globalCover_ge_two_pow_of_isFatShattered {D : ℕ} {X : Type*} {H : Set (X → ℝ)}
    {τ : BinTree D X} {α γ : ℝ} (hFat : IsFatShattered H α τ) (hγα : γ < α)
    {G : Finset (SeqFun D X)} (hCov : IsGlobalSeqCover H (G : Set (SeqFun D X)) γ) :
    2 ^ D ≤ G.card := by
  classical
  obtain ⟨s, _, hs⟩ := hFat
  rw [isGlobalSeqCover_def] at hCov
  let xOf : (Fin D → Bool) → Fin D → X := fun eps k ↦ τ k (strictPrefixOf eps k)
  have hEx : ∀ eps : Fin D → Bool, ∃ g ∈ G, ∃ h ∈ H,
      (∀ k : Fin D,
        (eps k = false → h (xOf eps k) ≤ s k (strictPrefixOf eps k) - α) ∧
        (eps k = true → s k (strictPrefixOf eps k) + α ≤ h (xOf eps k))) ∧
      (∀ k : Fin D, |h (xOf eps k) - g k (prefixOf (xOf eps) k)| ≤ γ) := by
    intro eps
    obtain ⟨h, hhH, hPath⟩ := hs eps
    obtain ⟨g, hgG, hgClose⟩ := hCov (xOf eps) h hhH
    exact ⟨g, Finset.mem_coe.mp hgG, h, hhH, hPath, hgClose⟩
  let φ : (Fin D → Bool) → SeqFun D X := fun eps ↦ Classical.choose (hEx eps)
  have hφSpec : ∀ eps, φ eps ∈ G ∧ ∃ h ∈ H,
      (∀ k : Fin D,
        (eps k = false → h (xOf eps k) ≤ s k (strictPrefixOf eps k) - α) ∧
        (eps k = true → s k (strictPrefixOf eps k) + α ≤ h (xOf eps k))) ∧
      (∀ k : Fin D, |h (xOf eps k) - φ eps k (prefixOf (xOf eps) k)| ≤ γ) :=
    fun eps ↦ Classical.choose_spec (hEx eps)
  have hφInj : Function.Injective φ := by
    intro eps₁ eps₂ hEq
    by_contra hNe
    have hExDiff : ∃ i : ℕ, ∃ hi : i < D, eps₁ ⟨i, hi⟩ ≠ eps₂ ⟨i, hi⟩ := by
      by_contra hAll
      push Not at hAll
      exact hNe (funext fun k ↦ hAll k.1 k.2)
    let m := Nat.find hExDiff
    obtain ⟨hm, hDiff⟩ := Nat.find_spec hExDiff
    have hMin : ∀ j : ℕ, (hj : j < m) → eps₁ ⟨j, Nat.lt_trans hj hm⟩ =
        eps₂ ⟨j, Nat.lt_trans hj hm⟩ := by
      intro j hj
      by_contra hNeJ
      exact Nat.find_min hExDiff hj ⟨Nat.lt_trans hj hm, hNeJ⟩
    let k : Fin D := ⟨m, hm⟩
    have hPrefK : strictPrefixOf eps₁ k = strictPrefixOf eps₂ k := by
      ext ⟨u, hu⟩; exact hMin u hu
    have hXPref : prefixOf (xOf eps₁) k = prefixOf (xOf eps₂) k := by
      ext ⟨u, hu⟩
      change τ ⟨u, _⟩ (strictPrefixOf eps₁ ⟨u, _⟩) = τ ⟨u, _⟩ (strictPrefixOf eps₂ ⟨u, _⟩)
      congr 1; ext ⟨v, hv⟩; exact hMin v (Nat.lt_of_lt_of_le hv (Nat.lt_succ_iff.mp hu))
    have hXK : xOf eps₁ k = xOf eps₂ k := by
      change τ k (strictPrefixOf eps₁ k) = τ k (strictPrefixOf eps₂ k); rw [hPrefK]
    obtain ⟨_, h₁, _, hPath₁, hClose₁⟩ := hφSpec eps₁
    obtain ⟨_, h₂, _, hPath₂, hClose₂⟩ := hφSpec eps₂
    have hC1 := abs_le.mp (hClose₁ k)
    have hC2 := abs_le.mp (hClose₂ k)
    rw [hEq, hXPref] at hC1
    have hPath₂K := hPath₂ k
    rw [← hXK, ← hPrefK] at hPath₂K
    rw [← hXK] at hC2
    cases h1k : eps₁ k <;> cases h2k : eps₂ k
    · exact hDiff (h1k.trans h2k.symm)
    · have hLow := (hPath₁ k).1 h1k
      have hHigh := hPath₂K.2 h2k
      linarith
    · have hHigh := (hPath₁ k).2 h1k
      have hLow := hPath₂K.1 h2k
      linarith
    · exact hDiff (h1k.trans h2k.symm)
  calc
    2 ^ D = Fintype.card (Fin D → Bool) := by
      simp [Fintype.card_fin, Fintype.card_bool]
    _ = (Finset.univ.image φ).card := by
      rw [Finset.card_image_of_injective _ hφInj, Finset.card_univ]
    _ ≤ G.card := Finset.card_le_card fun g hg ↦ by
      obtain ⟨eps, _, rfl⟩ := Finset.mem_image.mp hg
      exact (hφSpec eps).1

/-- Dimension-independent sequential fat-shattering bound for $\mathcal{H}_{\mathrm{abs}}(d) =
\{\mathbf{x} \mapsto |\langle \mathbf{w}, \mathbf{x} \rangle| : \mathbf{w} \in \mathcal{B}_2^d(1)\}$
(Example 2 `\label{ex2}`, lines 1019–1034): there exists a universal constant $C_0 > 0$ independent
of $d$ and $\alpha$ such that $d(\alpha) \le C_0 \alpha^{-2} \log(e / \alpha)$ for all
$\alpha \in (0, 1)$. -/
theorem seqFatShatteringNumber_absLinear_le :
    ∃ C₀ > 0, ∀ (d : ℕ) {α : ℝ}, α ∈ Set.Ioo (0 : ℝ) 1 →
      BddAbove {n : ℕ | ∃ τ : BinTree n _, IsFatShattered (absLinearClass d) α τ} ∧
      (seqFatShatteringNumber (absLinearClass d) α : ℝ) ≤
        C₀ * α ^ (-2 : ℝ) * Real.log (Real.exp 1 / α) := by
  refine ⟨1628, by norm_num, fun d α ⟨hαPos, hαLt1⟩ ↦ ?_⟩
  have hLogGe1 : 1 ≤ Real.log (Real.exp 1 / α) := by
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 / α) :=
        Real.log_le_log (Real.exp_pos 1)
          ((le_div_iff₀ hαPos).mpr (by nlinarith [Real.exp_pos 1]))
  have hLogTwoGe : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h1; linarith
  have hDepth : ∀ {D : ℕ} (τ : BinTree D (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)),
      IsFatShattered (absLinearClass d) α τ →
        (D : ℝ) ≤ 1628 * α ^ (-2 : ℝ) * Real.log (Real.exp 1 / α) := by
    intro D τ hFat
    rcases Nat.eq_zero_or_pos D with rfl | hDPos
    · simp only [CharP.cast_eq_zero, Real.rpow_neg_ofNat, Int.reduceNeg, zpow_neg, zpow_ofNat]
      positivity
    let Hlin : Set (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) :=
      {h | ∃ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
        h = fun x ↦ (@inner ℝ _ _ w x.1 + 1) / 2}
    have hLinBound : ∀ h ∈ Hlin, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1 := by
      rintro _ ⟨w, hw, rfl⟩ x
      have hwNorm : ‖w‖ ≤ 1 := by simpa [dist_zero_right] using Metric.mem_closedBall.mp hw
      have hxNorm : ‖x.1‖ ≤ 1 := by simpa [dist_zero_right] using Metric.mem_closedBall.mp x.2
      have hAbs : |@inner ℝ _ _ w x.1| ≤ 1 := by
        calc
          |@inner ℝ _ _ w x.1| ≤ ‖w‖ * ‖x.1‖ := abs_real_inner_le_norm w x.1
          _ ≤ 1 * 1 := mul_le_mul hwNorm hxNorm (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hIcc := abs_le.mp hAbs
      exact ⟨by linarith, by linarith⟩
    have hα12Pos : 0 < (α / 4) / 3 := by positivity
    obtain ⟨_, hLinBdd, hLinDim⟩ := seqFatShatteringNumber_linear_le d hα12Pos
    set M := seqFatShatteringNumber Hlin ((α / 4) / 3)
    have hMLe : (M : ℝ) ≤ 36 / α ^ 2 := by
      calc
        (M : ℝ) ≤ (Nat.floor (1 / (4 * ((α / 4) / 3) ^ 2)) : ℝ) := by exact_mod_cast hLinDim
        _ ≤ 1 / (4 * ((α / 4) / 3) ^ 2) := Nat.floor_le (by positivity)
        _ = 36 / α ^ 2 := by field_simp [hαPos.ne']; ring
    have hM1Le : (M : ℝ) + 1 ≤ 37 / α ^ 2 := by
      have hOneLe : (1 : ℝ) ≤ 1 / α ^ 2 := (one_le_div (by positivity)).mpr (by nlinarith)
      have hAdd : (36 : ℝ) / α ^ 2 + 1 / α ^ 2 = 37 / α ^ 2 := by ring
      linarith
    obtain ⟨G₀, hG₀Val, _, hG₀Card⟩ :=
      @th6_globalCover_of_fatShattering D _ Hlin hLinBound (α / 4) (by positivity) hLinBdd
    rw [validSeqCover_def] at hG₀Val
    classical
    let ψ : SeqFun D (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) →
        SeqFun D (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      fun g₀ t xPref ↦ |2 * g₀ t xPref - 1|
    let G := G₀.image ψ
    have hGCov : IsGlobalSeqCover (absLinearClass d)
        (G : Set (SeqFun D (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))) (α / 2) := by
      rw [isGlobalSeqCover_def] at hG₀Val ⊢
      intro x h hh
      rw [absLinearClass_def] at hh
      obtain ⟨w, hw, rfl⟩ := hh
      let h₀ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ :=
        fun z ↦ (@inner ℝ _ _ w z.1 + 1) / 2
      obtain ⟨g₀, hg₀, hClose⟩ := hG₀Val.2.2 x h₀ ⟨w, hw, rfl⟩
      refine ⟨ψ g₀, Finset.mem_coe.mpr (Finset.mem_image_of_mem ψ (Finset.mem_coe.mp hg₀)),
        fun t ↦ ?_⟩
      dsimp only [ψ]
      have hEq : @inner ℝ _ _ w (x t).1 = 2 * h₀ (x t) - 1 := by dsimp [h₀]; ring
      rw [hEq]
      calc
        abs (|2 * h₀ (x t) - 1| - |2 * g₀ t (prefixOf x t) - 1|) ≤
            |(2 * h₀ (x t) - 1) - (2 * g₀ t (prefixOf x t) - 1)| :=
          abs_abs_sub_abs_le_abs_sub _ _
        _ = 2 * |h₀ (x t) - g₀ t (prefixOf x t)| := by
          rw [show (2 * h₀ (x t) - 1) - (2 * g₀ t (prefixOf x t) - 1) =
              2 * (h₀ (x t) - g₀ t (prefixOf x t)) by ring,
            abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 2 * (α / 4) := mul_le_mul_of_nonneg_left (hClose t) (by norm_num)
        _ = α / 2 := by ring
    have hTwoPowLe : (2 : ℝ) ^ D ≤
        (Nat.ceil (3 * (D : ℝ) / (2 * (α / 4))) : ℝ) ^ (M + 1) := by
      have hNat : 2 ^ D ≤ G₀.card :=
        le_trans (card_globalCover_ge_two_pow_of_isFatShattered hFat (by linarith) hGCov)
          Finset.card_image_le
      have hR : (2 : ℝ) ^ D ≤ (G₀.card : ℝ) := by exact_mod_cast hNat
      exact le_trans hR (hG₀Card hDPos (by linarith))
    have hDPosR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hDPos
    have hDGe1R : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hDPos
    have hCeilLe : (Nat.ceil (3 * (D : ℝ) / (2 * (α / 4))) : ℝ) ≤ 7 * (D : ℝ) / α := by
      have hEq : 3 * (D : ℝ) / (2 * (α / 4)) = 6 * (D : ℝ) / α := by ring
      rw [hEq]
      have hLt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 6 * (D : ℝ) / α)
      have h1Le : (1 : ℝ) ≤ (D : ℝ) / α := (one_le_div hαPos).mpr (by linarith)
      linarith [show 6 * (D : ℝ) / α + (D : ℝ) / α = 7 * (D : ℝ) / α by ring]
    have hLogIneq : (D : ℝ) * Real.log 2 ≤ ((M : ℝ) + 1) * Real.log (7 * (D : ℝ) / α) := by
      have h1 := Real.log_le_log (by positivity) hTwoPowLe
      rw [Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_one] at h1
      have hCeilPos : 0 < (Nat.ceil (3 * (D : ℝ) / (2 * (α / 4))) : ℝ) :=
        Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))
      exact le_trans h1
        (mul_le_mul_of_nonneg_left (Real.log_le_log hCeilPos hCeilLe) (by positivity))
    let c : ℝ := Real.log 2 / (2 * ((M : ℝ) + 1))
    have hcPos : 0 < c := by positivity
    have hSplit : 7 * (D : ℝ) / α = (7 / (c * α)) * (c * (D : ℝ)) := by
      field_simp [hcPos.ne', hαPos.ne']
    have hLogSplit : Real.log (7 * (D : ℝ) / α) ≤ Real.log (7 / (c * α)) + c * (D : ℝ) := by
      rw [hSplit, Real.log_mul (by positivity) (by positivity)]
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < c * (D : ℝ))]
    have hAbsorb : ((M : ℝ) + 1) * (c * (D : ℝ)) = (D : ℝ) * Real.log 2 / 2 := by
      dsimp [c]; field_simp [show (M : ℝ) + 1 ≠ 0 by positivity]
    have hHalf : (D : ℝ) * (Real.log 2 / 2) ≤ ((M : ℝ) + 1) * Real.log (7 / (c * α)) := by
      have hMul := mul_le_mul_of_nonneg_left hLogSplit (by positivity : 0 ≤ (M : ℝ) + 1)
      rw [mul_add, hAbsorb] at hMul; linarith
    have hArgLe : 7 / (c * α) ≤ (Real.exp 1 / α) ^ 11 := by
      have hEq1 : 7 / (c * α) = 14 * ((M : ℝ) + 1) / (Real.log 2 * α) := by
        dsimp [c]; field_simp [show (M : ℝ) + 1 ≠ 0 by positivity, (by linarith : Real.log 2 ≠ 0),
          hαPos.ne']
        ring
      have hStep1 : 14 * ((M : ℝ) + 1) / (Real.log 2 * α) ≤ 1036 / α ^ 3 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hNum : 14 * ((M : ℝ) + 1) * α ^ 2 ≤ 518 := by
          have := mul_le_mul_of_nonneg_right hM1Le (by positivity : 0 ≤ α ^ 2)
          rw [div_mul_cancel₀ _ (by positivity)] at this
          linarith
        nlinarith [show 14 * ((M : ℝ) + 1) * α ^ 3 = (14 * ((M : ℝ) + 1) * α ^ 2) * α by ring]
      have hExpGe2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hExp11 : (1036 : ℝ) ≤ (Real.exp 1) ^ 11 := by
        calc
          (1036 : ℝ) ≤ (2 : ℝ) ^ 11 := by norm_num
          _ ≤ (Real.exp 1) ^ 11 := pow_le_pow_left₀ (by norm_num) hExpGe2 11
      have hAlphaPow : α ^ 11 ≤ α ^ 3 := by
        have hα8 : α ^ 8 ≤ 1 := pow_le_one₀ hαPos.le hαLt1.le
        nlinarith [show α ^ 11 = α ^ 3 * α ^ 8 by ring, pow_pos hαPos 3]
      rw [hEq1]
      refine le_trans hStep1 ?_
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        1036 * α ^ 11 ≤ 1036 * α ^ 3 := by nlinarith
        _ ≤ (Real.exp 1) ^ 11 * α ^ 3 := by nlinarith [pow_pos hαPos 3]
    have hLogBound : Real.log (7 / (c * α)) ≤ 11 * Real.log (Real.exp 1 / α) := by
      calc
        Real.log (7 / (c * α)) ≤ Real.log ((Real.exp 1 / α) ^ 11) :=
          Real.log_le_log (by positivity) hArgLe
        _ = 11 * Real.log (Real.exp 1 / α) := by rw [Real.log_pow]; norm_num
    have hPowEq : α ^ (-2 : ℝ) = 1 / α ^ 2 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hαPos.le,
        Real.rpow_natCast, one_div]
    rw [hPowEq]
    have hFinal : (D : ℝ) * (1 / 4 : ℝ) ≤ (37 / α ^ 2) * (11 * Real.log (Real.exp 1 / α)) := by
      have hLog2Ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
      have hGeOne : (1 : ℝ) ≤ 7 / (c * α) := by
        have hEq1 : 7 / (c * α) = 14 * ((M : ℝ) + 1) / (Real.log 2 * α) := by
          dsimp [c]
          field_simp [show (M : ℝ) + 1 ≠ 0 by positivity, hLog2Ne, hαPos.ne']
          ring
        rw [hEq1, one_le_div (by positivity)]
        have hLog2Le : Real.log 2 ≤ 1 := by
          have hSub := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith only [hSub]
        have hM1Ge : (1 : ℝ) ≤ (M : ℝ) + 1 := by
          have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
          linarith only [hM0]
        calc
          Real.log 2 * α ≤ 1 * 1 :=
            mul_le_mul hLog2Le hαLt1.le hαPos.le zero_le_one
          _ ≤ 14 * ((M : ℝ) + 1) := by linarith only [hM1Ge]
      calc
        (D : ℝ) * (1 / 4 : ℝ) ≤ (D : ℝ) * (Real.log 2 / 2) := by
          nlinarith only [hLogTwoGe, hDPosR]
        _ ≤ ((M : ℝ) + 1) * Real.log (7 / (c * α)) := hHalf
        _ ≤ (37 / α ^ 2) * (11 * Real.log (Real.exp 1 / α)) :=
          mul_le_mul hM1Le hLogBound (Real.log_nonneg hGeOne) (by positivity)
    have hQuad : 1628 * (1 / α ^ 2) * Real.log (Real.exp 1 / α) =
        4 * ((37 / α ^ 2) * (11 * Real.log (Real.exp 1 / α))) := by ring
    linarith only [hFinal, hQuad]
  have hBdd : BddAbove {n : ℕ | ∃ τ : BinTree n _, IsFatShattered (absLinearClass d) α τ} :=
    ⟨Nat.floor (1628 * α ^ (-2 : ℝ) * Real.log (Real.exp 1 / α)),
      fun n ⟨τ, hτ⟩ ↦ Nat.le_floor (hDepth τ hτ)⟩
  refine ⟨hBdd, ?_⟩
  rw [seqFatShatteringNumber_def]
  have hNatLe : sSup {n : ℕ | ∃ τ : BinTree n _, IsFatShattered (absLinearClass d) α τ} ≤
      Nat.floor (1628 * α ^ (-2 : ℝ) * Real.log (Real.exp 1 / α)) :=
    csSup_le' fun n ⟨τ, hτ⟩ ↦ Nat.le_floor (hDepth τ hτ)
  exact le_trans (by exact_mod_cast hNatLe) (Nat.floor_le (by positivity))

/-- Example 2 (`\label{ex2}`, lines 1019–1034): unconditional, dimension-independent regret upper
bound for the Euclidean absolute-inner-product class
$\mathcal{H}_{\mathrm{abs}}(d) = \{\mathbf{x} \mapsto |\langle \mathbf{w}, \mathbf{x} \rangle| :
\mathbf{w} \in \mathcal{B}_2^d(1)\}$: there exists a universal constant $C > 0$ independent of
dimension $d$ and horizon $T \ge 2$ such that
$$r_T^a(\mathcal{H}_{\mathrm{abs}}(d)) \le C \, T^{2/3} (\log(e T))^2.$$ -/
theorem ex2_absLinear_seqRegret_le :
    ∃ C > 0, ∀ (d T : ℕ), 2 ≤ T →
      seqRegret T (absLinearClass d) ≤
        C * (T : ℝ) ^ (2 / 3 : ℝ) * (Real.log (Real.exp 1 * (T : ℝ))) ^ 2 := by
  obtain ⟨C₀, hC₀Pos, hFatAbs⟩ := seqFatShatteringNumber_absLinear_le
  refine ⟨2 + 2 * (18 * C₀ + 1), by positivity, fun d T hT ↦ ?_⟩
  have hTPos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hTGe2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hH_ne : (absLinearClass d).Nonempty := ⟨_, 0, by simp, rfl⟩
  have hH_bound : ∀ h ∈ absLinearClass d, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1 :=
    fun _ hh x ↦ absLinearClass_mem_Icc d hh x
  let α : ℝ := (T : ℝ) ^ (-1 / 3 : ℝ)
  have hαPos : 0 < α := Real.rpow_pos_of_pos hTPos _
  have hαLt1 : α < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
  have hInvLe : 1 / α ≤ (T : ℝ) := by
    have hEq : 1 / α = (T : ℝ) ^ (1 / 3 : ℝ) := by
      dsimp [α]; rw [one_div, ← Real.rpow_neg hTPos.le]; congr 1; norm_num
    rw [hEq]
    calc
      (T : ℝ) ^ (1 / 3 : ℝ) ≤ (T : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = (T : ℝ) := Real.rpow_one _
  obtain ⟨hBdd, hFatBound⟩ :=
    hFatAbs d (show α / 3 ∈ Set.Ioo (0 : ℝ) 1 from ⟨by positivity, by linarith⟩)
  obtain ⟨G, hGne, hGbound, hGcov, hLogCard⟩ :=
    log_fatShattering_cover_le T hT hH_bound hαPos hαLt1 hInvLe hBdd
  have hReg := @th1_fixed_alpha T _
    ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
    (absLinearClass d) hH_ne hH_bound G hGne hGbound α hαPos hGcov
  have hαT : α * (T : ℝ) = (T : ℝ) ^ (2 / 3 : ℝ) := by
    calc
      α * (T : ℝ) = (T : ℝ) ^ (-1 / 3 : ℝ) * (T : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (T : ℝ) ^ (-1 / 3 + 1 : ℝ) := (Real.rpow_add hTPos _ _).symm
      _ = (T : ℝ) ^ (2 / 3 : ℝ) := by congr 1; norm_num
  have hα3Pow : (α / 3) ^ (-2 : ℝ) = 9 * (T : ℝ) ^ (2 / 3 : ℝ) := by
    have h1 : (α / 3) ^ (-2 : ℝ) = 9 * α ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
        Real.rpow_neg hαPos.le, Real.rpow_natCast, Real.rpow_natCast]
      field_simp [hαPos.ne']; ring
    have h2 : α ^ (-2 : ℝ) = (T : ℝ) ^ (2 / 3 : ℝ) := by
      dsimp [α]; rw [← Real.rpow_mul hTPos.le]; congr 1; norm_num
    rw [h1, h2]
  have hLogArgLe : Real.exp 1 / (α / 3) ≤ (Real.exp 1 * (T : ℝ)) ^ 2 := by
    have hExpGe2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h3Le : (3 : ℝ) ≤ Real.exp 1 * (T : ℝ) := by nlinarith
    calc
      Real.exp 1 / (α / 3) = 3 * Real.exp 1 * (1 / α) := by ring
      _ ≤ 3 * Real.exp 1 * (T : ℝ) := mul_le_mul_of_nonneg_left hInvLe (by positivity)
      _ = 3 * (Real.exp 1 * (T : ℝ)) := by ring
      _ ≤ (Real.exp 1 * (T : ℝ)) * (Real.exp 1 * (T : ℝ)) :=
        mul_le_mul_of_nonneg_right h3Le (by positivity : 0 ≤ Real.exp 1 * (T : ℝ))
      _ = (Real.exp 1 * (T : ℝ)) ^ 2 := by ring
  have hLogLe : Real.log (Real.exp 1 / (α / 3)) ≤ 2 * Real.log (Real.exp 1 * (T : ℝ)) := by
    calc
      Real.log (Real.exp 1 / (α / 3)) ≤ Real.log ((Real.exp 1 * (T : ℝ)) ^ 2) :=
        Real.log_le_log (by positivity) hLogArgLe
      _ = 2 * Real.log (Real.exp 1 * (T : ℝ)) := by rw [Real.log_pow]; norm_num
  have hLogGe1 : 1 ≤ Real.log (Real.exp 1 * (T : ℝ)) := by
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 * (T : ℝ)) :=
        Real.log_le_log (Real.exp_pos 1) (by nlinarith [Real.exp_pos 1])
  have hT23Ge1 : 1 ≤ (T : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hDimAdd1 : (seqFatShatteringNumber (absLinearClass d) (α / 3) : ℝ) + 1 ≤
      (18 * C₀ + 1) * (T : ℝ) ^ (2 / 3 : ℝ) * Real.log (Real.exp 1 * (T : ℝ)) := by
    rw [hα3Pow] at hFatBound
    have h1 : C₀ * (9 * (T : ℝ) ^ (2 / 3 : ℝ)) * Real.log (Real.exp 1 / (α / 3)) ≤
        C₀ * (9 * (T : ℝ) ^ (2 / 3 : ℝ)) * (2 * Real.log (Real.exp 1 * (T : ℝ))) :=
      mul_le_mul_of_nonneg_left hLogLe (by positivity)
    have hOneLe : (1 : ℝ) ≤ (T : ℝ) ^ (2 / 3 : ℝ) * Real.log (Real.exp 1 * (T : ℝ)) := by nlinarith
    linarith [show C₀ * (9 * (T : ℝ) ^ (2 / 3 : ℝ)) * (2 * Real.log (Real.exp 1 * (T : ℝ))) =
        18 * C₀ * (T : ℝ) ^ (2 / 3 : ℝ) * Real.log (Real.exp 1 * (T : ℝ)) by ring]
  have hLogSqGe1 : 1 ≤ (Real.log (Real.exp 1 * (T : ℝ))) ^ 2 := by nlinarith
  calc
    seqRegret T (absLinearClass d) ≤ 2 * α * (T : ℝ) + Real.log (G.card : ℝ) := hReg
    _ ≤ 2 * (T : ℝ) ^ (2 / 3 : ℝ) * (Real.log (Real.exp 1 * (T : ℝ))) ^ 2 +
          ((18 * C₀ + 1) * (T : ℝ) ^ (2 / 3 : ℝ) * Real.log (Real.exp 1 * (T : ℝ))) *
            (2 * Real.log (Real.exp 1 * (T : ℝ))) := by
      rw [mul_assoc, hαT]
      refine add_le_add ?_ (le_trans hLogCard (mul_le_mul_of_nonneg_right hDimAdd1 (by linarith)))
      nlinarith
    _ = (2 + 2 * (18 * C₀ + 1)) * (T : ℝ) ^ (2 / 3 : ℝ) *
          (Real.log (Real.exp 1 * (T : ℝ))) ^ 2 := by ring

end Papers.arxiv_2205_03728
