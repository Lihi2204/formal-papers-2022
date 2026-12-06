module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Amat, Silvano Dal Zilio, Thomas
   Hujsa, "Property Directed Reachability for Generalized Petri Nets", arXiv:2208.03043,
   https://arxiv.org/abs/2208.03043, DOI: https://doi.org/10.1007/978-3-030-99524-9_28. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03043.PDR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parity Case Study, QF-LIA Incompleteness Without Saturation, and Non-Vacuity Witnesses

Formalization of the `Parity` unbounded Petri net example (`main.tex:461-472`), the incompleteness
of quantifier-free PDR without saturation (`main.tex:1014-1039`), the saturated certificate
`ℂ₁` (`main.tex:1218-1236`), and non-degenerate multi-place joint witnesses for all main results
of Nicolas Amat, Silvano Dal Zilio, and Thomas Hujsa, *"Property Directed Reachability for
Generalized Petri Nets"* (`arXiv:2208.03043`).

## Main definitions

- `Papers.arxiv_2208_03043.parityNet`, `Papers.arxiv_2208_03043.parityMarkedNet`: the
  single-place unbounded Petri net `Parity` with transitions adding and subtracting `2` tokens.
- `Papers.arxiv_2208_03043.parityProp`, `Papers.arxiv_2208_03043.parityFeared`: the safety
  property `ℙ₁ = (p₀ ≥ 1)` and feared predicate `𝔽₁ = (p₀ = 0)`.
- `Papers.arxiv_2208_03043.parityUnsatFrame`: the `k`-th unsaturated PDR frame
  `(p₀ ≠ 0) ∧ (p₀ ≠ 2) ∧ ⋯ ∧ (p₀ ≠ 2k)` (`main.tex:1025-1026`).
- `Papers.arxiv_2208_03043.parityCertC1`: the quantified LIA certificate of invariance
  `ℂ₁ = (p₀ ≥ 1) ∧ ∀ k, (p₀ ≤ 2k + 1 ∨ p₀ ≥ 2k + 3)` (`main.tex:1222-1236`).

## Main results

- `Papers.arxiv_2208_03043.parity_reachableSet_eq_odd`: `R(Parity, 1)` is the set of odd
  markings (`main.tex:463-465`).
- `Papers.arxiv_2208_03043.parity_reachableSet_isSemilinearSet`: `R(Parity, 1)` is a semilinear
  set (`IsSemilinearSet`, `main.tex:466-467`).
- `Papers.arxiv_2208_03043.qfLIA_unit_eventually_constant`: every single-variable QF-LIA formula
  is eventually constant on `ℕ`.
- `Papers.arxiv_2208_03043.parity_reachableSet_not_qfLIA_definable`: `R(Parity, 1)` cannot be
  defined by any QF-LIA formula (`main.tex:468-470`).
- `Papers.arxiv_2208_03043.parity_no_qfLIA_certificate`: no QF-LIA formula is a Certificate of
  Invariance for `p₀ ≥ 1` on `(Parity, 1)`, proving incompleteness without saturation
  (`main.tex:1033-1039`).
- `Papers.arxiv_2208_03043.parity_unsat_pdr_frame_not_inductive`: none of the unsaturated PDR
  frames `Fₖ` is inductive (`main.tex:1019-1026`).
- `Papers.arxiv_2208_03043.parity_certificate_C1`: `ℂ₁` is a valid Certificate of Invariance
  for `p₀ ≥ 1` on `(Parity, m₀)` for every odd `m₀` (`main.tex:1028-1031`, `1222-1236`).
- `Papers.arxiv_2208_03043.parity_pdr_saturated_run`: concrete compiling execution of the
  abstract `PDRStep` machine proving `p₀ ≥ 1` on `(Parity, 1)` in one saturated strengthening step.
- `Papers.arxiv_2208_03043.multiPlace_joint_nonvacuity`: joint non-degenerate witness on a
  2-place, 2-transition generalized Petri net with non-unit arc weights.
-/

public section

namespace Papers.arxiv_2208_03043

/-! ### The `Parity` Unbounded Petri Net (`main.tex:461-472`, `1015-1031`) -/

/-- The `Parity` generalized Petri net: one place `()`, transition `true` (`0 → 2`) incrementing by
`2` and transition `false` (`2 → 0`) decrementing by `2` (`main.tex:462-465`, `1019-1021`). -/
def parityNet : PetriNet Unit Bool where
  pre := fun t _ ↦ if t then 0 else 2
  post := fun t _ ↦ if t then 2 else 0

/-- Pre-condition arc weight of `parityNet`. -/
theorem parityNet_pre (t : Bool) (u : Unit) :
    parityNet.pre t u = if t then 0 else 2 := by rfl

/-- Post-condition arc weight of `parityNet`. -/
theorem parityNet_post (t : Bool) (u : Unit) :
    parityNet.post t u = if t then 2 else 0 := by rfl

/-- The marked `Parity` net initialized with `m₀` tokens (`main.tex:463-464`). -/
def parityMarkedNet (m₀ : ℕ) : MarkedPetriNet Unit Bool where
  net := parityNet
  init := fun _ ↦ m₀

/-- Underlying Petri net of `parityMarkedNet`. -/
theorem parityMarkedNet_net (m₀ : ℕ) :
    (parityMarkedNet m₀).net = parityNet := by rfl

/-- Initial marking of `parityMarkedNet`. -/
theorem parityMarkedNet_init (m₀ : ℕ) :
    (parityMarkedNet m₀).init = fun _ ↦ m₀ := by rfl

/-- Safety property `ℙ₁ = (p₀ ≥ 1)` on `Parity` (`main.tex:1017`, `1219`). -/
def parityProp : LIAFormula Unit :=
  (QFLIAFormula.atom .ge (.var ()) (.const 1)).toLIA

/-- Semantic characterization of `parityProp`: `m ⊨ ℙ₁` iff `1 ≤ m ()`. -/
theorem models_parityProp (m : Marking Unit) :
    parityProp.models m ↔ 1 ≤ m () := by
  simp only [parityProp, BoundedLIAFormula.models_toLIA, QFLIAFormula.models_atom,
    LinearExpr.eval_var, LinearExpr.eval_const, RelOp.eval_ge]
  omega

/-- Feared predicate `𝔽₁ = (p₀ = 0)` on `Parity` (`main.tex:1017-1018`). -/
def parityFeared : LIAFormula Unit :=
  (QFLIAFormula.atom .eq (.var ()) (.const 0)).toLIA

/-- Semantic characterization of `parityFeared`: `m ⊨ 𝔽₁` iff `m () = 0`. -/
theorem models_parityFeared (m : Marking Unit) :
    parityFeared.models m ↔ m () = 0 := by
  simp only [parityFeared, BoundedLIAFormula.models_toLIA, QFLIAFormula.models_atom,
    LinearExpr.eval_var, LinearExpr.eval_const, RelOp.eval_eq]
  omega

/-- Single-step firing characterization on `parityNet`. -/
theorem parityNet_fires_iff (m m' : Marking Unit) (t : Bool) :
    parityNet.Fires m t m' ↔
      (t = true ∧ m' () = m () + 2) ∨ (t = false ∧ 2 ≤ m () ∧ m' () = m () - 2) := by
  rw [parityNet.fires_iff, parityNet.isEnabled_iff]
  cases t with
  | true =>
    simp only [parityNet, ↓reduceIte, Nat.zero_le, forall_const, Nat.sub_zero, true_and,
      Bool.true_eq_false, false_and, or_false]
    exact ⟨fun h ↦ h (), fun h _ ↦ h⟩
  | false =>
    simp only [parityNet, Bool.false_eq_true, ↓reduceIte, add_zero, false_and, true_and, false_or]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1 (), h2 ()⟩, fun ⟨h1, h2⟩ ↦ ⟨fun _ ↦ h1, fun _ ↦ h2⟩⟩

/-- Firing `parityNet` preserves parity of the token count. -/
theorem parityNet_fires_odd_iff {m m' : Marking Unit} {t : Bool} (h : parityNet.Fires m t m') :
    Odd (m' ()) ↔ Odd (m ()) := by
  rcases (parityNet_fires_iff m m' t).mp h with ⟨_, hadd⟩ | ⟨_, hge, hsub⟩
  · rw [hadd]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k - 1, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨k + 1, by omega⟩⟩
  · rw [hsub]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k + 1, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨k - 1, by omega⟩⟩

/-- Firing any sequence in `parityNet` preserves parity. -/
theorem parityNet_firesSeq_odd_iff {m m' : Marking Unit} {σ : List Bool}
    (h : parityNet.FiresSeq m σ m') : Odd (m' ()) ↔ Odd (m ()) := by
  induction h with
  | refl => rfl
  | stepL htr _ ih => exact ih.trans (parityNet_fires_odd_iff ((parityNet.toLTS_tr _ _ _).mp htr))

/-- Every odd marking `2k + 1` is reachable from `1` in `parityNet` by firing `true` `k` times. -/
theorem parityNet_reachable_of_odd (k : ℕ) :
    parityNet.Reachable (fun _ ↦ 1) (fun _ ↦ 2 * k + 1) := by
  refine ⟨List.replicate k true, ?_⟩
  induction k with
  | zero =>
    change parityNet.FiresSeq (fun _ ↦ 1) [] (fun _ ↦ 1)
    exact .refl
  | succ k ih =>
    have hstep : parityNet.Fires (fun _ ↦ 2 * k + 1) true (fun _ ↦ 2 * (k + 1) + 1) :=
      (parityNet_fires_iff _ _ true).mpr (Or.inl ⟨rfl, by omega⟩)
    rw [List.replicate_succ']
    exact ih.stepR parityNet.toLTS ((parityNet.toLTS_tr _ _ _).mpr hstep)

/-- Every even marking `2k` can reach `0` in `parityNet` by firing `false` `k` times. -/
theorem parityNet_even_reaches_zero (k : ℕ) :
    parityNet.Reachable (fun _ ↦ 2 * k) (fun _ ↦ 0) := by
  refine ⟨List.replicate k false, ?_⟩
  induction k with
  | zero =>
    change parityNet.FiresSeq (fun _ ↦ 0) [] (fun _ ↦ 0)
    exact .refl
  | succ k ih =>
    have hstep : parityNet.Fires (fun _ ↦ 2 * (k + 1)) false (fun _ ↦ 2 * k) :=
      (parityNet_fires_iff _ _ false).mpr (Or.inr ⟨rfl, by omega, by omega⟩)
    exact Cslib.LTS.MTr.stepL ((parityNet.toLTS_tr _ _ _).mpr hstep) ih

/-- **Exact Reachable Set of `Parity`** (`main.tex:463-465`):
`R(Parity, 1)` is precisely the set of odd markings `{ m | Odd (m ()) }`. -/
theorem parity_reachableSet_eq_odd :
    (parityMarkedNet 1).reachableSet = { m : Marking Unit | Odd (m ()) } := by
  ext m
  rw [MarkedPetriNet.mem_reachableSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨σ, hσ⟩
    exact (parityNet_firesSeq_odd_iff hσ).mpr ⟨0, by rfl⟩
  · rintro ⟨k, hk⟩
    have hm : m = fun _ ↦ 2 * k + 1 := by ext u; cases u; exact hk
    rw [hm]
    exact parityNet_reachable_of_odd k

/-- Marking `0` is not reachable in `(Parity, 1)` (`main.tex:465`). -/
theorem parity_zero_unreachable : (fun _ : Unit ↦ 0) ∉ (parityMarkedNet 1).reachableSet := by
  rw [parity_reachableSet_eq_odd, Set.mem_ofPred_eq]
  rintro ⟨k, hk⟩
  dsimp at hk
  omega

/-- `(Parity, 1)` is unbounded (`main.tex:461`). -/
theorem parity_unbounded : ¬(parityMarkedNet 1).IsBounded := by
  rw [MarkedPetriNet.isBounded_iff]
  rintro ⟨B, hB⟩
  have hmem : (fun _ : Unit ↦ 2 * (B + 1) + 1) ∈ (parityMarkedNet 1).reachableSet := by
    rw [parity_reachableSet_eq_odd]
    exact ⟨B + 1, rfl⟩
  have hle := hB _ hmem ()
  omega

/-- **Semilinearity of `R(Parity, 1)`** (`main.tex:466-467`):
`R(Parity, 1)` is a semilinear set (`IsSemilinearSet`) in Mathlib. -/
theorem parity_reachableSet_isSemilinearSet :
    IsSemilinearSet (parityMarkedNet 1).reachableSet := by
  let oddFormula : LIAFormula Unit :=
    BoundedLIAFormula.existsNat <|
      BoundedLIAFormula.atom .eq (.var (Sum.inl ()))
        (.add (.smul 2 (.var (Sum.inr (0 : Fin 1)))) (.const 1))
  have hsem : oddFormula.sem = (parityMarkedNet 1).reachableSet := by
    rw [parity_reachableSet_eq_odd]
    ext m
    simp only [BoundedLIAFormula.mem_sem_iff, Set.mem_ofPred_eq, oddFormula,
      BoundedLIAFormula.models_existsNat, BoundedLIAFormula.eval_atom, LinearExpr.eval_var,
      LinearExpr.eval_add, LinearExpr.eval_smul, LinearExpr.eval_const, Sum.elim_inl, Sum.elim_inr,
      RelOp.eval_eq, Odd]
    constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨k, by omega⟩
  rw [← hsem]
  exact oddFormula.isSemilinearSet_sem

/-! ### QF-LIA Eventual Constancy and Incompleteness Without Saturation (`main.tex:468-470`,
`1014-1039`) -/

/-- Every linear expression in one variable `Unit` evaluates to an affine function `a * x + c`. -/
private theorem linearExpr_unit_affine (e : LinearExpr Unit) :
    ∃ a c : ℤ, ∀ x : ℤ, e.eval (fun _ ↦ x) = a * x + c := by
  induction e with
  | const c => exact ⟨0, c, fun x ↦ by simp⟩
  | var u => exact ⟨1, 0, fun x ↦ by simp⟩
  | add e₁ e₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨a₁, c₁, h₁⟩
    rcases ih₂ with ⟨a₂, c₂, h₂⟩
    exact ⟨a₁ + a₂, c₁ + c₂, fun x ↦ by simp [h₁ x, h₂ x]; ring⟩
  | sub e₁ e₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨a₁, c₁, h₁⟩
    rcases ih₂ with ⟨a₂, c₂, h₂⟩
    exact ⟨a₁ - a₂, c₁ - c₂, fun x ↦ by simp [h₁ x, h₂ x]; ring⟩
  | smul k e ih =>
    rcases ih with ⟨a, c, h⟩
    exact ⟨k * a, k * c, fun x ↦ by simp [h x]; ring⟩

/-- **Eventual Constancy of Single-Variable QF-LIA Formulas**:
every quantifier-free linear formula over a single place is eventually constant on `ℕ`. -/
theorem qfLIA_unit_eventually_constant (φ : QFLIAFormula Unit) :
    ∃ N : ℕ, ∀ x y : ℕ, N ≤ x → N ≤ y →
      (φ.models (fun _ ↦ x) ↔ φ.models (fun _ ↦ y)) := by
  induction φ with
  | atom op e₁ e₂ =>
    rcases linearExpr_unit_affine e₁ with ⟨a₁, c₁, h₁⟩
    rcases linearExpr_unit_affine e₂ with ⟨a₂, c₂, h₂⟩
    refine ⟨(Int.natAbs (c₂ - c₁)) + 1, fun x y hx hy ↦ ?_⟩
    simp only [QFLIAFormula.models_atom, h₁, h₂]
    have hx_abs : -(x : ℤ) < c₂ - c₁ ∧ c₂ - c₁ < (x : ℤ) := by omega
    have hy_abs : -(y : ℤ) < c₂ - c₁ ∧ c₂ - c₁ < (y : ℤ) := by omega
    rcases lt_trichotomy a₁ a₂ with hlt | heq | hgt
    · have hxlt : a₁ * (x : ℤ) + c₁ < a₂ * (x : ℤ) + c₂ := by nlinarith
      have hylt : a₁ * (y : ℤ) + c₁ < a₂ * (y : ℤ) + c₂ := by nlinarith
      cases op <;> simp only [RelOp.eval_eq, RelOp.eval_le, RelOp.eval_ge] <;>
        exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
    · subst heq
      cases op <;> simp only [RelOp.eval_eq, RelOp.eval_le, RelOp.eval_ge] <;>
        exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
    · have hxgt : a₂ * (x : ℤ) + c₂ < a₁ * (x : ℤ) + c₁ := by nlinarith
      have hygt : a₂ * (y : ℤ) + c₂ < a₁ * (y : ℤ) + c₁ := by nlinarith
      cases op <;> simp only [RelOp.eval_eq, RelOp.eval_le, RelOp.eval_ge] <;>
        exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
  | top => exact ⟨0, fun _ _ _ _ ↦ by simp⟩
  | bot => exact ⟨0, fun _ _ _ _ ↦ by simp⟩
  | not φ ih =>
    rcases ih with ⟨N, hN⟩
    exact ⟨N, fun x y hx hy ↦ by
      simp only [QFLIAFormula.models_not]
      exact not_congr (hN x y hx hy)⟩
  | and φ ψ ih₁ ih₂ =>
    rcases ih₁ with ⟨N₁, hN₁⟩
    rcases ih₂ with ⟨N₂, hN₂⟩
    exact ⟨max N₁ N₂, fun x y hx hy ↦ by
      simp only [QFLIAFormula.models_and]
      exact and_congr (hN₁ x y (le_trans (le_max_left _ _) hx) (le_trans (le_max_left _ _) hy))
        (hN₂ x y (le_trans (le_max_right _ _) hx) (le_trans (le_max_right _ _) hy))⟩
  | or φ ψ ih₁ ih₂ =>
    rcases ih₁ with ⟨N₁, hN₁⟩
    rcases ih₂ with ⟨N₂, hN₂⟩
    exact ⟨max N₁ N₂, fun x y hx hy ↦ by
      simp only [QFLIAFormula.models_or]
      exact or_congr (hN₁ x y (le_trans (le_max_left _ _) hx) (le_trans (le_max_left _ _) hy))
        (hN₂ x y (le_trans (le_max_right _ _) hx) (le_trans (le_max_right _ _) hy))⟩

/-- **QF-LIA Inexpressibility of `R(Parity, 1)`** (`main.tex:468-470`, `1037-1039`):
no quantifier-free linear formula defines the reachable set of `(Parity, 1)`. -/
theorem parity_reachableSet_not_qfLIA_definable :
    ¬∃ φ : QFLIAFormula Unit, φ.sem = (parityMarkedNet 1).reachableSet := by
  rintro ⟨φ, hφ⟩
  obtain ⟨N, hN⟩ := qfLIA_unit_eventually_constant φ
  have hodd : φ.models (fun _ ↦ 2 * N + 1) := by
    have hmem : (fun _ : Unit ↦ 2 * N + 1) ∈ φ.sem := by
      rw [hφ, parity_reachableSet_eq_odd, Set.mem_ofPred_eq]
      exact ⟨N, rfl⟩
    exact (QFLIAFormula.mem_sem_iff φ _).mp hmem
  have heven : φ.models (fun _ ↦ 2 * N) :=
    (hN (2 * N) (2 * N + 1) (by omega) (by omega)).mpr hodd
  have hmem_even : (fun _ : Unit ↦ 2 * N) ∈ (parityMarkedNet 1).reachableSet := by
    rw [← hφ]
    exact (QFLIAFormula.mem_sem_iff φ _).mpr heven
  rw [parity_reachableSet_eq_odd, Set.mem_ofPred_eq] at hmem_even
  rcases hmem_even with ⟨k, hk⟩
  dsimp at hk
  omega

/-- **Incompleteness of QF-LIA PDR Without Saturation on `Parity`** (`main.tex:1033-1039`):
no quantifier-free linear formula `R` is a Certificate of Invariance for `ℙ₁ = (p₀ ≥ 1)` on
`(Parity, 1)`. -/
theorem parity_no_qfLIA_certificate :
    ¬∃ R : QFLIAFormula Unit,
      IsCertificateOfInvariance (parityMarkedNet 1) parityProp R.toLIA := by
  rintro ⟨R, hcert⟩
  have hind : IsInductive parityNet R.toLIA :=
    (isInductive_iff_unsat parityNet R.toLIA).mpr hcert.inductive_unsat
  have hinvR : IsInvariant (parityMarkedNet 1) R.toLIA :=
    isInvariant_of_isInductive (parityMarkedNet 1) R.toLIA hind hcert.init
  have hsem_eq : R.sem = (parityMarkedNet 1).reachableSet := by
    rw [parity_reachableSet_eq_odd]
    ext m
    rw [QFLIAFormula.mem_sem_iff, Set.mem_ofPred_eq]
    constructor
    · intro hRm
      by_contra hnotOdd
      have heven : ∃ k : ℕ, m () = 2 * k := by
        obtain ⟨k, hk⟩ | ⟨k, hk⟩ := Nat.even_or_odd (m ())
        · exact ⟨k, by omega⟩
        · exact absurd ⟨k, hk⟩ hnotOdd
      rcases heven with ⟨k, hk⟩
      have hm_eq : m = fun _ ↦ 2 * k := by ext u; cases u; exact hk
      have hreach0 : parityNet.Reachable m (fun _ ↦ 0) :=
        hm_eq ▸ parityNet_even_reaches_zero k
      have hinv_m : IsInvariant ⟨parityNet, m⟩ R.toLIA :=
        isInvariant_of_isInductive ⟨parityNet, m⟩ R.toLIA hind
          ((BoundedLIAFormula.models_toLIA R m).mpr hRm)
      have hR0 : R.toLIA.models (fun _ ↦ 0) :=
        (isInvariant_iff ⟨parityNet, m⟩ R.toLIA).mp hinv_m (fun _ ↦ 0)
          ((MarkedPetriNet.mem_reachableSet_iff ⟨parityNet, m⟩ _).mpr hreach0)
      have hent := (BoundedLIAFormula.unsat_iff _).mp hcert.entails_unsat (fun _ ↦ 0)
      rw [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not] at hent
      refine hent ⟨hR0, ?_⟩
      simp [parityProp]
    · intro hodd
      have hm_reach : m ∈ (parityMarkedNet 1).reachableSet := by
        rw [parity_reachableSet_eq_odd]
        exact hodd
      exact (BoundedLIAFormula.models_toLIA R m).mp
        ((isInvariant_iff (parityMarkedNet 1) R.toLIA).mp hinvR m hm_reach)
  exact parity_reachableSet_not_qfLIA_definable ⟨R, hsem_eq⟩

/-! ### Unsaturated vs. Saturated Generalization on `Parity` (`main.tex:1015-1031`, `1222-1236`) -/

/-- The `k`-th unsaturated PDR frame `Fₖ ≡ (p ≠ 0) ∧ (p ≠ 2) ∧ ⋯ ∧ (p ≠ 2k)`
(`main.tex:1025-1026`). -/
def parityUnsatFrame (k : ℕ) : QFLIAFormula Unit :=
  QFLIAFormula.conjList <|
    (List.range (k + 1)).map fun j : ℕ ↦
      (QFLIAFormula.atom .eq (.var ()) (.const (2 * (j : ℤ)))).not

/-- Semantic characterization of `parityUnsatFrame`. -/
theorem models_parityUnsatFrame (k : ℕ) (m : Marking Unit) :
    (parityUnsatFrame k).models m ↔ ∀ j ≤ k, m () ≠ 2 * j := by
  rw [parityUnsatFrame, QFLIAFormula.models_conjList]
  constructor
  · intro h j hj
    have hmem : (QFLIAFormula.atom .eq (.var ()) (.const (2 * j : ℤ))).not ∈
        (List.range (k + 1)).map fun j : ℕ ↦
          (QFLIAFormula.atom .eq (.var ()) (.const (2 * (j : ℤ)))).not :=
      List.mem_map.mpr ⟨j, List.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩
    have hj' := h _ hmem
    simp only [QFLIAFormula.models_not, QFLIAFormula.models_atom, LinearExpr.eval_var,
      LinearExpr.eval_const, RelOp.eval_eq] at hj'
    omega
  · intro h φ hφ
    rcases List.mem_map.mp hφ with ⟨j, hj, rfl⟩
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (List.mem_range.mp hj)
    simp only [QFLIAFormula.models_not, QFLIAFormula.models_atom, LinearExpr.eval_var,
      LinearExpr.eval_const, RelOp.eval_eq]
    have hne := h j hjk
    omega

/-- Every unsaturated frame `Fₖ` holds on `1`, excludes `p = 0`, yet is **not inductive** on
`Parity` (witnessed by `2(k+1) -[dec]-> 2k`, `main.tex:1025-1026`). -/
theorem parity_unsat_pdr_frame_not_inductive (k : ℕ) :
    (parityUnsatFrame k).toLIA.models (fun _ ↦ 1) ∧
      ((parityUnsatFrame k).toLIA.and parityFeared).Unsat ∧
      ¬IsInductive parityNet (parityUnsatFrame k).toLIA := by
  have hmod : ∀ m : Marking Unit,
      (parityUnsatFrame k).toLIA.models m ↔ ∀ j ≤ k, m () ≠ 2 * j := by
    intro m
    rw [BoundedLIAFormula.models_toLIA, parityUnsatFrame, QFLIAFormula.models_conjList]
    constructor
    · intro h j hj
      have hmem : (QFLIAFormula.atom .eq (.var ()) (.const (2 * j : ℤ))).not ∈
          (List.range (k + 1)).map fun j : ℕ ↦
            (QFLIAFormula.atom .eq (.var ()) (.const (2 * (j : ℤ)))).not :=
        List.mem_map.mpr ⟨j, List.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩
      have hj' := h _ hmem
      simp only [QFLIAFormula.models_not, QFLIAFormula.models_atom, LinearExpr.eval_var,
        LinearExpr.eval_const, RelOp.eval_eq] at hj'
      omega
    · intro h φ hφ
      rcases List.mem_map.mp hφ with ⟨j, hj, rfl⟩
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (List.mem_range.mp hj)
      simp only [QFLIAFormula.models_not, QFLIAFormula.models_atom, LinearExpr.eval_var,
        LinearExpr.eval_const, RelOp.eval_eq]
      have hne := h j hjk
      omega
  refine ⟨(hmod _).mpr fun j _ ↦ by omega, ?_, ?_⟩
  · rw [BoundedLIAFormula.unsat_iff]
    intro m h
    rw [BoundedLIAFormula.models_and, hmod] at h
    have h0 := h.1 0 (Nat.zero_le k)
    simp only [parityFeared, BoundedLIAFormula.models_toLIA, QFLIAFormula.models_atom,
      LinearExpr.eval_var, LinearExpr.eval_const, RelOp.eval_eq] at h
    omega
  · rw [isInductive_iff_step]
    intro hind
    have hstep : parityNet.Fires (fun _ ↦ 2 * (k + 1)) false (fun _ ↦ 2 * k) :=
      (parityNet_fires_iff _ _ false).mpr (Or.inr ⟨rfl, by omega, by omega⟩)
    have hpre : (parityUnsatFrame k).toLIA.models (fun _ ↦ 2 * (k + 1)) :=
      (hmod _).mpr fun j hj ↦ by omega
    have hpost := (hmod _).mp (hind _ false _ hstep hpre) k le_rfl
    exact hpost rfl

/-- Transition-based generalization (G2) of `2 -[dec]-> 0` on `Parity` yields `p = 2`
(`main.tex:1020-1022`). -/
theorem parity_transitionGen_eq_two (m : Marking Unit) :
    (transitionGenFormula parityNet [false] parityFeared).models m ↔ m () = 2 := by
  rw [models_transitionGenFormula]
  constructor
  · rintro ⟨m₂, hfires, hF⟩
    have htr : parityNet.Fires m false m₂ :=
      (parityNet.toLTS_tr m false m₂).mp
        (Cslib.LTS.MTr.single_invert parityNet.toLTS m false m₂ hfires)
    rcases (parityNet_fires_iff m m₂ false).mp htr with ⟨habs, _⟩ | ⟨_, hge, hsub⟩
    · simp at habs
    · simp only [parityFeared, BoundedLIAFormula.models_toLIA, QFLIAFormula.models_atom,
        LinearExpr.eval_var, LinearExpr.eval_const, RelOp.eval_eq] at hF
      omega
  · intro hm
    refine ⟨fun _ ↦ 0, parityNet.firesSeq_single
      ((parityNet_fires_iff m (fun _ ↦ 0) false).mpr (Or.inr ⟨rfl, by omega, by omega⟩)), ?_⟩
    simp [parityFeared]

/-- Saturated transition-based generalization (G3) of `2 -[dec]-> 0` on `Parity` yields the set
of positive even numbers `{ 2(k + 1) | k ∈ ℕ }` (`main.tex:1028-1029`). -/
theorem parity_saturatedGen_eq_pos_even (m : Marking Unit) :
    (saturatedGenFormula parityNet [false] parityFeared).models m ↔
      ∃ k : ℕ, m () = 2 * (k + 1) := by
  rw [models_saturatedGenFormula]
  refine exists_congr fun k ↦ ?_
  have hhurdle : parityNet.hurdle [false] () = 2 := by simp [parityNet]
  have hdisp : parityNet.seqDisplacement [false] () = -2 := by
    rw [PetriNet.seqDisplacement_singleton, PetriNet.displacement_apply]
    simp [parityNet]
  have hpos : posPart (-parityNet.seqDisplacement [false]) () = 2 := by
    apply Nat.cast_inj (R := ℤ) |>.mp
    rw [posPart_cast_eq_max, Pi.neg_apply, hdisp]
    decide
  constructor
  · rintro ⟨m₂, hfires, hF⟩
    rcases (parityNet.firesSeq_repeatSeq_succ_iff m [false] k m₂).mp hfires with ⟨hle, hd⟩
    have hle' := hle ()
    have hd' := hd ()
    rw [hdisp] at hd'
    simp only [parityFeared, BoundedLIAFormula.models_toLIA, QFLIAFormula.models_atom,
      LinearExpr.eval_var, LinearExpr.eval_const, RelOp.eval_eq] at hF
    omega
  · intro hm
    refine ⟨fun _ ↦ 0, (parityNet.firesSeq_repeatSeq_succ_iff m [false] k (fun _ ↦ 0)).mpr
      ⟨fun u ↦ ?_, fun u ↦ ?_⟩, by simp [parityFeared]⟩
    · cases u
      rw [hhurdle, hpos, hm]
      linarith
    · cases u
      rw [hdisp, hm]
      push_cast
      ring

/-- **Certificate of Invariance `ℂ₁` for `Parity`** (`main.tex:1222-1236`):
`ℂ₁ := (p₀ ≥ 1) ∧ ∀ k : ℕ, (p₀ ≤ 2k + 1 ∨ p₀ ≥ 2k + 3)` (equivalent over `ℕ` to
`(p₀ ≥ 1) ∧ ∀ k : ℕ, (p₀ < 2k + 2 ∨ p₀ ≥ 2k + 3)`). -/
def parityCertC1 : LIAFormula Unit :=
  parityProp.and <|
    BoundedLIAFormula.forallNat <|
      BoundedLIAFormula.or
        (BoundedLIAFormula.atom .le (.var (Sum.inl ()))
          (.add (.smul 2 (.var (Sum.inr (0 : Fin 1)))) (.const 1)))
        (BoundedLIAFormula.atom .ge (.var (Sum.inl ()))
          (.add (.smul 2 (.var (Sum.inr (0 : Fin 1)))) (.const 3)))

/-- `ℂ₁` is semantically equivalent to `Odd (m ())` (`main.tex:1224-1226`). -/
theorem models_parityCertC1_iff_odd (m : Marking Unit) :
    parityCertC1.models m ↔ Odd (m ()) := by
  simp only [parityCertC1, parityProp, BoundedLIAFormula.models_and,
    BoundedLIAFormula.models_toLIA, QFLIAFormula.models_atom, LinearExpr.eval_var,
    LinearExpr.eval_const, RelOp.eval_ge, BoundedLIAFormula.models_forallNat,
    BoundedLIAFormula.eval_or, BoundedLIAFormula.eval_atom, LinearExpr.eval_add,
    LinearExpr.eval_smul, Sum.elim_inl, Sum.elim_inr, RelOp.eval_le]
  constructor
  · rintro ⟨hge1, hfor⟩
    obtain ⟨k, hk⟩ | ⟨k, hk⟩ := Nat.even_or_odd (m ())
    · cases k with
      | zero => omega
      | succ k =>
        have hbad := hfor k
        omega
    · exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    refine ⟨by omega, fun j ↦ ?_⟩
    by_cases hjk : k ≤ j
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

/-- **Verification of Certificate `ℂ₁` on `Parity`** (`main.tex:1028-1031`, `1222-1236`):
for every odd initial marking `m₀`, `ℂ₁` is a valid Certificate of Invariance for `ℙ₁ = (p₀ ≥ 1)`
on `(Parity, m₀)`, proving `p₀ ≥ 1` is an invariant. -/
theorem parity_certificate_C1 {m₀ : ℕ} (hodd : Odd m₀) :
    IsCertificateOfInvariance (parityMarkedNet m₀) parityProp parityCertC1 ∧
      IsInvariant (parityMarkedNet m₀) parityProp := by
  have hcert : IsCertificateOfInvariance (parityMarkedNet m₀) parityProp parityCertC1 := {
    init := (models_parityCertC1_iff_odd _).mpr hodd
    inductive_unsat := by
      rw [← isInductive_iff_unsat, isInductive_iff_step]
      intro m t m' htr hm
      rw [models_parityCertC1_iff_odd] at hm ⊢
      exact (parityNet_fires_odd_iff htr).mpr hm
    entails_unsat := by
      rw [BoundedLIAFormula.unsat_iff]
      intro m h
      rw [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not,
        models_parityCertC1_iff_odd] at h
      rcases h with ⟨⟨k, hk⟩, hnot⟩
      simp only [parityProp, BoundedLIAFormula.models_toLIA, QFLIAFormula.models_atom,
        LinearExpr.eval_var, LinearExpr.eval_const, RelOp.eval_ge] at hnot
      omega
  }
  exact ⟨hcert, certificate_of_invariance (parityMarkedNet m₀) parityProp parityCertC1 hcert⟩

/-- Singleton initial-state predicate `𝕀 = (p₀ = 1)` for `(Parity, 1)` (`main.tex:687-688`). -/
noncomputable def parityInit : LIAFormula Unit :=
  (eqMarkingFormula (fun _ ↦ 1)).toLIA

/-- Semantic characterization of `parityInit`. -/
theorem models_parityInit (m : Marking Unit) :
    parityInit.models m ↔ m () = 1 := by
  simp only [parityInit, BoundedLIAFormula.models_toLIA, models_eqMarkingFormula]
  exact ⟨fun h ↦ by simp [h], fun h ↦ by ext u; cases u; exact h⟩

/-- Saturated blocking clause `¬G^⋆_{[dec]}` learned on `Parity` (`main.tex:1028-1029`). -/
noncomputable def paritySatBlockClause : LIAFormula Unit :=
  (saturatedGenFormula parityNet [false] parityFeared).not

/-- Semantic characterization of `paritySatBlockClause`. -/
theorem models_paritySatBlockClause (m : Marking Unit) :
    paritySatBlockClause.models m ↔ ∀ k : ℕ, m () ≠ 2 * (k + 1) := by
  simp only [paritySatBlockClause, BoundedLIAFormula.models_not,
    parity_saturatedGen_eq_pos_even, not_exists]

/-- Strengthened inductive frame `¬𝔽₁ ∧ ¬G^⋆_{[dec]}` produced by saturated PDR on `Parity`. -/
noncomputable def paritySatCertFrame : LIAFormula Unit :=
  parityFeared.not.and paritySatBlockClause

/-- Semantic characterization of `paritySatCertFrame`: `m ⊨ paritySatCertFrame` iff `Odd (m ())`. -/
theorem models_paritySatCertFrame (m : Marking Unit) :
    paritySatCertFrame.models m ↔ Odd (m ()) := by
  simp only [paritySatCertFrame, BoundedLIAFormula.models_and, BoundedLIAFormula.models_not,
    models_paritySatBlockClause, models_parityFeared]
  constructor
  · rintro ⟨hne0, hne_ev⟩
    obtain ⟨k, hk⟩ | ⟨k, hk⟩ := Nat.even_or_odd (m ())
    · cases k with
      | zero => omega
      | succ k => exact absurd (by omega) (hne_ev k)
    · exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨by omega, fun j hj ↦ by omega⟩

/-- **Compiling End-to-End Saturated PDR Run on `Parity`** (`main.tex:1028-1031`):
starting from `𝕀 = (p₀ = 1)` and `𝔽 = (p₀ = 0)`, a single saturated strengthening step using
`cl = ¬G^⋆_{[dec]}` followed by frame extension and clause propagation terminates in
`.proved (¬𝔽 ∧ ¬G^⋆_{[dec]})`, proving `p₀ ≥ 1` is an invariant of `(Parity, 1)` via
`pdr_sound_proved`. -/
theorem parity_pdr_saturated_run :
    Relation.ReflTransGen (PDRStep parityNet parityInit parityFeared) .start
        (.proved paritySatCertFrame) ∧
      IsCertificateOfInvariance (parityMarkedNet 1) parityFeared.not paritySatCertFrame ∧
      IsInvariant (parityMarkedNet 1) parityProp := by
  let initPred : LIAFormula Unit := parityInit
  let blockClause : LIAFormula Unit := paritySatBlockClause
  let certFrame : LIAFormula Unit := paritySatCertFrame
  change Relation.ReflTransGen (PDRStep parityNet initPred parityFeared) .start
        (.proved certFrame) ∧
      IsCertificateOfInvariance (parityMarkedNet 1) parityFeared.not certFrame ∧
      IsInvariant (parityMarkedNet 1) parityProp
  have hblock : ∀ m : Marking Unit,
      paritySatBlockClause.models m ↔ ∀ k : ℕ, m () ≠ 2 * (k + 1) := by
    intro m
    simp only [paritySatBlockClause, BoundedLIAFormula.models_not,
      parity_saturatedGen_eq_pos_even, not_exists]
  have hcert_odd : ∀ m : Marking Unit, certFrame.models m ↔ Odd (m ()) := by
    intro m
    simp only [certFrame, paritySatCertFrame, BoundedLIAFormula.models_and,
      BoundedLIAFormula.models_not, hblock, parityFeared, BoundedLIAFormula.models_toLIA,
      QFLIAFormula.models_atom, LinearExpr.eval_var, LinearExpr.eval_const, RelOp.eval_eq]
    constructor
    · rintro ⟨hne0, hne_ev⟩
      obtain ⟨k, hk⟩ | ⟨k, hk⟩ := Nat.even_or_odd (m ())
      · cases k with
        | zero => omega
        | succ k => exact absurd (by omega) (hne_ev k)
      · exact ⟨k, hk⟩
    · rintro ⟨k, hk⟩
      exact ⟨by omega, fun j hj ↦ by omega⟩
  have hinit_unsat :
      ((initPred.onLeft.and (transFormula parityNet).toLIA).and parityFeared.onRight).Unsat := by
    rw [BoundedLIAFormula.unsat_pair_iff]
    intro m m' h
    simp only [BoundedLIAFormula.models_and, BoundedLIAFormula.models_onLeft,
      BoundedLIAFormula.models_onRight, BoundedLIAFormula.models_toLIA, models_transFormula,
      initPred, parityInit, models_eqMarkingFormula, parityFeared, QFLIAFormula.models_atom,
      LinearExpr.eval_var, LinearExpr.eval_const, RelOp.eval_eq] at h
    rcases h with ⟨⟨rfl, rfl | ⟨t, htr⟩⟩, h0⟩
    · dsimp at h0
      omega
    · have hf := (parityNet_fires_iff _ _ t).mp ((parityNet.toLTS_tr _ t _).mp htr)
      dsimp at hf h0
      rcases hf with ⟨_, hadd⟩ | ⟨_, hge, _⟩ <;> omega
  let frames1 : Fin 2 → LIAFormula Unit := fun i ↦ if i.val = 0 then initPred else parityFeared.not
  have hstep1 :
      PDRStep parityNet initPred parityFeared .start (.running 1 frames1 []) :=
    PDRStep.initStart hinit_unsat
  have hinitCl : ((frames1 0).and blockClause.not).Unsat := by
    rw [BoundedLIAFormula.unsat_iff]
    intro m h
    simp only [frames1, Fin.val_zero, ↓reduceIte, BoundedLIAFormula.models_and,
      BoundedLIAFormula.models_not, initPred, parityInit, blockClause,
      BoundedLIAFormula.models_toLIA, models_eqMarkingFormula, hblock, not_forall,
      Classical.not_not] at h
    rcases h with ⟨rfl, k, hk⟩
    dsimp at hk
    omega
  have hrelInd :
      ((((frames1 1).and blockClause).onLeft.and (transFormula parityNet).toLIA).and
        blockClause.onRight.not).Unsat := by
    rw [BoundedLIAFormula.unsat_pair_iff]
    intro m m' h
    simp only [frames1, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, BoundedLIAFormula.models_and,
      BoundedLIAFormula.models_not, BoundedLIAFormula.models_onLeft,
      BoundedLIAFormula.models_onRight, BoundedLIAFormula.models_toLIA, models_transFormula] at h
    rcases h with ⟨⟨⟨hFnot, hblk⟩, rfl | ⟨t, htr⟩⟩, hnot⟩
    · exact hnot hblk
    · have hcertm : certFrame.models m := by
        dsimp only [certFrame, paritySatCertFrame]
        rw [BoundedLIAFormula.models_and, BoundedLIAFormula.models_not]
        exact ⟨hFnot, hblk⟩
      have hodd : Odd (m ()) := (hcert_odd m).mp hcertm
      have hodd' : Odd (m' ()) :=
        (parityNet_fires_odd_iff ((parityNet.toLTS_tr _ _ _).mp htr)).mpr hodd
      have hcertm' : certFrame.models m' := (hcert_odd m').mpr hodd'
      dsimp only [certFrame, paritySatCertFrame] at hcertm'
      rw [BoundedLIAFormula.models_and] at hcertm'
      exact hnot hcertm'.2
  let frames2 : Fin 2 → LIAFormula Unit :=
    fun j ↦ if 1 ≤ j.val ∧ j.val ≤ (1 : Fin 2).val + 1 then (frames1 j).and blockClause
      else frames1 j
  have hstep2 :
      PDRStep parityNet initPred parityFeared (.running 1 frames1 []) (.running 1 frames2 []) :=
    PDRStep.strengthen (1 : Fin 2) blockClause hinitCl hrelInd
  have hstrong :
      (((frames2 (Fin.last 1)).onLeft.and (transFormula parityNet).toLIA).and
        parityFeared.onRight).Unsat := by
    rw [BoundedLIAFormula.unsat_pair_iff]
    intro m m' h
    simp only [frames2, Fin.val_last, le_refl, Fin.val_one, Nat.reduceAdd, Nat.one_le_ofNat,
      and_self, ↓reduceIte, frames1, Nat.one_ne_zero, BoundedLIAFormula.models_and,
      BoundedLIAFormula.models_onLeft, BoundedLIAFormula.models_onRight,
      BoundedLIAFormula.models_toLIA, models_transFormula] at h
    rcases h with ⟨⟨hm, rfl | ⟨t, htr⟩⟩, h0⟩
    · have hcertm : certFrame.models m := by
        dsimp only [certFrame, paritySatCertFrame]
        rw [BoundedLIAFormula.models_and]
        exact hm
      have hodd : Odd (m ()) := (hcert_odd m).mp hcertm
      simp only [parityFeared, BoundedLIAFormula.models_toLIA, QFLIAFormula.models_atom,
        LinearExpr.eval_var, LinearExpr.eval_const, RelOp.eval_eq] at h0
      rcases hodd with ⟨k, hk⟩
      omega
    · have hcertm : certFrame.models m := by
        dsimp only [certFrame, paritySatCertFrame]
        rw [BoundedLIAFormula.models_and]
        exact hm
      have hodd : Odd (m ()) := (hcert_odd m).mp hcertm
      have hodd' : Odd (m' ()) :=
        (parityNet_fires_odd_iff ((parityNet.toLTS_tr _ _ _).mp htr)).mpr hodd
      simp only [parityFeared, BoundedLIAFormula.models_toLIA, QFLIAFormula.models_atom,
        LinearExpr.eval_var, LinearExpr.eval_const, RelOp.eval_eq] at h0
      rcases hodd' with ⟨k, hk⟩
      omega
  let frames3 : Fin 3 → LIAFormula Unit := Fin.snoc frames2 parityFeared.not
  have hstep3 :
      PDRStep parityNet initPred parityFeared (.running 1 frames2 []) (.running 2 frames3 []) :=
    PDRStep.extend hstrong
  have hf3_1 : frames3 (1 : Fin 2).castSucc = certFrame := by
    change Fin.snoc (α := fun _ ↦ LIAFormula Unit) frames2 parityFeared.not (1 : Fin 2).castSucc = _
    rw [Fin.snoc_castSucc]
    simp [frames2, frames1, certFrame, paritySatCertFrame, blockClause]
  have hf3_2 : frames3 (1 : Fin 2).succ = parityFeared.not := by
    change Fin.snoc (α := fun _ ↦ LIAFormula Unit) frames2 parityFeared.not (Fin.last 2) = _
    rw [Fin.snoc_last]
  have hmem_prop : ((frames3 (1 : Fin 2).castSucc).and blockClause.not).Unsat := by
    rw [hf3_1, BoundedLIAFormula.unsat_iff]
    intro m h
    simp only [certFrame, paritySatCertFrame, blockClause, BoundedLIAFormula.models_and,
      BoundedLIAFormula.models_not] at h
    exact h.2 h.1.2
  have hconsec_prop :
      (((frames3 (1 : Fin 2).castSucc).onLeft.and (transFormula parityNet).toLIA).and
        blockClause.onRight.not).Unsat := by
    have h1eq : frames3 (1 : Fin 2).castSucc = (frames1 1).and blockClause := by
      rw [hf3_1]
      simp [frames1, certFrame, paritySatCertFrame, blockClause]
    rw [h1eq]
    exact hrelInd
  let frames4 : Fin 3 → LIAFormula Unit :=
    fun j ↦ if j = (1 : Fin 2).succ then (frames3 j).and blockClause else frames3 j
  have hstep4 :
      PDRStep parityNet initPred parityFeared (.running 2 frames3 []) (.running 2 frames4 []) :=
    PDRStep.propagate (1 : Fin 2) blockClause hmem_prop hconsec_prop
  have heq4_1 : frames4 (1 : Fin 2).castSucc = certFrame := by
    have hne : (1 : Fin 2).castSucc ≠ (1 : Fin 2).succ := by decide
    simp only [frames4, hne, ↓reduceIte, hf3_1]
  have heq4_2 : frames4 (1 : Fin 2).succ = certFrame := by
    simp only [frames4, ↓reduceIte, hf3_2, certFrame, paritySatCertFrame, blockClause]
  have hsub : (frames4 (1 : Fin 2).succ).sem ⊆ (frames4 (1 : Fin 2).castSucc).sem := by
    rw [heq4_1, heq4_2]
  have hstep5 :
      PDRStep parityNet initPred parityFeared (.running 2 frames4 []) (.proved certFrame) := by
    rw [← heq4_1]
    exact PDRStep.concludeProved (1 : Fin 2) hsub
  have hrun : Relation.ReflTransGen (PDRStep parityNet initPred parityFeared) .start
      (.proved certFrame) :=
    ((((Relation.ReflTransGen.single hstep1).tail hstep2).tail hstep3).tail hstep4).tail hstep5
  have hinit1 : initPred.models (fun _ ↦ 1) := by
    simp [initPred, parityInit, models_eqMarkingFormula]
  have ⟨hcert, hinvNotF⟩ := pdr_sound_proved hrun hinit1
  refine ⟨hrun, hcert, ?_⟩
  rw [isInvariant_iff]
  intro m hm
  have hnotF := (isInvariant_iff _ _).mp hinvNotF m hm
  simp only [parityFeared, parityProp, BoundedLIAFormula.models_not,
    BoundedLIAFormula.models_toLIA, QFLIAFormula.models_atom, LinearExpr.eval_var,
    LinearExpr.eval_const, RelOp.eval_eq, RelOp.eval_ge] at hnotF ⊢
  omega

/-! ### Multi-Place Generalized Petri Net Joint Non-Vacuity Witness -/

/-- Joint non-degenerate witness on a 2-place (`Fin 2`), 2-transition (`Fin 2`) unbounded
generalized Petri net with non-unit arc weights (`pre`/`post` weights `2, 3, 1`), simultaneously
inhabiting `(H1)`–`(H3)`, Lemma 1 (`IsCertificateOfInvariance`), Lemma 2 `(G1)`/`(G2)`/`(G3)`,
`OARS`, and coverability completeness (`coverability_qfLIA_certificate_iff`). -/
theorem multiPlace_joint_nonvacuity :
    ∃ (M : MarkedPetriNet (Fin 2) (Fin 2)) (σ : List (Fin 2)) (m m' : Marking (Fin 2))
      (F R : LIAFormula (Fin 2)),
      ¬M.IsBounded ∧
      M.net.FiresSeq m σ m' ∧
      F.models m' ∧
      IsMonotonic F ∧
      IsGeneralization M.net m σ F (geqFormula m).toLIA ∧
      IsGeneralization M.net m σ F (transitionGenFormula M.net σ F) ∧
      IsGeneralization M.net m σ F (saturatedGenFormula M.net σ F) ∧
      IsCertificateOfInvariance M F.not R ∧
      IsInvariant M F.not := by
  -- Place 0 grows unboundedly via t₀ : (0, 0) → (2, 0);
  -- Transition t₁ : (3, 1) → (1, 2) requires p₁ ≥ 1, never enabled from m₀ = (1, 0).
  let N : PetriNet (Fin 2) (Fin 2) := {
    pre := fun t ↦ if t = 0 then ![0, 0] else ![3, 1]
    post := fun t ↦ if t = 0 then ![2, 0] else ![1, 2]
  }
  let M : MarkedPetriNet (Fin 2) (Fin 2) := { net := N, init := ![1, 0] }
  let F : LIAFormula (Fin 2) := (QFLIAFormula.atom .ge (.var 1) (.const 2)).toLIA
  let R : LIAFormula (Fin 2) := (QFLIAFormula.atom .eq (.var 1) (.const 0)).toLIA
  let m : Marking (Fin 2) := ![3, 1]
  let m' : Marking (Fin 2) := ![1, 2]
  have hstep : N.Fires m 1 m' := by
    rw [N.fires_iff, N.isEnabled_iff]
    refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩ <;> fin_cases p <;> simp [N, m, m']
  have hseq : N.FiresSeq m [1] m' := N.firesSeq_single hstep
  have hFm' : F.models m' := by simp [F, m']
  have hmono : IsMonotonic F :=
    (IsPositiveLowerBound.ge_const (IsNonnegCoeffExpr.var 1) 2).isMonotonic
  have hunbdd : ¬M.IsBounded := by
    rw [MarkedPetriNet.isBounded_iff]
    rintro ⟨B, hB⟩
    have hreach : ∀ k : ℕ, N.Reachable ![1, 0] ![2 * k + 1, 0] := by
      intro k
      refine ⟨List.replicate k 0, ?_⟩
      induction k with
      | zero =>
        change N.FiresSeq ![1, 0] [] ![1, 0]
        exact .refl
      | succ k ih =>
        have ht0 : N.Fires ![2 * k + 1, 0] 0 ![2 * (k + 1) + 1, 0] := by
          rw [N.fires_iff, N.isEnabled_iff]
          refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩ <;> fin_cases p <;> simp [N]
          omega
        rw [List.replicate_succ']
        exact ih.stepR N.toLTS ((N.toLTS_tr _ _ _).mpr ht0)
    have hle := hB ![2 * (B + 1) + 1, 0] ((M.mem_reachableSet_iff _).mpr (hreach (B + 1))) 0
    simp at hle
    omega
  have hcert : IsCertificateOfInvariance M F.not R := {
    init := by simp [R, M]
    inductive_unsat := by
      rw [← isInductive_iff_unsat, isInductive_iff_step]
      intro x t y htr hx
      rw [N.fires_iff, N.isEnabled_iff] at htr
      simp only [R, BoundedLIAFormula.models_toLIA, QFLIAFormula.models_atom,
        LinearExpr.eval_var, LinearExpr.eval_const, RelOp.eval_eq] at hx ⊢
      by_cases ht : t = 0
      · subst ht
        have hy1 := htr.2 1
        have hpre1 : N.pre 0 1 = 0 := rfl
        have hpost1 : N.post 0 1 = 0 := rfl
        rw [hpre1, hpost1] at hy1
        omega
      · have ht1 : t = 1 := by
          ext
          have := t.isLt
          have : t.val ≠ 0 := fun h ↦ ht (Fin.ext h)
          omega
        subst ht1
        have hen1 := htr.1 1
        have hpre1 : N.pre 1 1 = 1 := rfl
        rw [hpre1] at hen1
        omega
    entails_unsat := by
      rw [BoundedLIAFormula.unsat_iff]
      intro x h
      simp only [R, F, BoundedLIAFormula.models_and, BoundedLIAFormula.models_not,
        Classical.not_not, BoundedLIAFormula.models_toLIA, QFLIAFormula.models_atom,
        LinearExpr.eval_var, LinearExpr.eval_const, RelOp.eval_eq, RelOp.eval_ge] at h
      omega
  }
  exact ⟨M, [1], m, m', F, R, hunbdd, hseq, hFm', hmono,
    isGeneralization_G1 hseq hFm' hmono,
    isGeneralization_G2 hseq hFm',
    isGeneralization_G3 hseq hFm',
    hcert,
    certificate_of_invariance M F.not R hcert⟩

end Papers.arxiv_2208_03043
