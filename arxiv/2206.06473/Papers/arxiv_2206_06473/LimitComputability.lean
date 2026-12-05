module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sven Neth, "A Dilemma for Solomonoff
   Prediction", arXiv:2206.06473 (v1), https://arxiv.org/abs/2206.06473, DOI:
   https://doi.org/10.1017/psa.2022.72. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_06473.PutnamAndDilemma

/-!
# Limit-Computability, Non-Semi-Computability, and Joint-Hypothesis Witnesses

This module formalizes limit-computability, non-semi-computability (neither left-c.e. nor
right-c.e.) of the normalized Solomonoff prior $\Lambda_U$ and the Solomonoff predictor
$\lambda_U(xb \mid x)$ (Section 4, line 247 and Footnote 23, line 278 of Sven Neth, *"A Dilemma
for Solomonoff Prediction"*, `arXiv:2206.06473v1`), exact-ratio agreement of Putnam's diagonal
rule, short-run UTM disagreement, and non-degenerate joint-hypothesis witnesses on binary Cantor
space `ℕ → Bool`, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2206_06473

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### 1. Limit-Computability and Left-C.E. Monotone Approximation Extraction -/

section LimitComputabilityDefs

/-- A real-valued word function `f : List Bool → ℝ` is **limit-computable** if there is a
computable sequence of rational word functions `g : ℕ → List Bool → ℚ` converging pointwise to `f`.
-/
@[expose] def IsLimitComputableWordFn (f : List Bool → ℝ) : Prop :=
  ∃ g : ℕ → List Bool → ℚ, Computable₂ g ∧
    ∀ x : List Bool, Filter.Tendsto (fun s ↦ (g s x : ℝ)) Filter.atTop (nhds (f x))

/-- Definitional unfolding of `IsLimitComputableWordFn`. -/
theorem isLimitComputableWordFn_def (f : List Bool → ℝ) :
    IsLimitComputableWordFn f =
      (∃ g : ℕ → List Bool → ℚ, Computable₂ g ∧
        ∀ x : List Bool, Filter.Tendsto (fun s ↦ (g s x : ℝ)) Filter.atTop (nhds (f x))) := rfl

/-- Logical equivalence unfolding `IsLimitComputableWordFn`. -/
@[simp, grind =]
theorem isLimitComputableWordFn_iff {f : List Bool → ℝ} :
    IsLimitComputableWordFn f ↔
      ∃ g : ℕ → List Bool → ℚ, Computable₂ g ∧
        ∀ x : List Bool, Filter.Tendsto (fun s ↦ (g s x : ℝ)) Filter.atTop (nhds (f x)) := Iff.rfl

/-- A binary predictor `f : List Bool → Bool → ℝ` is **limit-computable** if there is a
computable sequence of rational predictors `g : ℕ → List Bool × Bool → ℚ` converging pointwise
to `f`. -/
@[expose] def IsLimitComputablePredictor (f : List Bool → Bool → ℝ) : Prop :=
  ∃ g : ℕ → List Bool × Bool → ℚ, Computable₂ g ∧
    ∀ (x : List Bool) (b : Bool),
      Filter.Tendsto (fun s ↦ (g s (x, b) : ℝ)) Filter.atTop (nhds (f x b))

/-- Definitional unfolding of `IsLimitComputablePredictor`. -/
theorem isLimitComputablePredictor_def (f : List Bool → Bool → ℝ) :
    IsLimitComputablePredictor f =
      (∃ g : ℕ → List Bool × Bool → ℚ, Computable₂ g ∧
        ∀ (x : List Bool) (b : Bool),
          Filter.Tendsto (fun s ↦ (g s (x, b) : ℝ)) Filter.atTop (nhds (f x b))) := rfl

/-- Logical equivalence unfolding `IsLimitComputablePredictor`. -/
@[simp, grind =]
theorem isLimitComputablePredictor_iff {f : List Bool → Bool → ℝ} :
    IsLimitComputablePredictor f ↔
      ∃ g : ℕ → List Bool × Bool → ℚ, Computable₂ g ∧
        ∀ (x : List Bool) (b : Bool),
          Filter.Tendsto (fun s ↦ (g s (x, b) : ℝ)) Filter.atTop (nhds (f x b)) := Iff.rfl

/-- A real-valued function `f : α → ℝ` is **right-c.e.** (upper semi-computable) if the strict
upper cut `{(a, q) | f a < q}` is recursively enumerable. -/
@[expose] def IsRightCE {α : Type*} [Primcodable α] (f : α → ℝ) : Prop :=
  REPred (fun p : α × ℚ ↦ f p.1 < (p.2 : ℝ))

/-- Definitional unfolding of `IsRightCE`. -/
theorem isRightCE_def {α : Type*} [Primcodable α] (f : α → ℝ) :
    IsRightCE f = REPred (fun p : α × ℚ ↦ f p.1 < (p.2 : ℝ)) := rfl

/-- Logical equivalence unfolding `IsRightCE`. -/
@[simp, grind =]
theorem isRightCE_iff {α : Type*} [Primcodable α] {f : α → ℝ} :
    IsRightCE f ↔ REPred (fun p : α × ℚ ↦ f p.1 < (p.2 : ℝ)) := Iff.rfl

private lemma computable₂_ratMax : Computable₂ (max : ℚ → ℚ → ℚ) := by
  classical
  exact Computable₂.mk <| (Computable.cond Computability.computablePred_rat_le.decide
    Computable.snd Computable.fst).of_eq fun p ↦ by
    rw [max_def]; by_cases h : p.1 ≤ p.2 <;> simp [h]

private abbrev pEncode {α : Type*} [Primcodable α] (a : α) : ℕ :=
  @Encodable.encode α Primcodable.toEncodable a

private abbrev pDecode (α : Type*) [Primcodable α] (n : ℕ) : Option α :=
  @Encodable.decode α Primcodable.toEncodable n

private def stageCandRat (c : Nat.Partrec.Code) (s : ℕ) (x : List Bool) (n : ℕ) : ℚ :=
  match pDecode ℚ n with
  | none => 0
  | some q => bif (c.evaln s (pEncode (x, q))).isSome then max 0 q else 0

private lemma computable_stageCandRat (c : Nat.Partrec.Code) :
    Computable (fun p : (ℕ × List Bool) × ℕ ↦ stageCandRat c p.1.1 p.1.2 p.2) := by
  have heval : PrimrecPred (fun u : ((ℕ × List Bool) × ℕ) × ℚ ↦
      (c.evaln u.1.1.1 (pEncode (u.1.1.2, u.2))).isSome = true) :=
    Primrec.eq.comp (Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
      (((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair (Primrec.const c)).pair
        (Primrec.encode.comp
          ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd)))))
      (Primrec.const true)
  have hsome : Computable₂ (fun (p : (ℕ × List Bool) × ℕ) (q : ℚ) ↦
      bif (c.evaln p.1.1 (pEncode (p.1.2, q))).isSome then max (0 : ℚ) q else 0) :=
    Computable₂.mk <| (Computable.cond heval.decide.to_comp
      (computable₂_ratMax.comp (Computable.const 0) Computable.snd) (Computable.const 0)).of_eq
      fun _ ↦ rfl
  refine (Computable.option_casesOn (Primrec.decode.to_comp.comp Computable.snd)
    (Computable.const 0) hsome).of_eq fun ⟨⟨s, x⟩, n⟩ ↦ ?_
  dsimp only [stageCandRat]
  cases h : (@Encodable.decode ℚ Primcodable.toEncodable n) <;> simp only [pDecode, h]

private def leftCEApproxAux (c : Nat.Partrec.Code) (s : ℕ) (x : List Bool) : ℕ → ℚ
  | 0 => 0
  | k + 1 => max (leftCEApproxAux c s x k) (stageCandRat c s x k)

private def leftCEApprox (c : Nat.Partrec.Code) (s : ℕ) (x : List Bool) : ℚ :=
  leftCEApproxAux c s x s

private lemma computable_leftCEApprox (c : Nat.Partrec.Code) : Computable₂ (leftCEApprox c) := by
  have hcand := computable_stageCandRat c
  generalize hcand_eq : (fun p : (ℕ × List Bool) × ℕ ↦ stageCandRat c p.1.1 p.1.2 p.2) =
    candFn at hcand ⊢
  have hstep : Computable₂ (fun (p : ℕ × List Bool) (q : ℕ × ℚ) ↦ max q.2 (candFn (p, q.1))) :=
    Computable₂.mk <| computable₂_ratMax.comp (Computable.snd.comp Computable.snd)
      (hcand.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))
  refine Computable₂.mk <| (Computable.nat_rec Computable.fst (Computable.const 0) hstep).of_eq
    fun ⟨s, x⟩ ↦ ?_
  dsimp only [leftCEApprox, id_eq]
  suffices h : ∀ k : ℕ,
      Nat.rec (motive := fun _ ↦ ℚ) 0 (fun n acc ↦ max acc (candFn ((s, x), n))) k =
        leftCEApproxAux c s x k from h s
  intro k; induction k with
  | zero => rfl
  | succ k ih =>
    change max _ (candFn ((s, x), k)) = max (leftCEApproxAux c s x k) (stageCandRat c s x k)
    rw [ih, ← hcand_eq]

private lemma leftCEApproxAux_nonneg (c : Nat.Partrec.Code) (s : ℕ) (x : List Bool) (k : ℕ) :
    0 ≤ leftCEApproxAux c s x k := by
  induction k with | zero => exact le_rfl | succ k ih => exact ih.trans (le_max_left _ _)

private lemma stageCandRat_le_leftCEApproxAux (c : Nat.Partrec.Code) (s : ℕ) (x : List Bool)
    {n k : ℕ} (hn : n < k) : stageCandRat c s x n ≤ leftCEApproxAux c s x k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
    · exact (ih hlt).trans (le_max_left _ _)
    · exact le_max_right _ _

private lemma leftCEApproxAux_cast_le_of_forall (c : Nat.Partrec.Code) (s : ℕ) (x : List Bool)
    (k : ℕ) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ n < k, (stageCandRat c s x n : ℝ) ≤ B) :
    (leftCEApproxAux c s x k : ℝ) ≤ B := by
  induction k with
  | zero => simpa [leftCEApproxAux] using hB0
  | succ k ih =>
    dsimp only [leftCEApproxAux]; rw [Rat.cast_max]
    exact max_le (ih fun n hn ↦ hB n (Nat.lt_succ_of_lt hn)) (hB k (Nat.lt_succ_self k))

private lemma stageCandRat_mono (c : Nat.Partrec.Code) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂)
    (x : List Bool) (n : ℕ) : stageCandRat c s₁ x n ≤ stageCandRat c s₂ x n := by
  dsimp only [stageCandRat]
  rcases pDecode ℚ n with _ | q
  · exact le_rfl
  · dsimp only
    cases h1 : (c.evaln s₁ (pEncode (x, q))).isSome
    · cases (c.evaln s₂ (pEncode (x, q))).isSome <;> simp
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h1
      have hv2 := Nat.Partrec.Code.evaln_mono (k₁ := s₁) (k₂ := s₂) hs (Option.mem_def.mpr hv)
      rw [Option.mem_def.mp hv2]; exact le_rfl

/-- Every nonnegative left-c.e. word function `f : List Bool → ℝ` admits a computable
nondecreasing rational sequence `g : ℕ → List Bool → ℚ` with `0 ≤ g s x ≤ f x` converging
pointwise to `f x`. -/
theorem exists_computable_monotone_rat_tendsto_of_isLeftCE {f : List Bool → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf : Computability.IsLeftCE f) :
    ∃ g : ℕ → List Bool → ℚ, Computable₂ g ∧
      (∀ x, Monotone (fun s ↦ g s x)) ∧
      (∀ s x, 0 ≤ g s x) ∧
      (∀ s x, (g s x : ℝ) ≤ f x) ∧
      (∀ x, Filter.Tendsto (fun s ↦ (g s x : ℝ)) Filter.atTop (nhds (f x))) := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.bind_decode₂_iff.mp hf)
  have hdom : ∀ (x : List Bool) (q : ℚ),
      (q : ℝ) < f x ↔ ∃ k : ℕ, (c.evaln k (pEncode (x, q))).isSome = true := fun x q ↦ by
    have hd : (c.eval (pEncode (x, q))).Dom ↔ (q : ℝ) < f x := by
      have hq := congr_arg Part.Dom (congr_fun hc (pEncode (x, q)))
      rw [@Encodable.decode₂_encode (List Bool × ℚ) Primcodable.toEncodable (x, q)] at hq
      simpa [Part.assert] using hq
    rw [← hd, Part.dom_iff_mem]
    simp only [Nat.Partrec.Code.evaln_complete, Option.mem_def, Option.isSome_iff_exists]
    exact ⟨fun ⟨v, k, hk⟩ ↦ ⟨k, v, hk⟩, fun ⟨k, v, hk⟩ ↦ ⟨v, k, hk⟩⟩
  have hmono_real : ∀ (x : List Bool) {s₁ s₂ : ℕ}, s₁ ≤ s₂ →
      (leftCEApprox c s₁ x : ℝ) ≤ (leftCEApprox c s₂ x : ℝ) := fun x s₁ s₂ hs ↦
    leftCEApproxAux_cast_le_of_forall c s₁ x s₁
      (Rat.cast_nonneg.mpr (leftCEApproxAux_nonneg c s₂ x s₂)) fun n hn ↦
      Rat.cast_le.mpr ((stageCandRat_mono c hs x n).trans
        (stageCandRat_le_leftCEApproxAux c s₂ x (hn.trans_le hs)))
  have hub : ∀ (s : ℕ) (x : List Bool), (leftCEApprox c s x : ℝ) ≤ f x := fun s x ↦
    leftCEApproxAux_cast_le_of_forall c s x s (hf_nonneg x) fun n _ ↦ by
      dsimp only [stageCandRat]
      rcases pDecode ℚ n with _ | q
      · simpa using hf_nonneg x
      · dsimp only
        cases hev : (c.evaln s (pEncode (x, q))).isSome
        · simpa using hf_nonneg x
        · rw [Bool.cond_true, Rat.cast_max, Rat.cast_zero]
          exact max_le (hf_nonneg x) ((hdom x q).mpr ⟨s, hev⟩).le
  refine ⟨leftCEApprox c, computable_leftCEApprox c,
    fun x _ _ hs ↦ Rat.cast_le.mp (hmono_real x hs),
    fun s x ↦ leftCEApproxAux_nonneg c s x s, hub, fun x ↦ ?_⟩
  have hbdd : BddAbove (Set.range (fun s ↦ (leftCEApprox c s x : ℝ))) :=
    ⟨f x, Set.forall_mem_range.mpr fun s ↦ hub s x⟩
  suffices hsup : (⨆ s, (leftCEApprox c s x : ℝ)) = f x by
    rw [← hsup]; exact tendsto_atTop_ciSup (fun _ _ hs ↦ hmono_real x hs) hbdd
  refine le_antisymm (ciSup_le fun s ↦ hub s x) ?_
  by_contra! hlt
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hlt
  obtain ⟨k, hk⟩ := (hdom x q).mp hq₂
  let s : ℕ := max k (pEncode q + 1)
  have hev_s : (c.evaln s (pEncode (x, q))).isSome = true := by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hk
    have hv2 := Nat.Partrec.Code.evaln_mono (k₁ := k) (k₂ := s) (le_max_left k _)
      (Option.mem_def.mpr hv)
    rw [Option.mem_def.mp hv2]; rfl
  have hdec : pDecode ℚ (pEncode q) = some q := @Encodable.encodek ℚ Primcodable.toEncodable q
  have hcand : q ≤ stageCandRat c s x (pEncode q) := by
    simp only [stageCandRat, hdec, hev_s, Bool.cond_true, le_max_right]
  exact hq₁.not_ge ((Rat.cast_le.mpr (hcand.trans
    (stageCandRat_le_leftCEApproxAux c s x (Nat.lt_of_succ_le (le_max_right k _))))).trans
      (le_ciSup hbdd s))

end LimitComputabilityDefs

/-! ### 2. Non-Semi-Computability and Limit-Computability of Solomonoff Priors -/

section Section4LimitComputability

private lemma exists_computable_of_rfindOpt {α β : Type*} [Primcodable α] [Primcodable β]
    {step : α → ℕ → Option β} (hstep : Computable₂ step)
    (hdom : ∀ a, ∃ s b, step a s = some b) :
    ∃ f : α → β, Computable f ∧ ∀ a, ∃ s, step a s = some (f a) := by
  have hd : ∀ a, (Nat.rfindOpt (step a)).Dom := fun a ↦
    Nat.rfindOpt_dom.mpr (let ⟨s, b, hb⟩ := hdom a; ⟨s, b, Option.mem_def.mpr hb⟩)
  refine ⟨fun a ↦ (Nat.rfindOpt (step a)).get (hd a),
    (Partrec.rfindOpt hstep).of_eq fun a ↦ Part.eq_some_iff.mpr (Part.get_mem (hd a)),
    fun a ↦ ?_⟩
  obtain ⟨s, hs⟩ := Nat.rfindOpt_spec (Part.get_mem (hd a))
  exact ⟨s, Option.mem_def.mp hs⟩

private def levelWords : ℕ → List (List Bool)
  | 0 => [[]]
  | d + 1 => (levelWords d).map (· ++ [false]) ++ (levelWords d).map (· ++ [true])

private lemma primrec_levelWords : Primrec levelWords := by
  have hf := Primrec.list_map (α := ℕ × List (List Bool)) Primrec.snd
    (Primrec.list_append.comp Primrec.snd (Primrec.const [false])).to₂
  have ht := Primrec.list_map (α := ℕ × List (List Bool)) Primrec.snd
    (Primrec.list_append.comp Primrec.snd (Primrec.const [true])).to₂
  exact (Primrec.nat_rec₁ [[]] (Primrec.list_append.comp hf ht).to₂).of_eq fun d ↦ by
    induction d with | zero => rfl | succ d ih => simp [levelWords, ih]

private lemma mem_levelWords_iff {w : List Bool} {d : ℕ} : w ∈ levelWords d ↔ w.length = d := by
  induction d generalizing w with
  | zero => simp [levelWords, List.length_eq_zero_iff]
  | succ d ih =>
    rw [levelWords, List.mem_append, List.mem_map, List.mem_map]
    induction w using List.reverseRecOn with
    | nil => simp
    | append_singleton xs b _ => cases b <;> simp [ih]

private lemma sum_map_levelWords_eq_one {p : List Bool → ℝ} (hp : IsPreMeasure p) (d : ℕ) :
    ((levelWords d).map p).sum = 1 := by
  induction d with
  | zero => simp [levelWords, hp.nil]
  | succ d ih =>
    rw [levelWords, List.map_append, List.sum_append, List.map_map, List.map_map]
    have hpair : ((levelWords d).map (p ∘ (· ++ [false]))).sum +
        ((levelWords d).map (p ∘ (· ++ [true]))).sum = ((levelWords d).map p).sum := by
      induction (levelWords d) with
      | nil => simp
      | cons w ws ihws =>
        simp only [List.map_cons, Function.comp_apply, List.sum_cons]; linarith [hp.add_children w]
    exact hpair.trans ih

private lemma rat_cast_list_sum (l : List ℚ) :
    ((l.sum : ℚ) : ℝ) = (l.map (fun q : ℚ ↦ (q : ℝ))).sum := by
  induction l with | nil => simp | cons a l ih => simp [ih]

private def levelSumAux (g : ℕ → List Bool → ℚ) (s d : ℕ) : ℕ → ℚ
  | 0 => 0
  | k + 1 => levelSumAux g s d k + g s ((levelWords d).getD k [])

private lemma levelSumAux_eq_take (g : ℕ → List Bool → ℚ) (s d k : ℕ)
    (hk : k ≤ (levelWords d).length) :
    levelSumAux g s d k = (((levelWords d).take k).map (g s)).sum := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hlt : k < (levelWords d).length := Nat.lt_of_succ_le hk
    rw [levelSumAux, ih hlt.le, List.take_add_one, List.getElem?_eq_getElem hlt,
      Option.toList_some, List.map_append, List.sum_append, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt]; simp

private lemma computable_levelSearchStep {g : ℕ → List Bool → ℚ} (hg : Computable₂ g) :
    Computable₂ (fun (q : List Bool × ℕ) (s : ℕ) ↦
      bif decide (q.2 = 0) ||
          decide (1 - (1 / (q.2 : ℚ)) < ((levelWords q.1.length).map (g s)).sum) then
        some (g s q.1)
      else
        none) := by
  generalize hg_eq : g = gFn at hg ⊢
  let P := (List Bool × ℕ) × ℕ
  have hwords : Computable (fun r : P ↦ levelWords r.1.1.length) :=
    primrec_levelWords.to_comp.comp
      (Primrec.list_length.to_comp.comp
        (Computable.fst.comp (Computable.fst (α := List Bool × ℕ) (β := ℕ))))
  have hget := (Primrec.list_getD ([] : List Bool)).to_comp.comp
    (hwords.comp (Computable.fst (α := P) (β := ℕ × ℚ)))
    ((Computable.fst (α := ℕ) (β := ℚ)).comp (Computable.snd (α := P) (β := ℕ × ℚ)))
  have hstep : Computable₂ (fun (r : P) (q : ℕ × ℚ) ↦
      q.2 + gFn r.2 ((levelWords r.1.1.length).getD q.1 [])) :=
    Computable₂.mk <| Computability.computable_rat_add.comp
      ((Computable.snd (α := ℕ) (β := ℚ)).comp (Computable.snd (α := P) (β := ℕ × ℚ)))
      (hg.comp (Computable.snd.comp (Computable.fst (α := P) (β := ℕ × ℚ))) hget)
  have hsum : Computable (fun r : P ↦ ((levelWords r.1.1.length).map (gFn r.2)).sum) :=
    (Computable.nat_rec (Primrec.list_length.to_comp.comp hwords) (Computable.const 0) hstep).of_eq
      fun r ↦ by
        have heq :=
          levelSumAux_eq_take gFn r.2 r.1.1.length (levelWords r.1.1.length).length le_rfl
        rw [List.take_length] at heq; rw [← heq]
        induction (levelWords r.1.1.length).length with
        | zero => rfl | succ k ih => dsimp only [levelSumAux]; rw [← ih]
  have hk0 := Primrec.eq.decide.to_comp.comp
    (Computable.snd.comp (Computable.fst (α := List Bool × ℕ) (β := ℕ))) (Computable.const 0)
  have hlhs := Computability.computable_rat_sub.comp (Computable.const 1)
    (Computability.computable_rat_div.comp (Computable.const 1)
      (Computability.computable_rat_ofNat.comp
        (Computable.snd.comp (Computable.fst (α := List Bool × ℕ) (β := ℕ)))))
  exact Computable₂.mk <| (Computable.cond
    (Primrec.or.to_comp.comp hk0 (Computability.computablePred_rat_lt.decide.comp (hlhs.pair hsum)))
    (Computable.option_some.comp (hg.comp Computable.snd (Computable.fst.comp Computable.fst)))
    (Computable.const none)).of_eq fun _ ↦ rfl

private lemma sub_le_sum_map_sub_of_mem {L : List (List Bool)} {u v : List Bool → ℝ}
    (huv : ∀ w, u w ≤ v w) {x : List Bool} (hx : x ∈ L) :
    v x - u x ≤ (L.map v).sum - (L.map u).sum := by
  have hsum_le : ∀ M : List (List Bool), (M.map u).sum ≤ (M.map v).sum := by
    intro M
    induction M with
    | nil => simp
    | cons a M ihM =>
      simp only [List.map_cons, List.sum_cons]
      linarith [huv a]
  induction L with
  | nil => simp at hx
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hxL
    · linarith [hsum_le L]
    · linarith [ih hxL, huv a]

/-- **Left-c.e. pre-measures are computable** (Section 4): every left-c.e. pre-measure
`p : List Bool → ℝ` admits a computable rational approximation within `1 / k` for all `k > 0`. -/
theorem isComputablePreMeasure_of_isLeftCE {p : List Bool → ℝ}
    (hp : IsPreMeasure p) (hlce : Computability.IsLeftCE p) :
    IsComputablePreMeasure p := by
  obtain ⟨g, hg, _, _, hle, htend⟩ :=
    exists_computable_monotone_rat_tendsto_of_isLeftCE hp.nonneg hlce
  let step : List Bool × ℕ → ℕ → Option ℚ := fun q s ↦
    bif decide (q.2 = 0) ||
        decide (1 - (1 / (q.2 : ℚ)) < ((levelWords q.1.length).map (g s)).sum) then
      some (g s q.1)
    else
      none
  obtain ⟨approx, happrox, hspec⟩ := exists_computable_of_rfindOpt (computable_levelSearchStep hg)
    (by
      rintro ⟨x, k⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact ⟨0, g 0 x, by simp⟩
      · have ht_sum :
            Tendsto (fun s ↦ (((levelWords x.length).map (g s)).sum : ℝ)) atTop (nhds 1) := by
          rw [← sum_map_levelWords_eq_one hp x.length]
          have hcast : (fun s ↦ (((levelWords x.length).map (g s)).sum : ℝ)) =
              fun s ↦ ((levelWords x.length).map (fun w ↦ (g s w : ℝ))).sum := by
            funext s; rw [rat_cast_list_sum, List.map_map]; rfl
          rw [hcast]
          induction (levelWords x.length) with
          | nil => simp
          | cons w ws ih => simp only [List.map_cons, List.sum_cons]; exact (htend w).add ih
        obtain ⟨s, hs⟩ := (ht_sum.eventually (Ioi_mem_nhds
          (sub_lt_self 1 (one_div_pos.mpr (Nat.cast_pos.mpr hk))))).exists
        let S : ℚ := ((levelWords x.length).map (g s)).sum
        have hs_real : ((1 - (1 / (k : ℚ)) : ℚ) : ℝ) < (S : ℝ) := by
          simpa only [S, Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_natCast] using hs
        have hs_rat : 1 - (1 / (k : ℚ)) < S := Rat.cast_lt.mp hs_real
        refine ⟨s, g s x, ?_⟩
        dsimp only [step]; rw [Bool.cond_eq_ite, ite_eq_left_iff]
        exact fun hnot ↦ absurd (Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true hs_rat))) hnot)
  refine ⟨fun x k ↦ approx (x, k), Computable₂.mk happrox, fun x k hk ↦ ?_⟩
  obtain ⟨s, hs⟩ := hspec (x, k)
  dsimp only [step] at hs
  simp only [hk.ne', decide_false, Bool.false_or, Bool.cond_eq_ite, decide_eq_true_eq] at hs
  split_ifs at hs with hsum_gt
  rw [Option.some.injEq] at hs
  dsimp only; rw [← hs, abs_of_nonneg (sub_nonneg.mpr (hle s x))]
  have hdiff := sub_le_sum_map_sub_of_mem (L := levelWords x.length) (fun w ↦ hle s w)
    (mem_levelWords_iff.mpr rfl)
  have hcast_sum : ((levelWords x.length).map (fun w ↦ (g s w : ℝ))).sum =
      (((levelWords x.length).map (g s)).sum : ℝ) := by
    rw [rat_cast_list_sum, List.map_map]; rfl
  rw [sum_map_levelWords_eq_one hp x.length, hcast_sum] at hdiff
  let S : ℚ := ((levelWords x.length).map (g s)).sum
  have hsum_gt_real : ((1 - (1 / (k : ℚ)) : ℚ) : ℝ) < (S : ℝ) := Rat.cast_lt.mpr hsum_gt
  push_cast at hsum_gt_real; linarith

/-- **Non-semi-computability of $\Lambda_U$** (Section 4, line 247): for every universal monotone
machine `U`, the normalized Solomonoff prior `normalizedSolomonoffPrior U` is not left-c.e. -/
theorem not_isLeftCE_normalizedSolomonoffPrior
    {U : List Bool → ℕ → Option (List Bool)} (hU : IsUniversalMonotoneMachine U) :
    ¬ Computability.IsLeftCE (normalizedSolomonoffPrior U) :=
  fun hlce ↦ not_isComputablePreMeasure_normalizedSolomonoffPrior hU
    (isComputablePreMeasure_of_isLeftCE (isPreMeasure_normalizedSolomonoffPrior hU) hlce)

private lemma computable_levelSearchStep_upper {h : ℕ → List Bool → ℚ} (hh : Computable₂ h) :
    Computable₂ (fun (q : List Bool × ℕ) (s : ℕ) ↦
      bif decide (q.2 = 0) ||
          decide (((levelWords q.1.length).map (h s)).sum < 1 + (1 / (q.2 : ℚ))) then
        some (h s q.1)
      else
        none) := by
  generalize hh_eq : h = hFn at hh ⊢
  let P := (List Bool × ℕ) × ℕ
  have hwords : Computable (fun r : P ↦ levelWords r.1.1.length) :=
    primrec_levelWords.to_comp.comp
      (Primrec.list_length.to_comp.comp
        (Computable.fst.comp (Computable.fst (α := List Bool × ℕ) (β := ℕ))))
  have hget := (Primrec.list_getD ([] : List Bool)).to_comp.comp
    (hwords.comp (Computable.fst (α := P) (β := ℕ × ℚ)))
    ((Computable.fst (α := ℕ) (β := ℚ)).comp (Computable.snd (α := P) (β := ℕ × ℚ)))
  have hstep : Computable₂ (fun (r : P) (q : ℕ × ℚ) ↦
      q.2 + hFn r.2 ((levelWords r.1.1.length).getD q.1 [])) :=
    Computable₂.mk <| Computability.computable_rat_add.comp
      ((Computable.snd (α := ℕ) (β := ℚ)).comp (Computable.snd (α := P) (β := ℕ × ℚ)))
      (hh.comp (Computable.snd.comp (Computable.fst (α := P) (β := ℕ × ℚ))) hget)
  have hsum : Computable (fun r : P ↦ ((levelWords r.1.1.length).map (hFn r.2)).sum) :=
    (Computable.nat_rec (Primrec.list_length.to_comp.comp hwords) (Computable.const 0) hstep).of_eq
      fun r ↦ by
        have heq :=
          levelSumAux_eq_take hFn r.2 r.1.1.length (levelWords r.1.1.length).length le_rfl
        rw [List.take_length] at heq; rw [← heq]
        induction (levelWords r.1.1.length).length with
        | zero => rfl | succ k ih => dsimp only [levelSumAux]; rw [← ih]
  have hk0 := Primrec.eq.decide.to_comp.comp
    (Computable.snd.comp (Computable.fst (α := List Bool × ℕ) (β := ℕ))) (Computable.const 0)
  have hrhs := Computability.computable_rat_add.comp (Computable.const 1)
    (Computability.computable_rat_div.comp (Computable.const 1)
      (Computability.computable_rat_ofNat.comp
        (Computable.snd.comp (Computable.fst (α := List Bool × ℕ) (β := ℕ)))))
  exact Computable₂.mk <| (Computable.cond
    (Primrec.or.to_comp.comp hk0 (Computability.computablePred_rat_lt.decide.comp (hsum.pair hrhs)))
    (Computable.option_some.comp (hh.comp Computable.snd (Computable.fst.comp Computable.fst)))
    (Computable.const none)).of_eq fun _ ↦ rfl

/-- **Right-c.e. pre-measures are computable**: every right-c.e. (upper semi-computable)
pre-measure `p : List Bool → ℝ` admits a computable rational approximation within `1 / k`. -/
theorem isComputablePreMeasure_of_isRightCE {p : List Bool → ℝ}
    (hp : IsPreMeasure p) (hrce : IsRightCE p) :
    IsComputablePreMeasure p := by
  have hlce_comp : Computability.IsLeftCE (fun x : List Bool ↦ 1 - p x) := by
    rw [Computability.isLeftCE_iff]
    have hmap : Computable (fun q : List Bool × ℚ ↦ (q.1, (1 : ℚ) - q.2)) :=
      Computable.fst.pair
        (Computability.computable_rat_sub.comp (Computable.const 1) Computable.snd)
    refine (hrce.comp hmap).of_eq fun ⟨x, r⟩ ↦ ?_
    refine congrArg (fun P : Prop ↦ Part.assert P fun _ ↦ Part.some ()) (propext ?_)
    simp only [Rat.cast_sub, Rat.cast_one]
    constructor <;> intro h <;> linarith
  obtain ⟨g, hg, _, _, hle, htend⟩ :=
    exists_computable_monotone_rat_tendsto_of_isLeftCE (fun x ↦ sub_nonneg.mpr (hp.le_one x))
      hlce_comp
  let h : ℕ → List Bool → ℚ := fun s x ↦ 1 - g s x
  have hh : Computable₂ h := Computable₂.mk <|
    Computability.computable_rat_sub.comp (Computable.const 1)
      (hg.comp Computable.fst Computable.snd)
  have hge : ∀ (s : ℕ) (x : List Bool), p x ≤ (h s x : ℝ) := fun s x ↦ by
    dsimp only [h]; rw [Rat.cast_sub, Rat.cast_one]; linarith [hle s x]
  have htend_h : ∀ x : List Bool, Tendsto (fun s ↦ (h s x : ℝ)) atTop (nhds (p x)) := fun x ↦ by
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub (htend x)
    rw [sub_sub_cancel] at hsub
    simpa only [h, Rat.cast_sub, Rat.cast_one] using hsub
  let step : List Bool × ℕ → ℕ → Option ℚ := fun q s ↦
    bif decide (q.2 = 0) ||
        decide (((levelWords q.1.length).map (h s)).sum < 1 + (1 / (q.2 : ℚ))) then
      some (h s q.1)
    else
      none
  obtain ⟨approx, happrox, hspec⟩ :=
    exists_computable_of_rfindOpt (computable_levelSearchStep_upper hh)
    (by
      rintro ⟨x, k⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact ⟨0, h 0 x, by simp⟩
      · have ht_sum :
            Tendsto (fun s ↦ (((levelWords x.length).map (h s)).sum : ℝ)) atTop (nhds 1) := by
          rw [← sum_map_levelWords_eq_one hp x.length]
          have hcast : (fun s ↦ (((levelWords x.length).map (h s)).sum : ℝ)) =
              fun s ↦ ((levelWords x.length).map (fun w ↦ (h s w : ℝ))).sum := by
            funext s; rw [rat_cast_list_sum, List.map_map]; rfl
          rw [hcast]
          induction (levelWords x.length) with
          | nil => simp
          | cons w ws ih => simp only [List.map_cons, List.sum_cons]; exact (htend_h w).add ih
        obtain ⟨s, hs⟩ := (ht_sum.eventually (Iio_mem_nhds
          (lt_add_of_pos_right 1 (one_div_pos.mpr (Nat.cast_pos.mpr hk))))).exists
        let S : ℚ := ((levelWords x.length).map (h s)).sum
        have hs_real : (S : ℝ) < ((1 + (1 / (k : ℚ)) : ℚ) : ℝ) := by
          simpa only [S, Rat.cast_add, Rat.cast_one, Rat.cast_div, Rat.cast_natCast] using hs
        have hs_rat : S < 1 + (1 / (k : ℚ)) := Rat.cast_lt.mp hs_real
        refine ⟨s, h s x, ?_⟩
        dsimp only [step]; rw [Bool.cond_eq_ite, ite_eq_left_iff]
        exact fun hnot ↦ absurd (Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true hs_rat))) hnot)
  refine ⟨fun x k ↦ approx (x, k), Computable₂.mk happrox, fun x k hk ↦ ?_⟩
  obtain ⟨s, hs⟩ := hspec (x, k)
  dsimp only [step] at hs
  simp only [hk.ne', decide_false, Bool.false_or, Bool.cond_eq_ite, decide_eq_true_eq] at hs
  split_ifs at hs with hsum_lt
  rw [Option.some.injEq] at hs
  dsimp only; rw [← hs, abs_of_nonpos (sub_nonpos.mpr (hge s x)), neg_sub]
  have hdiff := sub_le_sum_map_sub_of_mem (L := levelWords x.length) (fun w ↦ hge s w)
    (mem_levelWords_iff.mpr rfl)
  have hcast_sum : ((levelWords x.length).map (fun w ↦ (h s w : ℝ))).sum =
      (((levelWords x.length).map (h s)).sum : ℝ) := by
    rw [rat_cast_list_sum, List.map_map]; rfl
  rw [sum_map_levelWords_eq_one hp x.length, hcast_sum] at hdiff
  let S : ℚ := ((levelWords x.length).map (h s)).sum
  have hsum_lt_real : (S : ℝ) < ((1 + (1 / (k : ℚ)) : ℚ) : ℝ) := Rat.cast_lt.mpr hsum_lt
  push_cast at hsum_lt_real; linarith

/-- **Non-right-c.e. of $\Lambda_U$** (Section 4, line 247): for every universal monotone machine
`U`, `normalizedSolomonoffPrior U` is not right-c.e. (upper semi-computable). -/
theorem not_isRightCE_normalizedSolomonoffPrior
    {U : List Bool → ℕ → Option (List Bool)} (hU : IsUniversalMonotoneMachine U) :
    ¬ IsRightCE (normalizedSolomonoffPrior U) :=
  fun hrce ↦ not_isComputablePreMeasure_normalizedSolomonoffPrior hU
    (isComputablePreMeasure_of_isRightCE (isPreMeasure_normalizedSolomonoffPrior hU) hrce)

private def predDiagPrefix (q : List Bool → ℚ) : ℕ → List Bool
  | 0 => [false]
  | n + 1 => predDiagPrefix q n ++ [decide (q (predDiagPrefix q n) < 1 / 2)]

private def predDiagSeq (q : List Bool → ℚ) : ℕ → Bool
  | 0 => false
  | n + 1 => decide (q (predDiagPrefix q n) < 1 / 2)

private lemma prefixList_succ_predDiagSeq (q : List Bool → ℚ) (n : ℕ) :
    ProbabilityTheory.prefixList (n + 1) (predDiagSeq q) = predDiagPrefix q n := by
  induction n with
  | zero => rw [ProbabilityTheory.prefixList_succ, ProbabilityTheory.prefixList_zero]; rfl
  | succ n ih => rw [ProbabilityTheory.prefixList_succ, ih]; rfl

private lemma computable_predDiagSeq {q : List Bool → ℚ} (hq : Computable q) :
    Computable (predDiagSeq q) := by
  have hbit : Computable (fun x : List Bool ↦ decide (q x < 1 / 2)) :=
    (Computability.computablePred_rat_lt.decide.comp
      (hq.pair (Computable.const (1 / 2 : ℚ)))).of_eq fun _ ↦ rfl
  generalize hbit_eq : (fun x : List Bool ↦ decide (q x < 1 / 2)) = bitFn at hbit ⊢
  have hpref : Computable (predDiagPrefix q) := by
    have hstep : Computable₂ (fun (_ : ℕ) (p : ℕ × List Bool) ↦ p.2 ++ [bitFn p.2]) :=
      Computable₂.mk <| Primrec.list_append.to_comp.comp (Computable.snd.comp Computable.snd)
        (Primrec.list_cons.to_comp.comp
          (hbit.comp (Computable.snd.comp Computable.snd)) (Computable.const []))
    refine (Computable.nat_rec Computable.id (Computable.const [false]) hstep).of_eq fun n ↦ ?_
    dsimp only [id_eq]; induction n with
    | zero => rfl | succ n ih => dsimp only [predDiagPrefix]; rw [ih, ← hbit_eq]
  have hsucc : Computable₂ (fun (_ : ℕ) (n : ℕ) ↦ bitFn (predDiagPrefix q n)) :=
    Computable₂.mk <| (hbit.comp hpref).comp Computable.snd
  refine (Computable.nat_casesOn Computable.id (Computable.const false) hsucc).of_eq fun n ↦ ?_
  cases n with | zero => rfl | succ n => dsimp only [predDiagSeq]; rw [← hbit_eq]; rfl

private lemma computable_predDiagSearchStep {g₀ g₁ : ℕ → List Bool → ℚ}
    (hg₀ : Computable₂ g₀) (hg₁ : Computable₂ g₁) :
    Computable₂ (fun (x : List Bool) (s : ℕ) ↦
      bif decide ((3 / 4 : ℚ) < g₀ s x + g₁ s x) then some (g₁ s x) else none) := by
  generalize hg₀_eq : g₀ = g₀Fn at hg₀ ⊢
  generalize hg₁_eq : g₁ = g₁Fn at hg₁ ⊢
  have hsum := Computability.computable_rat_add.comp
    (hg₀.comp (Computable.snd (α := List Bool) (β := ℕ))
      (Computable.fst (α := List Bool) (β := ℕ)))
    (hg₁.comp (Computable.snd (α := List Bool) (β := ℕ))
      (Computable.fst (α := List Bool) (β := ℕ)))
  exact Computable₂.mk <| (Computable.cond
    (Computability.computablePred_rat_lt.decide.comp ((Computable.const (3 / 4 : ℚ)).pair hsum))
    (Computable.option_some.comp (hg₁.comp Computable.snd Computable.fst))
    (Computable.const none)).of_eq fun _ ↦ rfl

/-- **Non-semi-computability of the Solomonoff predictor** (Footnote 23, line 278; Sterkenburg
2019, p. 651): for every universal monotone machine `U`, the conditional Solomonoff predictor
`fun p : List Bool × Bool ↦ solomonoffPredictor U p.1 p.2` is not left-c.e. -/
theorem not_isLeftCE_solomonoffPredictor
    {U : List Bool → ℕ → Option (List Bool)} (hU : IsUniversalMonotoneMachine U) :
    ¬ Computability.IsLeftCE (fun p : List Bool × Bool ↦ solomonoffPredictor U p.1 p.2) := by
  intro hlce
  obtain ⟨g₁, hg₁, _, _, hle₁, htend₁⟩ := exists_computable_monotone_rat_tendsto_of_isLeftCE
    (fun x ↦ solomonoffPredictor_nonneg U x true)
    (hlce.comp (Computable.id.pair (Computable.const true)))
  obtain ⟨g₀, hg₀, _, _, hle₀, htend₀⟩ := exists_computable_monotone_rat_tendsto_of_isLeftCE
    (fun x ↦ solomonoffPredictor_nonneg U x false)
    (hlce.comp (Computable.id.pair (Computable.const false)))
  let step : List Bool → ℕ → Option ℚ := fun x s ↦
    bif decide ((3 / 4 : ℚ) < g₀ s x + g₁ s x) then some (g₁ s x) else none
  obtain ⟨q, hq_comp, hq_find⟩ := exists_computable_of_rfindOpt
    (computable_predDiagSearchStep hg₀ hg₁) (fun x ↦ by
      have hsum1 : Tendsto (fun s ↦ (g₀ s x : ℝ) + (g₁ s x : ℝ)) atTop (nhds 1) := by
        simpa only [solomonoffPredictor_add_children U x] using (htend₀ x).add (htend₁ x)
      obtain ⟨s, hs⟩ := (hsum1.eventually (Ioi_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1))).exists
      let S : ℚ := g₀ s x + g₁ s x
      have hs_real : ((3 / 4 : ℚ) : ℝ) < (S : ℝ) := by dsimp only [S]; push_cast; exact hs
      have hs_rat : (3 / 4 : ℚ) < S := Rat.cast_lt.mp hs_real
      refine ⟨s, g₁ s x, ?_⟩
      rw [Bool.cond_eq_ite, ite_eq_left_iff]
      exact fun hnot ↦ absurd (decide_eq_true hs_rat) hnot)
  have hq_spec : ∀ x : List Bool,
      solomonoffPredictor U x true - (1 / 4 : ℝ) < (q x : ℝ) ∧
        (q x : ℝ) ≤ solomonoffPredictor U x true := fun x ↦ by
    obtain ⟨s, hs⟩ := hq_find x
    simp only [Bool.cond_eq_ite, decide_eq_true_eq] at hs
    split_ifs at hs with hgt
    rw [Option.some.injEq] at hs
    let S : ℚ := g₀ s x + g₁ s x
    have hgt_real : ((3 / 4 : ℚ) : ℝ) < (S : ℝ) := Rat.cast_lt.mpr hgt
    dsimp only [S] at hgt_real; push_cast at hgt_real
    have h0 := hle₀ s x; rw [solomonoffPredictor_false] at h0
    rw [← hs]; refine ⟨?_, hle₁ s x⟩; rw [solomonoffPredictor_true]; linarith
  let D := predDiagSeq q
  obtain ⟨c, hc_pos, hc_le⟩ :=
    solomonoffSemimeasure_pos_of_computable hU (computable_predDiagSeq hq_comp)
  have hdecay : ∀ n : ℕ, solomonoffSemimeasure U (predDiagPrefix q n) ≤ (3 / 4 : ℝ) ^ n := by
    intro n; induction n with
    | zero => rw [pow_zero]; exact solomonoffSemimeasure_le_one U [false]
    | succ n ih =>
      let x := predDiagPrefix q n
      have hx_pos : 0 < solomonoffSemimeasure U x := solomonoffSemimeasure_pos hU x
      have hstep_le :
          solomonoffSemimeasure U (x ++ [decide (q x < 1 / 2)]) ≤
            (3 / 4 : ℝ) * solomonoffSemimeasure U x := by
        by_cases hlt : q x < 1 / 2
        · rw [decide_eq_true hlt]
          have hlt_real : (q x : ℝ) < ((1 / 2 : ℚ) : ℝ) := Rat.cast_lt.mpr hlt
          push_cast at hlt_real
          have hpred_lt : solomonoffPredictor U x true < 3 / 4 := by linarith [(hq_spec x).1]
          rw [solomonoffPredictor_true, div_lt_iff₀ hx_pos] at hpred_lt; exact hpred_lt.le
        · rw [decide_eq_false hlt]
          have hle_real : ((1 / 2 : ℚ) : ℝ) ≤ (q x : ℝ) := Rat.cast_le.mpr (not_lt.mp hlt)
          push_cast at hle_real
          have hpred_ge : (1 / 2 : ℝ) ≤ solomonoffPredictor U x true := hle_real.trans (hq_spec x).2
          rw [solomonoffPredictor_true, le_div_iff₀ hx_pos] at hpred_ge
          linarith [solomonoffSemimeasure_add_children_le hU.1 x]
      calc solomonoffSemimeasure U (predDiagPrefix q (n + 1))
          ≤ (3 / 4 : ℝ) * solomonoffSemimeasure U (predDiagPrefix q n) := hstep_le
        _ ≤ (3 / 4 : ℝ) * (3 / 4 : ℝ) ^ n := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (3 / 4 : ℝ) ^ (n + 1) := by ring
  have ht0 : Tendsto (fun n : ℕ ↦ solomonoffSemimeasure U (ProbabilityTheory.prefixList n D))
      atTop (nhds 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num))
      (fun _ ↦ solomonoffSemimeasure_nonneg U _)
      (fun n ↦ by rw [prefixList_succ_predDiagSeq]; exact hdecay n)
  linarith [ge_of_tendsto ht0 (Eventually.of_forall hc_le)]

/-- **Non-right-c.e. of the Solomonoff predictor** (Section 4, line 247; Footnote 23, line 278;
Sterkenburg 2019, p. 651): for every universal monotone machine `U`, the conditional Solomonoff
predictor `fun p : List Bool × Bool ↦ solomonoffPredictor U p.1 p.2` is not right-c.e. -/
theorem not_isRightCE_solomonoffPredictor
    {U : List Bool → ℕ → Option (List Bool)} (hU : IsUniversalMonotoneMachine U) :
    ¬ IsRightCE (fun p : List Bool × Bool ↦ solomonoffPredictor U p.1 p.2) := by
  intro hrce
  apply not_isLeftCE_solomonoffPredictor hU
  rw [Computability.isLeftCE_iff]
  have hmap : Computable (fun q : (List Bool × Bool) × ℚ ↦ ((q.1.1, !q.1.2), (1 : ℚ) - q.2)) :=
    ((Computable.fst.comp Computable.fst).pair
      (Primrec.not.to_comp.comp (Computable.snd.comp Computable.fst))).pair
      (Computability.computable_rat_sub.comp (Computable.const 1) Computable.snd)
  refine (hrce.comp hmap).of_eq fun ⟨⟨x, b⟩, r⟩ ↦ ?_
  refine congrArg (fun P : Prop ↦ Part.assert P fun _ ↦ Part.some ()) (propext ?_)
  simp only [Rat.cast_sub, Rat.cast_one]
  cases b <;> simp only [Bool.not_false, Bool.not_true, solomonoffPredictor_false,
    solomonoffPredictor_true] <;> constructor <;> intro h <;> linarith

private lemma computable_ratPredictorApprox {g : ℕ → List Bool → ℚ} (hg : Computable₂ g) :
    Computable₂ (fun (s : ℕ) (p : List Bool × Bool) ↦
      if p.2 then g s (p.1 ++ [true]) / g s p.1 else 1 - g s (p.1 ++ [true]) / g s p.1) := by
  generalize hg_eq : g = gFn at hg ⊢
  have hf := Computable.fst (α := ℕ) (β := List Bool × Bool)
  have hs := Computable.snd (α := ℕ) (β := List Bool × Bool)
  have hword := (Computable.fst (α := List Bool) (β := Bool)).comp hs
  have hx1 := (Primrec.list_append.comp (Primrec.id (α := List Bool))
    (Primrec.const [true])).to_comp.comp hword
  have hratio := Computability.computable_rat_div.comp (hg.comp hf hx1) (hg.comp hf hword)
  exact Computable₂.mk <| (Computable.cond ((Computable.snd (α := List Bool) (β := Bool)).comp hs)
    hratio (Computability.computable_rat_sub.comp (Computable.const 1) hratio)).of_eq
    fun ⟨_, _, b⟩ ↦ by cases b <;> rfl

/-- **Limit-computability of the Solomonoff predictor** (Section 4, line 247): for every universal
monotone machine `U`, the conditional predictor `solomonoffPredictor U` is limit-computable. -/
theorem isLimitComputable_solomonoffPredictor
    {U : List Bool → ℕ → Option (List Bool)} (hU : IsUniversalMonotoneMachine U) :
    IsLimitComputablePredictor (solomonoffPredictor U) := by
  obtain ⟨g, hg, _, _, _, htend⟩ := exists_computable_monotone_rat_tendsto_of_isLeftCE
    (solomonoffSemimeasure_nonneg U) (isLeftCE_solomonoffSemimeasure hU.1.computable₂)
  refine ⟨fun s p ↦
      if p.2 then g s (p.1 ++ [true]) / g s p.1 else 1 - g s (p.1 ++ [true]) / g s p.1,
    computable_ratPredictorApprox hg, fun x b ↦ ?_⟩
  have hratio_tendsto :
      Tendsto (fun s ↦ ((g s (x ++ [true]) / g s x : ℚ) : ℝ)) atTop
        (nhds (solomonoffSemimeasure U (x ++ [true]) / solomonoffSemimeasure U x)) := by
    simp only [Rat.cast_div]
    exact (htend (x ++ [true])).div (htend x) (solomonoffSemimeasure_pos hU x).ne'
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Rat.cast_sub, Rat.cast_one,
      solomonoffPredictor_false]
    exact tendsto_const_nhds.sub hratio_tendsto
  · simp only [↓reduceIte, solomonoffPredictor_true]; exact hratio_tendsto

private def ratNormStep (g : ℕ → List Bool → ℚ) (s : ℕ) (acc : List Bool × ℚ) (b : Bool) :
    List Bool × ℚ :=
  let nextTrue := acc.2 * (g s (acc.1 ++ [true]) /
    (g s (acc.1 ++ [false]) + g s (acc.1 ++ [true])))
  (acc.1 ++ [b], bif b then nextTrue else acc.2 - nextTrue)

private def ratNormPriorAux (g : ℕ → List Bool → ℚ) (s : ℕ) (x : List Bool) :
    ℕ → List Bool × ℚ
  | 0 => ([], 1)
  | k + 1 => ratNormStep g s (ratNormPriorAux g s x k) (x.getD k false)

private def ratNormPrior (g : ℕ → List Bool → ℚ) (s : ℕ) (x : List Bool) : ℚ :=
  (ratNormPriorAux g s x x.length).2

private lemma ratNormPriorAux_fst (g : ℕ → List Bool → ℚ) (s : ℕ) (x : List Bool) (k : ℕ) :
    (ratNormPriorAux g s x k).1 = (List.range k).map (fun i ↦ x.getD i false) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [ratNormPriorAux, ratNormStep]
    rw [ih, List.range_succ, List.map_append, List.map_singleton]

private lemma ratNormPriorAux_length (g : ℕ → List Bool → ℚ) (s : ℕ) (x : List Bool) :
    (ratNormPriorAux g s x x.length).1 = x := by
  rw [ratNormPriorAux_fst]
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂]

private lemma ratNormPriorAux_append_singleton (g : ℕ → List Bool → ℚ) (s : ℕ)
    (xs : List Bool) (b : Bool) :
    ratNormPriorAux g s (xs ++ [b]) (xs.length + 1) =
      ratNormStep g s (ratNormPriorAux g s xs xs.length) b := by
  have hprefix : ∀ k ≤ xs.length,
      ratNormPriorAux g s (xs ++ [b]) k = ratNormPriorAux g s xs k := by
    intro k hk; induction k with
    | zero => rfl
    | succ k ih =>
      dsimp only [ratNormPriorAux]; rw [ih (Nat.le_of_succ_le hk)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (Nat.lt_of_succ_le hk)]
  dsimp only [ratNormPriorAux]
  rw [hprefix xs.length le_rfl]; simp [List.getD_eq_getElem?_getD]

private lemma computable_ratNormStep {g : ℕ → List Bool → ℚ} (hg : Computable₂ g) :
    Computable₂ (fun (s : ℕ) (q : (List Bool × ℚ) × Bool) ↦ ratNormStep g s q.1 q.2) := by
  generalize hg_eq : g = gFn at hg ⊢
  have hf := Computable.fst (α := ℕ) (β := (List Bool × ℚ) × Bool)
  have hs := Computable.snd (α := ℕ) (β := (List Bool × ℚ) × Bool)
  have hacc := (Computable.fst (α := List Bool × ℚ) (β := Bool)).comp hs
  have hb := (Computable.snd (α := List Bool × ℚ) (β := Bool)).comp hs
  have hpref := (Computable.fst (α := List Bool) (β := ℚ)).comp hacc
  have hval := (Computable.snd (α := List Bool) (β := ℚ)).comp hacc
  have hg0 := hg.comp hf ((Primrec.list_append.comp (Primrec.id (α := List Bool))
    (Primrec.const [false])).to_comp.comp hpref)
  have hg1 := hg.comp hf ((Primrec.list_append.comp (Primrec.id (α := List Bool))
    (Primrec.const [true])).to_comp.comp hpref)
  have hnext := Computability.computable_rat_mul.comp hval
    (Computability.computable_rat_div.comp hg1 (Computability.computable_rat_add.comp hg0 hg1))
  have hnewPref := (Primrec.list_append.comp (Primrec.fst (α := List Bool) (β := Bool))
    (Primrec.list_cons.comp (Primrec.snd (α := List Bool) (β := Bool))
      (Primrec.const []))).to_comp.comp (hpref.pair hb)
  exact Computable₂.mk <| (hnewPref.pair
    (Computable.cond hb hnext (Computability.computable_rat_sub.comp hval hnext))).of_eq
    fun _ ↦ rfl

private lemma computable_ratNormPrior {g : ℕ → List Bool → ℚ} (hg : Computable₂ g) :
    Computable₂ (ratNormPrior g) := by
  have hstep := computable_ratNormStep hg
  generalize hstep_eq : (fun (s : ℕ) (q : (List Bool × ℚ) × Bool) ↦ ratNormStep g s q.1 q.2) =
    stepFn at hstep ⊢
  have hf := Computable.fst (α := ℕ) (β := List Bool)
  have hx := Computable.snd (α := ℕ) (β := List Bool)
  have houterFst := Computable.fst (α := ℕ × List Bool) (β := ℕ × (List Bool × ℚ))
  have houterSnd := Computable.snd (α := ℕ × List Bool) (β := ℕ × (List Bool × ℚ))
  have hget := (Primrec.list_getD false).to_comp.comp (hx.comp houterFst)
    ((Computable.fst (α := ℕ) (β := List Bool × ℚ)).comp houterSnd)
  have hrecStep : Computable₂ (fun (p : ℕ × List Bool) (q : ℕ × (List Bool × ℚ)) ↦
      stepFn p.1 (q.2, p.2.getD q.1 false)) :=
    hstep.comp (hf.comp houterFst)
      (((Computable.snd (α := ℕ) (β := List Bool × ℚ)).comp houterSnd).pair hget)
  have hfold := Computable.nat_rec (Primrec.list_length.to_comp.comp hx)
    (Computable.const ([], 1)) hrecStep
  refine Computable₂.mk <| ((Computable.snd (α := List Bool) (β := ℚ)).comp hfold).of_eq
    fun ⟨s, x⟩ ↦ ?_
  dsimp only [ratNormPrior, id_eq]; congr 1
  induction x.length with
  | zero => rfl
  | succ k ih => dsimp only [ratNormPriorAux]; rw [← ih, ← hstep_eq]

/-- **Limit-computability of the normalized Solomonoff prior $\Lambda_U$** (Section 4, line 247):
for every universal monotone machine `U`, `normalizedSolomonoffPrior U` is limit-computable. -/
theorem isLimitComputable_normalizedSolomonoffPrior
    {U : List Bool → ℕ → Option (List Bool)} (hU : IsUniversalMonotoneMachine U) :
    IsLimitComputableWordFn (normalizedSolomonoffPrior U) := by
  obtain ⟨g, hg, _, _, _, htend⟩ := exists_computable_monotone_rat_tendsto_of_isLeftCE
    (solomonoffSemimeasure_nonneg U) (isLeftCE_solomonoffSemimeasure hU.1.computable₂)
  refine ⟨ratNormPrior g, computable_ratNormPrior hg, fun x ↦ ?_⟩
  induction x using List.reverseRecOn with
  | nil => simp [ratNormPrior, ratNormPriorAux]
  | append_singleton xs b ih =>
    have hsum_pos : 0 < solomonoffSemimeasure U (xs ++ [false]) +
        solomonoffSemimeasure U (xs ++ [true]) :=
      add_pos (solomonoffSemimeasure_pos hU _) (solomonoffSemimeasure_pos hU _)
    have hratio :
        Tendsto (fun s ↦ ((g s (xs ++ [true]) /
            (g s (xs ++ [false]) + g s (xs ++ [true])) : ℚ) : ℝ)) atTop
          (nhds (solomonoffSemimeasure U (xs ++ [true]) /
            (solomonoffSemimeasure U (xs ++ [false]) +
              solomonoffSemimeasure U (xs ++ [true])))) := by
      simp only [Rat.cast_div, Rat.cast_add]
      exact (htend (xs ++ [true])).div
        ((htend (xs ++ [false])).add (htend (xs ++ [true]))) hsum_pos.ne'
    have htrue :
        Tendsto (fun s ↦ ((ratNormPrior g s xs * (g s (xs ++ [true]) /
            (g s (xs ++ [false]) + g s (xs ++ [true]))) : ℚ) : ℝ)) atTop
          (nhds (normalizedSolomonoffPrior U (xs ++ [true]))) := by
      rw [normalizedSolomonoffPrior_append_true]; simpa only [Rat.cast_mul] using ih.mul hratio
    have hstep_eq : ∀ s : ℕ,
        ratNormPrior g s (xs ++ [b]) =
          bif b then
            ratNormPrior g s xs * (g s (xs ++ [true]) /
              (g s (xs ++ [false]) + g s (xs ++ [true])))
          else
            ratNormPrior g s xs - ratNormPrior g s xs * (g s (xs ++ [true]) /
              (g s (xs ++ [false]) + g s (xs ++ [true]))) := by
      intro s; dsimp only [ratNormPrior]
      rw [List.length_append, List.length_singleton, ratNormPriorAux_append_singleton]
      dsimp only [ratNormStep]; rw [ratNormPriorAux_length]
    simp_rw [hstep_eq]
    cases b
    · simp only [Bool.cond_false, Rat.cast_sub, normalizedSolomonoffPrior_append_false]
      exact ih.sub htrue
    · simp only [Bool.cond_true]; exact htrue

end Section4LimitComputability

/-! ### 3. Exact-Ratio Putnam Agreement, UTM Disagreement, and Joint-Hypothesis Witnesses -/

section AgreementAndWitnesses

/-- **Exact-ratio agreement of Putnam's diagonal step**: whenever `p` is a pre-measure with
`0 < p x` and `g` evaluates `p (x ++ [false])` and `p (x ++ [true])` exactly at precision
`2 ^ (x.length + 4)`, `putnamNextBit g x` agrees with `decide (p (x ++ [true]) / p x < 1 / 2)`. -/
theorem putnamNextBit_eq_decide_cond_lt_half {p : List Bool → ℝ} (hp : IsPreMeasure p)
    {g : List Bool → ℕ → ℚ} {x : List Bool} (hx : 0 < p x)
    (h0 : (g (x ++ [false]) (2 ^ (x.length + 4)) : ℝ) = p (x ++ [false]))
    (h1 : (g (x ++ [true]) (2 ^ (x.length + 4)) : ℝ) = p (x ++ [true])) :
    putnamNextBit g x = decide (p (x ++ [true]) / p x < 1 / 2) := by
  rw [putnamNextBit_def, decide_eq_decide]
  have hlt_iff :
      g (x ++ [true]) (2 ^ (x.length + 4)) < g (x ++ [false]) (2 ^ (x.length + 4)) ↔
        p (x ++ [true]) < p (x ++ [false]) := by
    rw [← Rat.cast_lt (K := ℝ), h0, h1]
  rw [hlt_iff, div_lt_iff₀ hx]
  have hadd := hp.add_children x
  constructor <;> intro h <;> linarith

/-- **Two-sided short-run UTM disagreement** (Section 3): for every finite prefix `x`, there exist
universal monotone machines `U₀` and `U₁` such that `U₀` assigns conditional probability `> 1/2` to
next bit `false` while `U₁` assigns conditional probability `> 1/2` to next bit `true`, under both
the Solomonoff predictor and the normalized Solomonoff prior. -/
theorem exists_disagreeing_universalMonotoneMachines (x : List Bool) :
    ∃ U₀ U₁ : List Bool → ℕ → Option (List Bool),
      IsUniversalMonotoneMachine U₀ ∧ IsUniversalMonotoneMachine U₁ ∧
      (1 / 2 : ℝ) < solomonoffPredictor U₀ x false ∧
      (1 / 2 : ℝ) < solomonoffPredictor U₁ x true ∧
      (1 / 2 : ℝ) <
        normalizedSolomonoffPrior U₀ (x ++ [false]) / normalizedSolomonoffPrior U₀ x ∧
      (1 / 2 : ℝ) <
        normalizedSolomonoffPrior U₁ (x ++ [true]) / normalizedSolomonoffPrior U₁ x := by
  obtain ⟨U₀, hU₀, hpred₀, hnorm₀⟩ :=
    exists_universalMonotoneMachine_predictor_gt_half
      isUniversalMonotoneMachine_univMonoStep x false
  obtain ⟨U₁, hU₁, hpred₁, hnorm₁⟩ :=
    exists_universalMonotoneMachine_predictor_gt_half
      isUniversalMonotoneMachine_univMonoStep x true
  exact ⟨U₀, U₁, hU₀, hU₁, hpred₀, hpred₁, hnorm₀, hnorm₁⟩

/-- **Non-degenerate witness for asymmetric absolute continuity of open-minded priors**:
`P = Computability.fairCoinMeasure` and the `(1/2, 1/2)` mixture `Q` of `Measure.dirac 0^∞` with
`Computability.fairCoinMeasure` are distinct open-minded probability measures with `P ≪ Q` and
`¬ (Q ≪ P)`. -/
theorem exists_distinct_openMinded_ac_measures :
    ∃ P Q : Measure (ℕ → Bool),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      IsOpenMindedMeasure P ∧ IsOpenMindedMeasure Q ∧
      P ≠ Q ∧ P ≪ Q ∧ ¬ (Q ≪ P) := by
  let s₀ : ℕ → Bool := fun _ ↦ false
  let q : List Bool → ℝ :=
    convexPreMeasure ((1 / 2 : ℚ) : ℝ) (diracPreMeasure s₀) fairCoinPreMeasure
  have hq : IsPreMeasure q :=
    isPreMeasure_convexPreMeasure (by norm_num) (by norm_num)
      (isPreMeasure_diracPreMeasure s₀) isPreMeasure_fairCoinPreMeasure
  have hoq : IsOpenMinded q := fun x ↦
    add_pos_of_nonneg_of_pos
      (mul_nonneg (by norm_num) ((isPreMeasure_diracPreMeasure s₀).nonneg x))
      (mul_pos (by norm_num) (isOpenMinded_fairCoinPreMeasure x))
  have hPQ : Computability.fairCoinMeasure ≪ hq.toMeasure := by
    rw [← toMeasure_fairCoinPreMeasure]
    refine absolutelyContinuous_toMeasure_of_cylinder_domination
      isPreMeasure_fairCoinPreMeasure hq ⟨(1 / 2 : ℝ), by norm_num, fun x ↦ ?_⟩
    dsimp only [q]
    rw [convexPreMeasure_def]
    have h0 := (isPreMeasure_diracPreMeasure s₀).nonneg x; norm_num; linarith
  have hnotQP : ¬ (hq.toMeasure ≪ Computability.fairCoinMeasure) := by
    intro hac
    have h0 : hq.toMeasure {s₀} = 0 := hac (Computability.fairCoinMeasure_singleton s₀)
    rw [toMeasure_convexPreMeasure (by norm_num) (by norm_num)
        (isPreMeasure_diracPreMeasure s₀) isPreMeasure_fairCoinPreMeasure,
      add_apply, smul_apply, smul_apply,
      toMeasure_diracPreMeasure, Measure.dirac_apply' _ (measurableSet_singleton s₀),
      Set.indicator_of_mem (Set.mem_singleton s₀), Pi.one_apply, smul_eq_mul, mul_one] at h0
    have hhalf_zero : ENNReal.ofReal ((1 / 2 : ℚ) : ℝ) = 0 := (add_eq_zero.mp h0).1
    norm_num at hhalf_zero
  exact ⟨Computability.fairCoinMeasure, hq.toMeasure, inferInstance, inferInstance,
    isOpenMindedMeasure_fairCoinMeasure, (isOpenMindedMeasure_toMeasure_iff hq).mpr hoq,
    fun heq ↦ hnotQP (heq ▸ Measure.AbsolutelyContinuous.rfl), hPQ, hnotQP⟩

private noncomputable def biasedFirstBitPreMeasure : List Bool → ℝ
  | [] => 1
  | false :: xs => (1 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ xs.length
  | true :: xs => (2 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ xs.length

private lemma isPreMeasure_biasedFirstBitPreMeasure : IsPreMeasure biasedFirstBitPreMeasure := by
  refine ⟨fun x ↦ ?_, rfl, fun x ↦ ?_⟩
  · cases x with
    | nil => norm_num [biasedFirstBitPreMeasure]
    | cons b xs => cases b <;> dsimp only [biasedFirstBitPreMeasure] <;> positivity
  · cases x with
    | nil => norm_num [biasedFirstBitPreMeasure]
    | cons b xs =>
      cases b <;>
        simp only [List.cons_append, biasedFirstBitPreMeasure, List.length_append,
          List.length_singleton, pow_succ] <;> ring

private lemma isOpenMinded_biasedFirstBitPreMeasure : IsOpenMinded biasedFirstBitPreMeasure := by
  intro x; cases x with
  | nil => norm_num [biasedFirstBitPreMeasure]
  | cons b xs => cases b <;> dsimp only [biasedFirstBitPreMeasure] <;> positivity

private def biasedFirstBitRat : List Bool → ℚ
  | [] => 1
  | false :: xs => (1 / 3 : ℚ) * (1 / 2 : ℚ) ^ xs.length
  | true :: xs => (2 / 3 : ℚ) * (1 / 2 : ℚ) ^ xs.length

private lemma isComputablePreMeasure_biasedFirstBitPreMeasure :
    IsComputablePreMeasure biasedFirstBitPreMeasure := by
  have hpow : Computable (fun x : List Bool ↦ (1 / 2 : ℚ) ^ x.tail.length) :=
    Computability.computable_rat_pow.comp (Computable.const (1 / 2 : ℚ))
      (Primrec.list_length.to_comp.comp Primrec.list_tail.to_comp)
  have hsome : Computable₂ (fun (x : List Bool) (b : Bool) ↦
      bif b then (2 / 3 : ℚ) * (1 / 2 : ℚ) ^ x.tail.length
      else (1 / 3 : ℚ) * (1 / 2 : ℚ) ^ x.tail.length) :=
    Computable₂.mk <| Computable.cond Computable.snd
      (Computability.computable_rat_mul.comp (Computable.const (2 / 3 : ℚ))
        (hpow.comp Computable.fst))
      (Computability.computable_rat_mul.comp (Computable.const (1 / 3 : ℚ))
        (hpow.comp Computable.fst))
  have hrat : Computable biasedFirstBitRat :=
    (Computable.option_casesOn Primrec.list_head?.to_comp
      (Computable.const (1 : ℚ)) hsome).of_eq fun x ↦ by
      cases x with
      | nil => rfl
      | cons b xs => cases b <;> rfl
  refine ⟨fun x _ ↦ biasedFirstBitRat x, (hrat.comp Computable.fst).to₂, fun x k hk ↦ ?_⟩
  have hcast : ((biasedFirstBitRat x : ℚ) : ℝ) = biasedFirstBitPreMeasure x := by
    cases x with
    | nil => simp [biasedFirstBitRat, biasedFirstBitPreMeasure]
    | cons b xs => cases b <;> simp [biasedFirstBitRat, biasedFirstBitPreMeasure]
  rw [hcast, sub_self, abs_zero]
  exact div_pos zero_lt_one (Nat.cast_pos.mpr hk)

/-- **Non-degenerate witness for mutual absolute continuity of distinct open-minded priors**:
`P = Computability.fairCoinMeasure` and `Q` (with first-bit probabilities `(1/3, 2/3)` and fair
subsequent coin flips) are distinct open-minded probability measures with `P ≪ Q` and `Q ≪ P`. -/
theorem exists_distinct_openMinded_mutual_ac_measures :
    ∃ P Q : Measure (ℕ → Bool),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      IsOpenMindedMeasure P ∧ IsOpenMindedMeasure Q ∧
      P ≠ Q ∧ P ≪ Q ∧ Q ≪ P := by
  let q := biasedFirstBitPreMeasure
  have hq : IsPreMeasure q := isPreMeasure_biasedFirstBitPreMeasure
  have hPQ : Computability.fairCoinMeasure ≪ hq.toMeasure := by
    rw [← toMeasure_fairCoinPreMeasure]
    refine absolutelyContinuous_toMeasure_of_cylinder_domination
      isPreMeasure_fairCoinPreMeasure hq ⟨(2 / 3 : ℝ), by norm_num, fun x ↦ ?_⟩
    cases x with
    | nil => norm_num [fairCoinPreMeasure_def, q, biasedFirstBitPreMeasure]
    | cons b xs =>
      cases b <;>
        simp only [fairCoinPreMeasure_def, q, biasedFirstBitPreMeasure, List.length_cons,
          pow_succ] <;>
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) xs.length]
  have hQP : hq.toMeasure ≪ Computability.fairCoinMeasure := by
    rw [← toMeasure_fairCoinPreMeasure]
    refine absolutelyContinuous_toMeasure_of_cylinder_domination
      hq isPreMeasure_fairCoinPreMeasure ⟨(3 / 4 : ℝ), by norm_num, fun x ↦ ?_⟩
    cases x with
    | nil => norm_num [fairCoinPreMeasure_def, q, biasedFirstBitPreMeasure]
    | cons b xs =>
      cases b <;>
        simp only [fairCoinPreMeasure_def, q, biasedFirstBitPreMeasure, List.length_cons,
          pow_succ] <;>
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) xs.length]
  have hne : Computability.fairCoinMeasure ≠ hq.toMeasure := by
    intro heq
    have h0 := congrArg (fun μ : Measure (ℕ → Bool) ↦
      μ.real (ProbabilityTheory.wordCylinder [false])) heq
    rw [← toMeasure_fairCoinPreMeasure,
      isPreMeasure_fairCoinPreMeasure.toMeasure_real_wordCylinder,
      hq.toMeasure_real_wordCylinder] at h0
    norm_num [fairCoinPreMeasure_def, q, biasedFirstBitPreMeasure] at h0
  exact ⟨Computability.fairCoinMeasure, hq.toMeasure, inferInstance, inferInstance,
    isOpenMindedMeasure_fairCoinMeasure,
    (isOpenMindedMeasure_toMeasure_iff hq).mpr isOpenMinded_biasedFirstBitPreMeasure,
    hne, hPQ, hQP⟩

private lemma biasMonoMachine_nil (U : List Bool → ℕ → Option (List Bool))
    (x : List Bool) (b : Bool) (t : ℕ) :
    biasMonoMachine U x b [] t = none := rfl

private lemma biasMonoMachine_false_cons (U : List Bool → ℕ → Option (List Bool))
    (x : List Bool) (b : Bool) (ρ : List Bool) (t : ℕ) :
    biasMonoMachine U x b (false :: ρ) t = some (x ++ [b]) := rfl

private lemma solomonoffSemimeasure_biasMonoMachine_of_two_le_length
    {U : List Bool → ℕ → Option (List Bool)} {b : Bool} {y : List Bool} (hy : 2 ≤ y.length) :
    solomonoffSemimeasure (biasMonoMachine U [] b) y =
      (1 / 2 : ℝ) * solomonoffSemimeasure U y := by
  let M := biasMonoMachine U [] b
  let e : minimalPrograms U y ≃ minimalPrograms M y :=
    { toFun := fun ρ ↦ ⟨true :: ρ.1,
        (true_cons_mem_minimalPrograms_biasMonoMachine [] y ρ.1 b).mpr ρ.2⟩
      invFun := fun u ↦
        match hu : u.1 with
        | [] => False.elim <| by
            rcases u.2.1 with ⟨t, z, hz, _⟩
            rw [hu] at hz
            change biasMonoMachine U [] b [] t = some z at hz
            rw [biasMonoMachine_nil] at hz
            cases hz
        | false :: r => False.elim <| by
            rcases u.2.1 with ⟨t, z, hz, hpref⟩
            rw [hu] at hz
            change biasMonoMachine U [] b (false :: r) t = some z at hz
            rw [biasMonoMachine_false_cons, Option.some.injEq] at hz
            subst hz
            have hlen := hpref.length_le
            simp only [List.nil_append, List.length_singleton] at hlen
            omega
        | true :: ρ => ⟨ρ, (true_cons_mem_minimalPrograms_biasMonoMachine [] y ρ b).mp
            (hu ▸ u.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨u, hu⟩ ↦ by
        rcases u with _ | ⟨_ | _, ρ⟩
        · rcases hu.1 with ⟨t, z, hz, _⟩
          change biasMonoMachine U [] b [] t = some z at hz
          rw [biasMonoMachine_nil] at hz
          cases hz
        · rcases hu.1 with ⟨t, z, hz, hpref⟩
          change biasMonoMachine U [] b (false :: ρ) t = some z at hz
          rw [biasMonoMachine_false_cons, Option.some.injEq] at hz
          subst hz
          have hlen := hpref.length_le
          simp only [List.nil_append, List.length_singleton] at hlen
          omega
        · rfl }
  have he_apply : ∀ ρ : minimalPrograms U y, (e ρ).1 = true :: ρ.1 := fun _ ↦ rfl
  rw [solomonoffSemimeasure_def, ← Equiv.tsum_eq e, solomonoffSemimeasure_def, ← tsum_mul_left]
  refine tsum_congr fun ρ ↦ ?_
  rw [he_apply ρ, List.length_cons]
  ring

private lemma normalizedSolomonoffPrior_biasMonoMachine_cross
    {U : List Bool → ℕ → Option (List Bool)} (hU : IsUniversalMonotoneMachine U)
    (b₁ b₂ b₀ : Bool) (xs : List Bool) :
    normalizedSolomonoffPrior (biasMonoMachine U [] b₁) (b₀ :: xs) *
        normalizedSolomonoffPrior (biasMonoMachine U [] b₂) [b₀] =
      normalizedSolomonoffPrior (biasMonoMachine U [] b₂) (b₀ :: xs) *
        normalizedSolomonoffPrior (biasMonoMachine U [] b₁) [b₀] := by
  have hU₁ := isUniversalMonotoneMachine_biasMonoMachine hU [] b₁
  have hU₂ := isUniversalMonotoneMachine_biasMonoMachine hU [] b₂
  induction xs using List.reverseRecOn with
  | nil => rw [mul_comm]
  | append_singleton xs c ih =>
    have hcons : b₀ :: (xs ++ [c]) = (b₀ :: xs) ++ [c] := rfl
    rw [hcons]
    have hlen0 : 2 ≤ ((b₀ :: xs) ++ [false]).length := by simp
    have hlen1 : 2 ≤ ((b₀ :: xs) ++ [true]).length := by simp
    have hs10 : solomonoffSemimeasure (biasMonoMachine U [] b₁) ((b₀ :: xs) ++ [false]) =
        (1 / 2 : ℝ) * solomonoffSemimeasure U ((b₀ :: xs) ++ [false]) :=
      solomonoffSemimeasure_biasMonoMachine_of_two_le_length hlen0
    have hs11 : solomonoffSemimeasure (biasMonoMachine U [] b₁) ((b₀ :: xs) ++ [true]) =
        (1 / 2 : ℝ) * solomonoffSemimeasure U ((b₀ :: xs) ++ [true]) :=
      solomonoffSemimeasure_biasMonoMachine_of_two_le_length hlen1
    have hs20 : solomonoffSemimeasure (biasMonoMachine U [] b₂) ((b₀ :: xs) ++ [false]) =
        (1 / 2 : ℝ) * solomonoffSemimeasure U ((b₀ :: xs) ++ [false]) :=
      solomonoffSemimeasure_biasMonoMachine_of_two_le_length hlen0
    have hs21 : solomonoffSemimeasure (biasMonoMachine U [] b₂) ((b₀ :: xs) ++ [true]) =
        (1 / 2 : ℝ) * solomonoffSemimeasure U ((b₀ :: xs) ++ [true]) :=
      solomonoffSemimeasure_biasMonoMachine_of_two_le_length hlen1
    have hsum_pos : 0 < solomonoffSemimeasure U ((b₀ :: xs) ++ [false]) +
        solomonoffSemimeasure U ((b₀ :: xs) ++ [true]) :=
      add_pos (solomonoffSemimeasure_pos hU _) (solomonoffSemimeasure_pos hU _)
    cases c
    · rw [normalizedSolomonoffPrior_append_false_eq hU₁,
        normalizedSolomonoffPrior_append_false_eq hU₂, hs10, hs11, hs20, hs21]
      have hrat :
          ((1 / 2 : ℝ) * solomonoffSemimeasure U ((b₀ :: xs) ++ [false])) /
            ((1 / 2 : ℝ) * solomonoffSemimeasure U ((b₀ :: xs) ++ [false]) +
              (1 / 2 : ℝ) * solomonoffSemimeasure U ((b₀ :: xs) ++ [true])) =
          solomonoffSemimeasure U ((b₀ :: xs) ++ [false]) /
            (solomonoffSemimeasure U ((b₀ :: xs) ++ [false]) +
              solomonoffSemimeasure U ((b₀ :: xs) ++ [true])) := by
        field_simp [hsum_pos.ne']
      rw [hrat]
      calc normalizedSolomonoffPrior (biasMonoMachine U [] b₁) (b₀ :: xs) *
            (solomonoffSemimeasure U ((b₀ :: xs) ++ [false]) /
              (solomonoffSemimeasure U ((b₀ :: xs) ++ [false]) +
                solomonoffSemimeasure U ((b₀ :: xs) ++ [true]))) *
            normalizedSolomonoffPrior (biasMonoMachine U [] b₂) [b₀]
          = (normalizedSolomonoffPrior (biasMonoMachine U [] b₁) (b₀ :: xs) *
              normalizedSolomonoffPrior (biasMonoMachine U [] b₂) [b₀]) *
              (solomonoffSemimeasure U ((b₀ :: xs) ++ [false]) /
                (solomonoffSemimeasure U ((b₀ :: xs) ++ [false]) +
                  solomonoffSemimeasure U ((b₀ :: xs) ++ [true]))) := by ring
        _ = (normalizedSolomonoffPrior (biasMonoMachine U [] b₂) (b₀ :: xs) *
              normalizedSolomonoffPrior (biasMonoMachine U [] b₁) [b₀]) *
              (solomonoffSemimeasure U ((b₀ :: xs) ++ [false]) /
                (solomonoffSemimeasure U ((b₀ :: xs) ++ [false]) +
                  solomonoffSemimeasure U ((b₀ :: xs) ++ [true]))) := by rw [ih]
        _ = normalizedSolomonoffPrior (biasMonoMachine U [] b₂) (b₀ :: xs) *
              (solomonoffSemimeasure U ((b₀ :: xs) ++ [false]) /
                (solomonoffSemimeasure U ((b₀ :: xs) ++ [false]) +
                  solomonoffSemimeasure U ((b₀ :: xs) ++ [true]))) *
              normalizedSolomonoffPrior (biasMonoMachine U [] b₁) [b₀] := by ring
    · rw [normalizedSolomonoffPrior_append_true, normalizedSolomonoffPrior_append_true,
        hs10, hs11, hs20, hs21]
      have hrat :
          ((1 / 2 : ℝ) * solomonoffSemimeasure U ((b₀ :: xs) ++ [true])) /
            ((1 / 2 : ℝ) * solomonoffSemimeasure U ((b₀ :: xs) ++ [false]) +
              (1 / 2 : ℝ) * solomonoffSemimeasure U ((b₀ :: xs) ++ [true])) =
          solomonoffSemimeasure U ((b₀ :: xs) ++ [true]) /
            (solomonoffSemimeasure U ((b₀ :: xs) ++ [false]) +
              solomonoffSemimeasure U ((b₀ :: xs) ++ [true])) := by
        field_simp [hsum_pos.ne']
      rw [hrat]
      calc normalizedSolomonoffPrior (biasMonoMachine U [] b₁) (b₀ :: xs) *
            (solomonoffSemimeasure U ((b₀ :: xs) ++ [true]) /
              (solomonoffSemimeasure U ((b₀ :: xs) ++ [false]) +
                solomonoffSemimeasure U ((b₀ :: xs) ++ [true]))) *
            normalizedSolomonoffPrior (biasMonoMachine U [] b₂) [b₀]
          = (normalizedSolomonoffPrior (biasMonoMachine U [] b₁) (b₀ :: xs) *
              normalizedSolomonoffPrior (biasMonoMachine U [] b₂) [b₀]) *
              (solomonoffSemimeasure U ((b₀ :: xs) ++ [true]) /
                (solomonoffSemimeasure U ((b₀ :: xs) ++ [false]) +
                  solomonoffSemimeasure U ((b₀ :: xs) ++ [true]))) := by ring
        _ = (normalizedSolomonoffPrior (biasMonoMachine U [] b₂) (b₀ :: xs) *
              normalizedSolomonoffPrior (biasMonoMachine U [] b₁) [b₀]) *
              (solomonoffSemimeasure U ((b₀ :: xs) ++ [true]) /
                (solomonoffSemimeasure U ((b₀ :: xs) ++ [false]) +
                  solomonoffSemimeasure U ((b₀ :: xs) ++ [true]))) := by rw [ih]
        _ = normalizedSolomonoffPrior (biasMonoMachine U [] b₂) (b₀ :: xs) *
              (solomonoffSemimeasure U ((b₀ :: xs) ++ [true]) /
                (solomonoffSemimeasure U ((b₀ :: xs) ++ [false]) +
                  solomonoffSemimeasure U ((b₀ :: xs) ++ [true]))) *
              normalizedSolomonoffPrior (biasMonoMachine U [] b₁) [b₀] := by ring

private lemma normalizedSolomonoffPrior_biasMonoMachine_dom
    {U : List Bool → ℕ → Option (List Bool)} (hU : IsUniversalMonotoneMachine U)
    (b₁ b₂ : Bool) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : List Bool,
      c * normalizedSolomonoffPrior (biasMonoMachine U [] b₁) x ≤
        normalizedSolomonoffPrior (biasMonoMachine U [] b₂) x := by
  have hU₁ := isUniversalMonotoneMachine_biasMonoMachine hU [] b₁
  have hU₂ := isUniversalMonotoneMachine_biasMonoMachine hU [] b₂
  have ho₁ := isOpenMinded_normalizedSolomonoffPrior hU₁
  have ho₂ := isOpenMinded_normalizedSolomonoffPrior hU₂
  let c : ℝ := min 1 (min
    (normalizedSolomonoffPrior (biasMonoMachine U [] b₂) [false] /
      normalizedSolomonoffPrior (biasMonoMachine U [] b₁) [false])
    (normalizedSolomonoffPrior (biasMonoMachine U [] b₂) [true] /
      normalizedSolomonoffPrior (biasMonoMachine U [] b₁) [true]))
  have hc_pos : 0 < c := by
    dsimp only [c]
    exact lt_min zero_lt_one (lt_min (div_pos (ho₂ [false]) (ho₁ [false]))
      (div_pos (ho₂ [true]) (ho₁ [true])))
  refine ⟨c, hc_pos, fun x ↦ ?_⟩
  cases x with
  | nil =>
    rw [normalizedSolomonoffPrior_nil, normalizedSolomonoffPrior_nil, mul_one]
    exact min_le_left _ _
  | cons b₀ xs =>
    have hc_le : c * normalizedSolomonoffPrior (biasMonoMachine U [] b₁) [b₀] ≤
        normalizedSolomonoffPrior (biasMonoMachine U [] b₂) [b₀] := by
      rw [← le_div_iff₀ (ho₁ [b₀])]
      cases b₀
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    have hmul :
        c * normalizedSolomonoffPrior (biasMonoMachine U [] b₁) (b₀ :: xs) *
            normalizedSolomonoffPrior (biasMonoMachine U [] b₂) [b₀] ≤
          normalizedSolomonoffPrior (biasMonoMachine U [] b₂) (b₀ :: xs) *
            normalizedSolomonoffPrior (biasMonoMachine U [] b₂) [b₀] := by
      calc c * normalizedSolomonoffPrior (biasMonoMachine U [] b₁) (b₀ :: xs) *
            normalizedSolomonoffPrior (biasMonoMachine U [] b₂) [b₀]
          = c * (normalizedSolomonoffPrior (biasMonoMachine U [] b₁) (b₀ :: xs) *
              normalizedSolomonoffPrior (biasMonoMachine U [] b₂) [b₀]) := by ring
        _ = c * (normalizedSolomonoffPrior (biasMonoMachine U [] b₂) (b₀ :: xs) *
              normalizedSolomonoffPrior (biasMonoMachine U [] b₁) [b₀]) := by
            rw [normalizedSolomonoffPrior_biasMonoMachine_cross hU b₁ b₂ b₀ xs]
        _ = (c * normalizedSolomonoffPrior (biasMonoMachine U [] b₁) [b₀]) *
              normalizedSolomonoffPrior (biasMonoMachine U [] b₂) (b₀ :: xs) := by ring
        _ ≤ normalizedSolomonoffPrior (biasMonoMachine U [] b₂) [b₀] *
              normalizedSolomonoffPrior (biasMonoMachine U [] b₂) (b₀ :: xs) :=
            mul_le_mul_of_nonneg_right hc_le (ho₂ (b₀ :: xs)).le
        _ = normalizedSolomonoffPrior (biasMonoMachine U [] b₂) (b₀ :: xs) *
              normalizedSolomonoffPrior (biasMonoMachine U [] b₂) [b₀] := by ring
    exact le_of_mul_le_mul_right hmul (ho₂ [b₀])

/-- **Non-degenerate witness for mutually dominating distinct universal monotone machines**:
there exist distinct universal monotone machines `U₁` and `U₂` whose normalized Solomonoff priors
are distinct, induce distinct probability measures, mutually dominate each other up to positive
multiplicative constants, and are mutually absolutely continuous. -/
theorem exists_distinct_universalMonotoneMachines_mutual_domination :
    ∃ (U₁ U₂ : List Bool → ℕ → Option (List Bool))
      (hU₁ : IsUniversalMonotoneMachine U₁) (hU₂ : IsUniversalMonotoneMachine U₂),
      U₁ ≠ U₂ ∧
      normalizedSolomonoffPrior U₁ ≠ normalizedSolomonoffPrior U₂ ∧
      normalizedSolomonoffMeasure hU₁ ≠ normalizedSolomonoffMeasure hU₂ ∧
      (∃ c : ℝ, 0 < c ∧ ∀ x : List Bool,
        c * normalizedSolomonoffPrior U₁ x ≤ normalizedSolomonoffPrior U₂ x) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ x : List Bool,
        c * normalizedSolomonoffPrior U₂ x ≤ normalizedSolomonoffPrior U₁ x) ∧
      normalizedSolomonoffMeasure hU₁ ≪ normalizedSolomonoffMeasure hU₂ ∧
      normalizedSolomonoffMeasure hU₂ ≪ normalizedSolomonoffMeasure hU₁ := by
  let U₁ := biasMonoMachine univMonoStep [] false
  let U₂ := biasMonoMachine univMonoStep [] true
  have hU₁ : IsUniversalMonotoneMachine U₁ :=
    isUniversalMonotoneMachine_biasMonoMachine isUniversalMonotoneMachine_univMonoStep [] false
  have hU₂ : IsUniversalMonotoneMachine U₂ :=
    isUniversalMonotoneMachine_biasMonoMachine isUniversalMonotoneMachine_univMonoStep [] true
  have hΛ₁_gt : (1 / 2 : ℝ) < normalizedSolomonoffPrior U₁ [false] := by
    have h0 : solomonoffSemimeasure U₁ ([] ++ [false]) =
        (1 / 2 : ℝ) + (1 / 2 : ℝ) * solomonoffSemimeasure univMonoStep [false] :=
      solomonoffSemimeasure_biasMonoMachine_of_prefix (List.prefix_refl [false])
    have h1 : solomonoffSemimeasure U₁ ([] ++ [true]) =
        (1 / 2 : ℝ) * solomonoffSemimeasure univMonoStep [true] :=
      solomonoffSemimeasure_biasMonoMachine_not_bit [] false
    have hlt1 : solomonoffSemimeasure univMonoStep [true] < 1 :=
      (solomonoffSemimeasure_antitone_of_prefix univMonoStep
        (List.prefix_append [] [true])).trans_lt solomonoffSemimeasure_nil_lt_one_univMonoStep
    have h0_nonneg : 0 ≤ solomonoffSemimeasure univMonoStep [false] :=
      solomonoffSemimeasure_nonneg _ _
    have hsum_pos : 0 < solomonoffSemimeasure U₁ ([] ++ [false]) +
        solomonoffSemimeasure U₁ ([] ++ [true]) :=
      add_pos (solomonoffSemimeasure_pos hU₁ _) (solomonoffSemimeasure_pos hU₁ _)
    have heq : ([false] : List Bool) = [] ++ [false] := rfl
    rw [heq, normalizedSolomonoffPrior_append_false_eq hU₁ [],
      normalizedSolomonoffPrior_nil, one_mul, lt_div_iff₀ hsum_pos]
    linarith
  have hΛ₂_lt : normalizedSolomonoffPrior U₂ [false] < (1 / 2 : ℝ) := by
    have h0 : solomonoffSemimeasure U₂ ([] ++ [false]) =
        (1 / 2 : ℝ) * solomonoffSemimeasure univMonoStep [false] :=
      solomonoffSemimeasure_biasMonoMachine_not_bit [] true
    have h1 : solomonoffSemimeasure U₂ ([] ++ [true]) =
        (1 / 2 : ℝ) + (1 / 2 : ℝ) * solomonoffSemimeasure univMonoStep [true] :=
      solomonoffSemimeasure_biasMonoMachine_of_prefix (List.prefix_refl [true])
    have hlt0 : solomonoffSemimeasure univMonoStep [false] < 1 :=
      (solomonoffSemimeasure_antitone_of_prefix univMonoStep
        (List.prefix_append [] [false])).trans_lt solomonoffSemimeasure_nil_lt_one_univMonoStep
    have h1_nonneg : 0 ≤ solomonoffSemimeasure univMonoStep [true] :=
      solomonoffSemimeasure_nonneg _ _
    have hsum_pos : 0 < solomonoffSemimeasure U₂ ([] ++ [false]) +
        solomonoffSemimeasure U₂ ([] ++ [true]) :=
      add_pos (solomonoffSemimeasure_pos hU₂ _) (solomonoffSemimeasure_pos hU₂ _)
    have heq : ([false] : List Bool) = [] ++ [false] := rfl
    rw [heq, normalizedSolomonoffPrior_append_false_eq hU₂ [],
      normalizedSolomonoffPrior_nil, one_mul, div_lt_iff₀ hsum_pos]
    linarith
  have hΛ_ne : normalizedSolomonoffPrior U₁ ≠ normalizedSolomonoffPrior U₂ := fun h ↦ by
    have hval := congrFun h [false]
    linarith
  have hU_ne : U₁ ≠ U₂ := fun h ↦ hΛ_ne (congrArg normalizedSolomonoffPrior h)
  have hM_ne : normalizedSolomonoffMeasure hU₁ ≠ normalizedSolomonoffMeasure hU₂ := fun h ↦ by
    have hval := congrArg (fun μ : Measure (ℕ → Bool) ↦
      μ.real (ProbabilityTheory.wordCylinder [false])) h
    rw [normalizedSolomonoffMeasure_real_wordCylinder,
      normalizedSolomonoffMeasure_real_wordCylinder] at hval
    linarith
  have hdom₁₂ := normalizedSolomonoffPrior_biasMonoMachine_dom
    isUniversalMonotoneMachine_univMonoStep false true
  have hdom₂₁ := normalizedSolomonoffPrior_biasMonoMachine_dom
    isUniversalMonotoneMachine_univMonoStep true false
  have hac₁₂ : normalizedSolomonoffMeasure hU₁ ≪ normalizedSolomonoffMeasure hU₂ := by
    rw [normalizedSolomonoffMeasure_def, normalizedSolomonoffMeasure_def]
    exact absolutelyContinuous_toMeasure_of_cylinder_domination
      (isPreMeasure_normalizedSolomonoffPrior hU₁)
      (isPreMeasure_normalizedSolomonoffPrior hU₂) hdom₁₂
  have hac₂₁ : normalizedSolomonoffMeasure hU₂ ≪ normalizedSolomonoffMeasure hU₁ := by
    rw [normalizedSolomonoffMeasure_def, normalizedSolomonoffMeasure_def]
    exact absolutelyContinuous_toMeasure_of_cylinder_domination
      (isPreMeasure_normalizedSolomonoffPrior hU₂)
      (isPreMeasure_normalizedSolomonoffPrior hU₁) hdom₂₁
  exact ⟨U₁, U₂, hU₁, hU₂, hU_ne, hΛ_ne, hM_ne, hdom₁₂, hdom₂₁, hac₁₂, hac₂₁⟩

/-- **Non-degenerate witness for a mutually absolutely continuous family of open-minded
computable pre-measures**: `fairCoinPreMeasure` and `biasedFirstBitPreMeasure` form a
nontrivial 2-element family of open-minded computable pre-measures whose induced probability
measures are mutually absolutely continuous. -/
theorem exists_nontrivial_family_mutually_ac_computable :
    ∃ (p : Fin 2 → List Bool → ℝ) (hp : ∀ i, IsPreMeasure (p i)),
      p 0 ≠ p 1 ∧
      (∀ i, IsOpenMinded (p i)) ∧
      (∀ i, IsComputablePreMeasure (p i)) ∧
      (∀ i j, (hp i).toMeasure ≪ (hp j).toMeasure) := by
  let p : Fin 2 → List Bool → ℝ := fun i ↦
    if i = 0 then fairCoinPreMeasure else biasedFirstBitPreMeasure
  have hp : ∀ i, IsPreMeasure (p i) := by
    intro i; fin_cases i
    · exact isPreMeasure_fairCoinPreMeasure
    · exact isPreMeasure_biasedFirstBitPreMeasure
  have hne : p 0 ≠ p 1 := by
    intro h
    have h0 := congrFun h [false]
    dsimp only [p] at h0
    norm_num [fairCoinPreMeasure_def, biasedFirstBitPreMeasure] at h0
  have ho : ∀ i, IsOpenMinded (p i) := by
    intro i; fin_cases i
    · exact isOpenMinded_fairCoinPreMeasure
    · exact isOpenMinded_biasedFirstBitPreMeasure
  have hc : ∀ i, IsComputablePreMeasure (p i) := by
    intro i; fin_cases i
    · exact isComputablePreMeasure_fairCoinPreMeasure
    · exact isComputablePreMeasure_biasedFirstBitPreMeasure
  have h01 : (hp 0).toMeasure ≪ (hp 1).toMeasure := by
    refine absolutelyContinuous_toMeasure_of_cylinder_domination (hp 0) (hp 1)
      ⟨(2 / 3 : ℝ), by norm_num, fun x ↦ ?_⟩
    change (2 / 3 : ℝ) * fairCoinPreMeasure x ≤ biasedFirstBitPreMeasure x
    cases x with
    | nil => norm_num [fairCoinPreMeasure_def, biasedFirstBitPreMeasure]
    | cons b xs =>
      cases b <;>
        simp only [fairCoinPreMeasure_def, biasedFirstBitPreMeasure, List.length_cons,
          pow_succ] <;>
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) xs.length]
  have h10 : (hp 1).toMeasure ≪ (hp 0).toMeasure := by
    refine absolutelyContinuous_toMeasure_of_cylinder_domination (hp 1) (hp 0)
      ⟨(3 / 4 : ℝ), by norm_num, fun x ↦ ?_⟩
    change (3 / 4 : ℝ) * biasedFirstBitPreMeasure x ≤ fairCoinPreMeasure x
    cases x with
    | nil => norm_num [fairCoinPreMeasure_def, biasedFirstBitPreMeasure]
    | cons b xs =>
      cases b <;>
        simp only [fairCoinPreMeasure_def, biasedFirstBitPreMeasure, List.length_cons,
          pow_succ] <;>
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) xs.length]
  have hac : ∀ i j, (hp i).toMeasure ≪ (hp j).toMeasure := by
    intro i j; fin_cases i <;> fin_cases j
    · exact Measure.AbsolutelyContinuous.rfl
    · exact h01
    · exact h10
    · exact Measure.AbsolutelyContinuous.rfl
  exact ⟨p, hp, hne, ho, hc, hac⟩

/-- **Characterization of Blackwell–Dubin merging for normalized Solomonoff priors**: for any two
universal monotone machines `U` and `U'`, `normalizedSolomonoffMeasure hU ≪
normalizedSolomonoffMeasure hU'` holds if and only if the posterior total variational distance
converges to `0` almost surely under `normalizedSolomonoffMeasure hU`. -/
theorem blackwell_dubin_merging_normalizedSolomonoffMeasure_iff
    {U U' : List Bool → ℕ → Option (List Bool)}
    (hU : IsUniversalMonotoneMachine U) (hU' : IsUniversalMonotoneMachine U') :
    normalizedSolomonoffMeasure hU ≪ normalizedSolomonoffMeasure hU' ↔
      ∀ᵐ ω ∂normalizedSolomonoffMeasure hU, Filter.Tendsto
        (fun n ↦ totalVariationDist (condEvidenceMeasure (normalizedSolomonoffMeasure hU) n ω)
          (condEvidenceMeasure (normalizedSolomonoffMeasure hU') n ω))
        Filter.atTop (nhds 0) := by
  refine ⟨blackwell_dubin_merging_normalizedSolomonoffMeasure hU hU', fun hmerge ↦ ?_⟩
  by_contra hnot
  have hpol := nielsen_stewart_polarization
    (isOpenMindedMeasure_normalizedSolomonoffMeasure hU)
    (isOpenMindedMeasure_normalizedSolomonoffMeasure hU') hnot
  have hsub : {ω : ℕ → Bool |
      Filter.Tendsto
        (fun n ↦ totalVariationDist (condEvidenceMeasure (normalizedSolomonoffMeasure hU) n ω)
          (condEvidenceMeasure (normalizedSolomonoffMeasure hU') n ω))
        Filter.atTop (nhds 1)} ⊆
      ({ω : ℕ → Bool |
        Filter.Tendsto
          (fun n ↦ totalVariationDist (condEvidenceMeasure (normalizedSolomonoffMeasure hU) n ω)
            (condEvidenceMeasure (normalizedSolomonoffMeasure hU') n ω))
          Filter.atTop (nhds 0)})ᶜ := by
    intro ω h1 h0
    exact zero_ne_one (tendsto_nhds_unique h0 h1)
  exact hpol.ne' (measure_mono_null hsub (mem_ae_iff.mp hmerge))

end AgreementAndWitnesses

end Papers.arxiv_2206_06473

