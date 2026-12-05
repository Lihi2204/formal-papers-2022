module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamaludin Dingle, "Optima and Simplicity in
   Nature", arXiv:2210.02564, https://arxiv.org/abs/2210.02564. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_02564.ListEncodings
public import Papers.arxiv_2210_02564.RankOrdering
public import Papers.arxiv_2210_02564.TriplePrefixMachine

/-!
# Rank-Optimization Complexity Bounds and Machine Invariance

Formalizes the universal prefix-free machine invariance theorem (Section 2, Eq. (1)) and the
main algorithmic complexity bounds for ranked, optimal, and least-optimal discrete configurations
(Section 3,  / Eq. (3),  / Eq. (4), and the
$r = |\mathcal{X}|$ worst-configuration bound) of Kamaludin Dingle's preprint *"Optima and
Simplicity in Nature"* (`arXiv:2210.02564`).

## Main declarations

- `IsUniversalPrefixMachine`, `machineComplexityCond`, `abs_sub_machineComplexityCond_le`:
  prefix Kolmogorov complexity $K_U(x \mid y)$ (Eq. (1)) and machine invariance up to an
  additive constant.
- `prefixComplexityGivenNat_rankElem_le`, `prefixComplexityGivenNat_rankElem_word_le`,
  `prefixComplexityGivenNat_rankElem_finset_le`, `prefixComplexityGivenNat_rankElem_int_le`,
  `prefixComplexityGivenNat_rankElem_nat_le`: Eq. (3),
  $K(x^*_r \mid n) \le K(\mathcal{X} \mid n) + K(f) + K(r \mid n) + O(1)$.
- `prefixComplexityGivenNat_rankElem_bounded_of_simple`,
  `prefixComplexityGivenNat_optimalElem_le`,
  `prefixComplexityGivenNat_optimalElem_bounded_of_simple`: Eq. (4) and
  complexity of the global optimum $x^* = x^*_1$.
- `prefixComplexityNatGivenNat_length_le_wordListComplexityGivenNat`,
  `prefixComplexityGivenNat_worstElem_le`,
  `prefixComplexityGivenNat_worstElem_bounded_of_simple`,
  `prefixComplexityNatGivenNat_two_pow_le`: least-optimal configuration complexity and
  $K(2^n \mid n) = O(1)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_02564

open Computability Encodable Denumerable

section UniversalInvariance

/-- A prefix-free machine `U` is universal if it simulates every prefix-free machine `M` via a
fixed prefix `π`. -/
def IsUniversalPrefixMachine (U : List Bool → List Bool →. List Bool) : Prop :=
  IsPrefixFreeMachine U ∧
    ∀ M : List Bool → List Bool →. List Bool, IsPrefixFreeMachine M →
      ∃ π : List Bool, ∀ p y : List Bool, U (π ++ p) y = M p y

/-- Definitional characterization of `IsUniversalPrefixMachine`. -/
lemma isUniversalPrefixMachine_def (U : List Bool → List Bool →. List Bool) :
    IsUniversalPrefixMachine U =
      (IsPrefixFreeMachine U ∧
        ∀ M : List Bool → List Bool →. List Bool, IsPrefixFreeMachine M →
          ∃ π : List Bool, ∀ p y : List Bool, U (π ++ p) y = M p y) := by rfl

/-- Characterization of `IsUniversalPrefixMachine`. -/
@[simp, grind =] lemma isUniversalPrefixMachine_iff {U : List Bool → List Bool →. List Bool} :
    IsUniversalPrefixMachine U ↔
      IsPrefixFreeMachine U ∧
        ∀ M : List Bool → List Bool →. List Bool, IsPrefixFreeMachine M →
          ∃ π : List Bool, ∀ p y : List Bool, U (π ++ p) y = M p y := by
  simp only [isUniversalPrefixMachine_def]

/-- `Computability.univPrefixMachine` is universal. -/
theorem isUniversalPrefixMachine_univPrefixMachine :
    IsUniversalPrefixMachine univPrefixMachine :=
  ⟨isPrefixFreeMachine_univPrefixMachine, fun _ hM ↦ universal_univPrefixMachine hM⟩

private lemma exists_prog_of_universal {U : List Bool → List Bool →. List Bool}
    (hU : IsUniversalPrefixMachine U) (x y : List Bool) :
    ∃ n : ℕ, ∃ p : List Bool, p.length = n ∧ x ∈ U p y := by
  obtain ⟨π, hπ⟩ := hU.2 (constNilMachine x) (isPrefixFreeMachine_constNilMachine x)
  exact ⟨(π ++ []).length, π ++ [], rfl, by rw [hπ]; exact Part.mem_some x⟩

/-- Conditional prefix Kolmogorov complexity $K_U(x \mid y)$ (Eq. (1)) with respect to a universal
prefix-free machine `U`. -/
noncomputable def machineComplexityCond {U : List Bool → List Bool →. List Bool}
    (hU : IsUniversalPrefixMachine U) (x y : List Bool) : ℕ :=
  @Nat.find (fun n ↦ ∃ p : List Bool, p.length = n ∧ x ∈ U p y)
    (Classical.decPred _) (exists_prog_of_universal hU x y)

/-- Unconditional prefix Kolmogorov complexity $K_U(x)$ (Eq. (1)). -/
noncomputable def machineComplexity {U : List Bool → List Bool →. List Bool}
    (hU : IsUniversalPrefixMachine U) (x : List Bool) : ℕ :=
  machineComplexityCond hU x []

/-- Invariance theorem (Section 2): any two universal prefix-free machines `U` and `V` induce
complexities differing by at most an additive constant `c`. -/
theorem abs_sub_machineComplexityCond_le {U V : List Bool → List Bool →. List Bool}
    (hU : IsUniversalPrefixMachine U) (hV : IsUniversalPrefixMachine V) :
    ∃ c : ℕ, ∀ x y : List Bool,
      |(machineComplexityCond hU x y : ℤ) - (machineComplexityCond hV x y : ℤ)| ≤ c := by
  classical
  obtain ⟨π₁, hπ₁⟩ := hU.2 V hV.1
  obtain ⟨π₂, hπ₂⟩ := hV.2 U hU.1
  refine ⟨max π₁.length π₂.length, fun x y ↦ ?_⟩
  have hUV : machineComplexityCond hU x y ≤ machineComplexityCond hV x y + π₁.length := by
    obtain ⟨p, hplen, hp⟩ := Nat.find_spec (exists_prog_of_universal hV x y)
    change p.length = machineComplexityCond hV x y at hplen
    have hmem : x ∈ U (π₁ ++ p) y := by rw [hπ₁]; exact hp
    have hmin := Nat.find_min' (exists_prog_of_universal hU x y) ⟨π₁ ++ p, rfl, hmem⟩
    change machineComplexityCond hU x y ≤ (π₁ ++ p).length at hmin
    rw [List.length_append, hplen] at hmin; omega
  have hVU : machineComplexityCond hV x y ≤ machineComplexityCond hU x y + π₂.length := by
    obtain ⟨p, hplen, hp⟩ := Nat.find_spec (exists_prog_of_universal hU x y)
    change p.length = machineComplexityCond hU x y at hplen
    have hmem : x ∈ V (π₂ ++ p) y := by rw [hπ₂]; exact hp
    have hmin := Nat.find_min' (exists_prog_of_universal hV x y) ⟨π₂ ++ p, rfl, hmem⟩
    change machineComplexityCond hV x y ≤ (π₂ ++ p).length at hmin
    rw [List.length_append, hplen] at hmin; omega
  rw [abs_le]
  constructor <;> omega

end UniversalInvariance

section RankComplexityBounds

private lemma computable_list_foldr {γ δ σ : Type*}
    [Primcodable γ] [Primcodable δ] [Primcodable σ]
    {f : γ → List δ} {g : γ → σ} {h : γ → δ × σ → σ}
    (hf : Computable f) (hg : Computable g) (hh : Computable₂ h) :
    Computable (fun a ↦ (f a).foldr (fun b s ↦ h a (b, s)) (g a)) := by
  let step : γ → ℕ × σ → σ := fun a is ↦
    match (f a).reverse[is.1]? with | none => is.2 | some b => h a (b, is.2)
  have hstep : Computable₂ step :=
    (Computable.option_casesOn
      (Computable.list_getElem?.comp (Computable.list_reverse.comp (hf.comp Computable.fst))
        (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)
      (hh.comp (Computable.fst.comp Computable.fst)
        (Computable.pair Computable.snd
          (Computable.snd.comp (Computable.snd.comp Computable.fst)))).to₂).to₂.of_eq fun p ↦ by
      simp only [step]; rcases (f p.1).reverse[p.2.1]? with _ | _ <;> rfl
  refine (Computable.nat_rec (Computable.list_length.comp hf) hg hstep).of_eq fun a ↦ ?_
  suffices H : ∀ (r : List δ) (m : ℕ) (init : σ),
      Nat.rec init (fun i IH ↦ match r[i]? with | none => IH | some b => h a (b, IH)) m =
        (r.take m).foldl (fun IH b ↦ h a (b, IH)) init by
    have h1 := H (f a).reverse (f a).length (g a)
    nth_rw 2 [← (List.length_reverse : (f a).reverse.length = (f a).length)] at h1
    rw [List.take_length, List.foldl_reverse] at h1; exact h1
  intro r m init; induction m with
  | zero => simp
  | succ m ih =>
    dsimp only; rw [ih]; by_cases hm : m < r.length
    · rw [List.getElem?_eq_getElem hm, List.take_succ_eq_append_getElem hm,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
    · rw [List.getElem?_eq_none (not_lt.mp hm)]; dsimp only
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

private lemma computable_orderedInsert {γ τ : Type*} [Primcodable γ] [Primcodable τ]
    {r : τ → τ → Bool} (hr : Computable₂ r)
    {f : γ → τ} {g : γ → List τ} (hf : Computable f) (hg : Computable g) :
    Computable (fun a ↦ (g a).orderedInsert (fun x y ↦ r x y = true) (f a)) := by
  let op : γ → τ × (List τ × List τ) → List τ × List τ := fun a bacc ↦
    if r (f a) bacc.1 then (f a :: bacc.1 :: bacc.2.2, bacc.1 :: bacc.2.2)
    else (bacc.1 :: bacc.2.1, bacc.1 :: bacc.2.2)
  have hop : Computable₂ op := by
    let Q := γ × (τ × (List τ × List τ))
    have htl : Computable (fun q : Q ↦ q.2.1 :: q.2.2.2) :=
      Computable.list_cons.comp (Computable.fst.comp Computable.snd)
        (Computable.snd.comp (Computable.snd.comp Computable.snd))
    exact (Computable.cond (hr.comp (hf.comp Computable.fst) (Computable.fst.comp Computable.snd))
      (Computable.pair (Computable.list_cons.comp (hf.comp Computable.fst) htl) htl)
      (Computable.pair (Computable.list_cons.comp (Computable.fst.comp Computable.snd)
        (Computable.fst.comp (Computable.snd.comp Computable.snd))) htl)).to₂.of_eq fun q ↦ by
      simp only [op]; cases r (f q.1) q.2.1 <;> rfl
  refine (Computable.fst.comp (computable_list_foldr hg
    (Computable.pair (Computable.list_cons.comp hf (Computable.const [])) (Computable.const []))
    hop)).of_eq fun a ↦ ?_
  suffices H : ∀ l : List τ, l.foldr (fun b acc ↦ op a (b, acc)) ([f a], []) =
      (l.orderedInsert (fun x y ↦ r x y = true) (f a), l) by rw [H (g a)]
  intro l; induction l with
  | nil => simp
  | cons b m ih =>
    simp only [List.foldr_cons, ih, op, List.orderedInsert_cons]
    by_cases h : r (f a) b = true
    · simp [h]
    · simp [Bool.eq_false_iff.mpr h]

private lemma computable_insertionSort {γ τ : Type*} [Primcodable γ] [Primcodable τ]
    {r : τ → τ → Bool} (hr : Computable₂ r) {g : γ → List τ} (hg : Computable g) :
    Computable (fun a ↦ (g a).insertionSort (fun x y ↦ r x y = true)) :=
  (computable_list_foldr hg (Computable.const []) (computable_orderedInsert hr
    (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)).to₂).of_eq
    fun a ↦ by induction g a with | nil => simp | cons b m ih => simp [ih]

private lemma primrec_zipIdx {τ : Type*} [Primcodable τ] :
    Primrec (List.zipIdx : List τ → List (τ × ℕ)) := by
  have hfold : Primrec (fun l : List τ ↦
      (l.foldl (fun acc a ↦ (a, acc.length) :: acc) []).reverse) :=
    Primrec.list_reverse.comp (Primrec.list_foldl Primrec.id (Primrec.const [])
      (Primrec.list_cons.comp (Primrec.pair (Primrec.snd.comp Primrec.snd)
        (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.fst.comp Primrec.snd)).to₂)
  refine hfold.of_eq fun l ↦ ?_
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    have hlen : (xs.foldl (fun acc a ↦ (a, acc.length) :: acc) []).length = xs.length := by
      have := congr_arg List.length ih; simpa using this
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.reverse_cons, ih, hlen,
      List.zipIdx_append]; simp

private def evalOneBounded (α β : Type*) [Primcodable α] [Primcodable β]
    (c : Nat.Partrec.Code) (k : ℕ) (x : α) : Option (α × β) :=
  (c.evaln k (Encodable.encode x)).bind fun m ↦ (Encodable.decode (α := β) m).map fun y ↦ (x, y)

private lemma primrec_evalOneBounded (α β : Type*) [Primcodable α] [Primcodable β] :
    Primrec (fun a : (Nat.Partrec.Code × ℕ) × α ↦ evalOneBounded α β a.1.1 a.1.2 a.2) :=
  Primrec.option_bind (Nat.Partrec.Code.primrec_evaln.comp <|
    ((Primrec.snd.comp Primrec.fst).pair (Primrec.fst.comp Primrec.fst)).pair
      (Primrec.encode.comp Primrec.snd))
    (Primrec.option_map (Primrec.decode.comp Primrec.snd)
      (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd).to₂).to₂

private def evalListStepFn (α β : Type*) [Primcodable α] [Primcodable β]
    (ck : Nat.Partrec.Code × ℕ) (xacc : α × Option (List (α × β))) : Option (List (α × β)) :=
  (evalOneBounded α β ck.1 ck.2 xacc.1).bind fun p ↦ xacc.2.map (p :: ·)

private lemma primrec_evalListStepFn (α β : Type*) [Primcodable α] [Primcodable β] :
    Primrec₂ (evalListStepFn α β) :=
  (Primrec.option_bind
    ((primrec_evalOneBounded α β).comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))
    (Primrec.option_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂).to₂

private def evalListBounded (α β : Type*) [Primcodable α] [Primcodable β]
    (c : Nat.Partrec.Code) (k : ℕ) (L : List α) : Option (List (α × β)) :=
  L.foldr (fun x acc ↦ evalListStepFn α β (c, k) (x, acc)) (some [])

private lemma evalListBounded_cons (α β : Type*) [Primcodable α] [Primcodable β]
    (c : Nat.Partrec.Code) (k : ℕ) (x : α) (xs : List α) :
    evalListBounded α β c k (x :: xs) =
      (evalOneBounded α β c k x).bind fun p ↦ (evalListBounded α β c k xs).map (p :: ·) := rfl

private lemma primrec_evalListBounded (α β : Type*) [Primcodable α] [Primcodable β] :
    Primrec (fun a : (Nat.Partrec.Code × ℕ) × List α ↦ evalListBounded α β a.1.1 a.1.2 a.2) :=
  Primrec.list_foldr Primrec.snd (Primrec.const (some []))
    ((primrec_evalListStepFn α β).comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂

private lemma evalListBounded_mono {α β : Type*} [Primcodable α] [Primcodable β]
    {c : Nat.Partrec.Code} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {L : List α} {pairs : List (α × β)} (h : evalListBounded α β c k₁ L = some pairs) :
    evalListBounded α β c k₂ L = some pairs := by
  induction L generalizing pairs with
  | nil => exact h
  | cons x xs ih =>
    rw [evalListBounded_cons, Option.bind_eq_some_iff] at h ⊢
    rcases h with ⟨p, h1, h2⟩
    rcases Option.map_eq_some_iff.mp h2 with ⟨rest, h2', rfl⟩
    rcases Option.bind_eq_some_iff.mp h1 with ⟨m, hm, hp⟩
    exact ⟨p, Option.bind_eq_some_iff.mpr ⟨m, Nat.Partrec.Code.evaln_mono hk hm, hp⟩,
      by rw [ih h2']; rfl⟩

private lemma exists_evalListBounded_of_computesFun
    {α β : Type*} [Primcodable α] [Primcodable β]
    {c : Nat.Partrec.Code} {f : α → β} (hc : ComputesFun c f) (L : List α) :
    ∃ k : ℕ, evalListBounded α β c k L = some (L.map fun x ↦ (x, f x)) := by
  induction L with
  | nil => exact ⟨0, rfl⟩
  | cons x xs ih =>
    obtain ⟨k₁, hk₁⟩ :=
      Nat.Partrec.Code.evaln_complete.mp ((computesFun_iff.mp hc x) ▸ Part.mem_some _)
    obtain ⟨k₂, hk₂⟩ := ih; refine ⟨max k₁ k₂, ?_⟩; rw [evalListBounded_cons, List.map_cons]
    have hevn : c.evaln (max k₁ k₂) (Encodable.encode x) = some (Encodable.encode (f x)) :=
      Nat.Partrec.Code.evaln_mono (le_max_left k₁ k₂) hk₁
    have hx' : evalOneBounded α β c (max k₁ k₂) x = some (x, f x) := by simp [evalOneBounded, hevn]
    rw [hx', evalListBounded_mono (le_max_right k₁ k₂) hk₂]; rfl

private lemma primrec_nat_le_bool : Primrec (fun p : ℕ × ℕ ↦ decide (p.1 ≤ p.2)) := by
  refine (Primrec.beq.comp Primrec.nat_sub (Primrec.const 0)).of_eq fun p ↦ ?_
  rcases e : p.1 - p.2 with _ | k
  · have hle : p.1 ≤ p.2 := Nat.sub_eq_zero_iff_le.mp e; simp [hle]
  · have hgt : ¬ (p.1 ≤ p.2) := not_le.mpr (Nat.lt_of_sub_eq_succ e); simp [hgt, e]

private def boolOptComb (b : Bool × Bool × Bool) : Bool := !b.1 || (b.2.1 && b.2.2)

private lemma primrec_boolOptComb : Primrec boolOptComb :=
  Primrec.or.comp (Primrec.not.comp Primrec.fst)
    (Primrec.and.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

private def pairOptLe {α β : Type*} (leB : β → β → Bool) (a b : (α × β) × ℕ) : Bool :=
  boolOptComb (leB a.1.2 b.1.2, leB b.1.2 a.1.2, decide (a.2 ≤ b.2))

private lemma pairOptLe_eq_optLe {α β : Type*} [LinearOrder β]
    {leB : β → β → Bool} (hle : ∀ x y : β, leB x y = true ↔ x ≤ y)
    (f : α → β) (a b : α × ℕ) :
    pairOptLe leB ((a.1, f a.1), a.2) ((b.1, f b.1), b.2) = optLe f a b := by
  rcases lt_trichotomy (f b.1) (f a.1) with hlt | heq | hgt
  · have h1 : leB (f a.1) (f b.1) = false :=
      Bool.eq_false_iff.mpr fun h ↦ not_lt_of_ge ((hle _ _).mp h) hlt
    simp [pairOptLe, boolOptComb, optLe_def, h1, hlt]
  · have h1 : leB (f a.1) (f b.1) = true := (hle _ _).mpr (le_of_eq heq.symm)
    rw [heq] at h1; simp [pairOptLe, boolOptComb, optLe_def, h1, heq]
  · have h1 : leB (f a.1) (f b.1) = true := (hle _ _).mpr (le_of_lt hgt)
    have h2 : leB (f b.1) (f a.1) = false :=
      Bool.eq_false_iff.mpr fun h ↦ not_lt_of_ge ((hle _ _).mp h) hgt
    simp only [pairOptLe, boolOptComb, optLe_def, h1, h2]
    symm
    exact decide_eq_false_iff_not.mpr fun h ↦ by
      rcases h with hlt | ⟨heq, _⟩
      · exact absurd hlt (not_lt_of_gt hgt)
      · exact absurd heq (ne_of_gt hgt)

private lemma computable_pairOptLe {α β : Type*} [Primcodable α] [Primcodable β]
    {leB : β → β → Bool} (hle : Computable (fun p : β × β ↦ leB p.1 p.2)) :
    Computable₂ (pairOptLe (α := α) leB) :=
  (primrec_boolOptComb.to_comp.comp
    ((hle.comp (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))).to_comp).pair
      ((hle.comp (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).to_comp).pair
        (primrec_nat_le_bool.comp (Primrec.pair (Primrec.snd.comp Primrec.fst)
          (Primrec.snd.comp Primrec.snd))).to_comp))).to₂

private def evalListStep (α β : Type*) [Primcodable α] [Primcodable β]
    (z : List Bool × List Bool × List Bool) (k : ℕ) : Option (List (α × β)) :=
  (decodeList (α := α) z.1).bind fun L ↦
    evalListBounded α β (Denumerable.ofNat Nat.Partrec.Code z.2.1.length) k L

private lemma evalListStep_mono (α β : Type*) [Primcodable α] [Primcodable β]
    (z : List Bool × List Bool × List Bool) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {pairs : List (α × β)} (h : evalListStep α β z k₁ = some pairs) :
    evalListStep α β z k₂ = some pairs := by
  dsimp only [evalListStep] at h ⊢
  cases hdec : decodeList (α := α) z.1 with
  | none => simp [hdec] at h
  | some L => simp only [hdec] at h ⊢; exact evalListBounded_mono hk h

private lemma primrec_evalListStep (α β : Type*) [Primcodable α] [Primcodable β] :
    Primrec (fun a : (List Bool × List Bool × List Bool) × ℕ ↦ evalListStep α β a.1 a.2) :=
  Primrec.option_bind (primrec_decodeList.comp (Primrec.fst.comp Primrec.fst))
    (((primrec_evalListBounded α β).comp
      ((((Primrec.ofNat Nat.Partrec.Code).comp (Primrec.list_length.comp
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))).comp Primrec.fst).pair
        (Primrec.snd.comp Primrec.fst) |>.pair Primrec.snd)).to₂)

private def sortRankedPairs {α β : Type*} (leB : β → β → Bool) (pairs : List (α × β)) : List α :=
  ((pairs.zipIdx).insertionSort (fun a b ↦ pairOptLe leB a b = true)).map (fun p ↦ p.1.1)

private def indexRankedBits (α : Type*) {β : Type*} [Primcodable α] (leB : β → β → Bool)
    (r : ℕ) (pairs : List (α × β)) : Option (List Bool) :=
  if 1 ≤ r then ((sortRankedPairs leB pairs)[r - 1]?).map toBits else none

private lemma computable_indexRankedBits (α β : Type*) [Primcodable α] [Primcodable β]
    {leB : β → β → Bool} (hle : Computable (fun p : β × β ↦ leB p.1 p.2)) :
    Computable₂ (indexRankedBits α leB) := by
  have hsort : Computable (sortRankedPairs (α := α) leB) :=
    (Primrec.list_map Primrec.id
      (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)).to₂).to_comp.comp
      (computable_insertionSort (computable_pairOptLe hle) primrec_zipIdx.to_comp)
  have hrcond : Computable (fun rp : ℕ × List (α × β) ↦ decide (1 ≤ rp.1)) :=
    (primrec_nat_le_bool.comp (Primrec.pair (Primrec.const 1) Primrec.fst)).to_comp
  have hget : Computable (fun rp : ℕ × List (α × β) ↦ (sortRankedPairs leB rp.2)[rp.1 - 1]?) :=
    Computable.list_getElem?.comp (hsort.comp Computable.snd)
      (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)).to_comp
  have hmap := Computable.option_map hget (primrec_toBits.comp Primrec.snd).to₂.to_comp
  exact (Computable.cond hrcond hmap (Computable.const none)).to₂.of_eq fun rp ↦ by
    simp only [indexRankedBits]; by_cases h : 1 ≤ rp.1 <;> simp [h]

private def rankOptStep (α β : Type*) [Primcodable α] [Primcodable β] (leB : β → β → Bool)
    (z : List Bool × List Bool × List Bool) (k : ℕ) : Option (List Bool) :=
  (evalListStep α β z k).bind (indexRankedBits α leB z.2.2.length)

private lemma computable_rankOptStep (α β : Type*) [Primcodable α] [Primcodable β]
    {leB : β → β → Bool} (hle : Computable (fun p : β × β ↦ leB p.1 p.2)) :
    Computable (fun a : (List Bool × List Bool × List Bool) × ℕ ↦
      rankOptStep α β leB a.1 a.2) :=
  Computable.option_bind (primrec_evalListStep α β).to_comp
    ((computable_indexRankedBits α β hle).comp
      (Primrec.list_length.comp
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))).to_comp
      Computable.snd).to₂

private lemma rankOptStep_mono (α β : Type*) [Primcodable α] [Primcodable β]
    (leB : β → β → Bool) : ∀ z k₁ k₂ x, k₁ ≤ k₂ →
      rankOptStep α β leB z k₁ = some x → rankOptStep α β leB z k₂ = some x := by
  intro z k₁ k₂ x hk h; dsimp only [rankOptStep] at h ⊢
  rcases hp : evalListStep α β z k₁ with _ | pairs
  · rw [hp] at h; simp at h
  · rw [evalListStep_mono α β z hk hp]; rw [hp] at h; exact h

private lemma map_zipIdx_eq {α β : Type*} (f : α → β) (L : List α) :
    (L.map fun x ↦ (x, f x)).zipIdx = L.zipIdx.map fun xi ↦ ((xi.1, f xi.1), xi.2) := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih => simp [List.zipIdx_append, ih]

private lemma exists_step_rankOptStep {α β : Type*} [Primcodable α] [LinearOrder β] [Primcodable β]
    {leB : β → β → Bool} (hle : ∀ x y : β, leB x y = true ↔ x ≤ y)
    {c : Nat.Partrec.Code} {f : α → β} (hc : ComputesFun c f)
    (L : List α) (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ L.length) :
    ∃ k : ℕ, rankOptStep α β leB
      (encodeList L, natAsString (Encodable.encode c), natAsString r) k =
        some (toBits (rankElem f L r hr1 hr2)) := by
  obtain ⟨k, hk⟩ := exists_evalListBounded_of_computesFun hc L; refine ⟨k, ?_⟩
  simp only [rankOptStep, evalListStep, decodeList_encodeList, Option.bind_some, length_natAsString,
    Denumerable.ofNat_encode, hk, indexRankedBits, sortRankedPairs, hr1, ↓reduceIte]
  have hmap_sort : ((L.map fun x ↦ (x, f x)).zipIdx).insertionSort
      (fun a b ↦ pairOptLe leB a b = true) =
      ((L.zipIdx).insertionSort (fun a b ↦ optLe f a b = true)).map
        (fun xi : α × ℕ ↦ ((xi.1, f xi.1), xi.2)) := by
    rw [map_zipIdx_eq]; symm
    refine List.map_insertionSort (fun a b ↦ optLe f a b = true)
      (fun a b ↦ pairOptLe leB a b = true) (fun xi ↦ ((xi.1, f xi.1), xi.2)) L.zipIdx ?_
    intro a _ b _; rw [pairOptLe_eq_optLe hle f a b]
  have hranked : (((L.map fun x ↦ (x, f x)).zipIdx).insertionSort
      (fun a b ↦ pairOptLe leB a b = true)).map (fun p ↦ p.1.1) = rankedList f L := by
    rw [hmap_sort, List.map_map, rankedList_eq_map_insertionSort]; rfl
  rw [hranked, List.getElem?_eq_getElem (by rw [rankedList_length]; omega), rankElem_def]; rfl

/-- General rank-optimization complexity bound over any `Primcodable` configuration type `α` and
any `Primcodable` linear order `β` with computable `≤`. -/
theorem prefixComplexityGivenNat_rankElem_le
    {α β : Type*} [Primcodable α] [LinearOrder β] [Primcodable β]
    (hLe : ComputableRel (· ≤ · : β → β → Prop)) :
    ∃ c : ℕ, ∀ (n : ℕ) (L : List α) (f : α → β) (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ L.length),
      Computable f →
      prefixComplexityGivenNat (toBits (rankElem f L r hr1 hr2)) n ≤
        listComplexityGivenNat L n + funComplexity f + prefixComplexityNatGivenNat r n + c := by
  obtain ⟨d, hd⟩ := hLe
  let leB : β → β → Bool := fun x y ↦ @decide (x ≤ y) (d (x, y))
  have hle_iff : ∀ x y : β, leB x y = true ↔ x ≤ y := fun x y ↦ @decide_eq_true_iff _ (d (x, y))
  have hle_comp : Computable (fun p : β × β ↦ leB p.1 p.2) := hd
  obtain ⟨c, hc⟩ := prefixComplexityCond_le_of_isPrefixFreeMachine
    (isPrefixFreeMachine_tripleStepPrefixMachine univPrefixCode univPrefixCode univPrefixCode
      (computable_rankOptStep α β hle_comp))
  refine ⟨c, fun n L f r hr1 hr2 hf ↦ ?_⟩
  obtain ⟨code_f, hcode_f, hK_f⟩ := exists_code_funComplexity hf
  obtain ⟨q₁, hq₁_len, hq₁⟩ := exists_prog_prefixComplexityCond (encodeList L) (natAsString n)
  obtain ⟨q₂, hq₂_len, hq₂⟩ := exists_prog_prefixComplexity (natAsString (Encodable.encode code_f))
  obtain ⟨q₃, hq₃_len, hq₃⟩ := exists_prog_prefixComplexityCond (natAsString r) (natAsString n)
  rw [← evalPrefixCode_univPrefixCode] at hq₁ hq₂ hq₃
  obtain ⟨k, hk⟩ := exists_step_rankOptStep hle_iff hcode_f L r hr1 hr2
  have hbound := hc (q₁ ++ q₂ ++ q₃) (toBits (rankElem f L r hr1 hr2)) (natAsString n)
    (mem_tripleStepPrefixMachine_of_mem (rankOptStep_mono α β leB) hq₁ hq₂ hq₃ hk)
  rw [List.length_append, List.length_append, hq₁_len, hq₂_len, hq₃_len,
    ← prefixComplexityNat_def, hK_f] at hbound
  simpa [listComplexityGivenNat_def, prefixComplexityNatGivenNat_def,
    prefixComplexityGivenNat_def] using hbound

/-- Main rank-optimization complexity bound (, Eq. (3)):
$K(x^*_r \mid n) \le K(\mathcal{X} \mid n) + K(f) + K(r \mid n) + O(1)$. -/
theorem prefixComplexityGivenNat_rankElem_word_le
    {β : Type*} [LinearOrder β] [Primcodable β]
    (hLe : ComputableRel (· ≤ · : β → β → Prop)) :
    ∃ c : ℕ, ∀ (n : ℕ) (L : List (List Bool)) (f : List Bool → β)
      (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ L.length), Computable f →
      prefixComplexityGivenNat (rankElem f L r hr1 hr2) n ≤
        wordListComplexityGivenNat L n + funComplexity f + prefixComplexityNatGivenNat r n + c := by
  obtain ⟨c₀, hc₀⟩ := prefixComplexityGivenNat_rankElem_le (α := List Bool) hLe
  obtain ⟨c₁, hc₁⟩ := prefixComplexityCond_map_le (primrec_encodeList.comp
    (Primrec.option_getD.comp primrec_decodeWordList (Primrec.const []))).to_comp
  obtain ⟨c₂, hc₂⟩ := prefixComplexityCond_map_le
    (Primrec.option_getD.comp primrec_ofBitsOpt (Primrec.const [])).to_comp
  refine ⟨c₀ + c₁ + c₂, fun n L f r hr1 hr2 hf ↦ ?_⟩
  have h1 : listComplexityGivenNat L n ≤ wordListComplexityGivenNat L n + c₁ := by
    simpa [listComplexityGivenNat_def, wordListComplexityGivenNat_def, prefixComplexityGivenNat_def]
      using hc₁ (encodeWordList L) (natAsString n)
  have h2 : prefixComplexityGivenNat (rankElem f L r hr1 hr2) n ≤
      prefixComplexityGivenNat (toBits (rankElem f L r hr1 hr2)) n + c₂ := by
    simpa [prefixComplexityGivenNat_def] using hc₂ (toBits (rankElem f L r hr1 hr2)) (natAsString n)
  have h3 := hc₀ n L f r hr1 hr2 hf; omega

/-- Finite-set version of Eq. (3) via `canonicalWordEnum S`. -/
theorem prefixComplexityGivenNat_rankElem_finset_le
    {β : Type*} [LinearOrder β] [Primcodable β]
    (hLe : ComputableRel (· ≤ · : β → β → Prop)) :
    ∃ c : ℕ, ∀ (n : ℕ) (S : Finset (List Bool)) (f : List Bool → β)
      (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ S.card), Computable f →
      prefixComplexityGivenNat (rankElem f (canonicalWordEnum S) r hr1 (by simpa using hr2)) n ≤
        finsetWordComplexityGivenNat S n + funComplexity f + prefixComplexityNatGivenNat r n + c :=
  have ⟨c, hc⟩ := prefixComplexityGivenNat_rankElem_word_le hLe
  ⟨c, fun n S f r hr1 hr2 hf ↦ by
    rw [finsetWordComplexityGivenNat_def]
    exact hc n (canonicalWordEnum S) f r hr1 (by simpa using hr2) hf⟩

private def intLeBool (x y : ℤ) : Bool :=
  let a := Encodable.encode x; let b := Encodable.encode y
  (a.bodd && !b.bodd) || (a.bodd && b.bodd && decide (b.div2 ≤ a.div2)) ||
    (!a.bodd && !b.bodd && decide (a.div2 ≤ b.div2))

private lemma intLeBool_eq_decide (x y : ℤ) : intLeBool x y = decide (x ≤ y) := by
  have hb0 : ∀ n : ℕ, (2 * n).bodd = false := fun n ↦ by simp
  have hd0 : ∀ n : ℕ, (2 * n).div2 = n := fun n ↦ by simp [Nat.div2_val]
  cases x with
  | ofNat m =>
    have hm : Encodable.encode (m : ℤ) = 2 * m := rfl
    cases y with
    | ofNat k => have hk : Encodable.encode (k : ℤ) = 2 * k := rfl
                 simp [intLeBool, hm, hk, hb0, hd0]
    | negSucc k => have hk : Encodable.encode (Int.negSucc k) = 2 * k + 1 := rfl
                   have hne : ¬ ((m : ℤ) ≤ Int.negSucc k) := by omega
                   simp [intLeBool, hm, hk, hb0, hne]
  | negSucc m =>
    have hm : Encodable.encode (Int.negSucc m) = 2 * m + 1 := rfl
    cases y with
    | ofNat k => have hk : Encodable.encode (k : ℤ) = 2 * k := rfl
                 have hle : Int.negSucc m ≤ (k : ℤ) := by omega
                 simp [intLeBool, hm, hk, hb0, hle]
    | negSucc k => have hk : Encodable.encode (Int.negSucc k) = 2 * k + 1 := rfl
                   have hiff : Int.negSucc m ≤ Int.negSucc k ↔ k ≤ m := by omega
                   simp [intLeBool, hm, hk, hiff]

/-- The order relation `· ≤ ·` on `ℤ` is computable. -/
theorem computableRel_le_int : ComputableRel (· ≤ · : ℤ → ℤ → Prop) := by
  have ha : Primrec (fun p : ℤ × ℤ ↦ Encodable.encode p.1) := Primrec.encode.comp Primrec.fst
  have hb : Primrec (fun p : ℤ × ℤ ↦ Encodable.encode p.2) := Primrec.encode.comp Primrec.snd
  have habodd := Primrec.nat_bodd.comp ha; have hbbodd := Primrec.nat_bodd.comp hb
  have hadiv2 := Primrec.nat_div2.comp ha; have hbdiv2 := Primrec.nat_div2.comp hb
  have hprim : Primrec (fun p : ℤ × ℤ ↦ intLeBool p.1 p.2) := Primrec.or.comp
    (Primrec.or.comp (Primrec.and.comp habodd (Primrec.not.comp hbbodd))
      (Primrec.and.comp (Primrec.and.comp habodd hbbodd)
        (primrec_nat_le_bool.comp (hbdiv2.pair hadiv2))))
    (Primrec.and.comp (Primrec.and.comp (Primrec.not.comp habodd) (Primrec.not.comp hbbodd))
      (primrec_nat_le_bool.comp (hadiv2.pair hbdiv2)))
  exact ⟨inferInstance, (hprim.of_eq fun p ↦ intLeBool_eq_decide p.1 p.2).to_comp⟩

/-- Specialization of Eq. (3) for integer-valued objectives. -/
theorem prefixComplexityGivenNat_rankElem_int_le :
    ∃ c : ℕ, ∀ (n : ℕ) (L : List (List Bool)) (f : List Bool → ℤ)
      (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ L.length), Computable f →
      prefixComplexityGivenNat (rankElem f L r hr1 hr2) n ≤
        wordListComplexityGivenNat L n + funComplexity f + prefixComplexityNatGivenNat r n + c :=
  prefixComplexityGivenNat_rankElem_word_le computableRel_le_int

/-- Specialization of Eq. (3) for natural-number-valued objectives. -/
theorem prefixComplexityGivenNat_rankElem_nat_le :
    ∃ c : ℕ, ∀ (n : ℕ) (L : List (List Bool)) (f : List Bool → ℕ)
      (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ L.length), Computable f →
      prefixComplexityGivenNat (rankElem f L r hr1 hr2) n ≤
        wordListComplexityGivenNat L n + funComplexity f + prefixComplexityNatGivenNat r n + c :=
  prefixComplexityGivenNat_rankElem_word_le Primrec.nat_le.computablePred

/-- Simple optima bound (, Eq. (4)): $O(1)$ complexity for simple
`L, f, r`. -/
theorem prefixComplexityGivenNat_rankElem_bounded_of_simple
    {β : Type*} [LinearOrder β] [Primcodable β] (hLe : ComputableRel (· ≤ · : β → β → Prop)) :
    ∃ c : ℕ, ∀ (A B R : ℕ) (L : ℕ → List (List Bool)) (f : ℕ → List Bool → β) (r : ℕ → ℕ)
      (hr1 : ∀ n, 1 ≤ r n) (hr2 : ∀ n, r n ≤ (L n).length), (∀ n, Computable (f n)) →
      (∀ n, wordListComplexityGivenNat (L n) n ≤ A) → (∀ n, funComplexity (f n) ≤ B) →
      (∀ n, prefixComplexityNatGivenNat (r n) n ≤ R) →
      ∀ n, prefixComplexityGivenNat (rankElem (f n) (L n) (r n) (hr1 n) (hr2 n)) n ≤
        A + B + R + c :=
  have ⟨c, hc⟩ := prefixComplexityGivenNat_rankElem_word_le hLe
  ⟨c, fun _ _ _ L f r hr1 hr2 hf hL hfun hr n ↦
    have h1 := hc n (L n) (f n) (r n) (hr1 n) (hr2 n) (hf n)
    have h2 := hL n; have h3 := hfun n; have h4 := hr n; by omega⟩

/-- Complexity bound for the global optimum $x^* = x^*_1$. -/
theorem prefixComplexityGivenNat_optimalElem_le
    {β : Type*} [LinearOrder β] [Primcodable β] (hLe : ComputableRel (· ≤ · : β → β → Prop)) :
    ∃ c : ℕ, ∀ (n : ℕ) (L : List (List Bool)) (f : List Bool → β) (hL : L ≠ []),
      Computable f → prefixComplexityGivenNat (optimalElem f L hL) n ≤
        wordListComplexityGivenNat L n + funComplexity f + c := by
  obtain ⟨c₁, hc₁⟩ := prefixComplexityGivenNat_rankElem_word_le hLe
  obtain ⟨c₂, hc₂⟩ := prefixComplexityCond_le_prefixComplexity
  refine ⟨prefixComplexityNat 1 + c₂ + c₁, fun n L f hL hf ↦ ?_⟩
  have h1 := hc₁ n L f 1 (by omega) (List.length_pos_of_ne_nil hL) hf
  have h2 : prefixComplexityNatGivenNat 1 n ≤ prefixComplexityNat 1 + c₂ := by
    simpa [prefixComplexityNatGivenNat_def, prefixComplexityGivenNat_def, prefixComplexityNat_def]
      using hc₂ (natAsString 1) (natAsString n)
  rw [optimalElem_def]; omega

/-- Simple optima bound for $r = 1$ (, Eq. (4)). -/
theorem prefixComplexityGivenNat_optimalElem_bounded_of_simple
    {β : Type*} [LinearOrder β] [Primcodable β] (hLe : ComputableRel (· ≤ · : β → β → Prop)) :
    ∃ c : ℕ, ∀ (A B : ℕ) (L : ℕ → List (List Bool)) (f : ℕ → List Bool → β)
      (hL_ne : ∀ n, L n ≠ []), (∀ n, Computable (f n)) →
      (∀ n, wordListComplexityGivenNat (L n) n ≤ A) → (∀ n, funComplexity (f n) ≤ B) →
      ∀ n, prefixComplexityGivenNat (optimalElem (f n) (L n) (hL_ne n)) n ≤ A + B + c :=
  have ⟨c, hc⟩ := prefixComplexityGivenNat_optimalElem_le hLe
  ⟨c, fun _ _ L f hL_ne hf hL hfun n ↦
    have h1 := hc n (L n) (f n) (hL_ne n) (hf n)
    have h2 := hL n; have h3 := hfun n; by omega⟩

/-- Conditional complexity $K(|L| \mid n)$ is bounded by `wordListComplexityGivenNat L n + O(1)`.
-/
theorem prefixComplexityNatGivenNat_length_le_wordListComplexityGivenNat :
    ∃ c : ℕ, ∀ (L : List (List Bool)) (n : ℕ),
      prefixComplexityNatGivenNat L.length n ≤ wordListComplexityGivenNat L n + c := by
  obtain ⟨c, hc⟩ := prefixComplexityCond_map_le (primrec_natAsString.comp (Primrec.list_length.comp
    (Primrec.option_getD.comp primrec_decodeWordList (Primrec.const [])))).to_comp
  refine ⟨c, fun L n ↦ ?_⟩
  simpa [prefixComplexityNatGivenNat_def, wordListComplexityGivenNat_def,
    prefixComplexityGivenNat_def] using hc (encodeWordList L) (natAsString n)

/-- Any computable family `g : ℕ → List Bool` has $O(1)$ conditional complexity given `n`:
`∃ c, ∀ n, prefixComplexityGivenNat (g n) n ≤ c`. -/
theorem prefixComplexityGivenNat_computable_nat_le {g : ℕ → List Bool} (hg : Computable g) :
    ∃ c : ℕ, ∀ n : ℕ, prefixComplexityGivenNat (g n) n ≤ c := by
  let M : List Bool → List Bool →. List Bool := fun p y ↦
    if p = [] then Part.some (g y.length) else Part.none
  have hplain : IsPlainMachine M := by
    refine isPlainMachine_iff.mpr ?_
    have hopt : Computable (fun py : List Bool × List Bool ↦
        if py.1 = [] then some (g py.2.length) else none) :=
      Computable.cond (Primrec.beq.to_comp.comp Computable.fst (Computable.const []))
        (Computable.option_some.comp (hg.comp (Primrec.list_length.to_comp.comp Computable.snd)))
        (Computable.const none) |>.of_eq fun py ↦ by cases h : py.1 == [] <;> simp_all
    exact Partrec.of_eq (g := fun py : List Bool × List Bool ↦ M py.1 py.2)
      (Computable.ofOption hopt) fun py ↦ by dsimp only [M]; split_ifs <;> simp
  have hpf : IsPrefixFreeMachine M := by
    refine isPrefixFreeMachine_iff.mpr ⟨hplain, fun y p₁ hp₁ p₂ hp₂ _ ↦ ?_⟩
    have hp₁' : p₁ = [] := by
      by_contra hne; simp [M, hne] at hp₁
    have hp₂' : p₂ = [] := by
      by_contra hne; simp [M, hne] at hp₂
    rw [hp₁', hp₂']
  obtain ⟨c, hc⟩ := prefixComplexityCond_le_of_isPrefixFreeMachine hpf
  refine ⟨c, fun n ↦ ?_⟩
  have hmem : g n ∈ M [] (natAsString n) := by simp [M]
  simpa [prefixComplexityGivenNat_def] using hc [] (g n) (natAsString n) hmem

/-- Any computable family `g : ℕ → List Bool` has unconditional complexity bounded by
`prefixComplexityNat n + O(1)`. -/
theorem prefixComplexity_computable_nat_le {g : ℕ → List Bool} (hg : Computable g) :
    ∃ c : ℕ, ∀ n : ℕ, prefixComplexity (g n) ≤ prefixComplexityNat n + c := by
  have hf : Computable (fun y : List Bool ↦ g y.length) := hg.comp Primrec.list_length.to_comp
  obtain ⟨c, hc⟩ := prefixComplexity_map_le hf
  refine ⟨c, fun n ↦ ?_⟩
  simpa [prefixComplexityNat_def] using hc (natAsString n)

/-- Conditional complexity $K(2^n \mid n)$ is $O(1)$
(Section 3 remark on $r = |\mathcal{X}| = 2^n$). -/
theorem prefixComplexityNatGivenNat_two_pow_le :
    ∃ c : ℕ, ∀ n : ℕ, prefixComplexityNatGivenNat (2 ^ n) n ≤ c := by
  have hpow : Primrec (fun n : ℕ ↦ (2 ^ n : ℕ)) :=
    (Primrec.nat_iterate Primrec.id (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to₂).of_eq fun n ↦ by
      change (fun b ↦ 2 * b)^[n] 1 = 2 ^ n
      induction n with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ']
  have hg : Primrec (fun n : ℕ ↦ natAsString (2 ^ n)) := primrec_natAsString.comp hpow
  simpa [prefixComplexityNatGivenNat_def] using
    prefixComplexityGivenNat_computable_nat_le hg.to_comp

/-- Least-optimal geometry bound (Section 3):
$K(x^*_{|L|} \mid n) \le 2 K(L \mid n) + K(f) + O(1)$. -/
theorem prefixComplexityGivenNat_worstElem_le
    {β : Type*} [LinearOrder β] [Primcodable β] (hLe : ComputableRel (· ≤ · : β → β → Prop)) :
    ∃ c : ℕ, ∀ (n : ℕ) (L : List (List Bool)) (f : List Bool → β) (hL : L ≠ []),
      Computable f → prefixComplexityGivenNat (worstElem f L hL) n ≤
        2 * wordListComplexityGivenNat L n + funComplexity f + c := by
  obtain ⟨c₁, hc₁⟩ := prefixComplexityGivenNat_rankElem_word_le hLe
  obtain ⟨c₂, hc₂⟩ := prefixComplexityNatGivenNat_length_le_wordListComplexityGivenNat
  refine ⟨c₁ + c₂, fun n L f hL hf ↦ ?_⟩
  have h1 := hc₁ n L f L.length (List.length_pos_of_ne_nil hL) le_rfl hf
  have h2 := hc₂ L n; rw [worstElem_def]; omega

/-- Least-optimal geometry $O(1)$ bound when `L n` and `f n` have $O(1)$ complexity. -/
theorem prefixComplexityGivenNat_worstElem_bounded_of_simple
    {β : Type*} [LinearOrder β] [Primcodable β] (hLe : ComputableRel (· ≤ · : β → β → Prop)) :
    ∃ c : ℕ, ∀ (A B : ℕ) (L : ℕ → List (List Bool)) (f : ℕ → List Bool → β)
      (hL_ne : ∀ n, L n ≠ []), (∀ n, Computable (f n)) →
      (∀ n, wordListComplexityGivenNat (L n) n ≤ A) → (∀ n, funComplexity (f n) ≤ B) →
      ∀ n, prefixComplexityGivenNat (worstElem (f n) (L n) (hL_ne n)) n ≤ 2 * A + B + c :=
  have ⟨c, hc⟩ := prefixComplexityGivenNat_worstElem_le hLe
  ⟨c, fun _ _ L f hL_ne hf hL hfun n ↦
    have h1 := hc n (L n) (f n) (hL_ne n) (hf n)
    have h2 := hL n; have h3 := hfun n; by omega⟩

end RankComplexityBounds

end Papers.arxiv_2210_02564

end
